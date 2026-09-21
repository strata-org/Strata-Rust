/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataVerusFrontEnd.SstReader
import StrataVerusFrontEnd.SstToCore
import Strata.Languages.Core

open Strata.Verus
open Strata.Verus.Sst

def usageMessage : String :=
  "Usage: StrataVerusIngest [--parse-only] [--print-sst] [--only PREFIX]
                         [--arch 32|64|both] <module-sst.vir>...

Ingests Verus's VIR-SST as emitted by `verus --log vir-sst <crate root>`
(one `<module>-sst.vir` per verified module in the log directory; the
crate root's module is `root-sst.vir`), translates it to Strata Core, runs
Core's verification pipeline (Core -> SMT), and reports the outcome of
every proof obligation.

SST is built *during* verification, so `--no-verify` emits no SST log at
all -- let the Verus run verify (its own result is independent of ours).

Ingestion is lenient at the node level: an emission carries the broadcast
lemmas pulled in from vstd, and nodes outside the ingested fragment are
skipped with a note rather than aborting the run. --only PREFIX restricts
ingestion to functions and datatypes whose path starts with PREFIX
(e.g. --only crate::), silencing skip notes for everything else. Under
--only, a skipped in-scope function is a hard failure (exit 1): the
requested set must be the verified set.

Multiple .vir files (one per module, or one per crate of a workspace from
its own --log-dir) are ingested in order and merged; cross-module
references are by path, so a caller's module and its callees' modules
combine into one verification problem. A callee with no declaration in any
ingested file gets a contract-free stub (no assumption is invented), so a
partial ingestion is sound but imprecise.

--arch selects the width usize/isize ranges are generated at; --arch both
verifies once per width, which is width-precise. An SST log carries no
architecture marker, so without --arch the sound 64-bit envelope is used.

With --parse-only, stops after ingestion and prints the module's datatypes
and function interfaces instead of verifying (no SMT solver needed).

--print-sst dumps the ingested SST AST -- the `Strata.Verus.Sst.Krate` the
translation is about to consume, after --only pruning -- before any
translation happens. It answers what the reader actually produced, which
the interface summary deliberately abstracts away. Combine it with
--parse-only to dump and stop.

See docs/VerusFrontend.md for the architecture, the supported fragment,
and how to emit VIR from single crates and Cargo workspaces.

Exit codes: 0 all obligations proved (or parse-only success), 1 usage or
ingestion/translation error, 2 verification found unproved obligations."

private def modeName : Mode → String
  | .spec => "spec"
  | .proof => "proof"
  | .exec => "exec"

private def summarize (k : Sst.Krate) : IO Unit := do
  for d in k.datatypes do
    let vs := String.intercalate ", " (d.variants.map (fun v => v.name))
    IO.println s!"datatype {d.name} \{ {vs} }"
  for f in k.functions do
    let reqs := if f.decl.reqs.isEmpty then ""
      else s!", {f.decl.reqs.length} requires"
    let enss := if f.decl.enss.isEmpty then ""
      else s!", {f.decl.enss.length} ensures"
    let body := if f.check.isSome || f.specBody.isSome then "" else " (no body)"
    IO.println s!"{modeName f.mode} fn {f.name} ({f.pars.length} params{reqs}{enss}){body}"

/-- The ingested SST, dumped as the `SstAst` term the translation
    receives. Rendered through `Repr` on purpose: the point of the flag is
    to see exactly what the reader built, and a hand-written rendering
    could drift from the AST -- which is the one thing a debugging aid must
    not do. -/
private def printKrate (k : Sst.Krate) : IO Unit :=
  IO.println (repr k).pretty

/-- Command-line options. A structure rather than a tuple because two of
    the fields are `Bool`: positionally, those are trivial to swap. -/
private structure Options where
  parseOnly : Bool := false
  printSst : Bool := false
  only? : Option String := none
  vcDir? : Option String := none
  emitCore? : Option String := none
  archs : Option (List Nat) := none
  files : List String := []

private def parseArgs (args : List String) : Option Options := do
  let mut o : Options := {}
  let mut rest := args
  repeat
    match rest with
    | [] => break
    | "--parse-only" :: r => o := { o with parseOnly := true }; rest := r
    | "--print-sst" :: r => o := { o with printSst := true }; rest := r
    | "--only" :: p :: r => o := { o with only? := some p }; rest := r
    | "--vc-dir" :: d :: r => o := { o with vcDir? := some d }; rest := r
    | "--emit-core" :: p :: r => o := { o with emitCore? := some p }; rest := r
    | "--arch" :: "32" :: r => o := { o with archs := some [32] }; rest := r
    | "--arch" :: "64" :: r => o := { o with archs := some [64] }; rest := r
    | "--arch" :: "both" :: r => o := { o with archs := some [32, 64] }; rest := r
    | f :: r =>
      if f.startsWith "--" then failure
      o := { o with files := o.files ++ [f] }; rest := r
  if o.files.isEmpty then failure
  return o

def main (args : List String) : IO UInt32 := do
  let some opts := parseArgs args
    | IO.eprintln usageMessage
      return 1
  let { parseOnly, printSst, only?, vcDir?, emitCore?, archs, files } := opts
  let mut k : Sst.Krate := {}
  let mut skipped : List (String × String) := []
  for file in files do
    let contents ← IO.FS.readFile file
    match Reader.krateLenient contents with
    | .ok (k', skipped') =>
      k := k.merge k'
      skipped := skipped ++ skipped'
    | .error e =>
      IO.eprintln s!"SST ingestion error in {file}: {e}"
      return 1
  let keep (name : String) : Bool :=
    match only? with
    | some p => p.isPrefixOf name
    | none => true
  -- Out-of-scope handling: a kept function may reference out-of-scope
  -- functions (vstd under `--only`). Dropping them entirely leaves
  -- CallElim with no callee, and keeping all of vstd drags in corners far
  -- outside the fragment. So: prune to the *reachable* set — functions
  -- referenced (transitively, via bodies and contracts) from the kept
  -- roots — plus broadcast lemmas that mention a reachable function (they
  -- are global axioms about those symbols). Reachable out-of-scope
  -- exec/proof fns are demoted to contract-only (their body is not
  -- re-verified here); reachable out-of-scope spec fns keep their
  -- definitions, with `SstToCore.krate`'s fallback for the ones outside
  -- the fragment. Datatypes are all kept (type declarations carry no
  -- obligations).
  let mut reachable : List String :=
    (k.functions.filter (keep ·.name)).map (·.name)
  let mut frontier := reachable
  for _ in [0:k.functions.length] do
    if frontier.isEmpty then break
    let called := (k.functions.filter (fun f => frontier.contains f.name)).flatMap
      ToCore.refsOf
    frontier := called.filter (fun n => !reachable.contains n) |>.eraseDups
    reachable := reachable ++ frontier
  let reach := reachable
  let kk : Sst.Krate :=
    { datatypes := k.datatypes,
      functions := k.functions.filterMap fun f =>
        if keep f.name then some f
        else if f.broadcastAxiom.isSome then
          -- keep broadcast lemmas about reachable symbols
          if (ToCore.refsOf f).any (reach.contains ·) then some f else none
        else if !reach.contains f.name then none
        else if f.mode == .spec then some f
        else some { f with check := none } }
  -- Under --only, the requested prefix is an explicit claim about what
  -- gets verified — a skipped in-scope function silently shrinks the
  -- verified set. Without --only, skips remain notes: real emissions
  -- carry vstd nodes outside the fragment by design.
  let mut inScopeSkips := 0
  for (name, err) in skipped do
    if keep name then
      match only? with
      | some _ =>
        IO.eprintln s!"error: skipped in-scope function {name}: {err}"
        inScopeSkips := inScopeSkips + 1
      | none =>
        IO.println s!"note: skipped {name}: {err}"
  if inScopeSkips > 0 then
    IO.eprintln s!"error: {inScopeSkips} in-scope skip(s); the verified set is not the requested set"
    return 1
  summarize kk
  -- `--print-sst`: the ingested AST, before any translation touches it.
  if printSst then
    printKrate kk
  if parseOnly then
    return 0
  -- Width selection. An SST log carries no `arch_word_bits` marker (that
  -- node exists only in a whole-crate VIR log), so `--arch` is the only
  -- source; without it, the sound 64-bit envelope. `--arch both` verifies
  -- at each width, and every width must pass. Width sets the usize/isize
  -- range bounds and the overflow-check thresholds.
  let widths := archs.getD [64]
  -- `--emit-core <path>`: translate to Strata Core and write the Core
  -- surface text (`.core.st`) instead of verifying, so the emitted Core
  -- can be fed to other Core consumers. Uses the first selected width.
  match emitCore? with
  | some outPath =>
    let width := widths.headD 64
    match ToCore.krate kk width (demotable := fun n => !keep n) with
    | .error e =>
      IO.eprintln s!"translation error: {e}"
      return 1
    | .ok (prog, demoted) =>
      for n in demoted do
        IO.println s!"note: demoted out-of-scope declaration {n}"
      IO.FS.writeFile outPath (toString (Strata.Core.formatProgram prog))
      IO.println s!"wrote Strata Core to {outPath}"
      return 0
  | none => pure ()
  let mut failed := 0
  let mut total := 0
  for width in widths do
    if widths.length > 1 then
      IO.println s!"=== arch: {width}-bit ==="
    match ToCore.krate kk width (demotable := fun n => !keep n) with
    | .error e =>
      -- An in-scope function outside the Core fragment must fail loudly,
      -- never silently shrink the verified set.
      IO.eprintln s!"translation error: {e}"
      return 1
    | .ok (prog, demoted) =>
      -- Demotions are reported, never silent: the verified set keeps its
      -- contract surface but loses these definitions.
      for n in demoted do
        IO.println s!"note: demoted out-of-scope declaration {n}"
      -- A verifier exception must be a loud, graceful failure, never a
      -- crash.
      let results ← try
          (Strata.Core.verifyProgram prog
              (options := { Core.VerifyOptions.quiet with vcDirectory := vcDir?.map (⟨·⟩), removeIrrelevantAxioms := .Off })).toIO
            (fun e => IO.Error.userError e)
        catch e =>
          IO.eprintln s!"error: verification failed: {e}"
          return (1 : UInt32)
      for r in results do
        -- source location: the obligation's stamped VIR span, if any
        let loc := match Imperative.getFileRange r.obligation.metadata with
          | some fr => s!" at {Std.format fr.file}"
          | none => ""
        match r.outcome with
        | .ok o =>
          if o.isPass then
            IO.println s!"proved: {r.obligation.label}{loc}"
          else
            failed := failed + 1
            IO.println s!"NOT PROVED: {r.obligation.label}{loc}"
        | .error e =>
          failed := failed + 1
          IO.println s!"VC error at {r.obligation.label}: {repr e}"
      total := total + results.size
  IO.println s!"obligations: {total}, unproved: {failed}"
  return (if failed == 0 then 0 else 2)
