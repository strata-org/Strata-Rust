/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataRustFrontEnd.SstReader
public import StrataRustFrontEnd.SstToCore
public import Strata.Cli.Framework
public import Strata.Languages.Core

/-! # The `verusIngest` command

Reads one Verus VIR-SST log, translates it to Strata Core, and runs Core's
verification pipeline. Defined as a `Command` so that it can be dispatched
either by this package's own `StrataVerusIngest` executable or by a unified
`strata` binary.

One log in, one verification problem out. Verus emits a log per verified
module, so a callee declared in a different module is not in scope here and
falls back to a contract-free stub.

Exit codes follow the shared scheme in `Strata.Cli.Framework`:

| Code | When                                                             |
|------|------------------------------------------------------------------|
| 0    | every obligation proved, or `--parse-only`/`--emit-core` finished |
| 1    | bad arguments, or a file that is not an SST log                  |
| 2    | verification completed and found unproved obligations            |
| 3    | a broken invariant in the translation, or a verifier crash       |
| 4    | a construct outside the ingested fragment                        |

-/

public section

open Strata.Verus
open Strata.Verus.Sst

namespace Strata.Verus.Cli

private def modeName : Mode → String
  | .spec => "spec"
  | .proof => "proof"
  | .exec => "exec"

/-- The datatypes and function interfaces of an ingested module. -/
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

/-- Exit on a `ToCore.krate` failure, mapping its category onto the
    matching code. `ToCore.Err` carries the category, so this is a total
    match rather than an inference from the wording. -/
private def translationErrorExit {α} (e : ToCore.Err) : IO α :=
  match e with
  -- The framework's own labels ("Known limitation:", "Exception:") announce
  -- the category, so these pass the bare message rather than `toString`,
  -- which would state it twice. `internal` still says whose bug it is,
  -- which "Exception:" alone does not.
  | .unsupported m => exitKnownLimitation m
  | .internal m => exitInternalError s!"translation bug: {m}"

/-- `--arch`: the width `usize`/`isize` ranges are generated at. An SST log
    carries no architecture marker (`arch_word_bits` exists only in a
    whole-crate VIR log), so this flag is the only source. -/
private def parseArch (pflags : ParsedFlags) : IO (List Nat) :=
  match pflags.getString "arch" with
  | none => pure [64]
  | some "32" => pure [32]
  | some "64" => pure [64]
  | some "both" => pure [32, 64]
  | some other =>
    exitUserError s!"--arch expects 32, 64, or both, got {other}"

/-- Read one module log. -/
private def ingestFile (file : String) :
    IO (Sst.Krate × List Reader.Skip) := do
  let contents ← try IO.FS.readFile file
    catch e => exitUserError s!"cannot read {file}: {e}"
  match Reader.krateLenient contents with
  | .error e =>
    -- A hard reader error means the file is not an SST log this reader
    -- understands (the S-expressions did not parse, or a node does not
    -- have the shape of the Verus log format it was written against);
    -- per-node fragment gaps are collected in `skipped` instead.
    exitUserError s!"{file} is not a readable SST log: {e}"
  | .ok (k, skipped) =>
    -- Text with no S-expressions at all (an empty file, say) declares
    -- nothing without tripping `krateLenient`. Verus emits at least the
    -- unit tuple's datatype for any module, so an entirely empty ingest
    -- means the wrong file was passed.
    if k.datatypes.isEmpty && k.functions.isEmpty then
      exitUserError s!"no SST declarations found in {file}; is this a \
        `verus --log vir-sst` log?"
    return (k, skipped)

def verusIngestCommand : _root_.Command where
  name := "verusIngest"
  args := ["file"]
  flags := [
    { name := "only",
      help := "Restrict ingestion to functions whose path starts with this prefix (e.g. crate::), silencing skip notes for everything else. A skipped in-scope function then becomes a hard failure: the requested set must be the verified set.",
      takesArg := .arg "prefix" },
    { name := "arch",
      help := "Width that usize/isize ranges are generated at: 32, 64, or both. Default 64, the sound envelope. 'both' verifies once per width, which is width-precise.",
      takesArg := .arg "32|64|both" },
    { name := "parse-only",
      help := "Stop after ingestion and print the module's datatypes and function interfaces instead of verifying. Needs no SMT solver." },
    { name := "print-sst",
      help := "Dump the ingested SST AST (after --only pruning) before any translation happens, which is what localizes a problem to the reader rather than the translation. Combine with --parse-only to dump and stop." },
    { name := "emit-core",
      help := "Translate to Strata Core (pre-transformation) and write the Core surface text to <file> instead of verifying, so it can be fed to other Core consumers. Uses the first selected width.",
      takesArg := .arg "file" },
    { name := "vc-dir",
      help := "Store the generated verification conditions in <dir>.",
      takesArg := .arg "dir" },
    { name := "solver",
      help := s!"SMT solver executable (default: {Core.defaultSolver}).",
      takesArg := .arg "name" }
  ]
  help := "Verify Rust/Verus code from one Verus VIR-SST log. Ingests a single <module>-sst.vir as emitted by `verus --log vir-sst`, translates it to Strata Core, runs Core's verification pipeline, and reports the outcome of every proof obligation. Note that SST is normally built only during verification, so a Verus run with --no-verify also needs --build-sst to emit a log. Verus emits one log per verified module and references callees by path, so a callee declared in another module -- anything in vstd, and any sibling module -- gets a contract-free stub: sound, but too imprecise to prove much about such a call. Ingestion is lenient at the node level: a real emission carries the broadcast lemmas pulled in from vstd, and nodes outside the ingested fragment are skipped with a note rather than aborting. See docs/VerusFrontend.md for the architecture and the supported fragment."
  callback := fun v pflags => do
    let only? := pflags.getString "only"
    let vcDir? := pflags.getString "vc-dir"
    let solver := (pflags.getString "solver").getD Core.defaultSolver
    let emitCore? := pflags.getString "emit-core"
    let widths ← parseArch pflags
    let (k, skipped) ← ingestFile v[0]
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
    -- A prefix that selects nothing is a typo, not a verified module. A
    -- prefix that selects only skipped functions is caught below as a
    -- known limitation instead.
    if let some p := only? then
      unless k.functions.any (keep ·.name) || skipped.any (keep ·.name) do
        let names := (k.functions.map (·.name) ++ skipped.map (·.name)).eraseDups
          |>.toArray.qsort (· < ·)
        let listing := String.intercalate "\n" (names.toList.map ("  " ++ ·))
        exitUserError s!"--only {p} matches no function in {v[0]}; \
          the functions it contains are:\n{listing}"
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
    let mut inScopeSkips : List String := []
    for { name, err, .. } in skipped do
      if keep name then
        match only? with
        | some _ =>
          IO.eprintln s!"skipped in-scope function {name}: {err}"
          inScopeSkips := inScopeSkips ++ [name]
        | none =>
          IO.println s!"note: skipped {name}: {err}"
    unless inScopeSkips.isEmpty do
      -- These are nodes the reader has no case for, which is the
      -- definition of a known limitation.
      exitKnownLimitation
        s!"{inScopeSkips.length} in-scope function(s) outside the ingested \
           fragment; the verified set is not the requested set"
    summarize kk
    if pflags.getBool "print-sst" then
      printKrate kk
    if pflags.getBool "parse-only" then
      return
    let translate (width : Nat) : IO (Core.Program × List String) :=
      match ToCore.krate kk width (demotable := fun n => !keep n) with
      | .error e => translationErrorExit e
      | .ok (prog, demoted) => do
        -- Demotions are reported, never silent: the verified set keeps its
        -- contract surface but loses these definitions.
        for n in demoted do
          IO.println s!"note: demoted out-of-scope declaration {n}"
        return (prog, demoted)
    match emitCore? with
    | some outPath =>
      let (prog, _) ← translate (widths.headD 64)
      IO.FS.writeFile outPath (toString (Strata.Core.formatProgram prog))
      IO.println s!"wrote Strata Core to {outPath}"
      return
    | none => pure ()
    let mut failed := 0
    let mut broken := 0
    let mut total := 0
    for width in widths do
      if widths.length > 1 then
        IO.println s!"=== arch: {width}-bit ==="
      let (prog, _) ← translate width
      -- A verifier exception is a solver crash or an encoding failure, not
      -- something the input can fix.
      let results ← try
          (Strata.Core.verifyProgram prog
              (options := { Core.VerifyOptions.quiet with
                            vcDirectory := vcDir?.map (⟨·⟩),
                            solver := solver,
                            removeIrrelevantAxioms := .Off })).toIO
            (fun e => IO.Error.userError e)
        catch e => exitInternalError s!"verification failed: {e}"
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
          -- An encoding failure or a solver crash says nothing about the
          -- code under analysis, so it must not be reported as a failure
          -- found. A timeout is inconclusive in the same way, but it is
          -- still counted below, because treating it as a pass would let a
          -- slow obligation disappear from the verdict.
          IO.println s!"VC error at {r.obligation.label}{loc}: {e}"
          match e with
          | .encoding _ | .solverCrash _ => broken := broken + 1
          | .solverTimeout _ => failed := failed + 1
      total := total + results.size
    IO.println s!"obligations: {total}, unproved: {failed}, tool errors: {broken}"
    unless broken == 0 do
      exitInternalError s!"{broken} of {total} obligation(s) could not be \
        encoded or discharged"
    unless failed == 0 do
      exitFailuresFound s!"{failed} of {total} obligation(s) unproved"
    -- Everything that was checked passed, but that is not a verdict on the
    -- module if a skipped function's `FuncCheckSst` took obligations with
    -- it, or if nothing was checked at all while something was skipped.
    let reportedSkips := skipped.filter (keep ·.name)
    let droppedChecks := reportedSkips.filter (·.droppedCheck)
    unless droppedChecks.isEmpty do
      exitKnownLimitation
        s!"{droppedChecks.length} function(s) with a proof obligation went unverified: \
           their bodies are outside the ingested fragment"
    if total == 0 && !reportedSkips.isEmpty then
      exitKnownLimitation
        s!"no obligations generated, but {reportedSkips.length} function(s) \
           were skipped during ingestion"

end Strata.Verus.Cli
