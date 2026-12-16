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
module, and declares in each the callees from other modules, without their
bodies. A callee it does not declare, or one the reader skips, gets a stub
whose precondition is `false`, since what it requires is unknown.

Exit codes follow the shared scheme in `Strata.Cli.Framework`:

| Code | When                                                             |
|------|------------------------------------------------------------------|
| 0    | every obligation proved, `--parse-only` finished, or `--emit-core` or `--emit-boole` wrote every declaration |
| 1    | bad arguments, or a file that is not an SST log                  |
| 2    | verification completed and found unproved obligations            |
| 3    | a declaration not translated, a broken invariant in the translation, or a verifier crash |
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

/-- Read one module log. -/
private def ingestFile (file : String) :
    IO (Sst.Krate × List Reader.Skip) := do
  let contents ← try Reader.readLog file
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

/-- The language `--emit-core` and `--emit-boole` write a program in. Boole's
    grammar includes Core's, so both write the declarations Core's printer
    renders; only the header differs. -/
private structure EmitAs where
  /-- The dialect the program's header names. -/
  dialect : String
  /-- How a file written is reported. -/
  title : String

private def EmitAs.core : EmitAs := { dialect := "Core", title := "Strata Core" }
private def EmitAs.boole : EmitAs := { dialect := "Boole", title := "Boole" }

/-- The text of `prog` under `lang`'s header. -/
private def EmitAs.format (lang : EmitAs) (prog : Core.Program) : IO String := do
  let text := toString (Strata.Core.formatProgram prog)
  let header := "program Core;"
  unless text.startsWith header do
    exitInternalError s!"Core's printer did not start the program with `{header}`"
  return s!"program {lang.dialect};" ++ toString (text.drop header.length)

def verusIngestCommand : _root_.Command where
  name := "verusIngest"
  args := ["file"]
  flags := [
    { name := "only",
      help := "Restrict ingestion to functions whose path starts with this prefix (e.g. crate::), silencing skip notes for everything else. A skipped in-scope function then becomes a hard failure: the requested set must be the verified set.",
      takesArg := .arg "prefix" },
    { name := "parse-only",
      help := "Stop after ingestion and print the module's datatypes and function interfaces instead of verifying. Needs no SMT solver." },
    { name := "print-sst",
      help := "Dump the ingested SST AST (after --only pruning) before any translation happens, which is what localizes a problem to the reader rather than the translation. Combine with --parse-only to dump and stop." },
    { name := "emit-core",
      help := "Translate to Strata Core (pre-transformation) and write the Core surface text to <file> instead of verifying, so it can be fed to other Core consumers. A module whose width is either 32 or 64 bits (no `global size_of usize`) is translated at each: the 32-bit program goes to <file>.32 and the 64-bit one to <file>.64, and an existing <file> is removed, so that no stale program is read from it. A module of one width goes to <file>. Each file written is reported as `wrote Strata Core to <path>`.",
      takesArg := .arg "file" },
    { name := "emit-boole",
      help := "Like --emit-core, but write the program as a Boole program (`program Boole;`), so it can be read by the tools of the Boole dialect (https://github.com/strata-org/Strata-Boole). Boole's grammar includes Core's, so the declarations are the ones --emit-core writes. The files are named as for --emit-core, and each file written is reported as `wrote Boole to <path>`.",
      takesArg := .arg "file" },
    { name := "vc-dir",
      help := "Store the generated verification conditions in <dir>. A module verified at both widths stores each width's in a subdirectory of its own, <dir>/32 and <dir>/64.",
      takesArg := .arg "dir" },
    { name := "solver",
      help := s!"SMT solver executable (default: {Core.defaultSolver}).",
      takesArg := .arg "name" }
  ]
  help := "Verify Rust/Verus code from one Verus VIR-SST log. Ingests a single <module>-sst.vir as emitted by `verus --log vir-sst` (or a gzipped one, <module>-sst.vir.gz), translates it to Strata Core, runs Core's verification pipeline, and reports the outcome of every proof obligation. Note that SST is normally built only during verification, so a Verus run with --no-verify also needs --build-sst to emit a log. Verus emits one log per verified module; a callee from another module -- anything in vstd, and any sibling module -- is declared in it with its contract but without its body. A callee it does not declare, or whose node is outside the ingested fragment, gets a stub requiring false, so a call to it is never reported as passing. Ingestion is lenient at the node level: a real emission carries the broadcast lemmas pulled in from vstd, and nodes outside the ingested fragment are skipped with a note rather than aborting. The width of usize/isize is the log's arch_word_bits: 32 or 64 bits as `global size_of usize` sets it, or, without one, both, verifying the module once at each width. See docs/VerusFrontend.md for the architecture and the supported fragment."
  callback := fun v pflags => do
    let only? := pflags.getString "only"
    let vcDir? := pflags.getString "vc-dir"
    let solver := (pflags.getString "solver").getD Core.defaultSolver
    let emit? ← match pflags.getString "emit-core", pflags.getString "emit-boole" with
      | some _, some _ => exitUserError "--emit-core and --emit-boole cannot be combined"
      | some p, none => pure (some (p, EmitAs.core))
      | none, some p => pure (some (p, EmitAs.boole))
      | none, none => pure none
    let (k, skipped) ← ingestFile v[0]
    -- The log's `arch_word_bits`: a module with no `global size_of usize`
    -- is verified at 32 and at 64 bits, since Verus leaves the width open.
    let widths := k.archWordBits.widths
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
    let byName : Std.HashMap String (List Sst.Function) :=
      k.functions.foldl (fun m f => m.insert f.name (m.getD f.name [] ++ [f])) {}
    -- Every trait and impl is kept (below), and what an impl's witness
    -- means is stated by its members' axioms, which a kept function reaches
    -- through a witness or `call_ensures` rather than by name. So every
    -- trait method declaration and impl method is reachable too, as in a
    -- full run; out of scope, they are demoted, not verified.
    let members := (k.functions.filter fun f =>
        f.implPath?.isSome ||
        (match f.kind with | .traitMethodDecl _ => true | _ => false)).map (·.name)
    let roots := (k.functions.filter (keep ·.name)).map (·.name) ++ members
    let mut reachable : Std.HashSet String := Std.HashSet.ofList roots
    let mut frontier := roots
    while !frontier.isEmpty do
      let called := frontier.flatMap fun n => (byName.getD n []).flatMap fun f =>
          -- An impl method also needs its trait's declaration of the
          -- method, though no call names it once resolved: the `requires`
          -- the impl inherits are stated there (`implInheritedReqs`).
          let decl := match f.kind with
            | .traitMethodImpl _ method _ => [method]
            | _ => []
          ToCore.refsOf f ++ decl
      let mut next := []
      for n in called do
        unless reachable.contains n do
          reachable := reachable.insert n
          next := n :: next
      frontier := next
    let reach := reachable
    -- Only the functions are pruned. Traits, impls and impls' associated
    -- types are declarations, not obligations, so like the datatypes they
    -- are all kept: a kept function's bound may name any of them.
    let kk : Sst.Krate :=
      { k with
        functions := k.functions.filterMap fun f =>
          if keep f.name then some f
          else if f.broadcastAxiom.isSome then
            -- keep broadcast lemmas about reachable symbols
            if (ToCore.refsOf f).any (reach.contains ·) then some f else none
          else if !reach.contains f.name then none
          else if f.mode == .spec then some f
          -- Its body goes, but not its contract: the check node's
          -- `requires` include those an impl method inherits from its trait,
          -- which its declaration does not list, and so do its `ensures`.
          -- Only an impl method's: a trait method's check node also holds
          -- its `default_ensures`, which hold of the default body and the
          -- impls that inherit it, not of every impl a caller may reach.
          else some { f with check := none,
                             decl := { f.decl with
                               reqs := (f.check.map (·.reqs)).getD f.decl.reqs,
                               enss := if f.implPath?.isSome then
                                   (f.check.map (·.postCondition.ensExps)).getD f.decl.enss
                                 else f.decl.enss } } }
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
    -- Out of scope: outside `--only`, and library code, which this run
    -- does not verify -- unless `--only` names it, which puts it in scope
    -- like any other declaration it selects.
    let demotable (n : String) : Bool :=
      !keep n || (only?.isNone && ToCore.isLibraryPath n)
    let translate (width : Nat) :
        IO (Core.Program × List (String × ToCore.Err)) :=
      match ToCore.translateKrate kk width (demotable := demotable) with
      | .error e => translationErrorExit e
      | .ok t => do
        -- Demotions are reported, never silent: the verified set keeps its
        -- contract surface but loses these definitions.
        for n in t.demoted do
          IO.println s!"note: demoted out-of-scope declaration {n}"
        for n in t.unresolved do
          IO.println s!"note: {n}"
        -- An in-scope declaration that did not translate went unverified,
        -- so it is a tool error, reported with the reason.
        for (n, e) in t.skipped do
          IO.println s!"tool error: {n} was not translated, so it is not \
            verified: {e}"
        return (t.prog, t.skipped)
    match emit? with
    | some (outPath, lang) =>
      -- One program per width the module is verified at: `<file>` for a
      -- module of one width, `<file>.32` and `<file>.64` for one of either.
      -- `<file>` is not written then, so one from an earlier run is removed:
      -- a caller reading the path it passed must not find a stale program.
      if widths.length > 1 then
        if ← System.FilePath.pathExists outPath then IO.FS.removeFile outPath
      let mut skippedNames : List String := []
      for width in widths do
        let path := if widths.length > 1 then s!"{outPath}.{width}" else outPath
        let (prog, skips) ← translate width
        IO.FS.writeFile path (← lang.format prog)
        IO.println s!"wrote {lang.title} to {path}"
        for (n, _) in skips do
          unless skippedNames.contains n do skippedNames := skippedNames ++ [n]
      -- A file lacks the skipped declarations' bodies and obligations, so
      -- it is incomplete: the same tool error the verify path reports.
      unless skippedNames.isEmpty do
        exitInternalError s!"{skippedNames.length} declaration(s) not translated; \
          the {lang.dialect} written is incomplete"
      return
    | none => pure ()
    let mut failed := 0
    let mut broken := 0
    let mut total := 0
    -- Every declaration skipped at some width, each counted once however
    -- many widths skip it.
    let mut skippedNames : List String := []
    for width in widths do
      if widths.length > 1 then
        IO.println s!"=== arch: {width}-bit ==="
      let (prog, skips) ← translate width
      for (n, _) in skips do
        unless skippedNames.contains n do skippedNames := skippedNames ++ [n]
      -- A verifier exception is a solver crash or an encoding failure, not
      -- something the input can fix.
      let results ← try
          (Strata.Core.verifyProgram prog
              (options := { Core.VerifyOptions.quiet with
                            -- `<dir>/32` and `<dir>/64` at two widths,
                            -- so neither width's VCs overwrite the other's.
                            vcDirectory := vcDir?.map fun d =>
                              if widths.length > 1 then (⟨d⟩ : System.FilePath) / s!"{width}"
                              else ⟨d⟩,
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
    broken := broken + skippedNames.length
    IO.println s!"obligations: {total}, unproved: {failed}, tool errors: {broken}"
    unless broken == 0 do
      exitInternalError s!"{broken} tool error(s): declarations that were \
        not translated, or obligations that could not be encoded or \
        discharged"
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
