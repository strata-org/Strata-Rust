/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import StrataDDM
import StrataDDM.BuiltinDialects

/-! ## End-to-end: every SST fixture gets its annotated verdict

Each `StrataRustFrontEndTest/fixtures/<name>.rs` declares the verdict
`StrataVerusIngest` must reach on its emission `<name>.vir`, a member of
`fixtures/logs.tar.xz`, in a header line

    // expect: proved | unproved | tool-error | unsupported (<n> obligations)

which is the exit code (0, 2, 3 or 4 respectively) of the shared scheme in
`StrataRustFrontEnd/Cli.lean`, and the number of obligations the run must
report, so that a procedure that stops producing checks is noticed even
when the others still decide the verdict. A fixture may also require text
in the run's output (stdout or stderr), one `// expect-output: <text>` line
each -- what a `tool-error` fixture needs, since a tool error decides the
exit code whatever the rest of the module did -- and give the flags to run
with in a `// run-args: <args>` line. A run at both widths (a module
whose `arch_word_bits` is `Either32Or64`) prints each width's results in
an `=== arch: <n>-bit ===` section. An `expect-output:` line must then
match at every width: in each section, or in the text the run prints once
for both (before the first section, from the `obligations:` summary on,
and stderr). So a failure a negative fixture expects is still caught if it
regresses to one width. Text for one width's section alone is a
`// expect-output (<n>-bit): <text>` line. Each `proved` and `unproved` fixture
is also run with `--only` on each of its functions (`checkOnly`), and `--emit-core` is
checked to write one program per width (`checkEmitCore`), one that Core reads
back (`checkEmitReadsBack`), `--emit-boole` to write
the same programs under a Boole header (`checkEmitBoole`), and `--vc-dir`
to store each width's VCs apart (`checkVcDir`). This test runs the built executable on
every fixture — the exact path a user takes, including the CLI's pruning
and skip handling — and fails on any other exit code. It lives here rather
than under `StrataRustFrontEndTest/` because it needs `cvc5`/`z3` on
`PATH`.

The `proved` fixtures reproduce Verus's own verdict; the `unproved` ones
are what catch a regression that quietly weakens an obligation — an
assumption where an assertion belongs, a dropped range invariant, an uncut
dead path, an inconsistent axiom — which would otherwise make everything
pass.
-/

private def fixtureDir : System.FilePath :=
  "StrataRustFrontEndTest" / "fixtures"

/-- Where the fixture logs are extracted to: the CLI reads a file, and the
    logs are stored as members of `fixtures/logs.tar.xz`. -/
private def logDir : System.FilePath := ".lake" / "build" / "fixture-logs"

private def ingestExe : System.FilePath :=
  ".lake" / "build" / "bin" / "StrataVerusIngest"

/-- The exit code an `expect:` verdict stands for. -/
private def exitCodeOf : String → Option UInt32
  | "proved" => some 0
  | "unproved" => some 2
  | "tool-error" => some 3
  | "unsupported" => some 4
  | _ => none

/-- The verdict a fixture source declares, and the number of obligations
    its run must report, from `// expect: <verdict> (<n> obligations)`; the
    count is optional. -/
private def expectedVerdictCount (src : System.FilePath) : IO (String × Option Nat) := do
  let lines := (← IO.FS.readFile src).splitOn "\n"
  match lines.filterMap (fun l => (l.dropPrefix? "// expect:").map (·.toString.trimAscii.toString)) with
  | [line] =>
    let (v, count) := match line.splitOn " (" with
      | [v, rest] => (v, ((rest.dropSuffix? " obligations)").map (·.toString)).bind String.toNat?)
      | _ => (line, none)
    if (exitCodeOf v).isSome then return (v, count)
    throw (IO.userError s!"{src}: unknown verdict `{line}`")
  | [] => throw (IO.userError s!"{src}: no `// expect:` line")
  | _ => throw (IO.userError s!"{src}: more than one `// expect:` line")

/-- The verdict a fixture source declares. -/
private def expectedVerdict (src : System.FilePath) : IO String :=
  (·.1) <$> expectedVerdictCount src

/-- The width of an `=== arch: <n>-bit ===` header line, which a run at
    both widths prints before each width's results (`Cli.lean`). -/
private def archHeader? (l : String) : Option String :=
  (l.dropPrefix? "=== arch: ").bind fun r => (r.dropSuffix? "-bit ===").map (·.toString)

/-- A run's stdout split by width: the text printed once for every width
    (before the first `=== arch: <n>-bit ===` header, and from the
    `obligations:` summary on), and each width's section, by width. No
    sections for a run at one width, which prints no header. -/
private def widthSections (stdout : String) : String × List (String × String) := Id.run do
  let mut common := ""
  let mut sections : Array (String × String) := #[]
  let mut inSection := false
  for l in stdout.splitOn "\n" do
    if let some w := archHeader? l then
      sections := sections.push (w, "")
      inSection := true
    else
      if l.startsWith "obligations: " then inSection := false
      if inSection then
        sections := sections.modify (sections.size - 1) fun (w, t) => (w, t ++ l ++ "\n")
      else common := common ++ l ++ "\n"
  return (common, sections.toList)

/-- Run the executable on one fixture; `none` if it gets its verdict,
    otherwise a report of what happened instead. -/
private def checkFixture (name : String) : IO (Option String) := do
  let (expected, count) ← expectedVerdictCount (fixtureDir / s!"{name}.rs")
  let vir := logDir / s!"{name}.vir"
  unless ← vir.pathExists do
    return some s!"{name}: no {name}.vir in logs.tar.xz; run regenerate-fixtures.sh"
  let src ← IO.FS.readFile (fixtureDir / s!"{name}.rs")
  -- `// run-args: <args>`: flags to run with, for a fixture about one
  -- (`--only`, say).
  let extra := (src.splitOn "\n").filterMap (fun l =>
      (l.dropPrefix? "// run-args:").map (·.toString.trimAscii.toString))
    |>.flatMap (fun a => (a.splitOn " ").filter (!·.isEmpty))
  let out ← IO.Process.output
    { cmd := ingestExe.toString, args := #[vir.toString] ++ extra.toArray }
  -- `// expect-output: <text>` lines: text the run must print, for a
  -- fixture whose exit code alone does not say enough (a tool error
  -- exits 3 whatever the rest of the module did).
  let wanted := (src.splitOn "\n").filterMap
    fun l => (l.dropPrefix? "// expect-output:").map (·.toString.trimAscii.toString)
  -- Notes go to stdout and some diagnostics (a skipped in-scope function
  -- under `--only`) to stderr, so both are searched. Call elimination's
  -- assertion labels are compared without the `$__` that newer Strata puts
  -- before them (`$__callElimAssert_…`), so the fixtures hold with either.
  -- TODO: once this package builds against a Strata with the `$__` labels, write
  -- them in the fixtures and drop this replacement and the one in `obligationKey`.
  let stdout := out.stdout.replace "$__callElimAssert_" "callElimAssert_"
  let stderr := out.stderr.replace "$__callElimAssert_" "callElimAssert_"
  let output := stdout ++ stderr
  let (common, sections) := widthSections stdout
  let has := fun (text sub : String) => (text.splitOn sub).length > 1
  -- At two widths, each must print it: in its section or the common text.
  let missing := wanted.flatMap fun w =>
    if sections.isEmpty then
      if has output w then [] else [w]
    else
      sections.filterMap fun (width, sec) =>
        if has (common ++ stderr) w || has sec w then none
        else some s!"{w} ({width}-bit)"
  -- `// expect-output (<n>-bit): <text>` lines: text the run must print in
  -- its `=== arch: <n>-bit ===` section, for a fixture verified at both
  -- widths whose result differs between them.
  let wantedAt := (src.splitOn "\n").filterMap fun l =>
    (l.dropPrefix? "// expect-output (").bind fun r =>
      match r.toString.splitOn "-bit):" with
      | [w, text] => some (w, text.trimAscii.toString)
      | _ => none
  let missing := missing ++ wantedAt.filterMap fun (w, text) =>
    match sections.lookup w with
    | some sec => if has sec text then none else some s!"{text} ({w}-bit)"
    | none => some s!"{text} (no {w}-bit section)"
  -- `(<n> obligations)`: the run's own count, so a procedure that stops
  -- producing checks is noticed while the others still decide the verdict.
  let countOk := match count with
    | none => true
    | some n => (out.stdout.splitOn s!"obligations: {n},").length > 1
  if some out.exitCode == exitCodeOf expected && missing.isEmpty && countOk then return none
  unless missing.isEmpty do
    return some s!"{name}: output lacks {missing}:\n{output}"
  unless countOk do
    return some s!"{name}: expected {count.getD 0} obligations:\n{out.stdout}"
  -- The per-obligation lines and the summary say why; the skip notes for
  -- the `vstd` nodes every emission carries do not.
  let relevant := (out.stdout.splitOn "\n" ++ out.stderr.splitOn "\n").filter
    fun l => !l.isEmpty && !l.startsWith "note: skipped vstd::"
  return some s!"{name}: expected {expected}, got exit code {out.exitCode}\n  \
    {String.intercalate "\n  " relevant}"

/-- An obligation's key, its width, label and location, from the width
    section it is in (`""` for a run at one width) and the text after a
    result line's prefix (`Cli.lean`). The width keeps a run at both
    widths from counting one width's result for the other. -/
private def obligationKey (width r : String) : String :=
  -- The span is `file:line:col: line:col`, so the label and location are
  -- the first two `: `-separated parts; a VC error's message follows.
  let key := String.intercalate ": " ((r.splitOn ": ").take 2)
  -- Two kinds of label carry a number counted over the whole program, which
  -- differs between a full run and an `--only` one, so they are compared
  -- without it; the location says which call or loop it is:
  -- * call elimination's assertions end in a counter
  --   (`callElimAssert_<callee>_requires_0_14`, `$__callElimAssert_…` in newer
  --   Strata, which is compared without the `$__`);
  -- * loop elimination's name the loop by its number in the program
  --   (`insertLoopInvAssert_entry_invariant_loop_1_0_loop_inv_0`, the
  --   invariant's own index following).
  match key.splitOn " at " with
  | label :: loc =>
    -- TODO: drop with the replacement in `checkFixture` (see there).
    let label := ((label.dropPrefix? "$__callElimAssert_").map
      (s!"callElimAssert_{·}")).getD label
    let label :=
      if label.startsWith "callElimAssert_" then
        let parts := label.splitOn "_"
        match parts.getLast? with
        | some n => if n.all Char.isDigit then String.intercalate "_" parts.dropLast
                    else label
        | none => label
      else if label.startsWith "insertLoopInvAssert_" then
        match label.splitOn "_loop_" with
        | first :: next :: rest =>
          let next := String.mk (next.toList.dropWhile Char.isDigit)
          String.intercalate "_loop_" ((first ++ "_loop" ++ next) :: rest)
        | _ => label
      else label
    s!"{width}{String.intercalate " at " (label :: loc)}"
  | [] => s!"{width}{key}"

/-- A run's result lines, each with the width section it is in: `""` for a
    run at one width, `"<n>-bit: "` under an `=== arch: <n>-bit ===`
    header. -/
private def resultLines (stdout : String) : List (String × String) := Id.run do
  let mut width := ""
  let mut lines : Array (String × String) := #[]
  for l in stdout.splitOn "\n" do
    if let some w := archHeader? l then width := s!"{w}-bit: "
    else lines := lines.push (width, l)
  return lines.toList

/-- The obligations a run leaves unproved, by key: `NOT PROVED: <label> at
    <span>`, and `VC error at <label> at <span>: <error>` for a timeout or
    an encoding failure. -/
private def unprovedObligations (stdout : String) : List String :=
  (resultLines stdout).filterMap fun (w, l) =>
    ((l.dropPrefix? "NOT PROVED: ").orElse fun _ => l.dropPrefix? "VC error at ").map
      (obligationKey w ·.toString)

/-- The obligations a run proves, by key (`proved: <label> at <span>`). -/
private def provedObligations (stdout : String) : List String :=
  (resultLines stdout).filterMap fun (w, l) =>
    (l.dropPrefix? "proved: ").map (obligationKey w ·.toString)

/-- `--only <f>` for each of a fixture's own functions. `--only` narrows
    what is verified but must not change what a kept function may rely on
    (impl members reached through witnesses, function items, inherited
    contracts), so:

    * for a `proved` fixture, every run must prove too;
    * for an `unproved` one, the full run must reach that verdict with at
      least one obligation left unproved, and then no run may prove an
      obligation the full run does not: by key, no run proves more of them
      than the full run does. A run that assumed more than the full run (a
      demoted trait method's `default_ensures`, say) would. Counted per run
      and per key, because `--only` takes a prefix, so one obligation can
      appear in several runs, and several obligations can share a label and
      location (`for_range_wrong`'s timed-out assert, at a span where the
      full run also proves two). Each obligation the full run leaves
      unproved must also be left unproved by some run.

    `none` if that holds. -/
private def checkOnly (name : String) : IO (Option String) := do
  let src ← IO.FS.readFile (fixtureDir / s!"{name}.rs")
  let verdict ← expectedVerdict (fixtureDir / s!"{name}.rs")
  if (verdict != "proved" && verdict != "unproved") ||
      (src.splitOn "// run-args:").length > 1 then return none
  let vir := (logDir / s!"{name}.vir").toString
  -- The module's own functions, from the ingestion summary.
  let summary ← IO.Process.output
    { cmd := ingestExe.toString, args := #[vir, "--parse-only"] }
  let fns := (summary.stdout.splitOn "\n").filterMap fun l =>
    match (l.splitOn " ") with
    | _mode :: "fn" :: fn :: _ =>
      if fn.startsWith s!"{name}::" then some fn else none
    | _ => none
  let mut bad : Array String := #[]
  let mut unproved : List String := []
  let mut runs : Array (String × List String) := #[]
  for fn in fns.eraseDups do
    let out ← IO.Process.output
      { cmd := ingestExe.toString, args := #[vir, "--only", fn] }
    -- A proved fixture's runs must prove; an unproved one's must at least
    -- reach a verdict, or their unproved count says nothing.
    if (verdict == "proved" && out.exitCode != 0) ||
        (verdict == "unproved" && out.exitCode != 0 && out.exitCode != 2) then
      bad := bad.push s!"{fn} (exit code {out.exitCode})"
    unproved := unproved ++ unprovedObligations out.stdout
    runs := runs.push (fn, provedObligations out.stdout)
  unless bad.isEmpty do
    return some s!"{name}: --only gets no verdict, or not the full run's, on {bad.toList}"
  if verdict == "proved" then return none
  let full ← IO.Process.output { cmd := ingestExe.toString, args := #[vir] }
  let fullUnproved := unprovedObligations full.stdout
  if full.exitCode != 2 || fullUnproved.isEmpty then
    return some s!"{name}: the full run leaves nothing unproved to compare against \
      (exit code {full.exitCode})"
  let fullProved := provedObligations full.stdout
  let count := fun (xs : List String) (k : String) => (xs.filter (· == k)).length
  let mut wrong : Array String := #[]
  for (fn, proved) in runs do
    for k in proved.eraseDups do
      if count proved k > count fullProved k then
        wrong := wrong.push s!"{k} (under --only {fn})"
  unless wrong.isEmpty do
    return some s!"{name}: --only proves what the full run does not: {wrong.toList}"
  let missed := fullUnproved.filter (!unproved.contains ·)
  return if missed.isEmpty then none
    else some s!"{name}: --only leaves no run with these unproved: {missed}"

/-- `--emit-core <file>` writes one program per width the module is
    verified at: `<file>.32` and `<file>.64` for `arch_either_wrong`
    (`Either32Or64`), different programs, removing a stale `<file>` from an
    earlier run, and `<file>` alone for `arch_32` (`Exactly(32)`). `none`
    if so. -/
private def checkEmitCore : IO (Option String) := do
  let dir : System.FilePath := ".lake" / "build" / "emit-core-widths"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let emit := fun (name : String) => do
    let out := (dir / s!"{name}.core").toString
    let args := #[(logDir / s!"{name}.vir").toString, "--emit-core", out]
    let r ← IO.Process.output { cmd := ingestExe.toString, args }
    return (r, out)
  let written := fun (out : String) =>
    [out, s!"{out}.32", s!"{out}.64"].filterM (System.FilePath.pathExists ⟨·⟩)
  IO.FS.writeFile (dir / "arch_either_wrong.core") "stale\n"
  let (either, out) ← emit "arch_either_wrong"
  let files ← written out
  unless either.exitCode == 0 && files == [s!"{out}.32", s!"{out}.64"] do
    return some s!"arch_either_wrong: --emit-core exited with {either.exitCode} and \
      wrote {files}, not {out}.32 and {out}.64:\n{either.stdout}{either.stderr}"
  unless (either.stdout.splitOn s!"wrote Strata Core to {out}.32\n").length > 1 &&
      (either.stdout.splitOn s!"wrote Strata Core to {out}.64\n").length > 1 do
    return some s!"arch_either_wrong: --emit-core does not report both files:\n{either.stdout}"
  if (← IO.FS.readFile s!"{out}.32") == (← IO.FS.readFile s!"{out}.64") then
    return some s!"arch_either_wrong: the 32- and 64-bit Core programs are the same"
  let (exact, out) ← emit "arch_32"
  let files ← written out
  unless exact.exitCode == 0 && files == [out] do
    return some s!"arch_32: --emit-core exited with {exact.exitCode} and wrote {files}, \
      not {out} alone:\n{exact.stdout}{exact.stderr}"
  return none

/-- Core reads back the program `--emit-core` writes. Checked on
    `external_trait_extension`, whose program applies a datatype's tester:
    a function Core's grammar names after the datatype's declaration, so a
    tester the translation names otherwise is not found. `none` if so. -/
private def checkEmitReadsBack : IO (Option String) := do
  let dir : System.FilePath := ".lake" / "build" / "emit-reads-back"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let name := "external_trait_extension"
  let out := (dir / s!"{name}.core").toString
  let args := #[(logDir / s!"{name}.vir").toString, "--emit-core", out]
  let r ← IO.Process.output { cmd := ingestExe.toString, args }
  unless r.exitCode == 0 do
    return some s!"{name}: --emit-core exited with {r.exitCode}:\n{r.stdout}{r.stderr}"
  let dialects := StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, Strata.Core]
  let fm ← StrataDDM.DialectFileMap.new dialects
  for width in [".32", ".64"] do
    let path := s!"{out}{width}"
    let text ← IO.FS.readFile path
    unless (text.splitOn "..is").length > 1 do
      return some s!"{name}: {path} applies no tester, so it does not check how one is named"
    try
      match ← StrataDDM.readStrataText fm path text.toUTF8 with
      | .program _ => pure ()
      | .dialect _ => return some s!"{name}: {path} reads back as a dialect"
    catch e =>
      return some s!"{name}: Core does not read {path} back:\n{e}"
  return none

/-- `--emit-boole <file>` writes, for every width, the program `--emit-core`
    writes, with the header `program Boole;` in place of `program Core;`,
    and reports each file as `wrote Boole to <path>`. Checked on
    `arch_either_wrong` (two widths) and `arch_32` (one). `none` if so. -/
private def checkEmitBoole : IO (Option String) := do
  let dir : System.FilePath := ".lake" / "build" / "emit-boole"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  for (name, suffixes) in [("arch_either_wrong", [".32", ".64"]), ("arch_32", [""])] do
    let log := (logDir / s!"{name}.vir").toString
    let core := (dir / s!"{name}.core").toString
    let boole := (dir / s!"{name}.boole").toString
    let c ← IO.Process.output { cmd := ingestExe.toString, args := #[log, "--emit-core", core] }
    let b ← IO.Process.output { cmd := ingestExe.toString, args := #[log, "--emit-boole", boole] }
    unless c.exitCode == 0 && b.exitCode == 0 do
      return some s!"{name}: --emit-core exited with {c.exitCode} and --emit-boole with \
        {b.exitCode}:\n{b.stdout}{b.stderr}"
    for s in suffixes do
      unless (b.stdout.splitOn s!"wrote Boole to {boole}{s}\n").length > 1 do
        return some s!"{name}: --emit-boole does not report {boole}{s}:\n{b.stdout}"
      let coreText ← IO.FS.readFile s!"{core}{s}"
      let booleText ← IO.FS.readFile s!"{boole}{s}"
      let expected := "program Boole;" ++ toString (coreText.drop "program Core;".length)
      unless coreText.startsWith "program Core;" && booleText == expected do
        return some s!"{name}: {boole}{s} is not the Core program under a Boole header"
  let args := #[(logDir / "arch_32.vir").toString, "--emit-core", (dir / "x").toString,
    "--emit-boole", (dir / "y").toString]
  let both ← IO.Process.output { cmd := ingestExe.toString, args }
  unless both.exitCode == 1 do
    return some s!"--emit-core with --emit-boole exited with {both.exitCode}, not 1"
  return none

/-- `--vc-dir <dir>` on `arch_either_wrong` (`Either32Or64`) stores each
    width's VCs in a subdirectory of its own: `<dir>/32` holds the VC of
    the assert at line 17, which fails only at 32 bits, and `<dir>/64` the
    one at line 21, which fails only at 64. In one directory for both, the
    64-bit VCs would overwrite the 32-bit ones of the same name. A VC
    names its obligation's span in a `(set-info :file "<span>")` line.
    `none` if so. -/
private def checkVcDir : IO (Option String) := do
  let dir : System.FilePath := ".lake" / "build" / "vc-dir-widths"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  let args := #[(logDir / "arch_either_wrong.vir").toString, "--vc-dir", dir.toString]
  let r ← IO.Process.output { cmd := ingestExe.toString, args }
  unless r.exitCode == 2 do
    return some s!"arch_either_wrong: --vc-dir run exited with {r.exitCode}:\n{r.stdout}{r.stderr}"
  -- The VC in `d` for the obligation at line `line`, if there is one.
  let vcAt := fun (d : System.FilePath) (line : Nat) => do
    let mut found : Option String := none
    if ← d.pathExists then
      for e in ← d.readDir do
        if e.path.extension == some "smt2" then
          let text ← IO.FS.readFile e.path
          if (text.splitOn s!"(set-info :file \"arch_either_wrong.rs:{line}:").length > 1 then
            found := some text
    return found
  let mut missing : Array String := #[]
  for (w, line) in [("32", 17), ("64", 21)] do
    if (← vcAt (dir / w) line).isNone then missing := missing.push s!"{w}/ line {line}"
  unless missing.isEmpty do
    return some s!"arch_either_wrong: --vc-dir {dir} lacks the VCs at {missing.toList}"
  for e in ← dir.readDir do
    if e.path.extension == some "smt2" then
      return some s!"arch_either_wrong: --vc-dir writes {e.path} outside the width subdirectories"
  return none

private def check : IO Unit := do
  -- Extracted afresh, so a log removed from the archive is not run from a
  -- previous extraction.
  if ← logDir.pathExists then IO.FS.removeDirAll logDir
  IO.FS.createDirAll logDir
  let archive := (fixtureDir / "logs.tar.xz").toString
  let out ← IO.Process.output
    { cmd := "tar", args := #["-xf", archive, "-C", logDir.toString] }
  unless out.exitCode == 0 do
    throw (IO.userError s!"cannot extract the fixture logs: {out.stderr}")
  -- Every log has a source, and every source a log (`checkFixture`).
  for entry in ← logDir.readDir do
    if let some n := entry.fileName.dropSuffix? ".vir" then
      unless ← (fixtureDir / s!"{n}.rs").pathExists do
        throw (IO.userError s!"{n}.vir in logs.tar.xz has no source {n}.rs")
  let mut names : Array String := #[]
  for entry in ← fixtureDir.readDir do
    if let some stem := entry.path.fileStem then
      if entry.path.extension == some "rs" then names := names.push stem
  if names.isEmpty then
    throw (IO.userError s!"no fixtures found under {fixtureDir}")
  let tasks ← names.qsort (· < ·) |>.mapM fun n => IO.asTask (checkFixture n)
  let mut failures : Array String := #[]
  for t in tasks do
    if let some f ← IO.ofExcept t.get then failures := failures.push f
  unless failures.isEmpty do
    throw (IO.userError s!"{failures.size} of {names.size} fixture(s) \
      did not get their verdict:\n{String.intercalate "\n" failures.toList}")
  if let some f ← checkEmitCore then throw (IO.userError f)
  if let some f ← checkEmitReadsBack then throw (IO.userError f)
  if let some f ← checkEmitBoole then throw (IO.userError f)
  if let some f ← checkVcDir then throw (IO.userError f)
  let onlyTasks ← names.qsort (· < ·) |>.mapM fun n => IO.asTask (checkOnly n)
  let mut onlyFailures : Array String := #[]
  for t in onlyTasks do
    if let some f ← IO.ofExcept t.get then onlyFailures := onlyFailures.push f
  unless onlyFailures.isEmpty do
    throw (IO.userError s!"{onlyFailures.size} fixture(s) get a different \
      verdict function by function under --only:\n\
      {String.intercalate "\n" onlyFailures.toList}")

#guard_msgs in
#eval check
