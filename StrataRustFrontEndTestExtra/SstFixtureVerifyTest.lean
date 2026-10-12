/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-! ## End-to-end: every SST fixture gets its annotated verdict

Each `StrataRustFrontEndTest/fixtures/<name>.rs` declares the verdict
`StrataVerusIngest` must reach on its emission `<name>.vir`, in a header
line

    // expect: proved | unproved | unsupported

which is the exit code (0, 2 or 4 respectively) of the shared scheme in
`StrataRustFrontEnd/Cli.lean`. This test runs the built executable on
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

private def ingestExe : System.FilePath :=
  ".lake" / "build" / "bin" / "StrataVerusIngest"

/-- The exit code an `expect:` verdict stands for. -/
private def exitCodeOf : String → Option UInt32
  | "proved" => some 0
  | "unproved" => some 2
  | "unsupported" => some 4
  | _ => none

/-- The verdict a fixture source declares. -/
private def expectedVerdict (src : System.FilePath) : IO String := do
  let lines := (← IO.FS.readFile src).splitOn "\n"
  match lines.filterMap (fun l => (l.dropPrefix? "// expect:").map (·.toString.trimAscii.toString)) with
  | [v] =>
    if (exitCodeOf v).isSome then return v
    throw (IO.userError s!"{src}: unknown verdict `{v}`")
  | [] => throw (IO.userError s!"{src}: no `// expect:` line")
  | _ => throw (IO.userError s!"{src}: more than one `// expect:` line")

/-- Run the executable on one fixture; `none` if it gets its verdict,
    otherwise a report of what happened instead. -/
private def checkFixture (name : String) : IO (Option String) := do
  let expected ← expectedVerdict (fixtureDir / s!"{name}.rs")
  let vir := fixtureDir / s!"{name}.vir"
  unless ← vir.pathExists do
    return some s!"{name}: no {vir}; run regenerate-fixtures.sh"
  let out ← IO.Process.output { cmd := ingestExe.toString, args := #[vir.toString] }
  if some out.exitCode == exitCodeOf expected then return none
  -- The per-obligation lines and the summary say why; the skip notes for
  -- the `vstd` nodes every emission carries do not.
  let relevant := (out.stdout.splitOn "\n" ++ out.stderr.splitOn "\n").filter
    fun l => !l.isEmpty && !l.startsWith "note: skipped vstd::"
  return some s!"{name}: expected {expected}, got exit code {out.exitCode}\n  \
    {String.intercalate "\n  " relevant}"

private def check : IO Unit := do
  let mut names : Array String := #[]
  for entry in ← fixtureDir.readDir do
    if let some stem := entry.path.fileStem then
      match entry.path.extension with
      | some "rs" => names := names.push stem
      | some "vir" =>
        unless ← (fixtureDir / s!"{stem}.rs").pathExists do
          throw (IO.userError s!"{entry.path} has no source {stem}.rs")
      | _ => pure ()
  if names.isEmpty then
    throw (IO.userError s!"no fixtures found under {fixtureDir}")
  let tasks ← names.qsort (· < ·) |>.mapM fun n => IO.asTask (checkFixture n)
  let mut failures : Array String := #[]
  for t in tasks do
    if let some f ← IO.ofExcept t.get then failures := failures.push f
  unless failures.isEmpty do
    throw (IO.userError s!"{failures.size} of {names.size} fixture(s) \
      did not get their verdict:\n{String.intercalate "\n" failures.toList}")

#guard_msgs in
#eval check
