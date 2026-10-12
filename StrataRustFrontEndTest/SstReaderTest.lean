/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataRustFrontEnd.SstReader

/-! # Log-format changes are ingestion errors

A Verus release that renames a struct node or one of its fields must make
ingestion fail, not quietly skip every node that has the new shape: a
skipped function is a smaller verified set, and a skipped node of an
unrecognized kind might have been a function under a new name. Each case
below mutates a real emission the way such a release would.
-/

open Strata.Verus

namespace StrataTest.Verus.SstReader

private def fixture : IO String :=
  IO.FS.readFile ("StrataRustFrontEndTest" / "fixtures" / "mut_ref_call.vir")

/-- Ingest the fixture with `old` replaced by `new` everywhere. -/
private def ingestRenamed (old new : String) : IO Unit := do
  let text := (← fixture).replace old new
  match Sst.Reader.krateLenient text with
  | .error e => IO.println s!"error: {e}"
  | .ok (k, _) => IO.println s!"ingested {k.functions.length} functions"

/-- info: ingested 2 functions -/
#guard_msgs in
#eval ingestRenamed "" ""

/-- info: error: vstd::function::axiom_fn_mut_call_requires: unknown top-level node FunctionSst2 -/
#guard_msgs in
#eval ingestRenamed "(FunctionSst " "(FunctionSst2 "

/-- info: error: tuple%0: unknown top-level node Datatype2 -/
#guard_msgs in
#eval ingestRenamed "(Datatype :name" "(Datatype2 :name"

/-- info: error: mut_ref_call::incr: expected FuncCheckSst, got FuncCheckSst2 -/
#guard_msgs in
#eval ingestRenamed "(FuncCheckSst " "(FuncCheckSst2 "

/-- info: error: vstd::function::axiom_fn_mut_call_requires: FunctionSst: missing :ret field -/
#guard_msgs in
#eval ingestRenamed ":ret " ":outer_ret "

/-- info: error: trait2: unknown top-level node trait2 -/
#guard_msgs in
#eval ingestRenamed "(trait " "(trait2 "

end StrataTest.Verus.SstReader
