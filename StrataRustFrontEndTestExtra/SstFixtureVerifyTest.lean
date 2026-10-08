/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataRustFrontEnd.SstReader
import StrataRustFrontEnd.SstToCore
import Strata.Languages.Core

/-! ## End-to-end: every obligation of the SST fixture crate is proved

Ingests the checked-in `verus --log vir-sst` emission
(`StrataRustFrontEndTest/fixtures/sst-fixtures-sst.vir`), translates
it to Strata Core and discharges every proof obligation — the same path
`StrataVerusIngest` takes. It lives here rather than under
`StrataRustFrontEndTest/` because it needs `cvc5`/`z3` on `PATH`.

`StrataRustFrontEndTest/SstToCoreTest.lean` pins the *translated
interface* of the same fixture; this test pins the part that matters most,
namely that Verus's own verdict on the same file is reproduced through
Strata. A regression that quietly weakens an obligation — an assumption
where an assertion belongs, a dropped range invariant, an uncut dead path
— shows up here as an unproved obligation.

TODO: flesh out test framework and have real tests that aren't meant to pass
-/

open Strata.Verus
open Strata.Verus.Sst

private def check : IO Unit := do
  let path : System.FilePath :=
    "StrataRustFrontEndTest" / "fixtures" / "sst-fixtures-sst.vir"
  let contents ← IO.FS.readFile path
  let (k, skipped) ← IO.ofExcept (Reader.krateLenient contents)
  for { name, err, .. } in skipped do
    unless name.startsWith "vstd::" do
      throw (IO.userError s!"fixture node failed to ingest: {name}: {err}")
  -- Nothing is filtered: this test exists to reproduce what
  -- `StrataVerusIngest` does on the same file, and the fixture's specs
  -- depend on the `vstd` declarations the emission carries (the slice
  -- items route `s.len()` through `vstd::slice::spec_slice_len`).
  let (prog, notes) ← IO.ofExcept (ToCore.krate k 64)
  unless notes.isEmpty do
    throw (IO.userError s!"unexpected demotions: {notes}")
  -- The verifier chatters about internal label clashes on the way; the
  -- streams are isolated so this test pins its own summary rather than
  -- Core's diagnostics.
  let (_, results) ← IO.FS.withIsolatedStreams
    ((Strata.Core.verifyProgram prog
        (options := { Core.VerifyOptions.quiet with
                      removeIrrelevantAxioms := .Off })).toIO
      (fun e => IO.Error.userError e))
  let mut failed := 0
  for r in results do
    match r.outcome with
    | .ok o =>
      unless o.isPass do
        failed := failed + 1
        IO.println s!"NOT PROVED: {r.obligation.label}"
    | .error e =>
      failed := failed + 1
      IO.println s!"VC error at {r.obligation.label}: {repr e}"
  IO.println s!"obligations: {results.size}, unproved: {failed}"

/-- info: obligations: 38, unproved: 0 -/
#guard_msgs in
#eval check
