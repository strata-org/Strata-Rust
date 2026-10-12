/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataRustFrontEnd.SstReader
import StrataRustFrontEnd.SstToCore
import Strata.Languages.Core

/-! # VIR-SST → Strata Core, from real emissions

Each `fixtures/<name>.vir` is a *raw, unmodified* `verus --log vir-sst`
emission for `fixtures/<name>.rs` (regenerate with
`fixtures/regenerate-fixtures.sh`), and each pins one shape the reader and
translation must handle.

This test covers ingestion and translation only, so it needs no SMT
solver and runs as part of `lake build`. The verdict each fixture must get
is annotated in its source and checked by
`StrataRustFrontEndTestExtra/SstFixtureVerifyTest.lean`.

Every fixture must ingest completely and translate to Core that
typechecks. Beyond that, the translated Core interface of selected fixtures
is pinned below, which is where a reader or translation regression shows up
first. In every one of them there must be **no** `%typinv` axiom: a
sort-wide datatype invariant is inconsistent (Core datatypes are freely
generated over `int`) and would make every obligation pass vacuously.
Field ranges arrive as parameter preconditions (`*_range_*`) instead.
-/

open Strata.Verus
open Strata.Verus.Sst

namespace StrataTest.Verus.SstToCore

private def fixtureDir : System.FilePath :=
  "StrataRustFrontEndTest" / "fixtures"

/-- Ingest a fixture, keeping only its own crate's declarations (the
    emission also carries `vstd` broadcast lemmas). Verus names the crate
    after the source file. -/
private def ingest (name : String) : IO Sst.Krate := do
  let text ← IO.FS.readFile (fixtureDir / s!"{name}.vir")
  let (k, skipped) ← IO.ofExcept (Reader.krateLenient text)
  -- Every skip must be a vstd node: the fixture crate ingests completely.
  for { name := n, err, .. } in skipped do
    unless n.startsWith "vstd::" do
      throw (IO.userError s!"{name}: node failed to ingest: {n}: {err}")
  -- Datatypes are all kept: a type declaration carries no obligation, and
  -- a `vstd` type a fixture signature mentions must still be declared.
  return { datatypes := k.datatypes,
           functions := k.functions.filter (·.name.startsWith s!"{name}::") }

/-- Every fixture ingests, translates, and typechecks. Silent on success. -/
private def allFixtures : IO Unit := do
  let mut names : Array String := #[]
  for entry in ← fixtureDir.readDir do
    if entry.path.extension == some "vir" then
      if let some stem := entry.path.fileStem then names := names.push stem
  if names.isEmpty then throw (IO.userError s!"no fixtures under {fixtureDir}")
  for name in names.qsort (· < ·) do
    match ToCore.krate (← ingest name) 64 with
    | .error e => throw (IO.userError s!"{name}: translate error: {e}")
    | .ok (prog, notes) =>
      unless notes.isEmpty do
        throw (IO.userError s!"{name}: unexpected demotions: {notes}")
      if let .error m := Core.typeCheck .quiet prog then
        throw (IO.userError s!"{name}: typecheck error: {m}")

#guard_msgs in
#eval allFixtures

/-- The translated Core interface of a fixture crate. Type declarations
    are omitted, since they carry no obligations and every emission has
    nearly the same ones; everything else is listed. -/
private def summarize (name : String) : IO Unit := do
  match ToCore.krate (← ingest name) 64 with
  | .error e => IO.println s!"translate error: {e}"
  | .ok (prog, _) =>
    for d in prog.decls do
      match d with
      | .type _ _ => pure ()
      | .func f _ =>
        let body := if f.body.isSome then "defined" else "uninterpreted"
        IO.println s!"func {f.name.name} ({body})"
      | .proc p _ =>
        let ins := String.intercalate ", " (p.header.inputs.map (·.1.name))
        let outs := String.intercalate ", " (p.header.outputs.map (·.1.name))
        IO.println s!"proc {p.header.name.name} ({ins}) -> ({outs}) \
          pre={p.spec.preconditions.length} post={p.spec.postconditions.length}"
      | .ax a _ => IO.println s!"axiom {a.name}"
      | _ => IO.println "other decl"

/-! `bump_field` needs a field range precondition (`pre=2`): the overflow
check is stated over a selector application. -/

/--
info: proc bump_field.bump_field (p_x) -> (q_x) pre=2 post=1
-/
#guard_msgs in
#eval summarize "bump_field"

/-! The slice functions must take `Sequence int` parameters, and the vstd
functions their specs route through (`spec_slice_len`) must *not* show up
as uninterpreted stubs — that they are given the Core sequence meaning is
what connects a slice specification to a slice body. -/

/--
info: func vstd.slice.len_returns_clause_autospec (uninterpreted)
proc core.slice.impl&_0.len_inst7234033397272303261 (a0) -> (res) pre=0 post=0
proc slice_len.slice_len (s_x) -> (r_x) pre=0 post=2
-/
#guard_msgs in
#eval summarize "slice_len"

/-! `ext_eq` must use the reserved `verus_ext_eq`/`verus_ext_eq_deep`
functions, declared *uninterpreted*. -/

/--
info: func verus_ext_eq (uninterpreted)
func verus_ext_eq_deep (uninterpreted)
proc ext_eq.ext_eq (p_x, q_x, x_x, y_x) -> () pre=7 post=1
-/
#guard_msgs in
#eval summarize "ext_eq"

/-- The bodies of a fixture's own procedures, as Core text. -/
private def procedureBodies (name : String) : IO Unit := do
  match ToCore.krate (← ingest name) 64 with
  | .error e => IO.println s!"translate error: {e}"
  | .ok (prog, _) =>
    -- The type and function declarations come along because the formatter
    -- resolves constructors, selectors and calls through them.
    let keep := prog.decls.filter fun d =>
      match d with
      | .proc p _ => p.header.name.name.startsWith s!"{name}."
      | .type _ _ | .func _ _ => true
      | _ => false
    IO.println (toString (Strata.Core.formatProgram { decls := keep }))

/-! `incr` must take one `MutRef int` input and *no* output — a `&mut` is
the prophecy pair as a single value, and the SST caller threads the
prophecy itself, so there is no exit-value output. `caller` must declare
its borrow as one `MutRef int` local and pass it as one argument, which is
what `&mut` argument passing lowers to. -/

/--
info: program Core;

datatype MutRef (T : Type) {
  MutRef_MutRef(MutRef_cur : T, MutRef_fut : T)
};
datatype tuple_0 {
  tuple_0_tuple_0()
};
procedure mut_ref_call.incr (x_x : MutRef int)
spec {
  requires [mut_ref_call.incr_range_x_x]: int.le(0, MutRef..MutRef_cur!(x_x)) && int.le(MutRef..MutRef_cur!(x_x), 4294967295) && (int.le(0, MutRef..MutRef_fut!(x_x)) && int.le(MutRef..MutRef_fut!(x_x), 4294967295));
  requires [mut_ref_call.incr_requires_0]: int.lt(MutRef..MutRef_cur!(x_x), 100);
  ensures [mut_ref_call.incr_ensures_0]: MutRef..MutRef_fut!(x_x) == int.add(MutRef..MutRef_cur!(x_x), 1);
  } {
  var x_x_c : MutRef int := x_x;
  assert [assert]: int.le(0, int.add(MutRef..MutRef_cur!(x_x_c), 1)) && int.le(int.add(MutRef..MutRef_cur!(x_x_c), 1), 4294967295);
  assume [assume]: int.le(0, int.add(MutRef..MutRef_cur!(x_x_c), 1)) && int.le(int.add(MutRef..MutRef_cur!(x_x_c), 1), 4294967295);
  x_x_c := MutRef_MutRef(int.mod(int.add(MutRef..MutRef_cur!(x_x_c), 1), 4294967296), MutRef..MutRef_fut!(x_x_c));
  assume [assume]: MutRef..MutRef_fut!(x_x_c) == MutRef..MutRef_cur!(x_x_c);
};
procedure mut_ref_call.caller (no_pparam : int, out r_x : int)
spec {
  free ensures [mut_ref_call.caller_ret_range]: int.le(0, r_x) && int.le(r_x, 4294967295);
  ensures [mut_ref_call.caller_ensures_0]: r_x == 6;
  } {
  var tmp_p1 : (MutRef int);
  var tmp_p2 : (MutRef int);
  var y_s : int;
  y_s := 5;
  assume [assume]: int.le(0, MutRef..MutRef_cur!(tmp_p1)) && int.le(MutRef..MutRef_cur!(tmp_p1), 4294967295) && (int.le(0, MutRef..MutRef_fut!(tmp_p1)) && int.le(MutRef..MutRef_fut!(tmp_p1), 4294967295));
  assume [assume]: MutRef..MutRef_cur!(tmp_p1) == y_s;
  tmp_p2 := tmp_p1;
  y_s := MutRef..MutRef_fut!(tmp_p1);
  call mut_ref_call.incr(tmp_p2);
  r_x := y_s;
};
-/
#guard_msgs in
#eval procedureBodies "mut_ref_call"

/-! `shl_unsigned`/`shl_signed` must lower to `verus_bit_shl` and
`verus_bit_shl_signed` respectively, with the width taken from the `Shl`
node's own argument: the two sign-extension settings are different integer
functions, so one shared symbol would assert they agree. -/

/--
info: program Core;

datatype tuple_0 {
  tuple_0_tuple_0()
};
function verus_bit_bitand (w : int, x : int, y : int) : int;
function verus_bit_bitor (w : int, x : int, y : int) : int;
function verus_bit_bitxor (w : int, x : int, y : int) : int;
function verus_bit_shl (w : int, x : int, y : int) : int;
function verus_bit_shl_signed (w : int, x : int, y : int) : int;
function verus_bit_shr (w : int, x : int, y : int) : int;
procedure shl.shl_unsigned (x_x : int, y_x : int, out v_preturn_x : int)
spec {
  requires [shl.shl_unsigned_range_x_x]: int.le(0, x_x) && int.le(x_x, 4294967295);
  requires [shl.shl_unsigned_range_y_x]: int.le(0, y_x) && int.le(y_x, 4294967295);
  requires [shl.shl_unsigned_requires_0]: int.lt(y_x, 32);
  free ensures [shl.shl_unsigned_ret_range]: int.le(0, v_preturn_x) && int.le(v_preturn_x, 4294967295);
  } {
  assert [assert]: int.le(0, y_x) && int.lt(y_x, 32);
  assume [assume]: int.le(0, y_x) && int.lt(y_x, 32);
  v_preturn_x := verus_bit_shl(32, x_x, y_x);
};
procedure shl.shl_signed (x_x : int, y_x : int, out v_preturn_x : int)
spec {
  requires [shl.shl_signed_range_x_x]: int.le(int.neg(2147483648), x_x) && int.le(x_x, 2147483647);
  requires [shl.shl_signed_range_y_x]: int.le(0, y_x) && int.le(y_x, 4294967295);
  requires [shl.shl_signed_requires_0]: int.lt(y_x, 32);
  free ensures [shl.shl_signed_ret_range]: int.le(int.neg(2147483648), v_preturn_x) && int.le(v_preturn_x, 2147483647);
  } {
  assert [assert]: int.le(0, y_x) && int.lt(y_x, 32);
  assume [assume]: int.le(0, y_x) && int.lt(y_x, 32);
  v_preturn_x := verus_bit_shl_signed(32, x_x, y_x);
};
-/
#guard_msgs in
#eval procedureBodies "shl"

/-! `count_to` must carry a `loop_range_0` invariant alongside the source
`loop_inv_0`, restating the range that Core's loop elimination havocs. -/

/--
info: program Core;

datatype tuple_0 {
  tuple_0_tuple_0()
};
procedure while_loop.count_to (n_x : int, out r_x : int)
spec {
  requires [while_loop.count_to_range_n_x]: int.le(0, n_x) && int.le(n_x, 4294967295);
  requires [while_loop.count_to_requires_0]: int.lt(n_x, 1000);
  free ensures [while_loop.count_to_ret_range]: int.le(0, r_x) && int.le(r_x, 4294967295);
  ensures [while_loop.count_to_ensures_0]: r_x == n_x;
  } {
  var decrease_pinit0_p0 : int;
  var i_s : int;
  i_s := 0;
  while (int.lt(i_s, n_x))
  decreases int.sub(n_x, i_s)
  invariant [loop_inv_0]: int.le(i_s, n_x)
  invariant [loop_range_0]: int.le(0, i_s) && int.le(i_s, 4294967295)
  {
    assert [assert]: int.le(0, int.add(i_s, 1)) && int.le(int.add(i_s, 1), 4294967295);
    assume [assume]: int.le(0, int.add(i_s, 1)) && int.le(int.add(i_s, 1), 4294967295);
    i_s := int.mod(int.add(i_s, 1), 4294967296);
  }
  r_x := i_s;
};
-/
#guard_msgs in
#eval procedureBodies "while_loop"

/-! The lowering of a write to an l-value *path*: one Core assignment to
the variable at the path's root, rebuilding each enclosing constructor from
the innermost outward — including when a step of the path is the
dereference of a `&mut`. -/

/--
info: program Core;

datatype set_nested_field.Pair {
  set_nested_field.Pair_Pair(Pair_a : int, Pair_b : int)
};
datatype set_nested_field.Nested {
  set_nested_field.Nested_Nested(Nested_p : set_nested_field.Pair, Nested_n : int)
};
datatype tuple_0 {
  tuple_0_tuple_0()
};
procedure set_nested_field.set_nested_field (x_x : set_nested_field.Nested, out y_x : set_nested_field.Nested)
spec {
  requires [set_nested_field.set_nested_field_range_x_x]: int.le(0, set_nested_field.Pair..Pair_a!(set_nested_field.Nested..Nested_p!(x_x))) && int.le(set_nested_field.Pair..Pair_a!(set_nested_field.Nested..Nested_p!(x_x)), 4294967295) && (int.le(0, set_nested_field.Pair..Pair_b!(set_nested_field.Nested..Nested_p!(x_x))) && int.le(set_nested_field.Pair..Pair_b!(set_nested_field.Nested..Nested_p!(x_x)), 4294967295)) && (int.le(0, set_nested_field.Nested..Nested_n!(x_x)) && int.le(set_nested_field.Nested..Nested_n!(x_x), 4294967295));
  ensures [set_nested_field.set_nested_field_ensures_0]: set_nested_field.Pair..Pair_a!(set_nested_field.Nested..Nested_p!(y_x)) == 9;
  ensures [set_nested_field.set_nested_field_ensures_1]: set_nested_field.Pair..Pair_b!(set_nested_field.Nested..Nested_p!(y_x)) == set_nested_field.Pair..Pair_b!(set_nested_field.Nested..Nested_p!(x_x));
  ensures [set_nested_field.set_nested_field_ensures_2]: set_nested_field.Nested..Nested_n!(y_x) == set_nested_field.Nested..Nested_n!(x_x);
  } {
  var r_s : set_nested_field.Nested;
  r_s := x_x;
  r_s := set_nested_field.Nested_Nested(set_nested_field.Pair_Pair(9, set_nested_field.Pair..Pair_b!(set_nested_field.Nested..Nested_p!(r_s))), set_nested_field.Nested..Nested_n!(r_s));
  y_x := r_s;
};
-/
#guard_msgs in
#eval procedureBodies "set_nested_field"

/--
info: program Core;

datatype MutRef (T : Type) {
  MutRef_MutRef(MutRef_cur : T, MutRef_fut : T)
};
datatype set_field_through_ref.Pair {
  set_field_through_ref.Pair_Pair(Pair_a : int, Pair_b : int)
};
datatype tuple_0 {
  tuple_0_tuple_0()
};
procedure set_field_through_ref.set_field_through_ref (p_x : MutRef set_field_through_ref.Pair)
spec {
  requires [set_field_through_ref.set_field_through_ref_range_p_x]: int.le(0, set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_cur!(p_x))) && int.le(set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_cur!(p_x)), 4294967295) && (int.le(0, set_field_through_ref.Pair..Pair_b!(MutRef..MutRef_cur!(p_x))) && int.le(set_field_through_ref.Pair..Pair_b!(MutRef..MutRef_cur!(p_x)), 4294967295)) && (int.le(0, set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_fut!(p_x))) && int.le(set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_fut!(p_x)), 4294967295) && (int.le(0, set_field_through_ref.Pair..Pair_b!(MutRef..MutRef_fut!(p_x))) && int.le(set_field_through_ref.Pair..Pair_b!(MutRef..MutRef_fut!(p_x)), 4294967295)));
  requires [set_field_through_ref.set_field_through_ref_requires_0]: int.lt(set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_cur!(p_x)), 100);
  ensures [set_field_through_ref.set_field_through_ref_ensures_0]: set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_fut!(p_x)) == int.add(set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_cur!(p_x)), 1);
  ensures [set_field_through_ref.set_field_through_ref_ensures_1]: set_field_through_ref.Pair..Pair_b!(MutRef..MutRef_fut!(p_x)) == set_field_through_ref.Pair..Pair_b!(MutRef..MutRef_cur!(p_x));
  } {
  var p_x_c : MutRef set_field_through_ref.Pair := p_x;
  assert [assert]: int.le(0, int.add(set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1)) && int.le(int.add(set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1), 4294967295);
  assume [assume]: int.le(0, int.add(set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1)) && int.le(int.add(set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1), 4294967295);
  p_x_c := MutRef_MutRef(set_field_through_ref.Pair_Pair(int.mod(int.add(set_field_through_ref.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1), 4294967296), set_field_through_ref.Pair..Pair_b!(MutRef..MutRef_cur!(p_x_c))), MutRef..MutRef_fut!(p_x_c));
  assume [assume]: MutRef..MutRef_fut!(p_x_c) == MutRef..MutRef_cur!(p_x_c);
};
-/
#guard_msgs in
#eval procedureBodies "set_field_through_ref"

end StrataTest.Verus.SstToCore
