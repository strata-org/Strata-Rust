/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataVerusFrontEnd.SstReader
import StrataVerusFrontEnd.SstToCore
import Strata.Languages.Core

/-! # VIR-SST → Strata Core, from a real emission

`fixtures/sst-fixtures-sst.vir` is a *raw, unmodified* `verus --log
vir-sst` emission for `fixtures/sst-fixtures.rs` (regenerate both with
`fixtures/regenerate-fixtures.sh`). 

This test covers ingestion and translation only, so it needs no SMT
solver and runs as part of `lake build`. The end-to-end obligation check
is `StrataTestExtra/Languages/Verus/SstFixtureVerifyTest.lean`.

Each fixture item pins one shape (see the doc comments in
`sst-fixtures.rs`); the summary below is the translated Core interface,
which is where a reader or translation regression shows up first:

- `incr` must take one `MutRef int` input and *no* output — a `&mut` is
  the prophecy pair as a single value, and the SST caller threads the
  prophecy itself, so there is no exit-value output;
- `caller` must declare its borrow as one `MutRef int` local and pass it
  as one argument, which is what `&mut` argument passing lowers to;
- `shl_unsigned`/`shl_signed` must lower to `verus_bit_shl` and
  `verus_bit_shl_signed` respectively, with the width taken from the `Shl`
  node's own argument: the two sign-extension settings are different
  integer functions, so one shared symbol would assert they agree;
- `count_to` must carry a `loop_range_0` invariant alongside the source
  `loop_inv_0`, restating the range that Core's loop elimination havocs;
- `sq_nonneg`'s `by(nonlinear_arith)` must become a separate
  `verus_nl_query_*` procedure whose *ensures* is the obligation (an
  earlier version assumed the goal as a hypothesis, making it vacuous);
- the `slice_*` trio must take `Sequence int` parameters, and the vstd
  functions their specs route through (`spec_slice_len`) must *not* show
  up as uninterpreted stubs — that they are given the Core sequence
  meaning is what connects a slice specification to a slice body;
- `ext_eq` must use the reserved `verus_ext_eq`/`verus_ext_eq_deep`
  functions, declared *uninterpreted*;
- there must be **no** `%typinv` axiom: a sort-wide datatype invariant is
  inconsistent (Core datatypes are freely generated over `int`), and an
  earlier version emitted one, which made every obligation in this fixture
  pass vacuously. The field ranges now arrive as parameter preconditions
  (`*_range_*`), which is why `bump_field` still has one.
-/

open Strata.Verus
open Strata.Verus.Sst

namespace StrataTest.Verus.SstToCore

private def fixtureText : String :=
  include_str "fixtures/sst-fixtures-sst.vir"

/-- Ingest the fixture, keeping only the fixture crate's own
    declarations (the emission also carries `vstd` broadcast lemmas). -/
private def ingest : IO Sst.Krate := do
  let (k, skipped) ← IO.ofExcept (Reader.krateLenient fixtureText)
  -- Every skip must be a vstd node: the fixture crate ingests completely.
  for (name, err) in skipped do
    unless name.startsWith "vstd::" do
      throw (IO.userError s!"fixture node failed to ingest: {name}: {err}")
  -- Datatypes are all kept: a type declaration carries no obligation, and
  -- a `vstd` type a fixture signature mentions must still be declared.
  return { datatypes := k.datatypes,
           functions := k.functions.filter (·.name.startsWith "sst_fixtures::") }

private def summarize : IO Unit := do
  let k ← ingest
  match ToCore.krate k 64 with
  | .error e => IO.println s!"translate error: {e}"
  | .ok (prog, notes) =>
    for d in prog.decls do
      match d with
      | .type td _ => IO.println s!"type {td.name}"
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
    unless notes.isEmpty do IO.println s!"notes: {notes}"
    match Core.typeCheck .default prog with
    | .ok _ => IO.println "typechecks: true"
    | .error m => IO.println s!"typecheck error: {m}"

/-- The translated Core interface of the fixture crate. -/
private def loopInvariants : IO Unit := do
  let k ← ingest
  for f in k.functions do
    if f.name == "sst_fixtures::count_to" then
      let dts := fun n => k.datatypes.find? (·.name == n)
      match ToCore.procedureOf 64 dts (fun _ => true) f with
      | .error e => IO.println s!"error: {e}"
      | .ok p =>
        let .structured body := p.body | IO.println "unstructured"
        for s in body do
          match s with
          | .loop _ m invs _ _ =>
            IO.println s!"loop: measure={m.isSome} invariants={invs.map (·.1)}"
          | _ => pure ()

/--
info: type MutRef
type alloc.alloc.Global
type vstd.raw_ptr.Provenance
type vstd.raw_ptr.PtrData
type vstd.seq.Seq
type sst_fixtures.Pair
type sst_fixtures.Nested
type tuple_0
func verus_bit_bitand (uninterpreted)
func verus_bit_bitor (uninterpreted)
func verus_bit_bitxor (uninterpreted)
func verus_bit_shl (uninterpreted)
func verus_bit_shl_signed (uninterpreted)
func verus_bit_shr (uninterpreted)
func verus_ext_eq (uninterpreted)
func verus_ext_eq_deep (uninterpreted)
func vstd.slice.len_returns_clause_autospec (uninterpreted)
func sst_fixtures.ok (defined)
proc core.slice.impl&_0.len_inst7234033397272303261 (a0) -> (res) pre=0 post=0
proc sst_fixtures.add_checked (a_x, b_x) -> (r_x) pre=3 post=2
proc sst_fixtures.incr (x_x) -> () pre=2 post=1
proc sst_fixtures.caller (no_pparam) -> (r_x) pre=0 post=2
proc sst_fixtures.early (a_x) -> (r_x) pre=2 post=2
proc sst_fixtures.dead_after_return (a_x) -> () pre=1 post=0
proc sst_fixtures.shl_unsigned (x_x, y_x) -> (v_preturn_x) pre=3 post=1
proc sst_fixtures.shl_signed (x_x, y_x) -> (v_preturn_x) pre=3 post=1
proc sst_fixtures.swap_pair (p_x) -> (q_x) pre=1 post=2
proc sst_fixtures.set_field (p_x) -> (q_x) pre=1 post=2
proc sst_fixtures.set_nested_field (x_x) -> (y_x) pre=1 post=3
proc sst_fixtures.bump_field (p_x) -> (q_x) pre=2 post=1
proc sst_fixtures.set_field_through_ref (p_x) -> () pre=2 post=2
proc sst_fixtures.count_to (n_x) -> (r_x) pre=2 post=2
proc sst_fixtures.slice_get (s_x, i_x) -> (v_preturn_x) pre=2 post=1
proc sst_fixtures.slice_len (s_x) -> (r_x) pre=0 post=2
proc sst_fixtures.slice_write (s_x, i_x) -> () pre=2 post=0
proc sst_fixtures.ext_eq (p_x, q_x, x_x, y_x) -> () pre=7 post=1
proc sst_fixtures.sq_nonneg (x_x) -> () pre=0 post=1
proc sst_fixtures.quant_demo (n_x) -> () pre=2 post=1
proc verus_nl_query_9318019292033398578 (x_x) -> () pre=1 post=1
[Strata.Core] Type checking succeeded.

typechecks: true
-/
#guard_msgs in
#eval summarize

/-- info: loop: measure=true invariants=[loop_inv_0, loop_range_0] -/
#guard_msgs in
#eval loopInvariants

/-- The lowering of a write to an l-value *path*: one Core assignment to
    the variable at the path's root, rebuilding each enclosing constructor
    from the innermost outward. -/
private def fieldUpdateLowering : IO Unit := do
  let k ← ingest
  let names := ["sst_fixtures::set_nested_field",
                "sst_fixtures::set_field_through_ref"]
  let k' : Sst.Krate :=
    { k with functions := k.functions.filter (fun f => names.contains f.name) }
  match ToCore.krate k' 64 with
  | .error e => IO.println s!"translate error: {e}"
  | .ok (prog, _) =>
    -- The type declarations come along because the formatter resolves the
    -- generated constructors and selectors through them.
    let keep := prog.decls.filter fun d =>
      match d with | .proc _ _ | .type _ _ => true | _ => false
    IO.println (toString (Strata.Core.formatProgram { decls := keep }))

/--
info: program Core;

datatype MutRef (T : Type) {
  MutRef_MutRef(MutRef_cur : T, MutRef_fut : T)
};
type alloc.alloc.Global;
type vstd.raw_ptr.Provenance;
type vstd.raw_ptr.PtrData (T : Type);
type vstd.seq.Seq (A : Type);
datatype sst_fixtures.Pair {
  sst_fixtures.Pair_Pair(Pair_a : int, Pair_b : int)
};
datatype sst_fixtures.Nested {
  sst_fixtures.Nested_Nested(Nested_p : sst_fixtures.Pair, Nested_n : int)
};
datatype tuple_0 {
  tuple_0_tuple_0()
};
procedure sst_fixtures.set_nested_field (x_x : sst_fixtures.Nested, out y_x : sst_fixtures.Nested)
spec {
  requires [sst_fixtures.set_nested_field_range_x_x]: int.le(0, sst_fixtures.Pair..Pair_a!(sst_fixtures.Nested..Nested_p!(x_x))) && int.le(sst_fixtures.Pair..Pair_a!(sst_fixtures.Nested..Nested_p!(x_x)), 4294967295) && (int.le(0, sst_fixtures.Pair..Pair_b!(sst_fixtures.Nested..Nested_p!(x_x))) && int.le(sst_fixtures.Pair..Pair_b!(sst_fixtures.Nested..Nested_p!(x_x)), 4294967295)) && (int.le(0, sst_fixtures.Nested..Nested_n!(x_x)) && int.le(sst_fixtures.Nested..Nested_n!(x_x), 4294967295));
  ensures [sst_fixtures.set_nested_field_ensures_0]: sst_fixtures.Pair..Pair_a!(sst_fixtures.Nested..Nested_p!(y_x)) == 9;
  ensures [sst_fixtures.set_nested_field_ensures_1]: sst_fixtures.Pair..Pair_b!(sst_fixtures.Nested..Nested_p!(y_x)) == sst_fixtures.Pair..Pair_b!(sst_fixtures.Nested..Nested_p!(x_x));
  ensures [sst_fixtures.set_nested_field_ensures_2]: sst_fixtures.Nested..Nested_n!(y_x) == sst_fixtures.Nested..Nested_n!(x_x);
  } {
  var r_s : sst_fixtures.Nested;
  r_s := x_x;
  r_s := sst_fixtures.Nested_Nested(sst_fixtures.Pair_Pair(9, sst_fixtures.Pair..Pair_b!(sst_fixtures.Nested..Nested_p!(r_s))), sst_fixtures.Nested..Nested_n!(r_s));
  y_x := r_s;
};
procedure sst_fixtures.set_field_through_ref (p_x : MutRef sst_fixtures.Pair)
spec {
  requires [sst_fixtures.set_field_through_ref_range_p_x]: int.le(0, sst_fixtures.Pair..Pair_a!(MutRef..MutRef_cur!(p_x))) && int.le(sst_fixtures.Pair..Pair_a!(MutRef..MutRef_cur!(p_x)), 4294967295) && (int.le(0, sst_fixtures.Pair..Pair_b!(MutRef..MutRef_cur!(p_x))) && int.le(sst_fixtures.Pair..Pair_b!(MutRef..MutRef_cur!(p_x)), 4294967295)) && (int.le(0, sst_fixtures.Pair..Pair_a!(MutRef..MutRef_fut!(p_x))) && int.le(sst_fixtures.Pair..Pair_a!(MutRef..MutRef_fut!(p_x)), 4294967295) && (int.le(0, sst_fixtures.Pair..Pair_b!(MutRef..MutRef_fut!(p_x))) && int.le(sst_fixtures.Pair..Pair_b!(MutRef..MutRef_fut!(p_x)), 4294967295)));
  requires [sst_fixtures.set_field_through_ref_requires_0]: int.lt(sst_fixtures.Pair..Pair_a!(MutRef..MutRef_cur!(p_x)), 100);
  ensures [sst_fixtures.set_field_through_ref_ensures_0]: sst_fixtures.Pair..Pair_a!(MutRef..MutRef_fut!(p_x)) == int.add(sst_fixtures.Pair..Pair_a!(MutRef..MutRef_cur!(p_x)), 1);
  ensures [sst_fixtures.set_field_through_ref_ensures_1]: sst_fixtures.Pair..Pair_b!(MutRef..MutRef_fut!(p_x)) == sst_fixtures.Pair..Pair_b!(MutRef..MutRef_cur!(p_x));
  } {
  var p_x_c : MutRef sst_fixtures.Pair := p_x;
  assert [assert]: int.le(0, int.add(sst_fixtures.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1)) && int.le(int.add(sst_fixtures.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1), 4294967295);
  assume [assume]: int.le(0, int.add(sst_fixtures.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1)) && int.le(int.add(sst_fixtures.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1), 4294967295);
  p_x_c := MutRef_MutRef(sst_fixtures.Pair_Pair(int.mod(int.add(sst_fixtures.Pair..Pair_a!(MutRef..MutRef_cur!(p_x_c)), 1), 4294967296), sst_fixtures.Pair..Pair_b!(MutRef..MutRef_cur!(p_x_c))), MutRef..MutRef_fut!(p_x_c));
  assume [assume]: MutRef..MutRef_fut!(p_x_c) == MutRef..MutRef_cur!(p_x_c);
};
-/
#guard_msgs in
#eval fieldUpdateLowering

end StrataTest.Verus.SstToCore

/-! ## Error categories

`ToCore.Err` splits "this front-end does not reach that construct"
(`unsupported`) from "an invariant of this translation broke"
(`internal`). The CLI turns the two into exit codes 4 and 3, so a caller
can tell a fragment limit from a bug — which means the category must come
from the constructor, never from the wording of the message. These pin
both the choice and the rendering. -/

/-- `by(bit_vector)` needs a width, so a plain `int` or a `bool` operand
    is a limit of what that prover mode covers here — not a bug. -/
private def bvWidthErrs : IO Unit := do
  for t in [Typ.int .int, Typ.bool] do
    match ToCore.bvWidthC t with
    | .ok w => IO.println s!"unexpectedly got width {w}"
    | .error e => IO.println s!"{e}"

/-- The rendering states the category, so a diagnostic never restates it
    (and so can never contradict it). -/
private def errRendering : IO Unit := do
  IO.println (toString (ToCore.Err.unsupported "a loop with two measures"))
  IO.println (toString (ToCore.Err.internal "variant V of D has no field f"))
  -- Attribution keeps the category; flattening to a string is what used
  -- to lose it.
  IO.println (toString
    ((ToCore.Err.internal "no field f").withContext "crate::f"))

/--
info: outside the translated fragment: by(bit_vector) over the non-fixed-width integer type Strata.Verus.IntRange.int
outside the translated fragment: by(bit_vector) over the non-integer type Strata.Verus.Typ.bool
-/
#guard_msgs in
#eval bvWidthErrs

/--
info: outside the translated fragment: a loop with two measures
internal error: variant V of D has no field f
internal error: crate::f: no field f
-/
#guard_msgs in
#eval errRendering
