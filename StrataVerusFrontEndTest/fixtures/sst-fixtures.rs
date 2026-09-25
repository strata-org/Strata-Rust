// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// Source of truth for the checked-in VIR-SST fixture
// (`sst-fixtures-sst.vir`); see regenerate-fixtures.sh. Each item
// exercises one shape the SST reader and translation must handle.
use vstd::prelude::*;

verus! {

/// A spec function: becomes a Core `func` with a definition.
spec fn ok(x: u32) -> bool { x < 50 }

/// Checked arithmetic: SST materializes the overflow obligation as
/// `Assert (HasType (Int (U 32)) …)` and the value as a truncating clip.
fn add_checked(a: u32, b: u32) -> (r: u32)
    requires a + b < 0x1000_0000,
    ensures r == a + b,
{
    a + b
}

/// A `&mut` parameter: two Core inputs (`x_cur`, `x_fut`) and a running
/// current `x_c`, with the prophecy pinned by SST's resolution assume.
fn incr(x: &mut u32)
    requires *old(x) < 100,
    ensures *final(x) == *old(x) + 1,
{
    *x = *x + 1;
}

/// A call through a `&mut` argument: SST materializes the borrow pair.
fn caller() -> (r: u32)
    ensures r == 6,
{
    let mut y: u32 = 5;
    incr(&mut y);
    y
}

/// An early `return`: SST cuts the path with `assume false`, so the
/// postcondition is checked inline at the `Return`.
fn early(a: u32) -> (r: u32)
    requires a < 10,
    ensures r >= a,
{
    if a == 0 {
        return 1;
    }
    a
}

/// Test a dead path from an early return.
fn dead_after_return(a: u32) {
    if a == 0 {
        return;
    }
    assert(a != 0);
}

/// `Shl` carries its own width and sign-extension flag, and the two flag
/// settings must lower to *different* uninterpreted symbols
/// (`verus_bit_shl` vs `verus_bit_shl_signed`): they denote different
/// integer functions, so sharing one symbol would assert that a
/// zero-extending and a sign-extending shift agree.
fn shl_unsigned(x: u32, y: u32) -> (r: u32)
    requires y < 32,
{
    x << y
}

fn shl_signed(x: i32, y: u32) -> (r: i32)
    requires y < 32,
{
    x << y
}

#[verifier::ext_equal]
struct Pair { a: u32, b: u32 }

/// Datatype construction and field reads.
fn swap_pair(p: Pair) -> (q: Pair)
    ensures q.a == p.b, q.b == p.a,
{
    Pair { a: p.b, b: p.a }
}

#[verifier::ext_equal]
struct Nested { p: Pair, n: u32 }

/// A field write: an l-value path of one `Field` step, lowered as a
/// functional update of the root variable.
fn set_field(p: Pair) -> (q: Pair)
    ensures q.a == 9, q.b == p.b,
{
    let mut r = p;
    r.a = 9;
    r
}

/// A *nested* field write: two `Field` steps, so two constructors are
/// rebuilt from the innermost outward.
fn set_nested_field(x: Nested) -> (y: Nested)
    ensures y.p.a == 9, y.p.b == x.p.b, y.n == x.n,
{
    let mut r = x;
    r.p.a = 9;
    r
}

/// Arithmetic on a field: needs the datatype type invariant, since the
/// overflow check is stated over a selector application.
fn bump_field(p: Pair) -> (q: Pair)
    requires p.a < 100,
    ensures q.a == p.a + 1,
{
    let mut r = p;
    r.a = r.a + 1;
    r
}

/// A field write through a `&mut`: the l-value path is
/// `Field(MutRefCurrent(VarLoc p))`, so the dereference is a step along
/// the path rather than the whole of it.
fn set_field_through_ref(p: &mut Pair)
    requires old(p).a < 100,
    ensures final(p).a == old(p).a + 1, final(p).b == old(p).b,
{
    p.a = p.a + 1;
}

/// A `while` loop with invariants and a decreases measure.
fn count_to(n: u32) -> (r: u32)
    requires n < 1000,
    ensures r == n,
{
    let mut i: u32 = 0;
    while i < n
        invariant i <= n,
        decreases n - i,
    {
        i = i + 1;
    }
    i
}

/// A slice parameter: `[T]` lowers to Core's `Sequence T`, and `s.len()`
/// to `Sequence.length` (through vstd's uninterpreted `spec_slice_len`,
/// which is definitionally that operation).
fn slice_get(s: &[u32], i: usize) -> (r: u32)
    requires i < s.len(),
{
    s[i]
}

/// An exec `len()`, so the spec-level and exec-level lengths must agree.
fn slice_len(s: &[u32]) -> (r: usize)
    ensures r == s.len(),
{
    s.len()
}

/// A slice element write: an `Index` step in the l-value path, lowered as
/// a `Sequence.update` — the same functional-update shape a field write
/// has.
fn slice_write(s: &mut [u32], i: usize)
    requires i < old(s).len(),
{
    s[i] = 7;
}

/// Extensional equality (`=~=`, and `=~~=` for the deep variant), which
/// lowers to the reserved *uninterpreted* functions `verus_ext_eq` /
/// `verus_ext_eq_deep`. Uninterpreted means nothing is assumed about it —
/// so the `ensures` here is deliberately one that follows from `==`, not
/// from `=~=`.
proof fn ext_eq(p: Pair, q: Pair, x: Nested, y: Nested)
    requires p =~= q, x =~~= y, p.a == 3,
    ensures p.a == 3,
{
}

/// A quantified precondition, a spec-function application inside it, and a
/// chained comparison — which SST renders as `Bnd Let` binders, so this
/// also pins `let` lowering (an `app` of an `abs`) *under* a quantifier,
/// where the de Bruijn closure has to count through both binder kinds.
proof fn quant_demo(n: u32)
    requires forall|i: u32| 0 <= i < n ==> ok(i),
    ensures n == 0 || ok(0),
{
}

/// An isolated `by(nonlinear_arith)` query: its own contract-only Core
/// procedure, with the result assumed at the site.
proof fn sq_nonneg(x: int)
    ensures x * x >= 0,
{
    assert(x * x >= 0) by (nonlinear_arith);
}

}

fn main() {}
