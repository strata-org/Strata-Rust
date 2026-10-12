// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// Extensional equality (`=~=`, and `=~~=` for the deep variant), which
// lowers to the reserved *uninterpreted* functions `verus_ext_eq` /
// `verus_ext_eq_deep`. Uninterpreted means nothing is assumed about it —
// so the `ensures` here is deliberately one that follows from `==`, not
// from `=~=`.
use vstd::prelude::*;

verus! {

#[verifier::ext_equal]
struct Pair { a: u32, b: u32 }

#[verifier::ext_equal]
struct Nested { p: Pair, n: u32 }

proof fn ext_eq(p: Pair, q: Pair, x: Nested, y: Nested)
    requires p =~= q, x =~~= y, p.a == 3,
    ensures p.a == 3,
{
}

}
