// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A *nested* field write: two `Field` steps, so two constructors are
// rebuilt from the innermost outward.
use vstd::prelude::*;

verus! {

#[verifier::ext_equal]
struct Pair { a: u32, b: u32 }

#[verifier::ext_equal]
struct Nested { p: Pair, n: u32 }

fn set_nested_field(x: Nested) -> (y: Nested)
    ensures y.p.a == 9, y.p.b == x.p.b, y.n == x.n,
{
    let mut r = x;
    r.p.a = 9;
    r
}

}
