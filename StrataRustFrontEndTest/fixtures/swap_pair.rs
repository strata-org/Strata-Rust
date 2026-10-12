// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// Datatype construction and field reads.
use vstd::prelude::*;

verus! {

#[verifier::ext_equal]
struct Pair { a: u32, b: u32 }

fn swap_pair(p: Pair) -> (q: Pair)
    ensures q.a == p.b, q.b == p.a,
{
    Pair { a: p.b, b: p.a }
}

}
