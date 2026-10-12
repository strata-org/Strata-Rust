// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A field write: an l-value path of one `Field` step, lowered as a
// functional update of the root variable.
use vstd::prelude::*;

verus! {

#[verifier::ext_equal]
struct Pair { a: u32, b: u32 }

fn set_field(p: Pair) -> (q: Pair)
    ensures q.a == 9, q.b == p.b,
{
    let mut r = p;
    r.a = 9;
    r
}

}
