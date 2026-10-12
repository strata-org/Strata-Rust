// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// Arithmetic on a field: needs the field's range precondition, since
// the overflow check is stated over a selector application.
use vstd::prelude::*;

verus! {

#[verifier::ext_equal]
struct Pair { a: u32, b: u32 }

fn bump_field(p: Pair) -> (q: Pair)
    requires p.a < 100,
    ensures q.a == p.a + 1,
{
    let mut r = p;
    r.a = r.a + 1;
    r
}

}
