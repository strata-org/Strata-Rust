// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved
//
// A loop whose invariant is too weak to establish the postcondition: the
// havoc at loop exit must forget everything the invariant does not say.
use vstd::prelude::*;

verus! {

fn count_to(n: u32) -> (r: u32)
    requires n < 1000,
    ensures r == n,
{
    let mut i: u32 = 0;
    while i < n
        invariant i <= n + 1,
        decreases n - i,
    {
        i = i + 1;
    }
    i
}

}
