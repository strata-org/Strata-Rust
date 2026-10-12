// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// An early `return`: SST cuts the path with `assume false`, so the
// postcondition is checked inline at the `Return`.
use vstd::prelude::*;

verus! {

fn early(a: u32) -> (r: u32)
    requires a < 10,
    ensures r >= a,
{
    if a == 0 {
        return 1;
    }
    a
}

}
