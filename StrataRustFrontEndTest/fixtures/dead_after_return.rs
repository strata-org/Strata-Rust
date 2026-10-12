// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A dead path from an early return: the assertion after the `return`
// only holds if the returning path is cut.
use vstd::prelude::*;

verus! {

fn dead_after_return(a: u32) {
    if a == 0 {
        return;
    }
    assert(a != 0);
}

}
