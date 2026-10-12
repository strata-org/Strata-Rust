// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved
//
// Unchecked arithmetic: without a precondition bounding `a + b`, the
// overflow obligation must fail.
use vstd::prelude::*;

verus! {

fn add_overflow(a: u32, b: u32) -> (r: u32) {
    a + b
}

}
