// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved (2 obligations)
//
// A sum of `nat`s clips at every `+`, so here the clips nest 39 deep. A
// clip to `nat` reads its operand twice: a translation that wrote the
// operand out at each place would double the term at every `+`, where
// applying a function to the operand keeps it linear.
use vstd::prelude::*;

verus! {

proof fn clip_nested(a: nat)
    ensures
        a + a + a + a + a + a + a + a + a + a +
        a + a + a + a + a + a + a + a + a + a +
        a + a + a + a + a + a + a + a + a + a +
        a + a + a + a + a + a + a + a + a + a >= a,
{
}

}
