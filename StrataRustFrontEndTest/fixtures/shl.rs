// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// `Shl` carries its own width and sign-extension flag, and the two flag
// settings must lower to *different* uninterpreted symbols
// (`verus_bit_shl` vs `verus_bit_shl_signed`): they denote different
// integer functions, so sharing one symbol would assert that a
// zero-extending and a sign-extending shift agree.
use vstd::prelude::*;

verus! {

fn shl_unsigned(x: u32, y: u32) -> (r: u32)
    requires y < 32,
{
    x << y
}

fn shl_signed(x: i32, y: u32) -> (r: i32)
    requires y < 32,
{
    x << y
}

}
