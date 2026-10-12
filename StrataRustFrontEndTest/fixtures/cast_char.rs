// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// `as char` is Verus's `charClip`: always a Unicode scalar value (in
// range, and not a surrogate), and the identity on one already. The
// exec `u8` cast is always in range.
use vstd::prelude::*;

verus! {

proof fn cast_char(x: int)
    ensures
        0 <= (x as char) as int <= 0x10FFFF,
        !(0xD800 <= (x as char) as int <= 0xDFFF),
        0 <= x <= 0xD7FF ==> (x as char) as int == x,
        0xE000 <= x <= 0x10FFFF ==> (x as char) as int == x,
{
}

fn cast_u8_char(b: u8) -> (c: char)
    ensures c as u32 == b as u32,
{
    b as char
}

}
