// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved
//
// `as char` is not the identity on a surrogate code point.
use vstd::prelude::*;

verus! {

proof fn cast_char_not_identity(x: int)
    requires 0xD800 <= x <= 0xDFFF,
    ensures (x as char) as int == x,
{
}

}
