/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Util.Tactics

/-!
# S-expressions in Verus's `sise` dialect

Verus logs its intermediate representations (`--log-all` / `--log vir`,
stopping before verification with `--no-verify`) as S-expressions produced by
the Rust `sise` crate (`source/vir/src/printer.rs`).
This module defines the S-expression tree and a parser for that dialect:

- lists are parenthesized, whitespace-separated;
- atoms are maximal runs of non-whitespace, non-parenthesis characters;
- string atoms are double-quoted; see below for specifics on escaping.
- `;` starts a comment running to end of line (Verus emits `;; <span>`
  headers between top-level nodes).
-/

public section

namespace Strata.Verus

/-- An S-expression: an atom (identifier, number, keyword like `:params`, or
    a double-quoted string, quotes retained) or a list. -/
inductive SExpr where
  | atom (s : String)
  | list (elems : List SExpr)
  deriving Repr, Inhabited, BEq

namespace SExpr

partial def format : SExpr → Std.Format
  | .atom s => s
  | .list es => .paren (.joinSep (es.map format) " ")

instance : Std.ToFormat SExpr := ⟨format⟩

/-- Is this atom a keyword (`:name`)? -/
private def isKeyword : SExpr → Bool
  | .atom s => s.startsWith ":"
  | .list _ => false

/-! ### String unescaping

The inverse of `vir::printer::escape`, which is the only thing that writes
a quoted atom into the log. That function emits, per character:

| Source character                         | Emitted   |
|------------------------------------------|-----------|
| `\`                                      | `\\`      |
| ASCII graphic other than `"`, or a space | verbatim  |
| newline                                  | `\n`      |
| anything else, **including `"`**         | `\u{h…}`  |

Note that `"` never appears inside the body -- it is always `\u{22}` --
so the closing quote is unambiguous.
Furthermore, a backslash always indicates an escaped character.
If we a backslash followed by a character we don't recognize as an
escape, we can immediately error as unsupported. -/

/-- The value of a single hex digit. -/
private def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Where `unescapeGo` is in an escape sequence. Carrying this as state
    keeps the recursion structural on the character list -- a `\u{…}`
    would otherwise have to consume a variable number of characters in one
    step, which needs a termination proof. -/
private inductive EscState where
  /-- Outside an escape. -/
  | normal
  /-- Just after the `\`. -/
  | escape
  /-- Just after the `u`; the `{` must come next. -/
  | hexOpen
  /-- Inside `\u{…}`, with the value and digit count read so far. -/
  | hex (val : Nat) (digits : Nat)

/-- Decode an escaped string body. `none` on anything `escape` could not
    have produced, so that a corrupt log is reported rather than guessed at. -/
private def unescapeGo : List Char → EscState → String → Option String
  | [], .normal, acc => some acc
  -- an escape left open at the end of the atom
  | [], _, _ => none
  | c :: rest, .normal, acc =>
    if c == '\\' then unescapeGo rest .escape acc
    else unescapeGo rest .normal (acc.push c)
  | c :: rest, .escape, acc =>
    if c == '\\' then unescapeGo rest .normal (acc.push '\\')
    else if c == 'n' then unescapeGo rest .normal (acc.push '\n')
    else if c == 'u' then unescapeGo rest .hexOpen acc
    else none
  | c :: rest, .hexOpen, acc =>
    if c == '{' then unescapeGo rest (.hex 0 0) acc else none
  | c :: rest, .hex val digits, acc =>
    if c == '}' then
      -- Check validity before calling `Char.ofNat`, which otherwise
      -- would map an out-of-range value to NUL.
      if digits ≠ 0 ∧ Nat.isValidChar val then
        unescapeGo rest .normal (acc.push (Char.ofNat val))
      else none
    else match hexVal? c with
      | none => none
      -- Max char value is 0x10FFFF, so there should be at most 6 digits
      | some d =>
        if digits ≥ 6 then none
        else unescapeGo rest (.hex (val * 16 + d) (digits + 1)) acc

/-- The contents of a quoted string atom, unescaped, if this is one. -/
def asString? : SExpr → Option String
  | .atom s =>
    if s.startsWith "\"" && s.endsWith "\"" && s.length ≥ 2 then
      unescapeGo ((s.drop 1).toString.dropEnd 1).toString.toList .normal ""
    else none
  | .list _ => none

end SExpr

namespace SExprParser

private structure State where
  input : String
  pos : String.Pos.Raw := {}

private def peek? (st : State) : Option Char :=
  if st.pos.atEnd st.input then none else some (st.pos.get st.input)

private def advance (st : State) : State :=
  { st with pos := st.pos.next st.input }

/-- Skip whitespace and `;`-comments. -/
private partial def skipTrivia (st : State) : State :=
  match peek? st with
  | some c =>
    if c == ';' then
      let rec toEol (st : State) : State :=
        match peek? st with
        | some c => if c == '\n' then advance st else toEol (advance st)
        | none => st
      skipTrivia (toEol (advance st))
    else if c.isWhitespace then skipTrivia (advance st)
    else st
  | none => st

/-- Parse a quoted string atom (quotes retained in the atom). -/
private partial def parseString (st : State) (acc : String) :
    Except String (String × State) :=
  match peek? st with
  | none => throw "unterminated string"
  | some c =>
    if c == '"' then .ok (acc.push '"', advance st)
    else if c == '\\' then
      let st := advance st
      match peek? st with
      | none => throw "unterminated escape"
      | some e => parseString (advance st) ((acc.push '\\').push e)
    else parseString (advance st) (acc.push c)

private partial def parseAtom (st : State) (acc : String) : String × State :=
  match peek? st with
  | none => (acc, st)
  | some c =>
    if c.isWhitespace || c == '(' || c == ')' || c == ';' then (acc, st)
    else parseAtom (advance st) (acc.push c)

mutual

private partial def parseOne (st : State) : Except String (SExpr × State) := do
  let st := skipTrivia st
  match peek? st with
  | none => throw "unexpected end of input"
  | some '(' => parseList (advance st) []
  | some ')' => throw "unexpected ')'"
  | some '"' =>
    let (s, st) ← parseString (advance st) "\""
    return (.atom s, st)
  | some _ =>
    let (a, st') := parseAtom st ""
    if a.isEmpty then throw "empty atom" else return (.atom a, st')

private partial def parseList (st : State) (acc : List SExpr) :
    Except String (SExpr × State) := do
  let st := skipTrivia st
  match peek? st with
  | none => throw "unterminated list"
  | some ')' => return (.list acc.reverse, advance st)
  | some _ =>
    let (e, st) ← parseOne st
    parseList st (e :: acc)

end

end SExprParser

/-- Parse all top-level S-expressions in `input` (a `.vir` file is a sequence
    of top-level nodes separated by blank lines and `;;` comments). -/
partial def parseSExprs (input : String) : Except String (List SExpr) := do
  let rec go (st : SExprParser.State) (acc : List SExpr) :
      Except String (List SExpr) := do
    let st := SExprParser.skipTrivia st
    if SExprParser.peek? st |>.isNone then
      return acc.reverse
    else
      let (e, st) ← SExprParser.parseOne st
      go st (e :: acc)
  go { input } []

/-- Parse exactly one S-expression. -/
private def parseSExpr (input : String) : Except String SExpr := do
  match ← parseSExprs input with
  | [e] => return e
  | es => throw s!"expected one S-expression, found {es.length}"

end Strata.Verus
