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
- string atoms are double-quoted, with `\"` and `\\` escapes (Verus
  additionally renders newlines as `\n`); a quoted string is a single atom
  including its quotes, so the reader layer can distinguish `"x"` from `x`;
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

/-- The contents of a quoted string atom, if this is one. -/
def asString? : SExpr → Option String
  | .atom s =>
    if s.startsWith "\"" && s.endsWith "\"" && s.length ≥ 2 then
      some ((((s.drop 1).toString.dropEnd 1).toString).replace "\\n" "\n")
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
