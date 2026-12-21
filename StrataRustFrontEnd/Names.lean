/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Identifiers
public import Strata.Languages.Core.NameMangling

/-! # The names the translation gives Core

Every identifier the translation emits is a value of one of three closed
types, one per Core namespace, and reaches Core through that type's one
encoding function, `name`:

* `Ident`: the top-level names -- sorts, functions, constructors, axioms
  and procedures, which Core keeps in one flat namespace;
* `Local`: parameters, locals and bound variables, one namespace per scope;
* `Label`: the labels of assertions, assumptions, contract clauses and
  blocks.

Payloads are structured: a Verus path, variant or member name as SST gives
it, an index, or a small closed enum. Nothing outside this module builds a
Core name out of strings: `SstToCore` erases Strata's coercions from
`String` to identifiers, and `StrataRustFrontEndTest/NameSitesTest.lean`
checks the names Core keeps as strings (labels, axiom and sort names).

## The encoding

A name is a list of *tokens* joined by `!`:

* a Verus *path* (`krate::seg::…`) is its `::`-segments, each escaped, joined
  by `.` (`escPathL`);
* any other Verus-given string -- a variant, field, member or variable name,
  a span -- is escaped (`escL`);
* a number is written in decimal;
* a fixed word (`Word`, `Prelude`, `Gen`) is written as itself.

Escaping keeps `[A-Za-z0-9_]`, writes `%` as `$`, and writes every other
character with the escape character `?`: `??` is `?`, `?d` is `$`, `?a` is
`&`, `?t` is `~`, `?x` is `!`, `?s` is `@`, `?o` is `.`, `?c` is `:`, `?h`
is `#`, and `?u` then six hex digits is any other character. A leading `%`
is `_?p`, so that an escape starts with a letter, `_` or a digit (an SST
variable such as `%return!` is `_?preturn?x`), and the empty string is
`?e`. So a token never contains `!`, and an
escaped string never contains `.`.

A Verus item (`Ident.item`) and an SST variable (`Local.sst`) are one token,
and so read as Verus writes them: `test::t%X` is `test.t$X`, `x@` is `x?s`.
Every other name starts with a fixed word that says what it is and how many
tokens of which kind follow: `ctor!test.t$X!X`, `has_type!u!8`,
`def!test.f`, `mut!a?x`, `requires!test.f!0`.

Every `name` has a left inverse (`Ident.ofName`, `Local.ofName`,
`Label.ofName`), so it is injective, and its alphabet is `[A-Za-z0-9_$?.!]`,
so no name contains `#`, `@`, a space or `|`; `NamesProps.lean` proves both.
By construction, too, no token is empty and none starts with `$`, so no
name starts with `$` or ends with `!`; a path's segments are never empty, so
no name contains `..`; and a name needs `|…|` quoting only where a Verus
name starts with neither a letter, `_` nor `%`.

Selectors and testers are the names Core derives from a datatype
declaration (`selector`, `tester`); they contain Core's `..` separator, so
they are none of the names here. Strata's own operators (`StrataOp`) are
referenced, never declared.
-/

public section

namespace Strata.Verus.Names

/-! ## Payloads -/

/-- A trait as a bound names it: a trait path, or one of the built-in
    sizedness traits. -/
inductive TraitRef where
  | sized
  | metaSized
  | path (p : String)
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- An integer type, as a type predicate is keyed. -/
inductive IntKind where
  | int | nat | u (w : Nat) | i (w : Nat) | usize | isize | char
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- A datatype the translation declares: a Verus datatype by path, or the
    `&mut` prophecy pair. -/
inductive DtName where
  | path (p : String)
  | mutRef
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- The fixed names of the translation's own prelude: sorts, functions and
    axioms that take no payload. -/
inductive Prelude where
  | poly | verusType | mutRef | mutRefCtor | height
  | hasType | hasResolved
  | extEq | extEqDeep
  | bitAnd | bitOr | bitXor | bitShl | bitShlSigned | bitShr
  | seqUpdate | pow2 | unsignedMax | signedMin | signedMax
  | natClip | charClip | signedWrap
  | heightFn | heightLt | heightOrder | heightRecFun
  | sizedBound | metaSizedBound
  | callRequires | callEnsures
  | pointeeMetadata
  | heightOrderReflexive | heightOrderAntisymmetric | heightOrderTransitive
  | heightLtIsStrict | heightLtInt
  | seqUpdateLength | seqUpdateSame | seqUpdateOther
  | pointeeMetadataSlice | pointeeMetadataSized
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- A constructor of `VerusType`, the datatype of Verus types as values. -/
inductive TyCtor where
  | int | nat | u | i | usize | isize | char | bool
  | ref | box | rc | arc | ghost | tracked | never | constPtr | noAllocator
  | slice | mutRef | array | constInt | ptr
  | dt (p : String)
  | dtMutRef
  | fnDef (p : String)
  | specFn (n : Nat)
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- The head of a type, which names its `box`/`unbox` pair. A raw pointer
    shares its `PtrData`'s (`dt`). -/
inductive Head where
  | bool | int | slice | mutRef | array
  | dt (p : String)
  | fnDef (p : String)
  | specFn (n : Nat)
  | tyParam (n : String)
  | assoc (tr x : String)
  | pointeeMetadata
  | constInt (n : Int)
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- What a per-type predicate (`has_type`/`has_resolved` at a value's own
    sort) is about. -/
inductive PredHead where
  | int (k : IntKind)
  | dt (p : String)
  | mutRef
  | slice | array
  | specFn (n : Nat)
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- `has_type` or `has_resolved`. -/
inductive Pred where
  | hasType | hasResolved
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- A structural case of `has_type`/`has_resolved`: a decoration (by its
    position in the decoration list), a composite head, or a datatype. -/
inductive Case where
  | decoration (i : Nat)
  | mutRef | slice | seq | array | ptr
  | dt (p : String)
  | dtMutRef
  | specFn (n : Nat)
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-! ## Top-level names -/

/-- Every top-level name the translation declares or references, in
    Core's single flat namespace of sorts, functions, constructors, axioms
    and procedures. -/
inductive Ident where
  /-- A Verus item -- function, procedure, datatype -- by its path. -/
  | item (p : String)
  | prelude (q : Prelude)
  /-- The constructor of variant `v` of the Verus datatype `dt`. -/
  | ctor (dt v : String)
  | tyCtor (c : TyCtor)
  /-- The opaque sort of a function item's type, and the item as a value. -/
  | fnDefSort (p : String)
  | fnDefVal (p : String)
  /-- The opaque sort of an `n`-argument spec function, and its `apply`. -/
  | specFnSort (n : Nat)
  | specFnApply (n : Nat)
  | box (h : Head)
  | unbox (h : Head)
  | hasType (h : PredHead)
  | hasResolved (h : PredHead)
  /-- A trait's witness sort and bound predicate. -/
  | traitSpec (tr : String)
  | traitBound (tr : String)
  | assocType (tr x : String)
  /-- A trait member's projection: a spec member's meaning, an exec
      member's `ensures`. -/
  | member (tr m : String)
  | memberEnsures (tr m : String)
  | implWitness (impl : String)
  /-- A trait's coercion to a supertrait's witness, and to the witness of
      the `i`th bound on one of its associated types. -/
  | superProj (tr : String) (sup : TraitRef)
  | assocBoundProj (tr : String) (i : Nat) (sup : TraitRef)
  /-- A spec closure's lifted constant, by its source span. -/
  | closure (span : String)
  /-- The stub of an undeclared callee `fn` taking `nTy` type arguments, at
      one signature: its value sorts and its result sort, each written by
      Strata's `mangleTyArgs` (`""` for none). -/
  | stub (fn : String) (nTy : Nat) (args res : String)
  /-- The procedure checking a trait method's default body. -/
  | defaultBody (method : String)
  /-- The definitional axiom of `i`. -/
  | defOf (i : Ident)
  /-- A broadcast lemma's axiom. -/
  | fnAxiom (f : String)
  /-- The typing axiom of `i`'s result. -/
  | resultTyping (i : Ident)
  | closureHasType (span : String)
  | boxRoundTrip (h : Head)
  | unboxRoundTrip (h : Head)
  | boxHasType (i : Nat)
  | unboxInt (i : Nat)
  | intBridge (i : Nat)
  | pow2At (w : Nat)
  | specFnApplyHasType (i : Nat)
  | specFnExt (i : Nat)
  | traitImplied (tr : String) (i : Nat)
  | coherence (impl : String) (i : Nat)
  | inheritedDefault (impl m : String)
  | implMemberDef (impl m : String)
  | implCallReqEnsDef (impl : String) (ens : Bool)
  | assocTypeDef (impl x : String)
  | implBound (impl : String)
  | boundAx (t : TraitRef) (i : Nat)
  | caseAx (p : Pred) (c : Case)
  | bridgeAx (p : Pred) (c : Case)
  | extEqAx (deep : Bool) (i : Nat)
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-! ## Scoped names -/

/-- The fixed binders of generated declarations and axioms. -/
inductive Gen where
  | x | y | z | p | n | s | i | v | w | f | g | cur | prev | args | out
  | impl | res | a | ty
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- Every parameter, local and bound variable the translation emits. -/
inductive Local where
  /-- An SST variable, flattened as Verus flattens it (`x@`, `a$1`). -/
  | sst (v : String)
  /-- The body copy of a mutable parameter. -/
  | mutCopy (v : String)
  /-- A type parameter as a `VerusType` value. -/
  | tyParam (n : String)
  /-- A bound's witness parameter, by the bound written out (`typeTag`). -/
  | witness (bound : String)
  /-- An inherited default's own type parameter and witness. -/
  | ownTy (n : String)
  | ownWitness (bound : String)
  /-- The temporary of a call writing through a path, by the position of
      the call in its body (`Ctx.pos`). -/
  | callDest (pos : List Nat)
  /-- A generated binder, numbered. -/
  | gen (b : Gen) (i : Nat)
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- The label of an assertion, assumption, contract clause or block. -/
inductive Label where
  | assert | assume | deadEnd
  | retEnsures (i : Nat)
  | loopInv (i : Nat)
  | loopTypInv (i : Nat)
  | loopVarTyp (v : String) (i : Nat)
  | loopNoNormalExit
  | loopExitInv (i : Nat)
  | loopBreak (id : Nat)
  | loopContinue (id : Nat)
  | bound (f : String) (i : Nat)
  | typEq (f : String) (i : Nat)
  | const (f : String) (i : Nat)
  | hasType (f p : String)
  | retHasType (f : String)
  | requires (f : String) (i : Nat)
  | inheritedRequires (f : String) (i : Nat)
  | inheritedRequiresUnknown (f : String)
  | ensuresImpl (f : String)
  | ensures (f : String) (i : Nat)
  | stubUnknownRequires (stub : Ident)
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

/-- Strata's own operators, referenced by name. -/
inductive StrataOp where
  | seqLength | seqSelect | seqBuild | seqAppend | seqEmpty
  | triggerGroupAddTrigger | triggerGroupEmpty
  | triggersAddGroup | triggersEmpty
  deriving BEq, Repr, DecidableEq, Inhabited

/-! ## Escaping -/

/-- The hex digit of `d < 16`. -/
@[expose] def hexDigit (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- The value of a hex digit. -/
@[expose] def hexVal (c : Char) : Nat :=
  if c.toNat < 58 then c.toNat - 48 else c.toNat - 87

/-- `n < 16^6` as six hex digits. -/
@[expose] def hex6 (n : Nat) : List Char :=
  [hexDigit (n / 1048576 % 16), hexDigit (n / 65536 % 16), hexDigit (n / 4096 % 16),
   hexDigit (n / 256 % 16), hexDigit (n / 16 % 16), hexDigit (n % 16)]

/-- The value of six hex digits. -/
@[expose] def unhex6 (a b c d e f : Char) : Nat :=
  ((((hexVal a * 16 + hexVal b) * 16 + hexVal c) * 16 + hexVal d) * 16 + hexVal e) * 16 +
    hexVal f

/-- The characters escaping `c`. -/
@[expose] def escChar (c : Char) : List Char :=
  if c.isAlphanum || c == '_' then [c]
  else if c == '%' then ['$']
  else if c == '?' then ['?', '?']
  else if c == '$' then ['?', 'd']
  else if c == '&' then ['?', 'a']
  else if c == '~' then ['?', 't']
  else if c == '!' then ['?', 'x']
  else if c == '@' then ['?', 's']
  else if c == '.' then ['?', 'o']
  else if c == ':' then ['?', 'c']
  else if c == '#' then ['?', 'h']
  else '?' :: 'u' :: hex6 c.toNat

/-- `s`, each character escaped. -/
@[expose] def escBody (s : List Char) : List Char := s.flatMap escChar

/-- `s` escaped: a leading `%` as `_?p`, so no escape starts with `$` or
    `?`, and the empty string as `?e`, so no escape is empty. -/
@[expose] def escL : List Char → List Char
  | [] => ['?', 'e']
  | '%' :: r => '_' :: '?' :: 'p' :: escBody r
  | c :: r => escBody (c :: r)

/-- Undo `escBody`. -/
@[expose] def unescL : List Char → List Char
  | '?' :: '?' :: r => '?' :: unescL r
  | '?' :: 'd' :: r => '$' :: unescL r
  | '?' :: 'a' :: r => '&' :: unescL r
  | '?' :: 't' :: r => '~' :: unescL r
  | '?' :: 'x' :: r => '!' :: unescL r
  | '?' :: 's' :: r => '@' :: unescL r
  | '?' :: 'o' :: r => '.' :: unescL r
  | '?' :: 'c' :: r => ':' :: unescL r
  | '?' :: 'h' :: r => '#' :: unescL r
  | '?' :: 'e' :: r => unescL r
  | '?' :: 'u' :: a :: b :: c :: d :: e :: f :: r =>
    Char.ofNat (unhex6 a b c d e f) :: unescL r
  | '$' :: r => '%' :: unescL r
  | c :: r => c :: unescL r
  | [] => []

/-- Undo `escL`. `escBody` never writes `?p`, so `_?p` only ever starts an
    escape as a leading `%`. -/
@[expose] def decL : List Char → List Char
  | '_' :: '?' :: 'p' :: r => '%' :: unescL r
  | l => unescL l

/-! ## Framing -/

/-- `ts` joined by `sep`. -/
@[expose] def joinBy (sep : Char) : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: y :: rest => x ++ sep :: joinBy sep (y :: rest)

/-- Split at every `sep`: the left inverse of `joinBy` on lists none of
    whose parts contains `sep`. -/
@[expose] def splitBy (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: r =>
    if c = sep then [] :: splitBy sep r
    else match splitBy sep r with
      | s :: ss => (c :: s) :: ss
      | [] => [[c]]

/-- `c` prepended to the first part. -/
@[expose] def consHead (c : Char) : List (List Char) → List (List Char)
  | s :: ss => (c :: s) :: ss
  | [] => [[c]]

/-- A path's `::`-segments. -/
@[expose] def splitPath : List Char → List (List Char)
  | ':' :: ':' :: r => [] :: splitPath r
  | c :: r => consHead c (splitPath r)
  | [] => [[]]

/-- Segments joined by `::`. -/
@[expose] def joinPath : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: t :: r => s ++ ':' :: ':' :: joinPath (t :: r)

/-- A Verus path as a token: its segments, each escaped, joined by `.`. -/
@[expose] def escPathL (l : List Char) : List Char := joinBy '.' ((splitPath l).map escL)

/-- Undo `escPathL`. -/
@[expose] def unescPathL (t : List Char) : List Char := joinPath ((splitBy '.' t).map decL)

/-- A token. -/
abbrev Tok := List Char

/-- A Verus path as a token. -/
@[expose] def pathTok (p : String) : Tok := escPathL p.toList

/-- Any other Verus-given string as a token. -/
@[expose] def nameTok (s : String) : Tok := escL s.toList

/-- A number as a token. -/
@[expose] def natTok (n : Nat) : Tok := (toString n).toList

/-- A fixed word as a token. -/
@[expose] def wordTok (s : String) : Tok := s.toList

@[expose] def pathOf (t : Tok) : String := String.ofList (unescPathL t)
@[expose] def nameOf (t : Tok) : String := String.ofList (decL t)
@[expose] def natOf (t : Tok) : Nat := Nat.ofDigitChars 10 t 0

/-- Tokens joined by `!`. -/
@[expose] def frame (ts : List Tok) : String := String.ofList (joinBy '!' ts)

/-- A name's tokens. -/
@[expose] def unframe (s : String) : List Tok := splitBy '!' s.toList

/-! ## Words -/

/-- The fixed words of the encoding: the tags of `Ident`, `Local` and `Label`
    and of their nested payloads. -/
inductive Word where
  | w_verus | w_ctor | w_ty | w_fndef | w_fnval | w_specfn | w_apply | w_box | w_unbox
  | w_has_type | w_has_resolved | w_spec | w_bound | w_assoc | w_member | w_ensures | w_witness
  | w_as | w_assoc_as | w_closure | w_stub | w_default_body | w_def | w_axiom | w_result_typing
  | w_closure_has_type | w_box_unbox | w_unbox_box | w_box_has_type | w_unbox_int
  | w_int_bridge | w_pow2 | w_apply_has_type | w_spec_fn_ext | w_implied | w_coherence
  | w_default | w_member_def | w_call_ensures_def | w_call_requires_def
  | w_assoc_def | w_impl_bound | w_bound_ax | w_has_type_case | w_has_resolved_case
  | w_has_type_bridge | w_has_resolved_bridge | w_ext_eq | w_ext_eq_deep | w_Int | w_Nat | w_U
  | w_I | w_USize | w_ISize | w_Char | w_Bool | w_Ref | w_Box | w_Rc | w_Arc | w_Ghost
  | w_Tracked | w_Never | w_ConstPtr | w_NoAllocator | w_Slice | w_MutRef | w_Array
  | w_ConstInt | w_Ptr | w_Dt | w_DtMutRef | w_FnDef | w_SpecFn | w_bool | w_int | w_slice
  | w_mutref | w_array | w_dt | w_typaram | w_pointee_metadata | w_const | w_const_neg | w_nat
  | w_u | w_i | w_usize | w_isize | w_char | w_seq | w_ptr | w_decoration | w_dt_mutref
  | w_sized | w_meta_sized | w_trait | w_mut | w_tp | w_wit | w_own_tp | w_own_wit | w_dest
  | w_assert | w_assume | w_dead_end | w_return_ensures | w_loop_inv | w_loop_typ_inv
  | w_loop_var_typ | w_loop_no_normal_exit | w_loop_exit_inv | w_break | w_continue | w_typeq
  | w_ret_has_type | w_requires | w_inherited_requires | w_inherited_requires_unknown
  | w_ensures_impl | w_unknown_requires
  deriving BEq, Repr, DecidableEq

/-- A word as it is written. -/
@[expose] def Word.word : Word → String
  | .w_verus => "verus"
  | .w_ctor => "ctor"
  | .w_ty => "ty"
  | .w_fndef => "fndef"
  | .w_fnval => "fnval"
  | .w_specfn => "specfn"
  | .w_apply => "apply"
  | .w_box => "box"
  | .w_unbox => "unbox"
  | .w_has_type => "has_type"
  | .w_has_resolved => "has_resolved"
  | .w_spec => "spec"
  | .w_bound => "bound"
  | .w_assoc => "assoc"
  | .w_member => "member"
  | .w_ensures => "ensures"
  | .w_witness => "witness"
  | .w_as => "as"
  | .w_assoc_as => "assoc_as"
  | .w_closure => "closure"
  | .w_stub => "stub"
  | .w_default_body => "default_body"
  | .w_def => "def"
  | .w_axiom => "axiom"
  | .w_result_typing => "result_typing"
  | .w_closure_has_type => "closure_has_type"
  | .w_box_unbox => "box_unbox"
  | .w_unbox_box => "unbox_box"
  | .w_box_has_type => "box_has_type"
  | .w_unbox_int => "unbox_int"
  | .w_int_bridge => "int_bridge"
  | .w_pow2 => "pow2"
  | .w_apply_has_type => "apply_has_type"
  | .w_spec_fn_ext => "spec_fn_ext"
  | .w_implied => "implied"
  | .w_coherence => "coherence"
  | .w_default => "default"
  | .w_member_def => "member_def"
  | .w_call_ensures_def => "call_ensures_def"
  | .w_call_requires_def => "call_requires_def"
  | .w_assoc_def => "assoc_def"
  | .w_impl_bound => "impl_bound"
  | .w_bound_ax => "bound_ax"
  | .w_has_type_case => "has_type_case"
  | .w_has_resolved_case => "has_resolved_case"
  | .w_has_type_bridge => "has_type_bridge"
  | .w_has_resolved_bridge => "has_resolved_bridge"
  | .w_ext_eq => "ext_eq"
  | .w_ext_eq_deep => "ext_eq_deep"
  | .w_Int => "Int"
  | .w_Nat => "Nat"
  | .w_U => "U"
  | .w_I => "I"
  | .w_USize => "USize"
  | .w_ISize => "ISize"
  | .w_Char => "Char"
  | .w_Bool => "Bool"
  | .w_Ref => "Ref"
  | .w_Box => "Box"
  | .w_Rc => "Rc"
  | .w_Arc => "Arc"
  | .w_Ghost => "Ghost"
  | .w_Tracked => "Tracked"
  | .w_Never => "Never"
  | .w_ConstPtr => "ConstPtr"
  | .w_NoAllocator => "NoAllocator"
  | .w_Slice => "Slice"
  | .w_MutRef => "MutRef"
  | .w_Array => "Array"
  | .w_ConstInt => "ConstInt"
  | .w_Ptr => "Ptr"
  | .w_Dt => "Dt"
  | .w_DtMutRef => "DtMutRef"
  | .w_FnDef => "FnDef"
  | .w_SpecFn => "SpecFn"
  | .w_bool => "bool"
  | .w_int => "int"
  | .w_slice => "slice"
  | .w_mutref => "mutref"
  | .w_array => "array"
  | .w_dt => "dt"
  | .w_typaram => "typaram"
  | .w_pointee_metadata => "pointee_metadata"
  | .w_const => "const"
  | .w_const_neg => "const_neg"
  | .w_nat => "nat"
  | .w_u => "u"
  | .w_i => "i"
  | .w_usize => "usize"
  | .w_isize => "isize"
  | .w_char => "char"
  | .w_seq => "seq"
  | .w_ptr => "ptr"
  | .w_decoration => "decoration"
  | .w_dt_mutref => "dt_mutref"
  | .w_sized => "sized"
  | .w_meta_sized => "meta_sized"
  | .w_trait => "trait"
  | .w_mut => "mut"
  | .w_tp => "tp"
  | .w_wit => "wit"
  | .w_own_tp => "own_tp"
  | .w_own_wit => "own_wit"
  | .w_dest => "dest"
  | .w_assert => "assert"
  | .w_assume => "assume"
  | .w_dead_end => "dead_end"
  | .w_return_ensures => "return_ensures"
  | .w_loop_inv => "loop_inv"
  | .w_loop_typ_inv => "loop_typ_inv"
  | .w_loop_var_typ => "loop_var_typ"
  | .w_loop_no_normal_exit => "loop_no_normal_exit"
  | .w_loop_exit_inv => "loop_exit_inv"
  | .w_break => "break"
  | .w_continue => "continue"
  | .w_typeq => "typeq"
  | .w_ret_has_type => "ret_has_type"
  | .w_requires => "requires"
  | .w_inherited_requires => "inherited_requires"
  | .w_inherited_requires_unknown => "inherited_requires_unknown"
  | .w_ensures_impl => "ensures_impl"
  | .w_unknown_requires => "unknown_requires"

/-- Every `Word`, for `Word.ofWord?`. -/
@[expose] def Word.all : List Word :=
  [.w_verus, .w_ctor, .w_ty, .w_fndef, .w_fnval, .w_specfn, .w_apply, .w_box, .w_unbox,
   .w_has_type, .w_has_resolved, .w_spec, .w_bound, .w_assoc, .w_member, .w_ensures,
   .w_witness, .w_as, .w_assoc_as, .w_closure, .w_stub, .w_default_body, .w_def, .w_axiom,
   .w_result_typing, .w_closure_has_type, .w_box_unbox, .w_unbox_box, .w_box_has_type,
   .w_unbox_int, .w_int_bridge, .w_pow2, .w_apply_has_type, .w_spec_fn_ext, .w_implied,
   .w_coherence, .w_default, .w_member_def, .w_call_ensures_def,
   .w_call_requires_def, .w_assoc_def, .w_impl_bound, .w_bound_ax, .w_has_type_case,
   .w_has_resolved_case, .w_has_type_bridge, .w_has_resolved_bridge, .w_ext_eq, .w_ext_eq_deep,
   .w_Int, .w_Nat, .w_U, .w_I, .w_USize, .w_ISize, .w_Char, .w_Bool, .w_Ref, .w_Box, .w_Rc,
   .w_Arc, .w_Ghost, .w_Tracked, .w_Never, .w_ConstPtr, .w_NoAllocator, .w_Slice, .w_MutRef,
   .w_Array, .w_ConstInt, .w_Ptr, .w_Dt, .w_DtMutRef, .w_FnDef, .w_SpecFn, .w_bool, .w_int,
   .w_slice, .w_mutref, .w_array, .w_dt, .w_typaram, .w_pointee_metadata, .w_const,
   .w_const_neg, .w_nat, .w_u, .w_i, .w_usize, .w_isize, .w_char, .w_seq, .w_ptr,
   .w_decoration, .w_dt_mutref, .w_sized, .w_meta_sized, .w_trait, .w_mut, .w_tp, .w_wit,
   .w_own_tp, .w_own_wit, .w_dest, .w_assert, .w_assume, .w_dead_end, .w_return_ensures,
   .w_loop_inv, .w_loop_typ_inv, .w_loop_var_typ, .w_loop_no_normal_exit, .w_loop_exit_inv,
   .w_break, .w_continue, .w_typeq, .w_ret_has_type, .w_requires, .w_inherited_requires,
   .w_inherited_requires_unknown, .w_ensures_impl, .w_unknown_requires]

/-- The `Word` written `s`. -/
@[expose] def Word.ofWord? (s : String) : Option Word :=
  Word.all.find? (·.word == s)

/-- A prelude name's word. -/
@[expose] def Prelude.word : Prelude → String
  | .poly => "Poly"
  | .verusType => "VerusType"
  | .mutRef => "MutRef"
  | .mutRefCtor => "mutref_mk"
  | .height => "Height"
  | .hasType => "has_type"
  | .hasResolved => "has_resolved"
  | .extEq => "ext_eq"
  | .extEqDeep => "ext_eq_deep"
  | .bitAnd => "bit_and"
  | .bitOr => "bit_or"
  | .bitXor => "bit_xor"
  | .bitShl => "bit_shl"
  | .bitShlSigned => "bit_shl_signed"
  | .bitShr => "bit_shr"
  | .seqUpdate => "seq_update"
  | .pow2 => "pow2"
  | .unsignedMax => "unsigned_max"
  | .signedMin => "signed_min"
  | .signedMax => "signed_max"
  | .natClip => "nat_clip"
  | .charClip => "char_clip"
  | .signedWrap => "signed_wrap"
  | .heightFn => "height"
  | .heightLt => "height_lt"
  | .heightOrder => "height_order"
  | .heightRecFun => "height_rec_fun"
  | .sizedBound => "sized_bound"
  | .metaSizedBound => "meta_sized_bound"
  | .callRequires => "call_requires"
  | .callEnsures => "call_ensures"
  | .pointeeMetadata => "pointee_metadata"
  | .heightOrderReflexive => "height_order_reflexive"
  | .heightOrderAntisymmetric => "height_order_antisymmetric"
  | .heightOrderTransitive => "height_order_transitive"
  | .heightLtIsStrict => "height_lt_is_strict"
  | .heightLtInt => "height_lt_int"
  | .seqUpdateLength => "seq_update_length"
  | .seqUpdateSame => "seq_update_same"
  | .seqUpdateOther => "seq_update_other"
  | .pointeeMetadataSlice => "pointee_metadata_slice"
  | .pointeeMetadataSized => "pointee_metadata_sized"

/-- Every `Prelude`, for `Prelude.ofWord?`. -/
@[expose] def Prelude.all : List Prelude :=
  [.poly, .verusType, .mutRef, .mutRefCtor, .height, .hasType, .hasResolved, .extEq,
   .extEqDeep, .bitAnd, .bitOr, .bitXor, .bitShl, .bitShlSigned, .bitShr, .seqUpdate, .pow2,
   .unsignedMax, .signedMin, .signedMax, .natClip, .charClip, .signedWrap,
   .heightFn, .heightLt, .heightOrder, .heightRecFun,
   .sizedBound, .metaSizedBound, .callRequires, .callEnsures, .pointeeMetadata,
   .heightOrderReflexive, .heightOrderAntisymmetric, .heightOrderTransitive, .heightLtIsStrict,
   .heightLtInt, .seqUpdateLength, .seqUpdateSame, .seqUpdateOther, .pointeeMetadataSlice,
   .pointeeMetadataSized]

/-- The `Prelude` written `s`. -/
@[expose] def Prelude.ofWord? (s : String) : Option Prelude :=
  Prelude.all.find? (·.word == s)

/-- A generated binder's word. -/
@[expose] def Gen.word : Gen → String
  | .x => "x"
  | .y => "y"
  | .z => "z"
  | .p => "p"
  | .n => "n"
  | .s => "s"
  | .i => "i"
  | .v => "v"
  | .w => "w"
  | .f => "f"
  | .g => "g"
  | .cur => "cur"
  | .prev => "prev"
  | .args => "args"
  | .out => "out"
  | .impl => "impl"
  | .res => "res"
  | .a => "a"
  | .ty => "ty"

/-- Every `Gen`, for `Gen.ofWord?`. -/
@[expose] def Gen.all : List Gen :=
  [.x, .y, .z, .p, .n, .s, .i, .v, .w, .f, .g, .cur, .prev, .args, .out, .impl, .res, .a, .ty]

/-- The `Gen` written `s`. -/
@[expose] def Gen.ofWord? (s : String) : Option Gen :=
  Gen.all.find? (·.word == s)

/-! ## Tokens -/

@[expose] def TraitRef.toks : TraitRef → List Tok
  | .sized => [wordTok Word.w_sized.word]
  | .metaSized => [wordTok Word.w_meta_sized.word]
  | .path p => [wordTok Word.w_trait.word, pathTok p]

@[expose] def TraitRef.ofToks : List Tok → Option TraitRef
  | [w] => match Word.ofWord? (String.ofList w) with
    | some Word.w_sized => some .sized
    | some Word.w_meta_sized => some .metaSized
    | _ => none
  | [w, p] => match Word.ofWord? (String.ofList w) with
    | some Word.w_trait => some (.path (pathOf p))
    | _ => none
  | _ => none

@[expose] def IntKind.toks : IntKind → List Tok
  | .int => [wordTok Word.w_int.word]
  | .nat => [wordTok Word.w_nat.word]
  | .u w => [wordTok Word.w_u.word, natTok w]
  | .i w => [wordTok Word.w_i.word, natTok w]
  | .usize => [wordTok Word.w_usize.word]
  | .isize => [wordTok Word.w_isize.word]
  | .char => [wordTok Word.w_char.word]

@[expose] def TyCtor.toks : TyCtor → List Tok
  | .int => [wordTok Word.w_Int.word] | .nat => [wordTok Word.w_Nat.word]
  | .u => [wordTok Word.w_U.word] | .i => [wordTok Word.w_I.word]
  | .usize => [wordTok Word.w_USize.word] | .isize => [wordTok Word.w_ISize.word]
  | .char => [wordTok Word.w_Char.word] | .bool => [wordTok Word.w_Bool.word]
  | .ref => [wordTok Word.w_Ref.word] | .box => [wordTok Word.w_Box.word]
  | .rc => [wordTok Word.w_Rc.word] | .arc => [wordTok Word.w_Arc.word]
  | .ghost => [wordTok Word.w_Ghost.word] | .tracked => [wordTok Word.w_Tracked.word]
  | .never => [wordTok Word.w_Never.word] | .constPtr => [wordTok Word.w_ConstPtr.word]
  | .noAllocator => [wordTok Word.w_NoAllocator.word] | .slice => [wordTok Word.w_Slice.word]
  | .mutRef => [wordTok Word.w_MutRef.word] | .array => [wordTok Word.w_Array.word]
  | .constInt => [wordTok Word.w_ConstInt.word] | .ptr => [wordTok Word.w_Ptr.word]
  | .dt p => [wordTok Word.w_Dt.word, pathTok p]
  | .dtMutRef => [wordTok Word.w_DtMutRef.word]
  | .fnDef p => [wordTok Word.w_FnDef.word, pathTok p]
  | .specFn n => [wordTok Word.w_SpecFn.word, natTok n]

@[expose] def Head.toks : Head → List Tok
  | .bool => [wordTok Word.w_bool.word] | .int => [wordTok Word.w_int.word]
  | .slice => [wordTok Word.w_slice.word] | .mutRef => [wordTok Word.w_mutref.word]
  | .array => [wordTok Word.w_array.word]
  | .dt p => [wordTok Word.w_dt.word, pathTok p]
  | .fnDef p => [wordTok Word.w_fndef.word, pathTok p]
  | .specFn n => [wordTok Word.w_specfn.word, natTok n]
  | .tyParam n => [wordTok Word.w_typaram.word, nameTok n]
  | .assoc tr x => [wordTok Word.w_assoc.word, pathTok tr, nameTok x]
  | .pointeeMetadata => [wordTok Word.w_pointee_metadata.word]
  | .constInt (.ofNat m) => [wordTok Word.w_const.word, natTok m]
  | .constInt (.negSucc m) => [wordTok Word.w_const_neg.word, natTok m]

@[expose] def PredHead.toks : PredHead → List Tok
  | .int k => k.toks
  | .dt p => [wordTok Word.w_dt.word, pathTok p]
  | .mutRef => [wordTok Word.w_mutref.word]
  | .slice => [wordTok Word.w_slice.word]
  | .array => [wordTok Word.w_array.word]
  | .specFn n => [wordTok Word.w_specfn.word, natTok n]

@[expose] def Case.toks : Case → List Tok
  | .decoration i => [wordTok Word.w_decoration.word, natTok i]
  | .mutRef => [wordTok Word.w_mutref.word]
  | .slice => [wordTok Word.w_slice.word]
  | .seq => [wordTok Word.w_seq.word]
  | .array => [wordTok Word.w_array.word]
  | .ptr => [wordTok Word.w_ptr.word]
  | .dt p => [wordTok Word.w_dt.word, pathTok p]
  | .dtMutRef => [wordTok Word.w_dt_mutref.word]
  | .specFn n => [wordTok Word.w_specfn.word, natTok n]

/-- A tag and the tokens after it. -/
@[expose] def tagged (w : Word) (ts : List Tok) : List Tok := wordTok w.word :: ts

/-- The tokens of a top-level name. -/
@[expose] def Ident.toks : Ident → List Tok
  | .item p => [pathTok p]
  | .prelude q => tagged Word.w_verus [wordTok q.word]
  | .ctor dt v => tagged Word.w_ctor [pathTok dt, nameTok v]
  | .tyCtor c => tagged Word.w_ty c.toks
  | .fnDefSort p => tagged Word.w_fndef [pathTok p]
  | .fnDefVal p => tagged Word.w_fnval [pathTok p]
  | .specFnSort n => tagged Word.w_specfn [natTok n]
  | .specFnApply n => tagged Word.w_apply [natTok n]
  | .box h => tagged Word.w_box h.toks
  | .unbox h => tagged Word.w_unbox h.toks
  | .hasType h => tagged Word.w_has_type h.toks
  | .hasResolved h => tagged Word.w_has_resolved h.toks
  | .traitSpec tr => tagged Word.w_spec [pathTok tr]
  | .traitBound tr => tagged Word.w_bound [pathTok tr]
  | .assocType tr x => tagged Word.w_assoc [pathTok tr, nameTok x]
  | .member tr m => tagged Word.w_member [pathTok tr, nameTok m]
  | .memberEnsures tr m => tagged Word.w_ensures [pathTok tr, nameTok m]
  | .implWitness impl => tagged Word.w_witness [pathTok impl]
  | .superProj tr sup => tagged Word.w_as (pathTok tr :: sup.toks)
  | .assocBoundProj tr i sup => tagged Word.w_assoc_as (pathTok tr :: natTok i :: sup.toks)
  | .closure span => tagged Word.w_closure [nameTok span]
  | .stub fn nTy args res =>
    tagged Word.w_stub [pathTok fn, natTok nTy, nameTok args, nameTok res]
  | .defaultBody m => tagged Word.w_default_body [pathTok m]
  | .defOf i => tagged Word.w_def i.toks
  | .fnAxiom f => tagged Word.w_axiom [pathTok f]
  | .resultTyping i => tagged Word.w_result_typing i.toks
  | .closureHasType span => tagged Word.w_closure_has_type [nameTok span]
  | .boxRoundTrip h => tagged Word.w_box_unbox h.toks
  | .unboxRoundTrip h => tagged Word.w_unbox_box h.toks
  | .boxHasType i => tagged Word.w_box_has_type [natTok i]
  | .unboxInt i => tagged Word.w_unbox_int [natTok i]
  | .intBridge i => tagged Word.w_int_bridge [natTok i]
  | .pow2At w => tagged Word.w_pow2 [natTok w]
  | .specFnApplyHasType i => tagged Word.w_apply_has_type [natTok i]
  | .specFnExt i => tagged Word.w_spec_fn_ext [natTok i]
  | .traitImplied tr i => tagged Word.w_implied [pathTok tr, natTok i]
  | .coherence impl i => tagged Word.w_coherence [pathTok impl, natTok i]
  | .inheritedDefault impl m => tagged Word.w_default [pathTok impl, nameTok m]
  | .implMemberDef impl m => tagged Word.w_member_def [pathTok impl, nameTok m]
  | .implCallReqEnsDef impl true => tagged Word.w_call_ensures_def [pathTok impl]
  | .implCallReqEnsDef impl false => tagged Word.w_call_requires_def [pathTok impl]
  | .assocTypeDef impl x => tagged Word.w_assoc_def [pathTok impl, nameTok x]
  | .implBound impl => tagged Word.w_impl_bound [pathTok impl]
  | .boundAx t i => tagged Word.w_bound_ax (natTok i :: t.toks)
  | .caseAx .hasType c => tagged Word.w_has_type_case c.toks
  | .caseAx .hasResolved c => tagged Word.w_has_resolved_case c.toks
  | .bridgeAx .hasType c => tagged Word.w_has_type_bridge c.toks
  | .bridgeAx .hasResolved c => tagged Word.w_has_resolved_bridge c.toks
  | .extEqAx true i => tagged Word.w_ext_eq_deep [natTok i]
  | .extEqAx false i => tagged Word.w_ext_eq [natTok i]

/-- The tokens of a scoped name. -/
@[expose] def Local.toks : Local → List Tok
  | .sst v => [nameTok v]
  | .mutCopy v => tagged Word.w_mut [nameTok v]
  | .tyParam n => tagged Word.w_tp [nameTok n]
  | .witness b => tagged Word.w_wit [nameTok b]
  | .ownTy n => tagged Word.w_own_tp [nameTok n]
  | .ownWitness b => tagged Word.w_own_wit [nameTok b]
  | .callDest pos => tagged Word.w_dest (natTok pos.length :: pos.map natTok)
  | .gen b i => [wordTok b.word, natTok i]

/-- The tokens of a label. -/
@[expose] def Label.toks : Label → List Tok
  | .assert => [wordTok Word.w_assert.word]
  | .assume => [wordTok Word.w_assume.word]
  | .deadEnd => [wordTok Word.w_dead_end.word]
  | .retEnsures i => tagged Word.w_return_ensures [natTok i]
  | .loopInv i => tagged Word.w_loop_inv [natTok i]
  | .loopTypInv i => tagged Word.w_loop_typ_inv [natTok i]
  | .loopVarTyp v i => tagged Word.w_loop_var_typ [nameTok v, natTok i]
  | .loopNoNormalExit => [wordTok Word.w_loop_no_normal_exit.word]
  | .loopExitInv i => tagged Word.w_loop_exit_inv [natTok i]
  | .loopBreak id => tagged Word.w_break [natTok id]
  | .loopContinue id => tagged Word.w_continue [natTok id]
  | .bound f i => tagged Word.w_bound [pathTok f, natTok i]
  | .typEq f i => tagged Word.w_typeq [pathTok f, natTok i]
  | .const f i => tagged Word.w_const [pathTok f, natTok i]
  | .hasType f p => tagged Word.w_has_type [pathTok f, nameTok p]
  | .retHasType f => tagged Word.w_ret_has_type [pathTok f]
  | .requires f i => tagged Word.w_requires [pathTok f, natTok i]
  | .inheritedRequires f i => tagged Word.w_inherited_requires [pathTok f, natTok i]
  | .inheritedRequiresUnknown f => tagged Word.w_inherited_requires_unknown [pathTok f]
  | .ensuresImpl f => tagged Word.w_ensures_impl [pathTok f]
  | .ensures f i => tagged Word.w_ensures [pathTok f, natTok i]
  | .stubUnknownRequires stub => tagged Word.w_unknown_requires stub.toks

/-! ## Reading names back -/

/-- The word a token is. -/
@[expose] def wordOf? (t : Tok) : Option Word := Word.ofWord? (String.ofList t)

@[expose] def IntKind.ofToks : List Tok → Option IntKind
  | [w] => match wordOf? w with
    | some Word.w_int => some .int | some Word.w_nat => some .nat
    | some Word.w_usize => some .usize | some Word.w_isize => some .isize
    | some Word.w_char => some .char | _ => none
  | [w, n] => match wordOf? w with
    | some Word.w_u => some (.u (natOf n)) | some Word.w_i => some (.i (natOf n))
    | _ => none
  | _ => none

@[expose] def TyCtor.ofToks : List Tok → Option TyCtor
  | [w] => match wordOf? w with
    | some Word.w_Int => some .int | some Word.w_Nat => some .nat | some Word.w_U => some .u
    | some Word.w_I => some .i | some Word.w_USize => some .usize | some Word.w_ISize => some .isize
    | some Word.w_Char => some .char | some Word.w_Bool => some .bool | some Word.w_Ref => some .ref
    | some Word.w_Box => some .box | some Word.w_Rc => some .rc | some Word.w_Arc => some .arc
    | some Word.w_Ghost => some .ghost | some Word.w_Tracked => some .tracked
    | some Word.w_Never => some .never | some Word.w_ConstPtr => some .constPtr
    | some Word.w_NoAllocator => some .noAllocator | some Word.w_Slice => some .slice
    | some Word.w_MutRef => some .mutRef | some Word.w_Array => some .array
    | some Word.w_ConstInt => some .constInt | some Word.w_Ptr => some .ptr
    | some Word.w_DtMutRef => some .dtMutRef | _ => none
  | [w, a] => match wordOf? w with
    | some Word.w_Dt => some (.dt (pathOf a)) | some Word.w_FnDef => some (.fnDef (pathOf a))
    | some Word.w_SpecFn => some (.specFn (natOf a)) | _ => none
  | _ => none

@[expose] def Head.ofToks : List Tok → Option Head
  | [w] => match wordOf? w with
    | some Word.w_bool => some .bool | some Word.w_int => some .int | some Word.w_slice => some .slice
    | some Word.w_mutref => some .mutRef | some Word.w_array => some .array
    | some Word.w_pointee_metadata => some .pointeeMetadata | _ => none
  | [w, a] => match wordOf? w with
    | some Word.w_dt => some (.dt (pathOf a)) | some Word.w_fndef => some (.fnDef (pathOf a))
    | some Word.w_specfn => some (.specFn (natOf a)) | some Word.w_typaram => some (.tyParam (nameOf a))
    | some Word.w_const => some (.constInt (.ofNat (natOf a)))
    | some Word.w_const_neg => some (.constInt (.negSucc (natOf a)))
    | _ => none
  | [w, a, b] => match wordOf? w with
    | some Word.w_assoc => some (.assoc (pathOf a) (nameOf b)) | _ => none
  | _ => none

@[expose] def PredHead.ofToks (ts : List Tok) : Option PredHead :=
  match ts with
  | [w] => match wordOf? w with
    | some Word.w_mutref => some .mutRef | some Word.w_slice => some .slice
    | some Word.w_array => some .array | _ => (IntKind.ofToks ts).map .int
  | [w, a] => match wordOf? w with
    | some Word.w_dt => some (.dt (pathOf a)) | some Word.w_specfn => some (.specFn (natOf a))
    | _ => (IntKind.ofToks ts).map .int
  | _ => none

@[expose] def Case.ofToks : List Tok → Option Case
  | [w] => match wordOf? w with
    | some Word.w_mutref => some .mutRef | some Word.w_slice => some .slice | some Word.w_seq => some .seq
    | some Word.w_array => some .array | some Word.w_ptr => some .ptr
    | some Word.w_dt_mutref => some .dtMutRef | _ => none
  | [w, a] => match wordOf? w with
    | some Word.w_decoration => some (.decoration (natOf a)) | some Word.w_dt => some (.dt (pathOf a))
    | some Word.w_specfn => some (.specFn (natOf a)) | _ => none
  | _ => none

/-- Read a top-level name's tokens back. -/
@[expose] def Ident.ofToks : List Tok → Option Ident
  | [] => none
  | [p] => some (.item (pathOf p))
  | w :: r :: rs =>
    let rest := r :: rs
    match wordOf? w with
    | some Word.w_verus => match rest with
      | [q] => (Prelude.ofWord? (String.ofList q)).map .prelude
      | _ => none
    | some Word.w_ty => (TyCtor.ofToks rest).map .tyCtor
    | some Word.w_box => (Head.ofToks rest).map .box
    | some Word.w_unbox => (Head.ofToks rest).map .unbox
    | some Word.w_has_type => (PredHead.ofToks rest).map .hasType
    | some Word.w_has_resolved => (PredHead.ofToks rest).map .hasResolved
    | some Word.w_box_unbox => (Head.ofToks rest).map .boxRoundTrip
    | some Word.w_unbox_box => (Head.ofToks rest).map .unboxRoundTrip
    | some Word.w_has_type_case => (Case.ofToks rest).map (.caseAx .hasType)
    | some Word.w_has_resolved_case => (Case.ofToks rest).map (.caseAx .hasResolved)
    | some Word.w_has_type_bridge => (Case.ofToks rest).map (.bridgeAx .hasType)
    | some Word.w_has_resolved_bridge => (Case.ofToks rest).map (.bridgeAx .hasResolved)
    | some Word.w_def => (Ident.ofToks rest).map .defOf
    | some Word.w_result_typing => (Ident.ofToks rest).map .resultTyping
    | some Word.w_as => match rest with
      | tr :: sup => (TraitRef.ofToks sup).map (.superProj (pathOf tr))
      | _ => none
    | some Word.w_assoc_as => match rest with
      | tr :: i :: sup => (TraitRef.ofToks sup).map (.assocBoundProj (pathOf tr) (natOf i))
      | _ => none
    | some Word.w_bound_ax => match rest with
      | i :: t => (TraitRef.ofToks t).map (.boundAx · (natOf i))
      | _ => none
    | some tag => match tag, rest with
      | Word.w_ctor, [d, v] => some (.ctor (pathOf d) (nameOf v))
      | Word.w_fndef, [p] => some (.fnDefSort (pathOf p))
      | Word.w_fnval, [p] => some (.fnDefVal (pathOf p))
      | Word.w_specfn, [n] => some (.specFnSort (natOf n))
      | Word.w_apply, [n] => some (.specFnApply (natOf n))
      | Word.w_spec, [p] => some (.traitSpec (pathOf p))
      | Word.w_bound, [p] => some (.traitBound (pathOf p))
      | Word.w_assoc, [p, x] => some (.assocType (pathOf p) (nameOf x))
      | Word.w_member, [p, m] => some (.member (pathOf p) (nameOf m))
      | Word.w_ensures, [p, m] => some (.memberEnsures (pathOf p) (nameOf m))
      | Word.w_witness, [p] => some (.implWitness (pathOf p))
      | Word.w_closure, [s] => some (.closure (nameOf s))
      | Word.w_stub, [f, n, a, r] => some (.stub (pathOf f) (natOf n) (nameOf a) (nameOf r))
      | Word.w_default_body, [p] => some (.defaultBody (pathOf p))
      | Word.w_axiom, [p] => some (.fnAxiom (pathOf p))
      | Word.w_closure_has_type, [s] => some (.closureHasType (nameOf s))
      | Word.w_box_has_type, [n] => some (.boxHasType (natOf n))
      | Word.w_unbox_int, [n] => some (.unboxInt (natOf n))
      | Word.w_int_bridge, [n] => some (.intBridge (natOf n))
      | Word.w_pow2, [n] => some (.pow2At (natOf n))
      | Word.w_apply_has_type, [n] => some (.specFnApplyHasType (natOf n))
      | Word.w_spec_fn_ext, [n] => some (.specFnExt (natOf n))
      | Word.w_implied, [p, n] => some (.traitImplied (pathOf p) (natOf n))
      | Word.w_coherence, [p, n] => some (.coherence (pathOf p) (natOf n))
      | Word.w_default, [p, m] => some (.inheritedDefault (pathOf p) (nameOf m))
      | Word.w_member_def, [p, m] => some (.implMemberDef (pathOf p) (nameOf m))
      | Word.w_call_ensures_def, [p] => some (.implCallReqEnsDef (pathOf p) true)
      | Word.w_call_requires_def, [p] => some (.implCallReqEnsDef (pathOf p) false)
      | Word.w_assoc_def, [p, x] => some (.assocTypeDef (pathOf p) (nameOf x))
      | Word.w_impl_bound, [p] => some (.implBound (pathOf p))
      | Word.w_ext_eq_deep, [n] => some (.extEqAx true (natOf n))
      | Word.w_ext_eq, [n] => some (.extEqAx false (natOf n))
      | _, _ => none
    | none => none

/-- Read a scoped name's tokens back. -/
@[expose] def Local.ofToks : List Tok → Option Local
  | [v] => some (.sst (nameOf v))
  | [w, a] => match Gen.ofWord? (String.ofList w) with
    | some b => some (.gen b (natOf a))
    | none => match wordOf? w with
      | some Word.w_mut => some (.mutCopy (nameOf a))
      | some Word.w_tp => some (.tyParam (nameOf a))
      | some Word.w_wit => some (.witness (nameOf a))
      | some Word.w_own_tp => some (.ownTy (nameOf a))
      | some Word.w_own_wit => some (.ownWitness (nameOf a))
      | some Word.w_dest => some (.callDest [])
      | _ => none
  | w :: _ :: pos => match wordOf? w with
    | some Word.w_dest => some (.callDest (pos.map natOf))
    | _ => none
  | [] => none

/-- Read a label's tokens back. -/
@[expose] def Label.ofToks : List Tok → Option Label
  | [w] => match wordOf? w with
    | some Word.w_assert => some .assert | some Word.w_assume => some .assume
    | some Word.w_dead_end => some .deadEnd
    | some Word.w_loop_no_normal_exit => some .loopNoNormalExit
    | _ => none
  | w :: rest => match wordOf? w with
    | some Word.w_unknown_requires => (Ident.ofToks rest).map .stubUnknownRequires
    | some tag => match tag, rest with
      | Word.w_return_ensures, [n] => some (.retEnsures (natOf n))
      | Word.w_loop_inv, [n] => some (.loopInv (natOf n))
      | Word.w_loop_typ_inv, [n] => some (.loopTypInv (natOf n))
      | Word.w_loop_var_typ, [v, n] => some (.loopVarTyp (nameOf v) (natOf n))
      | Word.w_loop_exit_inv, [n] => some (.loopExitInv (natOf n))
      | Word.w_break, [n] => some (.loopBreak (natOf n))
      | Word.w_continue, [n] => some (.loopContinue (natOf n))
      | Word.w_bound, [f, n] => some (.bound (pathOf f) (natOf n))
      | Word.w_typeq, [f, n] => some (.typEq (pathOf f) (natOf n))
      | Word.w_const, [f, n] => some (.const (pathOf f) (natOf n))
      | Word.w_has_type, [f, p] => some (.hasType (pathOf f) (nameOf p))
      | Word.w_ret_has_type, [f] => some (.retHasType (pathOf f))
      | Word.w_requires, [f, n] => some (.requires (pathOf f) (natOf n))
      | Word.w_inherited_requires, [f, n] => some (.inheritedRequires (pathOf f) (natOf n))
      | Word.w_inherited_requires_unknown, [f] => some (.inheritedRequiresUnknown (pathOf f))
      | Word.w_ensures_impl, [f] => some (.ensuresImpl (pathOf f))
      | Word.w_ensures, [f, n] => some (.ensures (pathOf f) (natOf n))
      | _, _ => none
    | none => none
  | [] => none

/-! ## Names -/

/-- The Core name of a top-level identifier. -/
@[expose] def Ident.name (i : Ident) : String := frame i.toks

/-- The Core name of a scoped identifier. -/
@[expose] def Local.name (l : Local) : String := frame l.toks

/-- The text of a label. -/
@[expose] def Label.name (l : Label) : String := frame l.toks

/-- The top-level identifier named `s`, if any: `Ident.name`'s left
    inverse. -/
@[expose] def Ident.ofName (s : String) : Option Ident := Ident.ofToks (unframe s)

/-- The scoped identifier named `s`, if any: `Local.name`'s left inverse. -/
@[expose] def Local.ofName (s : String) : Option Local := Local.ofToks (unframe s)

/-- The label written `s`, if any: `Label.name`'s left inverse. -/
@[expose] def Label.ofName (s : String) : Option Label := Label.ofToks (unframe s)

/-- Is `n` the name of a type parameter's `Local`? -/
@[expose] def Local.isTyParamName (n : String) : Bool :=
  match Local.ofName n with
  | some (.tyParam _) => true
  | _ => false

/-- The stub of `fn` taking `nTy` type arguments, at values of the sorts
    `args` and with the result sort `res` (`none` for a procedure without
    one). The sorts are written by Strata's `mangleTyArgs`, the result sort
    `t` as `mangleTyArgs [t]` and no result as `""`; the name determines
    all four (`Ident.stubAt_inj`). -/
@[expose] def Ident.stubAt (fn : String) (nTy : Nat) (args : List Lambda.LMonoTy)
    (res : Option Lambda.LMonoTy) : Ident :=
  .stub fn nTy (Core.NameMangling.mangleTyArgs args)
    ((res.map fun t => Core.NameMangling.mangleTyArgs [t]).getD "")

/-- Core's built-in sequence sort. -/
@[expose] def strataSeqSort : String := "Sequence"

/-- The name of a Strata operator. -/
@[expose] def StrataOp.name : StrataOp → String
  | .seqLength => "Sequence.length" | .seqSelect => "Sequence.select!"
  | .seqBuild => "Sequence.build" | .seqAppend => "Sequence.append"
  | .seqEmpty => "Sequence.empty"
  | .triggerGroupAddTrigger => "TriggerGroup.addTrigger"
  | .triggerGroupEmpty => "TriggerGroup.empty"
  | .triggersAddGroup => "Triggers.addGroup"
  | .triggersEmpty => "Triggers.empty"

/-! ## Datatype members

Core derives a tester and two selectors per field from a datatype
declaration, named after the datatype's sort and the names the declaration
gives the constructor and the fields: the tester is `D..<tester>` and the
selectors `D..<field>` and `D..<field>!`. `D` has no `..`, so each of these
has exactly one, which no name above has. -/

/-- The field `f` of variant `v`, as a Verus datatype's declaration names
    it: `v.f`. Neither escape contains `.`, so this is unique to `(v, f)`. -/
@[expose] def fieldName (v f : String) : Core.CoreIdent :=
  ⟨String.ofList (escL v.toList ++ '.' :: escL f.toList), ()⟩

/-- The field `f` of the `VerusType` constructor `c`: `c`'s tokens, then
    `.f`. -/
@[expose] def tyFieldName (c : TyCtor) (f : String) : Core.CoreIdent :=
  ⟨frame c.toks ++ "." ++ String.ofList (escL f.toList), ()⟩

/-- The tester of constructor `ctor` of the datatype of sort `sort`:
    `D..is<ctor>`, the name Core's grammar derives for it from the
    declaration, so that the printed program reads back. A constructor's
    name has a `!` after its first token and a field name has none, so this
    is no selector. -/
@[expose] def tester (sort ctor : Ident) : String := s!"{sort.name}..is{ctor.name}"

/-- The unchecked selector of field `f` of variant `v` of a Verus datatype
    (or the `&mut` pair) of sort `sort`. -/
@[expose] def selector (sort : Ident) (v f : String) : String :=
  s!"{sort.name}..{(fieldName v f).name}!"

/-- The unchecked selector of field `f` of the `VerusType` constructor `c`. -/
@[expose] def tySelector (c : TyCtor) (f : String) : String :=
  s!"{(Ident.prelude .verusType).name}..{(tyFieldName c f).name}!"

/-- A datatype's type parameter, as its Core declaration names it. -/
@[expose] def tyVar (n : String) : String := String.ofList (escL n.toList)

/-! ## Core identifiers -/

@[expose] def Ident.cid (i : Ident) : Core.CoreIdent := ⟨i.name, ()⟩
@[expose] def Local.cid (l : Local) : Core.CoreIdent := ⟨l.name, ()⟩
@[expose] def StrataOp.cid (o : StrataOp) : Core.CoreIdent := ⟨o.name, ()⟩

/-- The identifier of a name Core derives (a selector or tester). -/
@[expose] def derived (n : String) : Core.CoreIdent := ⟨n, ()⟩

/-- The sort of a declared datatype. -/
@[expose] def DtName.sort : DtName → Ident
  | .path p => .item p
  | .mutRef => .prelude .mutRef

/-- The constructor of variant `v` of a declared datatype. The `&mut` pair
    has the one variant. -/
@[expose] def DtName.ctor : DtName → String → Ident
  | .path p, v => .ctor p v
  | .mutRef, _ => .prelude .mutRefCtor

@[expose] def DtName.predHead : DtName → PredHead
  | .path p => .dt p
  | .mutRef => .mutRef

@[expose] def DtName.case : DtName → Case
  | .path p => .dt p
  | .mutRef => .dtMutRef

@[expose] def DtName.tyCtor : DtName → TyCtor
  | .path p => .dt p
  | .mutRef => .dtMutRef

/-- The bound predicate of a trait. -/
@[expose] def TraitRef.bound : TraitRef → Ident
  | .sized => .prelude .sizedBound
  | .metaSized => .prelude .metaSizedBound
  | .path p => .traitBound p

end Strata.Verus.Names

end
