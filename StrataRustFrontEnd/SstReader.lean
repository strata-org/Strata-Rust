/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataRustFrontEnd.SExpr
public import StrataRustFrontEnd.SstAst

import Strata.Util.Tactics

/-!
# Reading VIR-SST from Verus's S-expression log

Parses the S-expressions of an SST log (`verus --log vir-sst`, emitted as
one `<module>-sst.vir` per verified module) into the `Strata.Verus.Sst`
fragment. SST is normally built only during verification, so
`--no-verify` alone produces no SST log; `--build-sst` forces it.

The encoding is Verus's `ToDebugSNode` derive plus the custom impls in
`source/vir/src/printer.rs`:

- `Spanned<A>` → `(@ "span" a)`; `SpannedTyped<A>` → `(@@ "span" a typ)`;
- derived structs → `(Name :field v …)` with the trailing `X` dropped;
  derived enums → `(Variant args…)`, with a type-name head the SST-era
  printer always emits (`(Exp Binary (BinaryOp Arith (ArithOp Add)) …)`),
  which `normalize` strips;
- `Vec` → list, `Option::None` → the `None` atom, tuples → `(tuple …)`,
  `String` → quoted atom, `Binder` → `(-> name a)`, paths → `crate::…`.

The reader is deliberately lenient about field order and unknown fields
(struct fields are looked up by keyword), and deliberately strict about
unknown constructs.

Two things this reader must get exactly right:

* **Variable names.** SST renders a `VarIdent` structurally
  (`(VarIdent "i" (VarIdentDisambiguate VirRenumbered :is_stmt true
  :does_shadow false :id 0))`) and `varIdent` flattens it to a name by
  reimplementing Verus's `unique_var_name` (`def.rs`) suffix for suffix.
  Getting that wrong would collapse two distinct temporaries (`tmp%%` at
  different ids) into one name and silently shrink the verified set.

* **Nothing dropped silently.** A construct outside
  the fragment is a descriptive error naming it. The few nodes treated as
  transparent (`Box`/`Unbox`, trigger and diagnostic markers) are
  annotations with no semantic content, and each says so at its arm.
  Nodes that *are* semantic but whose shape does not fit the fragment's
  AST are desugared rather than dropped where that is possible at all.
-/

public section

namespace Strata.Verus.Sst

namespace Reader

/-- Why a node could not be read. -/
private inductive Err where
  /-- A construct the reader recognizes but does not ingest. Lenient
      ingestion skips the node it occurs in. -/
  | outside (msg : String)
  /-- The log does not have the shape this reader was written against: an
      unknown top-level node, a struct node under an unexpected head, or a
      required field missing. That is a change in Verus's log format, not
      a fragment gap, and skipping the node would silently shrink the
      verified set, so it fails ingestion outright. -/
  | malformed (msg : String)

private abbrev M := Except Err

/-- A plain message is a fragment gap; a format mismatch is thrown as
    `.malformed` explicitly. -/
private instance : MonadExceptOf String M where
  throw m := throw (Err.outside m)
  tryCatch x h := match x with
    | .error (.outside m) => h m
    | r => r

/-- Look up a `:keyword` field in a derived-struct node's argument list. -/
private def field? (args : List SExpr) (name : String) : Option SExpr :=
  let rec go : List SExpr → Option SExpr
    | .atom a :: v :: rest =>
      if a == ":" ++ name then some v else go (v :: rest)
    | _ :: rest => go rest
    | [] => none
  go args

private def field (args : List SExpr) (name what : String) : M SExpr :=
  match field? args name with
  | some v => return v
  | none => throwThe Err (.malformed s!"{what}: missing :{name} field")

/-- `(Head args…)` split. -/
private def headed (e : SExpr) (what : String) : M (String × List SExpr) := do
  match e with
  | .list (.atom h :: args) => return (h, args)
  | _ => throwThe Err (.malformed s!"{what}: expected a headed list, got {Std.format e}")

/-- The arguments of a struct node, which must be headed `head`. -/
private def struct (e : SExpr) (head : String) : M (List SExpr) := do
  let (h, args) ← headed e head
  if h != head then throwThe Err (.malformed s!"expected {head}, got {h}")
  return args

/-- A payload-free enum node. -/
private def enumHead (e : SExpr) (what : String) : M String := do
  let (h, args) ← headed e what
  unless args.isEmpty do
    throw s!"{what} {h} carries arguments the reader would drop: {Std.format e}"
  return h

private def asAtom (e : SExpr) (what : String) : M String := do
  match e with
  | .atom a => return a
  | _ => throw s!"{what}: expected an atom, got {Std.format e}"

private def asList (e : SExpr) (what : String) : M (List SExpr) := do
  match e with
  | .list es => return es
  | _ => throw s!"{what}: expected a list, got {Std.format e}"

private def asString (e : SExpr) (what : String) : M String := do
  match e.asString? with
  | some s => return s
  -- `asString?` also fails on a body whose escaping `vir::printer::escape`
  -- could not have produced, so name that possibility: it points at a
  -- corrupt log rather than at the wrong node being read.
  | none =>
    throw s!"{what}: expected a quoted string with well-formed escapes, \
      got {Std.format e}"

private def asNat (e : SExpr) (what : String) : M Nat := do
  let a ← asAtom e what
  match a.toNat? with
  | some n => return n
  | none => throw s!"{what}: expected a Nat, got {a}"

/-- A compact rendering of a node, for an error that needs to name the
    construct it rejected. Shows the node itself rather than a
    hand-written summary, which could drift from what the printer emits;
    truncated so one deeply nested operand cannot bury the message. -/
private def brief (e : SExpr) (limit : Nat := 100) : String :=
  let s := toString (Std.format e)
  if s.length <= limit then s else (s.take limit).toString ++ " …"

private def option? (e : SExpr) : Option SExpr :=
  match e with
  | .atom "None" => none
  | _ => some e

/-- A `Dt` (datatype reference): `(Path atom)` or `(Tuple n)`, the latter
    named `tuple%<n>` to match Verus's internal tuple naming. -/
private def dtName (e : SExpr) : M String := do
  match e with
  | .atom p => return p
  | .list [.atom "Path", .atom p] => return p
  | .list [.atom "Tuple", .atom n] => return s!"tuple%{n}"
  | _ => throw s!"malformed datatype reference {Std.format e}"

/-- `(FunX :path crate::foo::bar)` → the path string. -/
private def funName (e : SExpr) : M String := do
  let args ← struct e "FunX"
  asAtom (← field args "path" "FunX") "FunX path"

private def mode (e : SExpr) : M Mode := do
  match ← asAtom e "Mode" with
  | "Spec" => return .spec
  | "Proof" => return .proof
  | "Exec" => return .exec
  | m => throw s!"unknown mode {m}"

private def intRange (e : SExpr) : M IntRange := do
  let (h, args) ← headed e "IntRange"
  match h, args with
  | "Int", [] => return .int
  | "Nat", [] => return .nat
  | "U", [n] => return .u (← asNat n "IntRange U")
  | "I", [n] => return .i (← asNat n "IntRange I")
  | "USize", [] => return .usize
  | "ISize", [] => return .isize
  | "Char", [] => return .char
  | _, _ => throw s!"unknown IntRange {h}"


/-- `IntegerTypeBitwidth`, the width argument of a shift. -/
private def bitWidth (e : SExpr) : M BitWidth := do
  let (h, args) ← headed e "IntegerTypeBitwidth"
  match h, args with
  | "Width", [n] => return .width (← asNat n "IntegerTypeBitwidth Width")
  | "ArchWordSize", [] => return .archWordSize
  | _, _ => throw s!"unknown IntegerTypeBitwidth {h}"

private def constant (h : String) (args : List SExpr) : M Constant := do
  match h, args with
  | "Bool", [.atom "true"] => return .bool true
  | "Bool", [.atom "false"] => return .bool false
  | "Int", [.atom n] =>
    match n.toInt? with
    | some i => return .int i
    | none => throw s!"malformed integer constant {n}"
  | _, _ => throw s!"constant outside the ingested fragment: {h}"


/-! ### Types

SST's type language is `vir::ast`'s. -/

mutual

private partial def typ (e : SExpr) : M Typ := do
  match e with
  | .list (.atom "Bool" :: []) => return .bool
  | .list (.atom "Int" :: [r]) => return .int (← intRange r)
  | .list (.atom "TypParam" :: [n]) =>
    return .typParam (← asString n "TypParam")
  | .list (.atom "Decorate" :: dec :: rest) =>
    -- `(Decorate (TypDecoration Ref) None inner)`, with a
    -- `(TypDecorationArg :allocator_typ …)` in place of `None` for the
    -- container decorations. The inner type is last.
    match rest.reverse with
    | inner :: argRest =>
      -- `argRest` holds what came between the decoration and the inner
      -- type, reversed: the allocator argument, when there is one.
      let d ← decoration dec (argRest.reverse.head?.bind option?)
      return .decorate d (← typ inner)
    | [] => throw "Decorate without inner type"
  | .list (.atom "Boxed" :: [inner]) => return .boxed (← typ inner)
  | .list (.atom "MutRef" :: [inner]) => return .mutRef (← typ inner)
  | .list (.atom "Primitive" :: kind :: args :: _) =>
    let k ← enumHead kind "Primitive"
    let argList ← (← asList args "primitive type arguments").mapM typ
    match k with
    | "Slice" =>
      match argList with
      | [elem] => return .slice elem
      | _ => throw s!"slice type with {argList.length} type arguments"
    | _ =>
      throw s!"primitive type {k} is outside the ingested fragment"
  | .list (.atom "Opaque" :: rest) =>
    -- `impl Trait` / async-fn return types: verification never inspects
    -- the structure, so it becomes an abstract sort named by its path.
    (match field? rest "def_path" with
     | some (.atom p) => return .datatype s!"opaque%{p}" []
     | _ => throw s!"Opaque type without :def_path: {Std.format e}")
  | .list (.atom "Datatype" :: dt :: args :: _) =>
    return .datatype (← dtName dt)
      (← (← asList args "Datatype type arguments").mapM typ)
  | _ => throw s!"type outside the ingested fragment: {Std.format e}"

/-- `TypDecoration` together with the optional `TypDecorationArg` beside
    it. Every decoration VIR can emit is named here, so an unrecognized one
    is reported rather than carried along as an opaque string: whether a
    decoration may be erased is a question about that specific decoration,
    and a name nobody has checked must not be assumed erasable.

    The allocator argument is accepted only on the three container
    decorations, which are the only ones Verus attaches it to. Elsewhere it
    is refused rather than ignored -- silently dropping an argument the log
    carries is how a reader starts lying about what it read. -/
private partial def decoration (e : SExpr) (arg : Option SExpr) :
    M Decoration := do
  let d ← enumHead e "TypDecoration"
  let alloc : Option SExpr → M (Option Typ) := fun
    | none => pure none
    | some a => do
      -- `(TypDecorationArg :allocator_typ <typ>)`
      let (_, aargs) ← headed a "TypDecorationArg"
      pure (some (← typ (← field aargs "allocator_typ" "TypDecorationArg")))
  let noArg : M Unit := do
    if arg.isSome then
      throw s!"type decoration {d} with an allocator argument is outside \
        the ingested fragment"
  match d with
  | "Box" => return .box (← alloc arg)
  | "Rc" => return .rc (← alloc arg)
  | "Arc" => return .arc (← alloc arg)
  | "Ref" => noArg; return .ref
  | "Ghost" => noArg; return .ghost
  | "Tracked" => noArg; return .tracked
  | "Never" => noArg; return .never
  | "ConstPtr" => noArg; return .constPtr
  | _ => throw s!"type decoration outside the ingested fragment: {d}"

end

/-- A datatype: `(DatatypeX :name … :typ_params … :variants …)`, possibly
    span-wrapped. Fields are `(-> name (tuple typ mode visibility))`. -/
private def datatype (e : SExpr) : M (Option Datatype) := do
  let (span, x) ← match e with
    | .list [.atom "@", sp, x] => pure (← asString sp "datatype span", x)
    | _ => pure ("", e)
  let (h, args) ← headed x "top-level node"
  if h != "DatatypeX" then return none
  let name ← dtName (← field args "name" "DatatypeX")
  let typParams ← match field? args "typ_params" with
    | some (SExpr.list ps) => ps.mapM fun p => do
      -- Type parameters are `(tuple ident positivity)` pairs or bare idents.
      match p with
      | .list [.atom "tuple", n, _] => asString n "type parameter"
      | n => asString n "type parameter"
    | _ => pure []
  let variantsNode ← field args "variants" "DatatypeX"
  let variants ← (← asList variantsNode "variants").mapM fun vJ => do
    let vargs ← struct vJ "Variant"
    let vname ← asString (← field vargs "name" "Variant") "variant name"
    let fieldsNode ← field vargs "fields" "Variant"
    let fields ← (← asList fieldsNode "variant fields").mapM fun fJ => do
      match fJ with
      | .list [.atom "->", .atom fname, .list [.atom "tuple", ty, _, _]] =>
        return (fname, ← typ ty)
      | _ => throw s!"malformed variant field {Std.format fJ}"
    return { name := vname, fields : DatatypeVariant }
  return some { span := { span }, name, typParams, variants }


/-- Best-effort datatype stub: name and type parameters only (used when
    the full parse fails — the stub becomes an abstract Core type). -/
private def datatypeStub (e : SExpr) : M (Option Datatype) := do
  let (span, x) := match e with
    | .list [.atom "@", sp, x] => (sp.asString?.getD "", x)
    | x => ("", x)
  let (h, args) ← headed x "node"
  if h != "DatatypeX" then return none
  let name ← dtName (← field args "name" "DatatypeX")
  let typParams ← match field? args "typ_params" with
    | some (SExpr.list ps) => ps.mapM fun p => do
      match p with
      | .list [.atom "tuple", n, _] => asString n "type parameter"
      | n => asString n "type parameter"
    | _ => pure []
  return some { span := { span }, name, typParams, variants := [] }

/-! ### Dialect normalization -/

/-- Enum renders the SST printer heads with their type name. None of
    these names is a *variant* the parse functions below match on, so
    stripping the head is unambiguous. -/
private def wrapperHeads : List String :=
  ["Typ", "IntRange", "IntegerTypeBitwidth", "TypDecoration", "Dt",
   "Constant", "Quant", "Exp", "Stm", "Bnd", "CallFun", "InternalFun",
   "CallTarget", "VarIdentDisambiguate", "VarAt", "LocalDeclKind",
   "UnwindSst", "PostConditionKind", "UnaryOp", "UnaryOpr",
   "BinaryOp", "BinaryOpr", "ArithOp", "BitwiseOp", "InequalityOp",
   "RealArithOp", "IeeeFloatBinaryOp", "IeeeFloatUnaryOp", "NullaryOpr",
   "ModeCoercion", "MutRefFutureSourceName", "ArrayKind", "ComputeMode",
   "VariantCheck", "FunctionKind", "ItemKind",
   "Opaqueness", "DatatypeTransparency", "IntegerTypeBoundKind",
   "TriggerAnnotation", "ArrayLiteralKind", "Primitive"]

/-- Keyworded struct renders whose `X` the printer drops, renamed back so
    the parse functions recognize them. The rename is
    guarded on the keyword field, so the *type* node
    `(Datatype (Path p) args decorations)` -- which has no keywords -- is
    left alone. -/
private def xStructs : List (String × String) :=
  [("Fun", ":path"), ("Datatype", ":name")]

/-- Map an SST render onto the shapes the parse functions target: strip
    the enum type-name heads and restore the dropped struct `X`es. -/
private partial def normalize : SExpr → SExpr
  | .atom a => .atom a
  | .list es => Id.run do
    let mut es := es.map normalize
    match es with
    | .atom h :: .atom v :: rest =>
      if wrapperHeads.contains h && !v.startsWith ":" then
        es := .atom v :: rest
    | _ => pure ()
    match es with
    | .atom h :: rest =>
      match xStructs.lookup h with
      | some kw =>
        if rest.contains (.atom kw) then
          es := .atom (h ++ "X") :: rest
      | none => pure ()
    | _ => pure ()
    return .list es

/-! ### Variable names

`unique_var_name` (Verus `source/vir/src/def.rs`) appends a
disambiguating suffix to the user-given name. The suffixes below are that
function transcribed; the constants are `def.rs`'s `SUFFIX_*` and
`*_SEPARATOR`. -/

/-- The suffix a `VarIdentDisambiguate` contributes. -/
private def disambSuffix (e : SExpr) : M String := do
  let (h, args) ← headed e "VarIdentDisambiguate"
  let num : M Nat := asNat (args[0]?.getD (.atom "?")) s!"{h} id"
  match h with
  -- AirLocal names come from AIR, not rustc: no suffix. TypParamBare is
  -- a type parameter mixed into a list of variables, likewise bare.
  | "AirLocal" | "TypParamBare" => return ""
  | "NoBodyParam" | "Field" | "VirParam" => return "!"
  | "TypParamSuffixed" => return "&"
  | "TypParamDecorated" => return "&."
  | "VirExprNoNumber" => return "$"
  | "RustcId" => return s!"~{← num}"
  | "VirParamRecursion" => return s!"!${← num}"
  | "VirSubst" => return s!"$${← num}"
  | "VirTemp" => return s!"{← num}"
  | "ExpandErrorsDecl" => return s!"$$${← num}"
  | "BitVectorToAirDecl" => return s!"$$$$bitvectmp{← num}"
  | "ResInfTemp" => return s!"$$$$tempplace{← num}"
  | "VirRenumbered" =>
    -- Statement-bound variables get `@`, prefixed by `$<id>` when the id
    -- is not the (elided) zero; expression-bound variables get `$<id>`.
    let isStmt ← asAtom (← field args "is_stmt" "VirRenumbered") "is_stmt"
    let id ← asNat (← field args "id" "VirRenumbered") "VirRenumbered id"
    if isStmt == "true" then
      return (if id != 0 then s!"${id}" else "") ++ "@"
    else
      return s!"${id}"
  | _ => throw s!"unknown variable disambiguator {h}"

/-- `(VarIdent "name" (Disambiguate …))` → the flattened name Verus's
    `unique_var_name` produces, which is exactly the name a `VarBinder`
    renders with. -/
private def varIdent (e : SExpr) : M String := do
  let args ← struct e "VarIdent"
  let name ← asString (args[0]?.getD (.atom "")) "VarIdent name"
  match args[1]? with
  | some d => return name ++ (← disambSuffix d)
  | none => throw s!"VarIdent without disambiguator: {Std.format e}"

/-- The name of a `VarBinder`. The printer renders it structurally, like
    every other `VarIdent` (`(-> (VarIdent "i" (VarIdentDisambiguate …)) a)`).
    An already-flattened atom (`(-> i$ a)`) is accepted too, since the
    flattening is what `varIdent` computes.

    Not for `Binder` (as opposed to `VarBinder`) names — a constructor's
    field label is a plain `Ident`, never a `VarIdent`. -/
private def binderName (e : SExpr) : M String := do
  match e with
  | .atom v => return v
  | node => varIdent node

/-- The dummy parameter Verus's `ast_simplify` gives every function with
    no parameters and no type parameters (`def.rs`'s `DUMMY_PARAM`, an
    `AirLocal`), so that the AIR encoding has something to quantify over.
    It is *not* filtered out: SST passes a matching dummy argument at
    every call site, so dropping the parameter would desynchronize the
    arity of a call from its callee. -/
private def dummyParamName : String := "no%param"

/-- Strip a `Spanned` wrapper, returning the span string (empty when
    absent). -/
private def spanned (e : SExpr) : M (String × SExpr) := do
  match e with
  | .list [.atom "@", sp, x] => return (← asString sp "span", x)
  | _ => return ("", e)

/-- Strip a `SpannedTyped` wrapper: `(@@ "span" x typ)`. Both annotations
    are always present in an SST log (the printer elides them only in
    `no_span`/`no_type` mode, which `--log vir-sst` does not use), so a
    missing type is an error rather than a guess. -/
private def spannedTyped (e : SExpr) : M (String × SExpr × Typ) := do
  match e with
  | .list [.atom "@@", sp, x, t] =>
    return (← asString sp "span", x, ← typ t)
  | _ =>
    throw s!"expected a span/type-annotated node, got {Std.format e}"

/-- A `(tuple a b)` pair. -/
private def pair (e : SExpr) (what : String) : M (SExpr × SExpr) := do
  match e with
  | .list [.atom "tuple", a, b] => return (a, b)
  | _ => throw s!"{what}: expected a pair, got {Std.format e}"

/-- A `Vec<(UniqueIdent, Typ)>`, as in a loop's `typ_inv_vars`. -/
private def identTyps (e : SExpr) (what : String) : M (List (String × Typ)) := do
  (← asList e what).mapM fun p => do
    let (v, t) ← pair p what
    return (← varIdent v, ← typ t)

/-! ### Operators -/

/-- `ast::UnaryOp`. `none` marks an operator the reader treats as the
    identity, so the caller returns the operand unchanged. -/
private def unOp (e : SExpr) : M (Option UnOp) := do
  let (h, args) ← headed e "UnaryOp"
  match h with
  | "Not" => return some .not
  | "Clip" =>
    -- `truncate` is ignored; this has to do with Verus recommendations
    -- and is already discharged by SST.
    return some (.clip (← intRange (← field args "range" "Clip")))
  | "BitNot" =>
    match args[0]?.bind option? with
    | none => return some (.bitNot none)
    | some w =>
      let (wh, wargs) ← headed w "IntegerTypeBitwidth"
      match wh, wargs with
      | "Width", [n] => return some (.bitNot (some (← asNat n "BitNot width")))
      | "ArchWordSize", _ =>
        throw "BitNot at usize/isize width is outside the ingested fragment"
      | _, _ => throw s!"unknown integer bit width {wh}"
  | "MutRefCurrent" => return some .mutRefCurrent
  | "MutRefFuture" => return some .mutRefFuture
  | "Length" =>
    let _ ← enumHead (args[0]?.getD (.atom "?")) "ArrayKind"
    return some .length
  | "MutRefFinal" =>
    -- `*final(e)` is rewritten to `mut_ref_future(e)` upstream; a
    -- surviving `MutRefFinal` means that rewrite did not happen.
    throw "MutRefFinal: expected MutRefFuture (migration artifact)"
  -- A trigger annotation names an SMT trigger group. The fragment drops
  -- triggers (see `Sst.ExpX.quant`), and the annotation is the identity
  -- on values, so it is transparent here.
  | "Trigger" => return none
  | _ => throw s!"unary operator outside the ingested fragment: {brief e}"

/-- `ast::UnaryOpr`. `none` marks a transparent annotation. -/
private def unOpr (e : SExpr) : M (Option UnOpr) := do
  let (h, args) ← headed e "UnaryOpr"
  let arg0 (what : String) : M SExpr :=
    match args[0]? with
    | some a => pure a
    | none => throw s!"{what} without an argument"
  match h with
  -- Box/Unbox coerce between a type and its poly encoding; the fragment
  -- is typed, not poly-encoded, so they carry no information.
  | "Box" | "Unbox" => return none
  -- Diagnostic and filtering markers: the identity on values.
  | "CustomErr" | "AutoDecreases" | "AutoLoopEnsures" | "ProofNote" =>
    return none
  | "HasType" => return some (.hasType (← typ (← arg0 "HasType")))
  | "HasResolved" => return some (.hasResolved (← typ (← arg0 "HasResolved")))
  | "IsVariant" =>
    let dt ← dtName (← field args "datatype" "IsVariant")
    let v ← asString (← field args "variant" "IsVariant") "variant"
    return some (.isVariant dt v)
  | "Field" =>
    let fargs ← struct (← arg0 "Field") "FieldOpr"
    -- `check` says whether reading this field needs a variant test:
    -- `Union` is required for soundness (and has no Core counterpart
    -- here), `Recommends` is advisory, `None` needs nothing.
    match ← enumHead (← field fargs "check" "FieldOpr") "VariantCheck" with
    | "Union" =>
      -- Note: this case should never show up in SST anyway.
      throw "union field access requires a variant check outside the ingested fragment"
    | _ => pure ()
    let dt ← dtName (← field fargs "datatype" "FieldOpr")
    let v ← asString (← field fargs "variant" "FieldOpr") "variant"
    let f ← asString (← field fargs "field" "FieldOpr") "field"
    return some (.field dt v f)
  -- `UnaryOpr`, not `UnaryOp`: named distinctly so the two fragments'
  -- errors cannot be confused, and rendered with its arguments (an
  -- `IntegerTypeBound`'s kind, a `ToDyn`'s type) since those are what say
  -- which operator it actually is.
  | _ =>
    throw s!"unary type operator outside the ingested fragment: {brief e}"

/-- `sst::BinaryOp`, with `ArithOp`/`BitwiseOp`/`InequalityOp` flattened
    in. Unlike the VIR AST, SST carries no overflow annotation on the
    operator: the obligation has already been materialized as a separate
    `Assert (HasType …)` statement. -/
private def binOp (e : SExpr) : M BinOp := do
  let (h, args) ← headed e "BinaryOp"
  match h, args with
  | "And", [] => return .and
  | "Or", [] => return .or
  | "Xor", [] => return .xor
  | "Implies", [] => return .implies
  | "Eq", [] => return .eq
  | "Ne", [] => return .ne
  | "Inequality", [i] =>
    match ← enumHead i "InequalityOp" with
    | "Le" => return .le
    | "Lt" => return .lt
    | "Ge" => return .ge
    | "Gt" => return .gt
    | o => throw s!"unknown inequality {o}"
  | "Arith", [a] =>
    match ← enumHead a "ArithOp" with
    | "Add" => return .add
    | "Sub" => return .sub
    | "Mul" => return .mul
    | "EuclideanDiv" => return .euclideanDiv
    | "EuclideanMod" => return .euclideanMod
    | o => throw s!"arithmetic operator outside the ingested fragment: {o}"
  | "Bitwise", [b] =>
    let (bh, bargs) ← headed b "BitwiseOp"
    match bh, bargs with
    | "BitAnd", [] => return .bitAnd
    | "BitOr", [] => return .bitOr
    | "BitXor", [] => return .bitXor
    | "Shr", [] => return .shr
    -- `Shl(width, sign_extend)`. Verus's own encoding checks these against
    -- the expression's type rather than deriving them from it
    -- (`sst_to_air::check_bitwidth_typ_matches`), so they are the
    -- authority here too. The clip back into range is a separate `Clip`
    -- node.
    | "Shl", [w, sgn] =>
      return .shl (← bitWidth w) ((← asAtom sgn "Shl sign_extend") == "true")
    | _, _ => throw s!"bitwise operator outside the ingested fragment: {bh}"
  -- `Index(ArrayKind)`: accepted so that an *l-value* `p[i]` reaches
  -- `place` as an indexing step instead of failing as an unknown
  -- operator. Nothing downstream can use it -- arrays and slices have no
  -- type in this fragment, so the operand's own type annotation is what
  -- actually rejects such an expression -- but the reader's job is to
  -- report the shape it found, not to guess.
  | "Index", [k] =>
    let _ ← enumHead k "ArrayKind"
    return .index
  | _, _ => throw s!"binary operator outside the ingested fragment: {brief e}"

/-- `ast::BinaryOpr`. -/
private def binOpr (e : SExpr) : M BinOpr := do
  let (h, args) ← headed e "BinaryOpr"
  match h, args with
  | "ExtEq", [deep, t] =>
    return .extEq ((← asAtom deep "ExtEq deep") == "true") (← typ t)
  | _, _ =>
    throw s!"binary type operator outside the ingested fragment: {brief e}"

/-- `ast::Quant`, rendered by a custom impl as `(Forall)`/`(Exists)`. -/
private def quantKind (e : SExpr) : M QuantKind := do
  match ← enumHead e "Quant" with
  | "Forall" => return .forall'
  | "Exists" => return .exists'
  | q => throw s!"unknown quantifier {q}"

/-! ### Expressions -/

mutual

/-- An `sst::Exp`: `(@@ "span" x typ)`. -/
private partial def exp (e : SExpr) : M Exp := do
  let (sp, x, t) ← spannedTyped e
  expBody sp t x

/-- An `sst::ExpX` under a known span and type. Split out so the
    transparent operators can rebuild their operand at the *outer*
    annotation. -/
private partial def expBody (sp : String) (t : Typ) (e : SExpr) : M Exp := do
  let mk (x : ExpX) : Exp := .mk { span := sp } t x
  let (h, args) ← headed e "ExpX"
  match h, args with
  | "Const", [c] =>
    let (ch, cargs) ← headed c "Constant"
    return mk (.const (← constant ch cargs))
  | "Var", [v] => return mk (.var (← varIdent v))
  | "VarLoc", [v] => return mk (.varLoc (← varIdent v))
  | "VarAt", [v, at_] =>
    match ← enumHead at_ "VarAt" with
    | "Pre" => return mk (.varAtPre (← varIdent v))
    | a => throw s!"unknown program point {a} in VarAt"
  | "Loc", [l] => return mk (.loc (← exp l))
  | "Call", [cf, typs, es] =>
    let fn ← callFun cf
    let typArgs ← (← asList typs "call type arguments").mapM typ
    let esL ← (← asList es "call arguments").mapM exp
    return mk (.call fn typArgs esL)
  | "Ctor", [dt, v, binders] =>
    let name ← dtName dt
    let variant ← asString v "constructor variant"
    let flds ← (← asList binders "constructor fields").mapM fun b => do
      match b with
      | .list [.atom "->", .atom f, a] => return (f, ← exp a)
      | _ => throw s!"malformed constructor field {Std.format b}"
    return mk (.ctor name variant flds)
  | "Unary", [op, a] =>
    match ← unOp op with
    | some o => return mk (.unary o (← exp a))
    | none => exp a
  | "UnaryOpr", [op, a] =>
    match ← unOpr op with
    | some o => return mk (.unaryOpr o (← exp a))
    | none => exp a
  | "Binary", [op, l, r] =>
    return mk (.binary (← binOp op) (← exp l) (← exp r))
  | "BinaryOpr", [op, l, r] =>
    return mk (.binaryOpr (← binOpr op) (← exp l) (← exp r))
  | "If", [c, thn, els] =>
    return mk (.ite (← exp c) (← exp thn) (← exp els))
  -- Trigger annotations are hints for the SMT solver's instantiation
  -- search; the fragment re-derives its own, so the wrapper is dropped.
  | "WithTriggers", [_, a] => exp a
  | "Bind", [bnd, body] => bind sp t bnd body
  -- `NullaryOpr` has no supported case, but the *which* matters: a
  -- `TraitBound`/`TypEqualityBound`/`ConstTypBound` predicate is a
  -- trait-resolution obligation, a `ConstGeneric` is a const-generic
  -- parameter read. Naming it is the difference between a report you can
  -- act on and "NullaryOpr".
  | "NullaryOpr", [op] =>
    throw s!"nullary operator outside the ingested fragment: {brief op}"
  | _, _ =>
    throw s!"expression outside the ingested fragment: {h}/{args.length}"

/-- `sst::Bnd`: the binding forms of `ExpX::Bind`. -/
private partial def bind (sp : String) (t : Typ) (bnd body : SExpr) : M Exp := do
  let (_, b) ← spanned bnd
  let (h, args) ← headed b "Bnd"
  match h, args with
  | "Let", [binders] =>
    let bs ← (← asList binders "let binders").mapM fun bd => do
      match bd with
      | .list [.atom "->", n, a] => return (← binderName n, ← exp a)
      | _ => throw s!"malformed let binder {Std.format bd}"
    return .mk { span := sp } t (.letBind bs (← exp body))
  | "Quant", [q, binders, _trigs, _locals] =>
    let k ← quantKind q
    let bs ← (← asList binders "quantifier binders").mapM fun bd => do
      match bd with
      | .list [.atom "->", n, ty] => return (← binderName n, ← typ ty)
      | _ => throw s!"malformed quantifier binder {Std.format bd}"
    return .mk { span := sp } t (.quant k bs (← exp body))
  | "Lambda", _ =>
    throw "spec closures (Bnd Lambda) are outside the ingested fragment"
  | "Choose", _ =>
    throw "choose expressions (Bnd Choose) are outside the ingested fragment"
  | _, _ => throw s!"binder outside the ingested fragment: {h}"

/-- `sst::CallFun`, the callee of a spec-level call. -/
private partial def callFun (e : SExpr) : M CallFun := do
  let (h, args) ← headed e "CallFun"
  match h with
  | "Fun" =>
    -- `Fun(f, resolved?)`: for a trait method call the resolved
    -- implementation is the one with a definition, so prefer it.
    match args[1]?.bind option? with
    | some r => return .fn (← funName (← pair r "resolved method").fst)
    | none =>
      match args[0]? with
      | some f => return .fn (← funName f)
      | none => throw "CallFun::Fun without a callee"
  | "Recursive" =>
    match args[0]? with
    | some f => return .recursive (← funName f)
    | none => throw "CallFun::Recursive without a callee"
  | "InternalFun" =>
    let (n, _) ← headed (args[0]?.getD (.atom "?")) "InternalFun"
    throw s!"internal function {n} is outside the ingested fragment"
  | _ => throw s!"unknown call target {h}"

end

/-! ### Statements -/

/-- The l-value chain inside an `sst::Dest`, read root-outward exactly as
    `sst_to_air.rs`'s `loc_to_field_update_data` walks it: a `VarLoc` at
    the root, with `Loc` wrappers, `Field` projections, `MutRefCurrent`
    dereferences and `Index` steps above it. `Box`/`Unbox` need no arm
    here -- `unOpr` already erases them, so they never reach a `Place`.

    The root also accepts a bare `Var`: a `Loc` chain is built from
    `VarLoc` nodes, but the printer's `var_locs_to_bare_vars` means an
    inner base can render as `Var`, and either way it names the same
    variable. -/
private partial def place (e : Exp) : M Place := do
  match e with
  | .mk _ _ (.varLoc v) | .mk _ _ (.var v) => return .local v
  | .mk _ _ (.loc inner) => place inner
  | .mk _ _ (.unary .mutRefCurrent inner) => return .deref (← place inner)
  | .mk _ _ (.unaryOpr (.field dt variant fld) inner) =>
    return .field dt variant fld (← place inner)
  | .mk _ _ (.binary .index base idx) => return .index (← place base) idx
  | .mk _ _ x =>
    throw s!"assignment target outside the ingested fragment: {(repr x).pretty}"

/-- `sst::Dest`. -/
private def dest (e : SExpr) : M Dest := do
  let args ← struct e "Dest"
  let d ← exp (← field args "dest" "Dest")
  let isInit ← asAtom (← field args "is_init" "Dest") "Dest is_init"
  return { place := ← place d, typ := d.typ, isInit := isInit == "true" }

mutual

/-- An `sst::Stm`: `(@ "span" x)`. -/
private partial def stm (e : SExpr) : M Stm := do
  let (sp, x) ← spanned e
  let (h, args) ← headed x "StmX"
  let mk (s : StmX) : Stm := .mk { span := sp } s
  match h, args with
  | "Block", [ss] =>
    return mk (.block (← (← asList ss "block statements").mapM stm))
  | "Assert", [_id, _msg, a] => return mk (.assert (← exp a))
  | "Assume", [a] => return mk (.assume (← exp a))
  | "Assume", [_intent, a] => return mk (.assume (← exp a))
  -- `assert(…) by(compute)`: Verus discharges it by partial evaluation
  -- and (in `Z3` mode) hands the remainder to the solver. Either way the
  -- obligation is the assertion itself, which the SMT backend can prove
  -- directly, so the compute strategy is a proof hint.
  | "AssertCompute", [_id, a, _mode] => return mk (.assert (← exp a))
  | "DeadEnd", [b] => return mk (.deadEnd (← stm b))
  | "If", [c, thn, els] =>
    let e' ← match option? els with
      | some s => some <$> stm s
      | none => pure none
    return mk (.ite (← exp c) (← stm thn) e')
  | "Assign", _ =>
    let lhs ← dest (← field args "lhs" "Assign")
    return mk (.assign lhs (← exp (← field args "rhs" "Assign")))
  | "Return", _ =>
    let retExp ← match (← field args "ret_exp" "Return") |> option? with
      | some r => some <$> exp r
      | none => pure none
    let inside ← asAtom (← field args "inside_body" "Return") "inside_body"
    return mk (.ret retExp (inside == "true"))
  | "Fuel", _ => return mk (.noop "Fuel")
  | "RevealString", _ => return mk (.noop "RevealString")
  | "RevealByteString", _ => return mk (.noop "RevealByteString")
  | "Call", _ => stmCall sp args
  | "Loop", _ => stmLoop sp args
  | "BreakOrContinue", _ =>
    -- Excluded deliberately: the fragment's loop is `Core.loop`, which
    -- has no non-local exit. Refusing `break`/`continue` here is also
    -- what makes a `cond = None` loop safe to over-approximate with a
    -- nondeterministic guard (see `Sst.StmX.loop`).
    throw "break/continue is outside the ingested fragment"
  | "OpenInvariant", _ =>
    throw "open_atomic_invariant is outside the ingested fragment"
  | "ClosureInner", _ =>
    throw "exec closures are outside the ingested fragment"
  | "Air", _ => throw "raw AIR code is outside the ingested fragment"
  | _, _ =>
    throw s!"statement outside the ingested fragment: {h}/{args.length}"

/-- `StmX::Call`: an exec/proof call, which may have side effects. -/
private partial def stmCall (sp : String) (args : List SExpr) : M Stm := do
  -- `split` marks a placeholder to be expanded into per-conjunct
  -- assertions for error reporting (`--expand-errors`); it is not a real
  -- call. `body` is code spliced between the pre- and postcondition,
  -- which only closures produce.
  if (field? args "split" |>.bind option?).isSome then
    throw "split (--expand-errors) call placeholder is outside the ingested fragment"
  if (field? args "body" |>.bind option?).isSome then
    throw "call with an inlined body is outside the ingested fragment"
  match (field? args "is_trait_default").bind option? with
  | some (.atom "true") =>
    -- The callee's contract is then the trait's *default* ensures, the
    -- half of `FuncDeclSst.enss` the fragment excludes.
    throw "call to a trait method's default implementation is outside the ingested fragment"
  | _ => pure ()
  -- For a trait method call, the resolved implementation is the callee
  -- with a declaration in the log.
  let fn ← match (field? args "resolved_method").bind option? with
    | some r => funName (← pair r "resolved method").fst
    | none =>
      let (th, targs) ← headed (← field args "fun" "Call") "CallTarget"
      match th, targs with
      | "Fun", [f] => funName f
      | "AssumeExternal", _ =>
        throw "call to an external function with no contract is outside the ingested fragment"
      | _, _ => throw s!"unknown call target {th}"
  let typArgs ← (← asList (← field args "typ_args" "Call") "typ_args").mapM typ
  let esL ← (← asList (← field args "args" "Call") "call args").mapM exp
  let d ← match (field? args "dest").bind option? with
    | some x => some <$> dest x
    | none => pure none
  return .mk { span := sp } (.call fn typArgs esL d)

/-- `StmX::Loop`. -/
private partial def stmLoop (sp : String) (args : List SExpr) : M Stm := do
  -- `au_branch_bool` is an extra guard the loop encoding threads through;
  -- the fragment has no place to put it, and it is not an annotation.
  if (field? args "au_branch_bool" |>.bind option?).isSome then
    throw "loop with an auto-branch condition is outside the ingested fragment"
  let preStms ← (← asList (← field args "pre_stms" "Loop") "pre_stms").mapM stm
  -- `cond = Some(stms, e)`: the statements evaluate the condition. Only
  -- an empty prelude keeps the condition a pure expression.
  let cond ← match (← field args "cond" "Loop") |> option? with
    | none => pure none
    | some c =>
      let (cs, ce) ← pair c "loop condition"
      match ← stm cs with
      | .mk _ (.block []) => some <$> exp ce
      | _ =>
        throw "loop condition with side effects is outside the ingested fragment"
  let body ← stm (← field args "body" "Loop")
  let invs ← (← asList (← field args "invs" "Loop") "invs").mapM fun i => do
    let iargs ← struct i "LoopInv"
    let atEntry ← asAtom (← field iargs "at_entry" "LoopInv") "at_entry"
    let atExit ← asAtom (← field iargs "at_exit" "LoopInv") "at_exit"
    return { atEntry := atEntry == "true", atExit := atExit == "true",
             inv := ← exp (← field iargs "inv" "LoopInv") : LoopInv }
  let decrease ← (← asList (← field args "decrease" "Loop") "decrease").mapM exp
  let typInvVars ← identTyps (← field args "typ_inv_vars" "Loop") "typ_inv_vars"
  return .mk { span := sp }
    (.loop preStms cond body invs decrease typInvVars)

end

/-! ### Declarations -/

/-- `sst::ParX`: `(@ "span" (Par :name … :typ … :mode …))`. Fields are
    looked up by keyword, so a `:purpose` from an older Verus is simply
    not read. -/
private def par (e : SExpr) : M Par := do
  let (_, x) ← spanned e
  let args ← struct x "Par"
  return { name := ← varIdent (← field args "name" "Par"),
           typ := ← typ (← field args "typ" "Par"),
           mode := ← mode (← field args "mode" "Par") }

/-- A parameter list. Verus's dummy parameter (see `dummyParamName`) is
    kept, because the call sites pass it too. -/
private def pars (e : SExpr) (what : String) : M (List Par) := do
  (← asList e what).mapM par

/-- `sst::LocalDeclX`. -/
private def localDecl (e : SExpr) : M LocalDecl := do
  let args ← struct e "LocalDecl"
  let (kh, kargs) ← headed (← field args "kind" "LocalDecl") "LocalDeclKind"
  let mutable? (what : String) : M Bool := do
    return (← asAtom (← field kargs "mutable" what) "mutable") == "true"
  let kind ← match kh with
    | "Param" => pure (LocalKind.param (← mutable? "Param"))
    | "Return" => pure LocalKind.ret
    | _ => pure (LocalKind.other kh)
  return { ident := ← varIdent (← field args "ident" "LocalDecl"),
           typ := ← typ (← field args "typ" "LocalDecl"),
           kind }

/-- `sst::PostConditionSst`. Only the plain `Ensures` kind is ingested:
    the others state a *different* obligation (an implicit decreases
    lemma, a `decreases_by` body, a safe-API check) about the same body,
    and translating one as if it were the function's postcondition would
    misreport what was proved. -/
private def postCondition (e : SExpr) : M PostCondition := do
  let args ← struct e "PostConditionSst"
  match ← enumHead (← field args "kind" "PostConditionSst")
      "PostConditionKind" with
  | "Ensures" => pure ()
  | k => throw s!"post-condition kind {k} is outside the ingested fragment"
  let d ← match (← field args "dest" "PostConditionSst") |> option? with
    | some v => some <$> varIdent v
    | none => pure none
  let ensExps ← (← asList (← field args "ens_exps" "PostConditionSst")
      "ens_exps").mapM exp
  return { dest := d, ensExps }

/-- `sst::FuncCheckSst`: the callee-facing verification problem.

    Two fields are deliberately not ingested. `unwind` is the declared
    unwinding behavior to check, and nothing downstream models unwinding.
    `local_decls_decreases_init` initializes the `Decreases` locals for
    the termination check; without it those locals stay unconstrained,
    which weakens only termination reasoning. -/
private def funcCheck (e : SExpr) : M FuncCheck := do
  let args ← struct e "FuncCheckSst"
  let reqs ← (← asList (← field args "reqs" "FuncCheckSst") "reqs").mapM exp
  let pc ← postCondition (← field args "post_condition" "FuncCheckSst")
  let body ← stm (← field args "body" "FuncCheckSst")
  let localDecls ← (← asList (← field args "local_decls" "FuncCheckSst")
      "local_decls").mapM localDecl
  return { reqs, postCondition := pc, body, localDecls }

/-- `sst::FuncDeclSst`: the caller-facing contract. -/
private def funcDecl (e : SExpr) : M FuncDecl := do
  let args ← struct e "FuncDeclSst"
  let reqs ← (← asList (← field args "reqs" "FuncDeclSst") "reqs").mapM exp
  -- `enss` is `(regular, trait-default)`; the default half applies only
  -- to calls the reader already refuses (`is_trait_default`).
  let (regular, _) ← pair (← field args "enss" "FuncDeclSst") "enss"
  let enss ← (← asList regular "enss").mapM exp
  return { reqs, enss }

/-- `sst::FunctionSstX`, possibly span-wrapped. `none` when the node is
    not a function at all. -/
private def function (e : SExpr) : M (Option Function) := do
  let (span, x) ← spanned e
  let (h, args) ← headed x "top-level node"
  if h != "FunctionSst" then return none
  let name ← funName (← field args "name" "FunctionSst")
  let m ← mode (← field args "mode" "FunctionSst")
  let typParams ← (← asList (← field args "typ_params" "FunctionSst")
      "typ_params").mapM (asString · "type parameter")
  let ps ← pars (← field args "pars" "FunctionSst") "pars"
  let ret ← par (← field args "ret" "FunctionSst")
  let decl ← funcDecl (← field args "decl" "FunctionSst")
  -- `axioms.spec_axioms` is a spec function's definition;
  -- `axioms.proof_exec_axioms` is a `broadcast proof fn`'s conclusion.
  let axargs ← struct (← field args "axioms" "FunctionSst") "FuncAxiomsSst"
  let specBody ← match (← field axargs "spec_axioms" "FuncAxiomsSst") |> option? with
    | none => pure none
    | some sb =>
      let sargs ← struct sb "FuncSpecBodySst"
      -- `decrease_when` restricts where the definition axiom holds; using
      -- the body unconditionally would be unsound for a partial
      -- definition, so it is refused rather than ignored.
      if ((field? sargs "decrease_when").bind option?).isSome then
        throw "spec function with a `decreases_when` clause is outside the ingested fragment"
      some <$> exp (← field sargs "body_exp" "FuncSpecBodySst")
  let broadcastAxiom ←
    match (← field axargs "proof_exec_axioms" "FuncAxiomsSst") |> option? with
    | none => pure none
    | some pe =>
      match pe with
      | .list [.atom "tuple", bps, body, _trigs] =>
        pure (some (← pars bps "broadcast parameters", ← exp body))
      | _ => throw s!"malformed proof_exec_axioms {Std.format pe}"
  let check ← match (← field args "exec_proof_check" "FunctionSst") |> option? with
    | some c => some <$> funcCheck c
    | none => pure none
  -- A broadcast lemma whose proof body is in this log is not axiomatic:
  -- assuming its conclusion globally while checking that same body would
  -- let the lemma prove itself, so only body-less (external) broadcast
  -- lemmas are ingested.
  if broadcastAxiom.isSome && check.isSome then
    throw "broadcast proof fn with a body is outside the ingested fragment"
  return some { span := { span }, name, mode := m, typParams, pars := ps,
                ret, decl, specBody, broadcastAxiom, check }

/-! ### Modules -/

/-- The name a top-level node would be ingested under, for reporting
    skipped nodes. -/
private def nodeName (n : SExpr) : String :=
  let core := match n with
    | .list [.atom "@", _, x] => x
    | x => x
  match core with
  | .list (.atom head :: rest) =>
    let rec findName : List SExpr → String
      | .atom ":name" :: v :: _ =>
        match v with
        | .atom a => a
        | .list [.atom "FunX", .atom ":path", .atom p] => p
        | .list [.atom "Path", .atom p] => p
        | .list [.atom "Tuple", .atom k] => s!"tuple%{k}"
        | v => ((toString (Std.format v)).take 40).toString
      | _ :: rest => findName rest
      | [] => head
    findName rest
  | _ => "<unnamed>"

/-- Top-level nodes that carry no verification content this front-end
    uses. Any other head besides `DatatypeX` and `FunctionSst` is
    malformed: an unknown kind of node might be (or contain) a function
    or datatype under a new name, so ignoring it is not safe. -/
private def ignoredTopLevel : List String :=
  ["trait", "trait_impl", "assoc_type_impl", "group"]

/-- A top-level node that is neither a datatype nor a function must be one
    of `ignoredTopLevel`. -/
private def ignorable (n : SExpr) : M Unit := do
  let (_, x) ← spanned n
  let (h, _) ← headed x "top-level node"
  unless ignoredTopLevel.contains h do
    throwThe Err (.malformed s!"unknown top-level node {h}")

/-- Read one `<module>-sst.vir` log strictly: every top-level
    `FunctionSst` and `Datatype` node must be within the fragment, and
    the `ignoredTopLevel` nodes are skipped. -/
private def krate (input : String) : M Krate := do
  let nodes ← match parseSExprs input with
    | .ok ns => pure (ns.map normalize)
    | .error e => throwThe Err (.malformed e)
  let mut datatypes := []
  let mut functions := []
  for n in nodes do
    if let some d ← datatype n then
      datatypes := d :: datatypes
    else if let some f ← function n then
      functions := f :: functions
    else
      ignorable n
  return { datatypes := datatypes.reverse, functions := functions.reverse }

/-- Whether a top-level node is a `FunctionSst` carrying an
    `exec_proof_check`, i.e. whether skipping it drops obligations. A
    `FunctionSst` missing the field entirely is malformed, so it counts as
    carrying one: the answer must err towards "something went unverified". -/
private def hasFuncCheck (n : SExpr) : Bool :=
  let core := match n with
    | .list [.atom "@", _, x] => x
    | x => x
  match core with
  | .list (.atom "FunctionSst" :: args) =>
    match field? args "exec_proof_check" with
    | some c => (option? c).isSome
    | none => true
  | _ => false

/-- A top-level node `krateLenient` skipped. -/
structure Skip where
  name : String
  err : String
  /-- The node was a function with a `FuncCheckSst`, so its proof
      obligations were dropped along with it. -/
  droppedCheck : Bool

/-- Lenient ingestion: a parse error or a malformed node is fatal (the
    file is not an SST log this reader understands), but a *node* outside
    the fragment is collected as a `Skip` and skipped. An SST log carries every
    function the module's verification touched, including `vstd` ones,
    and any single one of them being out of the fragment must not make
    the module's own functions unreachable.

    A datatype whose fields fall outside the fragment is still retained
    as an abstract stub (name and type parameters only), so signatures
    mentioning it keep type-checking against an uninterpreted sort. -/
def krateLenient (input : String) :
    Except String (Krate × List Skip) := do
  let nodes := (← parseSExprs input).map normalize
  let mut datatypes := []
  let mut functions := []
  let mut skipped := []
  for n in nodes do
    match (do
      if let some d ← datatype n then
        return Sum.inl (some d)
      else if let some f ← function n then
        return Sum.inr (some f)
      else
        ignorable n
        return Sum.inl none :
        M (Sum (Option Datatype) (Option Function))) with
    | .ok (.inl (some d)) => datatypes := d :: datatypes
    | .ok (.inr (some f)) => functions := f :: functions
    | .ok _ => pure ()
    | .error (.malformed err) => throw s!"{nodeName n}: {err}"
    | .error (.outside err) =>
      match datatypeStub n with
      | .ok (some d) =>
        datatypes := d :: datatypes
        skipped := { name := nodeName n, err := s!"{err} (retained as abstract type)",
                     droppedCheck := hasFuncCheck n } :: skipped
      | _ =>
        skipped := { name := nodeName n, err, droppedCheck := hasFuncCheck n } :: skipped
  return ({ datatypes := datatypes.reverse, functions := functions.reverse },
          skipped.reverse)

end Reader

end Strata.Verus.Sst
