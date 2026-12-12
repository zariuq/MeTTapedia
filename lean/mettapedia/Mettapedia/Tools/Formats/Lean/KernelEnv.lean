module

public import Mettapedia.Tools.Formats.Lean.KernelRead
public meta import Mettapedia.Tools.Formats.Lean.KernelRead
public meta import Lean.Meta.InferType

/-!
# Lean's kernel declarations, taken from an environment

What the reader of `KernelRead` takes, from an environment: an inductive block as the kernel
received it, with the level of each constructor's field by Lean's inference (`blockInput`), a
claim the block's check verifies.

Lean's data quoted as terms built from constructors (`quoteExpr`, `quoteConst`, `quoteBlock`),
so that the kernel evaluates the reader on a constant of the environment. A term with a free
variable or a metavariable is not quoted, nor metadata holding syntax.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Lean.KernelEnv

open _root_.Lean Meta
open Mettapedia.Tools.Formats.Lean.KernelRead

/-! ## 1. Blocks from an environment -/

/-- The level of each field of a constructor whose type is `ctorType`, by Lean's inference. -/
def fieldLevels (numParams : Nat) (ctorType : Expr) : MetaM (List Level) :=
  forallTelescope ctorType fun xs _ =>
    (xs.toList.drop numParams).mapM fun x => do instantiateLevelMVars (← getLevel (← inferType x))

/-- The block of the inductive type `n`, as the kernel received it. -/
def blockInput (n : Name) : MetaM BlockInput := do
  let .inductInfo v ← getConstInfo n | throwError "{n} is not an inductive type"
  let parts ← v.all.mapM fun t => do
    let .inductInfo w ← getConstInfo t | throwError "{t} is not an inductive type"
    let ctors ← w.ctors.mapM fun c => do
      let ci ← getConstInfo c
      return (({ name := c, type := ci.type } : Constructor), ← fieldLevels v.numParams ci.type)
    return (({ name := t, type := w.type, ctors := ctors.map (·.1) } : InductiveType),
      ctors.map (·.2))
  return { levelParams := v.levelParams, numParams := v.numParams, types := parts.map (·.1),
           isUnsafe := v.isUnsafe, numNested := v.numNested, levels := parts.map (·.2) }

/-! ## 2. Quoting -/

/-- A list of terms of type `ty` as a term. -/
def quoteList (ty : Expr) (es : List Expr) : Expr :=
  es.foldr (fun e acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty e acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

def quoteLevel : Level → Except String Expr
  | .zero => .ok (mkConst ``Level.zero)
  | .succ l => do return mkApp (mkConst ``Level.succ) (← quoteLevel l)
  | .max a b => do return mkApp2 (mkConst ``Level.max) (← quoteLevel a) (← quoteLevel b)
  | .imax a b => do return mkApp2 (mkConst ``Level.imax) (← quoteLevel a) (← quoteLevel b)
  | .param n => .ok (mkApp (mkConst ``Level.param) (toExpr n))
  | .mvar _ => .error "universe metavariable"

def quoteLevels (ls : List Level) : Except String Expr := do
  return quoteList (mkConst ``Level) (← ls.mapM quoteLevel)

def quoteBinderInfo : BinderInfo → Expr
  | .default => mkConst ``BinderInfo.default
  | .implicit => mkConst ``BinderInfo.implicit
  | .strictImplicit => mkConst ``BinderInfo.strictImplicit
  | .instImplicit => mkConst ``BinderInfo.instImplicit

def quoteDataValue : DataValue → Except String Expr
  | .ofString s => .ok (mkApp (mkConst ``DataValue.ofString) (toExpr s))
  | .ofBool b => .ok (mkApp (mkConst ``DataValue.ofBool) (toExpr b))
  | .ofName n => .ok (mkApp (mkConst ``DataValue.ofName) (toExpr n))
  | .ofNat n => .ok (mkApp (mkConst ``DataValue.ofNat) (mkRawNatLit n))
  | _ => .error "metadata holding an integer or syntax"

def quoteMData (m : MData) : Except String Expr := do
  let entries ← m.entries.mapM fun (k, v) => do
    return mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Name)
      (mkConst ``DataValue) (toExpr k) (← quoteDataValue v)
  return mkApp (mkConst ``KVMap.mk)
    (quoteList (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Name)
      (mkConst ``DataValue)) entries)

/-- A closed kernel term as a term built from `Lean.Expr`'s constructors. -/
def quoteExpr : Expr → Except String Expr
  | .bvar i => .ok (mkApp (mkConst ``Expr.bvar) (mkRawNatLit i))
  | .fvar _ => .error "free variable"
  | .mvar _ => .error "metavariable"
  | .sort l => do return mkApp (mkConst ``Expr.sort) (← quoteLevel l)
  | .const c ls => do return mkApp2 (mkConst ``Expr.const) (toExpr c) (← quoteLevels ls)
  | .app f a => do return mkApp2 (mkConst ``Expr.app) (← quoteExpr f) (← quoteExpr a)
  | .lam n A b bi => do
    return mkApp4 (mkConst ``Expr.lam) (toExpr n) (← quoteExpr A) (← quoteExpr b)
      (quoteBinderInfo bi)
  | .forallE n A b bi => do
    return mkApp4 (mkConst ``Expr.forallE) (toExpr n) (← quoteExpr A) (← quoteExpr b)
      (quoteBinderInfo bi)
  | .letE n A v b nd => do
    return mkApp5 (mkConst ``Expr.letE) (toExpr n) (← quoteExpr A) (← quoteExpr v)
      (← quoteExpr b) (toExpr nd)
  | .lit l => .ok (mkApp (mkConst ``Expr.lit) (toExpr l))
  | .mdata m e => do return mkApp2 (mkConst ``Expr.mdata) (← quoteMData m) (← quoteExpr e)
  | .proj t i s => do
    return mkApp3 (mkConst ``Expr.proj) (toExpr t) (mkRawNatLit i) (← quoteExpr s)

def quoteNames (ns : List Name) : Expr := quoteList (mkConst ``Name) (ns.map toExpr)

def quoteConstantVal (v : ConstantVal) : Except String Expr := do
  return mkApp3 (mkConst ``ConstantVal.mk) (toExpr v.name) (quoteNames v.levelParams)
    (← quoteExpr v.type)

def quoteSafety : DefinitionSafety → Expr
  | .unsafe => mkConst ``DefinitionSafety.unsafe
  | .safe => mkConst ``DefinitionSafety.safe
  | .partial => mkConst ``DefinitionSafety.partial

def quoteHints : ReducibilityHints → Expr
  | .opaque => mkConst ``ReducibilityHints.opaque
  | .abbrev => mkConst ``ReducibilityHints.abbrev
  | .regular h => mkApp (mkConst ``ReducibilityHints.regular) (toExpr h)

def quoteQuotKind : QuotKind → Expr
  | .type => mkConst ``QuotKind.type
  | .ctor => mkConst ``QuotKind.ctor
  | .lift => mkConst ``QuotKind.lift
  | .ind => mkConst ``QuotKind.ind

def quoteRule (r : RecursorRule) : Except String Expr := do
  return mkApp3 (mkConst ``RecursorRule.mk) (toExpr r.ctor) (mkRawNatLit r.nfields)
    (← quoteExpr r.rhs)

/-- A constant of the environment as a term. -/
def quoteConst : ConstantInfo → Except String Expr
  | .axiomInfo v => do
    return mkApp (mkConst ``ConstantInfo.axiomInfo)
      (mkApp2 (mkConst ``AxiomVal.mk) (← quoteConstantVal v.toConstantVal) (toExpr v.isUnsafe))
  | .defnInfo v => do
    return mkApp (mkConst ``ConstantInfo.defnInfo)
      (mkAppN (mkConst ``DefinitionVal.mk) #[← quoteConstantVal v.toConstantVal,
        ← quoteExpr v.value, quoteHints v.hints, quoteSafety v.safety, quoteNames v.all])
  | .thmInfo v => do
    return mkApp (mkConst ``ConstantInfo.thmInfo)
      (mkApp3 (mkConst ``TheoremVal.mk) (← quoteConstantVal v.toConstantVal)
        (← quoteExpr v.value) (quoteNames v.all))
  | .opaqueInfo v => do
    return mkApp (mkConst ``ConstantInfo.opaqueInfo)
      (mkApp4 (mkConst ``OpaqueVal.mk) (← quoteConstantVal v.toConstantVal)
        (← quoteExpr v.value) (toExpr v.isUnsafe) (quoteNames v.all))
  | .quotInfo v => do
    return mkApp (mkConst ``ConstantInfo.quotInfo)
      (mkApp2 (mkConst ``QuotVal.mk) (← quoteConstantVal v.toConstantVal) (quoteQuotKind v.kind))
  | .inductInfo v => do
    return mkApp (mkConst ``ConstantInfo.inductInfo)
      (mkAppN (mkConst ``InductiveVal.mk) #[← quoteConstantVal v.toConstantVal,
        mkRawNatLit v.numParams, mkRawNatLit v.numIndices, quoteNames v.all, quoteNames v.ctors,
        mkRawNatLit v.numNested, toExpr v.isRec, toExpr v.isUnsafe, toExpr v.isReflexive])
  | .ctorInfo v => do
    return mkApp (mkConst ``ConstantInfo.ctorInfo)
      (mkAppN (mkConst ``ConstructorVal.mk) #[← quoteConstantVal v.toConstantVal,
        toExpr v.induct, mkRawNatLit v.cidx, mkRawNatLit v.numParams, mkRawNatLit v.numFields,
        toExpr v.isUnsafe])
  | .recInfo v => do
    let rules ← v.rules.mapM quoteRule
    return mkApp (mkConst ``ConstantInfo.recInfo)
      (mkAppN (mkConst ``RecursorVal.mk) #[← quoteConstantVal v.toConstantVal, quoteNames v.all,
        mkRawNatLit v.numParams, mkRawNatLit v.numIndices, mkRawNatLit v.numMotives,
        mkRawNatLit v.numMinors, quoteList (mkConst ``RecursorRule) rules, toExpr v.k,
        toExpr v.isUnsafe])

/-- A block's input as a term. -/
def quoteBlock (b : BlockInput) : Except String Expr := do
  let types ← b.types.mapM fun t => do
    let ctors ← t.ctors.mapM fun c => do
      return mkApp2 (mkConst ``Constructor.mk) (toExpr c.name) (← quoteExpr c.type)
    return mkApp3 (mkConst ``InductiveType.mk) (toExpr t.name) (← quoteExpr t.type)
      (quoteList (mkConst ``Constructor) ctors)
  let lvlList := mkApp (mkConst ``List [Level.zero]) (mkConst ``Level)
  let levels ← b.levels.mapM fun ls => do
    return quoteList lvlList (← ls.mapM quoteLevels)
  return mkAppN (mkConst ``BlockInput.mk) #[quoteNames b.levelParams, mkRawNatLit b.numParams,
    quoteList (mkConst ``InductiveType) types, toExpr b.isUnsafe, mkRawNatLit b.numNested,
    quoteList (mkApp (mkConst ``List [Level.zero]) lvlList) levels]

/-- A level of the specification as a term built from its constructors. -/
def quoteVLevel : Lean4Lean.VLevel → Expr
  | .zero => mkConst ``Lean4Lean.VLevel.zero
  | .succ l => mkApp (mkConst ``Lean4Lean.VLevel.succ) (quoteVLevel l)
  | .max a b => mkApp2 (mkConst ``Lean4Lean.VLevel.max) (quoteVLevel a) (quoteVLevel b)
  | .imax a b => mkApp2 (mkConst ``Lean4Lean.VLevel.imax) (quoteVLevel a) (quoteVLevel b)
  | .param i => mkApp (mkConst ``Lean4Lean.VLevel.param) (mkRawNatLit i)

/-- A term of the specification as a term built from its constructors. -/
def quoteSpecExpr : Mettapedia.Languages.Lean.Spec.Expr → Expr
  | .bvar i => mkApp (mkConst ``Mettapedia.Languages.Lean.Spec.Expr.bvar) (mkRawNatLit i)
  | .sort u => mkApp (mkConst ``Mettapedia.Languages.Lean.Spec.Expr.sort) (quoteVLevel u)
  | .const c us => mkApp2 (mkConst ``Mettapedia.Languages.Lean.Spec.Expr.const) (toExpr c)
      (quoteList (mkConst ``Lean4Lean.VLevel) (us.map quoteVLevel))
  | .app f a => mkApp2 (mkConst ``Mettapedia.Languages.Lean.Spec.Expr.app) (quoteSpecExpr f)
      (quoteSpecExpr a)
  | .lam A b => mkApp2 (mkConst ``Mettapedia.Languages.Lean.Spec.Expr.lam) (quoteSpecExpr A)
      (quoteSpecExpr b)
  | .forallE A b => mkApp2 (mkConst ``Mettapedia.Languages.Lean.Spec.Expr.forallE)
      (quoteSpecExpr A) (quoteSpecExpr b)
  | .letE A v b => mkApp3 (mkConst ``Mettapedia.Languages.Lean.Spec.Expr.letE)
      (quoteSpecExpr A) (quoteSpecExpr v) (quoteSpecExpr b)
  | .lit l => mkApp (mkConst ``Mettapedia.Languages.Lean.Spec.Expr.lit) (toExpr l)
  | .proj t i s => mkApp3 (mkConst ``Mettapedia.Languages.Lean.Spec.Expr.proj) (toExpr t)
      (mkRawNatLit i) (quoteSpecExpr s)

end Mettapedia.Tools.Formats.Lean.KernelEnv
