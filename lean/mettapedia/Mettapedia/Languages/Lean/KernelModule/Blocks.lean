module

public import Mettapedia.Languages.Lean.KernelModule.BlockData

/-!
# What a block of inductive types generates

The kernel's heads on a block (`InductDecl`): its counts, names, constructors and levels; its
type formers and constructors applied to parameters; the recursors' universe levels, motives,
minor premises, inductive hypotheses, types and computation rules; the projections and η rules of
its structure-like type formers; and the records and equations it adds (`Block.blockInfos`,
`Block.blockEqns`).

Each head computes the specification's definition of the same name. Where the module computes a
definition by a recursion of its own, the specification of that recursion is a function by the
same recursion (`etaGo`, `recRulesGo`, `ctorInfosGo`), proved equal to the specification's
definition; where it computes an index in another order, the definition is restated in that order
(`ihType_eq`, `minorType_eq`, `ihValue_eq`, `iotaRule_eq`, `recType_eq`).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Blocks

/-- The indices of a type former, if any (`InductDecl.indicesOf`). -/
def indicesAt : Option InductiveType → List Expr
  | some t => t.indices
  | none => []

/-- The `j`-th type former applied to the parameters, `k` binders up, and to indices, given its
container (`InductDecl.typeApp`). -/
def typeAppAt (D : InductDecl) : Option Container → Nat → Nat → List Expr → Expr
  | some C, _, k, is => Expr.appN (.const C.name C.levels) (C.args.map (·.liftN k) ++ is)
  | none, j, k, is =>
    Expr.appN (.const (D.typeName j) (VLevel.params D.uvars)) (Expr.bvarsFrom k D.nparams ++ is)

/-- A constructor applied to the parameters, `k` binders up, and to fields, given its type
former's container (`InductDecl.ctorApp`). -/
def ctorAppAt (D : InductDecl) : Option Container → Constructor → Nat → List Expr → Expr
  | some C, c, k, fs => Expr.appN (.const c.name C.levels) (C.args.map (·.liftN k) ++ fs)
  | none, c, k, fs =>
    Expr.appN (.const c.name (VLevel.params D.uvars)) (Expr.bvarsFrom k D.nparams ++ fs)

/-- Whether no constructor of a block has a recursive field (`InductDecl.structCtor`). -/
def noRecFields (D : InductDecl) : Bool :=
  D.ctors.all fun p => (InductDecl.recFields p.2.fields).isEmpty

/-- The single constructor of a type former without indices (`InductDecl.structLike`). -/
def structLikeAt : Option InductiveType → Option Constructor
  | some t => if t.indices.isEmpty then BlockData.singleCtor t.ctors else none
  | none => none

/-- The minor premise of a projection at a constructor of the `j`-th type former
(`InductDecl.projection`). -/
def projMinor (D : InductDecl) (d : Nat) (T : Expr) (ls : List VLevel) (ms : List Expr)
    (i j : Nat) (c : Constructor) : Expr :=
  let bs := Expr.substTel (Expr.liftTel 1 D.ntypes ((D.minorBinders c).map (·.instL ls))) ms
  Expr.lamTel bs (if j = d then .bvar (bs.length - 1 - i) else .lam (T.liftN bs.length) (.bvar 0))

/-- The projection onto the `i`-th field `f` (`InductDecl.projection`). -/
def projectionAt (D : InductDecl) (d : Nat) (f : Field) (prev : List Expr) (i : Nat) : Expr :=
  let ls := D.projLevels f.level
  let T := Expr.substArgs (f.type.liftN 1 i) prev
  let ms := (List.range D.ntypes).map (D.projMotive d T)
  let ns := D.ctors.map fun p => projMinor D d T ls ms i p.1 p.2
  Expr.appN (.const (Lean4Lean.recName (D.typeName d)) ls)
    (Expr.bvarsFrom 1 D.nparams ++ ms ++ ns ++ [.bvar 0])

/-- The η rule of the `d`-th type former before others, when it has one. -/
def etaAt (D : InductDecl) (d : Nat) : Option Constructor → List Equation → List Equation
  | none, rest => rest
  | some c, rest => D.etaRule d c :: rest

/-- The η rules of the `n` type formers from the `d`-th on. -/
def etaGo (D : InductDecl) (d : Nat) : Nat → List Equation
  | 0 => []
  | n + 1 => etaAt D d (D.structCtor d) (etaGo D (d + 1) n)

/-- The computation rule of the `m`-th constructor `c` before others, when `b` says it is one of
the `d`-th type former's. -/
def recRulesAt (D : InductDecl) (d m : Nat) (b : Bool) (c : Constructor) (rest : List RecRule) :
    List RecRule :=
  bif b then ⟨c.name, c.fields.length, (D.iotaRule m d c).rhs⟩ :: rest else rest

/-- The computation rules of the `d`-th recursor, at the constructors from the `m`-th on. -/
def recRulesGo (D : InductDecl) (d : Nat) : Nat → List (Nat × Constructor) → List RecRule
  | _, [] => []
  | m, (d', c) :: cs => recRulesAt D d m (decide (d' = d)) c (recRulesGo D d (m + 1) cs)

/-- The records of the constructors of the first `no` type formers. -/
def ctorInfosGo (D : InductDecl) (x : Bool) (no : Nat) : List (Nat × Constructor) → List ConstInfo
  | [] => []
  | (d, c) :: cs =>
    bif decide (d < no) then Block.ctorInfo D x d c :: ctorInfosGo D x no cs
    else ctorInfosGo D x no cs

def blkNparams (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.nat w = some (D.nparams)
  | _, _ => False

def blkNtypes (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.nat w = some (D.ntypes)
  | _, _ => False

def blkNorig (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.nat w = some (D.norig)
  | _, _ => False

def blkTypeNames (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.names h w = some (D.typeNames)
  | _, _ => False

def blkCtors (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.dctors h w = some (D.ctors)
  | _, _ => False

def blkNminors (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.nat w = some (D.nminors)
  | _, _ => False

def blkResultLevel (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.level w = some (D.resultLevel)
  | _, _ => False

def blkTypeName (h : Host) : HeadSpec
  | [bk, j], w =>
    ∀ D J, Read.inductDecl h bk = some D → Read.nat j = some J → Read.name h w = some (D.typeName J)
  | _, _ => False

/-- The name of a type former, if any. -/
def blkTypeNameK (h : Host) : HeadSpec
  | [o], w =>
    ∀ O, Read.opt (Read.itype h) o = some O →
      Read.name h w = some ((O.map (·.name)).getD .anonymous)
  | _, _ => False

def blkContainerOf (h : Host) : HeadSpec
  | [bk, j], w =>
    ∀ D J, Read.inductDecl h bk = some D → Read.nat j = some J →
      Read.container h w = some (D.containerOf J)
  | _, _ => False

def blkContainerOfK (h : Host) : HeadSpec
  | [o], w =>
    ∀ O, Read.opt (Read.itype h) o = some O → Read.container h w = some (O.bind (·.container))
  | _, _ => False

def blkIndicesOf (h : Host) : HeadSpec
  | [bk, j], w =>
    ∀ D J, Read.inductDecl h bk = some D → Read.nat j = some J →
      Read.exprs h w = some (D.indicesOf J)
  | _, _ => False

def blkIndicesOfK (h : Host) : HeadSpec
  | [o], w => ∀ O, Read.opt (Read.itype h) o = some O → Read.exprs h w = some (indicesAt O)
  | _, _ => False

def blkLargeElim (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.bool w = some (D.largeElim)
  | _, _ => False

def blkRecUvars (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.nat w = some (D.recUvars)
  | _, _ => False

def blkRecUvarsK : HeadSpec
  | [b, u], w =>
    ∀ B U, Read.bool b = some B → Read.nat u = some U → Read.nat w = some (if B then U + 1 else U)
  | _, _ => False

def blkBlockLevels (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.levels w = some (D.blockLevels)
  | _, _ => False

def blkBlockLevelsK : HeadSpec
  | [b, u], w =>
    ∀ B U, Read.bool b = some B → Read.nat u = some U →
      Read.levels w = some (if B then (List.range' 1 U).map VLevel.param else VLevel.params U)
  | _, _ => False

def blkToRec (h : Host) : HeadSpec
  | [bk, e], w =>
    ∀ D E, Read.inductDecl h bk = some D → Read.expr h e = some E → Read.expr h w = some (D.toRec E)
  | _, _ => False

def blkToRecs (h : Host) : HeadSpec
  | [bk, xs], w =>
    ∀ D Xs, Read.inductDecl h bk = some D → Read.exprs h xs = some Xs →
      Read.exprs h w = some (Xs.map D.toRec)
  | _, _ => False

def blkElimSort (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.expr h w = some (D.elimSort)
  | _, _ => False

def blkElimSortK (h : Host) : HeadSpec
  | [b], w =>
    ∀ B, Read.bool b = some B → Read.expr h w = some (if B then .sort (.param 0) else .sort .zero)
  | _, _ => False

def blkRecNameOf (h : Host) : HeadSpec
  | [bk, j], w =>
    ∀ D J, Read.inductDecl h bk = some D → Read.nat j = some J →
      Read.name h w = some (D.recNameOf J)
  | _, _ => False

/-- A recursor's name, given whether its type former is a declared one. -/
def blkRecNameOfK (h : Host) : HeadSpec
  | [b, bk, j, no], w =>
    ∀ B D J No, Read.bool b = some B → Read.inductDecl h bk = some D → Read.nat j = some J →
      Read.nat no = some No → B = decide (J < No) → No = D.norig →
      Read.name h w = some (D.recNameOf J)
  | _, _ => False

def blkRecConst (h : Host) : HeadSpec
  | [bk, j], w =>
    ∀ D J, Read.inductDecl h bk = some D → Read.nat j = some J → Read.expr h w = some (D.recConst J)
  | _, _ => False

def blkTypeApp (h : Host) : HeadSpec
  | [bk, j, k, ix], w =>
    ∀ D J K Is, Read.inductDecl h bk = some D → Read.nat j = some J → Read.nat k = some K →
      Read.exprs h ix = some Is → Read.expr h w = some (D.typeApp J K Is)
  | _, _ => False

def blkTypeAppK (h : Host) : HeadSpec
  | [c, bk, j, k, ix], w =>
    ∀ C D J K Is, Read.container h c = some C → Read.inductDecl h bk = some D →
      Read.nat j = some J → Read.nat k = some K → Read.exprs h ix = some Is →
      Read.expr h w = some (typeAppAt D C J K Is)
  | _, _ => False

def blkCtorApp (h : Host) : HeadSpec
  | [bk, d, x, k, xs], w =>
    ∀ D Dd C K Xs, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.ctor h x = some C →
      Read.nat k = some K → Read.exprs h xs = some Xs → Read.expr h w = some (D.ctorApp Dd C K Xs)
  | _, _ => False

def blkCtorAppK (h : Host) : HeadSpec
  | [c, bk, x, k, xs], w =>
    ∀ Co D C K Xs, Read.container h c = some Co → Read.inductDecl h bk = some D →
      Read.ctor h x = some C → Read.nat k = some K → Read.exprs h xs = some Xs →
      Read.expr h w = some (ctorAppAt D Co C K Xs)
  | _, _ => False

def blkMotiveType (h : Host) : HeadSpec
  | [bk, j], w =>
    ∀ D J, Read.inductDecl h bk = some D → Read.nat j = some J →
      Read.expr h w = some (D.motiveType J)
  | _, _ => False

/-- The motives of the type formers from the `J`-th on. -/
def blkMotiveTypes (h : Host) : HeadSpec
  | [bk, j, n], w =>
    ∀ D J N, Read.inductDecl h bk = some D → Read.nat j = some J → Read.nat n = some N →
      Read.exprs h w = some ((List.range' J N).map D.motiveType)
  | _, _ => False

def blkMotives (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.exprs h w = some (D.motives)
  | _, _ => False

def blkIhType (h : Host) : HeadSpec
  | [bk, nf, p, xs, j, ix], w =>
    ∀ D NF P Xs J Is, Read.inductDecl h bk = some D → Read.nat nf = some NF → Read.nat p = some P →
      Read.exprs h xs = some Xs → Read.nat j = some J → Read.exprs h ix = some Is →
      Read.expr h w = some (D.ihType NF (P, Xs, J, Is))
  | _, _ => False

def blkIhTypes (h : Host) : HeadSpec
  | [bk, nf, rs], w =>
    ∀ D NF Rs, Read.inductDecl h bk = some D → Read.nat nf = some NF →
      Read.recFields h rs = some Rs → Read.exprs h w = some (Rs.map (D.ihType NF))
  | _, _ => False

def blkMinorType (h : Host) : HeadSpec
  | [bk, d, x], w =>
    ∀ D Dd C, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.ctor h x = some C →
      Read.expr h w = some (D.minorType Dd C)
  | _, _ => False

def blkMinorTypes (h : Host) : HeadSpec
  | [bk, cs], w =>
    ∀ D Cs, Read.inductDecl h bk = some D → Read.dctors h cs = some Cs →
      Read.exprs h w = some (Cs.map fun p => D.minorType p.1 p.2)
  | _, _ => False

def blkMinors (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.exprs h w = some (D.minors)
  | _, _ => False

def blkRuleBinders (h : Host) : HeadSpec
  | [bk, x], w =>
    ∀ D C, Read.inductDecl h bk = some D → Read.ctor h x = some C →
      Read.exprs h w = some (D.ruleBinders C)
  | _, _ => False

def blkRecHead (h : Host) : HeadSpec
  | [bk, nf, n, j], w =>
    ∀ D NF N J, Read.inductDecl h bk = some D → Read.nat nf = some NF → Read.nat n = some N →
      Read.nat j = some J → Read.expr h w = some (D.recHead NF N J)
  | _, _ => False

def blkIhValue (h : Host) : HeadSpec
  | [bk, nf, p, xs, j, ix], w =>
    ∀ D NF P Xs J Is, Read.inductDecl h bk = some D → Read.nat nf = some NF → Read.nat p = some P →
      Read.exprs h xs = some Xs → Read.nat j = some J → Read.exprs h ix = some Is →
      Read.expr h w = some (D.ihValue NF (P, Xs, J, Is))
  | _, _ => False

def blkIhValues (h : Host) : HeadSpec
  | [bk, nf, rs], w =>
    ∀ D NF Rs, Read.inductDecl h bk = some D → Read.nat nf = some NF →
      Read.recFields h rs = some Rs → Read.exprs h w = some (Rs.map (D.ihValue NF))
  | _, _ => False

def blkRuleCtorApp (h : Host) : HeadSpec
  | [bk, d, x], w =>
    ∀ D Dd C, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.ctor h x = some C →
      Read.expr h w = some (D.ruleCtorApp Dd C)
  | _, _ => False

def blkRuleRet (h : Host) : HeadSpec
  | [bk, x], w =>
    ∀ D C, Read.inductDecl h bk = some D → Read.ctor h x = some C →
      Read.exprs h w = some (D.ruleRet C)
  | _, _ => False

def blkIotaRule (h : Host) : HeadSpec
  | [bk, m, d, x], w =>
    ∀ D M Dd C, Read.inductDecl h bk = some D → Read.nat m = some M → Read.nat d = some Dd →
      Read.ctor h x = some C → Read.eqn h w = some (D.iotaRule M Dd C)
  | _, _ => False

def blkIotaRules (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.eqns h w = some (D.iotaRules)
  | _, _ => False

/-- The computation rules of the constructors from the `M`-th on. -/
def blkIotaRulesGo (h : Host) : HeadSpec
  | [bk, m, cs], w =>
    ∀ D M Cs, Read.inductDecl h bk = some D → Read.nat m = some M → Read.dctors h cs = some Cs →
      Read.eqns h w = some ((Cs.zipIdx M).map fun p => D.iotaRule p.2 p.1.1 p.1.2)
  | _, _ => False

def blkIsRec (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.bool w = some (D.isRec)
  | _, _ => False

def blkStructLike (h : Host) : HeadSpec
  | [bk, d], w =>
    ∀ D Dd, Read.inductDecl h bk = some D → Read.nat d = some Dd →
      Read.opt (Read.ctor h) w = some (D.structLike Dd)
  | _, _ => False

def blkStructLike1 (h : Host) : HeadSpec
  | [b, bk, d], w =>
    ∀ B D Dd, Read.bool b = some B → Read.inductDecl h bk = some D → Read.nat d = some Dd →
      B = decide (Dd < D.norig) → Read.opt (Read.ctor h) w = some (D.structLike Dd)
  | _, _ => False

def blkStructLike2 (h : Host) : HeadSpec
  | [o], w =>
    ∀ O, Read.opt (Read.itype h) o = some O → Read.opt (Read.ctor h) w = some (structLikeAt O)
  | _, _ => False

def blkStructCtor (h : Host) : HeadSpec
  | [bk, d], w =>
    ∀ D Dd, Read.inductDecl h bk = some D → Read.nat d = some Dd →
      Read.opt (Read.ctor h) w = some (D.structCtor Dd)
  | _, _ => False

def blkStructCtorK (h : Host) : HeadSpec
  | [b, bk, d], w =>
    ∀ B D Dd, Read.bool b = some B → Read.inductDecl h bk = some D → Read.nat d = some Dd →
      B = (!D.isRec && noRecFields D) → Read.opt (Read.ctor h) w = some (D.structCtor Dd)
  | _, _ => False

def blkMinorBinders (h : Host) : HeadSpec
  | [bk, x], w =>
    ∀ D C, Read.inductDecl h bk = some D → Read.ctor h x = some C →
      Read.exprs h w = some (D.minorBinders C)
  | _, _ => False

def blkProjLevels (h : Host) : HeadSpec
  | [bk, l], w =>
    ∀ D L, Read.inductDecl h bk = some D → Read.level l = some L →
      Read.levels w = some (D.projLevels L)
  | _, _ => False

def blkProjLevelsK : HeadSpec
  | [b, u, l], w =>
    ∀ B U L, Read.bool b = some B → Read.nat u = some U → Read.level l = some L →
      Read.levels w = some (if B then L :: VLevel.params U else VLevel.params U)
  | _, _ => False

def blkProjMotive (h : Host) : HeadSpec
  | [bk, d, t, j], w =>
    ∀ D Dd T J, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.expr h t = some T →
      Read.nat j = some J → Read.expr h w = some (D.projMotive Dd T J)
  | _, _ => False

def blkProjMotiveK (h : Host) : HeadSpec
  | [b, bk, d, t, j], w =>
    ∀ B D Dd T J, Read.bool b = some B → Read.inductDecl h bk = some D → Read.nat d = some Dd →
      Read.expr h t = some T → Read.nat j = some J → B = decide (J = Dd) →
      Read.expr h w = some (D.projMotive Dd T J)
  | _, _ => False

def blkProjMotives (h : Host) : HeadSpec
  | [bk, d, t, j, n], w =>
    ∀ D Dd T J N, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.expr h t = some T →
      Read.nat j = some J → Read.nat n = some N →
      Read.exprs h w = some ((List.range' J N).map (D.projMotive Dd T))
  | _, _ => False

def blkProjMinor (h : Host) : HeadSpec
  | [bk, d, t, ls, ms, i, j, x], w =>
    ∀ D Dd T Ls Ms I J C, Read.inductDecl h bk = some D → Read.nat d = some Dd →
      Read.expr h t = some T → Read.levels ls = some Ls → Read.exprs h ms = some Ms →
      Read.nat i = some I → Read.nat j = some J → Read.ctor h x = some C →
      Read.expr h w = some (projMinor D Dd T Ls Ms I J C)
  | _, _ => False

def blkProjMinorK (h : Host) : HeadSpec
  | [b, bs, t, i], w =>
    ∀ B Bs T I, Read.bool b = some B → Read.exprs h bs = some Bs → Read.expr h t = some T →
      Read.nat i = some I →
      Read.expr h w =
        some (bif B then .bvar (Bs.length - 1 - I) else .lam (T.liftN Bs.length) (.bvar 0))
  | _, _ => False

def blkProjMinors (h : Host) : HeadSpec
  | [bk, d, t, ls, ms, i, cs], w =>
    ∀ D Dd T Ls Ms I Cs, Read.inductDecl h bk = some D → Read.nat d = some Dd →
      Read.expr h t = some T → Read.levels ls = some Ls → Read.exprs h ms = some Ms →
      Read.nat i = some I → Read.dctors h cs = some Cs →
      Read.exprs h w = some (Cs.map fun p => projMinor D Dd T Ls Ms I p.1 p.2)
  | _, _ => False

def blkProjection (h : Host) : HeadSpec
  | [bk, d, x, prev, i], w =>
    ∀ D Dd C Prev I, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.ctor h x = some C →
      Read.exprs h prev = some Prev → Read.nat i = some I →
      Read.expr h w = some (D.projection Dd C Prev I)
  | _, _ => False

def blkProjection1 (h : Host) : HeadSpec
  | [fd, bk, d, prev, i], w =>
    ∀ F D Dd Prev I, Read.field h fd = some F → Read.inductDecl h bk = some D →
      Read.nat d = some Dd → Read.exprs h prev = some Prev → Read.nat i = some I →
      Read.expr h w = some (projectionAt D Dd F Prev I)
  | _, _ => False

def blkProjsUpTo (h : Host) : HeadSpec
  | [bk, d, x, n], w =>
    ∀ D Dd C N, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.ctor h x = some C →
      Read.nat n = some N → Read.exprs h w = some (D.projectionsUpTo Dd C N)
  | _, _ => False

def blkProjections (h : Host) : HeadSpec
  | [bk, d, x], w =>
    ∀ D Dd C, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.ctor h x = some C →
      Read.exprs h w = some (D.projections Dd C)
  | _, _ => False

def blkEtaRule (h : Host) : HeadSpec
  | [bk, d, x], w =>
    ∀ D Dd C, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.ctor h x = some C →
      Read.eqn h w = some (D.etaRule Dd C)
  | _, _ => False

def blkEtaRules (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.eqns h w = some (D.etaRules)
  | _, _ => False

def blkEtaRulesK (h : Host) : HeadSpec
  | [b, bk], w =>
    ∀ B D, Read.bool b = some B → Read.inductDecl h bk = some D →
      Read.eqns h w = some (if B then etaGo D 0 D.norig else [])
  | _, _ => False

def blkEtaRulesGo (h : Host) : HeadSpec
  | [bk, d, n], w =>
    ∀ D Dd N, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.nat n = some N →
      Read.eqns h w = some (etaGo D Dd N)
  | _, _ => False

def blkEtaRulesAt (h : Host) : HeadSpec
  | [o, bk, d, rest], w =>
    ∀ O D Dd Rest, Read.opt (Read.ctor h) o = some O → Read.inductDecl h bk = some D →
      Read.nat d = some Dd → Read.eqns h rest = some Rest → Read.eqns h w = some (etaAt D Dd O Rest)
  | _, _ => False

def blkBlockEqns (h : Host) : HeadSpec
  | [bk, x], w =>
    ∀ D X, Read.inductDecl h bk = some D → Read.bool x = some X →
      Read.eqns h w = some (Block.blockEqns D X)
  | _, _ => False

def blkIsRecB (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.bool w = some (Block.isRecB D)
  | _, _ => False

def blkIsReflexiveB (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.bool w = some (Block.isReflexiveB D)
  | _, _ => False

def blkKTarget (h : Host) : HeadSpec
  | [bk], w => ∀ D, Read.inductDecl h bk = some D → Read.bool w = some (Block.kTarget D)
  | _, _ => False

def blkTypeInfo (h : Host) : HeadSpec
  | [bk, x, t], w =>
    ∀ D X T, Read.inductDecl h bk = some D → Read.bool x = some X → Read.itype h t = some T →
      Read.ci h w = some (Block.typeInfo D X T)
  | _, _ => False

def blkTypeInfos (h : Host) : HeadSpec
  | [bk, x], w =>
    ∀ D X, Read.inductDecl h bk = some D → Read.bool x = some X →
      Read.cis h w = some (Block.typeInfos D X)
  | _, _ => False

def blkTypeInfosGo (h : Host) : HeadSpec
  | [bk, x, ts, n], w =>
    ∀ D X Ts N, Read.inductDecl h bk = some D → Read.bool x = some X → Read.itypes h ts = some Ts →
      Read.nat n = some N → Read.cis h w = some ((Ts.take N).map (Block.typeInfo D X))
  | _, _ => False

def blkCtorIdx (h : Host) : HeadSpec
  | [bk, d, x], w =>
    ∀ D Dd C, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.ctor h x = some C →
      Read.nat w = some (Block.ctorIdx D Dd C)
  | _, _ => False

def blkCtorIdxK (h : Host) : HeadSpec
  | [o, n], w =>
    ∀ O N, Read.opt (Read.itype h) o = some O → Read.name h n = some N →
      Read.nat w = some ((O.map fun t => (t.ctors.map (·.name)).findIdx (nameEqB · N)).getD 0)
  | _, _ => False

def blkCtorType (h : Host) : HeadSpec
  | [bk, d, x], w =>
    ∀ D Dd C, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.ctor h x = some C →
      Read.expr h w = some (D.ctorType Dd C)
  | _, _ => False

def blkCtorInfo (h : Host) : HeadSpec
  | [bk, x, d, c], w =>
    ∀ D X Dd C, Read.inductDecl h bk = some D → Read.bool x = some X → Read.nat d = some Dd →
      Read.ctor h c = some C → Read.ci h w = some (Block.ctorInfo D X Dd C)
  | _, _ => False

def blkRecRules (h : Host) : HeadSpec
  | [bk, d], w =>
    ∀ D Dd, Read.inductDecl h bk = some D → Read.nat d = some Dd →
      Read.recRules h w = some (Block.recRules D Dd)
  | _, _ => False

def blkRecRulesGo (h : Host) : HeadSpec
  | [bk, d, m, cs], w =>
    ∀ D Dd M Cs, Read.inductDecl h bk = some D → Read.nat d = some Dd → Read.nat m = some M →
      Read.dctors h cs = some Cs → Read.recRules h w = some (recRulesGo D Dd M Cs)
  | _, _ => False

def blkRecRulesK (h : Host) : HeadSpec
  | [b, bk, d, m, c, cs], w =>
    ∀ B D Dd M C Cs, Read.bool b = some B → Read.inductDecl h bk = some D → Read.nat d = some Dd →
      Read.nat m = some M → Read.ctor h c = some C → Read.dctors h cs = some Cs →
      Read.recRules h w = some (recRulesAt D Dd M B C (recRulesGo D Dd (M + 1) Cs))
  | _, _ => False

def blkRecType (h : Host) : HeadSpec
  | [bk, d], w =>
    ∀ D Dd, Read.inductDecl h bk = some D → Read.nat d = some Dd →
      Read.expr h w = some (D.recType Dd)
  | _, _ => False

def blkRecInfo (h : Host) : HeadSpec
  | [bk, x, d], w =>
    ∀ D X Dd, Read.inductDecl h bk = some D → Read.bool x = some X → Read.nat d = some Dd →
      Read.ci h w = some (Block.recInfo D X Dd)
  | _, _ => False

def blkCtorInfos (h : Host) : HeadSpec
  | [bk, x, no, cs], w =>
    ∀ D X No Cs, Read.inductDecl h bk = some D → Read.bool x = some X → Read.nat no = some No →
      Read.dctors h cs = some Cs → Read.cis h w = some (ctorInfosGo D X No Cs)
  | _, _ => False

def blkCtorInfosK (h : Host) : HeadSpec
  | [b, bk, x, no, d, c, cs], w =>
    ∀ B D X No Dd C Cs, Read.bool b = some B → Read.inductDecl h bk = some D →
      Read.bool x = some X → Read.nat no = some No → Read.nat d = some Dd → Read.ctor h c = some C →
      Read.dctors h cs = some Cs →
      Read.cis h w =
        some (bif B then Block.ctorInfo D X Dd C :: ctorInfosGo D X No Cs else ctorInfosGo D X No
          Cs)
  | _, _ => False

def blkRecInfos (h : Host) : HeadSpec
  | [bk, x, j, n], w =>
    ∀ D X J N, Read.inductDecl h bk = some D → Read.bool x = some X → Read.nat j = some J →
      Read.nat n = some N → Read.cis h w = some ((List.range' J N).map (Block.recInfo D X))
  | _, _ => False

def blkBlockInfos (h : Host) : HeadSpec
  | [bk, x], w =>
    ∀ D X, Read.inductDecl h bk = some D → Read.bool x = some X →
      Read.cis h w = some (Block.blockInfos D X)
  | _, _ => False

theorem params_eq (n : Nat) : VLevel.params n = (List.range' 0 n).map VLevel.param := by
  rw [VLevel.params, List.range_eq_range']

theorem decide_le (a b : VLevel) : decide (a ≤ b) = VLevel.leB a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, VLevel.leB_iff]

theorem add_two (n : Nat) : n + 1 + 1 = n + 2 := rfl

theorem any_not {α : Type} (l : List α) (f : α → Bool) : (l.any fun a => !f a) = !l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem eqn_mk_eq {u : Nat} {l r t : Expr} {x : Bool} {E : Equation} :
    (⟨u, l, r, t, x⟩ = E) ↔ u = E.uvars ∧ l = E.lhs ∧ r = E.rhs ∧ t = E.type ∧ x = E.isUnsafe := by
  cases E; simp

theorem ctors_eq (D : InductDecl) :
    D.ctors = (D.types.zipIdx 0).flatMap fun p => p.1.ctors.map (p.2, ·) := rfl

theorem indicesOf_eq (D : InductDecl) (j : Nat) : D.indicesOf j = indicesAt D.types[j]? := rfl

theorem typeApp_eq (D : InductDecl) (j k : Nat) (is : List Expr) :
    D.typeApp j k is = typeAppAt D (D.containerOf j) j k is := by
  unfold InductDecl.typeApp typeAppAt
  cases D.containerOf j <;> rfl

theorem ctorApp_eq (D : InductDecl) (d : Nat) (c : Constructor) (k : Nat) (fs : List Expr) :
    D.ctorApp d c k fs = ctorAppAt D (D.containerOf d) c k fs := by
  unfold InductDecl.ctorApp ctorAppAt
  cases D.containerOf d <;> rfl

theorem largeElim_eq (D : InductDecl) :
    D.largeElim = (VLevel.leB (.succ .zero) D.resultLevel || BlockData.oneElimTypes D.types) := by
  unfold InductDecl.largeElim
  rw [decide_le]
  congr 1
  rcases D with ⟨u, ps, ts⟩
  rcases ts with _ | ⟨t, _ | ⟨t', ts⟩⟩
  · rfl
  · rcases t with ⟨n, ty, ix, l, cs, cn⟩
    rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> rfl
  · rfl

theorem blockLevels_eq (D : InductDecl) :
    D.blockLevels =
      if D.largeElim then (List.range' 1 D.uvars).map VLevel.param else VLevel.params D.uvars := by
  unfold InductDecl.blockLevels
  congr 1
  rw [List.range'_eq_map_range, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, VLevel.param.injEq]
  omega

theorem toRec_eq (D : InductDecl) : D.toRec = fun e => e.instL D.blockLevels := rfl

theorem ihType_eq (D : InductDecl) (nf p : Nat) (xs : List Expr) (j : Nat) (is : List Expr) :
    D.ihType nf (p, xs, j, is) =
      Expr.forallTel (Expr.liftTel (nf - p) 0 (Expr.liftTel D.ntypes p (xs.map D.toRec)))
        (.app
          (Expr.appN (.bvar ((xs.map D.toRec).length + (nf + (D.ntypes - (j + 1)))))
            (((is.map D.toRec).map (·.liftN D.ntypes ((xs.map D.toRec).length + p))).map
              (·.liftN (nf - p) (xs.map D.toRec).length)))
          (Expr.appN (.bvar ((xs.map D.toRec).length + (nf - (p + 1))))
            (Expr.bvarsFrom 0 (xs.map D.toRec).length))) := by
  simp only [InductDecl.ihType, List.map_map, Function.comp_def]
  rw [show ∀ a : Nat, a + nf + (D.ntypes - 1 - j) = a + (nf + (D.ntypes - (j + 1))) from
      fun a => by omega,
    show nf - 1 - p = nf - (p + 1) by omega]

theorem minorType_eq (D : InductDecl) (d : Nat) (c : Constructor) :
    D.minorType d c =
      Expr.forallTel (Expr.liftTel D.ntypes 0 ((c.fields.map (·.type)).map D.toRec))
        (Expr.forallTel
          (Expr.indepTel 0 (((c.fields.zipIdx 0).filterMap BlockData.recSel).map
            (D.ihType c.fields.length)))
          (.app
            (Expr.appN (.bvar (((c.fields.zipIdx 0).filterMap BlockData.recSel).length +
                (c.fields.length + (D.ntypes - (d + 1)))))
              (((c.ret.map D.toRec).map (·.liftN D.ntypes c.fields.length)).map
                (·.liftN ((c.fields.zipIdx 0).filterMap BlockData.recSel).length 0)))
            (D.toRec (D.ctorApp d c
              (((c.fields.zipIdx 0).filterMap BlockData.recSel).length +
                (c.fields.length + D.ntypes))
              (Expr.bvarsFrom ((c.fields.zipIdx 0).filterMap BlockData.recSel).length
                c.fields.length))))) := by
  simp only [InductDecl.minorType, BlockData.recFields_eq, List.map_map, Function.comp_def]
  rw [show ∀ a : Nat, a + c.fields.length + (D.ntypes - 1 - d) =
      a + (c.fields.length + (D.ntypes - (d + 1))) from fun a => by omega,
    show ∀ a : Nat, a + c.fields.length + D.ntypes = a + (c.fields.length + D.ntypes) from
      fun a => by omega]

theorem minors_eq (D : InductDecl) :
    D.minors = Expr.indepTel 0 (D.ctors.map fun p => D.minorType p.1 p.2) := rfl

theorem ihValue_eq (D : InductDecl) (nf p : Nat) (xs : List Expr) (j : Nat) (is : List Expr) :
    D.ihValue nf (p, xs, j, is) =
      Expr.lamTel
        (Expr.liftTel (nf - p) 0 (Expr.liftTel (D.ntypes + D.nminors) p (xs.map D.toRec)))
        (.app
          (Expr.appN (D.recHead nf (xs.map D.toRec).length j)
            (((is.map D.toRec).map
                (·.liftN (D.ntypes + D.nminors) ((xs.map D.toRec).length + p))).map
              (·.liftN (nf - p) (xs.map D.toRec).length)))
          (Expr.appN (.bvar ((xs.map D.toRec).length + (nf - (p + 1))))
            (Expr.bvarsFrom 0 (xs.map D.toRec).length))) := by
  simp only [InductDecl.ihValue, List.map_map, Function.comp_def]
  rw [show nf - 1 - p = nf - (p + 1) by omega]

theorem iotaRule_eq (D : InductDecl) (m d : Nat) (c : Constructor) :
    D.iotaRule m d c =
      { uvars := D.recUvars
        lhs := Expr.lamTel (D.ruleBinders c)
          (.app (Expr.appN (D.recHead c.fields.length 0 d) (D.ruleRet c)) (D.ruleCtorApp d c))
        rhs := Expr.lamTel (D.ruleBinders c)
          (Expr.appN (.bvar (c.fields.length + (D.nminors - (m + 1))))
            (Expr.bvarsFrom 0 c.fields.length ++
              ((c.fields.zipIdx 0).filterMap BlockData.recSel).map (D.ihValue c.fields.length)))
        type := Expr.forallTel (D.ruleBinders c)
          (.app
            (Expr.appN (.bvar (c.fields.length + (D.nminors + (D.ntypes - (d + 1)))))
              (D.ruleRet c))
            (D.ruleCtorApp d c))
        isUnsafe := false } := by
  simp only [InductDecl.iotaRule, BlockData.recFields_eq]
  rw [show D.nminors - 1 - m = D.nminors - (m + 1) by omega,
    show c.fields.length + D.nminors + (D.ntypes - 1 - d) =
      c.fields.length + (D.nminors + (D.ntypes - (d + 1))) by omega]

theorem iotaRules_eq (D : InductDecl) :
    D.iotaRules = (D.ctors.zipIdx 0).map fun p => D.iotaRule p.2 p.1.1 p.1.2 := by
  rw [InductDecl.iotaRules, List.mapIdx_eq_zipIdx_map]

theorem isRec_eq (D : InductDecl) :
    D.isRec = D.ctors.any fun p =>
      p.2.params.any (·.mentions D.typeNames) || p.2.fields.any (·.dom.mentions D.typeNames) := rfl

theorem structLike_eq (D : InductDecl) (d : Nat) :
    D.structLike d = if d < D.norig then structLikeAt D.types[d]? else none := by
  unfold InductDecl.structLike
  split
  · rcases D.types[d]? with _ | ⟨n, ty, ix, l, cs, cn⟩
    · rfl
    · rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> rfl
  · rfl

theorem structCtor_eq (D : InductDecl) (d : Nat) :
    D.structCtor d = bif !D.isRec && noRecFields D then D.structLike d else none := by
  unfold InductDecl.structCtor noRecFields
  generalize D.isRec = a
  generalize (D.ctors.all fun p => (InductDecl.recFields p.2.fields).isEmpty) = b
  cases a <;> cases b <;> simp

theorem projection_eq (D : InductDecl) (d : Nat) (c : Constructor) (prev : List Expr) (i : Nat) :
    D.projection d c prev i = projectionAt D d (c.fields.getD i default) prev i := rfl

theorem etaGo_eq (D : InductDecl) : ∀ d n : Nat,
    etaGo D d n = (List.range' d n).filterMap fun d => (D.structCtor d).map (D.etaRule d)
  | _, 0 => rfl
  | d, n + 1 => by
    simp only [etaGo, etaGo_eq D (d + 1) n, List.range'_succ, List.filterMap_cons]
    cases D.structCtor d <;> rfl

theorem etaRules_eq (D : InductDecl) :
    D.etaRules = if D.largeElim then etaGo D 0 D.norig else [] := by
  rw [InductDecl.etaRules, etaGo_eq, List.range_eq_range']

theorem kTarget_eq (D : InductDecl) :
    Block.kTarget D = (decide (D.resultLevel ≈ .zero) && BlockData.kTargetTypes D.types) := by
  unfold Block.kTarget
  congr 1
  rcases D with ⟨u, ps, ts⟩
  rcases ts with _ | ⟨t, _ | ⟨t', ts⟩⟩
  · rfl
  · rcases t with ⟨n, ty, ix, l, cs, cn⟩
    rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> rfl
  · rfl

theorem recRulesGo_eq (D : InductDecl) (d : Nat) : ∀ (m : Nat) (cs : List (Nat × Constructor)),
    recRulesGo D d m cs = ((cs.zipIdx m).filter fun p => decide (p.1.1 = d)).map fun p =>
      ⟨p.1.2.name, p.1.2.fields.length, (D.iotaRule p.2 d p.1.2).rhs⟩
  | _, [] => rfl
  | m, (d', c) :: cs => by
    rw [recRulesGo, recRulesGo_eq D d (m + 1) cs, List.zipIdx_cons, List.filter_cons]
    by_cases hd : d' = d <;> simp [recRulesAt, hd]

theorem recRules_eq (D : InductDecl) (d : Nat) : Block.recRules D d = recRulesGo D d 0 D.ctors := by
  rw [recRulesGo_eq]
  rfl

theorem recType_eq (D : InductDecl) (d : Nat) :
    D.recType d =
      Expr.forallTel (D.params.map D.toRec)
        (Expr.forallTel D.motives
          (Expr.forallTel D.minors
            (Expr.forallTel (Expr.liftTel (D.ntypes + D.nminors) 0 ((D.indicesOf d).map D.toRec))
              (.forallE
                (D.toRec (D.typeApp d (((D.indicesOf d).map D.toRec).length + D.nminors + D.ntypes)
                  (Expr.bvarsFrom 0 ((D.indicesOf d).map D.toRec).length)))
                (.app
                  (Expr.appN
                    (.bvar (((D.indicesOf d).map D.toRec).length + D.nminors +
                      (D.ntypes - 1 - d) + 1))
                    (Expr.bvarsFrom 1 ((D.indicesOf d).map D.toRec).length))
                  (.bvar 0)))))) := by
  simp only [InductDecl.recType]
  rw [show ∀ a b c : Nat, 1 + a + b + c = a + b + c + 1 from fun a b c => by omega]

theorem ctorInfosGo_eq (D : InductDecl) (x : Bool) (no : Nat) : ∀ cs : List (Nat × Constructor),
    ctorInfosGo D x no cs = (cs.filter (·.1 < no)).map fun p => Block.ctorInfo D x p.1 p.2
  | [] => rfl
  | (d, c) :: cs => by
    rw [ctorInfosGo, ctorInfosGo_eq D x no cs, List.filter_cons]
    by_cases hd : d < no <;> simp [hd]

/-- The heads of `Blocks` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) : Prop where
  blkNparams : S "blk.nparams" = Blocks.blkNparams h
  blkNtypes : S "blk.ntypes" = Blocks.blkNtypes h
  blkNorig : S "blk.norig" = Blocks.blkNorig h
  blkTypeNames : S "blk.typeNames" = Blocks.blkTypeNames h
  blkCtors : S "blk.ctors" = Blocks.blkCtors h
  blkNminors : S "blk.nminors" = Blocks.blkNminors h
  blkResultLevel : S "blk.resultLevel" = Blocks.blkResultLevel h
  blkTypeName : S "blk.typeName" = Blocks.blkTypeName h
  blkTypeNameK : S "blk.typeName.k" = Blocks.blkTypeNameK h
  blkContainerOf : S "blk.containerOf" = Blocks.blkContainerOf h
  blkContainerOfK : S "blk.containerOf.k" = Blocks.blkContainerOfK h
  blkIndicesOf : S "blk.indicesOf" = Blocks.blkIndicesOf h
  blkIndicesOfK : S "blk.indicesOf.k" = Blocks.blkIndicesOfK h
  blkLargeElim : S "blk.largeElim" = Blocks.blkLargeElim h
  blkRecUvars : S "blk.recUvars" = Blocks.blkRecUvars h
  blkRecUvarsK : S "blk.recUvars.k" = Blocks.blkRecUvarsK
  blkBlockLevels : S "blk.blockLevels" = Blocks.blkBlockLevels h
  blkBlockLevelsK : S "blk.blockLevels.k" = Blocks.blkBlockLevelsK
  blkToRec : S "blk.toRec" = Blocks.blkToRec h
  blkToRecs : S "blk.toRecs" = Blocks.blkToRecs h
  blkElimSort : S "blk.elimSort" = Blocks.blkElimSort h
  blkElimSortK : S "blk.elimSort.k" = Blocks.blkElimSortK h
  blkRecNameOf : S "blk.recNameOf" = Blocks.blkRecNameOf h
  blkRecNameOfK : S "blk.recNameOf.k" = Blocks.blkRecNameOfK h
  blkRecConst : S "blk.recConst" = Blocks.blkRecConst h
  blkTypeApp : S "blk.typeApp" = Blocks.blkTypeApp h
  blkTypeAppK : S "blk.typeApp.k" = Blocks.blkTypeAppK h
  blkCtorApp : S "blk.ctorApp" = Blocks.blkCtorApp h
  blkCtorAppK : S "blk.ctorApp.k" = Blocks.blkCtorAppK h
  blkMotiveType : S "blk.motiveType" = Blocks.blkMotiveType h
  blkMotiveTypes : S "blk.motiveTypes" = Blocks.blkMotiveTypes h
  blkMotives : S "blk.motives" = Blocks.blkMotives h
  blkIhType : S "blk.ihType" = Blocks.blkIhType h
  blkIhTypes : S "blk.ihTypes" = Blocks.blkIhTypes h
  blkMinorType : S "blk.minorType" = Blocks.blkMinorType h
  blkMinorTypes : S "blk.minorTypes" = Blocks.blkMinorTypes h
  blkMinors : S "blk.minors" = Blocks.blkMinors h
  blkRuleBinders : S "blk.ruleBinders" = Blocks.blkRuleBinders h
  blkRecHead : S "blk.recHead" = Blocks.blkRecHead h
  blkIhValue : S "blk.ihValue" = Blocks.blkIhValue h
  blkIhValues : S "blk.ihValues" = Blocks.blkIhValues h
  blkRuleCtorApp : S "blk.ruleCtorApp" = Blocks.blkRuleCtorApp h
  blkRuleRet : S "blk.ruleRet" = Blocks.blkRuleRet h
  blkIotaRule : S "blk.iotaRule" = Blocks.blkIotaRule h
  blkIotaRules : S "blk.iotaRules" = Blocks.blkIotaRules h
  blkIotaRulesGo : S "blk.iotaRules.go" = Blocks.blkIotaRulesGo h
  blkIsRec : S "blk.isRec" = Blocks.blkIsRec h
  blkStructLike : S "blk.structLike" = Blocks.blkStructLike h
  blkStructLike1 : S "blk.structLike.1" = Blocks.blkStructLike1 h
  blkStructLike2 : S "blk.structLike.2" = Blocks.blkStructLike2 h
  blkStructCtor : S "blk.structCtor" = Blocks.blkStructCtor h
  blkStructCtorK : S "blk.structCtor.k" = Blocks.blkStructCtorK h
  blkMinorBinders : S "blk.minorBinders" = Blocks.blkMinorBinders h
  blkProjLevels : S "blk.projLevels" = Blocks.blkProjLevels h
  blkProjLevelsK : S "blk.projLevels.k" = Blocks.blkProjLevelsK
  blkProjMotive : S "blk.projMotive" = Blocks.blkProjMotive h
  blkProjMotiveK : S "blk.projMotive.k" = Blocks.blkProjMotiveK h
  blkProjMotives : S "blk.projMotives" = Blocks.blkProjMotives h
  blkProjMinor : S "blk.projMinor" = Blocks.blkProjMinor h
  blkProjMinorK : S "blk.projMinor.k" = Blocks.blkProjMinorK h
  blkProjMinors : S "blk.projMinors" = Blocks.blkProjMinors h
  blkProjection : S "blk.projection" = Blocks.blkProjection h
  blkProjection1 : S "blk.projection.1" = Blocks.blkProjection1 h
  blkProjsUpTo : S "blk.projsUpTo" = Blocks.blkProjsUpTo h
  blkProjections : S "blk.projections" = Blocks.blkProjections h
  blkEtaRule : S "blk.etaRule" = Blocks.blkEtaRule h
  blkEtaRules : S "blk.etaRules" = Blocks.blkEtaRules h
  blkEtaRulesK : S "blk.etaRules.k" = Blocks.blkEtaRulesK h
  blkEtaRulesGo : S "blk.etaRules.go" = Blocks.blkEtaRulesGo h
  blkEtaRulesAt : S "blk.etaRules.at" = Blocks.blkEtaRulesAt h
  blkBlockEqns : S "blk.blockEqns" = Blocks.blkBlockEqns h
  blkIsRecB : S "blk.isRecB" = Blocks.blkIsRecB h
  blkIsReflexiveB : S "blk.isReflexiveB" = Blocks.blkIsReflexiveB h
  blkKTarget : S "blk.kTarget" = Blocks.blkKTarget h
  blkTypeInfo : S "blk.typeInfo" = Blocks.blkTypeInfo h
  blkTypeInfos : S "blk.typeInfos" = Blocks.blkTypeInfos h
  blkTypeInfosGo : S "blk.typeInfos.go" = Blocks.blkTypeInfosGo h
  blkCtorIdx : S "blk.ctorIdx" = Blocks.blkCtorIdx h
  blkCtorIdxK : S "blk.ctorIdx.k" = Blocks.blkCtorIdxK h
  blkCtorType : S "blk.ctorType" = Blocks.blkCtorType h
  blkCtorInfo : S "blk.ctorInfo" = Blocks.blkCtorInfo h
  blkRecRules : S "blk.recRules" = Blocks.blkRecRules h
  blkRecRulesGo : S "blk.recRules.go" = Blocks.blkRecRulesGo h
  blkRecRulesK : S "blk.recRules.k" = Blocks.blkRecRulesK h
  blkRecType : S "blk.recType" = Blocks.blkRecType h
  blkRecInfo : S "blk.recInfo" = Blocks.blkRecInfo h
  blkCtorInfos : S "blk.ctorInfos" = Blocks.blkCtorInfos h
  blkCtorInfosK : S "blk.ctorInfos.k" = Blocks.blkCtorInfosK h
  blkRecInfos : S "blk.recInfos" = Blocks.blkRecInfos h
  blkBlockInfos : S "blk.blockInfos" = Blocks.blkBlockInfos h

end Blocks

set_option hygiene false in
/-- Rewrite the heads of `Blocks` to their specifications, and unfold those. -/
macro "blocks_heads" : tactic => `(tactic| try simp only [
  Blocks.Heads.blkNparams (S := S) (h := h), Blocks.Heads.blkNtypes (S := S) (h := h),
  Blocks.Heads.blkNorig (S := S) (h := h), Blocks.Heads.blkTypeNames (S := S) (h := h),
  Blocks.Heads.blkCtors (S := S) (h := h), Blocks.Heads.blkNminors (S := S) (h := h),
  Blocks.Heads.blkResultLevel (S := S) (h := h), Blocks.Heads.blkTypeName (S := S) (h := h),
  Blocks.Heads.blkTypeNameK (S := S) (h := h), Blocks.Heads.blkContainerOf (S := S) (h := h),
  Blocks.Heads.blkContainerOfK (S := S) (h := h), Blocks.Heads.blkIndicesOf (S := S) (h := h),
  Blocks.Heads.blkIndicesOfK (S := S) (h := h), Blocks.Heads.blkLargeElim (S := S) (h := h),
  Blocks.Heads.blkRecUvars (S := S) (h := h), Blocks.Heads.blkRecUvarsK (S := S) (h := h),
  Blocks.Heads.blkBlockLevels (S := S) (h := h), Blocks.Heads.blkBlockLevelsK (S := S) (h := h),
  Blocks.Heads.blkToRec (S := S) (h := h), Blocks.Heads.blkToRecs (S := S) (h := h),
  Blocks.Heads.blkElimSort (S := S) (h := h), Blocks.Heads.blkElimSortK (S := S) (h := h),
  Blocks.Heads.blkRecNameOf (S := S) (h := h), Blocks.Heads.blkRecNameOfK (S := S) (h := h),
  Blocks.Heads.blkRecConst (S := S) (h := h), Blocks.Heads.blkTypeApp (S := S) (h := h),
  Blocks.Heads.blkTypeAppK (S := S) (h := h), Blocks.Heads.blkCtorApp (S := S) (h := h),
  Blocks.Heads.blkCtorAppK (S := S) (h := h), Blocks.Heads.blkMotiveType (S := S) (h := h),
  Blocks.Heads.blkMotiveTypes (S := S) (h := h), Blocks.Heads.blkMotives (S := S) (h := h),
  Blocks.Heads.blkIhType (S := S) (h := h), Blocks.Heads.blkIhTypes (S := S) (h := h),
  Blocks.Heads.blkMinorType (S := S) (h := h), Blocks.Heads.blkMinorTypes (S := S) (h := h),
  Blocks.Heads.blkMinors (S := S) (h := h), Blocks.Heads.blkRuleBinders (S := S) (h := h),
  Blocks.Heads.blkRecHead (S := S) (h := h), Blocks.Heads.blkIhValue (S := S) (h := h),
  Blocks.Heads.blkIhValues (S := S) (h := h), Blocks.Heads.blkRuleCtorApp (S := S) (h := h),
  Blocks.Heads.blkRuleRet (S := S) (h := h), Blocks.Heads.blkIotaRule (S := S) (h := h),
  Blocks.Heads.blkIotaRules (S := S) (h := h), Blocks.Heads.blkIotaRulesGo (S := S) (h := h),
  Blocks.Heads.blkIsRec (S := S) (h := h), Blocks.Heads.blkStructLike (S := S) (h := h),
  Blocks.Heads.blkStructLike1 (S := S) (h := h), Blocks.Heads.blkStructLike2 (S := S) (h := h),
  Blocks.Heads.blkStructCtor (S := S) (h := h), Blocks.Heads.blkStructCtorK (S := S) (h := h),
  Blocks.Heads.blkMinorBinders (S := S) (h := h), Blocks.Heads.blkProjLevels (S := S) (h := h),
  Blocks.Heads.blkProjLevelsK (S := S) (h := h), Blocks.Heads.blkProjMotive (S := S) (h := h),
  Blocks.Heads.blkProjMotiveK (S := S) (h := h), Blocks.Heads.blkProjMotives (S := S) (h := h),
  Blocks.Heads.blkProjMinor (S := S) (h := h), Blocks.Heads.blkProjMinorK (S := S) (h := h),
  Blocks.Heads.blkProjMinors (S := S) (h := h), Blocks.Heads.blkProjection (S := S) (h := h),
  Blocks.Heads.blkProjection1 (S := S) (h := h), Blocks.Heads.blkProjsUpTo (S := S) (h := h),
  Blocks.Heads.blkProjections (S := S) (h := h), Blocks.Heads.blkEtaRule (S := S) (h := h),
  Blocks.Heads.blkEtaRules (S := S) (h := h), Blocks.Heads.blkEtaRulesK (S := S) (h := h),
  Blocks.Heads.blkEtaRulesGo (S := S) (h := h), Blocks.Heads.blkEtaRulesAt (S := S) (h := h),
  Blocks.Heads.blkBlockEqns (S := S) (h := h), Blocks.Heads.blkIsRecB (S := S) (h := h),
  Blocks.Heads.blkIsReflexiveB (S := S) (h := h), Blocks.Heads.blkKTarget (S := S) (h := h),
  Blocks.Heads.blkTypeInfo (S := S) (h := h), Blocks.Heads.blkTypeInfos (S := S) (h := h),
  Blocks.Heads.blkTypeInfosGo (S := S) (h := h), Blocks.Heads.blkCtorIdx (S := S) (h := h),
  Blocks.Heads.blkCtorIdxK (S := S) (h := h), Blocks.Heads.blkCtorType (S := S) (h := h),
  Blocks.Heads.blkCtorInfo (S := S) (h := h), Blocks.Heads.blkRecRules (S := S) (h := h),
  Blocks.Heads.blkRecRulesGo (S := S) (h := h), Blocks.Heads.blkRecRulesK (S := S) (h := h),
  Blocks.Heads.blkRecType (S := S) (h := h), Blocks.Heads.blkRecInfo (S := S) (h := h),
  Blocks.Heads.blkCtorInfos (S := S) (h := h), Blocks.Heads.blkCtorInfosK (S := S) (h := h),
  Blocks.Heads.blkRecInfos (S := S) (h := h), Blocks.Heads.blkBlockInfos (S := S) (h := h),
  Blocks.blkNparams, Blocks.blkNtypes, Blocks.blkNorig, Blocks.blkTypeNames, Blocks.blkCtors,
  Blocks.blkNminors, Blocks.blkResultLevel, Blocks.blkTypeName, Blocks.blkTypeNameK,
  Blocks.blkContainerOf, Blocks.blkContainerOfK, Blocks.blkIndicesOf, Blocks.blkIndicesOfK,
  Blocks.blkLargeElim, Blocks.blkRecUvars, Blocks.blkRecUvarsK, Blocks.blkBlockLevels,
  Blocks.blkBlockLevelsK, Blocks.blkToRec, Blocks.blkToRecs, Blocks.blkElimSort,
  Blocks.blkElimSortK, Blocks.blkRecNameOf, Blocks.blkRecNameOfK, Blocks.blkRecConst,
  Blocks.blkTypeApp, Blocks.blkTypeAppK, Blocks.blkCtorApp, Blocks.blkCtorAppK,
  Blocks.blkMotiveType, Blocks.blkMotiveTypes, Blocks.blkMotives, Blocks.blkIhType,
  Blocks.blkIhTypes, Blocks.blkMinorType, Blocks.blkMinorTypes, Blocks.blkMinors,
  Blocks.blkRuleBinders, Blocks.blkRecHead, Blocks.blkIhValue, Blocks.blkIhValues,
  Blocks.blkRuleCtorApp, Blocks.blkRuleRet, Blocks.blkIotaRule, Blocks.blkIotaRules,
  Blocks.blkIotaRulesGo, Blocks.blkIsRec, Blocks.blkStructLike, Blocks.blkStructLike1,
  Blocks.blkStructLike2, Blocks.blkStructCtor, Blocks.blkStructCtorK, Blocks.blkMinorBinders,
  Blocks.blkProjLevels, Blocks.blkProjLevelsK, Blocks.blkProjMotive, Blocks.blkProjMotiveK,
  Blocks.blkProjMotives, Blocks.blkProjMinor, Blocks.blkProjMinorK, Blocks.blkProjMinors,
  Blocks.blkProjection, Blocks.blkProjection1, Blocks.blkProjsUpTo, Blocks.blkProjections,
  Blocks.blkEtaRule, Blocks.blkEtaRules, Blocks.blkEtaRulesK, Blocks.blkEtaRulesGo,
  Blocks.blkEtaRulesAt, Blocks.blkBlockEqns, Blocks.blkIsRecB, Blocks.blkIsReflexiveB,
  Blocks.blkKTarget, Blocks.blkTypeInfo, Blocks.blkTypeInfos, Blocks.blkTypeInfosGo,
  Blocks.blkCtorIdx, Blocks.blkCtorIdxK, Blocks.blkCtorType, Blocks.blkCtorInfo,
  Blocks.blkRecRules, Blocks.blkRecRulesGo, Blocks.blkRecRulesK, Blocks.blkRecType,
  Blocks.blkRecInfo, Blocks.blkCtorInfos, Blocks.blkCtorInfosK, Blocks.blkRecInfos,
  Blocks.blkBlockInfos] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host}

theorem «BLK-NPARAMS» [Term.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-NPARAMS") := by
  row_intro; term_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.nparams]

theorem «BLK-NTYPES» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-NTYPES") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.ntypes]

theorem «BLK-NORIG» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-NORIG") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.norig]

theorem «BLK-TYPENAMES» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPENAMES") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.typeNames, InductDecl.norig]

theorem «BLK-CTORS» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORS") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.ctors_eq]

theorem «BLK-NMINORS» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-NMINORS") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.nminors]

theorem «BLK-RESULTLEVEL-NIL» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RESULTLEVEL-NIL") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.resultLevel]

theorem «BLK-RESULTLEVEL-CONS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RESULTLEVEL-CONS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.resultLevel]

theorem «BLK-TYPENAME» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPENAME") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.typeName]

theorem «BLK-TYPENAME-K-NONE» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPENAME-K-NONE") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Host.name_nil]

theorem «BLK-TYPENAME-K-SOME» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPENAME-K-SOME") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Host.name_nil]

theorem «BLK-CONTAINEROF» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CONTAINEROF") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.containerOf]

theorem «BLK-CONTAINEROF-K-NONE» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CONTAINEROF-K-NONE") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-CONTAINEROF-K-SOME» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CONTAINEROF-K-SOME") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-INDICESOF» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-INDICESOF") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.indicesOf_eq]

theorem «BLK-INDICESOF-K-NONE» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-INDICESOF-K-NONE") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.indicesAt]

theorem «BLK-INDICESOF-K-SOME» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-INDICESOF-K-SOME") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.indicesAt]

theorem «BLK-LARGEELIM» [Prim.Heads S] [Level.Heads S] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-LARGEELIM") := by
  row_intro; prim_heads; level_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.largeElim_eq]

theorem «BLK-RECUVARS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECUVARS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.recUvars]

theorem «BLK-RECUVARS-K-T» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECUVARS-K-T") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-RECUVARS-K-F» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECUVARS-K-F") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-BLOCKLEVELS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-BLOCKLEVELS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.blockLevels_eq]

theorem «BLK-BLOCKLEVELS-K-T» [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-BLOCKLEVELS-K-T") := by
  row_intro; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.params_eq]

theorem «BLK-BLOCKLEVELS-K-F» [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-BLOCKLEVELS-K-F") := by
  row_intro; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.params_eq]

theorem «BLK-TOREC» [Term.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TOREC") := by
  row_intro; term_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.toRec]

theorem «BLK-TORECS» [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TORECS") := by
  row_intro; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.toRec_eq]

theorem «BLK-ELIMSORT» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ELIMSORT") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.elimSort]

theorem «BLK-ELIMSORT-K-T» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ELIMSORT-K-T") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-ELIMSORT-K-F» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ELIMSORT-K-F") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-RECNAMEOF» [Data.Heads S] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECNAMEOF") := by
  row_intro; data_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-RECNAMEOF-K-T» [Blocks.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "BLK-RECNAMEOF-K-T") := by
  row_intro; blocks_heads; host_rels
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.recNameOf]

theorem «BLK-RECNAMEOF-K-F» [Data.Heads S] [Blocks.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "BLK-RECNAMEOF-K-F") := by
  row_intro; data_heads; blocks_heads; host_rels
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.recNameOf]

theorem «BLK-RECCONST» [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECCONST") := by
  row_intro; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.recConst, Blocks.params_eq]

theorem «BLK-TYPEAPP» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPEAPP") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.typeApp_eq]

theorem «BLK-TYPEAPP-K-SOME» [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPEAPP-K-SOME") := by
  row_intro; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.typeAppAt, Blocks.params_eq]

theorem «BLK-TYPEAPP-K-NONE» [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPEAPP-K-NONE") := by
  row_intro; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.typeAppAt, Blocks.params_eq]

theorem «BLK-CTORAPP» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORAPP") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.ctorApp_eq]

theorem «BLK-CTORAPP-K-SOME» [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORAPP-K-SOME") := by
  row_intro; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.ctorAppAt, Blocks.params_eq]

theorem «BLK-CTORAPP-K-NONE» [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORAPP-K-NONE") := by
  row_intro; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.ctorAppAt, Blocks.params_eq]

theorem «BLK-MOTIVETYPE» [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-MOTIVETYPE") := by
  row_intro; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.motiveType]

theorem «BLK-MOTIVETYPES-Z» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-MOTIVETYPES-Z") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-MOTIVETYPES-S» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-MOTIVETYPES-S") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-MOTIVES» [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-MOTIVES") := by
  row_intro; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.motives, List.range_eq_range']

theorem «BLK-IHTYPE»
    [Prim.Heads S] [Data.Heads S] [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IHTYPE") := by
  row_intro; prim_heads; data_heads; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.ihType_eq]

theorem «BLK-IHTYPES-NIL» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IHTYPES-NIL") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-IHTYPES-CONS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IHTYPES-CONS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-MINORTYPE»
    [Prim.Heads S] [Data.Heads S] [Term.Heads S h] [Tel.Heads S h] [BlockData.Heads S h]
    [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-MINORTYPE") := by
  row_intro; prim_heads; data_heads; term_heads; tel_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.minorType_eq]

theorem «BLK-MINORTYPES-NIL» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-MINORTYPES-NIL") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-MINORTYPES-CONS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-MINORTYPES-CONS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-MINORS» [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-MINORS") := by
  row_intro; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.minors_eq]

theorem «BLK-RULEBINDERS»
    [Prim.Heads S] [Term.Heads S h] [Tel.Heads S h] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RULEBINDERS") := by
  row_intro; prim_heads; term_heads; tel_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.ruleBinders]

theorem «BLK-RECHEAD» [Prim.Heads S] [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECHEAD") := by
  row_intro; prim_heads; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.recHead]

theorem «BLK-IHVALUE»
    [Prim.Heads S] [Data.Heads S] [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IHVALUE") := by
  row_intro; prim_heads; data_heads; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.ihValue_eq]

theorem «BLK-IHVALUES-NIL» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IHVALUES-NIL") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-IHVALUES-CONS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IHVALUES-CONS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-RULECTORAPP» [Prim.Heads S] [Tel.Heads S h] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RULECTORAPP") := by
  row_intro; prim_heads; tel_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.ruleCtorApp]

theorem «BLK-RULERET» [Prim.Heads S] [Tel.Heads S h] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RULERET") := by
  row_intro; prim_heads; tel_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.ruleRet]

theorem «BLK-IOTARULE»
    [Prim.Heads S] [Data.Heads S] [Term.Heads S h] [Tel.Heads S h] [BlockData.Heads S h]
    [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IOTARULE") := by
  row_intro; prim_heads; data_heads; term_heads; tel_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.iotaRule_eq]

theorem «BLK-IOTARULES» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IOTARULES") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.iotaRules_eq]

theorem «BLK-IOTARULES-GO-NIL» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IOTARULES-GO-NIL") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-IOTARULES-GO-CONS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-IOTARULES-GO-CONS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-ISREC» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ISREC") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.isRec_eq]

theorem «BLK-STRUCTLIKE» [Data.Heads S] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-STRUCTLIKE") := by
  row_intro; data_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-STRUCTLIKE-1-F» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-STRUCTLIKE-1-F") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.structLike_eq]

theorem «BLK-STRUCTLIKE-1-T» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-STRUCTLIKE-1-T") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.structLike_eq]

theorem «BLK-STRUCTLIKE-2-NONE» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-STRUCTLIKE-2-NONE") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.structLikeAt]

theorem «BLK-STRUCTLIKE-2-NOIX» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-STRUCTLIKE-2-NOIX") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.structLikeAt]

theorem «BLK-STRUCTLIKE-2-IX» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-STRUCTLIKE-2-IX") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.structLikeAt]

theorem «BLK-STRUCTCTOR» [Prim.Heads S] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-STRUCTCTOR") := by
  row_intro; prim_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.noRecFields]

theorem «BLK-STRUCTCTOR-K-T» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-STRUCTCTOR-K-T") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.structCtor_eq]

theorem «BLK-STRUCTCTOR-K-F» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-STRUCTCTOR-K-F") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.structCtor_eq]

theorem «BLK-MINORBINDERS»
    [Term.Heads S h] [Tel.Heads S h] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-MINORBINDERS") := by
  row_intro; term_heads; tel_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.minorBinders, BlockData.recFields_eq]

theorem «BLK-PROJLEVELS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJLEVELS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.projLevels]

theorem «BLK-PROJLEVELS-K-T» [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJLEVELS-K-T") := by
  row_intro; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.params_eq]

theorem «BLK-PROJLEVELS-K-F» [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJLEVELS-K-F") := by
  row_intro; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.params_eq]

theorem «BLK-PROJMOTIVE» [Prim.Heads S] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMOTIVE") := by
  row_intro; prim_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-PROJMOTIVE-K-T» [Term.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMOTIVE-K-T") := by
  row_intro; term_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.projMotive, Blocks.add_two]

theorem «BLK-PROJMOTIVE-K-F» [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMOTIVE-K-F") := by
  row_intro; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.projMotive, Blocks.add_two]

theorem «BLK-PROJMOTIVES-Z» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMOTIVES-Z") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-PROJMOTIVES-S» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMOTIVES-S") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-PROJMINOR» [Prim.Heads S] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMINOR") := by
  row_intro; prim_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.projMinor]

theorem «BLK-PROJMINOR-K-T» [Data.Heads S] [Term.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMINOR-K-T") := by
  row_intro; data_heads; term_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-PROJMINOR-K-F» [Term.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMINOR-K-F") := by
  row_intro; term_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-PROJMINORS-NIL» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMINORS-NIL") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-PROJMINORS-CONS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJMINORS-CONS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-PROJECTION» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJECTION") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.projection_eq]

theorem «BLK-PROJECTION-1» [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "BLK-PROJECTION-1") := by
  row_intro; term_heads; tel_heads; blocks_heads; host_rels
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.projectionAt, List.range_eq_range']

theorem «BLK-PROJSUPTO-Z» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJSUPTO-Z") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.projectionsUpTo]

theorem «BLK-PROJSUPTO-S» [Term.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJSUPTO-S") := by
  row_intro; term_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.projectionsUpTo]

theorem «BLK-PROJECTIONS» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-PROJECTIONS") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.projections]

theorem «BLK-ETARULE» [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ETARULE") := by
  row_intro; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.etaRule]

theorem «BLK-ETARULES» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ETARULES") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.etaRules_eq]

theorem «BLK-ETARULES-K-F» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ETARULES-K-F") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-ETARULES-K-T» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ETARULES-K-T") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-ETARULES-GO-Z» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ETARULES-GO-Z") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.etaGo]

theorem «BLK-ETARULES-GO-S» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ETARULES-GO-S") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.etaGo]

theorem «BLK-ETARULES-AT-NONE» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ETARULES-AT-NONE") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.etaAt]

theorem «BLK-ETARULES-AT-SOME» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ETARULES-AT-SOME") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.etaAt]

theorem «BLK-BLOCKEQNS» [Consts.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-BLOCKEQNS") := by
  row_intro; consts_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Block.blockEqns]

theorem «BLK-ISRECB» [Prim.Heads S] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ISRECB") := by
  row_intro; prim_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Block.isRecB, Blocks.any_not]

theorem «BLK-ISREFLEXIVEB» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-ISREFLEXIVEB") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Block.isReflexiveB]

theorem «BLK-KTARGET» [Prim.Heads S] [Level.Heads S] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-KTARGET") := by
  row_intro; prim_heads; level_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.kTarget_eq]

theorem «BLK-TYPEINFO» [Data.Heads S] [Term.Heads S h] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPEINFO") := by
  row_intro; data_heads; term_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Block.typeInfo]

theorem «BLK-TYPEINFOS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPEINFOS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Block.typeInfos]

theorem «BLK-TYPEINFOS-GO-Z» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPEINFOS-GO-Z") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-TYPEINFOS-GO-NIL» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPEINFOS-GO-NIL") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-TYPEINFOS-GO-CONS» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-TYPEINFOS-GO-CONS") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-CTORIDX» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORIDX") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Block.ctorIdx]

theorem «BLK-CTORIDX-K-NONE» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORIDX-K-NONE") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-CTORIDX-K-SOME» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORIDX-K-SOME") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-CTORTYPE» [Term.Heads S h] [Tel.Heads S h] [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORTYPE") := by
  row_intro; term_heads; tel_heads; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, InductDecl.ctorType, Blocks.params_eq]

theorem «BLK-CTORINFO» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORINFO") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Block.ctorInfo]

theorem «BLK-RECRULES» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECRULES") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.recRules_eq]

theorem «BLK-RECRULES-GO-NIL» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECRULES-GO-NIL") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.recRulesGo]

theorem «BLK-RECRULES-GO-CONS» [Prim.Heads S] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECRULES-GO-CONS") := by
  row_intro; prim_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.recRulesGo]

theorem «BLK-RECRULES-K-T» [BlockData.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECRULES-K-T") := by
  row_intro; blockdata_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.recRulesAt, Blocks.eqn_mk_eq]

theorem «BLK-RECRULES-K-F» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECRULES-K-F") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.recRulesAt, Blocks.eqn_mk_eq]

theorem «BLK-RECTYPE»
    [Prim.Heads S] [Data.Heads S] [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECTYPE") := by
  row_intro; prim_heads; data_heads; term_heads; tel_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.recType_eq]

theorem «BLK-RECINFO» [Term.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECINFO") := by
  row_intro; term_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Block.recInfo]

theorem «BLK-CTORINFOS-NIL» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORINFOS-NIL") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.ctorInfosGo]

theorem «BLK-CTORINFOS-CONS» [Data.Heads S] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORINFOS-CONS") := by
  row_intro; data_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Blocks.ctorInfosGo]

theorem «BLK-CTORINFOS-K-T» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORINFOS-K-T") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-CTORINFOS-K-F» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-CTORINFOS-K-F") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-RECINFOS-Z» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECINFOS-Z") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-RECINFOS-S» [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-RECINFOS-S") := by
  row_intro; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB]

theorem «BLK-BLOCKINFOS» [Consts.Heads S h] [Blocks.Heads S h] :
    ValSoundW S H (kernel_row% "BLK-BLOCKINFOS") := by
  row_intro; consts_heads; blocks_heads
  kclose [List.range'_succ, List.take_succ_cons, Function.comp_def, Bool.or_assoc, Bool.and_assoc,
    Bool.cond_decide, Read.name_eqB, Block.blockInfos, Block.typeInfos, Blocks.ctorInfosGo_eq,
    List.range_eq_range']

end Rows

end Mettapedia.Languages.Lean.KernelModule
