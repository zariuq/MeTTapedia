module

public import Mettapedia.Languages.Lean.KernelModule.Infer

/-!
# The claims of a block's check

The judgments a block's check rests on (`Block.blockClaims`) and the check itself (`checkB`): the
claims of telescopes, of arguments typed against a telescope, of fields, type formers and
constructors, joined as the specification joins answers (`Res.zipWith`), and each claim checked
(`checkClaim`). The sort oracle the claims are computed with is read as the function it stands for
(`Read.sortOracle`).

Where the specification decides a condition (a field's level, a type former's level and container,
a constructor's indices and container, the block's counts), the module computes the condition as a
value and goes on in a head of its own. That head's specification is the specification's
definition given the value (`fieldClaimsK`, `typeClaimsK`, `ctorClaimsK`, `blockClaimsK`,
`checkBK`), and a lemma states the definition at the value the module computes (`fieldClaims_eq`,
`typeClaims_eq`, `ctorClaims_eq`, `blockClaims_eq`, `checkB_eq`).

To tell a refused block from one whose check ran out of fuel, the module also asks whether the
search of some claim ended with the fuel, as the diagnosis of a declaration does (`anyClaimOut`).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Claims

/-- The claims of a non-recursive field, given whether its type mentions the block's type
formers. -/
def fieldNonrec (decl : InductDecl) (Γ : List Expr) (dom type : Expr) (level : VLevel) :
    Bool → Res (List Block.Claim)
  | false => .ok [(decl.uvars, Γ, type, dom, .sort level), (decl.uvars, Γ, type, type, .sort level)]
  | true => .no

/-- The claims of a recursive field, given whether its type former is one of the block's and its
binders and indices do not mention the block's type formers. -/
def fieldRec (so : Block.SortOracle) (decl : InductDecl) (Γ : List Expr) (dom type : Expr)
    (level : VLevel) (xs : List Expr) (j : ℕ) (is : List Expr) : Bool → Res (List Block.Claim)
  | true =>
    (Res.zipWith (· ++ ·) (Block.telClaims so decl.uvars Γ xs)
      (Block.argsClaims decl.uvars (xs.reverse ++ Γ) is
        (Expr.liftTel (Γ.length - decl.nparams + xs.length) 0 (decl.indicesOf j)))).map fun cs =>
      (decl.uvars, Γ, type, dom, .sort level) ::
        (decl.uvars, Γ, type,
          Expr.forallTel xs (decl.typeApp j (Γ.length - decl.nparams + xs.length) is),
          .sort level) :: cs
  | false => .no

/-- The claims of a field, given whether its level is in scope and below the block's. -/
def fieldClaimsK (so : Block.SortOracle) (decl : InductDecl) (Γ : List Expr) (dom type : Expr)
    (level : VLevel) : Bool → FieldKind → Res (List Block.Claim)
  | false, _ => .no
  | true, .nonrecursive => fieldNonrec decl Γ dom type level (Expr.mentions decl.typeNames type)
  | true, .recursive xs j is =>
    fieldRec so decl Γ dom type level xs j is
      (decide (j < decl.ntypes) && !xs.any (·.mentions decl.typeNames) &&
        !is.any (·.mentions decl.typeNames))

/-- The claims of a declared type former, given whether its level is in scope and the block's and
it stands for no type former of an earlier block. -/
def typeClaimsK (so : Block.SortOracle) (decl : InductDecl) (type : Expr) (indices : List Expr)
    (level : VLevel) : Bool → Res (List Block.Claim)
  | true =>
    Res.zipWith
      (fun v cs =>
        (decl.uvars, [], type, Expr.forallTel (decl.params ++ indices) (.sort level), .sort v) ::
          cs)
      (so decl.uvars [] type) (Block.telClaims so decl.uvars decl.params.reverse indices)
  | false => .no

/-- The claims of a constructor of the `d`-th type former, given whether its indices do not
mention the block's type formers and the type former stands for none of an earlier block. -/
def ctorClaimsK (so : Block.SortOracle) (decl : InductDecl) (d : ℕ) (c : Constructor) :
    Bool → Res (List Block.Claim)
  | true =>
    Res.zipWith (· ++ ·) (Block.fieldsClaims so decl decl.params.reverse c.fields) <|
      Res.zipWith (· ++ ·)
        (Block.argsClaims decl.uvars ((c.fields.map (·.type)).reverse ++ decl.params.reverse)
          c.ret (Expr.liftTel c.fields.length 0 (decl.indicesOf d))) <|
        Res.zipWith (· ++ ·) (Block.telDefEqClaims so decl.uvars [] c.params decl.params) <|
          (so decl.uvars [] (decl.ctorType d c)).map fun u =>
            [(decl.uvars, [], decl.ctorType d c, decl.ctorType d c, .sort u)]
  | false => .no

/-- The claims of a block's check, given whether it declares a type former and its declared type
formers are all of them. -/
def blockClaimsK (soE soT : Block.SortOracle) (decl : InductDecl) :
    Bool → Res (List Block.Claim × List Block.Claim)
  | true =>
    Res.zipWith Prod.mk
      (Res.zipWith (· ++ ·) (Block.telClaims soE decl.uvars [] decl.params)
        (Block.allClaims (Block.typeClaims soE decl) decl.types))
      (Block.allClaims (fun dc : ℕ × Constructor => Block.ctorClaims soT decl dc.1 dc.2)
        decl.ctors)
  | false => .no

/-- Every claim of the list checked. -/
def allChecked (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : ℕ) : List Block.Claim → Bool
  | [] => true
  | c :: cs => checkClaim ext pg E eqL safety fuel c && allChecked ext pg E eqL safety fuel cs

/-- A block's check, given its claims. -/
def checkBK (ext : Bool) (pg : ProjGuardPolicy) (E ET : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : ℕ) : Res (List Block.Claim × List Block.Claim) → Bool
  | .ok (cs, csT) =>
    allChecked ext pg E eqL safety fuel cs && allChecked ext pg ET eqL safety fuel csT
  | .no => false
  | .out => false

def clsAppend (h : Host) : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.claims h a = some A → Read.claims h b = some B → Read.claims h w = some (A ++ B)
  | _, _ => False

def clrAppend (h : Host) : HeadSpec
  | [r1, r2], w =>
    ∀ R1 R2, Read.res (Read.claims h) r1 = some R1 → Read.res (Read.claims h) r2 = some R2 →
      Read.res (Read.claims h) w = some (Res.zipWith (· ++ ·) R1 R2)
  | _, _ => False

def clrPair (h : Host) : HeadSpec
  | [r1, r2], w =>
    ∀ R1 R2, Read.res (Read.claims h) r1 = some R1 → Read.res (Read.claims h) r2 = some R2 →
      Read.res (Read.claimPair h) w = some (Res.zipWith Prod.mk R1 R2)
  | _, _ => False

/-- A claim `G ⊢ A ≡ B : Sort l` at the level an oracle answers, before claims. -/
def clrConsSort (h : Host) : HeadSpec
  | [r1, u, g, a, b, r2], w =>
    ∀ R1 U G A B R2, Read.res Read.level r1 = some R1 → Read.nat u = some U →
      Read.exprs h g = some G → Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.claims h) r2 = some R2 →
      Read.res (Read.claims h) w =
        some (Res.zipWith (fun l cs => (U, G, A, B, .sort l) :: cs) R1 R2)
  | _, _ => False

def blkTelClaims (h : Host) : HeadSpec
  | [so, u, g, ds], w =>
    ∀ SO U G Ds, Read.sortOracle h so = some SO → Read.nat u = some U → Read.exprs h g = some G →
      Read.exprs h ds = some Ds → Read.res (Read.claims h) w = some (Block.telClaims SO U G Ds)
  | _, _ => False

def blkTelDefEqClaims (h : Host) : HeadSpec
  | [so, u, g, ds, ds2], w =>
    ∀ SO U G Ds Ds2, Read.sortOracle h so = some SO → Read.nat u = some U →
      Read.exprs h g = some G → Read.exprs h ds = some Ds → Read.exprs h ds2 = some Ds2 →
      Read.res (Read.claims h) w = some (Block.telDefEqClaims SO U G Ds Ds2)
  | _, _ => False

def blkArgsClaims (h : Host) : HeadSpec
  | [u, g, xs, ds], w =>
    ∀ U G Xs Ds, Read.nat u = some U → Read.exprs h g = some G → Read.exprs h xs = some Xs →
      Read.exprs h ds = some Ds → Read.res (Read.claims h) w = some (Block.argsClaims U G Xs Ds)
  | _, _ => False

def blkFieldClaims (h : Host) : HeadSpec
  | [so, bk, g, fd], w =>
    ∀ SO D G Fd, Read.sortOracle h so = some SO → Read.inductDecl h bk = some D →
      Read.exprs h g = some G → Read.field h fd = some Fd →
      Read.res (Read.claims h) w = some (Block.fieldClaims SO D G Fd)
  | _, _ => False

def blkFieldClaimsK (h : Host) : HeadSpec
  | [c, so, bk, g, dom, t, l, fk], w =>
    ∀ C SO D G Dm T L FK, Read.bool c = some C → Read.sortOracle h so = some SO →
      Read.inductDecl h bk = some D → Read.exprs h g = some G → Read.expr h dom = some Dm →
      Read.expr h t = some T → Read.level l = some L → Read.fieldKind h fk = some FK →
      Read.res (Read.claims h) w = some (fieldClaimsK SO D G Dm T L C FK)
  | _, _ => False

def blkFieldClaimsNonrec (h : Host) : HeadSpec
  | [m, bk, g, dom, t, l], w =>
    ∀ M D G Dm T L, Read.bool m = some M → Read.inductDecl h bk = some D → Read.exprs h g = some G →
      Read.expr h dom = some Dm → Read.expr h t = some T → Read.level l = some L →
      Read.res (Read.claims h) w = some (fieldNonrec D G Dm T L M)
  | _, _ => False

def blkFieldClaimsRec (h : Host) : HeadSpec
  | [c, so, bk, g, dom, t, l, xs, j, ix], w =>
    ∀ C SO D G Dm T L Xs J Ix, Read.bool c = some C → Read.sortOracle h so = some SO →
      Read.inductDecl h bk = some D → Read.exprs h g = some G → Read.expr h dom = some Dm →
      Read.expr h t = some T → Read.level l = some L → Read.exprs h xs = some Xs →
      Read.nat j = some J → Read.exprs h ix = some Ix →
      Read.res (Read.claims h) w = some (fieldRec SO D G Dm T L Xs J Ix C)
  | _, _ => False

def blkFieldsClaims (h : Host) : HeadSpec
  | [so, bk, g, fs], w =>
    ∀ SO D G Fs, Read.sortOracle h so = some SO → Read.inductDecl h bk = some D →
      Read.exprs h g = some G → Read.fields h fs = some Fs →
      Read.res (Read.claims h) w = some (Block.fieldsClaims SO D G Fs)
  | _, _ => False

def blkTypeClaims (h : Host) : HeadSpec
  | [so, bk, t], w =>
    ∀ SO D T, Read.sortOracle h so = some SO → Read.inductDecl h bk = some D →
      Read.itype h t = some T → Read.res (Read.claims h) w = some (Block.typeClaims SO D T)
  | _, _ => False

def blkTypeClaimsK (h : Host) : HeadSpec
  | [c, so, bk, ty, ix, l], w =>
    ∀ C SO D Ty Ix L, Read.bool c = some C → Read.sortOracle h so = some SO →
      Read.inductDecl h bk = some D → Read.expr h ty = some Ty → Read.exprs h ix = some Ix →
      Read.level l = some L → Read.res (Read.claims h) w = some (typeClaimsK SO D Ty Ix L C)
  | _, _ => False

def blkCtorClaims (h : Host) : HeadSpec
  | [so, bk, d, c], w =>
    ∀ SO D Dn C, Read.sortOracle h so = some SO → Read.inductDecl h bk = some D →
      Read.nat d = some Dn → Read.ctor h c = some C →
      Read.res (Read.claims h) w = some (Block.ctorClaims SO D Dn C)
  | _, _ => False

def blkCtorClaimsK (h : Host) : HeadSpec
  | [b, so, bk, d, c], w =>
    ∀ B SO D Dn C, Read.bool b = some B → Read.sortOracle h so = some SO →
      Read.inductDecl h bk = some D → Read.nat d = some Dn → Read.ctor h c = some C →
      Read.res (Read.claims h) w = some (ctorClaimsK SO D Dn C B)
  | _, _ => False

def blkAllTypeClaims (h : Host) : HeadSpec
  | [so, bk, ts], w =>
    ∀ SO D Ts, Read.sortOracle h so = some SO → Read.inductDecl h bk = some D →
      Read.itypes h ts = some Ts →
      Read.res (Read.claims h) w = some (Block.allClaims (Block.typeClaims SO D) Ts)
  | _, _ => False

def blkAllCtorClaims (h : Host) : HeadSpec
  | [so, bk, cs], w =>
    ∀ SO D Cs, Read.sortOracle h so = some SO → Read.inductDecl h bk = some D →
      Read.dctors h cs = some Cs →
      Read.res (Read.claims h) w =
        some (Block.allClaims (fun dc : ℕ × Constructor => Block.ctorClaims SO D dc.1 dc.2) Cs)
  | _, _ => False

def blkBlockClaims (h : Host) : HeadSpec
  | [se, st, bk], w =>
    ∀ SE ST D, Read.sortOracle h se = some SE → Read.sortOracle h st = some ST →
      Read.inductDecl h bk = some D →
      Read.res (Read.claimPair h) w = some (Block.blockClaims SE ST D)
  | _, _ => False

def blkBlockClaimsK (h : Host) : HeadSpec
  | [c, se, st, bk], w =>
    ∀ C SE ST D, Read.bool c = some C → Read.sortOracle h se = some SE →
      Read.sortOracle h st = some ST → Read.inductDecl h bk = some D →
      Read.res (Read.claimPair h) w = some (blockClaimsK SE ST D C)
  | _, _ => False

/-- Whether a search ended with the fuel, at every reading of results. -/
def resIsOut : HeadSpec
  | [r], w =>
    ∀ (α : Type) (rd : KVal → Option α) R, Read.res rd r = some R → Read.bool w = some R.isOut
  | _, _ => False

def clsAllCheck (h : Host) : HeadSpec
  | [x, pg, e, eqs, s, f, cs], w =>
    ∀ Ext PG En EqL Sf Fu Cs, Read.bool x = some Ext → Read.pg pg = some PG →
      Read.env h e = some En → Read.eqns h eqs = some EqL → Read.safety s = some Sf →
      Read.num f = some Fu → Read.claims h cs = some Cs →
      Read.bool w = some (allChecked Ext PG En EqL Sf Fu Cs)
  | _, _ => False

def clsAllCheckK (h : Host) : HeadSpec
  | [c, x, pg, e, eqs, s, f, cs], w =>
    ∀ C Ext PG En EqL Sf Fu Cs, Read.bool c = some C → Read.bool x = some Ext →
      Read.pg pg = some PG → Read.env h e = some En → Read.eqns h eqs = some EqL →
      Read.safety s = some Sf → Read.num f = some Fu → Read.claims h cs = some Cs →
      Read.bool w = some (C && allChecked Ext PG En EqL Sf Fu Cs)
  | _, _ => False

def clsAnyOut (h : Host) : HeadSpec
  | [x, pg, e, eqs, s, f, cs], w =>
    ∀ Ext PG En EqL Sf Fu Cs, Read.bool x = some Ext → Read.pg pg = some PG →
      Read.env h e = some En → Read.eqns h eqs = some EqL → Read.safety s = some Sf →
      Read.num f = some Fu → Read.claims h cs = some Cs →
      Read.bool w = some (anyClaimOut Ext PG En EqL Sf Fu Cs)
  | _, _ => False

def clsAnyOutK (h : Host) : HeadSpec
  | [c, x, pg, e, eqs, s, f, cs], w =>
    ∀ C Ext PG En EqL Sf Fu Cs, Read.bool c = some C → Read.bool x = some Ext →
      Read.pg pg = some PG → Read.env h e = some En → Read.eqns h eqs = some EqL →
      Read.safety s = some Sf → Read.num f = some Fu → Read.claims h cs = some Cs →
      Read.bool w = some (C || anyClaimOut Ext PG En EqL Sf Fu Cs)
  | _, _ => False

def chkCheckB (h : Host) : HeadSpec
  | [x, pg, e, et, eqs, s, f, bk], w =>
    ∀ Ext PG En Et EqL Sf Fu D, Read.bool x = some Ext → Read.pg pg = some PG →
      Read.env h e = some En → Read.env h et = some Et → Read.eqns h eqs = some EqL →
      Read.safety s = some Sf → Read.num f = some Fu → Read.inductDecl h bk = some D →
      Read.bool w = some (checkB Ext PG En Et EqL Sf Fu D)
  | _, _ => False

def chkCheckBK (h : Host) : HeadSpec
  | [r, x, pg, e, et, eqs, s, f], w =>
    ∀ R Ext PG En Et EqL Sf Fu, Read.res (Read.claimPair h) r = some R → Read.bool x = some Ext →
      Read.pg pg = some PG → Read.env h e = some En → Read.env h et = some Et →
      Read.eqns h eqs = some EqL → Read.safety s = some Sf → Read.num f = some Fu →
      Read.bool w = some (checkBK Ext PG En Et EqL Sf Fu R)
  | _, _ => False

/-- `(c :: ·)`. -/
def fnClsCons (h : Host) : HeadSpec
  | [c, cs], w =>
    ∀ C Cs, Read.claim h c = some C → Read.claims h cs = some Cs → Read.claims h w = some (C :: Cs)
  | _, _ => False

/-- `(c₁ :: c₂ :: ·)`. -/
def fnClsCons2 (h : Host) : HeadSpec
  | [c1, c2, cs], w =>
    ∀ C1 C2 Cs, Read.claim h c1 = some C1 → Read.claim h c2 = some C2 → Read.claims h cs = some Cs →
      Read.claims h w = some (C1 :: C2 :: Cs)
  | _, _ => False

/-- `(a ++ ·)`. -/
def fnClsAppend (h : Host) : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.claims h a = some A → Read.claims h b = some B → Read.claims h w = some (A ++ B)
  | _, _ => False

/-- `(a, ·)`. -/
def fnClaimPair (h : Host) : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.claims h a = some A → Read.claims h b = some B → Read.claimPair h w = some ((A, B))
  | _, _ => False

/-- `fun l => [(u, g, a, b, .sort l)]`. -/
def fnSortClaim (h : Host) : HeadSpec
  | [u, g, a, b, l], w =>
    ∀ U G A B L, Read.nat u = some U → Read.exprs h g = some G → Read.expr h a = some A →
      Read.expr h b = some B → Read.level l = some L →
      Read.claims h w = some ([(U, G, A, B, .sort L)])
  | _, _ => False

/-- Every claim checked, delayed. -/
def btClaims (h : Host) : HeadSpec
  | [x, pg, e, eqs, s, f, cs], w =>
    ∀ Ext PG En EqL Sf Fu Cs, Read.bool x = some Ext → Read.pg pg = some PG →
      Read.env h e = some En → Read.eqns h eqs = some EqL → Read.safety s = some Sf →
      Read.num f = some Fu → Read.claims h cs = some Cs →
      Read.bool w = some (allChecked Ext PG En EqL Sf Fu Cs)
  | _, _ => False

theorem recCond_eq (n : ℕ) (Ns : List Name) (j : ℕ) (xs is : List Expr) :
    (decide (j < n) && !xs.any (·.mentions Ns) && !is.any (·.mentions Ns)) =
      decide (j < n ∧ (∀ x ∈ xs, Expr.mentions Ns x = false) ∧
        (∀ e ∈ is, Expr.mentions Ns e = false)) := by
  rw [Bool.eq_iff_iff]
  simp [and_assoc]

theorem allChecked_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : ℕ) (cs : List Block.Claim) :
    allChecked ext pg E eqL safety fuel cs = cs.all (checkClaim ext pg E eqL safety fuel) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [allChecked, ih, List.all_cons]

/-- A field's claims, at the condition the module computes. -/
theorem fieldClaims_eq (so : Block.SortOracle) (decl : InductDecl) (Γ : List Expr) (f : Field) :
    Block.fieldClaims so decl Γ f = fieldClaimsK so decl Γ f.dom f.type f.level
      (decide (f.level.WF decl.uvars) &&
        (decide (decl.resultLevel ≈ .zero) || VLevel.leB f.level decl.resultLevel)) f.kind := by
  obtain ⟨dom, type, level, kind⟩ := f
  rw [← Level.decide_le, ← Bool.decide_or, ← Bool.decide_and]
  unfold Block.fieldClaims
  by_cases hc : level.WF decl.uvars ∧ (decl.resultLevel ≈ .zero ∨ level ≤ decl.resultLevel)
  · rw [ite_eq_left hc, decide_eq_true hc]
    cases kind with
    | nonrecursive =>
      dsimp only [fieldClaimsK]
      cases Expr.mentions decl.typeNames type <;> rfl
    | recursive xs j is =>
      dsimp only [fieldClaimsK]
      rw [recCond_eq]
      by_cases hr : j < decl.ntypes ∧ (∀ x ∈ xs, Expr.mentions decl.typeNames x = false) ∧
          (∀ e ∈ is, Expr.mentions decl.typeNames e = false)
      · rw [ite_eq_left hr, decide_eq_true hr]
        rfl
      · rw [ite_eq_right hr, decide_eq_false hr]
        rfl
  · rw [ite_eq_right hc, decide_eq_false hc]
    rfl

/-- A type former's claims, at the condition the module computes. -/
theorem typeClaims_eq (so : Block.SortOracle) (decl : InductDecl) (t : InductiveType) :
    Block.typeClaims so decl t = typeClaimsK so decl t.type t.indices t.level
      (decide (t.level.WF decl.uvars) && decide (t.level ≈ decl.resultLevel) &&
        t.container.isNone) := by
  have hb : (decide (t.level.WF decl.uvars) && decide (t.level ≈ decl.resultLevel) &&
      t.container.isNone) =
      decide (t.level.WF decl.uvars ∧ t.level ≈ decl.resultLevel ∧ t.container = none) := by
    rw [Bool.eq_iff_iff]
    simp [Option.isNone_iff_eq_none, and_assoc]
  rw [hb]
  unfold Block.typeClaims
  by_cases hc : t.level.WF decl.uvars ∧ t.level ≈ decl.resultLevel ∧ t.container = none
  · rw [ite_eq_left hc, decide_eq_true hc]
    rfl
  · rw [ite_eq_right hc, decide_eq_false hc]
    rfl

/-- A constructor's claims, at the condition the module computes. -/
theorem ctorClaims_eq (so : Block.SortOracle) (decl : InductDecl) (d : ℕ) (c : Constructor) :
    Block.ctorClaims so decl d c = ctorClaimsK so decl d c
      (!c.ret.any (·.mentions decl.typeNames) && (decl.containerOf d).isNone) := by
  have hb : (!c.ret.any (·.mentions decl.typeNames) && (decl.containerOf d).isNone) =
      decide ((∀ e ∈ c.ret, Expr.mentions decl.typeNames e = false) ∧
        decl.containerOf d = none) := by
    rw [Bool.eq_iff_iff]
    simp [Option.isNone_iff_eq_none]
  rw [hb]
  unfold Block.ctorClaims
  by_cases hc : (∀ e ∈ c.ret, Expr.mentions decl.typeNames e = false) ∧ decl.containerOf d = none
  · rw [ite_eq_left hc, decide_eq_true hc]
    rfl
  · rw [ite_eq_right hc, decide_eq_false hc]
    rfl

/-- A block's claims, at the condition the module computes. -/
theorem blockClaims_eq (soE soT : Block.SortOracle) (decl : InductDecl) :
    Block.blockClaims soE soT decl = blockClaimsK soE soT decl
      (decide (0 < decl.norig) && decide (decl.norig = decl.types.length)) := by
  rw [← Bool.decide_and]
  unfold Block.blockClaims
  by_cases hc : 0 < decl.norig ∧ decl.norig = decl.types.length
  · rw [ite_eq_left hc, decide_eq_true hc]
    rfl
  · rw [ite_eq_right hc, decide_eq_false hc]
    rfl

/-- A block's check is the check of its claims, computed with the checker as the sort oracle. -/
theorem checkB_eq (ext : Bool) (pg : ProjGuardPolicy) (E ET : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : ℕ) (decl : InductDecl) :
    checkB ext pg E ET eqL safety fuel decl = checkBK ext pg E ET eqL safety fuel
      (Block.blockClaims (sortOf ext pg E eqL safety fuel) (sortOf ext pg ET eqL safety fuel)
        decl) := by
  unfold checkB
  generalize Block.blockClaims _ _ decl = r
  rcases r with ⟨cs, csT⟩ | _ | _ <;> simp only [checkBK, allChecked_eq]

/-- The heads of `Claims` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  clsAppend : S "cls.append" = Claims.clsAppend h
  clrAppend : S "clr.append" = Claims.clrAppend h
  clrPair : S "clr.pair" = Claims.clrPair h
  clrConsSort : S "clr.consSort" = Claims.clrConsSort h
  blkTelClaims : S "blk.telClaims" = Claims.blkTelClaims h
  blkTelDefEqClaims : S "blk.telDefEqClaims" = Claims.blkTelDefEqClaims h
  blkArgsClaims : S "blk.argsClaims" = Claims.blkArgsClaims h
  blkFieldClaims : S "blk.fieldClaims" = Claims.blkFieldClaims h
  blkFieldClaimsK : S "blk.fieldClaims.k" = Claims.blkFieldClaimsK h
  blkFieldClaimsNonrec : S "blk.fieldClaims.nonrec" = Claims.blkFieldClaimsNonrec h
  blkFieldClaimsRec : S "blk.fieldClaims.rec" = Claims.blkFieldClaimsRec h
  blkFieldsClaims : S "blk.fieldsClaims" = Claims.blkFieldsClaims h
  blkTypeClaims : S "blk.typeClaims" = Claims.blkTypeClaims h
  blkTypeClaimsK : S "blk.typeClaims.k" = Claims.blkTypeClaimsK h
  blkCtorClaims : S "blk.ctorClaims" = Claims.blkCtorClaims h
  blkCtorClaimsK : S "blk.ctorClaims.k" = Claims.blkCtorClaimsK h
  blkAllTypeClaims : S "blk.allTypeClaims" = Claims.blkAllTypeClaims h
  blkAllCtorClaims : S "blk.allCtorClaims" = Claims.blkAllCtorClaims h
  blkBlockClaims : S "blk.blockClaims" = Claims.blkBlockClaims h
  blkBlockClaimsK : S "blk.blockClaims.k" = Claims.blkBlockClaimsK h
  resIsOut : S "res.isOut" = Claims.resIsOut
  clsAllCheck : S "cls.allCheck" = Claims.clsAllCheck h
  clsAllCheckK : S "cls.allCheck.k" = Claims.clsAllCheckK h
  clsAnyOut : S "cls.anyOut" = Claims.clsAnyOut h
  clsAnyOutK : S "cls.anyOut.k" = Claims.clsAnyOutK h
  chkCheckB : S "chk.checkB" = Claims.chkCheckB h
  chkCheckBK : S "chk.checkB.k" = Claims.chkCheckBK h
  fnClsCons : F "fn.clsCons" = Claims.fnClsCons h
  fnClsCons2 : F "fn.clsCons2" = Claims.fnClsCons2 h
  fnClsAppend : F "fn.clsAppend" = Claims.fnClsAppend h
  fnClaimPair : F "fn.claimPair" = Claims.fnClaimPair h
  fnSortClaim : F "fn.sortClaim" = Claims.fnSortClaim h
  btClaims : F "bt.claims" = Claims.btClaims h

end Claims

set_option hygiene false in
/-- Rewrite the heads of `Claims` to their specifications, and unfold those. -/
macro "claims_heads" : tactic => `(tactic| try simp only [
  Claims.Heads.clsAppend (S := S) (h := h) (F := F),
  Claims.Heads.clrAppend (S := S) (h := h) (F := F),
  Claims.Heads.clrPair (S := S) (h := h) (F := F),
  Claims.Heads.clrConsSort (S := S) (h := h) (F := F),
  Claims.Heads.blkTelClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkTelDefEqClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkArgsClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkFieldClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkFieldClaimsK (S := S) (h := h) (F := F),
  Claims.Heads.blkFieldClaimsNonrec (S := S) (h := h) (F := F),
  Claims.Heads.blkFieldClaimsRec (S := S) (h := h) (F := F),
  Claims.Heads.blkFieldsClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkTypeClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkTypeClaimsK (S := S) (h := h) (F := F),
  Claims.Heads.blkCtorClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkCtorClaimsK (S := S) (h := h) (F := F),
  Claims.Heads.blkAllTypeClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkAllCtorClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkBlockClaims (S := S) (h := h) (F := F),
  Claims.Heads.blkBlockClaimsK (S := S) (h := h) (F := F),
  Claims.Heads.resIsOut (S := S) (h := h) (F := F),
  Claims.Heads.clsAllCheck (S := S) (h := h) (F := F),
  Claims.Heads.clsAllCheckK (S := S) (h := h) (F := F),
  Claims.Heads.clsAnyOut (S := S) (h := h) (F := F),
  Claims.Heads.clsAnyOutK (S := S) (h := h) (F := F),
  Claims.Heads.chkCheckB (S := S) (h := h) (F := F),
  Claims.Heads.chkCheckBK (S := S) (h := h) (F := F),
  Claims.Heads.fnClsCons (S := S) (h := h) (F := F),
  Claims.Heads.fnClsCons2 (S := S) (h := h) (F := F),
  Claims.Heads.fnClsAppend (S := S) (h := h) (F := F),
  Claims.Heads.fnClaimPair (S := S) (h := h) (F := F),
  Claims.Heads.fnSortClaim (S := S) (h := h) (F := F),
  Claims.Heads.btClaims (S := S) (h := h) (F := F), Claims.clsAppend, Claims.clrAppend,
  Claims.clrPair, Claims.clrConsSort, Claims.blkTelClaims, Claims.blkTelDefEqClaims,
  Claims.blkArgsClaims, Claims.blkFieldClaims, Claims.blkFieldClaimsK,
  Claims.blkFieldClaimsNonrec, Claims.blkFieldClaimsRec, Claims.blkFieldsClaims,
  Claims.blkTypeClaims, Claims.blkTypeClaimsK, Claims.blkCtorClaims, Claims.blkCtorClaimsK,
  Claims.blkAllTypeClaims, Claims.blkAllCtorClaims, Claims.blkBlockClaims,
  Claims.blkBlockClaimsK, Claims.resIsOut, Claims.clsAllCheck, Claims.clsAllCheckK,
  Claims.clsAnyOut, Claims.clsAnyOutK, Claims.chkCheckB, Claims.chkCheckBK, Claims.fnClsCons,
  Claims.fnClsCons2, Claims.fnClsAppend, Claims.fnClaimPair, Claims.fnSortClaim, Claims.btClaims,
  Answers.apF] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «CLS-APPEND-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-APPEND-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLS-APPEND-CONS» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-APPEND-CONS") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLR-APPEND-OK» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLR-APPEND-OK") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLR-APPEND-NO» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLR-APPEND-NO") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLR-APPEND-OUT» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLR-APPEND-OUT") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLR-PAIR-OK» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLR-PAIR-OK") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLR-PAIR-NO» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLR-PAIR-NO") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLR-PAIR-OUT» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLR-PAIR-OUT") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLR-CONSSORT-OK» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLR-CONSSORT-OK") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLR-CONSSORT-NO» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLR-CONSSORT-NO") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLR-CONSSORT-OUT» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLR-CONSSORT-OUT") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «FN-CLSCONS» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-CLSCONS") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-CLSCONS2» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-CLSCONS2") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-CLSAPPEND» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-CLSAPPEND") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-CLAIMPAIR» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-CLAIMPAIR") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-SORTCLAIM» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-SORTCLAIM") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «TELCLAIMS-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "TELCLAIMS-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.telClaims]

theorem «TELCLAIMS-CONS» [Infer.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "TELCLAIMS-CONS") := by
  row_intro; infer_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.telClaims]

theorem «TELDEFEQ-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "TELDEFEQ-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.telDefEqClaims]

theorem «TELDEFEQ-CONS» [Infer.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "TELDEFEQ-CONS") := by
  row_intro; infer_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.telDefEqClaims]

theorem «TELDEFEQ-NIL-CONS» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "TELDEFEQ-NIL-CONS") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.telDefEqClaims]

theorem «TELDEFEQ-CONS-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "TELDEFEQ-CONS-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.telDefEqClaims]

theorem «ARGSCLAIMS-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "ARGSCLAIMS-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.argsClaims]

theorem «ARGSCLAIMS-CONS» [Tel.Heads S h] [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "ARGSCLAIMS-CONS") := by
  row_intro; tel_heads; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.argsClaims]

theorem «ARGSCLAIMS-NIL-CONS» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "ARGSCLAIMS-NIL-CONS") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.argsClaims]

theorem «ARGSCLAIMS-CONS-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "ARGSCLAIMS-CONS-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.argsClaims]

theorem «FIELDCLAIMS» [Prim.Heads S] [Level.Heads S] [Blocks.Heads S h] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDCLAIMS") := by
  row_intro; prim_heads; level_heads; blocks_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.fieldClaims_eq]

theorem «FIELDCLAIMS-K-F» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDCLAIMS-K-F") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.fieldClaimsK]

theorem «FIELDCLAIMS-K-NONREC» [Tel.Heads S h] [Blocks.Heads S h] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDCLAIMS-K-NONREC") := by
  row_intro; tel_heads; blocks_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.fieldClaimsK]

theorem «FIELDCLAIMS-NONREC-T» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDCLAIMS-NONREC-T") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.fieldNonrec]

theorem «FIELDCLAIMS-NONREC-F» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDCLAIMS-NONREC-F") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.fieldNonrec]

theorem «FIELDCLAIMS-K-REC»
    [Prim.Heads S] [Data.Heads S] [Tel.Heads S h] [Blocks.Heads S h] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDCLAIMS-K-REC") := by
  row_intro; prim_heads; data_heads; tel_heads; blocks_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.fieldClaimsK]

theorem «FIELDCLAIMS-REC-F» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDCLAIMS-REC-F") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.fieldRec]

theorem «FIELDCLAIMS-REC-T»
    [Prim.Heads S] [Data.Heads S] [Term.Heads S h] [Tel.Heads S h] [Blocks.Heads S h]
    [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDCLAIMS-REC-T") := by
  row_intro; prim_heads; data_heads; term_heads; tel_heads; blocks_heads; answers_heads
  claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.fieldRec]

theorem «FIELDSCLAIMS-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDSCLAIMS-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.fieldsClaims]

theorem «FIELDSCLAIMS-CONS» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "FIELDSCLAIMS-CONS") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.fieldsClaims]

theorem «TYPECLAIMS»
    [Prim.Heads S] [Level.Heads S] [BlockData.Heads S h] [Blocks.Heads S h] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "TYPECLAIMS") := by
  row_intro; prim_heads; level_heads; blockdata_heads; blocks_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.typeClaims_eq]

theorem «TYPECLAIMS-K-F» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "TYPECLAIMS-K-F") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.typeClaimsK]

theorem «TYPECLAIMS-K-T» [Term.Heads S h] [Tel.Heads S h] [Infer.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "TYPECLAIMS-K-T") := by
  row_intro; term_heads; tel_heads; infer_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.typeClaimsK]

theorem «CTORCLAIMS»
    [Prim.Heads S] [Tel.Heads S h] [BlockData.Heads S h] [Blocks.Heads S h] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORCLAIMS") := by
  row_intro; prim_heads; tel_heads; blockdata_heads; blocks_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.ctorClaims_eq]

theorem «CTORCLAIMS-K-F» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORCLAIMS-K-F") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.ctorClaimsK]

theorem «CTORCLAIMS-K-T»
    [Term.Heads S h] [Tel.Heads S h] [BlockData.Heads S h] [Blocks.Heads S h]
    [Answers.Heads S h F] [Infer.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORCLAIMS-K-T") := by
  row_intro; term_heads; tel_heads; blockdata_heads; blocks_heads; answers_heads; infer_heads
  claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.ctorClaimsK]

theorem «ALLTYPECLAIMS-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "ALLTYPECLAIMS-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.allClaims]

theorem «ALLTYPECLAIMS-CONS» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "ALLTYPECLAIMS-CONS") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.allClaims]

theorem «ALLCTORCLAIMS-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "ALLCTORCLAIMS-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.allClaims]

theorem «ALLCTORCLAIMS-CONS» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "ALLCTORCLAIMS-CONS") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Block.allClaims]

theorem «BLOCKCLAIMS»
    [Prim.Heads S] [Data.Heads S] [BlockData.Heads S h] [Blocks.Heads S h] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "BLOCKCLAIMS") := by
  row_intro; prim_heads; data_heads; blockdata_heads; blocks_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.blockClaims_eq]

theorem «BLOCKCLAIMS-K-F» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "BLOCKCLAIMS-K-F") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.blockClaimsK]

theorem «BLOCKCLAIMS-K-T» [Blocks.Heads S h] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "BLOCKCLAIMS-K-T") := by
  row_intro; blocks_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.blockClaimsK]

theorem «RES-ISOUT-OK» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-ISOUT-OK") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Check.Res.isOut]

theorem «RES-ISOUT-NO» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-ISOUT-NO") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Check.Res.isOut]

theorem «RES-ISOUT-OUT» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-ISOUT-OUT") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Check.Res.isOut]

theorem «CLS-ALLCHECK-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-ALLCHECK-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.allChecked, Check.checkClaim]

theorem «CLS-ALLCHECK-CONS» [Tel.Heads S h] [Step.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-ALLCHECK-CONS") := by
  row_intro; tel_heads; step_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.allChecked, Check.checkClaim]

theorem «CLS-ALLCHECK-K-T» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-ALLCHECK-K-T") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLS-ALLCHECK-K-F» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-ALLCHECK-K-F") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLS-ANYOUT-NIL» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-ANYOUT-NIL") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Check.anyClaimOut, Check.Res.isOut, Check.claimRes]

theorem «CLS-ANYOUT-CONS» [Tel.Heads S h] [Step.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-ANYOUT-CONS") := by
  row_intro; tel_heads; step_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Check.anyClaimOut, Check.Res.isOut, Check.claimRes]

theorem «CLS-ANYOUT-K-T» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-ANYOUT-K-T") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CLS-ANYOUT-K-F» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CLS-ANYOUT-K-F") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

theorem «CHECKB» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CHECKB") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.checkB_eq]

theorem «CHECKB-K-NO» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CHECKB-K-NO") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.checkBK]

theorem «CHECKB-K-OUT» [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CHECKB-K-OUT") := by
  row_intro; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.checkBK]

theorem «CHECKB-K-OK» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "CHECKB-K-OK") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo, Claims.checkBK]

theorem «BT-CLAIMS» [Answers.Heads S h F] [Claims.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-CLAIMS") := by
  row_intro; answers_heads; claims_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.zipWith, Res.outOrNo]

end Rows

end Mettapedia.Languages.Lean.KernelModule
