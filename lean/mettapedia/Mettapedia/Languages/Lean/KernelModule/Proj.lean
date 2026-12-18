module

public import Mettapedia.Languages.Lean.KernelModule.Conv

/-!
# Structures and projections

The records of a structure (`structRec?`), a projection typed by the type of its structure
(`projAt`), compared (`projJ`), and a projection of a constructor application reduced
(`projBetaJ`). Each head and each continuation the module builds for them computes the
specification's function of the same name from that point on.

The module takes the specification's matches a step at a time: first on the record of a name,
then on its form, then on the fields. The steps are named here (`structRec1`, `projAt2`,
`projAtSp`, `projBetaSp`, ...), each a definition by the same cases as the specification's, and a
lemma says the specification's function is their composition (`structRec?_eq`, `projAt_eq`,
`projBetaJ_eq`).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Proj

/-- Expose a product by inspection. Only the receiver and the sort of a
field can require reduction. -/
def peelStep (n : ℕ) : Option (Expr × Expr) → Option (List Expr × Expr)
  | none => none
  | some (a, b) => (Expr.peelForall n b).map fun t => (a :: t.1, t.2)

theorem peel_step (n : ℕ) (e : Expr) :
    Expr.peelForall (n + 1) e = peelStep n (Conv.toPiK (.ok e)).toOption := by
  cases e <;> rfl

/-- Both telescopes must have their declared lengths. The former ends
in the level used by the projection guard. -/
def structureOf (indU nP nI : ℕ) (isRec : Bool) (ctorNm : Name) (ctorU nF : ℕ)
    (ts : List Expr) (l : Option VLevel) (ds : List Expr) (b : Expr) : Option StructRec :=
  l.map fun u => ⟨indU, nP, nI, isRec, ctorNm, ctorU, nF, ts, u, ds, b⟩

def recordOf (indU nP nI : ℕ) (isRec : Bool) (ctorNm : Name) (ctorU nF : ℕ) :
    Option (List Expr × Expr) → Option (List Expr × Expr) → Option StructRec
  | some (ts, .sort u), some (ds, b) =>
    some ⟨indU, nP, nI, isRec, ctorNm, ctorU, nF, ts, u, ds, b⟩
  | _, _ => none

theorem recordOf_some (indU nP nI : ℕ) (isRec : Bool) (ctorNm : Name) (ctorU nF : ℕ)
    (ts : List Expr) (t : Expr) (ds : List Expr) (b : Expr) :
    recordOf indU nP nI isRec ctorNm ctorU nF (some (ts, t)) (some (ds, b)) =
      structureOf indU nP nI isRec ctorNm ctorU nF ts (Conv.toSortK (.ok t)).toOption ds b := by
  cases t <;> rfl

def structRec3 (tn tn' : Name) (indU : ℕ) (indTy : Expr) (nP nI : ℕ) (isRec : Bool)
    (ctorNm : Name) : Option ConstInfo → Option StructRec
  | some (.ctorInfo ctorNm' ctorU ctorTy tn'' cidx nP' nF _) =>
    if nameEqB tn' tn ∧ nameEqB ctorNm' ctorNm ∧ nameEqB tn'' tn ∧ cidx = 0 ∧ nP' = nP then
      recordOf indU nP nI isRec ctorNm ctorU nF
        (Expr.peelForall (nP + nI) indTy) (Expr.peelForall (nP + nF) ctorTy)
    else none
  | _ => none

/-- The records of a structure, from the record of its type, if any (`structRec?`). -/
def structRec1 (E : Env) (tn : Name) : Option ConstInfo → Option StructRec
  | some (.inductInfo tn' indU indTy nP nI _ _ [ctorNm] isRec _ _) =>
    structRec3 tn tn' indU indTy nP nI isRec ctorNm (E.lookup ctorNm)
  | _ => none

/-- `projAt` from the sort `fl` of the field's type `a` (`projAt`). -/
def projAtLevel (pg : ProjGuardPolicy) (sl : VLevel) (a : Expr) (fl : VLevel) : Res Expr :=
  (Res.guard (neverPropB pg sl || decide (fl ≈ .zero))).map fun _ => a

/-- `projAt` from the field's type `a` (`projAt`). -/
def projAtField (pg : ProjGuardPolicy) (rec : Task → Res Expr) (Γ : List LocalDecl) (sl : VLevel)
    (a : Expr) : Res Expr :=
  (rec (.synth Γ a a)).bind fun S' => (toSort rec Γ S').bind fun fl => projAtLevel pg sl a fl

/-- The field is the domain of the remaining product. -/
def projAtWalked (pg : ProjGuardPolicy) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (sl : VLevel) (t : Expr) : Res Expr :=
  (Conv.toPiK (.ok t)).bind fun p => projAtField pg rec Γ sl p.1

def projAtSort (pg : ProjGuardPolicy) (U : ℕ) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (tn : Name) (i : ℕ) (s : Expr) (r : StructRec) (ls : List VLevel) (args : List Expr)
    (sl : VLevel) : Res Expr :=
  (Conv.remaining (fun j _ d b => projGuard pg U rec Γ r.nP sl j d b) 0 (r.ctorTy.instL ls)
      (args.take r.nP ++ (List.range i).map fun j => .proj tn j s)).bind fun t =>
    projAtWalked pg rec Γ sl t

def projAtBody (pg : ProjGuardPolicy) (U : ℕ) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (tn : Name) (i : ℕ) (s : Expr) (r : StructRec) (T' : Expr) (ls : List VLevel)
    (args : List Expr) : Res Expr :=
  (typedAt rec Γ T' (.sort (r.lT.inst ls))).bind fun _ =>
    projAtSort pg U rec Γ tn i s r ls args (r.lT.inst ls)

/-- `projAt` at the head and the arguments of the reduct `T'` of the structure's type
(`projAt`). -/
def projAtSp (pg : ProjGuardPolicy) (U : ℕ) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (tn : Name) (i : ℕ) (s : Expr) (r : StructRec) (T' : Expr) : Expr → List Expr → Res Expr
  | .const tn' ls, args =>
    if nameEqB tn' tn ∧ i < r.nF ∧ args.length = r.nP + r.nI ∧ ls.length = r.indU ∧
        ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF U) ∧ r.ctorTy.LevelWF r.ctorU then
      projAtBody pg U rec Γ tn i s r T' ls args
    else .no
  | _, _ => .no

/-- `projAt` at the structure's records, if any (`projAt`). -/
def projAt2 (pg : ProjGuardPolicy) (U : ℕ) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (tn : Name) (i : ℕ) (s T : Expr) : Option StructRec → Res Expr
  | some r =>
    (rec (.whnfTy Γ T)).bind fun T' =>
      projAtSp pg U rec Γ tn i s r T' (spine T' []).1 (spine T' []).2
  | none => .no

/-- `projBetaJ` at the value of the field, if any (`projBetaJ`). -/
def projBeta4 (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (tn : Name) (i : ℕ) (s : Expr) : Option Expr → Res (Expr × Expr)
  | some val =>
    (projJ ext pg E U rec Γ tn i s s).bind fun T =>
    (rec (.synth Γ val val)).bind fun T' =>
    (conv rec Γ T' T).map fun _ => (val, T)
  | none => .no

/-- Successful selection still needs a typing for every argument of
the constructor. Failure and exhaustion of the selection propagate. -/
def checkArgs (rec : Task → Res Expr) (Γ : List LocalDecl) (ty : Expr) (args : List Expr)
    (p : Res (Expr × Expr)) : Res (Expr × Expr) :=
  p.bind fun answer =>
    (Conv.remaining (fun _ v d _ => typedAt rec Γ v d) 0 ty args).map fun _ => answer

def projBetaSp (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (tn : Name) (i : ℕ) (s : Expr) :
    Option StructRec → Expr → List Expr → Res (Expr × Expr)
  | some r, .const c ls, args =>
    if ext = true ∧ nameEqB c r.ctorNm ∧ i < r.nF ∧ args.length = r.nP + r.nF ∧
        ls.length = r.ctorU then
      checkArgs rec Γ (r.ctorTy.instL ls) args
        (projBeta4 ext pg E U rec Γ tn i s args[r.nP + i]?)
    else .no
  | _, _, _ => .no

def chkStructRec (h : Host) : HeadSpec
  | [e, tn], w =>
    ∀ E TN, Read.env h e = some E → Read.name h tn = some TN →
      Read.opt (Read.structRec h) w = some (structRec? E TN)
  | _, _ => False

def chkStructRec1 (h : Host) : HeadSpec
  | [o, e, tn], w =>
    ∀ O E TN, Read.opt (Read.ci h) o = some O → Read.env h e = some E → Read.name h tn = some TN →
      Read.opt (Read.structRec h) w = some (structRec1 E TN O)
  | _, _ => False

/-- A structure's records, given whether its record is a type's. -/
def chkStructRec2 (h : Host) : HeadSpec
  | [b, ci, e, tn], w =>
    ∀ B C E TN, Read.bool b = some B → Read.ci h ci = some C → Read.env h e = some E →
      Read.name h tn = some TN → B = decide (Consts.tag C = 5) →
      Read.opt (Read.structRec h) w = some (structRec1 E TN (some C))
  | _, _ => False

def chkStructRec3 (h : Host) : HeadSpec
  | [o, tn, t2, iu, ty, np, ni, ir, c], w =>
    ∀ O TN T2 IU Ty NP NI IR Cn, Read.opt (Read.ci h) o = some O → Read.name h tn = some TN →
      Read.name h t2 = some T2 → Read.nat iu = some IU → Read.expr h ty = some Ty → Read.nat np = some NP →
      Read.nat ni = some NI → Read.bool ir = some IR → Read.name h c = some Cn →
      Read.opt (Read.structRec h) w = some (structRec3 TN T2 IU Ty NP NI IR Cn O)
  | _, _ => False

/-- A structure's records, given whether its constructor's record is a constructor's. -/
def chkStructRec4 (h : Host) : HeadSpec
  | [b, ci, tn, t2, iu, ty, np, ni, ir, c], w =>
    ∀ B C TN T2 IU Ty NP NI IR Cn, Read.bool b = some B → Read.ci h ci = some C →
      Read.name h tn = some TN → Read.name h t2 = some T2 → Read.nat iu = some IU → Read.expr h ty = some Ty →
      Read.nat np = some NP → Read.nat ni = some NI → Read.bool ir = some IR →
      Read.name h c = some Cn → B = decide (Consts.tag C = 6) →
      Read.opt (Read.structRec h) w = some (structRec3 TN T2 IU Ty NP NI IR Cn (some C))
  | _, _ => False

def ePeelForall (h : Host) : HeadSpec
  | [n, t], w =>
    ∀ N T, Read.nat n = some N → Read.expr h t = some T →
      Read.opt (Read.pair (Read.exprs h) (Read.expr h)) w = some (Expr.peelForall N T)
  | _, _ => False

def ePeelStep (h : Host) : HeadSpec
  | [n, p], w =>
    ∀ N P, Read.nat n = some N → Read.opt (Read.pair (Read.expr h) (Read.expr h)) p = some P →
      Read.opt (Read.pair (Read.exprs h) (Read.expr h)) w = some (peelStep N P)
  | _, _ => False

def ePeelCons (h : Host) : HeadSpec
  | [a, p], w =>
    ∀ A P, Read.expr h a = some A → Read.opt (Read.pair (Read.exprs h) (Read.expr h)) p = some P →
      Read.opt (Read.pair (Read.exprs h) (Read.expr h)) w = some (P.map fun t => (A :: t.1, t.2))
  | _, _ => False

def chkStructRec5 (h : Host) : HeadSpec
  | [b, iu, np, ni, ir, c, cu, nf, ts, ds], w =>
    ∀ B IU NP NI IR C CU NF Ts Ds, Read.bool b = some B → Read.nat iu = some IU →
      Read.nat np = some NP → Read.nat ni = some NI → Read.bool ir = some IR →
      Read.name h c = some C → Read.nat cu = some CU → Read.nat nf = some NF →
      Read.opt (Read.pair (Read.exprs h) (Read.expr h)) ts = some Ts →
      Read.opt (Read.pair (Read.exprs h) (Read.expr h)) ds = some Ds →
      Read.opt (Read.structRec h) w = some (if B then recordOf IU NP NI IR C CU NF Ts Ds else none)
  | _, _ => False

def chkStructure (h : Host) : HeadSpec
  | [iu, np, ni, ir, c, cu, nf, ts, l, ds, b], w =>
    ∀ IU NP NI IR C CU NF Ts L Ds B, Read.nat iu = some IU →
      Read.nat np = some NP → Read.nat ni = some NI → Read.bool ir = some IR →
      Read.name h c = some C → Read.nat cu = some CU → Read.nat nf = some NF →
      Read.exprs h ts = some Ts → Read.opt Read.level l = some L →
      Read.exprs h ds = some Ds → Read.expr h b = some B →
      Read.opt (Read.structRec h) w = some (structureOf IU NP NI IR C CU NF Ts L Ds B)
  | _, _ => False

def chkProjAt (h : Host) : HeadSpec
  | [k, f, g, tn, i, s, t], w =>
    ∀ K Fu Γ TN I S1 T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.name h tn = some TN → Read.nat i = some I → Read.expr h s = some S1 →
      Read.expr h t = some T →
      Read.res (Read.expr h) w = some (projAt K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 T)
  | _, _ => False

/-- A projection typed by its structure, given whether the extensions are on. -/
def chkProjAt1 (h : Host) : HeadSpec
  | [b, k, f, g, tn, i, s, t], w =>
    ∀ B K Fu Γ TN I S1 T, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.name h tn = some TN → Read.nat i = some I →
      Read.expr h s = some S1 → Read.expr h t = some T → B = K.ext →
      Read.res (Read.expr h) w = some (projAt K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 T)
  | _, _ => False

def chkProjAt2 (h : Host) : HeadSpec
  | [o, k, f, g, tn, i, s, t], w =>
    ∀ O K Fu Γ TN I S1 T, Read.opt (Read.structRec h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.name h tn = some TN →
      Read.nat i = some I → Read.expr h s = some S1 → Read.expr h t = some T →
      Read.res (Read.expr h) w = some (projAt2 K.pg K.U (Conv.runK K Fu) Γ TN I S1 T O)
  | _, _ => False

/-- A projection at the spine of its structure's type, given whether the head is a constant. -/
def chkProjAt3 (h : Host) : HeadSpec
  | [b, k, f, g, tn, i, s, sr, t2, hd, args], w =>
    ∀ B K Fu Γ TN I S1 Sr T2 Hd Args, Read.bool b = some B → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.name h tn = some TN →
      Read.nat i = some I → Read.expr h s = some S1 → Read.structRec h sr = some Sr →
      Read.expr h t2 = some T2 → Read.expr h hd = some Hd → Read.exprs h args = some Args →
      B = decide (Term.tag Hd = 2) →
      Read.res (Read.expr h) w = some (projAtSp K.pg K.U (Conv.runK K Fu) Γ TN I S1 Sr T2 Hd Args)
  | _, _ => False

def chkProjAt4 (h : Host) : HeadSpec
  | [b, k, f, g, tn, i, s, sr, t2, ls, args], w =>
    ∀ B K Fu Γ TN I S1 Sr T2 Ls Args, Read.bool b = some B → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.name h tn = some TN →
      Read.nat i = some I → Read.expr h s = some S1 → Read.structRec h sr = some Sr →
      Read.expr h t2 = some T2 → Read.levels ls = some Ls → Read.exprs h args = some Args →
      Read.res (Read.expr h) w =
        some (if B then projAtBody K.pg K.U (Conv.runK K Fu) Γ TN I S1 Sr T2 Ls Args else .no)
  | _, _ => False

def chkProjJ (h : Host) : HeadSpec
  | [k, f, g, tn, i, s, s2], w =>
    ∀ K Fu Γ TN I S1 S2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.name h tn = some TN → Read.nat i = some I → Read.expr h s = some S1 →
      Read.expr h s2 = some S2 →
      Read.res (Read.expr h) w = some (projJ K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 S2)
  | _, _ => False

def chkProjBetaJ (h : Host) : HeadSpec
  | [k, f, g, tn, i, s], w =>
    ∀ K Fu Γ TN I S1, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.name h tn = some TN → Read.nat i = some I → Read.expr h s = some S1 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (projBetaJ K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1)
  | _, _ => False

def chkProjBetaJ1 (h : Host) : HeadSpec
  | [o, hd, args, k, f, g, tn, i, s], w =>
    ∀ O Hd Args K Fu Γ TN I S1, Read.opt (Read.structRec h) o = some O → Read.expr h hd = some Hd →
      Read.exprs h args = some Args → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.name h tn = some TN → Read.nat i = some I →
      Read.expr h s = some S1 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (projBetaSp K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 O Hd Args)
  | _, _ => False

/-- A projection of a constructor application, given whether the head is a constant. -/
def chkProjBetaJ2 (h : Host) : HeadSpec
  | [b, sr, hd, args, k, f, g, tn, i, s], w =>
    ∀ B Sr Hd Args K Fu Γ TN I S1, Read.bool b = some B → Read.structRec h sr = some Sr →
      Read.expr h hd = some Hd → Read.exprs h args = some Args → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.name h tn = some TN →
      Read.nat i = some I → Read.expr h s = some S1 → B = decide (Term.tag Hd = 2) →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (projBetaSp K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 (some Sr) Hd Args)
  | _, _ => False

def chkProjBetaJ3 (h : Host) : HeadSpec
  | [b, j, args, k, f, g, tn, i, s, ty], w =>
    ∀ B J Args K Fu Γ TN I S1 Ty, Read.bool b = some B → Read.nat j = some J →
      Read.exprs h args = some Args → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.name h tn = some TN → Read.nat i = some I →
      Read.expr h s = some S1 → Read.expr h ty = some Ty →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if B then checkArgs (Conv.runK K Fu) Γ Ty Args
          (projBeta4 K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 Args[J]?) else .no)
  | _, _ => False

def chkCheckArgs (h : Host) : HeadSpec
  | [p, k, f, g, ty, args], w =>
    ∀ P K Fu Γ Ty Args, Read.res (Read.pair (Read.expr h) (Read.expr h)) p = some P →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h ty = some Ty → Read.exprs h args = some Args →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (checkArgs (Conv.runK K Fu) Γ Ty Args P)
  | _, _ => False

def chkProjBetaJ4 (h : Host) : HeadSpec
  | [o, k, f, g, tn, i, s], w =>
    ∀ O K Fu Γ TN I S1, Read.opt (Read.expr h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.name h tn = some TN →
      Read.nat i = some I → Read.expr h s = some S1 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (projBeta4 K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 O)
  | _, _ => False

/-- After the reduct of the structure's type in `projAt`. -/
def kProjAt1 (h : Host) : HeadSpec
  | [k, f, g, tn, i, s, sr, t2], w =>
    ∀ K Fu Γ TN I S1 Sr T2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.name h tn = some TN → Read.nat i = some I → Read.expr h s = some S1 →
      Read.structRec h sr = some Sr → Read.expr h t2 = some T2 →
      Read.res (Read.expr h) w =
        some (projAtSp K.pg K.U (Conv.runK K Fu) Γ TN I S1 Sr T2 (spine T2 []).1 (spine T2 []).2)
  | _, _ => False

/-- The type former has been checked at its declared level. -/
def kProjAt3 (h : Host) : HeadSpec
  | [k, f, g, tn, i, s, sr, ls, args, sl, u], w =>
    ∀ K Fu Γ TN I S1 Sr Ls Args SL U, Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.name h tn = some TN → Read.nat i = some I →
      Read.expr h s = some S1 → Read.structRec h sr = some Sr → Read.levels ls = some Ls →
      Read.exprs h args = some Args → Read.level sl = some SL → Read.unit u = some U →
      Read.res (Read.expr h) w = some (projAtSort K.pg K.U (Conv.runK K Fu) Γ TN I S1 Sr Ls Args SL)
  | _, _ => False

/-- After the literal walk. -/
def kProjAt4 (h : Host) : HeadSpec
  | [k, f, g, sl, t], w =>
    ∀ K Fu Γ SL T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.level sl = some SL → Read.expr h t = some T →
      Read.res (Read.expr h) w = some (projAtWalked K.pg (Conv.runK K Fu) Γ SL T)
  | _, _ => False

def kProjAt5 (h : Host) : HeadSpec
  | [k, f, g, sl, p], w =>
    ∀ K Fu Γ SL P, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.level sl = some SL → Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.expr h) w = some (projAtField K.pg (Conv.runK K Fu) Γ SL P.1)
  | _, _ => False

/-- After the type of the field's type in `projAt`. -/
def kProjAt6 (h : Host) : HeadSpec
  | [k, f, g, sl, a, st], w =>
    ∀ K Fu Γ SL A ST, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.level sl = some SL → Read.expr h a = some A → Read.expr h st = some ST →
      Read.res (Read.expr h) w =
        some ((toSort (Conv.runK K Fu) Γ ST).bind fun fl => projAtLevel K.pg SL A fl)
  | _, _ => False

/-- After the field's sort in `projAt`. -/
def kProjAt7 (h : Host) : HeadSpec
  | [k, sl, a, fl], w =>
    ∀ K SL A FL, Read.kx h k = some K → Read.level sl = some SL → Read.expr h a = some A →
      Read.level fl = some FL → Read.res (Read.expr h) w = some (projAtLevel K.pg SL A FL)
  | _, _ => False

/-- After the comparison in `projJ`. -/
def kProjJ (h : Host) : HeadSpec
  | [k, f, g, tn, i, s, t], w =>
    ∀ K Fu Γ TN I S1 T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.name h tn = some TN → Read.nat i = some I → Read.expr h s = some S1 →
      Read.expr h t = some T →
      Read.res (Read.expr h) w = some (projAt K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 T)
  | _, _ => False

/-- After the projection in `projBetaJ`. -/
def kProjBeta1 (h : Host) : HeadSpec
  | [k, f, g, val, t], w =>
    ∀ K Fu Γ V T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h val = some V → Read.expr h t = some T →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((Conv.runK K Fu (.synth Γ V V)).bind fun T' =>
          (conv (Conv.runK K Fu) Γ T' T).map fun _ => (V, T))
  | _, _ => False

/-- After the value's type in `projBetaJ`. -/
def kProjBeta2 (h : Host) : HeadSpec
  | [k, f, g, val, t, t2], w =>
    ∀ K Fu Γ V T T2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h val = some V → Read.expr h t = some T → Read.expr h t2 = some T2 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((conv (Conv.runK K Fu) Γ T2 T).map fun _ => (V, T))
  | _, _ => False

theorem structRec?_eq (E : Env) (tn : Name) : structRec? E tn = structRec1 E tn (E.lookup tn) := by
  unfold structRec? structRec1
  generalize E.lookup tn = o
  rcases o with _ | ci
  · rfl
  cases ci <;> rfl

theorem structRec1_of_tag {E : Env} {tn : Name} {C : ConstInfo} (hC : ¬Consts.tag C = 5) :
    structRec1 E tn (some C) = none := by
  cases C <;> first | exact absurd rfl hC | rfl

theorem structRec3_of_tag {tn tn' : Name} {indTy : Expr} {indU nP nI : ℕ} {isRec : Bool} {ctorNm : Name}
    {C : ConstInfo} (hC : ¬Consts.tag C = 6) :
    structRec3 tn tn' indU indTy nP nI isRec ctorNm (some C) = none := by
  cases C <;> first | exact absurd rfl hC | rfl

theorem projAt_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (tn : Name) (i : ℕ) (s T : Expr) :
    projAt ext pg E U rec Γ tn i s T =
      if ext = true then projAt2 pg U rec Γ tn i s T (structRec? E tn) else .no := by
  unfold projAt projAt2
  congr 1
  generalize structRec? E tn = o
  rcases o with _ | r
  · rfl
  · dsimp only
    congr 1
    funext T'
    generalize spine T' [] = p
    obtain ⟨Hd, args⟩ := p
    cases Hd <;> try rfl
    case const n ls =>
      simp only [projAtSp]
      split
      · next h =>
        have length : (args.take r.nP ++ (List.range i).map (fun j => Expr.proj tn j s)).length =
            r.nP + i := by
          simp [List.length_take, h.2.2.1]
        unfold projAtBody projAtSort Conv.remaining
        rw [length]
        congr 1
        funext _
        generalize walk _ _ _ _ = ans
        cases ans <;> try rfl
        case ok w =>
          simp only [Res.map, Res.bind, projAtWalked]
          generalize w.1.getD (r.nP + i) (.sort .zero) = field
          cases field <;> rfl
      · rfl

theorem projAtSp_of_tag {pg : ProjGuardPolicy} {U : ℕ} {rec : Task → Res Expr}
    {Γ : List LocalDecl} {tn : Name} {i : ℕ} {s : Expr} {r : StructRec} {T' Hd : Expr}
    {args : List Expr} (hHd : ¬Term.tag Hd = 2) :
    projAtSp pg U rec Γ tn i s r T' Hd args = .no := by
  cases Hd <;> first | exact absurd rfl hHd | rfl

theorem projBetaJ_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (tn : Name) (i : ℕ) (s : Expr) :
    projBetaJ ext pg E U rec Γ tn i s =
      projBetaSp ext pg E U rec Γ tn i s (structRec? E tn) (spine s []).1 (spine s []).2 := by
  unfold projBetaJ
  generalize structRec? E tn = o
  generalize spine s [] = p
  obtain ⟨Hd, args⟩ := p
  rcases o with _ | r
  · cases Hd <;> rfl
  cases Hd <;> try rfl
  case const c ls =>
    simp only [projBetaSp]
    split
    · generalize args[r.nP + i]? = val
      cases val with
      | none => rfl
      | some v =>
        simp only [projBeta4, checkArgs, Conv.remaining]
        cases projJ ext pg E U rec Γ tn i s s <;> simp only [Res.bind, Res.map]
        case ok T =>
          cases rec (.synth Γ v v) <;> simp only
          case ok T' =>
            cases conv rec Γ T' T <;> simp only
            cases walk (fun _ x d _ => typedAt rec Γ x d) 0 (r.ctorTy.instL ls) args <;> rfl
    · rfl

theorem projBetaSp_of_tag {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {U : ℕ}
    {rec : Task → Res Expr} {Γ : List LocalDecl} {tn : Name} {i : ℕ} {s : Expr}
    {o : Option StructRec} {Hd : Expr} {args : List Expr} (hHd : ¬Term.tag Hd = 2) :
    projBetaSp ext pg E U rec Γ tn i s o Hd args = .no := by
  cases o <;> cases Hd <;> first | exact absurd rfl hHd | rfl

/-- The heads of `Proj` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  chkStructRec : S "chk.structRec" = Proj.chkStructRec h
  chkStructRec1 : S "chk.structRec.1" = Proj.chkStructRec1 h
  chkStructRec2 : S "chk.structRec.2" = Proj.chkStructRec2 h
  chkStructRec3 : S "chk.structRec.3" = Proj.chkStructRec3 h
  chkStructRec4 : S "chk.structRec.4" = Proj.chkStructRec4 h
  ePeelForall : S "e.peelForall" = Proj.ePeelForall h
  ePeelStep : S "e.peelStep" = Proj.ePeelStep h
  ePeelCons : S "e.peelCons" = Proj.ePeelCons h
  chkStructure : S "chk.structure" = Proj.chkStructure h
  chkCheckArgs : S "chk.checkArgs" = Proj.chkCheckArgs h
  chkStructRec5 : S "chk.structRec.5" = Proj.chkStructRec5 h
  chkProjAt : S "chk.projAt" = Proj.chkProjAt h
  chkProjAt1 : S "chk.projAt.1" = Proj.chkProjAt1 h
  chkProjAt2 : S "chk.projAt.2" = Proj.chkProjAt2 h
  chkProjAt3 : S "chk.projAt.3" = Proj.chkProjAt3 h
  chkProjAt4 : S "chk.projAt.4" = Proj.chkProjAt4 h
  chkProjJ : S "chk.projJ" = Proj.chkProjJ h
  chkProjBetaJ : S "chk.projBetaJ" = Proj.chkProjBetaJ h
  chkProjBetaJ1 : S "chk.projBetaJ.1" = Proj.chkProjBetaJ1 h
  chkProjBetaJ2 : S "chk.projBetaJ.2" = Proj.chkProjBetaJ2 h
  chkProjBetaJ3 : S "chk.projBetaJ.3" = Proj.chkProjBetaJ3 h
  chkProjBetaJ4 : S "chk.projBetaJ.4" = Proj.chkProjBetaJ4 h
  kProjAt1 : F "k.projAt.1" = Proj.kProjAt1 h
  kProjAt3 : F "k.projAt.3" = Proj.kProjAt3 h
  kProjAt4 : F "k.projAt.4" = Proj.kProjAt4 h
  kProjAt5 : F "k.projAt.5" = Proj.kProjAt5 h
  kProjAt6 : F "k.projAt.6" = Proj.kProjAt6 h
  kProjAt7 : F "k.projAt.7" = Proj.kProjAt7 h
  kProjJ : F "k.projJ" = Proj.kProjJ h
  kProjBeta1 : F "k.projBeta.1" = Proj.kProjBeta1 h
  kProjBeta2 : F "k.projBeta.2" = Proj.kProjBeta2 h

end Proj

set_option hygiene false in
/-- Rewrite the heads of `Proj` to their specifications, and unfold those. -/
macro "proj_heads" : tactic => `(tactic| try simp only [
  Proj.Heads.chkStructRec (S := S) (h := h) (F := F),
  Proj.Heads.chkStructRec1 (S := S) (h := h) (F := F),
  Proj.Heads.chkStructRec2 (S := S) (h := h) (F := F),
  Proj.Heads.chkStructRec3 (S := S) (h := h) (F := F),
  Proj.Heads.chkStructRec4 (S := S) (h := h) (F := F),
  Proj.Heads.ePeelForall (S := S) (h := h) (F := F),
  Proj.Heads.ePeelStep (S := S) (h := h) (F := F),
  Proj.Heads.ePeelCons (S := S) (h := h) (F := F),
  Proj.Heads.chkStructure (S := S) (h := h) (F := F),
  Proj.Heads.chkCheckArgs (S := S) (h := h) (F := F),
  Proj.Heads.chkStructRec5 (S := S) (h := h) (F := F),
  Proj.Heads.chkProjAt (S := S) (h := h) (F := F),
  Proj.Heads.chkProjAt1 (S := S) (h := h) (F := F),
  Proj.Heads.chkProjAt2 (S := S) (h := h) (F := F),
  Proj.Heads.chkProjAt3 (S := S) (h := h) (F := F),
  Proj.Heads.chkProjAt4 (S := S) (h := h) (F := F),
  Proj.Heads.chkProjJ (S := S) (h := h) (F := F),
  Proj.Heads.chkProjBetaJ (S := S) (h := h) (F := F),
  Proj.Heads.chkProjBetaJ1 (S := S) (h := h) (F := F),
  Proj.Heads.chkProjBetaJ2 (S := S) (h := h) (F := F),
  Proj.Heads.chkProjBetaJ3 (S := S) (h := h) (F := F),
  Proj.Heads.chkProjBetaJ4 (S := S) (h := h) (F := F),
  Proj.Heads.kProjAt1 (S := S) (h := h) (F := F),
  Proj.Heads.kProjAt3 (S := S) (h := h) (F := F), Proj.Heads.kProjAt4 (S := S) (h := h) (F := F),
  Proj.Heads.kProjAt5 (S := S) (h := h) (F := F), Proj.Heads.kProjAt6 (S := S) (h := h) (F := F),
  Proj.Heads.kProjAt7 (S := S) (h := h) (F := F), Proj.Heads.kProjJ (S := S) (h := h) (F := F),
  Proj.Heads.kProjBeta1 (S := S) (h := h) (F := F),
  Proj.Heads.kProjBeta2 (S := S) (h := h) (F := F), Proj.chkStructRec, Proj.chkStructRec1,
  Proj.ePeelForall, Proj.ePeelStep, Proj.ePeelCons, Proj.chkStructure, Proj.chkCheckArgs,
  Proj.chkStructRec2, Proj.chkStructRec3, Proj.chkStructRec4, Proj.chkStructRec5, Proj.chkProjAt,
  Proj.chkProjAt1, Proj.chkProjAt2, Proj.chkProjAt3, Proj.chkProjAt4, Proj.chkProjJ,
  Proj.chkProjBetaJ, Proj.chkProjBetaJ1, Proj.chkProjBetaJ2, Proj.chkProjBetaJ3,
  Proj.chkProjBetaJ4, Proj.kProjAt1, Proj.kProjAt3, Proj.kProjAt4, Proj.kProjAt5,
  Proj.kProjAt6, Proj.kProjAt7, Proj.kProjJ, Proj.kProjBeta1, Proj.kProjBeta2, Answers.apF] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «STRUCTREC» [Consts.Heads S h] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC") := by
  row_intro; consts_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec?_eq]

theorem «STRUCTREC-1-NONE» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-1-NONE") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec1]

theorem «STRUCTREC-1-SOME» [Consts.Heads S h] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-1-SOME") := by
  row_intro; consts_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec1]

theorem «STRUCTREC-2-F» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-2-F") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec1,
    Proj.structRec1_of_tag]

theorem «STRUCTREC-2-ONE» [Consts.Heads S h] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-2-ONE") := by
  row_intro; consts_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec1,
    Proj.structRec1_of_tag]

theorem «STRUCTREC-2-NONE» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-2-NONE") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec1,
    Proj.structRec1_of_tag]

theorem «STRUCTREC-2-MANY» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-2-MANY") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec1,
    Proj.structRec1_of_tag]

theorem «STRUCTREC-3-NONE» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-3-NONE") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec3]

theorem «STRUCTREC-3-SOME» [Consts.Heads S h] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-3-SOME") := by
  row_intro; consts_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec3]

theorem «STRUCTREC-4-F» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-4-F") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec3,
    Proj.structRec3_of_tag]

theorem «STRUCTREC-4-T» [Prim.Heads S] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-4-T") := by
  row_intro; prim_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.structRec3,
    Proj.structRec3_of_tag]

theorem «PEEL-ZERO» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PEEL-ZERO") := by
  row_intro; proj_heads
  kclose [Expr.peelForall]

theorem «PEEL-SUCC» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PEEL-SUCC") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Proj.peel_step]

theorem «PEEL-MISSING» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PEEL-MISSING") := by
  row_intro; proj_heads
  kclose [Proj.peelStep]

theorem «PEEL-STEP» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PEEL-STEP") := by
  row_intro; proj_heads
  kclose [Proj.peelStep]

theorem «PEEL-CONS-NONE» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PEEL-CONS-NONE") := by
  row_intro; proj_heads
  kclose [Option.map]

theorem «PEEL-CONS» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PEEL-CONS") := by
  row_intro; proj_heads
  kclose [Option.map]

theorem «STRUCTREC-5-F» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-5-F") := by
  row_intro; proj_heads
  kclose [Proj.recordOf]

theorem «STRUCTREC-5-FORMER» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-5-FORMER") := by
  row_intro; proj_heads
  kclose [Proj.recordOf]

theorem «STRUCTREC-5-CTOR» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-5-CTOR") := by
  row_intro; proj_heads
  kclose [Proj.recordOf]

theorem «STRUCTREC-5-T» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTREC-5-T") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Proj.recordOf_some]

theorem «STRUCTURE-NONE» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTURE-NONE") := by
  row_intro; proj_heads
  kclose [Proj.structureOf]

theorem «STRUCTURE» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "STRUCTURE") := by
  row_intro; proj_heads
  intro u np ni recFlag ctor cu nf ts l ds b hu hnp hni hr hc hcu hnf hts hl hds hb
  simp only [Read.opt, Option.map_eq_some_iff] at hl
  obtain ⟨level, hlevel, rfl⟩ := hl
  simp only [Read.opt, Read.structRec, hu, hnp, hni, hr, hc, hcu, hnf, hts, hlevel, hds, hb,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, Proj.structureOf]

theorem «PROJAT» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJAT") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine]

theorem «PROJAT-1-F» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJAT-1-F") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projAt_eq]

theorem «PROJAT-1-T» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJAT-1-T") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projAt_eq]

theorem «PROJAT-2-NONE» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJAT-2-NONE") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projAt2]

theorem «PROJAT-2-SOME» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJAT-2-SOME") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projAt2]

theorem «K-PROJAT-1» [Term.Heads S h] [Answers.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PROJAT-1") := by
  row_intro; term_heads; answers_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine]

theorem «PROJAT-3-F» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJAT-3-F") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projAtSp,
    Proj.projAtSp_of_tag]

theorem «PROJAT-3-T» [Prim.Heads S] [Data.Heads S] [Level.Heads S] [Term.Heads S h] [Tel.Heads S h] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJAT-3-T") := by
  row_intro; prim_heads; data_heads; level_heads; term_heads; tel_heads; proj_heads
  kclose [Bool.and_assoc, Read.name_eqB, Term.pair_eq_spine, Proj.projAtSp,
    Proj.projAtSp_of_tag, StructRec.ctorTy]

theorem «PROJAT-4-F» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJAT-4-F") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projAtBody]

theorem «PROJAT-4-T» [Level.Heads S] [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJAT-4-T") := by
  row_intro; level_heads; answers_heads; conv_heads; proj_heads
  kclose [Proj.projAtBody, Res.bind]

theorem «K-PROJAT-3» [Term.Heads S h] [Tel.Heads S h] [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PROJAT-3") := by
  row_intro; term_heads; tel_heads; answers_heads; conv_heads; proj_heads
  kclose [Proj.projAtSort, Res.bind, Conv.checkStep, StructRec.ctorTy, List.range_eq_range']

theorem «K-PROJAT-4» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PROJAT-4") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Proj.projAtWalked, Res.bind]

theorem «K-PROJAT-5» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PROJAT-5") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projAtField]

theorem «K-PROJAT-6» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PROJAT-6") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine]

theorem «K-PROJAT-7» [Prim.Heads S] [Level.Heads S] [Answers.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PROJAT-7") := by
  row_intro; prim_heads; level_heads; answers_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projAtLevel]

theorem «PROJJ» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJJ") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Check.projJ]

theorem «K-PROJJ» [Answers.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PROJJ") := by
  row_intro; answers_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine]

theorem «PROJBETAJ» [Term.Heads S h] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJBETAJ") := by
  row_intro; term_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projBetaJ_eq]

theorem «PROJBETAJ-1-NONE» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJBETAJ-1-NONE") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projBetaSp]

theorem «PROJBETAJ-1-SOME» [Term.Heads S h] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJBETAJ-1-SOME") := by
  row_intro; term_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projBetaSp]

theorem «PROJBETAJ-2-F» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJBETAJ-2-F") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projBetaSp,
    Proj.projBetaSp_of_tag]

theorem «PROJBETAJ-2-T» [Prim.Heads S] [Data.Heads S] [Level.Heads S] [Term.Heads S h] [Tel.Heads S h] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJBETAJ-2-T") := by
  row_intro; prim_heads; data_heads; level_heads; term_heads; tel_heads; proj_heads
  kclose [Bool.and_assoc, Read.name_eqB, Term.pair_eq_spine, Proj.projBetaSp,
    Proj.projBetaSp_of_tag, StructRec.ctorTy]

theorem «PROJBETAJ-3-F» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJBETAJ-3-F") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine]

theorem «PROJBETAJ-3-T» [Term.Heads S h] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJBETAJ-3-T") := by
  row_intro; term_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine]

theorem «CHECK-ARGS-NO» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "CHECK-ARGS-NO") := by
  row_intro; proj_heads
  kclose [Proj.checkArgs, Res.bind]

theorem «CHECK-ARGS-OUT» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "CHECK-ARGS-OUT") := by
  row_intro; proj_heads
  kclose [Proj.checkArgs, Res.bind]

theorem «CHECK-ARGS-OK» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "CHECK-ARGS-OK") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Proj.checkArgs, Conv.checkStep, Res.bind, Res.map]

theorem «PROJBETAJ-4-NONE» [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJBETAJ-4-NONE") := by
  row_intro; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projBeta4]

theorem «PROJBETAJ-4-SOME» [Answers.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJBETAJ-4-SOME") := by
  row_intro; answers_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine, Proj.projBeta4]

theorem «K-PROJBETA-1» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PROJBETA-1") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine]

theorem «K-PROJBETA-2» [Answers.Heads S h F] [Conv.Heads S h F] [Proj.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PROJBETA-2") := by
  row_intro; answers_heads; conv_heads; proj_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Term.pair_eq_spine]

end Rows

end Mettapedia.Languages.Lean.KernelModule
