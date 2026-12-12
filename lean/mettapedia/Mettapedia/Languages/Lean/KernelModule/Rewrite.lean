module

public import Mettapedia.Languages.Lean.KernelModule.Eqn
public import Mettapedia.Languages.Lean.KernelModule.Cong

/-!
# Rewriting by equations, and major premises

A rewriting step by the first equation that rewrites a term (`eqStep`, `eqStepAt`), the pattern an
equation sets at a major premise (`majorPat`), and the constructor application that stands for a
major premise that takes no step (`ctorFor`). Each head and each continuation the module builds
for them computes the specification's function of the same name from that point on.

The module takes the specification's matches a step at a time; the steps are named here
(`eqStepAt1`, `eqStepAt2`, `eqStepRw`, `majorPatHd`, `majorPatLast`, `ctorFor1`, `ctorFor3`,
...), each by the same cases as the specification's, and a lemma says the specification's
function is their composition (`eqStepAt_eq`, `majorPat_eq`, `ctorFor_eq`).

The host's equations are read by the head constant of the term (`eqns-for`): a term without a
head constant takes no rewriting step and has no pattern, and one with a head constant reads only
the equations of that head (`eqStep_head`, `majorPatL_eqsFor`).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Rewrite

/-- `eqStep` by the equations of `eqL` of the head constant `hd` (`eqsFor`); none when `hd` is
not a constant. -/
def eqStepHead (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (U : ℕ)
    (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List LocalDecl) (hd e : Expr) :
    Res (Expr × Expr) :=
  match hd with
  | .const c _ => eqStep ext pg E (eqsFor c eqL) U safety rec Γ e
  | _ => .no

/-- The rewriting step by the equation `df` at the universe arguments `ls` and the arguments
`args` of its match, its conditions met (`eqStepAt`). -/
def eqStepRw (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e : Expr) (df : Equation) (ls : List VLevel)
    (args : List Expr) : Res (Expr × Expr) :=
  (rec (.synth Γ ((df.lhs.instL ls).appN args) (betaN (df.lhs.instL ls) args))).bind fun T₀ =>
  (spineCong rec Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) args).bind fun T₁ =>
  (conv rec Γ T₁ T₀).bind fun _ =>
  (closeJ ext pg E U safety rec Γ (betaN (df.lhs.instL ls) args) e T₀).map fun _ =>
    ((df.rhs.instL ls).appN args, T₀)

/-- The rewriting step by the equation `df`, given whether its conditions are met
(`eqStepAt`). -/
def eqStepAt2 (b ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ)
    (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List LocalDecl) (e : Expr)
    (df : Equation) (ls : List VLevel) (args : List Expr) : Res (Expr × Expr) :=
  if b then eqStepRw ext pg E U safety rec Γ e df ls args else .no

/-- Whether a rewriting step by the equation `df` at the universe arguments `ls` is admitted:
the safety allows the equation, its sides and its type are at its universe parameters, and so are
the universe arguments (`eqStepAt`). -/
def eqStepOK (U : ℕ) (safety : DefinitionSafety) (df : Equation) (ls : List VLevel) : Bool :=
  decide (eqAllowed safety df ∧ df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧
    df.type.LevelWF df.uvars ∧ (∀ l ∈ ls, l.WF U) ∧ ls.length = df.uvars)

/-- The rewriting step by the equation `df`, from its match, if any (`eqStepAt`). -/
def eqStepAt1 (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e : Expr) (df : Equation) :
    Option (List VLevel × List Expr) → Res (Expr × Expr)
  | some (ls, args) => eqStepAt2 (eqStepOK U safety df ls) ext pg E U safety rec Γ e df ls args
  | none => .no

/-- The pattern an equation sets at a major premise, from the last argument of its left side,
if any: none at a variable (`majorPat`). -/
def majorPatLast : Option Expr → Option Expr
  | some (.bvar _) | none => none
  | some p => some p

/-- `majorPat` at an equation, from the head and the arguments of its left side under its
abstractions (`majorPat`). -/
def majorPatHd (c : Name) (args : List Expr) : Expr × List Expr → Option Expr
  | (.const c' _, pargs) =>
    if nameEqB c c' ∧ pargs.length = args.length then majorPatLast pargs.getLast? else none
  | _ => none

/-- `majorPat` at an equation (`majorPat`). -/
def majorPatDf (c : Name) (args : List Expr) (df : Equation) : Option Expr :=
  majorPatHd c args (spine (stripLams df.lhs).2 [])

/-- `majorPat` along the equations `eqL` (`majorPat`). -/
def majorPatL (c : Name) (args : List Expr) (eqL : List Equation) : Option Expr :=
  eqL.findSome? (majorPatDf c args)

/-- `majorPat` from the head and the arguments of a term: none when the head is not a
constant. -/
def majorPatHead (eqL : List Equation) (hd : Expr) (args : List Expr) : Option Expr :=
  match hd with
  | .const c _ => majorPatL c args eqL
  | _ => none

/-- Whether a term is the constant `c`, at any universe arguments (`ctorFor`). -/
def headIs (c : Name) : Expr → Bool
  | .const c' _ => nameEqB c' c
  | _ => false

/-- `ctorFor` from the head and the arguments of the reduced type of the major premise. -/
def ctorForTy (c tn : Name) (a : Expr) (r : StructRec) : Expr × List Expr → Res Expr
  | (.const tn' ls, args) =>
    if nameEqB tn' tn ∧ r.nP ≤ args.length then .ok (etaExpand tn c ls (args.take r.nP) r.nF a)
    else .no
  | _ => .no

/-- `ctorFor` at the records `r` of the constructor's structure, its conditions met. -/
def ctorFor6 (rec : Task → Res Expr) (Γ : List LocalDecl) (c tn : Name) (a : Expr)
    (r : StructRec) : Res Expr :=
  (rec (.synth Γ a a)).bind fun T => (rec (.whnfTy Γ T)).bind fun T' =>
    ctorForTy c tn a r (spine T' [])

/-- `ctorFor` from the records of the constructor's structure, if any. -/
def ctorFor5 (rec : Task → Res Expr) (Γ : List LocalDecl) (c tn : Name) (a : Expr) :
    Option StructRec → Res Expr
  | some r =>
    if nameEqB c r.ctorNm ∧ (r.nF = 0 ∨ r.nI = 0 ∧ r.isRec = false) then ctorFor6 rec Γ c tn a r
    else .no
  | none => .no

/-- `ctorFor` from the record of the pattern's head constant, if any. -/
def ctorFor3 (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) (c : Name) (a : Expr) :
    Option ConstInfo → Res Expr
  | some (.ctorInfo _ _ _ tn _ _ _ _) => ctorFor5 rec Γ c tn a (structRec? E tn)
  | _ => .no

/-- `ctorFor` from the head of the pattern. -/
def ctorFor1 (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) : Expr → Expr → Res Expr
  | .const c _, a => if headIs c (spine a []).1 then .no else ctorFor3 E rec Γ c a (E.lookup c)
  | _, _ => .no

def chkEqStep (h : Host) : HeadSpec
  | [k, f, g, e], w =>
    ∀ K Fu Γ E, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h e = some E →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (eqStep K.ext K.pg K.E K.eqL K.U K.safety (Conv.runK K Fu) Γ E)
  | _, _ => False

def chkEqStepL (h : Host) : HeadSpec
  | [ds, k, f, g, e], w =>
    ∀ Ds K Fu Γ E, Read.eqns h ds = some Ds → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h e = some E →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (eqStep K.ext K.pg K.E Ds K.U K.safety (Conv.runK K Fu) Γ E)
  | _, _ => False

/-- Rewriting by the host's equations of the head `Hd` of a term, given whether it is a constant. -/
def chkEqStepHost (h : Host) : HeadSpec
  | [b, hd, k, f, g, e], w =>
    ∀ B Hd K Fu Γ E, Read.bool b = some B → Read.expr h hd = some Hd → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h e = some E →
      B = decide (Term.tag Hd = 2) →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (eqStepHead K.ext K.pg K.E h.eqns K.U K.safety (Conv.runK K Fu) Γ Hd E)
  | _, _ => False

def chkEqStepAt (h : Host) : HeadSpec
  | [k, f, g, e, df], w =>
    ∀ K Fu Γ E Df, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h e = some E → Read.eqn h df = some Df →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (eqStepAt K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ E Df)
  | _, _ => False

def chkEqStepAt1 (h : Host) : HeadSpec
  | [o, k, f, g, e, df], w =>
    ∀ O K Fu Γ E Df, Read.opt (Read.pair Read.levels (Read.exprs h)) o = some O →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h e = some E →
      Read.eqn h df = some Df →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (eqStepAt1 K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ E Df O)
  | _, _ => False

def chkEqStepAt2 (h : Host) : HeadSpec
  | [b, k, f, g, e, df, ls, args], w =>
    ∀ B K Fu Γ E Df Ls Args, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h e = some E → Read.eqn h df = some Df →
      Read.levels ls = some Ls → Read.exprs h args = some Args →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (eqStepAt2 B K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ E Df Ls Args)
  | _, _ => False

def chkMajorPat (h : Host) : HeadSpec
  | [l, e], w =>
    ∀ L E, Read.eqns h l = some L → Read.expr h e = some E →
      Read.opt (Read.expr h) w = some (majorPat L E)
  | _, _ => False

/-- The pattern at a major premise, from the head `Hd` of the term, given if it is a constant. -/
def chkMajorPat1 (h : Host) : HeadSpec
  | [b, l, hd, args], w =>
    ∀ B L Hd Args, Read.bool b = some B → Read.eqns h l = some L → Read.expr h hd = some Hd →
      Read.exprs h args = some Args → B = decide (Term.tag Hd = 2) →
      Read.opt (Read.expr h) w = some (majorPatHead L Hd Args)
  | _, _ => False

def chkMajorPatL (h : Host) : HeadSpec
  | [l, c, args], w =>
    ∀ L C Args, Read.eqns h l = some L → Read.name h c = some C → Read.exprs h args = some Args →
      Read.opt (Read.expr h) w = some (majorPatL C Args L)
  | _, _ => False

def chkMajorPatNext (h : Host) : HeadSpec
  | [o, ds, c, args], w =>
    ∀ O Ds C Args, Read.opt (Read.expr h) o = some O → Read.eqns h ds = some Ds →
      Read.name h c = some C → Read.exprs h args = some Args →
      Read.opt (Read.expr h) w = some (O.or (majorPatL C Args Ds))
  | _, _ => False

def chkMajorPatDf (h : Host) : HeadSpec
  | [df, c, args], w =>
    ∀ Df C Args, Read.eqn h df = some Df → Read.name h c = some C → Read.exprs h args = some Args →
      Read.opt (Read.expr h) w = some (majorPatDf C Args Df)
  | _, _ => False

/-- The pattern an equation sets, from the head `Hd` of its left side, given if it is a constant. -/
def chkMajorPatDf1 (h : Host) : HeadSpec
  | [b, hd, pa, c, args], w =>
    ∀ B Hd Pa C Args, Read.bool b = some B → Read.expr h hd = some Hd → Read.exprs h pa = some Pa →
      Read.name h c = some C → Read.exprs h args = some Args → B = decide (Term.tag Hd = 2) →
      Read.opt (Read.expr h) w = some (majorPatHd C Args (Hd, Pa))
  | _, _ => False

def chkMajorPatDf2 (h : Host) : HeadSpec
  | [b, pa], w =>
    ∀ B Pa, Read.bool b = some B → Read.exprs h pa = some Pa →
      Read.opt (Read.expr h) w = some (if B then majorPatLast Pa.getLast? else none)
  | _, _ => False

def chkMajorPatDf3 (h : Host) : HeadSpec
  | [o], w =>
    ∀ O, Read.opt (Read.expr h) o = some O → Read.opt (Read.expr h) w = some (majorPatLast O)
  | _, _ => False

/-- The pattern an equation sets at its last argument, given whether that is a variable. -/
def chkMajorPatDf4 (h : Host) : HeadSpec
  | [b, p], w =>
    ∀ B P, Read.bool b = some B → Read.expr h p = some P → B = decide (Term.tag P = 0) →
      Read.opt (Read.expr h) w = some (majorPatLast (some P))
  | _, _ => False

def chkCtorFor (h : Host) : HeadSpec
  | [k, f, g, p, a], w =>
    ∀ K Fu Γ P A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h p = some P → Read.expr h a = some A →
      Read.res (Read.expr h) w = some (ctorFor K.E (Conv.runK K Fu) Γ P A)
  | _, _ => False

/-- The constructor for a major premise, from its pattern's head `Hd`, given if it is a constant. -/
def chkCtorFor1 (h : Host) : HeadSpec
  | [b, k, f, g, hd, a], w =>
    ∀ B K Fu Γ Hd A, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h hd = some Hd → Read.expr h a = some A →
      B = decide (Term.tag Hd = 2) →
      Read.res (Read.expr h) w = some (ctorFor1 K.E (Conv.runK K Fu) Γ Hd A)
  | _, _ => False

/-- Whether a head is the constant `C`, given whether it is a constant. -/
def chkCtorForSame (h : Host) : HeadSpec
  | [b, hd, c], w =>
    ∀ B Hd C, Read.bool b = some B → Read.expr h hd = some Hd → Read.name h c = some C →
      B = decide (Term.tag Hd = 2) → Read.bool w = some (headIs C Hd)
  | _, _ => False

def chkCtorFor2 (h : Host) : HeadSpec
  | [y, k, f, g, c, a], w =>
    ∀ Y K Fu Γ C A, Read.bool y = some Y → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.name h c = some C → Read.expr h a = some A →
      Read.res (Read.expr h) w =
        some (if Y then .no else ctorFor3 K.E (Conv.runK K Fu) Γ C A (K.E.lookup C))
  | _, _ => False

def chkCtorFor3 (h : Host) : HeadSpec
  | [o, k, f, g, c, a], w =>
    ∀ O K Fu Γ C A, Read.opt (Read.ci h) o = some O → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.name h c = some C → Read.expr h a = some A →
      Read.res (Read.expr h) w = some (ctorFor3 K.E (Conv.runK K Fu) Γ C A O)
  | _, _ => False

/-- The constructor for a major premise, from the record of its pattern's head, given its form. -/
def chkCtorFor4 (h : Host) : HeadSpec
  | [b, ci, k, f, g, c, a], w =>
    ∀ B Ci K Fu Γ C A, Read.bool b = some B → Read.ci h ci = some Ci → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.name h c = some C →
      Read.expr h a = some A → B = decide (Consts.tag Ci = 6) →
      Read.res (Read.expr h) w = some (ctorFor3 K.E (Conv.runK K Fu) Γ C A (some Ci))
  | _, _ => False

def chkCtorFor5 (h : Host) : HeadSpec
  | [o, k, f, g, c, tn, a], w =>
    ∀ O K Fu Γ C TN A, Read.opt (Read.structRec h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.name h c = some C →
      Read.name h tn = some TN → Read.expr h a = some A →
      Read.res (Read.expr h) w = some (ctorFor5 (Conv.runK K Fu) Γ C TN A O)
  | _, _ => False

def chkCtorFor6 (h : Host) : HeadSpec
  | [b, k, f, g, c, tn, a, sr], w =>
    ∀ B K Fu Γ C TN A Sr, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.name h c = some C → Read.name h tn = some TN →
      Read.expr h a = some A → Read.structRec h sr = some Sr →
      Read.res (Read.expr h) w = some (if B then ctorFor6 (Conv.runK K Fu) Γ C TN A Sr else .no)
  | _, _ => False

/-- The constructor for a major premise, from its reduced type's head, given if it is a constant. -/
def chkCtorFor7 (h : Host) : HeadSpec
  | [b, c, tn, a, sr, hd, args], w =>
    ∀ B C TN A Sr Hd Args, Read.bool b = some B → Read.name h c = some C →
      Read.name h tn = some TN → Read.expr h a = some A → Read.structRec h sr = some Sr →
      Read.expr h hd = some Hd → Read.exprs h args = some Args → B = decide (Term.tag Hd = 2) →
      Read.res (Read.expr h) w = some (ctorForTy C TN A Sr (Hd, Args))
  | _, _ => False

def chkCtorFor8 (h : Host) : HeadSpec
  | [b, c, tn, a, sr, ls, args], w =>
    ∀ B C TN A Sr Ls Args, Read.bool b = some B → Read.name h c = some C →
      Read.name h tn = some TN → Read.expr h a = some A → Read.structRec h sr = some Sr →
      Read.levels ls = some Ls → Read.exprs h args = some Args →
      Read.res (Read.expr h) w =
        some (if B then .ok (etaExpand TN C Ls (Args.take Sr.nP) Sr.nF A) else .no)
  | _, _ => False

/-- Rewriting by the rest of the equations. -/
def thEqStep (h : Host) : HeadSpec
  | [ds, k, f, g, e], w =>
    ∀ Ds K Fu Γ E, Read.eqns h ds = some Ds → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h e = some E →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (eqStep K.ext K.pg K.E Ds K.U K.safety (Conv.runK K Fu) Γ E)
  | _, _ => False

/-- After the type of the left side's beta-reduct in `eqStepAt`. -/
def kEqs1 (h : Host) : HeadSpec
  | [k, f, g, e, l2, r2, t2, args, bt, t0], w =>
    ∀ K Fu Γ E L2 R2 T2 Args Bt T0, Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h e = some E → Read.expr h l2 = some L2 →
      Read.expr h r2 = some R2 → Read.expr h t2 = some T2 → Read.exprs h args = some Args →
      Read.expr h bt = some Bt → Read.expr h t0 = some T0 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((spineCong (Conv.runK K Fu) Γ L2 R2 T2 Args).bind fun T1 =>
          (conv (Conv.runK K Fu) Γ T1 T0).bind fun _ =>
          (closeJ K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ Bt E T0).map fun _ =>
          (R2.appN Args, T0))
  | _, _ => False

/-- After the type of the equation's sides in `eqStepAt`. -/
def kEqs2 (h : Host) : HeadSpec
  | [k, f, g, e, r2, args, bt, t0, t1], w =>
    ∀ K Fu Γ E R2 Args Bt T0 T1, Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h e = some E → Read.expr h r2 = some R2 →
      Read.exprs h args = some Args → Read.expr h bt = some Bt → Read.expr h t0 = some T0 →
      Read.expr h t1 = some T1 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((conv (Conv.runK K Fu) Γ T1 T0).bind fun _ =>
          (closeJ K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ Bt E T0).map fun _ =>
          (R2.appN Args, T0))
  | _, _ => False

/-- After the types converted in `eqStepAt`. -/
def kEqs3 (h : Host) : HeadSpec
  | [k, f, g, e, r2, args, bt, t0, x], w =>
    ∀ K Fu Γ E R2 Args Bt T0 _X, Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h e = some E → Read.expr h r2 = some R2 →
      Read.exprs h args = some Args → Read.expr h bt = some Bt → Read.expr h t0 = some T0 →
      Read.unit x = some _X →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((closeJ K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ Bt E T0).map fun _ =>
          (R2.appN Args, T0))
  | _, _ => False

/-- After the type of the major premise in `ctorFor`. -/
def kCtorFor1 (h : Host) : HeadSpec
  | [k, f, g, c, tn, a, sr, t], w =>
    ∀ K Fu Γ C TN A Sr T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.name h c = some C → Read.name h tn = some TN → Read.expr h a = some A →
      Read.structRec h sr = some Sr → Read.expr h t = some T →
      Read.res (Read.expr h) w =
        some ((Conv.runK K Fu (.whnfTy Γ T)).bind fun T' => ctorForTy C TN A Sr (spine T' []))
  | _, _ => False

/-- After the reduced type of the major premise in `ctorFor`. -/
def kCtorFor2 (h : Host) : HeadSpec
  | [c, tn, a, sr, t2], w =>
    ∀ C TN A Sr T2, Read.name h c = some C → Read.name h tn = some TN → Read.expr h a = some A →
      Read.structRec h sr = some Sr → Read.expr h t2 = some T2 →
      Read.res (Read.expr h) w = some (ctorForTy C TN A Sr (spine T2 []))
  | _, _ => False

theorem spine_fst_ne_app : ∀ (e : Expr) (acc : List Expr) (f a : Expr), (spine e acc).1 ≠ .app f a
  | .app g b, acc, f, a => spine_fst_ne_app g (b :: acc) f a
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lam _ _, _, _, _
  | .forallE _ _, _, _, _ | .letE _ _ _, _, _, _ | .lit _, _, _, _ | .proj _ _ _, _, _, _ => nofun

theorem eqStep_head (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (U : ℕ)
    (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List LocalDecl) (e : Expr) :
    eqStep ext pg E eqL U safety rec Γ e =
      eqStepHead ext pg E eqL U safety rec Γ (spine e []).1 e := by
  have hs := headConst_spine e []
  have hna := spine_fst_ne_app e []
  unfold eqStepHead
  generalize (spine e []).1 = hd at hs hna ⊢
  cases hd with
  | const c _ => exact eqStep_eqsFor hs.symm eqL
  | app f a => exact absurd rfl (hna f a)
  | _ => exact eqStep_of_headConst_none hs.symm eqL

theorem eqStepHead_of_tag {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqL : List Equation}
    {U : ℕ} {safety : DefinitionSafety} {rec : Task → Res Expr} {Γ : List LocalDecl} {hd : Expr}
    (h : ¬Term.tag hd = 2) (e : Expr) : eqStepHead ext pg E eqL U safety rec Γ hd e = .no := by
  cases hd <;> first | rfl | exact absurd rfl h

theorem eqStepAt_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ)
    (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List LocalDecl) (e : Expr)
    (df : Equation) :
    eqStepAt ext pg E U safety rec Γ e df =
      eqStepAt1 ext pg E U safety rec Γ e df (eqMatch df e) := by
  unfold eqStepAt eqStepAt1 eqStepAt2 eqStepOK
  generalize eqMatch df e = o
  rcases o with _ | ⟨ls, args⟩
  · rfl
  · dsimp only
    split <;> split <;> first | rfl | simp_all

theorem findSome?_cons_or {α β : Type} (f : α → Option β) (a : α) (as : List α) :
    (a :: as).findSome? f = (f a).or (as.findSome? f) := by
  rw [List.findSome?_cons]
  cases f a <;> rfl

theorem majorPat_eq (eqL : List Equation) (e : Expr) :
    majorPat eqL e = majorPatHead eqL (spine e []).1 (spine e []).2 := by
  unfold majorPat
  generalize spine e [] = p
  obtain ⟨hd, args⟩ := p
  cases hd <;> rfl

theorem majorPatL_eqsFor (c : Name) (args : List Expr) (eqL : List Equation) :
    majorPatL c args (eqsFor c eqL) = majorPatL c args eqL := by
  unfold majorPatL eqsFor
  refine (findSome?_eq_filter (fun df hp => ?_) eqL).symm
  have hs := headConst_spine (stripLams df.lhs).2 []
  unfold majorPatDf
  generalize spine (stripLams df.lhs).2 [] = q at hs ⊢
  obtain ⟨hd, pargs⟩ := q
  cases hd with
  | const c' _ =>
    have hc : headConst (stripLams df.lhs).2 = some c' := hs.symm
    simp only [hc] at hp
    have hne : nameEqB c c' = false := by
      cases hq : nameEqB c c'
      · rfl
      · rw [nameEqB_iff.mp hq, nameEqB_iff.mpr rfl] at hp
        cases hp
    simp [majorPatHd, hne]
  | _ => rfl

theorem majorPatHead_of_tag {eqL : List Equation} {hd : Expr} (h : ¬Term.tag hd = 2)
    (args : List Expr) : majorPatHead eqL hd args = none := by
  cases hd <;> first | rfl | exact absurd rfl h

theorem majorPatHd_of_tag {c : Name} {args : List Expr} {hd : Expr} (h : ¬Term.tag hd = 2)
    (pargs : List Expr) : majorPatHd c args (hd, pargs) = none := by
  cases hd <;> first | rfl | exact absurd rfl h

theorem majorPatLast_some (p : Expr) :
    majorPatLast (some p) = if Term.tag p = 0 then none else some p := by
  rcases p with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> rfl

theorem ctorFor_eq (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) (p a : Expr) :
    ctorFor E rec Γ p a = ctorFor1 E rec Γ (spine p []).1 a := by
  unfold ctorFor
  generalize spine p [] = q
  obtain ⟨hd, pa⟩ := q
  cases hd with
  | const c _ =>
    generalize E.lookup c = o
    rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
  | _ => rfl

theorem ctorFor1_of_tag {E : Env} {rec : Task → Res Expr} {Γ : List LocalDecl} {hd : Expr}
    (h : ¬Term.tag hd = 2) (a : Expr) : ctorFor1 E rec Γ hd a = .no := by
  cases hd <;> first | rfl | exact absurd rfl h

theorem headIs_of_tag {c : Name} {hd : Expr} (h : ¬Term.tag hd = 2) : headIs c hd = false := by
  cases hd <;> first | rfl | exact absurd rfl h

theorem ctorFor3_of_tag {E : Env} {rec : Task → Res Expr} {Γ : List LocalDecl} {c : Name}
    {a : Expr} {ci : ConstInfo} (h : ¬Consts.tag ci = 6) :
    ctorFor3 E rec Γ c a (some ci) = .no := by
  cases ci <;> first | rfl | exact absurd rfl h

theorem ctorForTy_of_tag {c tn : Name} {a : Expr} {r : StructRec} {hd : Expr}
    (h : ¬Term.tag hd = 2) (args : List Expr) : ctorForTy c tn a r (hd, args) = .no := by
  cases hd <;> first | rfl | exact absurd rfl h

/-- The heads of `Rewrite` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  chkEqStep : S "chk.eqStep" = Rewrite.chkEqStep h
  chkEqStepL : S "chk.eqStep.l" = Rewrite.chkEqStepL h
  chkEqStepHost : S "chk.eqStep.host" = Rewrite.chkEqStepHost h
  chkEqStepAt : S "chk.eqStepAt" = Rewrite.chkEqStepAt h
  chkEqStepAt1 : S "chk.eqStepAt.1" = Rewrite.chkEqStepAt1 h
  chkEqStepAt2 : S "chk.eqStepAt.2" = Rewrite.chkEqStepAt2 h
  chkMajorPat : S "chk.majorPat" = Rewrite.chkMajorPat h
  chkMajorPat1 : S "chk.majorPat.1" = Rewrite.chkMajorPat1 h
  chkMajorPatL : S "chk.majorPat.l" = Rewrite.chkMajorPatL h
  chkMajorPatNext : S "chk.majorPat.next" = Rewrite.chkMajorPatNext h
  chkMajorPatDf : S "chk.majorPat.df" = Rewrite.chkMajorPatDf h
  chkMajorPatDf1 : S "chk.majorPat.df.1" = Rewrite.chkMajorPatDf1 h
  chkMajorPatDf2 : S "chk.majorPat.df.2" = Rewrite.chkMajorPatDf2 h
  chkMajorPatDf3 : S "chk.majorPat.df.3" = Rewrite.chkMajorPatDf3 h
  chkMajorPatDf4 : S "chk.majorPat.df.4" = Rewrite.chkMajorPatDf4 h
  chkCtorFor : S "chk.ctorFor" = Rewrite.chkCtorFor h
  chkCtorFor1 : S "chk.ctorFor.1" = Rewrite.chkCtorFor1 h
  chkCtorForSame : S "chk.ctorFor.same" = Rewrite.chkCtorForSame h
  chkCtorFor2 : S "chk.ctorFor.2" = Rewrite.chkCtorFor2 h
  chkCtorFor3 : S "chk.ctorFor.3" = Rewrite.chkCtorFor3 h
  chkCtorFor4 : S "chk.ctorFor.4" = Rewrite.chkCtorFor4 h
  chkCtorFor5 : S "chk.ctorFor.5" = Rewrite.chkCtorFor5 h
  chkCtorFor6 : S "chk.ctorFor.6" = Rewrite.chkCtorFor6 h
  chkCtorFor7 : S "chk.ctorFor.7" = Rewrite.chkCtorFor7 h
  chkCtorFor8 : S "chk.ctorFor.8" = Rewrite.chkCtorFor8 h
  thEqStep : F "th.eqStep" = Rewrite.thEqStep h
  kEqs1 : F "k.eqs.1" = Rewrite.kEqs1 h
  kEqs2 : F "k.eqs.2" = Rewrite.kEqs2 h
  kEqs3 : F "k.eqs.3" = Rewrite.kEqs3 h
  kCtorFor1 : F "k.ctorFor.1" = Rewrite.kCtorFor1 h
  kCtorFor2 : F "k.ctorFor.2" = Rewrite.kCtorFor2 h

end Rewrite

set_option hygiene false in
/-- Rewrite the heads of `Rewrite` to their specifications, and unfold those. -/
macro "rewrite_heads" : tactic => `(tactic| try simp only [
  Rewrite.Heads.chkEqStep (S := S) (h := h) (F := F),
  Rewrite.Heads.chkEqStepL (S := S) (h := h) (F := F),
  Rewrite.Heads.chkEqStepHost (S := S) (h := h) (F := F),
  Rewrite.Heads.chkEqStepAt (S := S) (h := h) (F := F),
  Rewrite.Heads.chkEqStepAt1 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkEqStepAt2 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkMajorPat (S := S) (h := h) (F := F),
  Rewrite.Heads.chkMajorPat1 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkMajorPatL (S := S) (h := h) (F := F),
  Rewrite.Heads.chkMajorPatNext (S := S) (h := h) (F := F),
  Rewrite.Heads.chkMajorPatDf (S := S) (h := h) (F := F),
  Rewrite.Heads.chkMajorPatDf1 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkMajorPatDf2 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkMajorPatDf3 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkMajorPatDf4 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorFor (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorFor1 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorForSame (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorFor2 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorFor3 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorFor4 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorFor5 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorFor6 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorFor7 (S := S) (h := h) (F := F),
  Rewrite.Heads.chkCtorFor8 (S := S) (h := h) (F := F),
  Rewrite.Heads.thEqStep (S := S) (h := h) (F := F),
  Rewrite.Heads.kEqs1 (S := S) (h := h) (F := F), Rewrite.Heads.kEqs2 (S := S) (h := h) (F := F),
  Rewrite.Heads.kEqs3 (S := S) (h := h) (F := F),
  Rewrite.Heads.kCtorFor1 (S := S) (h := h) (F := F),
  Rewrite.Heads.kCtorFor2 (S := S) (h := h) (F := F), Rewrite.chkEqStep, Rewrite.chkEqStepL,
  Rewrite.chkEqStepHost, Rewrite.chkEqStepAt, Rewrite.chkEqStepAt1, Rewrite.chkEqStepAt2,
  Rewrite.chkMajorPat, Rewrite.chkMajorPat1, Rewrite.chkMajorPatL, Rewrite.chkMajorPatNext,
  Rewrite.chkMajorPatDf, Rewrite.chkMajorPatDf1, Rewrite.chkMajorPatDf2, Rewrite.chkMajorPatDf3,
  Rewrite.chkMajorPatDf4, Rewrite.chkCtorFor, Rewrite.chkCtorFor1, Rewrite.chkCtorForSame,
  Rewrite.chkCtorFor2, Rewrite.chkCtorFor3, Rewrite.chkCtorFor4, Rewrite.chkCtorFor5,
  Rewrite.chkCtorFor6, Rewrite.chkCtorFor7, Rewrite.chkCtorFor8, Rewrite.thEqStep, Rewrite.kEqs1,
  Rewrite.kEqs2, Rewrite.kEqs3, Rewrite.kCtorFor1, Rewrite.kCtorFor2] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «EQSTEP» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEP") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «EQSTEP-L-NIL» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEP-L-NIL") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Check.eqStep, Res.findSome]

theorem «EQSTEP-L-CONS» [Answers.Heads S h F] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEP-L-CONS") := by
  row_intro; answers_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Check.eqStep, Res.findSome]

theorem «EQSTEP-L-HOST» [Term.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEP-L-HOST") := by
  row_intro; term_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.eqStep_head]

theorem «EQSTEP-HOST-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEP-HOST-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.eqStepHead, Rewrite.eqStepHead_of_tag]

theorem «EQSTEP-HOST-T» [Rewrite.Heads S h F] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "EQSTEP-HOST-T") := by
  row_intro; rewrite_heads; host_rels
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.eqStepHead, Rewrite.eqStepHead_of_tag]

theorem «TH-EQSTEP» [Answers.Heads S h F] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-EQSTEP") := by
  row_intro; answers_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «EQSTEPAT» [Eqn.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEPAT") := by
  row_intro; eqn_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.eqStepAt_eq]

theorem «EQSTEPAT-1-NONE» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEPAT-1-NONE") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.eqStepAt1, Rewrite.eqStepOK, eqAllowed]

theorem «EQSTEPAT-1-SOME»
    [Prim.Heads S] [Level.Heads S] [Term.Heads S h] [Eqn.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEPAT-1-SOME") := by
  row_intro; prim_heads; level_heads; term_heads; eqn_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.eqStepAt1, Rewrite.eqStepOK, eqAllowed]

theorem «EQSTEPAT-2-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEPAT-2-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.eqStepAt2, Rewrite.eqStepRw]

theorem «EQSTEPAT-2-T»
    [Term.Heads S h] [Tel.Heads S h] [Answers.Heads S h F] [Conv.Heads S h F]
    [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "EQSTEPAT-2-T") := by
  row_intro; term_heads; tel_heads; answers_heads; conv_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.eqStepAt2, Rewrite.eqStepRw]

theorem «K-EQS-1» [Answers.Heads S h F] [Conv.Heads S h F] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "K-EQS-1") := by
  row_intro; answers_heads; conv_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «K-EQS-2» [Answers.Heads S h F] [Conv.Heads S h F] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "K-EQS-2") := by
  row_intro; answers_heads; conv_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «K-EQS-3» [Term.Heads S h] [Answers.Heads S h F] [Cong.Heads S h F] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "K-EQS-3") := by
  row_intro; term_heads; answers_heads; cong_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «MAJORPAT» [Term.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT") := by
  row_intro; term_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPat_eq]

theorem «MAJORPAT-1-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-1-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatHead, Rewrite.majorPatHead_of_tag]

theorem «MAJORPAT-1-T» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-1-T") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatHead, Rewrite.majorPatHead_of_tag]

theorem «MAJORPAT-L-NIL» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-L-NIL") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatL, List.findSome?_nil]

theorem «MAJORPAT-L-HOST» [Rewrite.Heads S h F] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "MAJORPAT-L-HOST") := by
  row_intro; rewrite_heads; host_rels
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatL_eqsFor]

theorem «MAJORPAT-L-CONS» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-L-CONS") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatL, Rewrite.findSome?_cons_or]

theorem «MAJORPAT-NEXT-SOME» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-NEXT-SOME") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Option.some_or, Option.none_or]

theorem «MAJORPAT-NEXT-NONE» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-NEXT-NONE") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Option.some_or, Option.none_or]

theorem «MAJORPAT-DF» [Term.Heads S h] [Tel.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-DF") := by
  row_intro; term_heads; tel_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatDf]

theorem «MAJORPAT-DF-1-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-DF-1-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatHd, Rewrite.majorPatHd_of_tag]

theorem «MAJORPAT-DF-1-T» [Prim.Heads S] [Term.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-DF-1-T") := by
  row_intro; prim_heads; term_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatHd, Rewrite.majorPatHd_of_tag]

theorem «MAJORPAT-DF-2-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-DF-2-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «MAJORPAT-DF-2-T» [Tel.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-DF-2-T") := by
  row_intro; tel_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «MAJORPAT-DF-3-NONE» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-DF-3-NONE") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatLast]

theorem «MAJORPAT-DF-3-SOME» [Term.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-DF-3-SOME") := by
  row_intro; term_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «MAJORPAT-DF-4-VAR» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-DF-4-VAR") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatLast_some]

theorem «MAJORPAT-DF-4-PAT» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "MAJORPAT-DF-4-PAT") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.majorPatLast_some]

theorem «CTORFOR» [Term.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR") := by
  row_intro; term_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor_eq]

theorem «CTORFOR-1-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-1-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor1, Rewrite.ctorFor1_of_tag]

theorem «CTORFOR-1-T» [Term.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-1-T") := by
  row_intro; term_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor1, Rewrite.ctorFor1_of_tag]

theorem «CTORFOR-SAME-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-SAME-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.headIs, Rewrite.headIs_of_tag]

theorem «CTORFOR-SAME-T» [Prim.Heads S] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-SAME-T") := by
  row_intro; prim_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.headIs, Rewrite.headIs_of_tag]

theorem «CTORFOR-2-T» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-2-T") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «CTORFOR-2-F» [Consts.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-2-F") := by
  row_intro; consts_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «CTORFOR-3-NONE» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-3-NONE") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor3]

theorem «CTORFOR-3-SOME» [Consts.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-3-SOME") := by
  row_intro; consts_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «CTORFOR-4-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-4-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor3, Rewrite.ctorFor3_of_tag]

theorem «CTORFOR-4-T» [Proj.Heads S h F] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-4-T") := by
  row_intro; proj_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor3, Rewrite.ctorFor3_of_tag]

theorem «CTORFOR-5-NONE» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-5-NONE") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor5, Bool.not_eq_true']

theorem «CTORFOR-5-SOME» [Prim.Heads S] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-5-SOME") := by
  row_intro; prim_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor5, Bool.not_eq_true']

theorem «CTORFOR-6-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-6-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor6]

theorem «CTORFOR-6-T» [Answers.Heads S h F] [Conv.Heads S h F] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-6-T") := by
  row_intro; answers_heads; conv_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorFor6]

theorem «K-CTORFOR-1» [Answers.Heads S h F] [Conv.Heads S h F] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CTORFOR-1") := by
  row_intro; answers_heads; conv_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «K-CTORFOR-2» [Term.Heads S h] [Answers.Heads S h F] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CTORFOR-2") := by
  row_intro; term_heads; answers_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «CTORFOR-7-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-7-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorForTy, Rewrite.ctorForTy_of_tag]

theorem «CTORFOR-7-T» [Prim.Heads S] [Data.Heads S] [Term.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-7-T") := by
  row_intro; prim_heads; data_heads; term_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams,
    Rewrite.ctorForTy, Rewrite.ctorForTy_of_tag]

theorem «CTORFOR-8-F» [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-8-F") := by
  row_intro; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

theorem «CTORFOR-8-T» [Term.Heads S h] [Rewrite.Heads S h F] :
    ValSoundW S H (kernel_row% "CTORFOR-8-T") := by
  row_intro; term_heads; rewrite_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Term.pair_eq_spine, Tel.pair_eq_stripLams]

end Rows

end Mettapedia.Languages.Lean.KernelModule
