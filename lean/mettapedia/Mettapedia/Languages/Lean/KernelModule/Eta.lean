module

public import Mettapedia.Languages.Lean.KernelModule.Step

/-!
# Eta and proof irrelevance

Function eta (`etaJ`, `etaL`), structure eta (`etaStructJ`, `etaStructL`) and proof irrelevance
(`irrelJ`). Each head and each continuation the module builds for them computes the
specification's function of the same name from that point on.

The module takes the specification's matches a step at a time; the steps are named here (`etaJ1`,
`etaStructSp`, `etaStructL2`, `etaStructL4`, `etaStructL5`), each by the same cases as the
specification's, and a lemma says the specification's function is their composition (`etaJ_eq`,
`etaStructL_eq`). Whether structure eta applies is a test the module computes as a conjunction of
booleans (`etaStructOK`); the comparisons it then makes are those of the specification
(`etaStructAt`).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Eta

/-- Function eta, given whether each side is an abstraction (`etaJ`). -/
def etaJ1 (rec : Task → Res Expr) (Γ : List LocalDecl) : Bool → Bool → Expr → Expr → Res Expr
  | true, false, .lam A b, e => etaL rec Γ A b e
  | false, true, e, .lam A b => etaL rec Γ A b e
  | _, _, _, _ => .no

/-- The comparisons of structure eta for `e` against `c`, at the expansion `xe` of `e` and the
type `pt` of the structure at its parameters (`etaStructL`). -/
def etaStructAt (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e c xe pt : Expr) : Res Expr :=
  (rec (.synth Γ e e)).bind fun T₁ =>
  (rec (.synth Γ xe xe)).bind fun T₂ =>
  (cong ext pg E U safety rec Γ xe c).bind fun T₃ =>
  (conv rec Γ T₁ pt).bind fun _ =>
  (conv rec Γ T₂ pt).bind fun _ =>
  (conv rec Γ T₃ pt).map fun _ => pt

/-- Whether structure eta applies, for `e` against the constructor `cn` applied to `args`, at the
records `r` of the structure: the extensions are on, `cn` is the structure's constructor, the
structure has no indices and no recursive field, its parameters are among `args`, its universe arity matches,
and `e` is not
already headed by `cn` (`etaStructL`). -/
def etaStructOK (ext : Bool) (cn : Name) (e : Expr) (ls : List VLevel) (args : List Expr) (r : StructRec) : Bool :=
  decide (ext = true ∧ nameEqB cn r.ctorNm ∧ r.nI = 0 ∧ r.isRec = false ∧ r.nP ≤ args.length ∧
    ls.length = r.indU ∧ Rewrite.headIs cn (spine e []).1 = false)

/-- Structure eta at the structure `tn` and its records `r`, given whether it applies
(`etaStructL`). -/
def etaStructL5 (b ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e c : Expr) (tn : Name)
    (ls : List VLevel) (args : List Expr) (r : StructRec) : Res Expr :=
  if b then
    etaStructAt ext pg E U safety rec Γ e c (etaExpand tn r.ctorNm ls (args.take r.nP) r.nF e)
      ((Expr.const tn ls).appN (args.take r.nP))
  else .no

/-- Structure eta at the records of the structure `tn`, if any (`etaStructL`). -/
def etaStructL4 (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e c : Expr)
    (tn cn : Name) (ls : List VLevel) (args : List Expr) : Option StructRec → Res Expr
  | some r => etaStructL5 (etaStructOK ext cn e ls args r) ext pg E U safety rec Γ e c tn ls args r
  | none => .no

/-- Structure eta at the record of the head constant `cn` of `c`, if any: a constructor's
(`etaStructL`). -/
def etaStructL2 (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e c : Expr)
    (cn : Name) (ls : List VLevel) (args : List Expr) : Option ConstInfo → Res Expr
  | some (.ctorInfo _ _ _ tn _ _ _ _) =>
    etaStructL4 ext pg E U safety rec Γ e c tn cn ls args (structRec? E tn)
  | _ => .no

/-- Structure eta at the head and the arguments of `c`: a constant applied to them
(`etaStructL`). -/
def etaStructSp (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e c : Expr) :
    Expr → List Expr → Res Expr
  | .const cn ls, args => etaStructL2 ext pg E U safety rec Γ e c cn ls args (E.lookup cn)
  | _, _ => .no

def chkEtaJ (h : Host) : HeadSpec
  | [k, f, g, a, bb], w =>
    ∀ K Fu Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h bb = some B →
      Read.res (Read.expr h) w = some (etaJ (Conv.runK K Fu) Γ A B)
  | _, _ => False

def chkEtaJ1 (h : Host) : HeadSpec
  | [x, y, k, f, g, a, bb], w =>
    ∀ X Y K Fu Γ A B, Read.bool x = some X → Read.bool y = some Y → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h bb = some B → Read.res (Read.expr h) w = some (etaJ1 (Conv.runK K Fu) Γ X Y A B)
  | _, _ => False

def chkEtaL (h : Host) : HeadSpec
  | [k, f, g, ty, bd, e], w =>
    ∀ K Fu Γ At Bd E, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h ty = some At → Read.expr h bd = some Bd → Read.expr h e = some E →
      Read.res (Read.expr h) w = some (etaL (Conv.runK K Fu) Γ At Bd E)
  | _, _ => False

def chkEtaStructJ (h : Host) : HeadSpec
  | [k, f, g, a, bb], w =>
    ∀ K Fu Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h bb = some B →
      Read.res (Read.expr h) w =
        some (etaStructJ K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ A B)
  | _, _ => False

def chkEtaStructL (h : Host) : HeadSpec
  | [k, f, g, e, c], w =>
    ∀ K Fu Γ E C, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h e = some E → Read.expr h c = some C →
      Read.res (Read.expr h) w =
        some (etaStructL K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ E C)
  | _, _ => False

/-- Structure eta, given whether the head of `c` is a constant. -/
def chkEtaStructL1 (h : Host) : HeadSpec
  | [b, k, f, g, e, c, hd, args], w =>
    ∀ B K Fu Γ E C Hd Args, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h e = some E → Read.expr h c = some C →
      Read.expr h hd = some Hd → Read.exprs h args = some Args → B = decide (Term.tag Hd = 2) →
      Read.res (Read.expr h) w =
        some (etaStructSp K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ E C Hd Args)
  | _, _ => False

def chkEtaStructL2 (h : Host) : HeadSpec
  | [o, k, f, g, e, c, cn, ls, args], w =>
    ∀ O K Fu Γ E C Cn Ls Args, Read.opt (Read.ci h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h e = some E →
      Read.expr h c = some C → Read.name h cn = some Cn → Read.levels ls = some Ls →
      Read.exprs h args = some Args →
      Read.res (Read.expr h) w =
        some (etaStructL2 K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ E C Cn Ls Args O)
  | _, _ => False

/-- Structure eta at the record of the head constant, given whether it is a constructor's. -/
def chkEtaStructL3 (h : Host) : HeadSpec
  | [b, ci, k, f, g, e, c, cn, ls, args], w =>
    ∀ B Ci K Fu Γ E C Cn Ls Args, Read.bool b = some B → Read.ci h ci = some Ci →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h e = some E →
      Read.expr h c = some C → Read.name h cn = some Cn → Read.levels ls = some Ls →
      Read.exprs h args = some Args → B = decide (Consts.tag Ci = 6) →
      Read.res (Read.expr h) w =
        some (etaStructL2 K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ E C Cn Ls Args (some Ci))
  | _, _ => False

def chkEtaStructL4 (h : Host) : HeadSpec
  | [o, k, f, g, e, c, tn, cn, ls, args], w =>
    ∀ O K Fu Γ E C TN Cn Ls Args, Read.opt (Read.structRec h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h e = some E →
      Read.expr h c = some C → Read.name h tn = some TN → Read.name h cn = some Cn →
      Read.levels ls = some Ls → Read.exprs h args = some Args →
      Read.res (Read.expr h) w =
        some (etaStructL4 K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ E C TN Cn Ls Args O)
  | _, _ => False

def chkEtaStructL5 (h : Host) : HeadSpec
  | [b, k, f, g, e, c, tn, ls, args, sr], w =>
    ∀ B K Fu Γ E C TN Ls Args Sr, Read.bool b = some B → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h e = some E →
      Read.expr h c = some C → Read.name h tn = some TN → Read.levels ls = some Ls →
      Read.exprs h args = some Args → Read.structRec h sr = some Sr →
      Read.res (Read.expr h) w =
        some (etaStructL5 B K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ E C TN Ls Args Sr)
  | _, _ => False

/-- Early proof irrelevance with `Step.synthHeads` as its fallback (`synthIrrel`). -/
def chkIrrelOrElse (h : Host) : HeadSpec
  | [k, f, c, g, e1, e2], w =>
    ∀ K Fu C Γ E1 E2, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h e1 = some E1 → Read.expr h e2 = some E2 →
      Read.res (Read.expr h) w =
        some (irrelOrElse K.U (Conv.runK K Fu) Γ E1 E2 fun _ =>
          Step.synthHeads K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
            (Step.tailAtK K Fu C) Γ E1 E2)
  | _, _ => False

/-- Early proof irrelevance, given `mayBeProof e1`. -/
def chkIrrelOrElse1 (h : Host) : HeadSpec
  | [m, k, f, c, g, e1, e2], w =>
    ∀ M K Fu C Γ E1 E2, Read.bool m = some M → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h e1 = some E1 →
      Read.expr h e2 = some E2 →
      Read.res (Read.expr h) w =
        some (if M then
          (Conv.runK K Fu (.synth Γ E1 E1)).bindElse
            (fun p =>
              (isProp K.U (Conv.runK K Fu) Γ p).bindElse
                (fun _ =>
                  (Conv.runK K Fu (.synth Γ E2 E2)).bind fun p' =>
                  (conv (Conv.runK K Fu) Γ p' p).map fun _ => p)
                fun _ =>
                  Step.synthHeads K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
                    (Step.tailAtK K Fu C) Γ E1 E2)
            fun _ =>
              Step.synthHeads K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
                (Step.tailAtK K Fu C) Γ E1 E2
        else
          Step.synthHeads K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
            (Step.tailAtK K Fu C) Γ E1 E2)
  | _, _ => False

/-- After the type of `e` in `etaL`. -/
def kEta1 (h : Host) : HeadSpec
  | [k, f, g, ty, bd, e, t], w =>
    ∀ K Fu Γ At Bd E T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h ty = some At → Read.expr h bd = some Bd → Read.expr h e = some E →
      Read.expr h t = some T →
      Read.res (Read.expr h) w =
        some ((toPi (Conv.runK K Fu) Γ T).bind fun AB =>
          (conv (Conv.runK K Fu) Γ (.forallE AB.1 AB.2) (.forallE At AB.2)).bind fun _ =>
          (Conv.runK K Fu (.synth Γ (.lam At Bd) (.lam At (.app E.lift (.bvar 0))))).bind fun T₁ =>
            (conv (Conv.runK K Fu) Γ T₁ (.forallE At AB.2)).map fun _ => .forallE At AB.2)
  | _, _ => False

/-- After the product the type of `e` converts to in `etaL`. -/
def kEta2 (h : Host) : HeadSpec
  | [k, f, g, ty, bd, e, p], w =>
    ∀ K Fu Γ At Bd E P, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h ty = some At → Read.expr h bd = some Bd → Read.expr h e = some E →
      Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.expr h) w =
        some ((conv (Conv.runK K Fu) Γ (.forallE P.1 P.2) (.forallE At P.2)).bind fun _ =>
          (Conv.runK K Fu (.synth Γ (.lam At Bd) (.lam At (.app E.lift (.bvar 0))))).bind fun T₁ =>
            (conv (Conv.runK K Fu) Γ T₁ (.forallE At P.2)).map fun _ => .forallE At P.2)
  | _, _ => False

/-- After the comparison of the domains in `etaL`. -/
def kEta3 (h : Host) : HeadSpec
  | [k, f, g, ty, bd, e, b1, x], w =>
    ∀ K Fu Γ At Bd E B1 _X, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h ty = some At → Read.expr h bd = some Bd → Read.expr h e = some E →
      Read.expr h b1 = some B1 → Read.unit x = some _X →
      Read.res (Read.expr h) w =
        some ((Conv.runK K Fu (.synth Γ (.lam At Bd) (.lam At (.app E.lift (.bvar 0))))).bind fun
          T₁ => (conv (Conv.runK K Fu) Γ T₁ (.forallE At B1)).map fun _ => .forallE At B1)
  | _, _ => False

/-- After the type of the abstraction in `etaL`. -/
def kEta4 (h : Host) : HeadSpec
  | [k, f, g, ty, b1, t1], w =>
    ∀ K Fu Γ At B1 T1, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h ty = some At → Read.expr h b1 = some B1 → Read.expr h t1 = some T1 →
      Read.res (Read.expr h) w =
        some ((conv (Conv.runK K Fu) Γ T1 (.forallE At B1)).map fun _ => .forallE At B1)
  | _, _ => False

/-- Structure eta with the sides swapped in `etaStructJ`. -/
def thEtaStruct (h : Host) : HeadSpec
  | [k, f, g, a, bb], w =>
    ∀ K Fu Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h bb = some B →
      Read.res (Read.expr h) w =
        some (etaStructL K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ A B)
  | _, _ => False

/-- After the type of `e` in `etaStructL`. -/
def kEtaS1 (h : Host) : HeadSpec
  | [k, f, g, xe, c, pt, t1], w =>
    ∀ K Fu Γ XE C PT T1, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h xe = some XE → Read.expr h c = some C → Read.expr h pt = some PT →
      Read.expr h t1 = some T1 →
      Read.res (Read.expr h) w =
        some ((Conv.runK K Fu (.synth Γ XE XE)).bind fun T₂ =>
          (cong K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ XE C).bind fun T₃ =>
          (conv (Conv.runK K Fu) Γ T1 PT).bind fun _ =>
          (conv (Conv.runK K Fu) Γ T₂ PT).bind fun _ =>
          (conv (Conv.runK K Fu) Γ T₃ PT).map fun _ => PT)
  | _, _ => False

/-- After the type of the expansion in `etaStructL`. -/
def kEtaS2 (h : Host) : HeadSpec
  | [k, f, g, xe, c, pt, t1, t2], w =>
    ∀ K Fu Γ XE C PT T1 T2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h xe = some XE → Read.expr h c = some C → Read.expr h pt = some PT →
      Read.expr h t1 = some T1 → Read.expr h t2 = some T2 →
      Read.res (Read.expr h) w =
        some ((cong K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ XE C).bind fun T₃ =>
          (conv (Conv.runK K Fu) Γ T1 PT).bind fun _ =>
          (conv (Conv.runK K Fu) Γ T2 PT).bind fun _ =>
          (conv (Conv.runK K Fu) Γ T₃ PT).map fun _ => PT)
  | _, _ => False

/-- After the comparison of the expansion with `c` in `etaStructL`. -/
def kEtaS3 (h : Host) : HeadSpec
  | [k, f, g, pt, t1, t2, t3], w =>
    ∀ K Fu Γ PT T1 T2 T3, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h pt = some PT → Read.expr h t1 = some T1 → Read.expr h t2 = some T2 →
      Read.expr h t3 = some T3 →
      Read.res (Read.expr h) w =
        some ((conv (Conv.runK K Fu) Γ T1 PT).bind fun _ =>
          (conv (Conv.runK K Fu) Γ T2 PT).bind fun _ =>
          (conv (Conv.runK K Fu) Γ T3 PT).map fun _ => PT)
  | _, _ => False

/-- After the first conversion in `etaStructL`. -/
def kEtaS4 (h : Host) : HeadSpec
  | [k, f, g, pt, t2, t3, x], w =>
    ∀ K Fu Γ PT T2 T3 _X, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h pt = some PT → Read.expr h t2 = some T2 → Read.expr h t3 = some T3 →
      Read.unit x = some _X →
      Read.res (Read.expr h) w =
        some ((conv (Conv.runK K Fu) Γ T2 PT).bind fun _ =>
          (conv (Conv.runK K Fu) Γ T3 PT).map fun _ => PT)
  | _, _ => False

/-- After the second conversion in `etaStructL`. -/
def kEtaS5 (h : Host) : HeadSpec
  | [k, f, g, pt, t3, x], w =>
    ∀ K Fu Γ PT T3 _X, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h pt = some PT → Read.expr h t3 = some T3 → Read.unit x = some _X →
      Read.res (Read.expr h) w = some ((conv (Conv.runK K Fu) Γ T3 PT).map fun _ => PT)
  | _, _ => False

/-- After the type of the first side in `irrelOrElse`. -/
def kIrrelO1 (h : Host) : HeadSpec
  | [k, f, c, g, e1, e2, p], w =>
    ∀ K Fu C Γ E1 E2 P, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h e1 = some E1 → Read.expr h e2 = some E2 →
      Read.expr h p = some P →
      Read.res (Read.expr h) w =
        some ((isProp K.U (Conv.runK K Fu) Γ P).bindElse
          (fun _ =>
            (Conv.runK K Fu (.synth Γ E2 E2)).bind fun P₂ =>
            (conv (Conv.runK K Fu) Γ P₂ P).map fun _ => P)
          fun _ =>
            Step.synthHeads K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
              (Step.tailAtK K Fu C) Γ E1 E2)
  | _, _ => False

/-- After the check that the type is a proposition in `irrelJ`. -/
def kIrrel2 (h : Host) : HeadSpec
  | [k, f, g, e2, p, x], w =>
    ∀ K Fu Γ E2 P _X, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h e2 = some E2 → Read.expr h p = some P → Read.unit x = some _X →
      Read.res (Read.expr h) w =
        some ((Conv.runK K Fu (.synth Γ E2 E2)).bind fun P₂ =>
          (conv (Conv.runK K Fu) Γ P₂ P).map fun _ => P)
  | _, _ => False

/-- After the type of the second side in `irrelJ`. -/
def kIrrel3 (h : Host) : HeadSpec
  | [k, f, g, p, p2], w =>
    ∀ K Fu Γ P P2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h p = some P → Read.expr h p2 = some P2 →
      Read.res (Read.expr h) w = some ((conv (Conv.runK K Fu) Γ P2 P).map fun _ => P)
  | _, _ => False

theorem etaJ_eq (rec : Task → Res Expr) (Γ : List LocalDecl) (a b : Expr) :
    etaJ rec Γ a b = etaJ1 rec Γ (decide (Term.tag a = 4)) (decide (Term.tag b = 4)) a b := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
    rcases b with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> rfl

theorem etaStructL_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ)
    (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List LocalDecl) (e c : Expr) :
    etaStructL ext pg E U safety rec Γ e c =
      etaStructSp ext pg E U safety rec Γ e c (spine c []).1 (spine c []).2 := by
  unfold etaStructL etaStructSp
  generalize spine c [] = p
  obtain ⟨Hd, args⟩ := p
  cases Hd with
  | const cn ls =>
    dsimp only
    unfold etaStructL2
    generalize E.lookup cn = o
    rcases o with _ | ci
    · rfl
    · cases ci with
      | ctorInfo _ _ _ tn _ _ _ _ =>
        dsimp only
        unfold etaStructL4 etaStructL5 etaStructOK etaStructAt
        generalize structRec? E tn = o
        rcases o with _ | r
        · rfl
        · dsimp only
          have hhead : Check.headIsConstNamed cn (spine e []).1 =
              Rewrite.headIs cn (spine e []).1 := by
            cases (spine e []).1 <;> rfl
          rw [hhead]
          by_cases hP : ext = true ∧ nameEqB cn r.ctorNm = true ∧ r.nI = 0 ∧ r.isRec = false ∧
              r.nP ≤ args.length ∧ ls.length = r.indU ∧ Rewrite.headIs cn (spine e []).1 = false
          · rw [ite_eq_left hP, ite_eq_left (decide_eq_true hP)]
          · rw [ite_eq_right hP, ite_eq_right fun hd => hP (of_decide_eq_true hd)]
      | _ => rfl
  | _ => rfl

theorem etaStructSp_of_tag {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {U : ℕ}
    {safety : DefinitionSafety} {rec : Task → Res Expr} {Γ : List LocalDecl}
    {e c Hd : Expr} {args : List Expr} (h : ¬Term.tag Hd = 2) :
    etaStructSp ext pg E U safety rec Γ e c Hd args = .no := by
  cases Hd <;> first | rfl | exact absurd rfl h

theorem etaStructL2_of_tag {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {U : ℕ}
    {safety : DefinitionSafety} {rec : Task → Res Expr} {Γ : List LocalDecl}
    {e c : Expr} {cn : Name} {ls : List VLevel} {args : List Expr} {ci : ConstInfo}
    (h : ¬Consts.tag ci = 6) :
    etaStructL2 ext pg E U safety rec Γ e c cn ls args (some ci) = .no := by
  cases ci <;> first | rfl | exact absurd rfl h

/-- The heads of `Eta` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  chkEtaJ : S "chk.etaJ" = Eta.chkEtaJ h
  chkEtaJ1 : S "chk.etaJ.1" = Eta.chkEtaJ1 h
  chkEtaL : S "chk.etaL" = Eta.chkEtaL h
  chkEtaStructJ : S "chk.etaStructJ" = Eta.chkEtaStructJ h
  chkEtaStructL : S "chk.etaStructL" = Eta.chkEtaStructL h
  chkEtaStructL1 : S "chk.etaStructL.1" = Eta.chkEtaStructL1 h
  chkEtaStructL2 : S "chk.etaStructL.2" = Eta.chkEtaStructL2 h
  chkEtaStructL3 : S "chk.etaStructL.3" = Eta.chkEtaStructL3 h
  chkEtaStructL4 : S "chk.etaStructL.4" = Eta.chkEtaStructL4 h
  chkEtaStructL5 : S "chk.etaStructL.5" = Eta.chkEtaStructL5 h
  chkIrrelOrElse : S "chk.irrelOrElse" = Eta.chkIrrelOrElse h
  chkIrrelOrElse1 : S "chk.irrelOrElse.1" = Eta.chkIrrelOrElse1 h
  kEta1 : F "k.eta.1" = Eta.kEta1 h
  kEta2 : F "k.eta.2" = Eta.kEta2 h
  kEta3 : F "k.eta.3" = Eta.kEta3 h
  kEta4 : F "k.eta.4" = Eta.kEta4 h
  thEtaStruct : F "th.etaStruct" = Eta.thEtaStruct h
  kEtaS1 : F "k.etaS.1" = Eta.kEtaS1 h
  kEtaS2 : F "k.etaS.2" = Eta.kEtaS2 h
  kEtaS3 : F "k.etaS.3" = Eta.kEtaS3 h
  kEtaS4 : F "k.etaS.4" = Eta.kEtaS4 h
  kEtaS5 : F "k.etaS.5" = Eta.kEtaS5 h
  kIrrelO1 : F "k.irrelO.1" = Eta.kIrrelO1 h
  kIrrel2 : F "k.irrel.2" = Eta.kIrrel2 h
  kIrrel3 : F "k.irrel.3" = Eta.kIrrel3 h

end Eta

set_option hygiene false in
/-- Rewrite the heads of `Eta` to their specifications, and unfold those. -/
macro "eta_heads" : tactic => `(tactic| try simp only [
  Eta.Heads.chkEtaJ (S := S) (h := h) (F := F), Eta.Heads.chkEtaJ1 (S := S) (h := h) (F := F),
  Eta.Heads.chkEtaL (S := S) (h := h) (F := F),
  Eta.Heads.chkEtaStructJ (S := S) (h := h) (F := F),
  Eta.Heads.chkEtaStructL (S := S) (h := h) (F := F),
  Eta.Heads.chkEtaStructL1 (S := S) (h := h) (F := F),
  Eta.Heads.chkEtaStructL2 (S := S) (h := h) (F := F),
  Eta.Heads.chkEtaStructL3 (S := S) (h := h) (F := F),
  Eta.Heads.chkEtaStructL4 (S := S) (h := h) (F := F),
  Eta.Heads.chkEtaStructL5 (S := S) (h := h) (F := F),
  Eta.Heads.chkIrrelOrElse (S := S) (h := h) (F := F),
  Eta.Heads.chkIrrelOrElse1 (S := S) (h := h) (F := F),
  Eta.Heads.kEta1 (S := S) (h := h) (F := F),
  Eta.Heads.kEta2 (S := S) (h := h) (F := F), Eta.Heads.kEta3 (S := S) (h := h) (F := F),
  Eta.Heads.kEta4 (S := S) (h := h) (F := F), Eta.Heads.thEtaStruct (S := S) (h := h) (F := F),
  Eta.Heads.kEtaS1 (S := S) (h := h) (F := F), Eta.Heads.kEtaS2 (S := S) (h := h) (F := F),
  Eta.Heads.kEtaS3 (S := S) (h := h) (F := F), Eta.Heads.kEtaS4 (S := S) (h := h) (F := F),
  Eta.Heads.kEtaS5 (S := S) (h := h) (F := F), Eta.Heads.kIrrelO1 (S := S) (h := h) (F := F),
  Eta.Heads.kIrrel2 (S := S) (h := h) (F := F), Eta.Heads.kIrrel3 (S := S) (h := h) (F := F),
  Eta.chkEtaJ, Eta.chkEtaJ1, Eta.chkEtaL, Eta.chkEtaStructJ, Eta.chkEtaStructL,
  Eta.chkEtaStructL1, Eta.chkEtaStructL2, Eta.chkEtaStructL3, Eta.chkEtaStructL4,
  Eta.chkEtaStructL5, Eta.chkIrrelOrElse, Eta.chkIrrelOrElse1, Eta.kEta1, Eta.kEta2, Eta.kEta3,
  Eta.kEta4, Eta.thEtaStruct, Eta.kEtaS1, Eta.kEtaS2, Eta.kEtaS3, Eta.kEtaS4, Eta.kEtaS5,
  Eta.kIrrelO1, Eta.kIrrel2, Eta.kIrrel3] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «ETAJ» [Term.Heads S h] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETAJ") := by
  row_intro; term_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaJ_eq]

theorem «ETAJ-1-BOTH» [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETAJ-1-BOTH") := by
  row_intro; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaJ1]

theorem «ETAJ-1-LEFT» [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETAJ-1-LEFT") := by
  row_intro; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaJ1]

theorem «ETAJ-1-RIGHT» [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETAJ-1-RIGHT") := by
  row_intro; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaJ1]

theorem «ETAJ-1-NEITHER» [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETAJ-1-NEITHER") := by
  row_intro; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaJ1]

theorem «ETAL» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETAL") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Check.etaL]

theorem «K-ETA-1» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ETA-1") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «K-ETA-2» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ETA-2") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «K-ETA-3» [Term.Heads S h] [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ETA-3") := by
  row_intro; term_heads; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «K-ETA-4» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ETA-4") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «ETASTRUCTJ» [Answers.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTJ") := by
  row_intro; answers_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Check.etaStructJ]

theorem «TH-ETASTRUCT» [Answers.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-ETASTRUCT") := by
  row_intro; answers_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «ETASTRUCTL» [Term.Heads S h] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL") := by
  row_intro; term_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructL_eq]

theorem «ETASTRUCTL-1-OTHER» [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-1-OTHER") := by
  row_intro; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructSp, Eta.etaStructSp_of_tag]

theorem «ETASTRUCTL-1-CONST» [Consts.Heads S h] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-1-CONST") := by
  row_intro; consts_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructSp, Eta.etaStructSp_of_tag]

theorem «ETASTRUCTL-2-NONE» [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-2-NONE") := by
  row_intro; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructL2]

theorem «ETASTRUCTL-2-SOME» [Consts.Heads S h] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-2-SOME") := by
  row_intro; consts_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructL2]

theorem «ETASTRUCTL-3-F» [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-3-F") := by
  row_intro; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructL2, Eta.etaStructL2_of_tag]

theorem «ETASTRUCTL-3-T» [Proj.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-3-T") := by
  row_intro; proj_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructL2, Eta.etaStructL2_of_tag]

theorem «ETASTRUCTL-4-NONE» [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-4-NONE") := by
  row_intro; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructL4, Eta.etaStructOK]

theorem «ETASTRUCTL-4-SOME» [Prim.Heads S] [Data.Heads S] [Level.Heads S] [Term.Heads S h] [Rewrite.Heads S h F]
    [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-4-SOME") := by
  row_intro; prim_heads; data_heads; level_heads; term_heads; rewrite_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructL4, Eta.etaStructOK]

theorem «ETASTRUCTL-5-F» [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-5-F") := by
  row_intro; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructL5, Eta.etaStructAt]

theorem «ETASTRUCTL-5-T»
    [Term.Heads S h] [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "ETASTRUCTL-5-T") := by
  row_intro; term_heads; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine,
    Eta.etaStructL5, Eta.etaStructAt]

theorem «K-ETAS-1» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ETAS-1") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «K-ETAS-2» [Answers.Heads S h F] [Cong.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ETAS-2") := by
  row_intro; answers_heads; cong_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «K-ETAS-3» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ETAS-3") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «K-ETAS-4» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ETAS-4") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «K-ETAS-5» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ETAS-5") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «IRRELORELSE» [Term.Heads S h] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "IRRELORELSE") := by
  row_intro; term_heads; eta_heads
  kclose [Check.irrelOrElse]

theorem «IRRELORELSE-1-F» [Answers.Heads S h F] [Step.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "IRRELORELSE-1-F") := by
  row_intro; answers_heads; step_heads; eta_heads
  kclose []

theorem «IRRELORELSE-1-T»
    [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "IRRELORELSE-1-T") := by
  row_intro; answers_heads; conv_heads; step_heads; eta_heads
  kclose [Res.bindElse]

theorem «K-IRRELO-1»
    [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-IRRELO-1") := by
  row_intro; answers_heads; conv_heads; step_heads; eta_heads
  kclose [Res.bindElse]

theorem «K-IRREL-2» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-IRREL-2") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «K-IRREL-3» [Answers.Heads S h F] [Conv.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "K-IRREL-3") := by
  row_intro; answers_heads; conv_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Term.pair_eq_spine]

theorem «TH-SS-IRREL-T» [Answers.Heads S h F] [Step.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-SS-IRREL-T") := by
  row_intro; answers_heads; step_heads; eta_heads
  kclose [Step.synthIrrel]

theorem «TH-SS-IRREL-F» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-SS-IRREL-F") := by
  row_intro; answers_heads; step_heads
  kclose [Step.synthIrrel]

theorem «TH-SS-ETA» [Answers.Heads S h F] [Step.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-SS-ETA") := by
  row_intro; answers_heads; step_heads; eta_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.synthEta]

theorem «TH-SS-ETASTRUCT» [Answers.Heads S h F] [Step.Heads S h F] [Eta.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-SS-ETASTRUCT") := by
  row_intro; answers_heads; step_heads; eta_heads
  kclose [Step.synthEtaStruct]

end Rows

end Mettapedia.Languages.Lean.KernelModule
