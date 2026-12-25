module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.EmptyRootConversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.StrongNormalization.Renaming
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.Completeness
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NormalizingLift

/-!
# Typed terms have normal forms

The algorithmic equality reduces a term to weak-head normal form and goes on
with its parts. A derivation that a term is equal to itself therefore visits
all parts of a normal form of the term. It compares a function by applying it
to a fresh variable and a pair by its projections. From normal forms of these
a normal form of the function or of the pair is obtained.

So if the algorithm is complete for a rule package without root computation,
every typed term reduces to one in which no abstraction is applied and no
pair is projected.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace TypedEquality
namespace StrongNormalization

open Normalization

variable {Head : Type} {R : Rules Head} {n m : Nat}

/-! ## Normal terms -/

def isAbstraction : Tm Head n → Bool
  | .lam _ => true
  | _ => false

def isTuple : Tm Head n → Bool
  | .pair _ _ => true
  | _ => false

/-- No abstraction is applied in the term, and no pair is projected. -/
def betaNormal : {n : Nat} → Tm Head n → Bool
  | _, .var _ | _, .const _ | _, .head _ => true
  | _, .pi A B | _, .sigma A B => betaNormal A && betaNormal B
  | _, .pair a b => betaNormal a && betaNormal b
  | _, .id A a b => betaNormal A && (betaNormal a && betaNormal b)
  | _, .lam b | _, .refl b => betaNormal b
  | _, .app f a => (betaNormal f && !isAbstraction f) && betaNormal a
  | _, .fst p | _, .snd p => betaNormal p && !isTuple p

theorem betaNormal_rename (ρ : Ren n m) (t : Tm Head n) :
    betaNormal (Presentation.rename ρ t) = betaNormal t := by
  have lam {k l : Nat} (ρ : Ren k l) (t : Tm Head k) :
      isAbstraction (Presentation.rename ρ t) = isAbstraction t := by cases t <;> rfl
  have pair {k l : Nat} (ρ : Ren k l) (t : Tm Head k) :
      isTuple (Presentation.rename ρ t) = isTuple t := by cases t <;> rfl
  induction t generalizing m <;> simp only [Presentation.rename, betaNormal, *]

theorem betaNormal_mapHead {K : Type} (f : Head → K) (t : Tm Head n) :
    betaNormal (t.mapHead f) = betaNormal t := by
  have lam {k : Nat} (t : Tm Head k) : isAbstraction (t.mapHead f) = isAbstraction t := by
    cases t <;> rfl
  have pair {k : Nat} (t : Tm Head k) : isTuple (t.mapHead f) = isTuple t := by cases t <;> rfl
  induction t <;> simp only [Tm.mapHead, betaNormal, *]

/-- Reduction without a change of heads is reduction. -/
theorem ReducesStar.steps {t u : Tm Head n} (go : ReducesStar R t u) :
    ConversionCoherence.StepStar R t u := by
  induction go with
  | refl => exact .refl
  | tail _ step ih =>
      refine ih.tail ?_
      simpa only [Tm.mapHead_id] using StepCore.mapHead (targetEq := R.headEq)
        (targetRoot := R.computation) (fun h => h) (fun h => h.elim)
        (fun h => by simpa only [Tm.mapHead_id] using h) step

variable (empty : R.computation = RootComputation.empty)

include empty

/-- A step of a normal term changes one head to an equal one. -/
theorem betaNormal.head_step {headEq : Head → Head → Prop} {t u : Tm Head n}
    (normal : betaNormal t) (step : StepCore R.computation headEq t u) :
    ∃ h h', headEq h h' ∧ (h = h' → u = t) := by
  have inside {k m : Nat} {x y : Tm Head k} (f : Tm Head k → Tm Head m)
      (h : ∃ h h', headEq h h' ∧ (h = h' → y = x)) :
      ∃ h h', headEq h h' ∧ (h = h' → f y = f x) := by
    obtain ⟨h, h', e, same⟩ := h
    exact ⟨h, h', e, fun eq => congrArg f (same eq)⟩
  induction step with
  | root r => rw [empty] at r; exact r.elim
  | head e => exact ⟨_, _, e, fun eq => congrArg Tm.head eq.symm⟩
  | betaPi | betaSigmaFst | betaSigmaSnd =>
      simp [betaNormal, isAbstraction, isTuple] at normal
  | @congIdTy _ _ _ a b _ ih =>
      exact inside (.id · a b) (ih (Bool.and_eq_true_iff.mp normal).1)
  | @congIdLeft _ A _ _ b _ ih =>
      exact inside (.id A · b) (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp normal).2).1)
  | @congIdRight _ A a _ _ _ ih =>
      exact inside (.id A a ·) (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp normal).2).2)
  | @congAppFun _ _ _ a _ ih =>
      exact inside (.app · a) (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp normal).1).1)
  | congLam _ ih => exact inside .lam (ih normal)
  | congRefl _ ih => exact inside .refl (ih normal)
  | @congPiDom _ _ _ B _ ih => exact inside (.pi · B) (ih (Bool.and_eq_true_iff.mp normal).1)
  | @congSigmaDom _ _ _ B _ ih =>
      exact inside (.sigma · B) (ih (Bool.and_eq_true_iff.mp normal).1)
  | @congPairFst _ _ _ b _ ih => exact inside (.pair · b) (ih (Bool.and_eq_true_iff.mp normal).1)
  | congFst _ ih => exact inside .fst (ih (Bool.and_eq_true_iff.mp normal).1)
  | congSnd _ ih => exact inside .snd (ih (Bool.and_eq_true_iff.mp normal).1)
  | @congPiCod _ A _ _ _ ih => exact inside (.pi A ·) (ih (Bool.and_eq_true_iff.mp normal).2)
  | @congSigmaCod _ A _ _ _ ih =>
      exact inside (.sigma A ·) (ih (Bool.and_eq_true_iff.mp normal).2)
  | @congPairSnd _ a _ _ _ ih => exact inside (.pair a ·) (ih (Bool.and_eq_true_iff.mp normal).2)
  | @congAppArg _ g _ _ _ ih => exact inside (.app g ·) (ih (Bool.and_eq_true_iff.mp normal).2)

/-- A normal term does not reduce. -/
theorem betaNormal.stuck {t u : Tm Head n} (normal : betaNormal t) : ¬ Reduces R t u := fun step =>
  have ⟨_, _, impossible, _⟩ := betaNormal.head_step empty normal step
  impossible

theorem betaNormal.steps {t u : Tm Head n} (normal : betaNormal t) (steps : ReducesStar R t u) :
    u = t := by
  induction steps with
  | refl => rfl
  | tail _ step ih => exact absurd (ih ▸ step) (betaNormal.stuck empty normal)

/-- Convertible normal terms are equal once one head is chosen for all that
are equal to it. -/
theorem normal_unique (choose : Head → Head) (one : ∀ {h h'}, R.headEq h h' → choose h = choose h')
    {t u : Tm Head n} (ht : betaNormal t) (hu : betaNormal u)
    (same : Conv R.headEq t u R.computation) : t.mapHead choose = u.mapHead choose := by
  let exact_ : Rules Head := { R with headEq := Eq }
  have moved : Conv exact_.headEq (t.mapHead choose) (u.mapHead choose) exact_.computation := by
    clear ht hu
    induction same with
    | rel a b step =>
        exact .rel _ _
          (StepCore.mapHead choose one (fun h => by rw [empty] at h; exact h.elim) step)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ first second => exact .trans _ _ _ first second
  have fixed {a b : Tm Head n} (normal : betaNormal a)
      (go : ConversionCoherence.StepStar exact_ a b) : b = a := by
    induction go with
    | refl => rfl
    | tail _ step ih =>
        obtain ⟨_, _, eq, same⟩ := betaNormal.head_step (R := R) empty normal (ih ▸ step)
        exact same eq
  obtain ⟨w, left, right⟩ :=
    EmptyRootConversion.churchRosser exact_ empty ⟨fun _ _ h => h.symm⟩ moved
  exact (fixed ((betaNormal_mapHead choose t).trans ht) left).symm.trans
    (fixed ((betaNormal_mapHead choose u).trans hu) right)

omit empty in
/-- A term that does not reduce is normal. -/
theorem betaNormal_of_stuck {t : Tm Head n} (stuck : ∀ u, ¬ Reduces R t u) : betaNormal t := by
  induction t with
  | var | const | head => rfl
  | pi A B hA hB =>
      exact Bool.and_eq_true_iff.mpr ⟨hA fun _ s => stuck _ (.congPiDom s),
        hB fun _ s => stuck _ (.congPiCod s)⟩
  | sigma A B hA hB =>
      exact Bool.and_eq_true_iff.mpr ⟨hA fun _ s => stuck _ (.congSigmaDom s),
        hB fun _ s => stuck _ (.congSigmaCod s)⟩
  | id A a b hA ha hb =>
      exact Bool.and_eq_true_iff.mpr ⟨hA fun _ s => stuck _ (.congIdTy s),
        Bool.and_eq_true_iff.mpr ⟨ha fun _ s => stuck _ (.congIdLeft s),
          hb fun _ s => stuck _ (.congIdRight s)⟩⟩
  | lam b hb => exact hb fun _ s => stuck _ (.congLam s)
  | refl b hb => exact hb fun _ s => stuck _ (.congRefl s)
  | pair a b ha hb =>
      exact Bool.and_eq_true_iff.mpr ⟨ha fun _ s => stuck _ (.congPairFst s),
        hb fun _ s => stuck _ (.congPairSnd s)⟩
  | app f a hf ha =>
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨hf fun _ s => stuck _ (.congAppFun s), ?_⟩, ha fun _ s => stuck _ (.congAppArg s)⟩
      cases f with
      | lam b => exact absurd (.betaPi b a) (stuck _)
      | _ => rfl
  | fst p hp =>
      refine Bool.and_eq_true_iff.mpr ⟨hp fun _ s => stuck _ (.congFst s), ?_⟩
      cases p with
      | pair a b => exact absurd (.betaSigmaFst a b) (stuck _)
      | _ => rfl
  | snd p hp =>
      refine Bool.and_eq_true_iff.mpr ⟨hp fun _ s => stuck _ (.congSnd s), ?_⟩
      cases p with
      | pair a b => exact absurd (.betaSigmaSnd a b) (stuck _)
      | _ => rfl

/-! ## Reductions of applications, projections and pairs -/

theorem confluent {t u v : Tm Head n} (left : ReducesStar R t u) (right : ReducesStar R t v) :
    ∃ w, ReducesStar R u w ∧ ReducesStar R v w := by
  let bare : Rules Head := { R with headEq := noHeadSteps }
  have conv {a b : Tm Head n} (steps : ReducesStar R a b) :
      Conv bare.headEq a b bare.computation :=
    ConversionCoherence.stepStar_implies_conv (rules := bare) steps
  exact EmptyRootConversion.churchRosser bare empty ⟨fun _ _ h => h.elim⟩
    (.trans _ _ _ (.symm _ _ (conv left)) (conv right))

/-- A normal form of a term is one of each of its reducts. -/
theorem to_normal {t u v : Tm Head n} (left : ReducesStar R t u) (right : ReducesStar R t v)
    (normal : betaNormal v) : ReducesStar R u v := by
  obtain ⟨w, one, other⟩ := confluent empty left right
  exact betaNormal.steps empty normal other ▸ one

theorem app_reduces {f a v : Tm Head n} (steps : ReducesStar R (.app f a) v) :
    (∃ g b, v = .app g b ∧ ReducesStar R f g ∧ ReducesStar R a b) ∨
      ∃ b c, ReducesStar R f (.lam b) ∧ ReducesStar R a c ∧ ReducesStar R (inst0 c b) v := by
  induction steps with
  | refl => exact .inl ⟨f, a, rfl, .refl, .refl⟩
  | tail _ step ih =>
      rcases ih with ⟨g, b, rfl, hf, ha⟩ | ⟨b, c, hf, ha, rest⟩
      · cases step with
        | betaPi => exact .inr ⟨_, _, hf, ha, .refl⟩
        | root r => rw [empty] at r; exact r.elim
        | congAppFun s => exact .inl ⟨_, _, rfl, hf.tail s, ha⟩
        | congAppArg s => exact .inl ⟨_, _, rfl, hf, ha.tail s⟩
      · exact .inr ⟨b, c, hf, ha, rest.tail step⟩

theorem fst_reduces {p v : Tm Head n} (steps : ReducesStar R (.fst p) v) :
    (∃ q, v = .fst q ∧ ReducesStar R p q) ∨
      ∃ a b, ReducesStar R p (.pair a b) ∧ ReducesStar R a v := by
  induction steps with
  | refl => exact .inl ⟨p, rfl, .refl⟩
  | tail _ step ih =>
      rcases ih with ⟨q, rfl, hp⟩ | ⟨a, b, hp, rest⟩
      · cases step with
        | betaSigmaFst => exact .inr ⟨_, _, hp, .refl⟩
        | root r => rw [empty] at r; exact r.elim
        | congFst s => exact .inl ⟨_, rfl, hp.tail s⟩
      · exact .inr ⟨a, b, hp, rest.tail step⟩

theorem snd_reduces {p v : Tm Head n} (steps : ReducesStar R (.snd p) v) :
    (∃ q, v = .snd q ∧ ReducesStar R p q) ∨
      ∃ a b, ReducesStar R p (.pair a b) ∧ ReducesStar R b v := by
  induction steps with
  | refl => exact .inl ⟨p, rfl, .refl⟩
  | tail _ step ih =>
      rcases ih with ⟨q, rfl, hp⟩ | ⟨a, b, hp, rest⟩
      · cases step with
        | betaSigmaSnd => exact .inr ⟨_, _, hp, .refl⟩
        | root r => rw [empty] at r; exact r.elim
        | congSnd s => exact .inl ⟨_, rfl, hp.tail s⟩
      · exact .inr ⟨a, b, hp, rest.tail step⟩

theorem pair_reduces {a b v : Tm Head n} (steps : ReducesStar R (.pair a b) v) :
    ∃ c d, v = .pair c d ∧ ReducesStar R a c ∧ ReducesStar R b d := by
  induction steps with
  | refl => exact ⟨a, b, rfl, .refl, .refl⟩
  | tail _ step ih =>
      obtain ⟨c, d, rfl, ha, hb⟩ := ih
      cases step with
      | root r => rw [empty] at r; exact r.elim
      | congPairFst s => exact ⟨_, _, rfl, ha.tail s, hb⟩
      | congPairSnd s => exact ⟨_, _, rfl, ha, hb.tail s⟩

omit empty

/-! ## Terms with a normal form -/

/-- The term reduces to a normal one. -/
def Normalizes (R : Rules Head) (t : Tm Head n) : Prop := ∃ v, ReducesStar R t v ∧ betaNormal v

/-- The term reduces to a normal one that is neither an abstraction nor a
pair. -/
def NormalizesNeutral (R : Rules Head) (t : Tm Head n) : Prop :=
  ∃ v, ReducesStar R t v ∧ betaNormal v ∧ !isAbstraction v ∧ !isTuple v

theorem NormalizesNeutral.normalizes {t : Tm Head n} (h : NormalizesNeutral R t) :
    Normalizes R t := by
  obtain ⟨v, steps, normal, _⟩ := h
  exact ⟨v, steps, normal⟩

theorem Normalizes.expand {t u : Tm Head n} (steps : ReducesStar R t u) (h : Normalizes R u) :
    Normalizes R t := by
  obtain ⟨v, more, normal⟩ := h
  exact ⟨v, steps.trans more, normal⟩

include empty

/-- A function has a normal form if its application to a fresh variable has one. -/
theorem Normalizes.of_applied {f : Tm Head n}
    (h : Normalizes R (.app (Presentation.rename wk f) (.var 0))) : Normalizes R f := by
  have reflects : RootReflectsRename R.computation := empty ▸ RootReflectsRename.empty
  obtain ⟨v, steps, normal⟩ := h
  rcases app_reduces empty steps with ⟨g, b, rfl, hf, _⟩ | ⟨b, c, hf, ha, rest⟩
  · obtain ⟨g, hg, rfl⟩ := hf.rename_inv reflects
    simp only [betaNormal, betaNormal_rename, Bool.and_eq_true] at normal
    exact ⟨g, hg, normal.1.1⟩
  · obtain ⟨g, hg, same⟩ := hf.rename_inv reflects
    obtain ⟨b, rfl, rfl⟩ := rename_eq_lam same.symm
    obtain rfl := betaNormal.steps empty (t := .var 0) rfl ha
    rw [inst0_var_rename_liftRen_wk] at rest
    exact ⟨.lam v, hg.trans (ReducesStar.lam rest), normal⟩

/-- A pair has a normal form if both projections have one. -/
theorem Normalizes.of_projections {p : Tm Head n} (one : Normalizes R (.fst p))
    (two : Normalizes R (.snd p)) : Normalizes R p := by
  obtain ⟨v, left, nv⟩ := one
  obtain ⟨w, right, nw⟩ := two
  rcases fst_reduces empty left with ⟨q, rfl, hq⟩ | ⟨a, b, hp, ha⟩
  · exact ⟨q, hq, (Bool.and_eq_true_iff.mp nv).1⟩
  rcases snd_reduces empty right with ⟨q, rfl, hq⟩ | ⟨a', b', hp', hb⟩
  · exact ⟨q, hq, (Bool.and_eq_true_iff.mp nw).1⟩
  obtain ⟨c, first, second⟩ := confluent empty hp hp'
  obtain ⟨x, y, rfl, hx, _⟩ := pair_reduces empty first
  obtain ⟨_, _, same, _, hy⟩ := pair_reduces empty second
  cases same
  exact ⟨.pair v w, (hp.trans first).trans (ReducesStar.pair (to_normal empty hx ha nv)
    (to_normal empty hy hb nw)), Bool.and_eq_true_iff.mpr ⟨nv, nw⟩⟩

/-! ## The algorithm visits all parts of a normal form -/

/-- What a derivation says about the term on its left side. -/
def Visits (R : Rules Head) : AlgorithmicStatement Head → Prop
  | .types _ t _ | .typesW _ t _ | .terms _ t _ _ | .termsW _ t _ _ => Normalizes R t
  | .spines _ t _ _ | .spinesW _ t _ _ => NormalizesNeutral R t

theorem Algorithmic.visits {roles : Roles Head} {st : AlgorithmicStatement Head}
    (derivation : Algorithmic R roles st) : Visits R st := by
  have directed {k : Nat} {t u : Tm Head k} (red : WhRed R roles t u) : ReducesStar R t u :=
    red.lift (fun t => t) fun _ _ step => WhStep.directed step
  have both {x y : Bool} (hx : x) (hy : y) : x && y := Bool.and_eq_true_iff.mpr ⟨hx, hy⟩
  induction derivation with
  | types red _ _ _ _ ih => exact ih.expand (directed red.red)
  | terms _ _ red _ _ ih => exact ih.expand (directed red.red)
  | heads | inductiveType => exact ⟨_, .refl, rfl⟩
  | pi _ _ _ ihA ihB =>
      obtain ⟨A, hA, nA⟩ := ihA
      obtain ⟨B, hB, nB⟩ := ihB
      exact ⟨.pi A B, .pi hA hB, both nA nB⟩
  | sigma _ _ _ ihA ihB =>
      obtain ⟨A, hA, nA⟩ := ihA
      obtain ⟨B, hB, nB⟩ := ihB
      exact ⟨.sigma A B, .sigma hA hB, both nA nB⟩
  | id _ _ _ ihA ihx ihy =>
      obtain ⟨A, hA, nA⟩ := ihA
      obtain ⟨x, hx, nx⟩ := ihx
      obtain ⟨y, hy, ny⟩ := ihy
      exact ⟨.id A x y, .id hA hx hy, both nA (both nx ny)⟩
  | neutralTypes _ _ _ _ ih => exact ih.normalizes
  | univ _ _ _ _ ih => exact ih
  | eta _ _ _ _ _ _ ih => exact .of_applied empty ih
  | sigmaEta _ _ _ _ _ _ one two => exact .of_projections empty one two
  | refl _ _ _ ih =>
      obtain ⟨x, hx, nx⟩ := ih
      exact ⟨.refl x, .refl' hx, nx⟩
  | spine _ _ _ _ _ _ ih => exact ih.normalizes
  | var | const => exact ⟨_, .refl, rfl, rfl, rfl⟩
  | app _ _ ihf iha =>
      obtain ⟨f, hf, nf, open_, _⟩ := ihf
      obtain ⟨a, ha, na⟩ := iha
      exact ⟨.app f a, .app hf ha, both (both nf open_) na, rfl, rfl⟩
  | fst _ ih =>
      obtain ⟨p, hp, np, _, open_⟩ := ih
      exact ⟨.fst p, .fst hp, both np open_, rfl, rfl⟩
  | snd _ ih =>
      obtain ⟨p, hp, np, _, open_⟩ := ih
      exact ⟨.snd p, .snd hp, both np open_, rfl, rfl⟩
  | spinesW _ _ _ ih => exact ih

/-- If the algorithm is complete, each typed term reduces to a normal one. -/
theorem AlgorithmicComplete.normalizes {roles : Roles Head}
    (complete : AlgorithmicComplete R roles) {Γ : Ctx Head n} (formed : CtxFormed R Γ)
    {t A : Tm Head n} (typed : Typed R Γ t A) : Normalizes R t :=
  Algorithmic.visits empty (complete formed (.refl typed))

end StrongNormalization
end TypedEquality
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
