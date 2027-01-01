module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.IndependentScheduling
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ProgressDeadlines

/-!
# Which moves can a fixed observation forget?

A row can have many moves, two of which return the same answer.
For existential reachability keep a witness to the earliest success.
For universal reachability keep a witness to the latest success, or to
failure at every deadline. Every nonempty row must remain nonempty.

All tests on the right of the two characterizations use the original
system. This lets separate rows choose their representatives at once,
even in the presence of cycles.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.Projection

open _root_.Relation
open Mettapedia.GSLT.InevitableObservation
open Mettapedia.Logic.Relation.StrategyNeed

variable {X : Type*} {R S : X → X → Prop} {G : X → Prop}

def first (step kept : X → X → Prop) (goal : X → Prop) :=
  ∀ x, ¬goal x → ∀ n, (∃ y, step x y ∧ MayWithin step goal n y) →
    ∃ z, kept x z ∧ MayWithin step goal n z

def last (step kept : X → X → Prop) (goal : X → Prop) :=
  ∀ x, ¬goal x → ∀ n, (∃ y, step x y ∧ ¬Within step goal n y) →
    ∃ z, kept x z ∧ ¬Within step goal n z

theorem may_iff (sub : IsStrategy S R) :
    (∀ n x, MayWithin S G n x ↔ MayWithin R G n x) ↔ first R S G := by
  constructor
  · intro eq x miss n h
    obtain ⟨z,e,win⟩ := ((eq (n+1) x).mpr (.inr h)).resolve_left miss
    exact ⟨z,e,(eq n z).mp win⟩
  · intro h n x
    refine ⟨fun h => h.map (fun e => sub e) id,?_⟩
    induction n generalizing x with
    | zero => exact id
    | succ n ih =>
      intro win
      by_cases endNow : G x
      · exact .inl endNow
      obtain ⟨z,e,w⟩ := h x endNow n (win.resolve_left endNow)
      exact .inr ⟨z,e,ih z w⟩

theorem must_iff (sub : IsStrategy S R) (live : Complete S R) :
    (∀ n x, Within S G n x ↔ Within R G n x) ↔ last R S G := by
  classical
  constructor
  · rintro eq x miss n ⟨y,e,late⟩
    by_contra absent
    have enabled : ∃ z, S x z := by
      by_contra gone
      exact live x (fun z edge => gone ⟨z,edge⟩) y e
    have win : Within S G (n+1) x :=
      .progress enabled fun z edge => (eq n z).mpr (by
        by_contra delay
        exact absent ⟨z,edge,delay⟩)
    cases (eq (n+1) x).mp win with
    | hit ok => exact miss ok
    | progress _ all => exact late (all y e)
  · intro keep n x
    constructor
    · intro bounded
      induction bounded with
      | hit ok => exact .hit ok
      | @progress n x enabled _ ih =>
        by_cases hit : G x
        · exact .hit hit
        obtain ⟨z,e⟩ := enabled
        refine .progress ⟨z,sub e⟩ fun y edge => ?_
        by_contra delay
        obtain ⟨v,f,late⟩ := keep x hit n ⟨y,edge,delay⟩
        exact late (ih v f)
    · intro bounded
      induction bounded with
      | hit ok => exact .hit ok
      | progress enabled _ ih =>
        refine .progress ?_ (fun y edge => ih y (sub edge))
        obtain ⟨y,e⟩ := enabled
        by_contra gone
        exact live _ (fun z edge => gone ⟨z,edge⟩) y e

/-- The two row tests are necessary and sufficient for preserving the
generated progress questions at every deadline. Agreement on the goal
is explicit, since a goal may itself mention transitions. -/
theorem progressBy_iff {n : ℕ} (P Q : NativeStructure X) (env : Env X n)
    (label : StepLabel) (test : Formula n)
    (sub : IsStrategy (fun x y => Q.step x label y) (fun x y => P.step x label y))
    (live : Complete (fun x y => Q.step x label y) (fun x y => P.step x label y))
    (fixed : ∀ x, Q.sat env test x ↔ P.sat env test x) :
    (∀ k x, Q.progressBy env label test k x = P.progressBy env label test k x) ↔
      first (fun x y => P.step x label y) (fun x y => Q.step x label y) (P.sat env test) ∧
      last (fun x y => P.step x label y) (fun x y => Q.step x label y) (P.sat env test) := by
  have goals : Q.sat env test = P.sat env test := funext fun x => propext (fixed x)
  rw [← may_iff sub,← must_iff sub live]
  simp only [NativeStructure.progressBy,Prod.mk.injEq,eq_iff_iff,NativeStructure.sat_mayBy,
    NativeStructure.sat_mustBy,goals,forall_and]

theorem eventual (x : X) :
    (∃ y, ReflTransGen R x y ∧ G y) ↔ ∃ n, MayWithin R G n x := by
  constructor
  · rintro ⟨y,path,hit⟩
    induction path using ReflTransGen.head_induction_on with
    | refl => exact ⟨0,hit⟩
    | head e _ ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+1,.inr ⟨_,e,h⟩⟩
  · rintro ⟨n,h⟩
    induction n generalizing x with
    | zero => exact ⟨x,.refl,h⟩
    | succ n ih =>
      rcases h with now | ⟨z,e,h⟩
      · exact ⟨x,.refl,now⟩
      · obtain ⟨y,rest,hit⟩ := ih z h
        exact ⟨y,.head e rest,hit⟩

theorem reach (x y : X) :
    ReflTransGen R x y ↔ ∃ n, MayWithin R (· = y) n x := by
  simpa only [exists_eq_right] using (eventual (R := R) (G := (· = y)) x)

/-- It suffices to retain one shortest-path witness per reachable
normal form at each source. Different normal forms may share a move. -/
theorem normal_forms (sub : IsStrategy S R) (live : Complete S R)
    (basis : ∀ t, (∀ z, ¬R t z) → first R S (· = t)) :
    EfficiencyOnly results S R := by
  intro x
  apply Set.Subset.antisymm (sub.results_subset live x)
  rintro t ⟨path,normal⟩
  obtain ⟨n,h⟩ := (reach x t).mp path
  exact ⟨(reach _ _).mpr ⟨n,((may_iff sub).mpr (basis t normal) n x).mpr h⟩,
    fun z e => normal z (sub e)⟩

theorem predicate (P Q : NativeStructure X) (test : Formula 0)
    (sub : IsStrategy (moves Q) (moves P)) (live : Complete (moves Q) (moves P))
    (basis : ∀ t, (∀ z, ¬moves P t z) → first (moves P) (moves Q) (· = t))
    (atResult : ∀ t, (∀ z, ¬moves P t z) → (Q.sat Env.closed test t ↔ P.sat Env.closed test t))
    (x : X) :
    Q.sat Env.closed (mayFinish test) x ↔ P.sat Env.closed (mayFinish test) x := by
  rw [mayFinish_iff,mayFinish_iff,normal_forms sub live basis x]
  exact exists_congr fun t => and_congr_right (fun h => atResult t h.2)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.Projection
