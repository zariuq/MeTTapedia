module

public import Mettapedia.GSLT.Control.StrategyNativeTypes
public import Mettapedia.GSLT.Logic.FiniteDepthHennessyMilnerQuotient
public import Mathlib.Data.Fintype.EquivFin

/-!
# The least call depth that distinguishes two strategies

At each site a mode has at most one callee. The instruction itself
shows whether that call exists. Consequently a single common sequence
of calls followed by one test is as discriminating as an arbitrary
modal formula of the same depth. Terms and sites need not be finite.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy.Core

open Mettapedia.GSLT.HennessyMilner (Formula)
open Mettapedia.GSLT.HennessyMilner.FiniteDepth

variable {T M F E : Type} (l : Language T M F E)

/-- The same sequence of call sites can be inspected on both sides. -/
inductive Together : M → M → List (T × ℕ) → M → M → Prop
  | start (x y) : Together x y [] x y
  | visit {x y s u v sites a b} : callAt l s x = some u → callAt l s y = some v →
      Together u v sites a b → Together x y (s :: sites) a b

def Difference (d : ℕ) (x y : M) : Prop :=
  ∃ sites a b, sites.length ≤ d ∧ Together l x y sites a b ∧
    ∃ probe, ¬ (observes l probe a ↔ observes l probe b)

private def visits : Item Empty F → Bool
  | .field .. | .guarded .. => true
  | .root => false

private theorem enabled (s : T × ℕ) (x : M) :
    (callAt l s x).isSome = ((readSlot l s x).map shape).any visits := by
  unfold callAt
  cases readSlot l s x with
  | none => rfl
  | some i => cases i <;> rfl

private theorem target {x y : M} (h : observations (system l) x y)
    {s : T × ℕ} {u : M} (step : callAt l s x = some u) :
    ∃ v, callAt l s y = some v := by
  have eq : (readSlot l s y).map shape = (readSlot l s x).map shape := (h (.slot s _)).mp rfl
  apply Option.isSome_iff_exists.mp
  rw [enabled,eq,← enabled,step]
  rfl

private theorem same_here {d x y} (agree : ¬ Difference l d x y) :
    observations (system l) x y := by
  intro test
  by_contra miss
  exact agree ⟨[],x,y,Nat.zero_le d,.start _ _,test,miss⟩

private theorem same_next {d x y s u v} (agree : ¬ Difference l (d+1) x y)
    (left : callAt l s x = some u) (right : callAt l s y = some v) :
    ¬ Difference l d u v := by
  rintro ⟨sites,a,b,short,run,diff⟩
  exact agree ⟨s :: sites,a,b,Nat.succ_le_succ short,.visit left right run,diff⟩

theorem rounds_of_no_difference {d x y} (agree : ¬ Difference l d x y) :
    Rounds (system l) d x y := by
  induction d generalizing x y with
  | zero => exact same_here l agree
  | succ d ih =>
    have here := same_here l agree
    refine ⟨here,?_,?_⟩
    · intro s u h
      obtain ⟨v,k⟩ := target l here h
      exact ⟨v,k,ih (same_next l agree h k)⟩
    · intro s v k
      obtain ⟨u,h⟩ := target l (x := y) (y := x) (fun a => (here a).symm) k
      exact ⟨u,h,ih (same_next l agree h k)⟩

theorem probe_depth (sites : List (T × ℕ)) (a : Probe T F) :
    (Formula.after sites (.atom a)).depth = sites.length := by
  induction sites with
  | nil => rfl
  | cons s sites ih => exact congrArg Nat.succ ih

private theorem follows {x u : M} {s : T × ℕ} (h : callAt l s x = some u)
    (f : Question (T := T) (F := F)) : holds l (.dia s f) x ↔ holds l f u := by
  constructor
  · rintro ⟨v,k,obs⟩
    exact Option.some.inj ((show callAt l s x = some v from k).symm.trans h) ▸ obs
  · exact fun obs => ⟨u,h,obs⟩

theorem after_calls {x y sites a b} (run : Together l x y sites a b) (test : Probe T F) :
    (holds l (Formula.after sites (.atom test)) x ↔ observes l test a) ∧
    (holds l (Formula.after sites (.atom test)) y ↔ observes l test b) := by
  induction run with
  | start => exact ⟨Iff.rfl,Iff.rfl⟩
  | visit h k _ ih =>
    exact ⟨(follows l h _).trans ih.1,(follows l k _).trans ih.2⟩

/-- Boolean combinations cannot lower the depth of a separating test. -/
theorem difference_iff (d : ℕ) (x y : M) :
    Difference l d x y ↔ ∃ f, f.depth ≤ d ∧ holds l f x ∧ ¬ holds l f y := by
  constructor
  · rintro ⟨sites,a,b,short,run,test,diff⟩
    let f := Formula.after sites (.atom test)
    have bound : f.depth ≤ d := (probe_depth sites test).trans_le short
    obtain ⟨left,right⟩ := after_calls l run test
    by_cases hit : observes l test a
    · exact ⟨f,bound,left.mpr hit,fun q => diff (iff_of_true hit (right.mp q))⟩
    · have h : observes l test b := by_contra fun miss => diff (iff_of_false hit miss)
      exact ⟨.neg f,bound,fun q => hit (left.mp q),fun no => no (right.mpr h)⟩
  · rintro ⟨f,bound,yes,no⟩
    by_contra h
    exact no ((sat_iff_of_rounds (system l) f d bound (rounds_of_no_difference l h)).mp yes)

/-- When one more round makes no distinction, the current partition
is already a bisimulation. -/
private theorem stable (d : ℕ)
    (same : ∀ a b, Rounds (system l) d a b → Rounds (system l) (d+1) a b)
    {x y : M} (pair : Rounds (system l) d x y) : classify l x = classify l y := by
  have bisim : (system l).IsBisimulation (Rounds (system l) d) :=
    ⟨fun a b h => (same a b h).2.1,fun a b h => (same a b h).2.2,
     fun a b h => (same a b h).1⟩
  apply (class_iff ..).mpr
  exact ((system l).logicallyEquivalent_iff_bisimilar (image_finite l) x y).mpr ⟨_,bisim,pair⟩

private abbrev Visible (d : ℕ) := Approximation (system l) d

private def limit (d : ℕ) : ModeClass l → Visible l d :=
  Quotient.lift (fun m => ⟦m⟧) (fun _ _ h => Quotient.sound
    (rounds_of_isBisimulation _ ((system l).isBisimulation_logicallyEquivalent (image_finite l)) d h))

private theorem limit_class (d : ℕ) (m : M) : limit l d (classify l m) = ⟦m⟧ := rfl

private theorem full_limit (d : ℕ) : Function.Surjective (limit l d) := by
  intro u
  obtain ⟨m,rfl⟩ := Quotient.exists_rep u
  exact ⟨classify l m,limit_class l d m⟩

private def dropLast (d : ℕ) : Visible l (d+1) → Visible l d :=
  Quotient.lift (fun x => ⟦x⟧) (fun _ _ h => Quotient.sound (rounds_drop _ d h))

private theorem strict {A B : Type} [Finite A] [Finite B] (f : A → B)
    (onto : Function.Surjective f) (loses : ¬ Function.Injective f) : Nat.card B < Nat.card A := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective f onto loses

variable [Finite (ModeClass l)]

private theorem count (d : ℕ) {x y : M}
    (different : classify l x ≠ classify l y) (same : Rounds (system l) d x y) :
    d+2 ≤ Nat.card (Visible l d) := by
  have finite (k : ℕ) : Finite (Visible l k) := Finite.of_surjective _ (full_limit l k)
  induction d with
  | zero =>
    let := finite 0
    suffices Nontrivial (Visible l 0) by
      let := Fintype.ofFinite (Visible l 0)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    by_contra! small
    have all (u v : M) : Rounds (system l) 0 u v :=
      (quotient_eq_iff_rounds ..).mp (Subsingleton.elim _ _)
    apply different
    apply stable l 0 _ same
    intro a b h
    change observations (system l) a b at h
    refine ⟨h,?_,?_⟩
    · intro s u step
      obtain ⟨v,e⟩ := target l h step
      exact ⟨v,e,all u v⟩
    · intro s v step
      obtain ⟨u,e⟩ := target l (x := b) (y := a) (fun p => (h p).symm) step
      exact ⟨u,e,all u v⟩
  | succ d ih =>
    let := finite d
    let := finite (d+1)
    have lower := rounds_drop _ d same
    have more : Nat.card (Visible l d) < Nat.card (Visible l (d+1)) := by
      apply strict (dropLast l d)
      · intro u
        obtain ⟨m,rfl⟩ := Quotient.exists_rep u
        exact ⟨⟦m⟧,rfl⟩
      · intro inj
        apply different
        apply stable l d _ lower
        intro a b h
        exact (quotient_eq_iff_rounds ..).mp (inj ((quotient_eq_iff_rounds ..).mpr h))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih lower) more)

/-- A family with b distinct bodies is settled after at most b−2
nested calls. This bound counts the reachable semantic classes of the
whole controller, including any subsidiary modes. -/
theorem inspection_bound (x y : M) :
    Difference l (Nat.card (ModeClass l) - 2) x y ↔ classify l x ≠ classify l y := by
  constructor
  · intro diff eq
    obtain ⟨f,_,yes,no⟩ := (difference_iff ..).mp diff
    exact no (((class_iff ..).mp eq f).mp yes)
  · intro different
    by_contra none
    let d := Nat.card (ModeClass l) - 2
    have same := rounds_of_no_difference l none
    have lower : d+2 ≤ Nat.card (Visible l d) := count l d different same
    let : Finite (Visible l d) := Finite.of_surjective _ (full_limit l d)
    have less : Nat.card (Visible l d) < Nat.card (ModeClass l) := by
      apply strict _ (full_limit l d)
      intro inj
      apply different
      apply inj
      rw [limit_class,limit_class]
      exact (quotient_eq_iff_rounds ..).mpr same
    omega

end Mettapedia.GSLT.Control.LocalStrategy.Core
