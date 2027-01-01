module

public import Mettapedia.GSLT.Control.LocalStrategyCore
public import Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Generated native types for the strategy language

Take the local strategy itself as a transition system. Its states are
modes. An atomic question reads an acceptance test or an instruction
with its callee hidden. A labeled move follows the call at that slot,
including an implicit recursive call. The term in the label supplies
the input at which to inspect the word.

Logical equivalence gives the coarsest sharing of whole programs.
This is stronger than asking about one input of the guest evaluator.
For the latter question, different programs can yield the same answer.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy.Core

open Mettapedia.GSLT.HennessyMilner (System Formula)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT gsltOSLF)
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes (formulaNativeType)

variable {T M N F E : Type}

def shape : Item M F → Item Empty F
  | .field f _ => .field f
  | .guarded test f _ => .guarded test f
  | .root => .root

def callee (caller : M) : Item M F → Option M
  | .field _ sub | .guarded _ _ sub => some (sub.getD caller)
  | .root => none

inductive Probe (T F : Type) where
  | accepts (term : T)
  | slot (site : T × ℕ) (expected : Option (Item Empty F))

variable (l : Language T M F E)

def readSlot (site : T × ℕ) (m : M) := (l.word m site.1)[site.2]?

def callAt (site : T × ℕ) (m : M) := (readSlot l site m).bind (callee m)

def observes : Probe T F → M → Prop
  | .accepts t, m => l.accepts m t = true
  | .slot site x, m => (readSlot l site m).map shape = x

abbrev theory := equalityGSLT M fun m n => ∃ site, callAt l site m = some n

abbrev system : System (theory l) where
  Atom := Probe T F
  Label := T × ℕ
  observes := observes l
  observes_resp _ _ _ e := by cases e; rfl
  act site m n := callAt l site m = some n
  act_resp_left e h := by cases e; exact ⟨_,h,rfl⟩
  act_resp_right e h := by cases h; exact e

/-- The guest and the family of tests may both be infinite. Each site
of each instruction word still has at most one callee. -/
theorem image_finite : (system l).ImageFiniteModulo := by
  intro site m
  cases h : callAt l site m with
  | none =>
    refine ⟨∅,Set.finite_empty,?_⟩
    intro target e
    cases h.symm.trans e
  | some t =>
    refine ⟨{t},Set.finite_singleton _,?_⟩
    intro target e
    exact ⟨t,rfl,Option.some.inj (e.symm.trans h)⟩

variable (key : M → N)

private theorem slot_iff (m n : M) (x y : Option (Item M F)) :
    x.map (instruction key m) = y.map (instruction key n) ↔
      x.map shape = y.map shape ∧ (x.bind (callee m)).map key = (y.bind (callee n)).map key := by
  cases x with
  | none => cases y <;> simp
  | some x =>
    cases y with
    | none => simp
    | some y => cases x <;> cases y <;> simp [instruction,shape,callee,and_assoc]

def compatible :=
  ∀ m n, key m = key n → ∀ t,
    l.accepts m t = l.accepts n t ∧ word l key m t = word l key n t

theorem compatible_iff :
    compatible l key ↔ (system l).IsBisimulation (fun m n => key m = key n) := by
  constructor
  · intro h
    have slots (m n : M) (eq : key m = key n) (site : T × ℕ) :
        (readSlot l site m).map shape = (readSlot l site n).map shape ∧
        (callAt l site m).map key = (callAt l site n).map key := by
      refine (slot_iff key m n (readSlot l site m) (readSlot l site n)).mp ?_
      have atSite := congrArg (fun xs => xs[site.2]?) (h m n eq site.1).2
      simpa only [word,readSlot,List.getElem?_map] using atSite
    refine ⟨?_,?_,?_⟩
    · intro m n eq site t step
      have next := (slots m n eq site).2.symm
      rw [show callAt l site m = some t from step] at next
      obtain ⟨v,e,k⟩ := Option.map_eq_some_iff.mp next
      exact ⟨v,e,k.symm⟩
    · intro m n eq site t step
      have next := (slots m n eq site).2
      rw [show callAt l site n = some t from step] at next
      exact Option.map_eq_some_iff.mp next
    · intro m n eq probe
      cases probe with
      | accepts t => exact iff_of_eq (congrArg (· = true) (h m n eq t).1)
      | slot site x => exact iff_of_eq (congrArg (· = x) (slots m n eq site).1)
  · intro stable m n eq t
    refine ⟨Bool.eq_iff_iff.mpr (stable.2.2 eq (.accepts t)),?_⟩
    apply List.ext_getElem?
    intro i
    simp only [word,List.getElem?_map]
    apply (slot_iff key m n _ _).mpr
    refine ⟨(stable.2.2 eq (.slot (t,i) _)).mpr rfl,?_⟩
    change (callAt l (t,i) m).map key = (callAt l (t,i) n).map key
    cases e : callAt l (t,i) m with
    | some u =>
      obtain ⟨v,f,k⟩ := stable.1 eq (t,i) e
      rw [show callAt l (t,i) n = some v from f]
      exact congrArg some k
    | none =>
      cases h : callAt l (t,i) n with
      | none => rfl
      | some v =>
        obtain ⟨_,f,_⟩ := stable.2.1 eq (t,i) h
        cases e.symm.trans f

def observationSetoid : Setoid M where
  r := (system l).LogicallyEquivalent
  iseqv := ⟨(system l).logicallyEquivalent_refl,
    fun h => (system l).logicallyEquivalent_symm h,
    fun h k => (system l).logicallyEquivalent_trans h k⟩

abbrev ModeClass := Quotient (observationSetoid l)

def classify (m : M) : ModeClass l := Quotient.mk _ m

theorem class_iff (m n : M) :
    classify l m = classify l n ↔ (system l).LogicallyEquivalent m n :=
  ⟨Quotient.exact,@Quotient.sound M (observationSetoid l) m n⟩

theorem coarsest : compatible l (classify l) := by
  apply (compatible_iff ..).mpr
  have eq : (fun m n => classify l m = classify l n) = (system l).LogicallyEquivalent :=
    funext fun m => funext fun n => propext (class_iff l m n)
  exact Eq.mpr (congrArg (system l).IsBisimulation eq)
    ((system l).isBisimulation_logicallyEquivalent (image_finite l))

/-- Choose one body per class. The cursor simulation in
`LocalStrategy.Core.Sharing` now applies directly to the quotient. -/
noncomputable def canonical : Sharing l (classify l) where
  representative := Quotient.out
  section_key := Quotient.out_eq
  words := fun m n eq t => (coarsest l m n eq t).2
  values := fun m n eq t => (coarsest l m n eq t).1

theorem refines (program : Sharing l key) {m n : M} (h : key m = key n) :
    classify l m = classify l n := by
  have coherent : compatible l key := fun a b eq t =>
    ⟨program.values a b eq t,program.words a b eq t⟩
  apply (class_iff ..).mpr
  apply ((system l).logicallyEquivalent_iff_bisimilar (image_finite l) m n).mpr
  exact ⟨_,(compatible_iff ..).mp coherent,h⟩

theorem minimum [Finite N] (program : Sharing l key) :
    Nat.card (ModeClass l) ≤ Nat.card N := by
  apply Nat.card_le_card_of_surjective (classify l ∘ program.representative)
  intro c
  refine ⟨key c.out,?_⟩
  exact (refines l key program (program.section_key _)).trans (Quotient.out_eq c)

abbrev Question := Formula (Probe T F) (T × ℕ)

def holds (f : Question (T := T) (F := F)) (m : M) :=
  (gsltOSLF (theory l)).satisfies (S := ()) m (formulaNativeType (system l) f).pred

/-- A pair of modes can share one body in some valid compilation
exactly when no generated observation of the controller separates them. -/
theorem share_iff (m n : M) :
    (∃ (C : Type) (code : M → C), Nonempty (Sharing l code) ∧ code m = code n) ↔
      ∀ f, holds l f m ↔ holds l f n := by
  constructor
  · rintro ⟨C,code,⟨program⟩,eq⟩
    exact (class_iff l m n).mp (refines l code program eq)
  · exact fun h => ⟨ModeClass l,classify l,⟨canonical l⟩,(class_iff l m n).mpr h⟩

theorem separator {m n : M} (different : classify l m ≠ classify l n) :
    ∃ f, holds l f m ∧ ¬holds l f n := by
  classical
  have h : ¬ ∀ f, holds l f m ↔ holds l f n := fun agree => different ((class_iff ..).mpr agree)
  obtain ⟨f,dist⟩ := not_forall.mp h
  by_cases hit : holds l f m
  · exact ⟨f,hit,fun other => dist (iff_of_true hit other)⟩
  · have right : holds l f n := by_contra fun miss => dist (iff_of_false hit miss)
    exact ⟨.neg f,hit,fun q => q right⟩

end Mettapedia.GSLT.Control.LocalStrategy.Core
