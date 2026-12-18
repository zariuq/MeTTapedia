module

public import Mettapedia.Logic.HOL.Embedding.ZFSetDependentProducts
public import Mettapedia.TypeTheory.MaterialSets.MembershipEvidence

/-!
# What a graph of a higher-order family recovers

A family of predicates gives a family of actual subsets of a specified
carrier. The set of graphs classifies these families up to the exact
domain restriction, not up to syntactic equality of their realizers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Mettapedia.Logic.HOL.Embedding.ZFSetGraphReadout
open ZFSetDependentProducts

universe u v
abbrev Z := ZFSet.{u}

variable (a b : Z) (p q : Z → Z → Prop)

def relation : Z := graph a fun x => ZFSet.sep (p x) b

theorem typed : relation a b p ∈ piSet a (fun _ => ZFSet.powerset b) :=
  graph_mem_piSet fun _ _ => ZFSet.mem_powerset.mpr (fun _ h => (ZFSet.mem_sep.mp h).1)

theorem application (x : Elements a) :
    (graphValue (b := fun _ => ZFSet.powerset b) ⟨_, typed a b p⟩ x).1 = ZFSet.sep (p x.1) b :=
  (graphValue_unique _ x _ (pair_mem_graph.mpr ⟨x.2, rfl⟩)).symm

theorem exact_iff : relation a b p = relation a b q ↔
    ∀ x ∈ a, ∀ y ∈ b, p x y ↔ q x y := by
  constructor
  · intro eq x hx y hy
    have mem : ZFSet.pair x (ZFSet.sep (p x) b) ∈ relation a b q :=
      eq ▸ (show ZFSet.pair x (ZFSet.sep (p x) b) ∈ relation a b p from
        pair_mem_graph.mpr ⟨hx, rfl⟩)
    have same := (pair_mem_graph.mp mem).2
    simpa [hy] using iff_of_eq (congrArg (fun s => y ∈ s) same.symm)
  · intro same
    apply graph_congr
    intro x hx
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_sep, ZFSet.mem_sep]
    exact and_congr_right (same x hx y)

theorem representable (g : Z) :
    g ∈ piSet a (fun _ => ZFSet.powerset b) ↔ ∃ r : Z → Z → Prop, relation a b r = g := by
  constructor
  · intro h
    let f : Elements (piSet a (fun _ => ZFSet.powerset b)) := ⟨g, h⟩
    refine ⟨fun x y => y ∈ extendFunction (graphValue f) x, ?_⟩
    refine Eq.trans ?_ (congrArg Subtype.val (encode_decode_function f))
    apply graph_congr
    intro x hx
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_sep]
    have eq := extendFunction_at (graphValue f) ⟨x, hx⟩
    exact ⟨And.right, fun hy => ⟨ZFSet.mem_powerset.mp (graphValue f ⟨x, hx⟩).2
      (eq ▸ hy), hy⟩⟩
  · rintro ⟨r, rfl⟩
    exact typed a b r

/-- Substitution by an arbitrary domain map is precomposition of
predicates. The square is checked at application, on the new domain. -/
theorem reindex (d : Z) (σ : Z → Z) (maps : ∀ x ∈ d, σ x ∈ a)
    (x : Elements d) :
    (graphValue (b := fun _ => ZFSet.powerset b)
      ⟨_, typed d b (fun u => p (σ u))⟩ x).1 =
    (graphValue (b := fun _ => ZFSet.powerset b)
      ⟨_, typed a b p⟩ ⟨σ x, maps x x.2⟩).1 := by
  rw [application, application]

open Mettapedia.TypeTheory.MaterialSets

theorem plain_membership (s : Z) :
    Function.Injective (forget (Mem := fun x y : Z => x ∈ y) (X := s)) :=
  forget_injective_iff.mpr fun _ => inferInstance

/-- Two predicates distinguishable even at a point of the input domain
can denote the same graph if their disagreement lies outside the output. -/
theorem off_carrier (a b : Z) (x : Elements a) :
    relation a b (fun _ y => y ∈ b) = relation a b (fun _ y => y = y) ∧
    ¬ ((fun _ y => y ∈ b) x.val b ↔ (fun _ y => y = y) x.val b) := by
  refine ⟨(exact_iff ..).mpr (fun _ _ _ mem => ⟨fun _ => rfl, fun _ => mem⟩), ?_⟩
  exact fun h => ZFSet.mem_irrefl b (h.mpr rfl)

/-- A set of type codes can contain both a carrier and its function
space. No closure of the entire universe under self-application is used. -/
def ends (s : Z) := piSet s (fun _ => s)

def identityFamily (U : Z) := graph U (fun s => graph s id)

theorem identity_typed (U : Z) : identityFamily U ∈ piSet U ends :=
  graph_mem_piSet fun _ _ => graph_mem_piSet fun _ hx => hx

theorem identity_apply (U : Z) (s : Elements U) (x : Elements s.1) :
    (graphValue (b := fun _ => s.1)
      (graphValue (b := ends) ⟨_, identity_typed U⟩ s) x).val = x.val := by
  apply (graphValue_unique _ x _ _).symm
  have eq := graphValue_unique (b := ends) ⟨_, identity_typed U⟩ s _
    (pair_mem_graph.mpr ⟨s.property, rfl⟩)
  rw [← eq]
  exact pair_mem_graph.mpr ⟨x.property,rfl⟩

theorem two_instances (s : Z) (x : Elements s) (f : Elements (ends s)) :
    let U : Z := {s, ends s}
    let family := graphValue (b := ends) ⟨_, identity_typed U⟩
    (graphValue (b := fun _ => s) (family ⟨s, by simp [U]⟩) x).val = x.val ∧
    (graphValue (b := fun _ => ends s) (family ⟨ends s, by simp [U]⟩) f).val = f.val :=
  by
    intro U family
    exact ⟨identity_apply U ⟨s, by simp [U]⟩ x, identity_apply U ⟨ends s, by simp [U]⟩ f⟩

/-- This stronger requirement fails even for external decoders:
every self-map of the very same nontrivial carrier has a code in it.
No decidability or effectiveness restriction is involved. -/
theorem no_self_coding (s : Z) (x y : Elements s) (ne : x ≠ y)
    (decode : Elements s → Elements (ends s)) :
    ¬ Function.Surjective decode := by
  classical
  intro total
  let change (v : Elements s) := if v = x then y else x
  have moves (v) : change v ≠ v := by
    unfold change
    split
    · subst v; exact ne.symm
    · exact Ne.symm ‹v ≠ x›
  let ev (v : Elements s) := graphValue (b := fun _ => s) (decode v) v
  obtain ⟨code, eq⟩ := total (encodeFunction (b := fun _ => s) (fun v => change (ev v)))
  have loop : ev code = change (ev code) := by
    change graphValue (b := fun _ => s) (decode code) code = _
    rw [eq, decode_encode_function]
  exact moves _ loop.symm

end Mettapedia.Logic.HOL.Embedding.ZFSetGraphReadout
