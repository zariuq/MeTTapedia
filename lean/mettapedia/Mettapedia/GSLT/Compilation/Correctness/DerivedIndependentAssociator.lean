module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentGrouping

/-!
# Coherence of regrouping explicit choices

Each successful triple has a unique regrouping. For four stages the
two composites agree as functions on keys, before comparing the
receiving histories. Restricting to successful keys gives the
corresponding identity on each proof fibre.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Reader

variable {κ ι μ ν : Type} {D : Stage} {h : State C → State D}
    (r : Reader f κ) (s : Reader g ι) (t : Reader h μ)

theorem reassociated (e : Firing A) (v : κ × List (ι × List μ))
    (b : Output (h ∘ (g ∘ f)) e)
    (yes : chain r (chain s t) e v = some b) :
    chain (chain r s) t e (reassociate v) = some b := by
  obtain ⟨mid,fst,rest⟩ := (next_iff ..).mp yes
  obtain ⟨zs,first,last⟩ := ungroup _ _ rest
  obtain ⟨other,_,rfl⟩ := obtain_block s mid _ zs first
  exact (next_iff ..).mpr ⟨other,(next_iff ..).mpr ⟨mid,fst,first⟩,last⟩

abbrev Fibre (r : Reader f κ) (e : Firing A) (b : Output f e) :=
  {k : κ // r e k = some b}

/-- At fixed input and output there is a bijection of the *receipts*.
The key functions need not be injective as maps to the receiving proof. -/
noncomputable def associator (e : Firing A) (b : Output (h ∘ (g ∘ f)) e) :
    Fibre (chain r (chain s t)) e b ≃ Fibre (chain (chain r s) t) e b :=
  Equiv.ofBijective
    (fun v => ⟨reassociate v.val,reassociated _ _ _ e v.val b v.property⟩) (by
      constructor
      · intro x y eq
        have same : reassociate x.val = reassociate y.val := congrArg Subtype.val eq
        have unique := (assoc_iff r s t e _ b).mp (reassociated _ _ _ e _ b y.property)
        exact Subtype.ext (unique.unique ⟨same,x.property⟩ ⟨rfl,y.property⟩)
      · intro u
        obtain ⟨v,⟨same,ok⟩,_⟩ := (assoc_iff ..).mp u.property
        exact ⟨⟨v,ok⟩,Subtype.ext same⟩)

/-- Both routes from four right-associated stages to the left-associated
stages retain the same keys in exactly the same order. -/
theorem pentagon (w : κ × List (ι × List (μ × List ν))) :
    reassociate (reassociate w) =
      Prod.map reassociate id (reassociate (Prod.map id (List.map reassociate) w)) := by
  simp only [reassociate,Prod.map,id_eq,List.map_map,List.flatMap_map,
    List.map_flatMap,List.flatMap_assoc,Function.comp_def]

/-- Passing through a one-step reader before each last key leaves the
stream of last keys intact. One unit key is needed per intervening event. -/
theorem triangle (k : κ) (ls : List ι) :
    reassociate (k,ls.map fun l => ((),[l])) = ((k,List.replicate ls.length ()),ls) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [reassociate,List.map_cons,List.flatMap_cons,List.length_cons,List.replicate_succ,
      List.singleton_append,Prod.mk.injEq,true_and] at ih ⊢
    simp [ih]

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
