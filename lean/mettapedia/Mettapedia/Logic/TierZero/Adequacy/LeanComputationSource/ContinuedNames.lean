module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryBinding
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSubmitted

/-!
# Finite addresses for an ordinary continuation

A finite list can reserve names before any declaration is checked.
Registering the scheduled families does not change the address of
a reserved name outside their published signatures.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)
open DeclarationOrder (Library)

namespace BranchSchedule

noncomputable section

variable {N : Type} [DecidableEq N] {D : Index N} {large : Bool} {xs : List Command}
    {old : Library N} {i : N} {n : Name}

namespace FiniteIndex

variable {names : List Name} {es : List Entry}

theorem unused (large : Bool) (listed : n ∈ names)
    (covered : es.flatMap exports ⊆ names) (outside : n ∉ es.flatMap exports) :
    let D := table (keysAt names) large es (index names)
    D.route.raw n = symbol names n ∧ D.route.locate n = symbol names n ∧
      D.cards (symbol names n) = ⟨n,.plain n⟩ := by
  induction es with
  | nil =>
    change _ = _ ∧ _ = _ ∧ (⟨refer names (symbol names n),.plain _⟩ : Card) = _
    rw [assigned listed]
    exact ⟨rfl,rfl,rfl⟩
  | cons e es ih =>
    rw [List.flatMap_cons] at covered outside
    have old := ih (fun _ m => covered (List.mem_append_right _ m))
      (fun m => outside (List.mem_append_right _ m))
    have absent : n ∉ exports e := fun m => outside (List.mem_append_left _ m)
    have other : n ≠ owner (key e) := fun eq => absent (eq.symm ▸ included e)
    have there : owner (key e) ∈ names := covered (List.mem_append_left _ (included e))
    have separate : symbol names n ≠ keysAt names (key e) := fun eq =>
      other ((assigned listed).symm.trans ((congrArg (refer names) eq).trans (assigned there)))
    rw [table,List.foldr_cons]
    simp only [put,ite_eq_right other,ite_eq_right absent,ite_eq_right separate]
    exact old

theorem direct (large : Bool) (covered : vocabulary xs ⊆ names)
    (listed : n ∈ names) (outside : ¬ exportedNames xs n) :
    Direct (directory (keysAt names) large xs (index names)) (symbol names n) n := by
  obtain ⟨raw,locate,card⟩ :=
    unused (es := published xs) large listed (fun _ m => covered (List.mem_append_left _ m)) outside
  refine ⟨raw,congrArg Card.name card,?_⟩
  change IssuedDirectory.address _ _ _ = _
  have plain : ((table (keysAt names) large (published xs) (index names)).owners
      (symbol names n)).select n = none := congrArg (fun c : Card => c.kind.select n) card
  rw [IssuedDirectory.address,directory,locate,plain]
  exact congrArg (fun i => (i,HeadDirectory.Site.ordinary)) raw

theorem addresses (xs : List Command) (extra : List Name) (large : Bool) :
    let names := extra ++ vocabulary xs
    Labels (index names) (keysAt names) xs ∧
      ∀ n ∈ extra, ¬ exportedNames xs n →
        Direct (directory (keysAt names) large xs (index names)) (symbol names n) n := by
  have more : vocabulary xs ⊆ extra ++ vocabulary xs := fun _ h => List.mem_append_right _ h
  exact ⟨labels more,fun _ h => direct large more (List.mem_append_left _ h)⟩

end FiniteIndex

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
