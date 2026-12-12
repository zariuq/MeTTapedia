module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.WorldReactions
public import Mettapedia.GSLT.Compilation.Hosting.Measures

/-!
# Mobile ambients on nested worlds: the correspondence

Mobile ambients with restriction, processes read through their canonical forms (`Nested.source`), and the store of
nested worlds under the ambient rules (`Ambients.target`) correspond weakly (`correspondence`). Heating is silent, its
potential the size of the atoms heating takes apart; opening, entering and exiting are observed; a sound state shows
the process it reads back, and at most one.

* **Every firing is heating or a source step** (`readStep`, from `WorldFirings`).
* **Every source step is heating and one firing** (`forward`): heating reaches a heated state related to the same
  process (`heat_all`). Placed apart from its issued names, its names and the public names (`exists_placement`), its
  named block holds the step's reaction (`named_reaction`), and the reaction fires as an entering, an exiting or an
  opening (`enter_reaction`, `exit_reaction`, `open_reaction`), reaching a state that shows the step's reduct.
* **A process is related to its state** (`initial_related`): a closed typed ambient process that replicates nothing,
  its names public, alone at the root with nothing issued.
* **Not strict** (`not_strict`): inaction is related to its state, and heating takes it apart.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType isObjectPattern isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Members bag_typed labels labelsList size sizeList)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc coreSignature)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (procType)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (canonA canonA_eq_iff)
open Mettapedia.Languages.ProcessCalculi.Ambient.Steps (LocRedex step_typed)

/-! ## Every source step is heating and one firing -/

/-- **Every source step is silent heating and one reacting firing**: heating reaches a heated state; placed apart from
the public names, its named block holds the step's reaction, which fires. -/
theorem forward {publicNames : Finset String} {a b : Pattern} {σ : State} (related : Related publicNames a σ)
    (stepped : source.Step a b) :
    ∃ σ₁ σ₂, Relation.ReflTransGen (SilentStep (target publicNames) (Related publicNames) (fun _ σ => potential σ) a)
        σ σ₁ ∧ (target publicNames).Step σ₁ σ₂ ∧ Related publicNames b σ₂ ∧ Related publicNames b σ₂ := by
  obtain ⟨τ, path, related', heated⟩ := heat_all (potential σ) σ le_rfl related
  obtain ⟨names, distinct, members, shown⟩ := related'.shows
  obtain ⟨process, reduct, typed, object, key, key', raw⟩ := stepped
  obtain ⟨placed, placement, hidden⟩ := exists_placement distinct τ.1 publicNames
  obtain ⟨redex, rest, split, reads⟩ :=
    named_reaction related'.sound heated shown placement typed object key raw
  obtain ⟨reductTyped, reductObject⟩ := step_typed raw typed object
  have fired : ∃ τ', Step (AmbientRule publicNames) τ τ' ∧ Related publicNames b τ' := by
    cases redex with
    | move entering parent mover destination moverName destinationName continuation =>
        cases entering
        · exact exit_reaction related' heated distinct members placement hidden reductTyped reductObject key' rfl
            split reads
        · exact enter_reaction related' heated distinct members placement hidden reductTyped reductObject key' rfl
            split reads
    | «open» place location name continuation =>
        exact open_reaction related' heated distinct members placement hidden reductTyped reductObject key' rfl
          split reads
  obtain ⟨τ', step, related''⟩ := fired
  exact ⟨τ, τ', path, step, related'', related''⟩

/-! ## The correspondence -/

/-- **Mobile ambients with restriction and the store of nested worlds correspond weakly**: heating is silent, its
potential the size of the atoms heating takes apart; opening, entering and exiting are observed; a sound state shows
the process it reads back. -/
noncomputable def correspondence (publicNames : Finset String) : WeakCorrespondence source (target publicNames) where
  related := Related publicNames
  shows := Related publicNames
  shows_unique := fun first second => shows_unique first.sound first.shows second.shows
  potential := fun _ σ => potential σ
  readStep := fun related stepped =>
    (readStep related stepped).imp id fun ⟨b, step, related'⟩ => ⟨b, step, related', related'⟩
  forward := forward

/-! ## The state of a process -/

/-- **A process is related to its state**: a closed typed ambient process that replicates nothing, its free names
public, alone at the root with nothing issued, shows its own key. -/
theorem initial_related {publicNames : Finset String} {process : Pattern}
    (typed : HasType ambientCoreCalc nameContext [] process procType) (object : isObjectPattern process = true)
    (plain : "ARep" ∉ labels process) (closed : ∀ name ∈ freeVars process, name ∈ publicNames) :
    Related publicNames (canonA process) (initial process) := by
  have atoms : allAtoms (initial process).1 = [process] := rfl
  refine ⟨⟨rfl, fun world member => absurd member List.not_mem_nil, fun atom member => ?_, fun atom member => ?_,
    fun _ member => absurd member (Set.notMem_empty _), fun name member => .inl (closed name ?_)⟩,
    [], List.nodup_nil, fun name => by simp [initial], ?_⟩
  · rw [atoms, List.mem_singleton] at member
    subst member
    exact ⟨typed, object⟩
  · rw [atoms, List.mem_singleton] at member
    subst member
    exact plain
  · simpa [initial, namesOf, namesOf.namesList] using member
  · have bagTyped : HasType ambientCoreCalc nameContext [] (.collection .hashBag [process] none) procType :=
      bag_typed (Members.cons typed Members.nil : Members ambientCoreCalc ambientBlock nameContext [] [process])
    have bagObject : isObjectPattern (.collection .hashBag [process] none) = true := by
      simp [isObjectPattern, isObjectPatternList, object]
    exact (canonA_eq_iff nameContext_names bagTyped bagObject typed object).mpr (bag_single typed)

/-! ## Heating is silent -/

/-- **Not strict**: inaction is related to its state, and heating takes inaction apart, so the state's potential is not
zero. -/
theorem not_strict (publicNames : Finset String) : ¬ Strict (correspondence publicNames) := fun strict => by
  have related := initial_related (publicNames := publicNames) (process := .apply "AZero" [])
    coreSignature.unit_typed (by simp [isObjectPattern, isObjectPatternList]) (by simp [labels, labelsList])
    (by simp [freeVars])
  have zero := strict related
  simp [correspondence, potential, initial, allAtoms, allAtoms.allAtomsList, Heatable, size, sizeList] at zero

#print axioms forward
#print axioms correspondence
#print axioms initial_related
#print axioms not_strict

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
