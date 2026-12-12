module

public import Mettapedia.Logic.LP.VariantMatching

/-! The variant solver compares an entire tuple of terms with one shared
renaming. Exact success of that solver is an equivalence relation. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.VariantMatching

open UnificationRenaming

variable {σ : LPSignature} [DecidableEq σ.vars]

theorem occurs_renamed_iff (terms : List (Term σ)) (names : σ.vars → σ.vars) (name : σ.vars) :
    Occurs (terms.map (rename names)) name ↔ ∃ original, Occurs terms original ∧ names original = name := by
  constructor
  · rintro ⟨term, atTerm, member⟩
    obtain ⟨original, atOriginal, rfl⟩ := List.mem_map.mp atTerm
    obtain ⟨oldName, present, equal⟩ := StructuralTestRenaming.mem_freeVars_rename.mp member
    exact ⟨oldName, ⟨original, atOriginal, present⟩, equal.symm⟩
  · rintro ⟨original, ⟨term, member, appears⟩, rfl⟩
    exact ⟨rename names term, List.mem_map.mpr ⟨term, member, rfl⟩,
      StructuralTestRenaming.mem_freeVars_rename.mpr ⟨original, appears, rfl⟩⟩

theorem VariantBatch.refl (terms : List (Term σ)) : VariantBatch terms terms := by
  refine ⟨id, fun _ _ _ _ equal => equal, ?_⟩
  have pointwise : rename (σ := σ) id = id := funext rename_id
  rw [pointwise, List.map_id]

theorem VariantBatch.symm {first second : List (Term σ)} (same : VariantBatch first second) :
    VariantBatch second first := by
  classical
  obtain ⟨forward, injective, rfl⟩ := same
  let backward := fun name => if atName : ∃ old, Occurs first old ∧ forward old = name then atName.choose else name
  have retract (old : σ.vars) (present : Occurs first old) : backward (forward old) = old := by
    let witnessed : ∃ firstName, Occurs first firstName ∧ forward firstName = forward old := ⟨old, present, rfl⟩
    simp only [backward, dite_eq_left witnessed]
    exact injective witnessed.choose_spec.1 present witnessed.choose_spec.2
  refine ⟨backward, ?_, ?_⟩
  · intro one onePresent two twoPresent equal
    obtain ⟨left, atLeft, rfl⟩ := (occurs_renamed_iff _ _ _).mp onePresent
    obtain ⟨right, atRight, rfl⟩ := (occurs_renamed_iff _ _ _).mp twoPresent
    rw [retract left atLeft, retract right atRight] at equal
    rw [equal]
  · simp only [List.map_map, Function.comp_def, rename_comp]
    conv_rhs => rw [← List.map_id first]
    apply List.map_congr_left
    intro term present
    apply Subst.applyTerm_eq_self
    intro name appears
    exact congrArg Term.var (retract name ⟨term, present, appears⟩)

theorem VariantBatch.trans {first second third : List (Term σ)} (left : VariantBatch first second)
    (right : VariantBatch second third) : VariantBatch first third := by
  obtain ⟨one, firstInj, rfl⟩ := left
  obtain ⟨two, secondInj, rfl⟩ := right
  refine ⟨two ∘ one, ?_, ?_⟩
  · intro x hx y hy equal
    exact firstInj hx hy (secondInj ((occurs_renamed_iff _ _ _).mpr ⟨x, hx, rfl⟩)
      ((occurs_renamed_iff _ _ _).mpr ⟨y, hy, rfl⟩) equal)
  · simp only [List.map_map, Function.comp_def, rename_comp]

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def sameVariant (first second : List (Term σ)) : Bool := (solve first second).isSome

theorem same_variant_iff (first second : List (Term σ)) :
    sameVariant first second = true ↔ VariantBatch first second := by
  constructor
  · intro accepted
    obtain ⟨names, exactNames⟩ := Option.isSome_iff_exists.mp accepted
    have solved := solve_sound first second names exactNames
    exact ⟨lookup names, solved.2.1, solved.2.2⟩
  · intro variant
    obtain ⟨names, exactNames⟩ := solve_complete _ _ variant
    exact Option.isSome_iff_exists.mpr ⟨names, exactNames⟩

theorem solve_keeps_private {first second : List (Term σ)} {pairs : List (σ.vars × σ.vars)}
    (solved : solve first second = some pairs) (name : σ.vars) (outside : ¬ Occurs first name) :
    lookup pairs name = name := by
  have collected : collect first second = some pairs := by
    cases entries : collect first second with
    | none => simp [solve, entries] at solved
    | some offered =>
      by_cases bijection : partialBijection? offered = true
      · simpa [solve, entries, bijection] using solved
      · simp [solve, entries, bijection] at solved
  have absent : pairs.find? (fun pair => pair.1 == name) = none := by
    apply List.find?_eq_none.mpr
    intro ⟨source, target⟩ present matched
    have same : source = name := eq_of_beq matched
    subst source
    exact outside ((collect_domain first second pairs collected name).mp ⟨target, present⟩)
  simp [lookup, absent]

/-- Transport a larger payload without identifying a private variable with
an exposed one. Mere variant equality of the exposed tuple is not enough;
the target's exposed names must be apart from the source's private names. -/
theorem solve_injective_with_private {first second : List (Term σ)} {pairs : List (σ.vars × σ.vars)}
    (solved : solve first second = some pairs) (support : Set σ.vars)
    (apart : ∀ name ∈ support, ¬ Occurs first name → ¬ Occurs second name) :
    Set.InjOn (lookup pairs) support := by
  have fromSolve := solve_sound first second pairs solved
  have publicImage (name : σ.vars) (seenName : Occurs first name) : Occurs second (lookup pairs name) := by
    rw [← fromSolve.2.2, occurs_renamed_iff]
    exact ⟨name, seenName, rfl⟩
  intro left leftIn right rightIn same
  by_cases leftPublic : Occurs first left <;> by_cases rightPublic : Occurs first right
  · exact fromSolve.2.1 leftPublic rightPublic same
  · have atRight := publicImage left leftPublic
    rw [same, solve_keeps_private solved right rightPublic] at atRight
    exact (apart right rightIn rightPublic atRight).elim
  · have atLeft := publicImage right rightPublic
    rw [← same, solve_keeps_private solved left leftPublic] at atLeft
    exact (apart left leftIn leftPublic atLeft).elim
  · simpa only [solve_keeps_private solved left leftPublic, solve_keeps_private solved right rightPublic] using same

end Mettapedia.Logic.LP.VariantMatching
