module

public import Mettapedia.Logic.LP.MutualInstantiation
public import Mettapedia.Logic.LP.TotalUnification
public import Mettapedia.Logic.LP.VariantMatching

/-!
# One variant witness for a projected unification answer

The observation is a word of terms (for example, caller images followed
by an entered body). Principal answers may choose different variable
representatives. The witness renames the entire observation at once,
preserving sharing across fields, not just within each field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ProjectedUnifierWords

open MutualInstantiation VariantMatching

variable {σ : LPSignature} [DecidableEq σ.vars]

/-- Mutual generality transports all caller and body observations by one
injective variable renaming, even for an arbitrary ordered subword. -/
theorem mutually_general_variant (first second : Subst σ) (observed : List (Term σ))
    (advanced : first.moreGeneral second) (recovered : second.moreGeneral first) :
    VariantBatch (observed.map first.applyTerm) (observed.map second.applyTerm) := by
  obtain ⟨forward, next⟩ := moreGeneral_on_terms first second advanced
  obtain ⟨backward, old⟩ := moreGeneral_on_terms second first recovered
  have undo (term : Term σ) :
      backward.applyTerm (forward.applyTerm (first.applyTerm term)) = first.applyTerm term := by
    rw [← next term, ← old term]
  refine ⟨variableImage forward, ?_, ?_⟩
  · intro x xSeen y ySeen same
    obtain ⟨xImage, xInside, hx⟩ := xSeen
    obtain ⟨yImage, yInside, hy⟩ := ySeen
    obtain ⟨xt, _, rfl⟩ := List.mem_map.mp xInside
    obtain ⟨yt, _, rfl⟩ := List.mem_map.mp yInside
    have xBack := variable_images_retract forward backward _ (undo xt) x hx
    have yBack := variable_images_retract forward backward _ (undo yt) y hy
    exact xBack.symm.trans ((congrArg (variableImage backward) same).trans yBack)
  · rw [List.map_map]
    apply List.map_congr_left
    intro term _
    exact (rename_of_retraction forward backward _ (undo term)).trans (next term).symm

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def observation (caller : List σ.vars) (body : Term σ) : List (Term σ) :=
  caller.map Term.var ++ [body]

/-- The executable variant check accepts every principal implementation
against the reference MGU after projecting the same observation. This
does not identify arbitrary satisfying but overspecialized answers. -/
theorem principal_image_checked (equations : List (Term σ × Term σ)) (caller : List σ.vars)
    (body : Term σ) (reference implementation : Subst σ)
    (computed : unifyTotal equations = some reference)
    (solves : Unifies implementation equations)
    (principal : ∀ answer, Unifies answer equations → implementation.moreGeneral answer) :
    ∃ witness, VariantMatching.solve
      ((observation caller body).map reference.applyTerm)
      ((observation caller body).map implementation.applyTerm) = some witness := by
  apply VariantMatching.solve_complete
  exact mutually_general_variant _ _ _
    (unifyTotal_mgu _ reference computed implementation solves)
    (principal reference (unifyTotal_sound _ reference computed))

/-- Two separately checked output fields may agree while their shared
variable has been split. An ordered joint check refuses exactly this
counterexample. -/
theorem separate_variants_can_split (kept first second : σ.vars) (distinct : first ≠ second) :
    VariantBatch [.var kept] [.var first] ∧ VariantBatch [.var kept] [.var second] ∧
      VariantMatching.solve (σ := σ) [.var kept, .var kept] [.var first, .var second] = none := by
  have one (target : σ.vars) : VariantBatch [.var kept] [.var target] := by
    refine ⟨fun _ => target, ?_, rfl⟩
    intro x hx y hy _
    obtain ⟨term, member, seen⟩ := hx
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨other, present, depicts⟩ := hy
    obtain rfl := List.mem_singleton.mp present
    exact (by simpa [Term.freeVars] using seen : x = kept).trans
      (by simpa [Term.freeVars] using depicts : y = kept).symm
  refine ⟨one first, one second, (VariantMatching.solve_none_iff _ _).mpr ?_⟩
  rintro ⟨r, _, aligned⟩
  have names : r kept = first ∧ r kept = second := by
    simpa [UnificationRenaming.rename, Subst.applyTerm] using aligned
  exact distinct (names.1.symm.trans names.2)

/-- The observer may reserve actual names for particular expected classes,
as with caller names, and admit other names only under its local-frame law. -/
def AnchoredVariant (allows : σ.vars → σ.vars → Bool) (ps qs : List (Term σ)) : Prop :=
  ∃ r : σ.vars → σ.vars, Set.InjOn r {x | Occurs ps x} ∧
    ps.map (UnificationRenaming.rename r) = qs ∧
    ∀ x, Occurs ps x → allows x (r x) = true

def anchoredCheck (allows : σ.vars → σ.vars → Bool) (ps qs : List (Term σ)) :
    Option (List (σ.vars × σ.vars)) := do
  let pairs ← VariantMatching.solve ps qs
  if pairs.all (fun p => allows p.1 p.2) then some pairs else none

private theorem solve_collected {ps qs : List (Term σ)} {pairs : List (σ.vars × σ.vars)}
    (accepted : VariantMatching.solve ps qs = some pairs) :
    VariantMatching.collect ps qs = some pairs := by
  cases h : VariantMatching.collect ps qs with
  | none => simp [VariantMatching.solve, h] at accepted
  | some raw =>
      by_cases good : partialBijection? raw = true
      · have same : raw = pairs := by simpa [VariantMatching.solve, h, good] using accepted
        exact congrArg some same
      · simp [VariantMatching.solve, h, good] at accepted

/-- Both variable-map directions and every observed name's authority
must hold for the same witness. This also characterizes when a guarded
viewer can accept a different variable representative. -/
theorem anchored_exact (allows : σ.vars → σ.vars → Bool) (ps qs : List (Term σ)) :
    (∃ pairs, anchoredCheck allows ps qs = some pairs) ↔ AnchoredVariant allows ps qs := by
  constructor
  · rintro ⟨pairs, accepted⟩
    cases h : VariantMatching.solve ps qs with
    | none => simp [anchoredCheck, h] at accepted
    | some raw =>
        by_cases guard : raw.all (fun p => allows p.1 p.2) = true
        · obtain ⟨bij, injective, aligned⟩ := VariantMatching.solve_sound ps qs raw h
          refine ⟨lookup raw, injective, aligned, ?_⟩
          intro x seen
          obtain ⟨y, mem⟩ := (collect_domain ps qs raw (solve_collected h) x).mpr seen
          rw [lookup_agrees raw bij x y mem]
          exact List.all_eq_true.mp guard (x, y) mem
        · simp [anchoredCheck, h, guard] at accepted
  · rintro ⟨r, injective, aligned, held⟩
    obtain ⟨pairs, accepted⟩ := VariantMatching.solve_complete ps qs ⟨r, injective, aligned⟩
    obtain ⟨raw, collected, agrees⟩ := collect_complete ps qs r aligned
    have same := Option.some.inj (collected.symm.trans (solve_collected accepted))
    subst raw
    have guard : pairs.all (fun p => allows p.1 p.2) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨x, y⟩ mem
      have seen := (collect_domain ps qs pairs collected x).mp ⟨y, mem⟩
      simpa only [agrees x y mem] using held x seen
    exact ⟨pairs, by simp [anchoredCheck, accepted, guard]⟩

/-- A sole returned variable may be a syntactic variant and still have
the wrong origin for the caller's observation. -/
theorem wrong_anchor_refused (allows : σ.vars → σ.vars → Bool) (expected actual : σ.vars)
    (denied : allows expected actual = false) :
    anchoredCheck allows [.var expected] [.var actual] = none := by
  cases found : anchoredCheck allows [.var expected] [.var actual] with
  | none => rfl
  | some witness =>
      obtain ⟨r, _, aligned, held⟩ := (anchored_exact allows _ _).mp ⟨witness, found⟩
      have same : r expected = actual := by
        simpa [UnificationRenaming.rename, Subst.applyTerm] using aligned
      have closed := held expected ⟨.var expected, by simp, by simp [Term.freeVars]⟩
      rw [same, denied] at closed
      contradiction

end Mettapedia.Logic.LP.ProjectedUnifierWords
