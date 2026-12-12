module

public import Mettapedia.Util.IncrementalNameWords

/-!
# Caller-anchored observations of one clause opening

The structural comparison of an opened clause converts matching variable
positions into pairs of names. The caller's images and the body's images
must admit one joint renaming. In addition, an actual name that is still a
caller coordinate must name that caller's residual reference class. Thus
the chosen representative may be fresh, but a surviving caller coordinate
cannot silently refer to a different class. A caller bound to a nonvariable
has no residual root class.

This is the name comparison after matching, not an assumption that the two
matchers compute the same substitution or evaluate the same bodies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.OrdinaryOpeningAlignment

open Mettapedia.Util.IncrementalNameAlignment

variable {K : Type} [DecidableEq K] [Hashable K]

abbrev CallerAnchors (K : Type) := List (K × Option K)

def Anchored (caller : CallerAnchors K) (links : Links K) : Prop :=
  ∀ image ∈ links, ∀ anchor ∈ caller, image.2 = anchor.1 → anchor.2 = some image.1

def anchorsOK (caller : CallerAnchors K) (links : Links K) : Bool :=
  links.all fun image =>
    caller.all fun anchor => decide (image.2 = anchor.1 → anchor.2 = some image.1)

omit [Hashable K] in
theorem anchors_exact (caller : CallerAnchors K) (links : Links K) :
    anchorsOK caller links = true ↔ Anchored caller links := by
  simp [anchorsOK,Anchored,List.all_eq_true,imp_iff_not_or]

def observe (caller : CallerAnchors K) (links : Links K) : Bool :=
  anchorsOK caller links && (extend empty links).isSome

theorem observe_exact (caller : CallerAnchors K) (links : Links K) :
    observe caller links = true ↔
      Anchored caller links ∧ ∃ rename : Equiv.Perm K, Obeys rename links := by
  simp [observe,anchors_exact,exact_extension (initial : Represents (empty : Table K) []),Obeys]

def check (caller : CallerAnchors K) (images actual : List (List K)) : Bool :=
  match groupLinks images actual with
  | none => false
  | some links => observe caller links

/-- Structural comparisons already agreed on variable versus rigid
positions. At this point accept exactly one common renaming across all
the projected fields, constrained by every surviving caller coordinate. -/
theorem check_exact (caller : CallerAnchors K) (images actual : List (List K)) :
    check caller images actual = true ↔
      ∃ rename : Equiv.Perm K, images.map (List.map rename) = actual ∧
        Anchored caller (images.flatten.zip actual.flatten) := by
  cases atWord : groupLinks images actual with
  | none =>
    simp only [check,atWord,Bool.false_eq_true,false_iff]
    rintro ⟨rename,rfl,_⟩
    have existsWord := group_collects rename images
    rw [atWord] at existsWord
    cases existsWord
  | some links =>
    have word : links = images.flatten.zip actual.flatten := by
      unfold groupLinks at atWord
      split at atWord <;> simp_all
    rw [check,atWord,observe_exact]
    constructor
    · rintro ⟨anchors,rename,obeys⟩
      exact ⟨rename,(group_forces atWord rename).mp obeys,word ▸ anchors⟩
    · rintro ⟨rename,same,anchors⟩
      exact ⟨word.symm ▸ anchors,rename,(group_forces atWord rename).mpr same⟩

namespace Controls

theorem fresh_representative_keeps_alias :
    check ([(13,some 1)] : CallerAnchors Nat) [[1],[1,1]] [[19],[19,19]] = true := by
  decide_cbv

/-- Each projection separately has a valid renaming. They disagree on
which name the original caller shares with its body. -/
theorem split_passes_separately_and_fails_jointly :
    check ([] : CallerAnchors Nat) [[1]] [[19]] = true ∧
      check ([] : CallerAnchors Nat) [[1]] [[20]] = true ∧
      check ([] : CallerAnchors Nat) [[1],[1]] [[19],[20]] = false := by
  decide_cbv

theorem fusion_is_not_a_renaming :
    check ([] : CallerAnchors Nat) [[1,2],[2,1]] [[19,19],[19,19]] = false := by
  decide_cbv

/-- A permutation exists, but it would exchange two live callers. -/
theorem caller_swap_is_not_private_alpha :
    check ([] : CallerAnchors Nat) [[1,2],[1,2]] [[14,13],[14,13]] = true ∧
      check ([(13,some 1),(14,some 2)] : CallerAnchors Nat)
        [[1,2],[1,2]] [[14,13],[14,13]] = false := by
  decide_cbv

theorem ground_caller_cannot_reappear_as_free :
    check ([(13,none)] : CallerAnchors Nat) [[1],[1]] [[13],[13]] = false := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.OrdinaryOpeningAlignment
