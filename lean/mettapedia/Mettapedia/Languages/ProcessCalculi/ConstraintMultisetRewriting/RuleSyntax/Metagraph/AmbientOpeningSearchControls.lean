module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpeningSearch
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpeningSearch
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.List.Sort

@[expose] public section

/-!
# Equal results do not identify opening choices

Two equal openers and two equal compartments give four live pairs.
Sorting or projecting the answers before tracking those pairs would
collapse them. A raw-order grant gives a negative permutation case.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening.SearchControls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open AmbientMobility (bag ambient)

def name : Pattern := .fvar "shell"
def zero : Pattern := .apply "AZero" []
def opener : Pattern := .apply "AOpen" [name,zero]
def box := ambient name (bag [zero])

def xs := [opener,opener,box,box]
def ys := [opener,box,opener,box]
def permit (_ _ _ : Pattern) := true

private theorem mixed : xs.Perm ys :=
  .cons opener (.swap box opener [box])

def values (allow : Grant) (ps : List Pattern) : Finset (Option Pattern) :=
  (search allow ps).image fun pair => (release allow pair.1 pair.2 (bag ps)).map canon

theorem four_choices_but_one_value :
    search permit xs = {(0,2),(0,3),(1,2),(1,3)} ∧
    search permit ys = {(0,1),(0,3),(2,1),(2,3)} ∧
    (values permit xs).card = 1 ∧ (observations permit xs).card = 4 ∧
      observations permit ys = observations permit xs := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · exact (observations_exact permit (by intro as_ bs _ op b; rfl) mixed).symm

theorem swapping_equal_openers_relabels_the_choices :
    let e := Equiv.swap 0 1
    BagOccurrencePairs.relabel e (0,2) = (1,2) ∧
      (search permit xs).map (BagOccurrencePairs.relabel e).toEmbedding = search permit xs := by
  refine ⟨by decide_cbv,?_⟩
  apply search_relocated permit (by intro as_ bs _ op b; rfl) (.refl _) (Equiv.swap 0 1)
  intro i
  match i with
  | 0 => decide_cbv
  | 1 => decide_cbv
  | k+2 => simp [Equiv.swap_apply_def]

def byOrder (entry _ _ : Pattern) := decide (entry = bag xs)

theorem grant_that_observes_order_cannot_use_the_transport :
    (search byOrder xs).card = 4 ∧ (search byOrder ys).card = 0 ∧ ¬ Reorderable byOrder := by
  refine ⟨by decide_cbv,by decide_cbv,fun stable => ?_⟩
  have different : byOrder (bag xs) opener box ≠ byOrder (bag ys) opener box := by decide_cbv
  exact different (stable mixed opener box)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening.SearchControls

end
