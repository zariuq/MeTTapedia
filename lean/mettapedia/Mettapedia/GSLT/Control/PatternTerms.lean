module

public import Mettapedia.GSLT.Control.EvaluationDeclarations
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# MeTTaIL patterns as terms of a term structure

An application is a constructor, named by its label, applied to its arguments. Every other pattern (a variable, a
binder, a substitution, a collection) is a leaf: evaluation declarations and dispatch do not inspect it, and dispatch
reads it only through yes/no questions.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL.Syntax

theorem Pattern.size_arg {label : String} {args : List Pattern} {a : Pattern} (member : a ∈ args) :
    sizeOf a < sizeOf (Pattern.apply label args) := by
  have := List.sizeOf_lt_of_mem member
  simp only [Pattern.apply.sizeOf_spec]
  omega

private theorem nodeCount_le_of_mem {a : Pattern} : ∀ {xs : List Pattern}, a ∈ xs →
    Mettapedia.OSLF.MeTTaIL.CoreReduction.nodeCount a ≤ Mettapedia.OSLF.MeTTaIL.CoreReduction.nodeCountList xs
  | _ :: xs, h => by
    rcases List.mem_cons.mp h with rfl | later
    · simp [Mettapedia.OSLF.MeTTaIL.CoreReduction.nodeCountList]
    · exact Nat.le_trans (nodeCount_le_of_mem later) (Nat.le_add_left _ _)

/-- **MeTTaIL patterns as terms**: applications are constructors, everything else a leaf. -/
abbrev TermView.ofPattern : TermView where
  Term := Pattern
  Con := String
  build := .apply
  view
    | .apply label args => some (label, args)
    | _ => none
  view_build _ _ := rfl
  build_view {t} {_} {_} viewed := by
    cases t <;> first | (cases viewed; rfl) | cases viewed
  size := Mettapedia.OSLF.MeTTaIL.CoreReduction.nodeCount
  size_arg {t} {_} {_} {_} viewed member := by
    cases t <;> first | (cases viewed; exact Nat.lt_succ_of_le (nodeCount_le_of_mem member)) | cases viewed

end Mettapedia.GSLT.Control
