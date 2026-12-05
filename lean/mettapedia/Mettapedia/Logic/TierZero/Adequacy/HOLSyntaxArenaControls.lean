import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaEncoding

namespace Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena.Controls
open Mettapedia.Languages.OpenTheory

local instance : DecidableEq Ty := fun a b =>
  decidable_of_iff (Ty.same a b = true) (Ty.same_eq_true_iff a b)

local instance : DecidableEq DBTerm := fun a b =>
  decidable_of_iff (DBTerm.same a b = true) (DBTerm.same_eq_true_iff a b)

private def a := Name.global "A"
private def b := Name.global "B"
private def x := Name.global "x"
private def left := Name.global "left"
private def alpha := Ty.var a
private def beta := Ty.var b

private def result? (rows : List Row) (i : Nat) : Option DBTerm := do
  let cache ← replay rows
  return (← readClosed cache i).term

private def scopePrefix : List Row :=
  [⟨.rootScope,[]⟩, ⟨.tyVar a,[]⟩, ⟨.binder,[0,1]⟩, ⟨.bound 2,[2]⟩]

theorem sibling_refused :
    (replay (scopePrefix ++ [⟨.binder,[0,1]⟩, ⟨.abs,[4,3]⟩])).isNone = true := by decide +kernel

theorem open_export_refused :
    (result? scopePrefix 3).isNone = true := by decide +kernel

theorem reference_cycle_refused :
    (replay [⟨.tyApp,[1]⟩,⟨.tyApp,[0]⟩]).isNone = true := by decide +kernel

theorem wrong_sort_refused :
    (replay (scopePrefix ++ [⟨.constant,[0,1,1]⟩])).isNone = true := by decide +kernel

/-- Weakening across a child binder shifts the shared parent's zero to one. -/
theorem nested_distinguishes_outer :
    result? (scopePrefix ++ [⟨.binder,[2,1]⟩, ⟨.weaken,[4,3]⟩, ⟨.abs,[4,5]⟩,
      ⟨.abs,[2,6]⟩]) 7 = some (.abs alpha (.abs alpha (.bound 1))) := by decide +kernel

private def diamond : List Row :=
  [⟨.rootScope,[]⟩, ⟨.tyVar a,[]⟩, ⟨.opSymbol TypeOp.function,[]⟩, ⟨.tyApp,[2,1,1]⟩,
   ⟨.tyApp,[2,1,3]⟩, ⟨.free left,[0,4]⟩, ⟨.free x,[0,1]⟩, ⟨.app,[5,6]⟩, ⟨.app,[7,6]⟩]

theorem shared_diamond :
    let f := DBTerm.free ⟨left,.function alpha (.function alpha alpha)⟩
    let arg := DBTerm.free ⟨x,alpha⟩
    result? diamond 8 = some (.app (.app f arg) arg) := by decide +kernel

private def identity : List Row := scopePrefix ++ [⟨.abs,[2,3]⟩]

theorem beta_reads_actual_redex :
    result? (identity ++ [⟨.free x,[0,1]⟩, ⟨.app,[4,5]⟩, ⟨.beta,[6]⟩]) 7 =
      some (.free ⟨x,alpha⟩) := by decide +kernel

theorem non_redex_refused : (replay (identity ++ [⟨.beta,[4]⟩])).isNone = true := by decide +kernel

/-- The replacement for a free variable under a lambda stays free. -/
theorem substitution_preserves_free_variable :
    result? (scopePrefix ++ [⟨.free left,[2,1]⟩, ⟨.abs,[2,4]⟩,
      ⟨.free x,[0,1]⟩, ⟨.free left,[0,1]⟩, ⟨.termMap,[6,7]⟩, ⟨.inst,[5,8]⟩]) 9 =
      some (.abs alpha (.free ⟨x,alpha⟩)) := by decide +kernel

theorem substitution_type_mismatch_refused :
    (replay (identity ++ [⟨.tyVar b,[]⟩, ⟨.free x,[0,5]⟩, ⟨.free left,[0,1]⟩,
      ⟨.termMap,[6,7]⟩, ⟨.inst,[4,8]⟩])).isNone = true := by decide +kernel

theorem instantiation_under_binder :
    result? (identity ++ [⟨.tyVar b,[]⟩, ⟨.typeMap,[5,1]⟩, ⟨.instType,[4,6]⟩]) 7 =
      some (.abs beta (.bound 0)) := by decide +kernel

/-- Applying (lambda x. lambda y. x) to an outer bound variable leaves the
occurrence attached to its original owner under the retained lambda. -/
theorem open_beta_avoids_capture :
    result? (scopePrefix ++ [⟨.binder,[2,1]⟩, ⟨.binder,[4,1]⟩,
      ⟨.bound 4,[5]⟩, ⟨.abs,[5,6]⟩, ⟨.abs,[4,7]⟩,
      ⟨.app,[8,3]⟩, ⟨.beta,[9]⟩, ⟨.abs,[2,10]⟩]) 11 =
      some (.abs alpha (.abs alpha (.bound 1))) := by decide +kernel

theorem open_beta_drops_spent_binder :
    result? (scopePrefix ++ [⟨.binder,[2,1]⟩, ⟨.bound 2,[4]⟩, ⟨.abs,[4,5]⟩,
      ⟨.app,[6,3]⟩, ⟨.beta,[7]⟩, ⟨.abs,[2,8]⟩]) 9 =
      some (.abs alpha (.bound 0)) := by decide +kernel

private def instantiatedOpen := scopePrefix ++
  [⟨.tyVar b,[]⟩,⟨.typeMap,[4,1]⟩,⟨.instType,[3,5]⟩,⟨.instType,[2,5]⟩]

theorem instantiated_open_scope :
    result? (instantiatedOpen ++ [⟨.abs,[7,6]⟩]) 8 =
      some (.abs beta (.bound 0)) := by decide +kernel

theorem stale_scope_after_type_substitution_refused :
    (replay (instantiatedOpen ++ [⟨.abs,[2,6]⟩])).isNone = true := by decide +kernel

theorem term_substitution_inside_open_scope :
    result? (scopePrefix ++ [⟨.free x,[0,1]⟩,⟨.free left,[0,1]⟩,⟨.termMap,[4,5]⟩,
      ⟨.free left,[2,1]⟩,⟨.inst,[7,6]⟩,⟨.abs,[2,8]⟩]) 9 =
      some (.abs alpha (.free ⟨x,alpha⟩)) := by decide +kernel

private def diamondCanonical : CanonicalTerm :=
  let ty := Ty.function alpha (.function alpha alpha)
  let f := DBTerm.free ⟨left,ty⟩
  let arg := DBTerm.free ⟨x,alpha⟩
  ⟨.app (.app f arg) arg,alpha,by decide +kernel⟩

private def apps (rows : List Row) : List (List Nat) :=
  rows.filterMap fun r => match r.head with
    | .app => some r.refs
    | _ => none

/-- The compiler issues one occurrence of the argument referenced by both
applications. Declining all sharing remains a valid and larger encoding. -/
theorem compiler_shares_diamond :
    let shared := (encodeClosed #[] diamondCanonical).growth.rows
    let tree := (encodeClosed #[] diamondCanonical (fun _ _ => none)).growth.rows
    shared.length < tree.length ∧
    (match apps shared with
     | [[_,a],[_,b]] => a == b
     | _ => false) = true := by decide +kernel

theorem stale_hint_cannot_capture :
    let c : Cache := #[.term [(1,alpha)] (.bound 0)]
    (validateHit (fun _ _ => some 0) c (.term [(2,alpha)] (.bound 0))).isNone = true := by decide +kernel

theorem bad_hint_falls_back :
    let body := encodeClosed #[] diamondCanonical (fun _ _ => some 0)
    (replay body.growth.rows).bind (fun c => readClosed c body.root.id) = some diamondCanonical :=
  encoded_closed_roundtrip _ _

end Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena.Controls
