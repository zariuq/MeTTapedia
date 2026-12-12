module

public import Mettapedia.Languages.MeTTa.HE.TypeCheck
public import Mettapedia.Languages.MeTTa.HE.ArgumentAdmission
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement

/-!
# Executing HE's structural argument check

The executable applicability query uses the same left-to-right argument loop and return-type
checks in both profiles. On a structural parameter it supplies the unchanged bindings without
calling the inferred-type lookup. Other parameters still run the historical query. This does
not replace the historical service: the two differ where a kind makes that query unnecessary.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.KindArgumentCode

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type
open Spec.Type.RuntimeRefinement (renameTypeVars argumentKindCut_renameTypeVars_iff)
open Spec.Eval (MetaTypeRel)
open Spec.Eval.Completed (KindArgumentAdmissionRel ArgumentChecksRel Frame Policy)
open Mettapedia.Machines.ReadOnlyQuery

def hold (subject formal : Atom) : Bool := formal == Atom.atomType || formal == getMetaType subject

theorem hold_iff (subject formal : Atom) :
    hold subject formal = true ↔ ArgumentKindCut formal (getMetaType subject) := by
  rw [argumentKindCut_metaType_iff]
  simp only [hold, Bool.or_eq_true, beq_iff_eq]

theorem hold_renaming (rename : String → String) (subject formal : Atom) :
    hold (renameTypeVars rename subject) (renameTypeVars rename formal) = hold subject formal := by
  apply Bool.eq_iff_iff.mpr
  simp only [hold_iff, argumentKindCut_renameTypeVars_iff]

def argument (space : Space) (subject formal : Atom) (bindings : Bindings) (lookup : TypeLookup) :=
  TypeCheckDepth.argumentQuery space subject formal bindings lookup hold

def function (expression signature expected : Atom) (space : Space) (bindings : Bindings) (lookup : TypeLookup) :=
  TypeCheckDepth.functionQuery expression signature expected space bindings lookup hold

theorem held_argument_no_queries (space : Space) (subject formal : Atom) (bindings : Bindings)
    (lookup : TypeLookup) (depth : Nat) (cut : ArgumentKindCut formal (getMetaType subject)) :
    run (evalMatch depth) (argument space subject formal bindings lookup) = ⟨[.inr bindings], []⟩ := by
  simp only [argument, TypeCheckDepth.argumentQuery, (hold_iff ..).mpr cut, ite_true, run]

theorem inferred_argument_same_as_historical (space : Space) (subject formal : Atom) (bindings : Bindings)
    (lookup : TypeLookup) (cut : ¬ ArgumentKindCut formal (getMetaType subject)) :
    argument space subject formal bindings lookup = TypeCheckDepth.argumentQuery space subject formal bindings lookup := by
  have notHeld : hold subject formal ≠ true := fun yes => cut ((hold_iff ..).mp yes)
  simp only [argument, TypeCheckDepth.argumentQuery, notHeld, ite_false, Bool.false_eq_true]

theorem meta_total (subject : Atom) : MetaTypeRel subject (getMetaType subject) := by
  cases subject <;> constructor

theorem meta_unique {subject kind : Atom} (kindOf : MetaTypeRel subject kind) : kind = getMetaType subject := by
  cases kindOf <;> rfl

/-- The same test separates the authored role from the historical inferred-type service.
On the structural branch there is exactly the incoming frame and no error; on the other
branch the whole historical check is still required. -/
theorem admission_iff (space : Space) (lookup : TypeLookupRel) (policy : Policy)
    (expression subject formal : Atom) (position : Nat) (before : Frame)
    (frames : List Frame) (errors : List Atom) :
    KindArgumentAdmissionRel space lookup policy expression subject formal position before frames errors ↔
      if hold subject formal then frames = [before] ∧ errors = []
      else ArgumentChecksRel space lookup policy expression subject formal position [before] frames errors := by
  by_cases held : hold subject formal = true
  · have cut := (hold_iff ..).mp held
    simp only [held, ite_true]
    exact ⟨KindArgumentAdmissionRel.kind_exact (meta_total subject) cut,
      fun ⟨frames, errors⟩ => frames ▸ errors ▸ .kind (meta_total subject) cut⟩
  · simp [held]
    have notByKind : ∀ kind, MetaTypeRel subject kind → ¬ArgumentKindCut formal kind := by
      intro kind actual cut
      rw [meta_unique actual] at cut
      exact held ((hold_iff ..).mpr cut)
    constructor
    · intro admitted
      cases admitted with
      | kind actual cut => exact (notByKind _ actual cut).elim
      | inferred _ checked => exact checked
    · exact KindArgumentAdmissionRel.inferred notByKind

/-- If every formal holds its actual operand, changing the inferred type service cannot even
change the query program. This is an input dependency result, not just equality of final answers. -/
theorem held_arguments_ignore_lookup (space : Space) (expression : Atom) (args formals : List Atom)
    (structural : List.Forall₂ (fun operand formal => hold operand formal = true) args formals)
    (first second : TypeLookup) (before : List Bindings) (errors : List Atom) (position : Nat) :
    TypeCheckDepth.argumentsQuery args formals expression before errors space position first hold =
      TypeCheckDepth.argumentsQuery args formals expression before errors space position second hold := by
  induction structural generalizing before errors position with
  | nil => rfl
  | cons holds _ ih =>
    simp only [TypeCheckDepth.argumentsQuery, TypeCheckDepth.argumentQuery, holds, ite_true, ih]

end Mettapedia.Languages.MeTTa.HE.KindArgumentCode
