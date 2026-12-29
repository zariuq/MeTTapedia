module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryContinuation

/-!
# A direct reading of a mixed article using only earlier signatures

After each publication this reading drops its newly computed
equations. A provisional question retains the same earlier
signature and may repeat an already used name. For the indicated
events, the reading agrees with the full reference judgment and
returns exactly its visible signature with registrations removed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open LeanDeclarations.Revised (Admits)

namespace IndependentSignatures

open Revision.Core (result)
open MixedArticleAgreement (Action publications questions Question)
open BranchSchedule (Verified)

noncomputable section

def HeaderAction : Action → Prop
  | .publish e | .ask e => HeaderEvent e

inductive HeaderScan : Theory → List Action → Theory → Prop
  | empty {t} : HeaderScan t [] t
  | publish {t e rest u} : Admits .standard t e → HeaderScan (headers (e.commit t)) rest u →
      HeaderScan t (.publish e :: rest) u
  | ask {t e rest u} : Question .standard t e → HeaderScan t rest u →
      HeaderScan t (.ask e :: rest) u

variable {t u : Theory} {e : Event} {acts : List Action}

theorem after_headers (t : Theory) (e : Event) : headers (e.commit (headers t)) = headers (e.commit t) :=
  by cases e <;> rfl

theorem HeaderEvent.test (kind : HeaderEvent e) (history : Revision.History .standard t) :
    Question .standard t e ↔ Question .standard (headers t) e := by
  have check := kind.recheck history
  cases kind with
  | family | quotient => exact check
  | assumption =>
    exact ⟨fun h => ⟨h.1,assumption_without_equations history h.2⟩,
      fun h => ⟨h.1,DeclarationGrowth.single (header_subset t) h.1 h.2⟩⟩

theorem HeaderScan.exact (history : Revision.History .standard t)
    (kinds : ∀ a ∈ acts, HeaderAction a) : HeaderScan (headers t) acts u ↔
      Verified t acts ∧ u = headers (result t (publications acts)) := by
  induction acts generalizing t with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨⟨.empty,by nofun⟩,rfl⟩
    · rintro ⟨_,rfl⟩
      exact .empty
  | cons a rest ih =>
    have tail (b) (later : b ∈ rest) := kinds b (.tail _ later)
    cases a with
    | ask e =>
      have test := (show HeaderEvent e from kinds _ List.mem_cons_self).test history
      rw [Verified,publications,questions,List.forall_mem_cons]
      constructor
      · intro h
        cases h with
        | ask held after =>
          obtain ⟨⟨published,tests⟩,eq⟩ := (ih history tail).mp after
          exact ⟨⟨published,test.mpr held,tests⟩,eq⟩
      · rintro ⟨⟨published,held,tests⟩,eq⟩
        exact .ask (test.mp held) ((ih history tail).mpr ⟨⟨published,tests⟩,eq⟩)
    | publish e =>
      have check := (show HeaderEvent e from kinds _ List.mem_cons_self).recheck history
      rw [Verified,publications,questions,result,List.foldl_cons,Event.next_eq]
      constructor
      · intro h
        cases h with
        | publish held after =>
          have actual := check.mpr held
          rw [after_headers] at after
          obtain ⟨⟨published,tests⟩,eq⟩ := (ih (.step history actual.step) tail).mp after
          exact ⟨⟨.next actual published,tests⟩,eq⟩
      · rintro ⟨⟨run,tests⟩,eq⟩
        cases run with
        | next held later =>
          refine .publish (check.mp held) ?_
          rw [after_headers]
          exact (ih (.step history held.step) tail).mpr ⟨⟨later,tests⟩,eq⟩

end

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
