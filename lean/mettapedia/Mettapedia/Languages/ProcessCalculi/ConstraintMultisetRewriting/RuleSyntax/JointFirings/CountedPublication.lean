module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.CountedPorts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorFirstOrderChecks

/-! # Exact first-order publication from counted rows
The counted source bag and counted target bag are specified independently
of occurrence choices. This is the after-tells reading: target knowledge
must be consistent and there must be fresh output identities of each label.
A set of particular seen identities is not a counted observation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.CountedPorts
open KnowledgeTensorFirstOrder
open MeTTaCalculus.OccurrenceCommits (labels)
variable {T S O : Type*} [DecidableEq T] [DecidableEq O]

omit [DecidableEq O] in
theorem resource_count (lab : O → T) (state : Configuration T O) (t : T) :
    (resources lab state).count t = (fibre state.present lab t).card := by
  simp [resources,labels,Multiset.count_map,fibre,Finset.card,eq_comm]

/-- Every counted successor has an occurrence realisation, and every such
realisation publishes exactly the requested counts. Ports remain ordered
inside the use; this is not a count of distinct successor states. -/
theorem counted_successor_iff (A : SubstitutionAction T S) (program : Set (RuleInstance T)) (lab : O → T)
    (supply : ∀ (used : Finset O) (value : T), ∃ o, o ∉ used ∧ lab o = value)
    (use : Use T) (state : Configuration T O) (before after : Multiset T) (known : Set S)
    (counts : ∀ t, (fibre state.present lab t).card = before.count t) (consistent : known.Nonempty) :
    (checkedSystem A program).Fires use (knowledge A state) before known after ↔
      ∃ sel : Selection O, sel.Valid A lab use.rule state ∧ useOf lab (use.rule,sel) = use ∧
        use.rule ∈ program ∧ knowledge A (sel.result lab use.rule state) = known ∧
        ∀ t, (fibre (sel.result lab use.rule state).present lab t).card = after.count t := by
  have source : resources lab state = before :=
    Multiset.ext.mpr fun t => (resource_count lab state t).trans (counts t)
  rw [← source]
  constructor
  · intro step
    obtain ⟨sel,valid,used,declared,kn,bag⟩ := valid_of_checked_fires A program lab supply step consistent
    exact ⟨sel,valid,used,declared,kn,fun t =>
      (resource_count lab _ t).symm.trans (congrArg (Multiset.count t) bag)⟩
  · rintro ⟨sel,valid,used,declared,kn,cs⟩
    have target : resources lab (sel.result lab use.rule state) = after :=
      Multiset.ext.mpr fun t => (resource_count lab _ t).trans (cs t)
    have step := checked_fires_of_valid A program lab (firing := (use.rule,sel)) declared valid
    rwa [used,kn,target] at step

#print axioms counted_successor_iff
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.CountedPorts
