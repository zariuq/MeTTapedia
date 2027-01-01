module

public import Mettapedia.GSLT.Dedukti.CaptureAssignment
public import Mettapedia.GSLT.Dedukti.DomainErasure

/-!
# A local capture between two independent captures

The two identity functions return the same fresh argument. Testing
only against the local occurrence misses the incompatible binder
types. Conversely, testing domains by syntax refuses a valid instance
when the domains become equal by an admitted rewrite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.Captures.Controls

open Mettapedia.GSLT.LanguageDef LF
open Example ConfluenceExamples DomainControls
open Mettapedia.Machines.ComparisonStrength

def P := Term.con "P"
def Q := Term.con "Q"
def first : Site := ⟨DomainControls.identity P,true⟩
def second : Site := ⟨DomainControls.identity Q,true⟩
def pending : Site := ⟨DomainControls.identity P,false⟩
def expanded : Site := ⟨DomainControls.identity (.pi Q Q),true⟩

theorem same_at_input :
    ConvApplied withoutRule 1 first.value second.value :=
  (bodies (ds := [P]) (es := [Q]) (f := .var 0) (g := .var 0)
    withoutRule_orthogonal.closedBodies rfl).mpr (.refl _)

theorem local_checks : checks withoutRule 1 pending first ∧ checks withoutRule 1 pending second :=
  ⟨at_arity withoutRule_orthogonal.closedBodies (.refl _) _, same_at_input⟩

theorem distinct : ¬ checks withoutRule 1 first second := identities_not_conv.2

/-- Keeping only the original local representative passes both tests. -/
theorem forgetful :
    scan (tests 1 withoutRule_orthogonal.closedBodies) Site.independent
      (fun _ _ => false) pending [first,second] := by
  obtain ⟨a,b⟩ := local_checks
  exact ⟨(pair _ pending first).mp a, (pair _ pending second).mp b, trivial⟩

theorem promote_once :
    comparisons promote pending [first,second] = [(pending,first),(first,second)] ∧
    comparisons promote first [pending,second] = [(first,pending),(first,second)] := by
  exact ⟨rfl,rfl⟩

theorem before : ¬ compares withoutRule 1 pending [first,second] := by
  intro h
  exact distinct (h (first,second) (by rw [promote_once.1]; exact List.mem_cons_of_mem _ List.mem_cons_self))

theorem between : ¬ compares withoutRule 1 first [pending,second] := by
  have move : [pending,first,second].Perm [first,pending,second] := .swap _ _ _
  exact fun h => before ((reorder withoutRule_orthogonal.closedBodies move).mpr h)

theorem no_joint_assignment :
    ¬ ∃ f, ∀ b ∈ [pending,first,second], supplies withoutRule 1 f b :=
  fun h => before ((one_function withoutRule_orthogonal.closedBodies ..).mpr h)

theorem convertible : compares withRule 1 pending [first,expanded] := by
  intro p h
  change p ∈ [(pending,first),(first,expanded)] at h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl
  · exact at_arity withRule_orthogonal.closedBodies (.refl _) _
  · exact identities_conv

def facts := PatternFact.both (.each P (.has (.var 1) (.pi (.var 0) Q)))
    (.both (.has (.var 0) (.pi P P)) (.has (.var 0) (.pi Q Q)))

theorem flags : (occurrences 0 facts).map (fun site => site.depth == 0) =
    [pending.independent, first.independent, second.independent] := by rfl

theorem no_export : (⟨0,.var 1,.pi (.var 0) Q⟩ : Occurrence) ∉ occurrences 0 facts := by
  simp [occurrences,facts]

end Mettapedia.GSLT.Dedukti.Captures.Controls
