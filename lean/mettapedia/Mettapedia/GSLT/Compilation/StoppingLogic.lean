module

public import Mettapedia.GSLT.Compilation.FiniteMustQuery
public import Mettapedia.Logic.CTLFixedPoints
public import Mettapedia.OSLF.Framework.SuccessorFrontier

/-! # May and must observations in the modal logic of a GSLT

The existential observation uses the step-future diamond. Universal
reachability uses the forward universal modality and requires an enabled
successor before a non-target can count as successful. Both are least
fixed points; a finite complete frontier computes the latter by iteration.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.StoppingLogic

open Mettapedia.Logic.CTLFixedPoints
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.DerivedModalities
open InevitableObservation (Inevitable)

variable (S : GSLT) (target : Set S.Term)

theorem forward_iff (property : S.Term → Prop) (s : S.Term) :
    derivedForwardBox (gsltSpan S) property s ↔ ∀ t, S.Step s t → property t := by
  constructor
  · intro all t e
    exact all ⟨s,t,e⟩ rfl
  · rintro all ⟨u,t,e⟩ same
    change u = s at same
    exact all t (same ▸ e)

/-- One unfolding of existential eventual success in the original step span. -/
theorem may_body (current : Set S.Term) (s : S.Term) :
    s ∈ untilOperator S.Step Set.univ target current ↔ s ∈ target ∨ gsltDiamond S (· ∈ current) s := by
  rw [gsltDiamond_spec]
  simp [untilOperator, pre]

theorem may_iff (s : S.Term) : (∃ t ∈ target, S.MultiStep s t) ↔
    s ∈ (untilOperator S.Step Set.univ target).lfp := by
  rw [← until_iff_lfp]
  constructor
  · rintro ⟨t,hit,path⟩
    induction path with
    | refl => exact .reached hit
    | step move rest ih => exact .advance (Set.mem_univ _) move (ih hit)
  · intro success
    induction success with
    | reached yes => exact ⟨_,yes,.refl _⟩
    | advance _ edge _ ih => obtain ⟨t,yes,path⟩ := ih; exact ⟨t,yes,.step edge path⟩

def mustBody : Set S.Term →o Set S.Term where
  toFun current := {s | s ∈ target ∨ gsltDiamond S (fun _ => True) s ∧
    derivedForwardBox (gsltSpan S) (· ∈ current) s}
  monotone' := by
    intro small large includes s holds
    rcases holds with hit | ⟨enabled, all⟩
    · exact .inl hit
    · exact .inr ⟨enabled,(forward_iff S (· ∈ large) s).mpr
        (fun t e => includes ((forward_iff S (· ∈ small) s).mp all t e))⟩

theorem must_body_iff (current : Set S.Term) (s : S.Term) : s ∈ mustBody S target current ↔
    s ∈ target ∨ (∃ t, S.Step s t) ∧ ∀ t, S.Step s t → t ∈ current := by
  change (_ ∨ _ ∧ _) ↔ _
  rw [gsltDiamond_spec,forward_iff]
  simp

theorem must_iff (s : S.Term) : Inevitable S.Step (· ∈ target) s ↔ s ∈ (mustBody S target).lfp := by
  constructor
  · intro must
    induction must with
    | hit yes =>
      rw [← OrderHom.map_lfp,must_body_iff]
      exact .inl yes
    | progress existsNext _ ih =>
      rw [← OrderHom.map_lfp,must_body_iff]
      exact .inr ⟨existsNext,ih⟩
  · intro member
    have contains : (mustBody S target).lfp ⊆ {x | Inevitable S.Step (· ∈ target) x} := by
      apply OrderHom.lfp_le
      intro x h
      rcases (must_body_iff ..).mp h with yes | ⟨enabled,all⟩
      · exact .hit yes
      · exact .progress enabled all
    exact contains member

/-- Any certified finite enumerator computes the original GSLT's modal
least fixed point. Multiple derivations of one edge have the same Boolean
observation. -/
theorem finite_must_iff [Fintype S.Term] [DecidableEq S.Term] (next : S.Term → Finset S.Term)
    (covers : ∀ x y, y ∈ next x ↔ S.Step x y) (goals : Finset S.Term) (x : S.Term) :
    x ∈ FiniteMustQuery.winning next goals ↔ x ∈ (mustBody S (↑goals)).lfp := by
  rw [FiniteMustQuery.winning_iff, ← must_iff]
  have eq : (fun a b => b ∈ next a) = S.Step := funext fun a => funext fun b => propext (covers a b)
  rw [eq]
  rfl

/-- On a one-way edge, all predecessors of the initial state satisfy the
empty predicate vacuously. The enabled successor fails it. -/
example : let sys := equalityGSLT Bool fun s t => s = false ∧ t = true
    gsltBox sys (fun _ => False) false ∧ ¬ derivedForwardBox (gsltSpan sys) (fun _ => False) false := by
  dsimp only
  constructor
  · apply (gsltBox_spec ..).mpr
    rintro s ⟨_, impossible⟩
    cases impossible
  · intro all
    exact (forward_iff _ _ _).mp all true ⟨rfl,rfl⟩

end Mettapedia.GSLT.Compilation.StoppingLogic
