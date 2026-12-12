module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.EveryControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PositiveBagOverlaps

/-! # Why endpoint compression does not implement a nondestructive read
At one occurrence, the read rule leaves its witness in place and the
catalytic rule replaces it with an equal fresh atom. The endpoint bags
agree for every input. Both individual firings below are admitted, but
only the true reads may share that selected occurrence in a joint firing
whose takes must be distinct. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalyticReadBoundary
open Mettapedia.Logic.LP
open JointFirings
open JointFirings.EveryControls (twoTokens copy copies readAt twice twice_admitted)
open _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Controls (atoms action)
open Examples (Tm X E c)
open MeTTaCalculus.OccurrenceCommits (mem_fire)

def returning : Rule Tm := ⟨PUnit.unit,⟨[c 1],[],[],[],[c 1,c 2]⟩,[]⟩
def program : Program Tm := {returning}
def spend (replacement output : Nat) : OneMember action Nat program :=
  ⟨returning,⟨PUnit.unit,rfl⟩,Subst.id atoms,⟨[0],[],[replacement,output]⟩,[]⟩
def both := bagOf action [spend 12 10,spend 13 11]

theorem same_endpoints (s t : Multiset Nat) :
    PositiveBagOverlaps.Runs ⟨[],[1],[],[2]⟩ s t ↔ PositiveBagOverlaps.Runs ⟨[1],[],[],[1,2]⟩ s t := by
  rw [PositiveBagOverlaps.runs_exact,PositiveBagOverlaps.runs_exact]
  have commute : (↑([1,2] : List Nat) : Multiset Nat) = ↑([2,1] : List Nat) :=
    Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _)
  change (∃ extra, s = ↑([1] : List Nat)+extra ∧ t = ↑([2,1] : List Nat)+extra) ↔
    ∃ extra, s = ↑([1] : List Nat)+extra ∧ t = ↑([1,2] : List Nat)+extra
  rw [commute]

private theorem returns_ground : ∀ t ∈ returning.terms, ∀ σ : Subst atoms, action.apply σ t = t := by
  intro t h σ
  have mem : t ∈ [c 1,c 1,c 2] := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> rfl

theorem single_admitted : (spend 12 10).firing.Admits X twoTokens := by
  refine ⟨⟨Examples.fresh_of_ground action twoTokens _ returns_ground,by decide,by decide,rfl,rfl,rfl,rfl⟩,
    ⟨by decide,by decide,by decide,by decide,fun q h => by simp [Selection.commit] at h⟩,?_,?_⟩
  · refine ⟨PUnit.unit,Subst.id atoms,?_⟩
    intro eq mem
    have h : eq ∈ [(c 1,c 1)] := mem
    obtain rfl := List.mem_singleton.mp h; rfl
  · intro _ _ _
    exact ⟨fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩

theorem joint_distinguishes : Bag.Admits X twoTokens twice ∧ ¬ Bag.Admits X twoTokens both := by
  refine ⟨twice.admits_of_admitsOwn X twice_admitted,?_⟩
  intro yes
  have bad : ([0,0] : List Nat).Nodup := yes.1.2.1
  exact absurd bad (by decide)

theorem identity_distinguishes :
    0 ∈ ((readAt 0 10).firing.result X twoTokens).present ∧
    0 ∉ ((spend 12 10).firing.result X twoTokens).present ∧
    12 ∈ ((spend 12 10).firing.result X twoTokens).present ∧
    ((spend 12 10).firing.result X twoTokens).label 12 = twoTokens.label 0 := by
  refine ⟨by decide,by decide,by decide,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalyticReadBoundary
