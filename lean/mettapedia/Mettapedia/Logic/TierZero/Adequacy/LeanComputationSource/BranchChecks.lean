module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchReference

/-!
# Interpreting each mixed publication at its actual position

New groups use no previous public symbols. Publishing one cannot
supply or shadow a standard dependency. The four reserved slot
conditions therefore advance along both kinds of publications.
Questions check the previous directory and do not alter it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Articles (publishing)
open LibraryRenaming (Scoped)
open DeclarationOrder (Library Allows Ready tasks)
open StandardDirectory (Directory)
open MixedArticleAgreement (Question)
open PublicationSlots (Paired)
open RawPublications (Reserved MayAsk Fits)
open CanonicalSchedule (Item slot)
open Files (Names)

namespace BranchSchedule

noncomputable section

variable {N : Type} {f : Key → N} {old : Library N}
    {xs : List Command} {t : Theory} {large : Bool} {e : Entry}

theorem reserved (one : Distinct f (.publish e :: xs)) (large : Bool) :
    Reserved (alphabet f) t (f (key e)) (line f large e) (event large e) := by
  cases e with
  | standard i => exact CanonicalSchedule.reserved (usual_injective one) large i
  | family g =>
    have pair (i : Item) : Paired (slot (usual f) large i) t (f (.inr g.key))
        (line f large (.family g)) (MutualBranches.event g) := by
      refine .inr ⟨fun hit => ?_,?_⟩
      · have clash : Sum.inr g.key = (Sum.inl i : Key) := one _ List.mem_cons_self _ (standard_key _ i) hit
        cases clash
      · rw [MutualBranches.exported_names]
        exact fun seen => MutualBranches.separate g i seen (CanonicalSchedule.included i)
    intro x mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact pair .equality
    · exact pair .equivalence
    · exact pair .existence
    · exact pair .quotient

variable [DecidableEq N] (M : Places N) (C : GuardedPremises.Interpretation (Names N))
include M

theorem resolved (book : Directory (alphabet f) old t) (edition : t.earlierGuard = .semEqZero)
    (valid : t.Valid) (unique : (old.map Prod.fst).Nodup)
    (scope : Scoped .open (old.map Prod.fst) (line f large e))
    (free : MayAsk t (event large e)) :
    Allows C .open old (line f large e) ∧ Question .standard t (event large e) := by
  cases e with
  | family g =>
    exact ⟨MutualBranches.at_names g _ C,(MutualBranches.vacant g valid edition).mpr
      (free.other (by nofun))⟩
  | standard i =>
    have input := CanonicalSchedule.submission (M := M) (f := usual f) (old := old) (t := t) large i
    have read := input.material (refer := CanonicalSchedule.refer (usual f)) book edition free
    have reply := (input.terms_iff book edition valid unique rfl scope free).mpr (by
      rw [CanonicalSchedule.no_terms]; nofun)
    exact ⟨(read.one C valid unique scope).mpr reply,reply⟩

theorem run (one : Distinct f xs)
    (book : Directory (alphabet f) old t) (edition : t.earlierGuard = .semEqZero)
    (valid : t.Valid) (unique : (old.map Prod.fst).Nodup)
    (free : Fits t (actions large xs))
    (scope : (publishing N .open).Scoped (old.map Prod.fst) (article f large xs)) :
    Ready C .open (tasks old (article f large xs)) ∧ Accepted t large xs := by
  induction xs generalizing old t with
  | nil => exact ⟨(by intro _ bad; cases bad),.empty,by intro _ bad; cases bad⟩
  | cons cmd rest ih =>
    cases cmd with
    | ask i role =>
      obtain ⟨test,more⟩ := List.forall_mem_cons.mp free.2
      obtain ⟨use,reply⟩ := resolved M C (e := .standard i) book edition valid unique scope.1 test
      obtain ⟨tail,issued,asked⟩ := ih one book edition valid unique ⟨free.1,more⟩ scope.2
      exact ⟨List.forall_mem_cons.mpr ⟨use,tail⟩,issued,List.forall_mem_cons.mpr ⟨reply,asked⟩⟩
    | publish item =>
      obtain ⟨vacant,distinct⟩ := free.1.first
      obtain ⟨use,reply⟩ := resolved M C (e := item) book edition valid unique scope.1.2 (.inr vacant)
      have step := (MixedArticleAgreement.admitted vacant).mp reply
      have next := book.advance ((reserved one large).at_step scope.1.2) vacant distinct
      have order := List.nodup_cons.mpr ⟨scope.1.1,unique⟩
      have policy : ((event large item).commit t).earlierGuard = .semEqZero := by
        cases event large item <;> exact edition
      obtain ⟨tail,issued,asked⟩ := ih one.tail next policy (step.step.preserves valid).2 order
        ⟨free.1.next,free.2⟩ scope.2
      exact ⟨List.forall_mem_cons.mpr ⟨use,tail⟩,.next step issued,asked⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
