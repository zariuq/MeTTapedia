module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionNative

/-!
# Listing native clause occurrences and their joint replies

The existing generators enumerate the direct citations, transports and
finite paths of the native movement machine. A candidate is retained
only after the actual source reader has reconstructed the ordered child
list and checked the formation receipts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleSource
open JudgmentTelescopes (Rule inferences headers)
open ModuleGrammar (Files Reader)
open DependentJudgments
open Guards (known known_at selected selected_at)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

variable {files : Files Atom}

namespace Native

open Motion (Query observe)
open JointDerivation
open MovementTelescopes (Site)

variable (T : Motion.Theory)

open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open RelationReads (Use)

def tickets : Enumeration (Ticket T) :=
  let step := Motion.Listing.tickets T
  (step.sum ((Motion.Listing.transports T).product step)).sum (Motion.Listing.requests T).lists

def instances (n : Nat) :=
  (((Motion.Listing.requests T).product (tickets T)).atRank n).toList.filterMap (issue T)

theorem visited (s : Application T) : ∃ n, s ∈ instances T n := by
  obtain ⟨n,h⟩ := ((Motion.Listing.requests T).product (tickets T)).reaches (s.head,s.ticket)
  exact ⟨n,List.mem_filterMap.mpr ⟨_,by simp [h],issued T s⟩⟩

variable (host : LanguageDef.Source) (env : Engine.RelationEnv)

def offer (γ : Caller T) (u : Use) : Option (Search.Offer (joint T host env) γ) :=
  match found : (Guards.request γ u).map Motion.ask with
  | none => none
  | some j => some ⟨u,j,found⟩

def presentation : Search.Presentation (joint T host env) where
  instances := instances T
  facts γ n := (Guards.uses.atRank n).toList.filterMap (offer T host env γ)

theorem covers : Search.Covers (presentation T host env) := by
  refine ⟨visited T,?_⟩
  rintro γ ⟨u,j,ok⟩
  obtain ⟨n,here⟩ := Guards.uses.reaches u
  refine ⟨n,List.mem_filterMap.mpr ⟨u,by simp [here],?_⟩⟩
  change (Guards.request γ u).map Motion.ask = some j at ok
  unfold offer
  split
  · rename_i h; rw [ok] at h; contradiction
  · rename_i _ h; cases Option.some.inj (ok.symm.trans h); rfl

theorem search_iff (q : Query T) :
    (∃ n, Search.check (presentation T host env) n (.claim q)) ↔ Motion.Derives T q :=
  (Search.search_iff (covers T host env) _).trans (claim_iff T host env q)

theorem at_application (s : Application T) :
    let G := joint T host env
    (∃ ts, JudgmentCalls.returns G.layout (.claim s.head)
      (.node (.claim s.head) (.inference s) ts)) ↔
      ∀ q ∈ s.inputs, Motion.Derives T q := by
  let G := joint T host env
  refine (DependentFormation.answers_node G.layout (j := .claim s.head) (.inference s)).trans ?_
  have proof (q : Query T) :=
    ((JudgmentCalls.answers_iff G.layout (.claim q)).symm.trans (G.answers_iff _)).trans
      (claim_iff T host env q)
  constructor
  · intro all q mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    let j : Fin (s.inputs.map (Goal.claim (Context := Caller T))).length :=
      ⟨i.val,by simp [i.isLt]⟩
    have valid := all j
    change Nonempty (TypeTheory.JudgmentDerivation.Derivation G.signature
      ((s.inputs.map Goal.claim).get j)) at valid
    exact (proof _).mp (by simpa [j] using valid)
  · intro all i
    change Fin (s.inputs.map (Goal.claim (Context := Caller T))).length at i
    have inside : i.val < s.inputs.length := by simpa using i.isLt
    change Nonempty (TypeTheory.JudgmentDerivation.Derivation G.signature
      ((s.inputs.map Goal.claim).get i))
    simpa using (proof _).mpr (all _ (List.get_mem s.inputs ⟨i.val,inside⟩))

variable (name : Option String) (advice : Motion.Advice) (R : Reader) (input : Files String)

theorem from_source (q : Query T) :
    (∃ k p h n, (p,T) ∈ R.enumerate input (Motion.load name advice) k ∧
      replay T.entry (T.declarations ++ q.requirements) h ∧
      Search.check (presentation T host env) n (.claim q)) ↔
    ∃ docs, R.Parses input docs ∧ Motion.Provides name advice docs T ∧
      T.Formed ∧ Motion.TypedDerives T q := by
  have receipts : (∃ h, replay T.entry (T.declarations ++ q.requirements) h) ↔
      T.Formed ∧ Motion.Typed T q := by
    rw [replay_iff,← T.declared]
    simp only [Motion.Typed,Valid,List.forall_mem_append]
  simp only [exists_and_left,exists_and_right,search_iff,receipts,Motion.source_iff,
    Motion.typed_iff,and_assoc]
  rw [← exists_and_right]
  exact exists_congr fun _ => and_assoc

#print axioms visited
#print axioms search_iff
#print axioms at_application
#print axioms from_source

end Native
end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
