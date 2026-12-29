module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedReplies

/-!
# From a joined module to finite observations

The movement and inference declarations are selected from the same
source application. The selection retains lexical sharing throughout the imported
syntax. Scope evidence, active hypotheses, conditional conversion
and rewriting are checked against the selected reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files Reader)
open IndexedOperational.OperationalColimits (Test)
open JointDerivation (Reply)
open RelationReads (Use)

namespace Caller

variable {L : Language} (γ : Caller L)

def requirements : List Check :=
  L.declarations ++ .scope γ.context :: γ.assumptions.flatMap (Call.requirements γ.context)

def ValidAt :=
  Formed L ∧ Valid L.entry [.scope γ.context] ∧
    ∀ q ∈ γ.assumptions, Valid L.entry (q.requirements γ.context)

def ready (n : Nat) :=
  ((Listing.receipts γ.requirements).atRank n).any (replay L.entry γ.requirements)

theorem ready_iff : (∃ n, γ.ready n) ↔ γ.ValidAt := by
  have found := ((Listing.receipts γ.requirements).search_iff (replay L.entry γ.requirements)).trans
    (replay_iff _ _)
  rw [show (∃ n, γ.ready n) ↔ _ from found]
  unfold ValidAt requirements
  rw [← formed_iff]
  simp only [Valid,List.mem_append,List.mem_cons,List.mem_flatMap,List.not_mem_nil,
    or_false,or_imp,forall_and,forall_exists_index,and_imp]
  grind

end Caller

namespace Reading

variable {files : Files Atom} (r : Reading files) (env : Engine.RelationEnv)

abbrev calculus := Guards.joint r.conditions r.movement.language env
abbrev listCalls := presentation r.conditions r.movement.language env

variable (γ : Caller r.conditions) (s : Pattern) (what : Test)

/-- Check the signature once for the reading, and run the actual
declaration vector with the finite tables reached at this level. -/
def results (n : Nat) : List (List Use × Pattern) :=
  let compiled := ResidualQueries.Scoped.program env r.movement.language
  (JointDerivation.Search.round (r.listCalls env) n).tables.flatMap fun m =>
    let rows := m γ
    (JointDerivation.Discovery.run r.movement.language (Reply.load r.movement.language compiled rows) s what n).map
      fun out => (rows,out)

theorem supported {us z n} (seen : (us,z) ∈ r.results env γ s what n) :
    ∃ rs : List (Reply (r.calculus env) γ), Reply.rows rs = us ∧
      what.holds (Reply.batch rs).stage.source s z := by
  obtain ⟨m,mem,found⟩ := List.mem_flatMap.mp seen
  obtain ⟨_,h,same⟩ := List.mem_map.mp found
  cases same
  rw [Reply.load_compile] at h
  exact JointDerivation.Discovery.table_sound (r.listCalls env) γ s what mem h

theorem eventual {z} (ok : what.holds ((r.calculus env).source γ) s z) :
    ∃ (us : List Use) (k : Nat), ∀ n ≥ k, (us,z) ∈ r.results env γ s what n := by
  obtain ⟨m,k,seen⟩ := JointDerivation.Discovery.table_complete γ s what
    (covers r.conditions r.movement.language env) ok
  refine ⟨m γ,k,fun n le => ?_⟩
  obtain ⟨mem,found⟩ := seen n le
  refine List.mem_flatMap.mpr ⟨m,mem,List.mem_map.mpr ⟨z,?_,rfl⟩⟩
  rw [Reply.load_compile]
  exact found

theorem results_iff (z : Pattern) :
    (∃ n us, (us,z) ∈ r.results env γ s what n) ↔ what.holds ((r.calculus env).source γ) s z := by
  constructor
  · rintro ⟨n,us,hit⟩
    obtain ⟨rs,_,shown⟩ := r.supported env γ s what hit
    exact Test.carry (Reply.batch rs).inclusion what shown
  · intro ok
    obtain ⟨us,n,seen⟩ := r.eventual env γ s what ok
    exact ⟨n,us,seen n le_rfl⟩

/-- Each row used by the executable search can also be replayed as a
standalone dependent proof at exactly the caller's hypotheses. -/
theorem citations (ready : γ.ValidAt) {us z n} (seen : (us,z) ∈ r.results env γ s what n) :
    ∃ cs : List (CitationFor r.conditions), cs.map (·.use) = us ∧ cs.all (verified γ) := by
  obtain ⟨rs,rfl,_⟩ := r.supported env γ s what seen
  apply provide γ
  intro u m
  exact (verified_iff γ u).mp
    ((authorization r.conditions r.movement.language env ready.1 γ u).mpr
      ((Reply.batch rs).approved u m))

end Reading

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards
