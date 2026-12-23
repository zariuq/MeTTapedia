module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPhaseChecks

/-!
# The verified continuations in the generated theory

The new Alias joins the contractum Token to the next redex
Twin(Seed,Seed). The outer Join is independently required between
the commitments Late and Finish. Both are instances of the actual
installed declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (b obj client server)
open ConvertedJobs (sites request route start stop pending resume before after old new
  path question)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open Native.Copying.Converting (Continues)
open ConvertedJobs (client_eq server_eq)

theorem present : selected.isSome := by
  have ok := tested
  simp only [combined,client_eq,server_eq,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at ok
  obtain ⟨_,hit,_⟩ := ok
  rw [← agrees] at hit
  have seen := congrArg Option.isSome hit
  rw [Option.isSome_map] at seen
  exact seen

def finalStage := selected.get present

theorem final_eq : picked = some finalStage.entry := by
  rw [← agrees,show selected = some finalStage from (Option.some_get _).symm];rfl

theorem selected_jobs :
    finalStage.definition.equations = [aliasLaw,joinLaw] ∧
    ∃ v, choose finalStage.entry = some v ∧ replayNext ConvertedJobs.choices v := by
  have ok := tested
  simp only [combined,client_eq,server_eq,final_eq,testAll,
    show ConvertedJobs.choose old.entry new.entry = some ConvertedJobs.choices from (Option.some_get _).symm,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    Option.bind_eq_some_iff] at ok
  exact ok

def data := (choose finalStage.entry).get
  (Option.isSome_iff_exists.mpr ⟨_,selected_jobs.2.choose_spec.1⟩)

abbrev applied := continuation (l := old.entry) (k := new.entry) data

theorem tested_entries : replayNext ConvertedJobs.choices data := by
  obtain ⟨v,read,valid⟩ := selected_jobs.2
  have eq : v = data := Option.some.inj (read.symm.trans (Option.some_get _).symm)
  rw [← eq]
  exact valid

theorem reply :
    (equivalentSetoid provider finalStage.definition).r token twin := by
  have used : EquationClosure.Instance .schematic provider finalStage.definition
      (equivalentSetoid provider finalStage.definition) aliasLaw .forward 0 token twin := by
    unfold EquationClosure.Instance
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨rfl,[],List.mem_cons_self,[],_,.equationalNil _,rfl⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨aliasLaw,by rw [selected_jobs.1];exact List.mem_cons_self,
    .forward,0,used⟩))

theorem transition :
    (equivalentSetoid provider finalStage.definition).r pending resume := by
  have used : EquationClosure.Instance .schematic provider finalStage.definition
      (equivalentSetoid provider finalStage.definition) joinLaw .forward 0 pending resume := by
    unfold EquationClosure.Instance
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨rfl,[],List.mem_cons_self,[],_,.equationalNil _,rfl⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨joinLaw,
    by rw [selected_jobs.1];exact List.mem_cons_of_mem _ List.mem_cons_self,.forward,0,used⟩))

abbrev theory := equivalentSetoid provider finalStage.definition

theorem normalize_sound (s t : Pattern) (h : (Setoid.ker normalize).r s t) : theory.r s t := by
  have same (u : Pattern) : theory.r u (normalize u) := by
    unfold normalize
    split
    · subst u; exact transition
    · split
      · subst u; exact reply
      · exact theory.iseqv.refl _
  have eq : normalize s = normalize t := h
  exact theory.iseqv.trans (same s) (by rw [eq];exact theory.iseqv.symm (same t))

theorem continued :
    Continues server (sites old.entry) (sites new.entry) provider (sites finalStage.entry)
      (equivalentSetoid server new.definition) theory ConvertedJobs.original question path applied := by
  intro d part
  have checked := List.all_eq_true.mp tested_entries d part
  have valid := (Native.Copying.Converting.replay server (sites new.entry)
    provider (sites finalStage.entry) ConvertedJobs.verify test
    (d.request before ConvertedJobs.original question) (applied.atEntry d) (applied.path d)).sound 0 checked
  exact valid.more (ConvertedJobs.sound_normalize server) normalize_sound

#print axioms selected_jobs
#print axioms reply
#print axioms transition
#print axioms continued

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases
