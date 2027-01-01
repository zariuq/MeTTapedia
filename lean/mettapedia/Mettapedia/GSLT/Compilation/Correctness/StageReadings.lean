module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredEventSpan
public import Mettapedia.GSLT.Compilation.Correctness.Authoring

/-!
# Checked source declarations for growing operational systems

The parser position, binder dependencies, selected sorts, and
particular firing evidence are fixed before choosing a search depth.
A finite family of typed observations of a stage occurs together,
with one emitted program and the original ordered visits. The actual
root witness then supplies a selected operational event.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Stage

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open Control (FrameSet)
open ContextualReduction (Judgment)
open AuthoredCompilation (ReadingOf Declaration DeclaredImage Compiled infer resolve replayAt)
open Structural (Event)

variable (A : Stage)

/-- A reader using the declarations inferred from the source. It can
return several parses. A direct proposal need not exhaust every typed
choice available to the simultaneous search. -/
def inferred (env : Engine.RelationEnv) (text : String) (files : ModuleGrammar.Files String)
    (pick : ApplicationPolicy) (m : ScopedContexts.Reading)
    (order : Nat → Bool) (places : LanguageDef.Source → FrameSet) (rounds : Nat) :=
  packed env text files pick infer m order places rounds

theorem inferred_iff {env text files pick m order places rounds output}
    (seen : inferred env text files pick m order places rounds = some output) (d : Declaration) :
    (∃ B ∈ output, B.entry = d) ↔
      AuthoredCompilation.Admits text files pick d.source ∧ resolve d.source = .ok d := by
  rw [packed_iff _ _ _ _ _ _ _ _ seen,AuthoredCompilation.declared_entry,
    AuthoredCompilation.accepted_iff,AuthoredCompilation.declarations_iff]
  simp

structure Visit where
  question : Judgment
  before : Pattern
  proof : Witness
  after : Pattern
  sites : List (ModuleReplay.Offer A.entry.installation.receiver)

namespace Visit

variable {A} (p : Visit A)

def observed : Prop :=
  AuthoredFormation.Observed A.provider p.question.free p.question.ambient
    p.question.input p.question.output p.before p.proof p.after A.entry.installation p.sites

def verify (n : Nat) :=
  replayAt A.provider p.question p.before p.proof p.after A.entry p.sites n

theorem eventually (seen : p.observed) : ∃ n, ∀ k ≥ n, p.verify k := by
  obtain ⟨tr,respects,same⟩ := seen
  have reached := ModuleReplay.verifySource_complete A.entry.installation.receiver A.provider
    p.question.free p.question.ambient p.question.input p.question.output
    p.before p.proof p.after A.entry.source tr respects
  rw [same] at reached
  exact reached

def event : Event :=
  ⟨p.before,p.before,[],⟨[],p.before,p.proof,p.after⟩,p.after,p.after,0,0⟩

theorem checked {n : Nat} (ok : p.verify n) :
    Event.program A p.event ∧ StepValid A.provider A.definition p.before p.proof p.after ∧
      checkStep A.provider A.definition p.before p.proof = some p.after ∧
      HasType A.definition p.question.free p.question.ambient p.before p.question.input ∧
      HasType A.definition p.question.free p.question.ambient p.after p.question.output := by
  obtain ⟨m,ready⟩ := AuthoredCompilation.cofinal _ _ _ _ _ A.issued
  obtain ⟨batch,processed,hit⟩ := ready m le_rfl
  have issued : Compiled A.provider A.grammar A.files A.pick
      (AuthoredCompilation.proposalsAt A.choices m) A.result := ⟨m,batch,processed,hit⟩
  have step := AuthoredCompilation.checked_step A.provider A.grammar A.files A.pick _
    p.question p.before p.proof p.after A.result issued A.select (k := n) ok
  have via : Event.declared A p.before p.proof p.after := by
    unfold Event.declared
    cases A.reading with
    | presentation => exact step.2.1
    | equational => exact stepValid_equational_of_presentation _ _ step.2.1
  exact ⟨(Event.check_iff _ _).mpr ⟨rfl,.root via,rfl⟩,step.2⟩

end Visit

theorem joint {E : Type*} [Finite E] (visits : E → A.Visit) :
    (∀ i, (visits i).observed) ↔
    ∃ k, ∀ n ≥ k, A.Offered n A.result ∧ ∀ i, (visits i).verify n := by
  constructor
  · intro observed
    let _ := Fintype.ofFinite E
    choose bounds checked using fun i => (visits i).eventually (observed i)
    obtain ⟨m,known⟩ := AuthoredCompilation.cofinal _ _ _ _ _ A.issued
    refine ⟨max m (Finset.univ.sup bounds),fun n enough => ?_⟩
    obtain ⟨batch,compiled,here⟩ := known n (le_trans (le_max_left ..) enough)
    exact ⟨⟨batch,compiled,here,rfl,rfl⟩,fun i => checked i n
      (le_trans (Finset.le_sup (f := bounds) (Finset.mem_univ _))
        (le_trans (le_max_right ..) enough))⟩
  · rintro ⟨k,ready⟩ i
    exact ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ ((ready k le_rfl).2 i)

#print axioms inferred_iff
#print axioms Visit.checked
#print axioms joint

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Stage
