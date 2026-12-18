module

public import Mettapedia.GSLT.Compilation.Correctness.NamedFirings
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

/-!
# Scoped histories from a written presentation

A position in a history fixes the address of the interaction, including
each opening and collection choice. The observation can inspect every
child of the proof at that address. Only display labels are quotiented.
A conversion on either side of the interaction may use the declared
laws at any finite stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open Mettapedia.Order.SetoidFixedPoints
open Engine (RelationEnv)
open PathsModulo (Library)
open EquationClosure (Theory)
open Mettapedia.GSLT.LanguageDef (NamedPresentation)
open Mettapedia.GSLT.Control (FrameSet FramedAt)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationScopedValues (scope scope_injective)
open Hosting.EvaluationContexts (ScopedFramed scoped_framedAt_iff)
open ScopedContexts (Reading compile)
open ContextualReduction (Observation Event between scopedBetween between_iff)

/-- The event receives all three α-classes. The actual choice of a
result representative does not determine the next permitted witness. -/
def accepts (step : Pattern → Witness → Pattern → Prop) (event : Event)
    (x y : Pattern) : Prop :=
  ∃ w, event x.eraseBinderMetadata w y.eraseBinderMetadata ∧
    (w,y.eraseBinderMetadata) ∈ observations (step x)

variable (env : RelationEnv) (a : NamedPresentation) (mode : Reading)
  (select : Nat → Bool) (frames : FrameSet) {n : Nat}

def atSource (event : Observation) (x y : Pattern) : Prop :=
  let step := fun s w t => StepValid env a.language s w t (policy env a.toCore.language mode)
  FramedAt frames (accepts step event.event) x event.address y

def atTarget (program : Library n) (event : Observation) (x y : Tree) : Prop :=
  ScopedFramed frames (accepts (fires mode select program) event.event) x event.address y

def reduction :=
  between (congruence env a.toCore.language).r (atSource env a mode frames)

def run (program : Library n) :=
  scopedBetween (converts program) (atTarget mode select frames program)

variable {env} (service : Independent env)
include service

theorem at_iff (event : Observation) (s : Pattern) (z : Tree) :
    atTarget mode select frames (compile env a.toCore.language) event (scope s) z ↔
      ∃ t, atSource env a mode frames event s t ∧ scope t = z := by
  have roots : accepts (fires mode select (compile env a.toCore.language)) event.event =
      accepts (fun s w t => StepValid env a.language s w t (policy env a.toCore.language mode))
        event.event := by
    funext x y
    unfold accepts
    rw [firings mode select service a (s := x) (u := x) rfl]
  rw [atTarget,roots]
  exact scoped_framedAt_iff _ _ _ _ _

theorem run_iff (event : Observation) (s : Pattern) (z : Tree) :
    run mode select frames (compile env a.toCore.language) event (scope s) z ↔
      ∃ t, reduction env a mode frames event s t ∧ scope t = z :=
  between_iff (conversion_iff env a.toCore.language) (at_iff a mode select frames service) event s z

theorem histories (events : List Observation) (s : Pattern) (z : Tree) :
    ContextualReduction.Trace (run mode select frames (compile env a.toCore.language)) events (scope s) z ↔
      ∃ t, ContextualReduction.Trace (reduction env a mode frames) events s t ∧ scope t = z :=
  ContextualReduction.Trace.transport (run_iff a mode select frames service) events s z

open ModuleGrammar AuthoredCompilation
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)

/-- A single parse and named resolution serve every position in the
history. The returned state need not be supplied as an encoding. -/
theorem authored_history (specification : String) (input : Files String) (pick : ApplicationPolicy)
    (e : Entry) (events : List Observation) (s : Pattern) (z : Tree) :
    (∃ t, Issued env specification input pick t ∧ t.entry.source = e ∧
      ContextualReduction.Trace (run mode select frames t.program) events (scope s) z) ↔
      Admits specification input pick e ∧
      ∃ named, e.readWith NamedPresentation.read = .ok named ∧
        ∃ v, ContextualReduction.Trace (reduction env named mode frames) events s v ∧ scope v = z := by
  constructor
  · rintro ⟨t,h,rfl,observed⟩
    rw [((issued_iff _ _ _ _ _).mp h).2] at observed
    exact ⟨(issued_entry _ _ _ _ _).mp ⟨t,h,rfl⟩, t.entry.named,t.entry.accepted,
      (histories t.entry.named mode select frames service events s z).mp observed⟩
  · rintro ⟨parsed,named,read,steps⟩
    let a : Resolution := ⟨e,named,read⟩
    obtain ⟨t,h,same⟩ := (issued_entry env _ _ _ a).mpr parsed
    refine ⟨t,h,congrArg Resolution.source same,?_⟩
    rw [((issued_iff _ _ _ _ _).mp h).2,same]
    exact (histories named mode select frames service events s z).mpr steps

#print axioms at_iff
#print axioms histories
#print axioms authored_history


end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
