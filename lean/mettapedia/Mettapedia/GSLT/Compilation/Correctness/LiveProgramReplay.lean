module

public import Mettapedia.GSLT.Compilation.Correctness.LiveEntryExecution
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredEventSpan
public import Mettapedia.GSLT.Compilation.Correctness.FilteredExecution
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallFamilies

/-!
# One live book of schematic programs and conversion stages

An index chooses the installed language and a finite layer of conditional
conversion. All layers share a single interpreter and reside in one
indexed book. A root return includes the witness itself. A contextual
event retains its placement, the actual opening and all the external
checks. The command at the focus is a run in the live task store.

The proof concerns operational correspondence. It does not give a
total enumerator for arbitrary supplied primitives or an equality
decision on all admissible higher-order questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open Interface (Frames)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Selected)
open CallConversion (entries RequestAt Evidence)
open ScopedPremiseCorrespondence (answer Response)
open ConditionalExecution (layer)

universe u

variable {I : Type} (languages : I → FilteredExecution.Stage) (authored : I → Stage)

abbrev Key (I : Type) := I × Nat

def theory (d : Key I) : Setoid Pattern := layer (languages d.1).compile d.2

abbrev image (i : I) := (languages i).compile.image
abbrev labels (d : Key I) := Evidence (theory languages d) (image languages d.1)

def clauses (d : Key I) := entries (theory languages d) (image languages d.1)

abbrev InputsAt (d : Key I) := CallFirings.Live.Parameter (clauses languages d)
abbrev Task (d : Key I) := CallFirings.Configuration RequestAt Response (labels languages d)
abbrev Opening (d : Key I) := CallFirings.Live.Opening RequestAt Response (labels languages d)

def books (d : Key I) : LiveCalls.Book (InputsAt languages d) RequestAt (Opening languages d) :=
  CallFirings.Live.library (clauses languages d)

def views (d : Key I) : LiveCalls.View RequestAt (Opening languages d) (Task languages d) :=
  CallFirings.Live.inspect

def book := LiveCalls.Family.book (books languages)

variable [DecidableEq I]
  {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

def Run (d : Key I) (s t : Task languages d) :=
  LiveCalls.Reaches X (LiveCalls.Family.view (views languages)) a prior (book languages)
    (.running d s) (.running d t)

theorem run_iff (d : Key I) (s t : Task languages d) :
    Run languages X a prior d s t ↔
      CallFirings.Live.Runs (clauses languages d) X a prior s t :=
  LiveCalls.Family.run (views languages) (books languages) X a prior d s t

theorem history_iff (d : Key I) (s t : Hosting.Premises.CallReturn.State RequestAt Response Empty)
    (log : CallFirings.Log RequestAt Response (labels languages d)) :
    Run languages X a prior d (s,[]) (t,log.reverse) ↔
      Hosting.Premises.CallReturn.Walk (CallFirings.Entry.calls (clauses languages d)) s log t :=
  (run_iff ..).trans (CallFirings.Live.history_iff ..)

def Returns (d : Key I) (x : Pattern) (w : Witness) (y : Pattern) :=
  ∃ h, Run languages X a prior d (⟨.call (.inl x),[]⟩,[])
    (⟨.returned (answer (w,y)),[]⟩,h)

theorem returns_iff (d : Key I) (x : Pattern) (w : Witness) (y : Pattern) :
    Returns languages X a prior d x w y ↔
      ScopedContexts.converted (theory languages d) (image languages d.1) x w y := by
  refine Iff.trans ?_ (CallFirings.Live.answers_iff (clauses languages d) X a prior
    (.inl x) (answer (w,y)))
  exact exists_congr fun _ => run_iff languages X a prior d _ _

theorem checked (i : I) (x : Pattern) (w : Witness) (y : Pattern) :
    Returns languages X a prior (i,0) x w y ↔
      checkStep (languages i).provider (languages i).language x w = some y :=
  (returns_iff ..).trans
    (CallConversion.returns_iff_checked (languages i).provider (languages i).language
      .schematic x y w)

theorem layer_iff (i : I) (n : Nat) (x : Pattern) (w : Witness) (y : Pattern) :
    Returns languages X a prior (i,n) x w y ↔
      Inputs.StepValid .schematic (languages i).provider (languages i).language
        x w y (.equational (theory languages (i,n))) :=
  (returns_iff ..).trans
    (CallConversion.returns_iff_valid_at _ _ _ _ x y w)

def Fires (i : I) (x : Pattern) (w : Witness) (y : Pattern) :=
  match (languages i).reading with
  | .presentation => Returns languages X a prior (i,0) x w y
  | .equational => ∃ n, Returns languages X a prior (i,n) x w y

theorem at_focus (select : Nat → Bool) (i : I) (n : Nat) (x : Pattern) (w : Witness) (y : Pattern) :
    Returns languages X a prior (i,n) x w y ↔
      ScopedContexts.Focused select
        (ScopedContexts.converted (theory languages (i,n)) (image languages i))
        (ScopedContexts.modulo (theory languages (i,n)) (image languages i)) x w y :=
  (layer_iff ..).trans (ScopedContexts.modulo_iff_at _ _ select .schematic
    (theory languages (i,n)) x y w).symm

theorem fires_iff (select : Nat → Bool) (i : I) (x : Pattern) (w : Witness) (y : Pattern) :
    Fires languages X a prior i x w y ↔
      ScopedContexts.fires (languages i).reading select
        (languages i).compile x w y := by
  unfold Fires ScopedContexts.fires
  cases (languages i).reading with
  | presentation => exact at_focus languages X a prior select i 0 x w y
  | equational => exact exists_congr fun n => at_focus languages X a prior select i n x w y

section Authored

def resolved (i : I) : FilteredExecution.Stage :=
  ⟨(authored i).definition,(authored i).provider,(authored i).reading⟩

/-- External conversions keep the occurrence's chosen layer numbers.
The internal program may use a different stratum. -/
def Accepts (i : I) (e : Event) :=
  (theory (resolved authored) (i,e.enter)).r e.start e.before ∧
  Selected (authored i).places (Fires (resolved authored) X a prior i)
    e.before e.place e.after e.focus ∧
  (theory (resolved authored) (i,e.leave)).r e.after e.finish

theorem program (i : I) (e : Event) :
    Accepts authored X a prior i e ↔ Event.program (authored i) e := by
  have cmp : Fires (resolved authored) X a prior i =
      ScopedContexts.fires (authored i).reading (authored i).select (authored i).result.program :=
    funext fun _ => funext fun _ => funext fun _ =>
      propext (fires_iff (resolved authored) X a prior (authored i).select i _ _ _)
  unfold Accepts
  rw [cmp]
  rfl

theorem source (i : I) (e : Event) :
    Accepts authored X a prior i e ↔ Event.source (authored i) e :=
  (program ..).trans (Event.check_iff _ _)

theorem step (i : I) (x y : Pattern) :
    (∃ e, Accepts authored X a prior i e ∧ (e.start,e.finish) = (x,y)) ↔
      (authored i).source.Step x y := by
  simp only [source]
  exact Event.source_iff _ _ _

theorem actual (i : I) (e : Event) (h : Event.program (authored i) e) :
    ∃ n, Returns (resolved authored) X a prior (i,n) e.focus.first e.focus.proof e.focus.last := by
  have hit := ((program authored X a prior i e).mpr h).2.1.actual
  unfold Fires at hit
  split at hit
  · exact ⟨0,hit⟩
  · exact hit

end Authored
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live
