module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.SharedCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSestoft
public import Mettapedia.GSLT.Control.LocalStrategyRootMenus
public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

/-! # Private calls at the next offer of a local strategy

After the source has inspected a word, each root occurrence contributes
one entry. A field visit saves the source place and the remainder of the
word. The child's reply is inserted through that place, including the
case where it reconstructs a binder. An unfinished offer supplies no
completed entry. The observation here is a finite value with its exact
ordered guest history.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalPrivateCalls
open Control.LocalStrategy (Language Item Place Offer Evaluates Path inspect inspect_iff)
open Hosting.Premises.CallReturn

variable {T M F E : Type}

abbrev Request (T M F : Type) := M × T × List (Item M F)
abbrev Reply (T E : Type) := T × List E
abbrev Code (T M F E : Type) := Body (Request T M F) (Reply T E) Empty

def request (language : Language T M F E) (mode : M) (term : T) : Request T M F :=
  (mode,term,language.word mode term)

def afterRoot (language : Language T M F E) (mode : M) (selected : E × T) : Code T M F E :=
  .invoke (request language mode selected.2) fun (value,history) => .yield (value,selected.1 :: history)

def visit (language : Language T M F E) (caller child : M) (place : Place T)
    (rest : List (Item M F)) : Code T M F E :=
  .invoke (request language child place.child) fun (replacement,earlier) =>
    .invoke (caller,place.put replacement,rest) fun (value,later) => .yield (value,earlier ++ later)

def offeredEntries (language : Language T M F E) (caller : M) (term : T) :
    Offer T M F E → List (Nat × Code T M F E)
  | .value => [(0,.yield (term,[]))]
  | .root first more => (first :: more).zipIdx.map fun (selected,ordinal) => (ordinal,afterRoot language caller selected)
  | .child child place rest => [(0,visit language caller child place rest)]
  | .stuck | .pending => []

def entries (language : Language T M F E) (q : Request T M F) : List (Nat × Code T M F E) :=
  offeredEntries language q.1 q.2.1 (inspect language q.1 q.2.1 q.2.2)

def controller (language : Language T M F E) : Program (Request T M F) (Reply T E) Empty Nat where
  entry q ordinal body := (ordinal,body) ∈ entries language q
  holds := Empty.elim

def effective (language : Language T M F E) : Hosting.Premises.SharedCalls.Effective (controller language) where
  entries := entries language
  entry_iff := Iff.rfl
  test := Empty.elim
  test_iff := fun {guard} => guard.elim

private def Meaning (language : Language T M F E) (q : Request T M F) (answer : Reply T E) : Prop :=
  Evaluates language q.1 q.2.1 q.2.2 answer.2 answer.1

private theorem entered (language : Language T M F E) {q : Request T M F} {id : Nat} {body : Code T M F E}
    {answer : Reply T E} (selected : (controller language).entry q id body)
    (returned : body.holdsIn (controller language).holds (Meaning language) answer) : Meaning language q answer := by
  rcases q with ⟨mode,term,word⟩
  change (id,body) ∈ offeredEntries language mode term (inspect language mode term word) at selected
  cases next : inspect language mode term word with
  | pending | stuck => simp [next,offeredEntries] at selected
  | value =>
    simp only [next,offeredEntries,List.mem_singleton,Prod.mk.injEq] at selected
    obtain ⟨_,rfl⟩ := selected
    obtain rfl : (term,[]) = answer := returned
    exact .value ((inspect_iff ..).mp next)
  | root first more =>
    simp only [next,offeredEntries] at selected
    obtain ⟨⟨redex,ordinal⟩,member,equal⟩ := List.mem_map.mp selected
    cases equal
    obtain ⟨⟨value,history⟩,evaluated,rfl⟩ := returned
    exact .contract ((inspect_iff ..).mp next) (List.fst_mem_of_mem_zipIdx member) evaluated
  | child which place rest =>
    simp only [next,offeredEntries,List.mem_singleton,Prod.mk.injEq] at selected
    obtain ⟨_,rfl⟩ := selected
    obtain ⟨⟨replacement,earlier⟩,child,⟨value,later⟩,suffixRun,rfl⟩ := returned
    exact .field ((inspect_iff ..).mp next) child suffixRun

private theorem realizes {language : Language T M F E} {mode : M} {term value : T}
    {word : List (Item M F)} {history : List E} (source : Evaluates language mode term word history value) :
    ∃ trace, Evaluation (controller language) (.call (mode,term,word)) (value,history) trace := by
  induction source with
  | @value mode term word selected =>
    have shown := (inspect_iff ..).mpr selected
    exact ⟨_,.enter (r := 0) (by simp [controller,entries,offeredEntries,shown]) (.yield _)⟩
  | @contract mode term word event reduct first more history value selected member _ ih =>
    have shown := (inspect_iff ..).mpr selected
    obtain ⟨ordinal,atIndex⟩ := List.mem_iff_getElem?.mp member
    have indexed := List.mk_mem_zipIdx_iff_getElem?.mpr atIndex
    obtain ⟨_,walk⟩ := ih
    have chosen : (controller language).entry (mode,term,word) ordinal (afterRoot language mode (event,reduct)) := by
      simp only [controller,entries,shown,offeredEntries]
      exact List.mem_map.mpr ⟨((event,reduct),ordinal),indexed,rfl⟩
    exact ⟨_,.enter chosen (.invoke walk (.yield _))⟩
  | @field mode term word child place rest earlier replacement later value selected _ _ childIH restIH =>
    have shown := (inspect_iff ..).mpr selected
    obtain ⟨_,childRun⟩ := childIH
    obtain ⟨_,restRun⟩ := restIH
    have chosen : (controller language).entry (mode,term,word) 0 (visit language mode child place rest) := by
      simp [controller,entries,offeredEntries,shown]
    exact ⟨_,.enter chosen (.invoke childRun (.invoke restRun (.yield _)))⟩

/-- Exactly the independent evaluations return through the private call
machine, with their ordered guest histories and final subjects. -/
theorem walk_iff_source (language : Language T M F E) (mode : M) (term : T) (word : List (Item M F))
    (history : List E) (value : T) :
    (∃ trace, Walk (controller language) ⟨.call (mode,term,word),[]⟩ trace ⟨.returned (value,history),[]⟩) ↔
      Evaluates language mode term word history value := by
  constructor
  · rintro ⟨trace,walk⟩
    exact ((walk_iff _).mp walk).sound _ (fun _ _ _ _ => entered language)
  · intro source
    obtain ⟨trace,ran⟩ := realizes source
    exact ⟨trace,ran.walk _ []⟩

theorem walk_iff_machine (language : Language T M F E) (mode : M) (term value : T) (history : List E) :
    (∃ trace, Walk (controller language) ⟨.call (request language mode term),[]⟩ trace ⟨.returned (value,history),[]⟩) ↔
      Path language (.search (.eval (kind := mode) term .nil)) history (.search (.ret value .nil)) :=
  (walk_iff_source language mode term (language.word mode term) history value).trans
    (Control.LocalStrategy.machine_iff ..).symm

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.Sestoft (Reading Term Derives)
open EvaluationLocalWords.SestoftAgreement (Verified witness)

/-- The fixed-input derivations suffice to justify the roots offered to a
compiled authored strategy. Advancing past a root requires absence of a
source derivation at that completed empty query. -/
theorem authored_return_fixed (p : EvaluationLocalWords.Program) (environment : Engine.RelationEnv)
    (roots : Pattern → List (Witness × Pattern)) (closed : Pattern → Bool)
    (witnessed : ∀ t w v, (w, v) ∈ roots t → Fixed.StepValid environment p.presentation t w v)
    (empty : ∀ t, roots t = [] → closed t = true →
      ¬ ∃ w v, Fixed.StepValid environment p.presentation t w v)
    (mode : String) (term value : Pattern) (history : List Witness)
    (returns : (controller (p.interface.withRootMenus roots closed)).leastModel
      (request p.interface mode term) (value, history)) :
    Evaluates p.interface mode term (p.interface.word mode term) history value := by
  let observed := p.interface.withRootMenus roots closed
  obtain ⟨_, derivation⟩ := ((controller observed).leastModel_iff_derivable _ _).mp returns
  have ran := (walk_iff_source observed mode term (p.interface.word mode term) history value).mp
    ⟨_, derivation.walk _ []⟩
  apply Evaluates.withRootMenus_sound _ _ ran
  · intro t event member
    exact (EvaluationLocalWords.root_occurrences p environment t event.2 event.1).mpr
      (witnessed t event.1 event.2 member)
  · intro t absent completed
    refine ⟨?_, rfl⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro event member
    exact empty t absent completed
      ⟨event.1, event.2, (EvaluationLocalWords.root_occurrences p environment t event.2 event.1).mp member⟩

/-- Use a scoped root menu when the presentation certifies equality
of the two sets of witnesses. This is needed at an empty root too. -/
theorem authored_return_sound (p : EvaluationLocalWords.Program) (environment : Engine.RelationEnv)
    (profile : ReferenceProfile p.presentation)
    (linear : LinearCongruence.checked p.presentation)
    (roots : Pattern → List (Witness × Pattern)) (closed : Pattern → Bool)
    (witnessed : ∀ t w v, (w, v) ∈ roots t → StepValid environment p.presentation t w v)
    (empty : ∀ t, roots t = [] → closed t = true →
      ¬ ∃ w v, StepValid environment p.presentation t w v)
    (mode : String) (term value : Pattern) (history : List Witness)
    (returns : (controller (p.interface.withRootMenus roots closed)).leastModel
      (request p.interface mode term) (value, history)) :
    Evaluates p.interface mode term (p.interface.word mode term) history value := by
  refine authored_return_fixed p environment roots closed ?_ ?_ mode term value history returns
  · intro t w v member
    exact (LinearCongruence.witness_iff environment profile linear).mpr (witnessed t w v member)
  · rintro t absent done ⟨w,v,step⟩
    exact empty t absent done ⟨w,v,(LinearCongruence.witness_iff environment profile linear).mp step⟩

#print axioms authored_return_sound

/-- The private calls for any successfully read Sestoft strategy realize
its independent natural semantics, including visits under binders. -/
theorem walk_iff_sestoft {reading : Reading} {swapped : Bool} (checked : Verified reading swapped)
    {subject value : Pattern} (well : Term swapped subject) (history : List Witness) :
    (∃ trace, Walk (controller checked.program.interface)
        ⟨.call (request checked.program.interface reading.key subject),[]⟩ trace ⟨.returned (value,history),[]⟩) ↔
      Derives swapped (witness swapped) reading subject history value :=
  (walk_iff_machine checked.program.interface reading.key subject value history).trans (checked.bigStep well ..)

end Mettapedia.GSLT.Compilation.EvaluationLocalPrivateCalls
