module

public import Mettapedia.GSLT.Compilation.Correctness.OperatorActions
public import Mettapedia.GSLT.Compilation.Correctness.IndFiringModal

/-!
# Signed observations under compatible reduction

Allow every structural position in the same authored stage. The
provider, reading, and compiled program remain fixed. A checked linear
operation map transports the actual rule occurrence, including the
changed address of a redex below an interpreted operation. Only the
places that used a complete frontier need a backward lifting argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.ProofRelevant (StepEvidence)
open Structural (Event)
open ModalReceipts (Question Receipt points Supplied coverageSites transferOn)

namespace Stage

def allPlaces (A : Stage) : Stage :=
  {A with places := ContextualReduction.compatible A.definition}

def occurrences (A : Stage) : StepEvidence A.execution where
  Evidence x y := {e : Event // Event.program A e ∧ (e.start,e.finish) = (x,y)}
  erases_iff x y := by
    refine Iff.trans ?_ ((Event.source_iff A x y).trans (A.fires_iff x y).symm)
    exact ⟨fun ⟨⟨e,ok,eq⟩⟩ => ⟨e,(Event.check_iff _ _).mp ok,eq⟩,
      fun ⟨e,ok,eq⟩ => ⟨⟨e,(Event.check_iff _ _).mpr ok,eq⟩⟩⟩

theorem conversion_iff (A : Stage) (x y : Pattern) :
    Nonempty (Stage.Conversion A.result x y) ↔ A.execution.Equiv x y := by
  exact ⟨fun ⟨⟨n,h⟩⟩ => ⟨n,h.down⟩,fun ⟨n,h⟩ => ⟨⟨n,⟨h⟩⟩⟩⟩

abbrev questions (A : Stage) :=
  points A.occurrences (T := A.execution) ⟨id,fun h => h⟩
    (Stage.Conversion A.result) A.conversion_iff

theorem questions_supplied (A : Stage) : Supplied A.questions := ModalReceipts.points_supplied ..

/-- Relaxing the context policy keeps the entire observed event,
including the chosen openings and the original contraction proof. -/
theorem event_inclusion {A : Stage} (sub : A.places.Sub A.allPlaces.places)
    {e : Event} (hit : Event.program A e) : Event.program A.allPlaces e := by
  let base := Control.FrameAction.ident A.places
  have move : Control.FrameAction .id id A.places A.allPlaces.places :=
    ⟨fun h => sub.argument _ _ _ _ _ (base.argument h),
     fun h => sub.port _ _ _ _ _ (base.port h),
     fun h => sub.element _ _ _ _ _ _ (base.element h),
     fun h => sub.group _ _ _ _ _ (base.group h),
     fun h => base.units h⟩
  refine ⟨hit.1,?_,hit.2.2⟩
  have same := hit.2.1.transport (S := ScopedContexts.fires A.reading A.select A.result.program)
    move id (fun _ _ _ h => by simpa using h)
  change Control.Selected A.allPlaces.places
    (ScopedContexts.fires A.reading A.select A.result.program) e.before e.place e.after e.focus
  simpa [Control.Focus.map] using same

/-- In particular, changing from declared positions to all compatible
positions never invalidates an existing single event. -/
theorem declared_event {A : Stage} (places : A.places = Control.FrameSet.declared A.definition)
    {e : Event} (hit : Event.program A e) : Event.program A.allPlaces e :=
  event_inclusion (by rw [places]; exact ContextualReduction.declared_sub _) hit

/-- Reusing the declared event at the same occurrence does not require
searching for an equivalent proof under the larger policy. -/
def allow {A : Stage} (sub : A.places.Sub A.allPlaces.places)
    {x : Pattern} (e : A.questions.Edge x) : A.allPlaces.questions.Edge x :=
  ⟨e.1,e.2.val,event_inclusion sub e.2.property.1,e.2.property.2⟩

def expand {A : Stage} (sub : A.places.Sub A.allPlaces.places) :
    IndexedOperational.OperationalTranslation A.execution A.allPlaces.execution where
  mapTerm := id
  mapEquiv := fun h => h
  mapStep := by
    intro x y step
    obtain ⟨e⟩ := A.occurrences.witness step
    exact A.allPlaces.questions.checked (allow sub (x := x) ⟨y,e⟩)

/-- The same signed receipt survives if each exhaustiveness claim
it used still holds up to the program's equations. -/
noncomputable def expandReceipt {A : Stage} (sub : A.places.Sub A.allPlaces.places)
    {p : Question Pattern} {x : Pattern} {b : Bool} (r : Receipt A.questions p x b)
    (covers : ∀ z ∈ coverageSites r, ∀ y, A.allPlaces.execution.Step z y →
      ∃ w, A.execution.Step z w ∧ A.execution.Equiv w y) :
    Receipt A.allPlaces.questions p x b :=
  transferOn (A := A.questions) (B := A.allPlaces.questions) (expand sub)
    (fun l => l) (allow sub) (fun _ => rfl) r covers

/-- If a formerly blocked position becomes live, a negative diamond
about the absence of all steps cannot accompany the change. -/
theorem new_successor (A : Stage) {x y : Pattern}
    (stuck : ∀ t, ¬ A.execution.Step x t) (live : A.allPlaces.execution.Step x y) :
    Nonempty (Receipt A.questions (.dia () .top) x false) ∧
    ¬ Nonempty (Receipt A.allPlaces.questions (.dia () .top) x false) := by
  refine ⟨⟨.coverage [] (fun t h => (stuck t h).elim) (fun _ m => nomatch m)⟩, ?_⟩
  rintro ⟨no⟩
  obtain ⟨e⟩ := A.allPlaces.occurrences.witness live
  have yes : Receipt A.allPlaces.questions (.dia () .top) x true := .witness ⟨y,e⟩ .top
  exact ModalReceipts.Receipt.consistent yes no

#print axioms expandReceipt
#print axioms new_successor
#print axioms declared_event

end Stage

namespace HeadRule.Checked

variable {A B : Stage} {f : Specification} (h : Checked A B f)

include h in
theorem compatible (groups : f.groups A.definition B.definition) :
    Checked A.allPlaces B.allPlaces f :=
  ⟨f.permissions _ _ h.positions.linear groups,h.rules,h.equations,h.algebras⟩

include h in
theorem sends {x y : Pattern} (e : A.occurrences.Evidence x y) :
    ∃ d : B.occurrences.Evidence (f.image x) (f.image y),
      f.event B.definition e.val = some d.val ∧
      d.val.place = Control.OperatorTemplates.address f.images e.val.before e.val.place ∧
      d.val.enter = e.val.enter ∧ d.val.leave = e.val.leave := by
  obtain ⟨e,ok,ends⟩ := e
  change (e.start,e.finish) = (x,y) at ends
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ends
  obtain ⟨d,out,valid⟩ := h.program ok
  unfold Specification.event at out
  cases eq : f.proof B.definition e.focus.first e.focus.proof <;> simp [eq] at out
  subst d
  exact ⟨⟨_,valid,rfl⟩,by simp [Specification.event,eq]⟩

/-- Literal tests are pulled back from the target. An interpretation
may identify two previously distinct points. -/
abbrev pulled (h : Checked A B f) :=
  points A.occurrences h.issued.equationMap (Stage.Conversion B.result) B.conversion_iff

/-- The selected occurrence is computed by the operation map itself.
The proof that the partial action returns a value supplies no new choice. -/
def send (h : Checked A B f) {x y : Pattern} (e : A.occurrences.Evidence x y) :
    B.occurrences.Evidence (f.image x) (f.image y) := by
  let out := f.event B.definition e.val
  have found : out.isSome := by
    obtain ⟨d,hd,_⟩ := h.sends e
    exact Option.isSome_iff_exists.mpr ⟨_,hd⟩
  refine ⟨out.get found, ?_⟩
  obtain ⟨d,hd,_⟩ := h.sends e
  have same : out.get found = d.val := Option.some.inj ((Option.some_get found).trans hd)
  rw [same]
  exact d.property

theorem send_event (h : Checked A B f) {x y : Pattern} (e : A.occurrences.Evidence x y) :
    f.event B.definition e.val = some (h.send e).val :=
  (Option.some_get _).symm

def row (h : Checked A B f) {x : Pattern} (e : h.pulled.Edge x) :
    B.questions.Edge (f.image x) := ⟨f.image e.1,h.send e.2⟩

/-- A complete frontier still covers the receiving successors exactly
when each such successor lifts up to a receiving conversion. This
criterion is local to the subject of the frontier. -/
theorem coverage_iff (h : Checked A B f) {x : Pattern} (rows : List (h.pulled.Edge x))
    (closed : ModalReceipts.Covers h.pulled rows) :
    ModalReceipts.Covers B.questions (rows.map h.row) ↔
      ∀ y, B.execution.Step (f.image x) y →
        ∃ w, A.execution.Step x w ∧ B.execution.Equiv (f.image w) y := by
  constructor
  · intro cover y step
    obtain ⟨d,member,equal⟩ := cover y step
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
    exact ⟨e.1,h.pulled.checked e,B.execution.equations.iseqv.symm equal⟩
  · intro lift y step
    obtain ⟨w,hit,eq⟩ := lift y step
    obtain ⟨e,mem,reaches⟩ := closed w hit
    exact ⟨h.row e,List.mem_map_of_mem mem,B.execution.equations.iseqv.trans
      (B.execution.equations.iseqv.symm eq) (h.issued.mapEquiv reaches)⟩

noncomputable def carry (h : Checked A B f) {p : Question Pattern} {x : Pattern} {b : Bool}
    (r : Receipt h.pulled p x b)
    (lift : ∀ z ∈ coverageSites r, ∀ y, B.execution.Step (f.image z) y →
      ∃ w, A.execution.Step z w ∧ B.execution.Equiv (f.image w) y) :
    Receipt B.questions p (f.image x) b :=
  transferOn (A := h.pulled) (B := B.questions) h.issued (fun l => l)
    h.row (fun _ => rfl) r lift

/-- No coverage hypothesis is needed to move a proof whose chosen
branches never depend on absence of a successor. -/
noncomputable def carryCompatible (h : Checked A B f)
    (groups : f.groups A.definition B.definition) {p : Question Pattern} {x : Pattern} {b : Bool}
    (r : Receipt (h.compatible groups).pulled p x b) (localOnly : coverageSites r = []) :
    Receipt B.allPlaces.questions p (f.image x) b :=
  (h.compatible groups).carry r (by
    intro z mem
    rw [localOnly] at mem
    contradiction)

#print axioms send_event
#print axioms coverage_iff
#print axioms carryCompatible
#print axioms compatible
#print axioms sends
#print axioms carry

end HeadRule.Checked

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
