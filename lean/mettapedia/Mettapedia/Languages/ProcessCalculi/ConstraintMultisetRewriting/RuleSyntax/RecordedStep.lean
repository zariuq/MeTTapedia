module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ObservationEvidence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ObservationChanges

/-!
# Rule firings with explicit observation records

Fix a complete family of solutions for each firing. The recorded
step carries the actual reports of the checks at each member of this
family. The reports belong to the firing and do not become rows in
the store. They can be computed from an ordinary admitted run, or
supplied as data and checked at their uses.

Taking all solutions gives such a family without a choice of solver.
A family can be infinite. Neither this construction nor the inverse
on runs asserts a finite decision procedure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Observations

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe uO uT uH uE uOcc uSite uI uM

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom}
  {P : Program.{uO, uT, uSite} Tm}

/-- A choice of representatives attached to each proposed firing.
An inconsistent proposal has an empty family. -/
structure Families (X : Frames Tm Hom) (O : Type uOcc) (E : Extensions.{uO,uH,uE} Hom)
    (P : Program.{uO,uT,uSite} Tm) where
  Branch : (s : State Tm O) → Firing O E P s.frame → Type uI
  complete : ∀ s f, Complete X (f.information X s) (Branch s f)

def allSolutions (X : Frames Tm Hom) (O : Type uOcc)
    (E : Extensions.{uO,uH,uE} Hom) (P : Program.{uO,uT,uSite} Tm) :
    Families.{uO,uT,uH,uE,uOcc,uSite,max uO uH} X O E P where
  Branch s f := Σ b, {σ : Hom (E.target f.ext) b // X.Models σ (f.information X s)}
  complete s f :=
    { target := fun i => i.1
      solution := fun i => i.2.val
      sound := fun i => i.2.property
      covers := fun b σ solved => ⟨⟨b,σ,solved⟩, X.id b, fun p => by
        simp only [X.act_comp,X.act_id]
        exact (X.equivalence _).refl _⟩ }

namespace Families

variable (B : Families X O E P)

structure Receipt (s : State Tm O) where
  firing : Firing O E P s.frame
  data : B.Branch s firing → List (Report O)

noncomputable def issue (s : State Tm O) (f : Firing O E P s.frame) : B.Receipt s :=
  ⟨f,reports X s f (B.complete s f)⟩

variable [DecidableEq O] {s : State Tm O}

/-- At a fixed firing, a changed table cannot stand in for the
issued one, even if it gives the same answer to an existential. -/
theorem valid (e : B.Receipt s) :
    Recorded X s e.firing (B.complete s e.firing) e.data ↔
      e.firing.Admits X s ∧ e.data = (B.issue s e.firing).data := by
  constructor
  · rintro ⟨shapes,enabled,⟨i⟩,checked⟩
    let family := B.complete s e.firing
    have holds := read_all X s e.firing family checked
    have ok : e.firing.Admits X s := ⟨shapes,enabled,⟨_,_,family.sound i⟩,holds⟩
    exact ⟨ok, ((recorded_iff X s e.firing family).mp ok).unique
      ⟨shapes,enabled,⟨i⟩,checked⟩ ⟨shapes,enabled,⟨i⟩,issue_all _ _ _ _ holds⟩⟩
  · rintro ⟨⟨shapes,enabled,⟨b,σ,solved⟩,holds⟩,eq⟩
    obtain ⟨i,_,_⟩ := (B.complete s e.firing).covers b σ solved
    rw [eq]
    exact ⟨shapes,enabled,⟨i⟩,issue_all _ _ _ _ holds⟩

/-- The receiving step checks the submitted data. Its commit uses
only the selected rows, labels and information of the firing. -/
noncomputable def recordedStep : Interface.Step.Standard X O (State Tm O) B.Receipt where
  frame s := s.frame
  knowledge s := s.knowledge
  present s := s.present
  selection e := e.firing.selection
  target e := E.target e.firing.ext
  extension e := E.weaken e.firing.ext
  information {s} e := e.firing.information X s
  transported {s} e := (step X O E P).transported (s := s) e.firing
  Shapes {s} e := e.firing.Shapes X s
  Holds {s} e _ σ := e.firing.Holds X s σ ∧ e.data = (B.issue s e.firing).data
  Admits {s} e := Recorded X s e.firing (B.complete s e.firing) e.data
  admits_iff {s} e := by
    refine (B.valid e).trans ?_
    constructor
    · rintro ⟨⟨shapes,enabled,sol,holds⟩,eq⟩
      exact ⟨shapes,enabled,sol,fun b σ ok => ⟨holds b σ ok,eq⟩⟩
    · rintro ⟨shapes,enabled,⟨b,σ,solved⟩,holds⟩
      exact ⟨⟨shapes,enabled,⟨b,σ,solved⟩,fun d τ ok => (holds d τ ok).1⟩,
        (holds b σ solved).2⟩
  preparedResult {s} e _ := e.firing.result X s
  present_preparedResult _ _ := rfl
  preparedSettle e _ := X.id (E.target e.firing.ext)
  knowledge_preparedResult {s} e _ := (Frames.applyStore_id (X := X) (e.firing.information X s)).symm

theorem issued_iff (f : Firing O E P s.frame) :
    B.recordedStep.Admits (s := s) (B.issue s f) ↔ (step X O E P).Admits (s := s) f :=
  (B.valid (B.issue s f)).trans (and_iff_left rfl)

theorem stale (e : B.Receipt s) (wrong : e.data ≠ (B.issue s e.firing).data) :
    ¬B.recordedStep.Admits (s := s) e := fun ok => wrong ((B.valid e).mp ok).2

#print axioms issued_iff
#print axioms stale

noncomputable def record : {s : State Tm O} → (step X O E P).toStep.Run s →
    B.recordedStep.toStep.Run s
  | _, .nil s => .nil s
  | s, .cons f h later => .cons (B.issue s f) ((B.issued_iff f).mpr h) (record later)

def erase : {s : State Tm O} → B.recordedStep.toStep.Run s →
    (step X O E P).toStep.Run s
  | _, .nil s => .nil s
  | _, .cons e h later => .cons e.firing ((B.valid e).mp h).1 (erase later)

theorem erase_record (r : (step X O E P).toStep.Run s) : B.erase (B.record r) = r := by
  induction r with
  | nil => rfl
  | @cons t f h rest ih => exact congrArg (Interface.Step.Run.cons (P := (step X O E P).toStep) (s := t) f h) ih

theorem record_erase (r : B.recordedStep.toStep.Run s) : B.record (B.erase r) = r := by
  induction r with
  | nil => rfl
  | @cons t e h rest ih =>
    cases e with
    | mk f data =>
      have eq : data = (B.issue t f).data := ((B.valid ⟨f,data⟩).mp h).2
      subst data
      exact congrArg (Interface.Step.Run.cons (B.issue t f) h) ih

/-- Recording reports adds no extra choices of firing, even for an
observation satisfied by different rows on different branches. -/
noncomputable def runEquiv :
    (step X O E P).toStep.Run s ≃ B.recordedStep.toStep.Run s :=
  ⟨B.record,B.erase,B.erase_record,B.record_erase⟩

theorem observables (r : B.recordedStep.toStep.Run s) :
    (B.erase r).last = r.last ∧
    (B.erase r).word = r.word.map (fun e => ⟨e.1,e.2.firing⟩) := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | @cons t e h rest ih =>
    exact ⟨ih.1, congrArg (List.cons (⟨t,e.firing⟩ :
      (t : State Tm O) × Firing O E P t.frame)) ih.2⟩

theorem account {M : Type uM} [Monoid M] (grade : (t : State Tm O) → Firing O E P t.frame → M)
    (r : B.recordedStep.toStep.Run s) :
    (B.erase r).account grade = r.account (fun t e => grade t e.firing) := by
  induction r with
  | nil => rfl
  | @cons t e h rest ih => exact congrArg (grade t e.firing * ·) ih

#print axioms runEquiv
#print axioms observables
#print axioms account

/-- Re-express a checked run using another complete solution family.
No table is reused at a different family of representatives. -/
noncomputable def change (D : Families X O E P) (r : B.recordedStep.toStep.Run s) :
    D.recordedStep.toStep.Run s := D.record (B.erase r)

theorem change_self (r : B.recordedStep.toStep.Run s) : B.change B r = r :=
  B.record_erase r

theorem change_comp (D F : Families X O E P) (r : B.recordedStep.toStep.Run s) :
    D.change F (B.change D r) = B.change F r := by
  unfold change
  rw [erase_record]

theorem change_last (D : Families X O E P) (r : B.recordedStep.toStep.Run s) :
    (B.change D r).last = r.last := by
  have same := (D.observables (B.change D r)).1.symm
  rw [change,erase_record] at same
  exact same.trans (B.observables r).1

#print axioms change_comp

end Families

namespace Exchange

open Interface.Bridges.Kernel.InterpretedFrames (extensions Frame)
open Firing.Exchange

abbrev families := allSolutions action ℕ extensions sites

def snapshot (o : ℕ) : List (Report ℕ) := [.witnesses {o}, .exactSet ∅, .exactSet {o}]

def first : families.Receipt world := ⟨look false,fun _ => snapshot 0⟩
def later (o : ℕ) : families.Receipt run.last := ⟨retry false,fun _ => snapshot o⟩

theorem initial : families.recordedStep.Admits (s := world) first := by
  refine (families.valid first).mpr ⟨look_admitted false,?_⟩
  funext i
  let μ := (families.complete world (look false)).solution i
  let hits := matchesAt action μ ((look false).row action world)
    world.present (action.act (look false).opening yes)
  have old : hits = {0} := by
    ext o
    unfold hits
    rw [mem_matchesAt]
    exact ⟨And.left,fun h => ⟨h,rfl⟩⟩
  change snapshot 0 = [.witnesses hits,.exactSet ∅,.exactSet hits]
  rw [old]; rfl

theorem after_edit (o : ℕ) : families.recordedStep.Admits (s := run.last) (later o) ↔ o = 1 := by
  have now : run.last.present = {1} := by decide +kernel
  have issued : (families.issue run.last (retry false)).data = fun _ => snapshot 1 := by
    funext i
    let μ := (families.complete run.last (retry false)).solution i
    let hits := matchesAt action μ ((retry false).row action run.last) run.last.present test
    have rows : hits = {1} := by
      ext k
      unfold hits
      rw [mem_matchesAt,now,Finset.mem_singleton]
      exact ⟨And.left,fun h => by subst k; exact ⟨rfl,rfl⟩⟩
    change [.witnesses hits,.exactSet ∅,.exactSet hits] = snapshot 1
    rw [rows]; rfl
  refine (families.valid (later o)).trans ?_
  change (retry false).Admits action run.last ∧ (fun _ => snapshot o) =
    (families.issue run.last (retry false)).data ↔ _
  rw [issued,and_iff_right count_survives]
  constructor
  · intro eq
    obtain ⟨b,σ,solved⟩ := count_survives.2.2.1
    have same := congrFun eq ⟨b,σ,solved⟩
    simpa [snapshot] using same
  · intro eq; rw [eq]

/-- The answer 'one' survives, its first report does not, and using
the current occurrence restores an admitted recorded firing. -/
theorem witness_change :
    families.recordedStep.Admits (s := world) first ∧
    ¬families.recordedStep.Admits (s := run.last) (later 0) ∧
    families.recordedStep.Admits (s := run.last) (later 1) :=
  ⟨initial,fun h => Nat.zero_ne_one ((after_edit 0).mp h),(after_edit 1).mpr rfl⟩

#print axioms witness_change

end Exchange

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Observations
