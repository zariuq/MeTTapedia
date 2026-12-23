module

public import Mettapedia.GSLT.Dynamics.RegionReuse
public import Mettapedia.Languages.HOLLight.ReplayRetained

/-!
# An external request at the HOLR delivery boundary

The caller supplies an output position, a label, a theory and a sequent.
Definitions and axioms are compared in order, up to alpha conversion of
their sequents. The label must name the same theorem and dependencies.
This is a test of what the replay delivered. It does not replace checking
the replay, or infer the original slot ID of an emitted object.

A delivery transfers ownership without changing the order of earlier
deliveries followed by pending outputs. This suffices for the external
request and the list of retained roots. A reader of the next queue entry
can observe a successful transfer.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.RequestedReplay

open RuleModulePrimitives RuleModuleKernelSyntax RuleModuleKernelSoundness
open RuleModuleAlphaOrder (namedOrder)
open ReplayOccupancy (Kept)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse

structure Request where
  ordinal : Nat
  label : Str
  policy : Policy
  theory : Thy
  sequent : HThm
  dependencies : Ids

def statements : Thms → Thms → Bool
  | .nil, .nil => true
  | .cons actual more, .cons expected rest =>
    decide (expectAlpha actual expected.asl expected.concl = .yes) && statements more rest
  | _, _ => false

/-- Only the three named comparisons can be independently omitted.
The authority, signature, axiom list, dependencies and label are always
checked. -/
structure Demand where
  definitions : Bool := true
  conclusion : Bool := true
  hypotheses : Bool := true
  deriving DecidableEq

def check (d : Demand) (task : Request) (kernel : Kern) (held : Kept) : Bool :=
  match (held.handles ++ held.pending)[task.ordinal]? with
  | some (.thm th deps) =>
    decide (kernel.pol = task.policy) &&
    decide (kernel.thy.tcs = task.theory.tcs) &&
    decide (kernel.thy.ccs = task.theory.ccs) &&
    statements kernel.thy.axioms task.theory.axioms &&
    decide (expectAxioms deps task.dependencies = .yes) &&
    held.labels.any (fun row => decide (row.2 = (task.label, Obj.thm th deps))) &&
    (!d.definitions || statements kernel.thy.defs task.theory.defs) &&
    (!d.conclusion || decide (namedOrder [] th.concl task.sequent.concl = some .eq)) &&
    (!d.hypotheses ||
      decide (forallExistsAconv th.asl task.sequent.asl = .yes) &&
      decide (forallExistsAconv task.sequent.asl th.asl = .yes))
  | _ => false

/-- A matching conclusion without the requested hypotheses is insufficient. -/
theorem full_check {task : Request} {kernel : Kern} {held : Kept}
    (ok : check {} task kernel held) :
    ∃ th deps, (held.handles ++ held.pending)[task.ordinal]? = some (.thm th deps) ∧
      (∃ i, (i,task.label,Obj.thm th deps) ∈ held.labels) ∧
      kernel.pol = task.policy ∧ kernel.thy.tcs = task.theory.tcs ∧
      kernel.thy.ccs = task.theory.ccs ∧
      statements kernel.thy.axioms task.theory.axioms ∧
      statements kernel.thy.defs task.theory.defs ∧
      expectAxioms deps task.dependencies = .yes ∧
      expectAlpha th task.sequent.asl task.sequent.concl = .yes := by
  unfold check at ok
  split at ok
  · rename_i th deps found
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.not_true, Bool.false_or, and_assoc] at ok
    obtain ⟨policy,types,constants,axioms,uses,label,defs,goal,a,b⟩ := ok
    obtain ⟨⟨i,name,obj⟩,mem,equal⟩ := label
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    refine ⟨th,deps,found,⟨i,mem⟩,policy,types,constants,axioms,defs,uses,?_⟩
    rw [expectAlpha,goal,a,b]
    rfl
  · contradiction

theorem order_preserved (k : Kept) (allocated : Bool) :
    (k.deliver allocated).2.handles ++ (k.deliver allocated).2.pending = k.handles ++ k.pending := by
  cases h : k.pending <;> cases allocated <;> simp [Kept.deliver,h]

theorem delivery (d : Demand) (task : Request) (kernel : Kern) (k : Kept) (allocated : Bool) :
    check d task kernel (k.deliver allocated).2 = check d task kernel k := by
  have labels : (k.deliver allocated).2.labels = k.labels := by
    cases h : k.pending <;> cases allocated <;> simp [Kept.deliver,h]
  rw [check,check,order_preserved,labels]

inductive Question
  | task (d : Demand) (request : Request)
  | roots
  | next

def Reply : Question → Type
  | .task .. => Bool
  | .roots => List Obj
  | .next => Option Obj

structure Transfer where
  kernel : Kern
  held : Kept
  allocated : Bool

def read (kernel : Kern) (held : Kept) : (q : Question) → Reply q
  | .task d task => check d task kernel held
  | .roots => held.roots
  | .next => held.pending.head?

def prior (i : Transfer) := read i.kernel i.held
def current (i : Transfer) := read i.kernel (i.held.deliver i.allocated).2

def keep : (q : Question) → Reply q → Bool
  | .task .., _ | .roots, _ => true
  | .next, answer => answer.isNone

/-- With both success and failure possible, every nonempty next reply
has a counterexample. An empty queue cannot gain an output by delivery. -/
theorem admissible_iff (q : Question) (a : Reply q) :
    (⟨q,a⟩ : Sigma Reply) ∈ safe prior current Set.univ Set.univ ↔ keep q a = true := by
  change (q ∈ (Set.univ : Set _) → ∀ i ∈ (Set.univ : Set Transfer),
    prior i q = a → current i q = a) ↔ _
  cases q with
  | task d task =>
    refine ⟨fun _ => rfl,fun _ _ i _ old => ?_⟩
    exact (delivery d task i.kernel i.held i.allocated).trans old
  | roots =>
    refine ⟨fun _ => rfl,fun _ _ i _ old => ?_⟩
    exact (i.held.delivered i.allocated).trans old
  | next =>
    change Option Obj at a
    cases a with
    | none =>
      refine ⟨fun _ => rfl,fun _ _ i _ old => ?_⟩
      change i.held.pending.head? = none at old
      change (i.held.deliver i.allocated).2.pending.head? = none
      simp [Kept.deliver,List.head?_eq_none_iff.mp old]
    | some obj =>
      refine ⟨fun valid => ?_,by intro bad; contradiction⟩
      let i : Transfer := ⟨(initialReplay .sealed .strict).kern, Kept.start.emit obj, true⟩
      have impossible : (none : Option Obj) = some obj :=
        valid (Set.mem_univ _) i (Set.mem_univ _) rfl
      contradiction

theorem greatest :
    IsGreatest (available (run prior current) current (observe Reply Set.univ) Set.univ)
      {entry | keep entry.1 entry.2 = true} := by
  have eq : {entry : Sigma Reply | keep entry.1 entry.2 = true} =
      safe prior current Set.univ Set.univ := by
    ext entry
    exact (admissible_iff entry.1 entry.2).symm
  rw [eq]
  exact maximal ..

end Mettapedia.Languages.HOLLight.RequestedReplay
