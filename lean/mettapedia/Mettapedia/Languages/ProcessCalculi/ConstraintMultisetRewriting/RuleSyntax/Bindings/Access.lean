module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Adaptive

/-!
# Request-local access to a Transform snapshot

Only three operations can inspect the enclosing snapshot. A slot lookup
returns its live value or absence. A regional question returns the complete
set of matching addresses. A knowledge request returns the annotated store
in its frame. Other operations receive only their bound arguments. They may
include scoped solvers, private computations, nondeterministic choices
and calls of other rules. Their relation is fixed for this comparison.

Replay of one prepared execution is valid at another cut exactly when the
observations made on its actual path agree. In particular a dormant arm of
a case distinction creates no dependency, and preserving an answer says
nothing about newly available rivals.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Access

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Adaptive (History admits)

universe uOp uObj uA

variable {T O Q : Type} {Local : Type → Type → Type uOp}

abbrev Store (T Q : Type) := List (Equation T × Q)

inductive Op (T O Q : Type) (Local : Type → Type → Type uOp) : Type → Type → Type (max 1 uOp)
  | slot : Op T O Q Local O (Option T)
  | region : Op T O Q Local (T → Bool) (Finset O)
  | knowledge : Op T O Q Local PUnit (Store T Q)
  | call {A B} : Local A B → Op T O Q Local A B

structure Readout (T O Q : Type) where
  slot : O → Option T
  region : (T → Bool) → Finset O
  knowledge : Store T Q

variable (service : Meaning Local) (before after : Readout T O Q)

def meaning : Meaning (Op T O Q Local) := fun op =>
  match op with
  | .slot => fun i x => before.slot i = x
  | .region => fun r xs => before.region r = xs
  | .knowledge => fun _ k => before.knowledge = k
  | .call c => service c

/-- The non-reading case emits no dependency. -/
inductive Probe (T O : Type)
  | slot (i : O)
  | region (test : T → Bool)
  | knowledge

def probe {A B} : Op T O Q Local A B → A → Option (Probe T O)
  | .slot,i => some (.slot i)
  | .region,r => some (.region r)
  | .knowledge,_ => some .knowledge
  | .call _,_ => none

def Same : Probe T O → Prop
  | .slot i => before.slot i = after.slot i
  | .region r => before.region r = after.region r
  | .knowledge => before.knowledge = after.knowledge

def reads (log : History (Op T O Q Local)) : List (Probe T O) :=
  log.filterMap fun e => probe e.1.symbol e.1.argument

def Stable (log : History (Op T O Q Local)) :=
  ∀ p ∈ reads log, Same before after p

theorem single {A B} (op : Op T O Q Local A B) (a : A) (b : B)
    (chosen : meaning service before op a b) :
    meaning service after op a b ↔ ∀ p, probe op a = some p → Same before after p := by
  cases op <;> simp only [meaning,probe] at *
  · subst b; simp [Same,eq_comm]
  · subst b; simp [Same,eq_comm]
  · subst b; simp [Same,eq_comm]
  · simp [chosen]

theorem retained {A : Type uA} (script : Adaptive.Program (Op T O Q Local) A)
    (log : History (Op T O Q Local)) (x : A)
    (h : Authorized (admits (meaning service before)) script log x) :
    Authorized (admits (meaning service after)) script log x ↔ Stable before after log := by
  constructor
  · intro live p hp
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp hp
    exact (single service before after e.1.symbol e.1.argument e.2
      (h.2 e he)).mp (live.2 e he) p eq
  · intro stable
    refine ⟨h.1,fun e he => ?_⟩
    exact (single service before after e.1.symbol e.1.argument e.2
      (h.2 e he)).mpr (fun p eq => stable p (List.mem_filterMap.mpr ⟨e,he,eq⟩))

theorem same_cut (log : History (Op T O Q Local)) : Stable before before log := by
  intro p _
  cases p <;> rfl

theorem compose {middle : Readout T O Q} {log : History (Op T O Q Local)}
    (first : Stable before middle log) (second : Stable middle after log) :
    Stable before after log := by
  intro p hp
  have a := first p hp
  have b := second p hp
  cases p <;> exact Eq.trans a b

theorem append (xs ys : History (Op T O Q Local)) :
    Stable before after (xs ++ ys) ↔ Stable before after xs ∧ Stable before after ys := by
  simp [Stable, reads, or_imp, forall_and]

/-- At the inspectable syntax level the same small transcript remains a
derivation under precisely the same condition. -/
theorem body_iff {G A : Type} {Small : Type → Type → Type 1} (handler : Meaning Small) (p : Body (Op T O Q Small) G A)
    (g : G) (t : Bindings.Search.Trace p)
    (h : Bindings.Search.Valid (meaning handler before) p g t) :
    Bindings.Search.Valid (meaning handler after) p g t ↔
      Stable before after (Adaptive.history p g t) := by
  have run := Adaptive.emitted _ _ _ _ h
  rw [Adaptive.footprint_iff _ _ _ _ _ h]
  exact ⟨fun ok => (retained handler before after _ _ _ run).mp ⟨run.1,ok⟩,
    fun ok => ((retained handler before after _ _ _ run).mpr ok).2⟩

variable {Obj : Type uObj} {Tm : Obj → Type} [DecidableEq O]

def atCut (s : Snapshot Tm O Q) : Readout (Tm s.frame) O Q where
  slot i := if i ∈ s.present then some (s.label i) else none
  region r := s.present.filter fun i => r (s.label i) = true
  knowledge := s.facts

theorem erased (s : Snapshot Tm O Q) (label : O → Tm s.frame)
    (live : ∀ i ∈ s.present, label i = s.label i) :
    atCut ({s with label := label} : Snapshot Tm O Q) = atCut s := by
  unfold atCut
  congr 1
  · funext i
    by_cases h : i ∈ s.present <;> simp [h]
    exact live i h
  · funext r
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_right (fun h => by rw [live i h])

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Access
