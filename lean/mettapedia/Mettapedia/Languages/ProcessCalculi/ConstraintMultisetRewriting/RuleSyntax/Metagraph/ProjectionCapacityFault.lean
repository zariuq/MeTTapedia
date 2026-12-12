module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectedBagExploration
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AcknowledgedBatchReplay

/-! # Failure on growth of a private occurrence buffer
Each successful add appends one occurrence, including duplicates. A real
buffer grows geometrically and does not unallocate its capacity when a
neighbouring state drops a copy. Denying a selected growth therefore
depends on the *history* of visited states, not just the input state's key. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionCapacityFault
open AcknowledgedExploration AcknowledgedBatchReplay ProjectionMoveCost ProjectionMerge
open Search.StructuralBreadthFirst (Frontier explore)
variable {A K : Type} [LinearOrder A] [LinearOrder K]

structure Buffer (A : Type) where
  occurrences : List A
  capacity : Nat
  growths : Nat
  deriving DecidableEq, Repr

def write (initial : Nat) (deny : Option Nat) (b : Buffer A) : Op A → Bool × Buffer A
  | .remove x => if x ∈ b.occurrences then (true,{b with occurrences := b.occurrences.erase x}) else (false,b)
  | .add x =>
    if b.occurrences.length < b.capacity then (true,{b with occurrences := b.occurrences ++ [x]}) else
      let g := b.growths + 1
      if some g = deny then (false,{b with growths := g}) else
        (true,⟨b.occurrences ++ [x],max (b.occurrences.length+1) (max initial (2*b.capacity)),g⟩)

theorem write_honest (initial : Nat) (deny : Option Nat) (b : Buffer A) (e : Op A)
    (ok : (write initial deny b e).1 = true) :
    step (b.occurrences : Multiset A) e = some (((write initial deny b e).2.occurrences : List A) : Multiset A) := by
  cases e with
  | remove x =>
    by_cases h : x ∈ b.occurrences <;> simp [write,step,h] at ok ⊢
  | add x =>
    by_cases h : b.occurrences.length < b.capacity
    · simpa [write,step,h] using (List.perm_append_singleton x b.occurrences).symm
    · by_cases fault : some (b.growths + 1) = deny
      · simp [write,h,fault] at ok
      · simpa [write,step,h,fault] using (List.perm_append_singleton x b.occurrences).symm

structure Device (A : Type) where
  held : Form A
  buffer : Buffer A
  deriving DecidableEq, Repr

def empty (A : Type) : Device A := ⟨[],⟨[],0,0⟩⟩

def ready (d : Device A) : Prop := (d.buffer.occurrences : Multiset A) = contents d.held

def read (initial : Nat) (deny : Option Nat) (form : K → Form A) (halt : K → Bool)
    (choices : Multiset A → List K) : Reader K (Device A) := fun d k =>
  if halt k then some (d,[]) else
    let dest := form k
    let r := sequential (write initial deny) (ProjectionMergeOptimal.expand (align d.held dest)) d.buffer
    match r.receipt with
    | .refusal .. => none
    | .success b => some (⟨dest,b⟩,choices (b.occurrences : Multiset A))

omit [LinearOrder K] in
theorem read_sound (initial : Nat) (deny : Option Nat) (form : K → Form A)
    (halt : K → Bool) (choices : Multiset A → List K) {d f : Device A} {k : K} {next : List K}
    (valid : ready d) (got : read initial deny form halt choices d k = some (f,next)) :
    ready f ∧ next = ProjectedBagExploration.reference form halt choices k := by
  by_cases stop : halt k = true
  · simp [read,stop] at got
    obtain ⟨rfl,rfl⟩ := got; simp [ProjectedBagExploration.reference,stop,valid]
  · have noStop : halt k = false := Bool.eq_false_iff.mpr stop
    unfold read at got; simp only [noStop,Bool.false_eq_true,ite_false] at got
    split at got
    · cases got
    · rename_i b success
      simp only [Option.some.injEq,Prod.mk.injEq] at got
      obtain ⟨rfl,rfl⟩ := got
      have model := checked_through Buffer.occurrences (write initial deny) (write_honest initial deny) _ _ _ success
      rw [show (d.buffer.occurrences : Multiset A) = _ from valid,ProjectionMergeOptimal.run_merge] at model
      exact ⟨(Option.some.inj model).symm,by simp [ProjectedBagExploration.reference,stop,Option.some.inj model]⟩

theorem exact_frontier (initial : Nat) (deny : Option Nat) (form : K → Form A) (halt : K → Bool)
    (choices : Multiset A → List K) (n : Nat) (f : Frontier K) :
    let r := AcknowledgedExploration.run (read initial deny form halt choices) n f (empty A)
    r.frontier = explore (ProjectedBagExploration.reference form halt choices) r.published f ∧ Boundary n r := by
  apply prefix_exact _ _ ready _ _ _ _ (by rfl)
  intro d k f es v h
  obtain ⟨ok,rfl⟩ := read_sound initial deny form halt choices v h
  exact ⟨ok,fun _ => Iff.rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionCapacityFault
