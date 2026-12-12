module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AcknowledgedExploration
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedProjectionVisit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.DynamicCountRuns

/-! # Acknowledged projection moves for actual guarded bag transitions
The explorer asks the private projection only after the entire move is
acknowledged. If it cannot be made readable, the branch offers no
successor list. This differs from a successful empty enumeration.
A declared halt needs no projection. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectedBagExploration
open Search.StructuralBreadthFirst
open AcknowledgedExploration CheckedProjectionVisit ProjectionMerge
open NativeProviderContracts.ProjectionMove (Projection)
variable {A K : Type} [LinearOrder A] [LinearOrder K]

structure Cursor (A : Type) where
  held : Form A
  projection : Projection A

def start (A : Type) : Cursor A := ⟨[],⟨[],0,true⟩⟩

def Sound (h : A → Nat) (c : Cursor A) : Prop :=
  c.projection.valid = true ∧ Represents h c.projection (contents c.held)

omit [LinearOrder A] in
theorem sound_start (h : A → Nat) : Sound h (start A) := by
  exact ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩

def propose (h : A → Nat) (write : Writer A) (c : Cursor A) (target : Form A) :=
  applyMany h write c.projection (ProjectionMergeOptimal.expand (align c.held target))

def reader (h : A → Nat) (write : Writer A) (form : K → Form A) (halt : K → Bool)
    (enumerate : Multiset A → List K) : Reader K (Cursor A) := fun c k =>
  if halt k then some (c,[]) else
    let p := propose h write c (form k)
    if p.valid then some (⟨form k,p⟩,enumerate (p.published : Multiset A)) else none

def reference (form : K → Form A) (halt : K → Bool) (enumerate : Multiset A → List K) (k : K) :=
  if halt k then [] else enumerate (contents (form k))

theorem proposal_represents (h : A → Nat) {w : Writer A} (ack : Honest w)
    {c : Cursor A} (sound : Sound h c) (target : Form A) :
    Represents h (propose h w c target) (contents target) :=
  many h ack sound.2 (ProjectionMergeOptimal.run_merge c.held target)

omit [LinearOrder K] in
theorem reader_sound (h : A → Nat) {w : Writer A} (ack : Honest w)
    (form : K → Form A) (halt : K → Bool) (enumerate : Multiset A → List K)
    {c d : Cursor A} {k : K} {next : List K} (before : Sound h c)
    (ok : reader h w form halt enumerate c k = some (d,next)) :
    Sound h d ∧ next = reference form halt enumerate k := by
  by_cases stop : halt k = true
  · simp [reader,stop] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [reference,stop,before]
  · have represented := proposal_represents h ack before (form k)
    cases accepted : (propose h w c (form k)).valid with
    | false => simp [reader,stop,accepted] at ok
    | true =>
      simp [reader,stop,accepted] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨⟨accepted,represented⟩,by simp [reference,stop,(represented accepted).1]⟩

/-- This covers incomplete runs, a failed move into a later branch, and
a move whose hash collides with that of a different physical bag. The
hash need not be injective. -/
theorem frontier_exact (h : A → Nat) {w : Writer A} (ack : Honest w)
    (form : K → Form A) (halt : K → Bool) (enumerate : Multiset A → List K)
    (n : Nat) (f : Frontier K) {c : Cursor A} (before : Sound h c) :
    let r := run (reader h w form halt enumerate) n f c
    r.frontier = explore (reference form halt enumerate) r.published f ∧ Boundary n r := by
  apply prefix_exact _ _ (Sound h) _ _ _ _ before
  intro c k d es valid got
  obtain ⟨live,rfl⟩ := reader_sound h ack form halt enumerate valid got
  exact ⟨live,fun _ => Iff.rfl⟩

/-- The state key here is the sorted list, not the hash. Duplicate
occurrences stay in that list. A production provider may supply a grouped
form; the exploration theorem above does not prescribe that encoding. -/
def singletonForm (xs : List A) : Form A := xs.map fun x => (x,1)

omit [LinearOrder A] in
theorem singleton_contents (xs : List A) : contents (singletonForm xs) = (xs : Multiset A) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [singletonForm,contents] at ih ⊢; simpa using congrArg (Multiset.cons a) ih

def guarded (rules : List (StableCountRuns.Law A)) (s : Multiset A) : List (List A) :=
  (DynamicCountRuns.next rules s).map (fun t => t.sort (· ≤ ·))

theorem guarded_exact (rules : List (StableCountRuns.Law A)) (s : Multiset A) (target : List A) :
    target ∈ guarded rules s ↔ ∃ t, StableCountRuns.Full rules s t ∧ target = t.sort (· ≤ ·) := by
  simp only [guarded,List.mem_map,DynamicCountRuns.next_exact]
  exact ⟨fun ⟨t,h,e⟩ => ⟨t,h,e.symm⟩,fun ⟨t,h,e⟩ => ⟨t,h,e.symm⟩⟩

theorem guarded_prefix (rules : List (StableCountRuns.Law A)) {w : Writer A} (ack : Honest w)
    (h : A → Nat) (n : Nat) (seed : Multiset A) :
    let f := Search.StructuralBreadthFirst.start (seed.sort (· ≤ ·))
    let r := run (reader h w singletonForm (fun _ => false) (guarded rules)) n f (start A)
    r.frontier = explore (fun xs => guarded rules (xs : Multiset A)) r.published f ∧ Boundary n r := by
  have same : reference singletonForm (fun _ => false) (guarded rules) =
      fun (xs : List A) => guarded rules (xs : Multiset A) := by
    funext xs; simp [reference,singleton_contents]
  rw [← same]
  exact frontier_exact h ack singletonForm (fun _ => false) (guarded rules) n
      (Search.StructuralBreadthFirst.start (seed.sort (· ≤ ·))) (sound_start h)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectedBagExploration
