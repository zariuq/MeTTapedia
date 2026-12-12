module

public import Mettapedia.GSLT.Core.StoppingMonitor
public import Mettapedia.GSLT.Core.InevitableObservation
public import Mettapedia.GSLT.Core.IndexedCommandBlocks
public import Mathlib.Data.Fintype.Powerset

/-!
# Several stopping targets and the scope of their witnesses

A single observation letter can mark several target identifiers. The shared-run
observer remembers the subset seen on its own path. An across-runs query takes
one reachability witness for each target. Both readings include the start.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.MultipleStoppingTargets

open StoppingMonitor IndexedOperational
universe u v w
variable {I : Type u} {A : Type v} [DecidableEq I]

/-- Only requested identifiers occupy bits, even when the identifier type is infinite. -/
abbrev Mask (goals : Finset I) := Finset goals

omit [DecidableEq I] in
theorem mask_size (goals : Finset I) : Fintype.card (Mask goals) = 2 ^ goals.card := by
  simp [Mask]

def monitor (goals : Finset I) (marks : A → Finset I) : DFA A (Mask goals) where
  start := ∅
  step q a := q ∪ goals.attach.filter (fun i => i.val ∈ marks a)
  accept := {q | ∀ i : goals, i ∈ q}

def visited (marks : A → Finset I) : List A → Finset I
  | [] => ∅
  | a::w => marks a ∪ visited marks w

theorem eval_mask (goals : Finset I) (marks : A → Finset I) (q : Mask goals) (word : List A) (i : goals) :
    i ∈ (monitor goals marks).evalFrom q word ↔ i ∈ q ∨ i.val ∈ visited marks word := by
  induction word generalizing q with
  | nil => simp [visited]
  | cons a w ih =>
    rw [DFA.evalFrom_cons,ih]
    simp [monitor,visited,or_assoc]

theorem accepts_iff (goals : Finset I) (marks : A → Finset I) (word : List A) :
    word ∈ (monitor goals marks).accepts ↔ goals ⊆ visited marks word := by
  change (∀ i : goals, i ∈ (monitor goals marks).evalFrom ∅ word) ↔ _
  simp only [eval_mask,Finset.notMem_empty,false_or]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.property⟩

variable {S : GSLT.{w}} (r : Reading S A) (goals : Finset I) (marks : A → Finset I)

/-- A cut exploration of the source/observer product may stop with every requested bit. -/
def Shared (s : S.Term) : Prop :=
  let m := monitor goals marks
  ∃ last, (StopAtObservation.stopped (goal r m)).MultiStep
    (s,m.step m.start (r.read s)) last ∧ last.2 ∈ m.accept

/-- Each requested identifier can have a different successful exploration. -/
def Across (s : S.Term) : Prop :=
  ∀ i ∈ goals, ∃ t, S.MultiStep s t ∧ i ∈ marks (r.read t)

theorem shared_iff (s : S.Term) : Shared r goals marks s ↔
    ∃ (t : S.Term) (p : ExecutionPath S s t), goals ⊆ visited marks (r.read s :: letters r p) := by
  exact (stopped_iff r (monitor goals marks) s).trans
    (exists_congr fun _ => exists_congr fun _ => accepts_iff goals marks _)

/-- Every observation in a trace has a reachable source-state witness at
that point of the trace. -/
private theorem reachable_mark {s t : S.Term} (p : ExecutionPath S s t) (i : I)
    (hit : i ∈ visited marks (r.read s :: letters r p)) :
    ∃ y, S.MultiStep s y ∧ i ∈ marks (r.read y) := by
  induction p with
  | refl => exact ⟨_,.refl _,by simpa [letters,visited] using hit⟩
  | @cons s u t edge rest ih =>
    rcases Finset.mem_union.mp hit with here | later
    · exact ⟨s,.refl _,here⟩
    · obtain ⟨y,path,mark⟩ := ih later
      exact ⟨y,.step edge.down path,mark⟩

private theorem endpoint_marks {s t : S.Term} (p : ExecutionPath S s t) :
    marks (r.read t) ⊆ visited marks (r.read s :: letters r p) := by
  induction p with
  | refl => simp [letters,visited]
  | cons _ _ ih => exact fun i mem => Finset.mem_union_right _ (ih mem)

theorem shared_implies_across (s : S.Term) (h : Shared r goals marks s) : Across r goals marks s := by
  obtain ⟨_,p,all⟩ := (shared_iff r goals marks s).mp h
  exact fun i hi => reachable_mark r marks p i (all hi)

/-- Independent singleton may queries are exactly the across-runs reading. -/
theorem across_iff_singletons (s : S.Term) : Across r goals marks s ↔
    ∀ i ∈ goals, Shared r {i} marks s := by
  constructor
  · intro h i req
    obtain ⟨t,path,found⟩ := h i req
    obtain ⟨p⟩ := (executionPath_nonempty_iff_multiStep S s t).mpr path
    exact (shared_iff r {i} marks s).mpr ⟨t,p,Finset.singleton_subset_iff.mpr (endpoint_marks r marks p found)⟩
  · intro h i req
    exact shared_implies_across r {i} marks s (h i req) i (Finset.mem_singleton_self i)

/-- Marks on the initial state need no moves, including an empty goal set. -/
theorem initial (s : S.Term) (hit : goals ⊆ marks (r.read s)) : Shared r goals marks s :=
  (shared_iff r goals marks s).mpr ⟨s,.refl _,by simpa [letters,visited] using hit⟩

theorem empty_targets (s : S.Term) : Shared r (∅ : Finset I) marks s ∧ Across r ∅ marks s :=
  ⟨initial r ∅ marks s (Finset.empty_subset _),by intro _ hit; cases hit⟩


section Universal
open InevitableObservation

private theorem must_mono {X : Type*} {step : X → X → Prop} {p q : X → Prop}
    (implies : ∀ x, p x → q x) {x : X} (h : Inevitable step p x) : Inevitable step q x := by
  induction h with
  | hit yes => exact .hit (implies _ yes)
  | progress enabled _ ih => exact .progress enabled ih

private theorem must_both {X : Type*} {step : X → X → Prop} {p q : X → Prop}
    (stayP : ∀ x y, step x y → p x → p y) (stayQ : ∀ x y, step x y → q x → q y) {x : X}
    (hp : Inevitable step p x) (hq : Inevitable step q x) : Inevitable step (fun t => p t ∧ q t) x := by
  have already {z : X} (done : Inevitable step q z) (holds : p z) : Inevitable step (fun t => p t ∧ q t) z := by
    induction done with
    | hit yes => exact .hit ⟨holds,yes⟩
    | progress enabled _ ih => exact .progress enabled fun y edge => ih y edge (stayP _ _ edge holds)
  induction hp with
  | hit yes => exact already hq yes
  | progress enabled _ ih =>
    refine .progress enabled fun y edge => ih y edge ?_
    cases hq with
    | hit yes => exact .hit (stayQ _ _ edge yes)
    | progress _ all => exact all y edge

private theorem must_family {X T : Type*} [DecidableEq T] {step : X → X → Prop} (p : T → X → Prop)
    (stays : ∀ i x y, step x y → p i x → p i y) (ts : Finset T) (x : X) :
    Inevitable step (fun y => ∀ i ∈ ts, p i y) x ↔ ∀ i ∈ ts, Inevitable step (p i) x := by
  constructor
  · intro h i hi
    exact must_mono (fun _ atAll => atAll i hi) h
  · intro h
    induction ts using Finset.induction_on with
    | empty => exact .hit (by simp)
    | @insert i is _ ih =>
      have tail := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have joined := must_both (stays i)
        (fun a b e (prior : ∀ j ∈ is, p j a) j hj => stays j a b e (prior j hj)) (h i (Finset.mem_insert_self ..)) tail
      apply must_mono _ joined
      rintro y ⟨found,others⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | inside
      · exact found
      · exact others j inside

private theorem mem_step (i : goals) (q : Mask goals) (a : A) :
    i ∈ (monitor goals marks).step q a ↔ i ∈ q ∨ i.val ∈ marks a := by simp [monitor]

private theorem must_bit_projects (i : goals) (x : (product r (monitor goals marks)).Term)
    (h : Inevitable (product r (monitor goals marks)).Step (fun y => i ∈ y.2) x) :
    i ∈ x.2 ∨ Inevitable S.Step (fun s => i.val ∈ marks (r.read s)) x.1 := by
  induction h with
  | hit yes => exact .inl yes
  | @progress x enabled _ ih =>
    by_cases old : i ∈ x.2
    · exact .inl old
    · obtain ⟨pair,edge⟩ := enabled
      refine .inr (.progress ⟨pair.1,edge.1⟩ (fun t e => ?_))
      let q := (monitor goals marks).step x.2 (r.read t)
      rcases ih (t,q) ⟨e,rfl⟩ with seen | eventually
      · exact .hit (((mem_step goals marks i _ _).mp seen).resolve_left old)
      · exact eventually

private theorem must_bit_lifts (i : goals) {s : S.Term} (h : Inevitable S.Step (fun t => i.val ∈ marks (r.read t)) s)
    (q : Mask goals) (current : i.val ∈ marks (r.read s) → i ∈ q) :
    Inevitable (product r (monitor goals marks)).Step (fun y => i ∈ y.2) (s,q) := by
  induction h generalizing q with
  | hit yes => exact .hit (current yes)
  | @progress s enabled _ ih =>
    obtain ⟨t,e⟩ := enabled
    refine .progress ⟨(t,(monitor goals marks).step q (r.read t)), e,rfl⟩ ?_
    rintro ⟨u,v⟩ ⟨edge,same⟩
    change v = (monitor goals marks).step q (r.read u) at same
    subst v
    exact ih u edge _ fun found => (mem_step goals marks i _ _).mpr (.inr found)

/-- Under unrestricted maximal executions, visiting all finitely many targets
is equivalent to each target being inevitable in the original system.
The monitor's initial reading counts toward both judgments. -/
theorem inevitable_all_iff (s : S.Term) :
    Inevitable (product r (monitor goals marks)).Step (goal r (monitor goals marks))
        (s,(monitor goals marks).step ∅ (r.read s)) ↔
      ∀ i ∈ goals, Inevitable S.Step (fun t => i ∈ marks (r.read t)) s := by
  let M := monitor goals marks
  let T := product r M
  let q := M.step ∅ (r.read s)
  have stable (i : goals) (a b : T.Term) (edge : T.Step a b) (present : i ∈ a.2) : i ∈ b.2 := by
    rw [edge.2]; exact (mem_step goals marks i _ _).mpr (.inl present)
  have all := must_family (step := T.Step) (fun (i : goals) (a : T.Term) => i ∈ a.2)
    stable Finset.univ (s,q)
  simp only [Finset.mem_univ,true_implies] at all
  refine all.trans ?_
  constructor
  · intro h i hi
    rcases must_bit_projects r goals marks ⟨i,hi⟩ (s,q) (h ⟨i,hi⟩) with now | later
    · exact .hit (by simpa [q,M,monitor] using now)
    · exact later
  · intro h i
    exact must_bit_lifts r goals marks i (h i i.property) q fun hit => (mem_step goals marks i _ _).mpr (.inr hit)

/-- Stopping the product at the first jointly seen mask preserves the same
unrestricted maximal-run specification. -/
theorem cut_inevitable_all_iff (s : S.Term) :
    Inevitable (StopAtObservation.stopped (goal r (monitor goals marks))).Step (goal r (monitor goals marks))
        (s,(monitor goals marks).step ∅ (r.read s)) ↔
      ∀ i ∈ goals, Inevitable S.Step (fun t => i ∈ marks (r.read t)) s :=
  (InevitableObservation.stopped_iff _ _).trans (inevitable_all_iff r goals marks s)

end Universal


namespace Controls
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-- Two initial choices. With the passage enabled, red can subsequently turn blue. -/
def move (passage : Bool) (x y : Option Bool) : Prop :=
  (x = none ∧ ∃ b, y = some b) ∨ (passage = true ∧ x = some false ∧ y = some true)

def system (passage : Bool) := equalityGSLT (Option Bool) (move passage)

def reading (passage : Bool) : Reading (system passage) (Option Bool) := ⟨id,fun e => e⟩

def paint : Option Bool → Finset Bool
  | none => ∅
  | some b => {b}

abbrev both : Finset Bool := Finset.univ

theorem separate_witnesses : Across (reading false) both paint none := by
  intro b _
  refine ⟨some b, @GSLT.MultiStep.step (system false) none (some b) (some b) (Or.inl ⟨rfl,b,rfl⟩) (.refl _),?_⟩
  exact Finset.mem_singleton_self b

private theorem no_departure (b : Bool) {t} (p : ExecutionPath (system false) (some b) t) :
    letters (reading false) p = [] := by
  cases p with
  | refl => rfl
  | cons edge _ =>
    rcases edge.down with ⟨impossible,_⟩ | ⟨impossible,_,_⟩ <;> contradiction

theorem no_shared_witness : ¬ Shared (reading false) both paint none := by
  intro h
  obtain ⟨t,p,hits⟩ := (shared_iff _ _ _ _).mp h
  cases p with
  | refl =>
    have bad := hits (Finset.mem_univ true)
    exact (by decide : true ∉ visited paint [none]) bad
  | cons edge rest =>
    rcases edge.down with ⟨_,b,rfl⟩ | ⟨impossible,_,_⟩
    · have bad := hits (Finset.mem_univ (!b))
      change (!b) ∈ paint none ∪ (paint (some b) ∪ visited paint (letters (reading false) rest)) at bad
      rw [no_departure b rest] at bad
      cases b <;> simp [paint,visited] at bad
    · contradiction

/-- With the connecting edge in place one and the same path witnesses
both colors, at two different post-start states. -/
theorem successive_targets : Shared (reading true) both paint none := by
  apply (shared_iff ..).mpr
  let p : ExecutionPath (system true) none (some true) :=
    .cons (middle := some false) ⟨Or.inl ⟨rfl,false,rfl⟩⟩
      (.cons ⟨Or.inr ⟨rfl,rfl,rfl⟩⟩ (.refl _))
  refine ⟨some true,p,?_⟩
  intro i _
  cases i <;> decide

/-- One letter may mark both targets together; this input is already
accepting before the first move. -/
theorem simultaneous_initial : Shared (reading false) both (fun _ => both) none :=
  initial _ _ _ _ (Finset.Subset.refl _)

/-- The direct blue choice still misses red forever at a deadlock. Allowing
a shared successful path does not make that shared visit inevitable. -/
theorem shared_without_must :
    Shared (reading true) both paint none ∧
    ¬ InevitableObservation.Inevitable (product (reading true) (monitor both paint)).Step
      (goal (reading true) (monitor both paint)) (none,(monitor both paint).step ∅ none) := by
  refine ⟨successive_targets,fun h => ?_⟩
  have red := (inevitable_all_iff _ _ _ _).mp h false (Finset.mem_univ _)
  have noRed : false ∉ paint ((reading true).read none) := by decide
  have first : (system true).Step none (some true) := Or.inl ⟨rfl,true,rfl⟩
  have after := InevitableObservation.next red (t := some true) ⟨noRed,first⟩
  cases after with
  | hit yes => exact (by decide : false ∉ paint (some true)) yes
  | progress enabled _ =>
    obtain ⟨y,e⟩ := enabled
    rcases e with ⟨impossible,_⟩ | ⟨_,impossible,_⟩ <;> contradiction

end Controls

end Mettapedia.GSLT.MultipleStoppingTargets
