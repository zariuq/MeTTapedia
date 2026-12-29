module

public import Mettapedia.GSLT.Control.EvaluationView
public import Mettapedia.GSLT.Control.SortedEvaluation
public import Mettapedia.GSLT.Compilation.FiniteMustQuery
public import Mettapedia.Logic.Relation.BoundedReachability
public import Mettapedia.Logic.Relation.GeneralizedBuchi

/-! # Universal eventual reports on settled evaluation paths

A finite exploration is closed when all successors before the first matching
report have been covered. A losing path then either ends at a non-reporting
deadlock or reaches a nonempty cycle while avoiding the requested observation.
The graph records the plugged term of a settled configuration. The ordered
simulation transports the all-path judgment between this graph and the
machine. Fair service of distinct search branches is a separate query.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Must
open Mettapedia.GSLT.InevitableObservation
open Mettapedia.Logic.Relation (saturate saturateStep reachSet mem_reachSet_iff)
open Mettapedia.GSLT.Compilation
open _root_.Relation (ReflTransGen)

variable {X Y : Type}

/-- Move universal reachability through a relation matching the enabled moves
in both directions. The relation may identify several machine states. -/
theorem carry {rel : X → Y → Prop} {a : X → X → Prop} {b : Y → Y → Prop}
    {p : X → Prop} {q : Y → Prop}
    (hit : ∀ x y, rel x y → p x → q y)
    (forth : ∀ x y, rel x y → ∀ u, a x u → ∃ v, b y v ∧ rel u v)
    (back : ∀ x y, rel x y → ∀ v, b y v → ∃ u, a x u ∧ rel u v)
    {x : X} (must : Inevitable a p x) : ∀ y, rel x y → Inevitable b q y := by
  induction must with
  | hit h => exact fun y r => .hit (hit _ y r h)
  | @progress x live _ ih =>
    intro y r
    obtain ⟨u,move⟩ := live
    obtain ⟨v,other,_⟩ := forth x y r u move
    refine .progress ⟨v,other⟩ ?_
    intro z edge
    obtain ⟨w,step,linked⟩ := back x y r z edge
    exact ih w step z linked

/-- Every maximal run satisfies the same eventual observation after statically
unreturning roots are pruned. Steps inside those roots are still serviced. -/
theorem prune_unreturning_iff {V : TermView} [DecidableEq V.Con] {sig : SortedSignature V}
    {d : Declaration V} (wf : d.WellFormed) {Candidate : Type}
    (candidates : V.Term → List Candidate) (attempt : V.Term → Candidate → List V.Term)
    (preserves : ∀ a, Preserves sig fun r r' => r' ∈ attempt r a)
    {root : d.signature.Kind} {s : sig.Sorts} {q : Machines.Refocusing.Configuration d.signature Candidate root}
    (sorted : Conforms sig s q.readback) (goal : Machines.Refocusing.Configuration d.signature Candidate root → Prop) :
    Inevitable (fun x y => y ∈ ((d.strategy wf (pruneUnreturning sig d candidates) attempt).machine root).step x) goal q ↔
      Inevitable (fun x y => y ∈ ((d.strategy wf candidates attempt).machine root).step x) goal q := by
  let full := (d.strategy wf candidates attempt).machine root
  let pruned := (d.strategy wf (pruneUnreturning sig d candidates) attempt).machine root
  let related (x y : Machines.Refocusing.Configuration d.signature Candidate root) := x = y ∧ Conforms sig s x.readback
  have hit : ∀ x y, related x y → goal x → goal y := by rintro x _ ⟨rfl, _⟩ h; exact h
  have forth : ∀ x y, related x y → ∀ u, u ∈ pruned.step x → ∃ v, v ∈ full.step y ∧ related u v := by
    rintro x _ ⟨rfl, well⟩ u member
    have same : pruned.step x = full.step x := machine_prune_unreturning wf candidates attempt x well
    rw [same] at member
    exact ⟨u, member, rfl, machine_preserves wf preserves member well⟩
  have back : ∀ x y, related x y → ∀ u, u ∈ full.step x → ∃ v, v ∈ pruned.step y ∧ related u v := by
    rintro x _ ⟨rfl, well⟩ u member
    have same : pruned.step x = full.step x := machine_prune_unreturning wf candidates attempt x well
    exact ⟨u, same.symm ▸ member, rfl, machine_preserves wf preserves member well⟩
  have symm : ∀ {x y}, related x y → related y x := by rintro x _ ⟨rfl, h⟩; exact ⟨rfl, h⟩
  constructor
  · intro h
    exact carry hit forth (fun x y r v hv => (back y x (symm r) v hv).imp fun _ h => ⟨h.1, symm h.2⟩)
      h q ⟨rfl, sorted⟩
  · intro h
    exact carry hit back (fun x y r v hv => (forth y x (symm r) v hv).imp fun _ h => ⟨h.1, symm h.2⟩)
      h q ⟨rfl, sorted⟩

variable [DecidableEq X]

def cut (g : X → Finset X) (hit : X → Bool) (x : X) := if hit x then ∅ else g x

private theorem mem_cut {g : X → Finset X} {hit : X → Bool} {x y : X} :
    y ∈ cut g hit x ↔ before (fun a b => b ∈ g a) (fun a => hit a = true) x y := by
  cases h : hit x <;> simp [cut,before,h]

section Finite
variable [Fintype X] (g : X → Finset X) (hit : X → Bool) (s : X)

/-- The endpoints of all failing finite maximal paths, and all reachable pivots
supporting a nonempty loop of avoiding moves. Initial goals cannot be failures. -/
def terminals : Finset X :=
  (reachSet (cut g hit) {s}).filter fun x => hit x = false ∧ g x = ∅

def cycles : Finset X :=
  (reachSet (cut g hit) {s}).filter fun p => ∃ r ∈ cut g hit p, p ∈ reachSet (cut g hit) {r}

theorem terminal_iff (z : X) :
    z ∈ terminals g hit s ↔ ReflTransGen (before (fun a b => b ∈ g a) (fun a => hit a = true)) s z ∧
      hit z = false ∧ g z = ∅ := by
  simp only [terminals,Finset.mem_filter,mem_reachSet_iff,Finset.mem_singleton,
    exists_eq_left,mem_cut]

theorem cycle_iff (p : X) :
    let edge := before (fun a b => b ∈ g a) (fun a => hit a = true)
    p ∈ cycles g hit s ↔ ReflTransGen edge s p ∧ ∃ r, edge p r ∧ ReflTransGen edge r p := by
  simp only [cycles,Finset.mem_filter,mem_reachSet_iff,Finset.mem_singleton,
    exists_eq_left,mem_cut]

private theorem cycle_path :
    (cycles g hit s).Nonempty ↔ ∃ w : Nat → X, w 0 = s ∧
      ∀ n, before (fun a b => b ∈ g a) (fun a => hit a = true) (w n) (w (n+1)) := by
  let good := fun (_ : Empty) (_ : X) => true
  have decision := Mettapedia.Logic.Relation.GeneralizedBuchi.check_iff (cut g hit) {s} good
  have found : (cycles g hit s).Nonempty ↔
      Mettapedia.Logic.Relation.GeneralizedBuchi.check (cut g hit) {s} good = true := by
    simp only [cycles,Mettapedia.Logic.Relation.GeneralizedBuchi.check,decide_eq_true_eq,Finset.Nonempty,Finset.mem_filter]
    constructor
    · rintro ⟨p,known,loop⟩
      exact ⟨p,known,loop,fun i => nomatch i⟩
    · rintro ⟨p,known,loop,_⟩
      exact ⟨p,known,loop⟩
  rw [found,decision]
  simp [Mettapedia.Logic.Relation.GeneralizedBuchi.Accepts,good,mem_cut]

theorem failure_iff : (terminals g hit s).Nonempty ∨ (cycles g hit s).Nonempty ↔
    ¬ Inevitable (fun a b => b ∈ g a) (fun a => hit a = true) s := by
  classical
  rw [maximal_runs_iff,cycle_path]
  have finite : (terminals g hit s).Nonempty ↔ ∃ z,
      ReflTransGen (before (fun a b => b ∈ g a) (fun a => hit a = true)) s z ∧
      ¬hit z = true ∧ ¬∃ t, t ∈ g z := by
    simp only [Finset.Nonempty,terminal_iff, Bool.not_eq_true,←Finset.not_nonempty_iff_eq_empty]
  rw [finite,← not_or,not_not,or_comm]
end Finite

inductive Result (X : Type) where
  | pending
  | yes
  | no (terminals cycles : Finset X)
  deriving DecidableEq

def Result.verdict : Result X → Mettapedia.GSLT.PrefixVerdicts.Verdict
  | .pending => .pending
  | .yes => .yes
  | .no .. => .no

def restrict (g : X → Finset X) (region : Finset X) (x : region) : Finset region :=
  let outgoing := g x.val
  region.attach.filter fun y => y.val ∈ outgoing

private theorem mem_restrict {g : X → Finset X} {region : Finset X} {x y : region} :
    y ∈ restrict g region x ↔ y.val ∈ g x.val := by simp [restrict]

private theorem restricted_iff {g : X → Finset X} {hit : X → Bool} {region : Finset X}
    (closed : ∀ x ∈ region, g x ⊆ region) (s : region) :
    Inevitable (fun a b => b ∈ restrict g region a) (fun x => hit x.val = true) s ↔
      Inevitable (fun a b => b ∈ g a) (fun x => hit x = true) s.val := by
  let rel := fun (x : region) (y : X) => x.val = y
  have forth : ∀ x y, rel x y → ∀ u, u ∈ restrict g region x → ∃ v, v ∈ g y ∧ rel u v := by
    rintro x _ rfl u mem
    exact ⟨u.val,mem_restrict.mp mem,rfl⟩
  have back : ∀ x y, rel x y → ∀ v, v ∈ g y → ∃ u, u ∈ restrict g region x ∧ rel u v := by
    rintro x _ rfl v mem
    exact ⟨⟨v,closed x x.property mem⟩,mem_restrict.mpr mem,rfl⟩
  constructor
  · intro h
    exact carry (rel := rel) (fun _ _ same => same ▸ id) forth back h _ rfl
  · intro h
    exact carry (rel := fun y x => rel x y) (fun _ _ same => same ▸ id)
      (fun _ _ r v mem => back _ _ r v mem) (fun _ _ r u mem => forth _ _ r u mem) h _ rfl

/-- Inspect one bounded region. A maximal path only needs to be followed
up to its first goal; closure is tested on those edges. -/
def inspect (g : X → Finset X) (hit : X → Bool) (region : Finset X) (s : region) : Result X :=
  let next := cut g hit
  if ∀ x ∈ region, next x ⊆ region then
    let localNext := restrict next region
    let ok := fun x : region => hit x.val
    if s ∈ FiniteMustQuery.winning localNext (region.attach.filter fun x => ok x = true) then .yes else
      .no ((terminals localNext ok s).image Subtype.val) ((cycles localNext ok s).image Subtype.val)
  else .pending

/-- The restricted graph as rows. Producing the outgoing edges of a
state may itself involve a search. Record each row before iterating the
winning-region calculation. -/
def rows (g : X → Finset X) (region : Finset X) : Finset (region × Finset region) :=
  region.attach.image fun x => (x,restrict g region x)

def row (table : Finset (X × Finset X)) (x : X) : Finset X :=
  table.biUnion fun entry => if entry.1 = x then entry.2 else ∅

theorem row_rows (g : X → Finset X) (region : Finset X) :
    row (rows g region) = restrict g region := by
  funext x
  ext y
  rw [row,Finset.mem_biUnion]
  constructor
  · rintro ⟨entry,stored,edge⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp stored
    change y ∈ (if z = x then restrict g region z else ∅) at edge
    split at edge
    · next eq => rwa [eq] at edge
    · exact (Finset.notMem_empty _ edge).elim
  · intro edge
    refine ⟨(x,restrict g region x),Finset.mem_image.mpr ⟨x,Finset.mem_attach _ x,rfl⟩,?_⟩
    simpa only [↓reduceIte] using edge

/-- Decide universal reachability when no counterexample is requested.
The closure test still precedes restriction, so a missing edge outside
the region cannot be mistaken for a dead end. -/
def inspectVerdict (g : X → Finset X) (hit : X → Bool) (region : Finset X) (s : region) :
    Mettapedia.GSLT.PrefixVerdicts.Verdict :=
  let next := cut g hit
  if ∀ x ∈ region, next x ⊆ region then
    let table := rows next region
    if s ∈ FiniteMustQuery.winning (row table) (region.attach.filter fun x => hit x.val) then
      .yes
    else .no
  else .pending

theorem inspectVerdict_eq (g : X → Finset X) (hit : X → Bool) (region : Finset X) (s : region) :
    inspectVerdict g hit region s = (inspect g hit region s).verdict := by
  simp only [inspectVerdict,inspect,row_rows]
  split
  · split <;> rfl
  · rfl

theorem inspect_pending (g : X → Finset X) (hit : X → Bool) (region : Finset X) (s : region) :
    inspect g hit region s = .pending ↔ ¬∀ x ∈ region, cut g hit x ⊆ region := by
  simp only [inspect]
  split <;> simp_all only [not_false_eq_true]
  split <;> simp

private theorem bounded_iff (g : X → Finset X) (hit : X → Bool) (region : Finset X)
    (s : region) (closed : ∀ x ∈ region, cut g hit x ⊆ region) :
    s ∈ FiniteMustQuery.winning (restrict (cut g hit) region) (region.attach.filter fun x => hit x.val) ↔
      Inevitable (fun x y => y ∈ g x) (fun x => hit x = true) s.val := by
  rw [FiniteMustQuery.winning_iff]
  simp only [Finset.mem_filter,Finset.mem_attach,true_and]
  rw [restricted_iff closed]
  have edges : (fun x y => y ∈ cut g hit x) = before (fun x y => y ∈ g x) (fun x => hit x = true) :=
    funext fun _ => funext fun _ => propext mem_cut
  rw [edges,cut_iff]

theorem inspect_exact (g : X → Finset X) (hit : X → Bool) (region : Finset X) (s : region)
    (closed : ∀ x ∈ region, cut g hit x ⊆ region) :
    inspect g hit region s = .yes ↔ Inevitable (fun x y => y ∈ g x) (fun x => hit x = true) s.val := by
  simp only [inspect,ite_eq_left closed]
  rw [← bounded_iff g hit region s closed]
  split <;> simp_all

theorem inspect_witnesses {g : X → Finset X} {hit : X → Bool} {region : Finset X} {s : region}
    {dead loops} (result : inspect g hit region s = .no dead loops) :
    dead.Nonempty ∨ loops.Nonempty := by
  simp only [inspect] at result
  split at result <;> try contradiction
  split at result <;> try contradiction
  rename_i loss
  cases result
  simp only [Finset.image_nonempty]
  apply (failure_iff ..).mpr
  intro wins
  apply loss
  apply (FiniteMustQuery.winning_iff ..).mpr
  simpa only [Finset.mem_filter,Finset.mem_attach,true_and] using wins

/-- Every named failing state or pivot in the result has its paths in the
original graph. Closure is needed to certify that a terminal has no outgoing
edge to a state outside the explored region. -/
theorem explains {g : X → Finset X} {hit : X → Bool} {region : Finset X} {s : region}
    {dead loops} (result : inspect g hit region s = .no dead loops) :
    let edge := before (fun a b => b ∈ g a) (fun a => hit a = true)
    (∀ z ∈ dead, ReflTransGen edge s.val z ∧ hit z = false ∧ g z = ∅) ∧
    (∀ p ∈ loops, ReflTransGen edge s.val p ∧ ∃ r, edge p r ∧ ReflTransGen edge r p) := by
  let row := restrict (cut g hit) region
  let observed := fun x : region => hit x.val
  let small := before (fun a b => b ∈ row a) (fun a => observed a = true)
  let edge := before (fun a b => b ∈ g a) (fun a => hit a = true)
  have project {x y : region} (e : small x y) : edge x.val y.val := mem_cut.mp (mem_restrict.mp e.2)
  have path {x y : region} (h : ReflTransGen small x y) : ReflTransGen edge x.val y.val := by
    induction h with
    | refl => exact .refl
    | tail _ moved ih => exact ih.tail (project moved)
  simp only [inspect] at result
  split at result <;> try contradiction
  rename_i closed
  split at result <;> try contradiction
  cases result
  constructor
  · intro z member
    obtain ⟨x,seen,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨stem,miss,empty⟩ := (terminal_iff row observed s x).mp seen
    refine ⟨path stem,miss,Finset.not_nonempty_iff_eq_empty.mp ?_⟩
    rintro ⟨y,actual⟩
    have unseen : ¬hit x.val = true := by simpa [observed] using miss
    have move := mem_cut.mpr (And.intro unseen actual)
    let neighbor : region := ⟨y,closed x x.property move⟩
    have mem : neighbor ∈ row x := mem_restrict.mpr move
    rw [empty] at mem
    exact Finset.notMem_empty neighbor mem
  · intro p member
    obtain ⟨x,seen,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨stem,r,first,back⟩ := (cycle_iff row observed s x).mp seen
    exact ⟨path stem,r.val,project first,path back⟩

def explore (g : X → Finset X) (hit : X → Bool) (rounds : Nat) (s : X) : Result X :=
  let region := saturate (cut g hit) rounds {s}
  inspect g hit region ⟨s,Mettapedia.Logic.Relation.subset_saturate rounds _ (Finset.mem_singleton_self s)⟩

private theorem explored_closed {g : X → Finset X} {hit : X → Bool} {s : X} (bound : Finset X)
    (initial : s ∈ bound) (closed : ∀ x ∈ bound, cut g hit x ⊆ bound) (n : Nat)
    (enough : bound.card ≤ n+1) :
    let r := saturate (cut g hit) n {s}
    ∀ x ∈ r, cut g hit x ⊆ r := by
  let r := saturate (cut g hit) n {s}
  have fixed : saturateStep (cut g hit) r = r :=
    Mettapedia.Logic.Relation.saturateStep_saturate_of_carrier _ bound closed _ _
      (Finset.singleton_subset_iff.mpr initial) (by simpa using enough)
  dsimp only
  intro x hx y hy
  change y ∈ r
  rw [← fixed]
  exact Mettapedia.Logic.Relation.mem_saturateStep.mpr (.inr ⟨x,hx,hy⟩)

theorem finite_exact {g : X → Finset X} {hit : X → Bool} {s : X} (bound : Finset X)
    (initial : s ∈ bound) (closed : ∀ x ∈ bound, cut g hit x ⊆ bound) (n : Nat)
    (enough : bound.card ≤ n+1) :
    explore g hit n s = .yes ↔ Inevitable (fun x y => y ∈ g x) (fun x => hit x = true) s :=
  inspect_exact _ _ _ _ (explored_closed bound initial closed n enough)

theorem finite_decides {g : X → Finset X} {hit : X → Bool} {s : X} (bound : Finset X)
    (initial : s ∈ bound) (closed : ∀ x ∈ bound, cut g hit x ⊆ bound) (n : Nat)
    (enough : bound.card ≤ n+1) : explore g hit n s ≠ .pending :=
  fun pending => (inspect_pending ..).mp pending (explored_closed bound initial closed n enough)

theorem decided {g : X → Finset X} {hit : X → Bool} {s : X} (n : Nat)
    (complete : explore g hit n s ≠ .pending) :
    explore g hit n s = .yes ↔ Inevitable (fun x y => y ∈ g x) (fun x => hit x = true) s := by
  classical
  apply inspect_exact
  exact not_not.mp (mt (inspect_pending ..).mpr complete)

section Machine
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Machines.Refocusing (Configuration)
open Mettapedia.GSLT.Distinction (OccurrenceSimulation)
open FairOccurrenceEnumeration (prefixAnswers batch layer)

variable (m : Machine) (env : RelationEnv) (accept : Report → Bool)

private theorem load_one (t : Pattern) :
    ∃ q, m.load env t = [q] ∧ FrameView.Represents m env t q := by
  have roots : List.Forall₂ (FrameView.Represents m env) [t] (m.load env t) :=
    (m.strategy env).frontiers _ (m.spec.declaration.unique m.admitted.strategy.wellFormed ()) 0 t
  obtain ⟨q,qs,h,tail,eq⟩ := List.forall₂_cons_left_iff.mp roots
  obtain rfl := List.forall₂_nil_left_iff.mp tail
  exact ⟨q,eq,h⟩

private theorem published {t : Pattern} {q : FrameView.State m} (h : FrameView.Represents m env t q) :
    m.readResult env q = sourceReport env m.language m.spec t := by
  have same := FrameView.publications h 1
  cases a : m.readResult env q <;> cases b : sourceReport env m.language m.spec t <;>
    simp_all [prefixAnswers,batch,layer,List.range_succ]

/-- Execute the generated macro-step machine and index its results by readback. -/
def successors (t : Pattern) : Finset Pattern :=
  List.toFinset (α := Pattern) (((m.load env t).flatMap (m.settled env).step).map Configuration.readback)

/-- A missing publication does not satisfy the report predicate. -/
def observes (t : Pattern) : Bool := ((m.load env t).filterMap (m.readResult env)).any accept

theorem successors_eq (t : Pattern) : successors m env t = (sourceNext env m.language m.spec t).toFinset := by
  obtain ⟨q,roots,h⟩ := load_one m env t
  simp only [successors,roots,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact congrArg (fun l : List Pattern => l.toFinset) (FrameView.next h)

theorem observes_eq (t : Pattern) : observes m env accept t =
    (sourceReport env m.language m.spec t).any accept := by
  obtain ⟨q,roots,h⟩ := load_one m env t
  simp only [observes,roots,published m env h,List.filterMap_cons,List.filterMap_nil]
  cases sourceReport env m.language m.spec t <;> simp

def query (rounds : Nat) (t : Pattern) : Result Pattern :=
  explore (successors m env) (observes m env accept) rounds t

/-- Universal quantification over individual maximal paths of the settled
machine. The target may be a value, a fault or any declared report predicate. -/
def EveryRun (t : Pattern) : Prop :=
  ∀ q ∈ m.load env t, Inevitable (fun a b => b ∈ (m.settled env).step a)
    (fun s => (m.readResult env s).any accept = true) q

private theorem matched_steps {x : Pattern} {y : FrameView.State m}
    (linked : FrameView.Represents m env x y) :
    (∀ u ∈ successors m env x, ∃ v ∈ (m.settled env).step y, FrameView.Represents m env u v) ∧
    (∀ v ∈ (m.settled env).step y, ∃ u ∈ successors m env x, FrameView.Represents m env u v) := by
  have sim := OccurrenceSimulation.ofOrdered ((m.strategy env).orderedSimulation
    (m.spec.declaration.credits m.admitted.strategy.wellFormed) (m.spec.declaration.unique m.admitted.strategy.wellFormed ()))
  have keyEdge (x y : Pattern) : y ∈ successors m env x ↔ y ∈ (m.listing env).step x := by
    simp only [successors_eq,listing_eq,List.mem_toFinset]
    rfl
  constructor
  · intro u edge
    obtain ⟨v,hv,r⟩ := Multiset.exists_mem_of_rel_of_mem (sim.step linked) (Multiset.mem_coe.mpr ((keyEdge ..).mp edge))
    exact ⟨v,Multiset.mem_coe.mp hv,r⟩
  · intro v edge
    obtain ⟨u,hu,r⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr (sim.step linked)) (Multiset.mem_coe.mpr edge)
    exact ⟨u,(keyEdge ..).mpr (Multiset.mem_coe.mp hu),r⟩

/-- An entire infinite path of readback keys, including the periodic repetition
of a reported cycle, lifts to a *single* legal path of actual machine states. -/
theorem stream_lifts (w : Nat → Pattern) (legal : ∀ n, w (n+1) ∈ successors m env (w n)) :
    ∃ qs : Nat → FrameView.State m, qs 0 ∈ m.load env (w 0) ∧
      (∀ n, qs (n+1) ∈ (m.settled env).step (qs n)) ∧
      ∀ n, FrameView.Represents m env (w n) (qs n) ∧
        m.readResult env (qs n) = sourceReport env m.language m.spec (w n) := by
  classical
  obtain ⟨first,eq,related⟩ := load_one m env (w 0)
  let fiber := fun n => {q // FrameView.Represents m env (w n) q}
  have next (n) (q : fiber n) : ∃ v : fiber (n+1), v.val ∈ (m.settled env).step q.val := by
    obtain ⟨v,step,link⟩ := (matched_steps m env q.property).1 _ (legal n)
    exact ⟨⟨v,link⟩,step⟩
  let qs (n : Nat) : fiber n := Nat.rec (motive := fiber) ⟨first,related⟩
    (fun i q => Classical.choose (next i q)) n
  exact ⟨fun n => (qs n).val,by rw [eq]; exact List.mem_singleton_self first,
    fun n => Classical.choose_spec (next n (qs n)),
    fun n => ⟨(qs n).property,published m env (qs n).property⟩⟩

theorem everyRun_iff (t : Pattern) : EveryRun m env accept t ↔
    Inevitable (fun a b => b ∈ successors m env a) (fun s => observes m env accept s = true) t := by
  let rel : Pattern → FrameView.State m → Prop := FrameView.Represents m env
  have agrees (x : Pattern) (y : FrameView.State m) (r : rel x y) : observes m env accept x = (m.readResult env y).any accept := by
    exact (observes_eq m env accept x).trans ((congrArg (Option.any accept) (published m env r)).symm)
  obtain ⟨q,root,r⟩ := load_one m env t
  simp only [EveryRun,root,List.mem_singleton,forall_eq]
  constructor
  · intro win
    exact carry (rel := fun y x => rel x y) (fun x y linked => (agrees y x linked).symm ▸ id)
      (fun _ _ h => (matched_steps m env h).2) (fun _ _ h => (matched_steps m env h).1) win _ r
  · intro win
    exact carry (rel := rel) (fun x y linked => (agrees x y linked) ▸ id)
      (fun _ _ h => (matched_steps m env h).1) (fun _ _ h => (matched_steps m env h).2) win _ r

/-- The same universal property in the independent authored contextual rewrite
semantics. The source relation quantifies reference moves over evaluation
contexts; it never refers to the worklist or the machine. -/
theorem source_iff (t : Pattern) : EveryRun m env accept t ↔
    Inevitable (SourceStep env m.language m.spec)
      (fun x => (sourceReport env m.language m.spec x).any accept = true) t := by
  have edges : (fun a b => b ∈ successors m env a) = SourceStep env m.language m.spec := by
    funext a b
    apply propext
    rw [successors_eq,List.mem_toFinset,← listing_eq m env a]
    exact machine_source_step m env a b
  rw [everyRun_iff,edges,funext (observes_eq m env accept)]

/-- A finite closed bound gives an explicit sufficient budget. The term space
and the type of actual machine configurations can both be infinite. -/
theorem query_exact (t : Pattern) (bound : Finset Pattern) (initial : t ∈ bound)
    (closed : ∀ x ∈ bound, cut (successors m env) (observes m env accept) x ⊆ bound)
    (rounds : Nat) (enough : bound.card ≤ rounds+1) :
    query m env accept rounds t = .yes ↔ EveryRun m env accept t := by
  rw [everyRun_iff]
  exact finite_exact bound initial closed rounds enough

theorem query_decided (t : Pattern) (rounds : Nat) (complete : query m env accept rounds t ≠ .pending) :
    query m env accept rounds t = .yes ↔ EveryRun m env accept t :=
  (decided rounds complete).trans (everyRun_iff m env accept t).symm

/-- Each exclusion of universal success comes with at least one failing
terminal or cycle pivot, with paths in the actual settled readback graph. -/
theorem query_counterexamples {t : Pattern} {rounds : Nat} {dead loops : Finset Pattern}
    (result : query m env accept rounds t = .no dead loops) :
    let g := successors m env
    let hit := observes m env accept
    let edge := before (fun a b => b ∈ g a) (fun a => hit a = true)
    (dead.Nonempty ∨ loops.Nonempty) ∧
    (∀ z ∈ dead, ReflTransGen edge t z ∧ hit z = false ∧ g z = ∅) ∧
    (∀ p ∈ loops, ReflTransGen edge t p ∧ ∃ r, edge p r ∧ ReflTransGen edge r p) :=
  ⟨inspect_witnesses result,explains result⟩

end Machine

end Mettapedia.GSLT.Control.AuthoredEvaluation.Must
