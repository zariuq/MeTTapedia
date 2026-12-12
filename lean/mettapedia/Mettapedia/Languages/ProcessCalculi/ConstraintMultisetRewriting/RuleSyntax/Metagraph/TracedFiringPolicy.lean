module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StrategyReadFootprint

/-! # A strategy decision as an adaptive read of the original store
Configuration reads determine the replacement map. A port test consumes
only the parent fields it actually inspects. At a permitted target a
separate readiness query may read live declarations or a saved
continuation. No operation here runs the guest body. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TracedFiringPolicy
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
open Mettapedia.Machines.ReadOnlyQuery hiding Program
open Mettapedia.Machines.ReadOnlyQueryExpansion (substitute substitute_observation)
open Publication RulePositions StrategyReads
variable {O C A : Type} [DecidableEq O]

abbrev Local (A : Type) := Mettapedia.Machines.ReadOnlyQuery.Program (Path × Field) (Option Datum) A

structure Strategy (O C : Type) where
  config : Q O C
  descend : C → BinString → Nat → Nat → Local Bool
  contracts : C → Address O → Tree → Q O Bool

def fetch (k : Key O) : Q O (Option Datum) := .read k .pure
def full (a : Address O) : Q O (Option Tree) :=
  .read (a,.value) (fun d => .pure (match d with | some (.value t) => some t | _ => none))

def localStore (t : Tree) (k : Path × Field) := observe k.2 (part? t k.1)

def mode (p : Strategy O C) (c : C) : Policy := fun tag xs i =>
  (run (localStore (.node tag xs)) (p.descend c tag xs.length i)).answer

def relocate (base : Address O) (query : Local A) : Q O A :=
  substitute (fun (path,field) => fetch ((base.1,base.2++path),field)) query

theorem relocate_exact (s : Store O) (base : Address O) (t : Tree) (found : s.read base = some t)
    (query : Local A) : (run (store s) (relocate base query)).answer = (run (localStore t) query).answer := by
  have values : (fun (k : Path × Field) => (run (store s) (fetch ((base.1,base.2++k.1),k.2))).answer) = localStore t := by
    funext k
    change observe k.2 (s.read (base.1,base.2++k.1)) = observe k.2 (part? t k.1)
    rw [local_read found]
  unfold relocate
  rw [substitute_observation]
  dsimp only
  rw [← values]

theorem full_answer (s : Store O) (a : Address O) : (run (store s) (full a)).answer = s.read a := by
  cases h : s.read a <;> simp [full,run,store,observe,h]

def walk (p : Strategy O C) (c : C) (base : Address O) : Path → Q O (Option Tree)
  | [] => full base
  | i::ps => .read (base,.shape) (fun d => match d with
    | some (.shape (.node tag arity)) => if i < arity then
        Mettapedia.Machines.ReadOnlyQuery.bind (relocate base (p.descend c tag arity i)) (fun allowed =>
          if allowed then walk p c (base.1,base.2++[i]) ps else .pure none)
      else .pure none
    | _ => .pure none)

theorem walk_exact (s : Store O) (p : Strategy O C) (c : C) (base : Address O) (path : Path) :
    (run (store s) (walk p c base path)).answer =
      (s.read base).bind (fun t => probe (mode p c) t path) := by
  induction path generalizing base with
  | nil => simpa [walk,probe] using full_answer s base
  | cons i ps ih =>
    cases h : s.read base with
    | none => simp [walk,run,store,observe,h]
    | some term =>
      cases term with
      | leaf data => simp [walk,run,store,observe,h,shape,probe]
      | node tag xs =>
        by_cases index : i < xs.length
        · have local_ := relocate_exact s base _ h (p.descend c tag xs.length i)
          change (run (store s) (relocate base (p.descend c tag xs.length i))).answer = mode p c tag xs i at local_
          have child := local_read h [i]
          cases gate : mode p c tag xs i <;>
            simp [walk,run,store,observe,h,shape,probe,index,run_bind,local_,gate,ih,child,part?]
        · cases gate : mode p c tag xs i <;> simp [walk,run,store,observe,h,shape,probe,index,gate]

def program (p : Strategy O C) (dst : Address O) : Q O (C × Option Tree) :=
  Mettapedia.Machines.ReadOnlyQuery.bind p.config fun c =>
    Mettapedia.Machines.ReadOnlyQuery.bind (walk p c (dst.1,[]) dst.2) fun target => match target with
      | none => .pure (c,none)
      | some t => map (fun ready => (c,if ready then some t else none)) (p.contracts c dst t)

def decision (p : Strategy O C) (s : Store O) (dst : Address O) := run (store s) (program p dst)
def configuration (p : Strategy O C) (s : Store O) := (run (store s) p.config).answer
def placement (p : Strategy O C) (s : Store O) := mode p (configuration p s)

theorem decision_exact (p : Strategy O C) (s : Store O) (dst : Address O) :
    let c := configuration p s
    (decision p s dst).answer = (c, if dst.1 ∈ s.live then
      (probe (mode p c) (s.label dst.1) dst.2).filter (fun t => (run (store s) (p.contracts c dst t)).answer)
      else none) := by
  intro c
  simp only [decision,program,run_bind,walk_exact,Store.read,part?]
  change (run _ (match (if dst.1 ∈ s.live then some (s.label dst.1) else none).bind
    (fun t => probe (mode p c) t dst.2) with
    | none => .pure (c,none)
    | some t => map (fun ready => (c,if ready then some t else none)) (p.contracts c dst t))).answer = _
  by_cases live : dst.1 ∈ s.live
  · cases h : probe (mode p c) (s.label dst.1) dst.2 <;> simp [live,h,run,run_map,Option.filter]
  · simp [live,run]

theorem survives {s t : Store O} {can ws} (batch : Batch can s ws t) (p : Strategy O C) (dst : Address O)
    (clean : unaffected (decision p s dst).reads ws = true) :
    decision p t dst = decision p s dst ∧ placement p t = placement p s := by
  have equal := query_stable batch (program p dst) clean
  have cfg := congrArg (fun o => o.answer.1) equal
  change (decision p t dst).answer.1 = (decision p s dst).answer.1 at cfg
  simp only [decision_exact] at cfg
  exact ⟨equal,congrArg (mode p) cfg⟩

/-- A further read-only condition on contraction. It is consulted
only after ordinary readiness, and is recorded in the same trace. -/
def requiring (p : Strategy O C) (check : Q O Bool) : Strategy O C where
  config := p.config
  descend := p.descend
  contracts := fun c a t => Mettapedia.Machines.ReadOnlyQuery.bind (p.contracts c a t) fun ready =>
    if ready then check else .pure false

theorem required_at_decision (p : Strategy O C) (check : Q O Bool)
    (s : Store O) (dst : Address O) (ready : (decision (requiring p check) s dst).answer.2.isSome) :
    (run (store s) check).answer = true := by
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp ready
  rw [decision_exact] at hit
  dsimp only at hit
  split at hit
  · have yes := (Option.filter_eq_some_iff.mp hit).2
    change (run (store s) (Mettapedia.Machines.ReadOnlyQuery.bind _ _)).answer = true at yes
    rw [run_bind] at yes
    dsimp only at yes
    split at yes
    · exact yes
    · cases yes
  · cases hit

/-- Readiness decides whether to contract a value, not what value
the selected address denotes. -/
theorem value_at_decision (p : Strategy O C) (s : Store O) (dst : Address O) {v : Tree}
    (ready : (decision p s dst).answer.2 = some v) : s.read dst = some v := by
  rw [decision_exact] at ready
  dsimp only at ready
  split at ready
  · rename_i live
    have reached := (Option.filter_eq_some_iff.mp ready).1
    simpa only [Store.read,ite_eq_left live] using
      probe_value (mode p (configuration p s)) (s.label dst.1) dst.2 reached
  · cases ready

def values : List (Address O) → Q O (List (Option Tree))
  | [] => .pure []
  | a::as => Mettapedia.Machines.ReadOnlyQuery.bind (full a) (fun v => map (v::·) (values as))

theorem values_exact (s : Store O) (as : List (Address O)) :
    (run (store s) (values as)).answer = as.map s.read := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [values,run_bind,full_answer,run_map,ih,List.map_cons]

/-- Every existing live strategy can use the coarse parent-value read.
This instance does not assume its sibling-dependent policy is a static map. -/
def ofLive (p : LiveFiringPolicy.Strategy O) : Strategy O (List (Option Tree)) where
  config := values p.consult
  descend := fun ds tag _ i => .read ([],.value) fun d => .pure (match d with
    | some (.value (.node _ xs)) => p.descend ds tag xs i | _ => false)
  contracts := fun ds _ t => .pure (p.contracts ds t)

theorem ofLive_mode (p : LiveFiringPolicy.Strategy O) (s : Store O) :
    placement (ofLive p) s = LiveFiringPolicy.mode p s := by
  funext tag xs i
  simp [placement,configuration,ofLive,values_exact,mode,localStore,observe,part?,run,
    LiveFiringPolicy.mode,LiveFiringPolicy.inputs]

theorem ofLive_result (p : LiveFiringPolicy.Strategy O) (s : Store O) (dst : Address O) :
    (decision (ofLive p) s dst).answer.2 = LiveFiringPolicy.readyValue? p s dst := by
  have placement_ := ofLive_mode p s
  change mode (ofLive p) (configuration (ofLive p) s) = _ at placement_
  rw [decision_exact]
  dsimp only
  rw [placement_]
  simp [LiveFiringPolicy.readyValue?,LiveFiringPolicy.mode,LiveFiringPolicy.inputs,
    ofLive,configuration,values_exact,run]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TracedFiringPolicy

