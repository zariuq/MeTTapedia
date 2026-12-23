module

public import Mettapedia.GSLT.Compilation.Correctness.Families.FamilyScope

/-!
# Sampling a definition when it is used

A family can define an indexed supply before a question that never
consults it, or refers to it only in an unchosen branch of a selection.
Look up definitions in their lexical scope and leave later choices
open. For the fixed parts of a question, withhold the index altogether.

Two preservation results connect the readers. The complete simultaneous
reading is kept whenever it succeeds. A result obtained without using
the index is the same at every index.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Value
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open FamilySyntax (Value Row)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

namespace Values

/-- All previously available results keep their values. -/
def Preserves {α : Type} (x y : Decode α) := ∀ a, x = .ok a → y = .ok a

namespace Preserves

variable {α β : Type}

theorem same (x : Decode α) : Preserves x x := fun _ h => h

theorem bind {x y : Decode α} {f g : α → Decode β} (first : Preserves x y)
    (then_ : ∀ a, Preserves (f a) (g a)) : Preserves (x >>= f) (y >>= g) := by
  intro b ok
  obtain ⟨a,seen,done⟩ := bind_ok ok
  rw [first a seen]
  exact then_ a b done

theorem items {f g : α → Decode β} (xs : List α)
    (each : ∀ x ∈ xs, Preserves (f x) (g x)) : Preserves (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact same _
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact (each _ List.mem_cons_self).bind fun _ =>
      (ih fun _ mem => each _ (List.mem_cons_of_mem _ mem)).bind fun _ => same _

theorem steps {f g : Nat → Atom → Decode Atom} (each : ∀ i a, Preserves (f i a) (g i a))
    (initial : Atom) (n : Nat) : Preserves (iterate f initial n) (iterate g initial n) := by
  induction n with
  | zero => exact same _
  | succ n ih => exact ih.bind (each n)

end Preserves

variable {E F : Type} [Values E] [Values F] {i j : Nat}

structure Extension (i : Nat) (env : E) (j : Nat) (dest : F) : Prop where
  names : ∀ n, Preserves (read env n) (read dest n)
  rank : indexed env → indexed dest ∧ i = j
  phase : checking (E := E) = checking (E := F)

theorem Extension.push_both {e : E} {d : F} (h : Extension i e j d) (x : String) (v : Atom) :
    Extension i (push e x v) j (push d x v) where
  names n := by
    rw [read_push,read_push]
    split
    · exact Preserves.same _
    · exact h.names n
  rank := by rw [index_push,index_push]; exact h.rank
  phase := h.phase

theorem extension (file : String) : (v : Value) → {i j : Nat} → {e : E} → {d : F} →
    Extension i e j d → Preserves (evaluate file i e v) (evaluate file j d v)
  | .ref n,_,_,_,_,same => by simp only [evaluate]; exact same.names n
  | .text _,_,_,_,_,_ | .nat _,_,_,_,_,_ | .port _,_,_,_,_,_ | .step,_,_,_,_,_
  | .path,_,_,_,_,_ | .equal,_,_,_,_,_ => by simp only [evaluate]; exact Preserves.same _
  | .abs n v,_,_,_,_,same => by
    rw [evaluate,evaluate]
    exact (extension file v (same.push_both n (.symbol n))).bind fun _ => Preserves.same _
  | .each n v,i,j,e,d,same => by
    rw [evaluate,evaluate]
    rw [same.phase]
    split
    · exact Preserves.same _
    cases active : indexed e with
    | false => intro a h; contradiction
    | true =>
      obtain ⟨ready,rfl⟩ := same.rank active
      rw [ready]
      exact (extension file v (same.push_both n (number i))).bind fun _ => Preserves.same _
  | .tuple xs,_,_,_,_,same | .term _ xs,_,_,_,_,same => by
    rw [evaluate,evaluate]
    exact (Preserves.items xs fun x mem => extension file x same).bind fun _ => Preserves.same _
  | .node tag xs,i,j,e,d,same => by
    have each (x) (mem : x ∈ xs) :
        Preserves (evaluate file i e x) (evaluate file j d x) := extension file x same
    have under k acc body (mem : Value.abs k (.abs acc body) ∈ xs) (m : Nat) (state : Atom) :
        Preserves (evaluate file i (push (push e k (number m)) acc state) body)
          (evaluate file j (push (push d k (number m)) acc state) body) :=
      extension file body ((same.push_both k (number m)).push_both acc state)
    rw [evaluate.eq_def,evaluate.eq_def file j]
    split
    all_goals try contradiction
    · rename_i count a b eq
      cases eq
      apply (each count (by simp)).bind
      intro c
      apply (Preserves.same (SourceOperands.natural c)).bind
      intro m
      split
      · exact each a (by simp)
      · exact each b (by simp)
    · rename_i count base k acc body eq
      cases eq
      exact (each count (by simp)).bind fun c =>
        (Preserves.same (SourceOperands.natural c)).bind fun m =>
          (each base (by simp)).bind fun initial =>
            Preserves.steps (under k acc body (by simp)) initial m
    · rename_i tag' xs' _ _ eq
      cases eq
      exact (Preserves.items xs each).bind fun _ => Preserves.same _
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals
    have := List.sizeOf_lt_of_mem mem
    try simp only [Value.abs.sizeOf_spec] at this
    omega

#print axioms extension
end Values

/-- A definition is a closure over the earlier names. An unavailable
sample has no effect until evaluation actually asks for that name. -/
structure Deferred where
  active : Bool
  get : String → Decode Atom

instance delayed : Values Deferred where
  read e := e.get
  push e n a := {e with get := fun m => if m == n then .ok a else e.get m}
  indexed e := e.active
  read_push _ _ _ _ := rfl
  index_push _ _ _ := rfl

def definitions (file : String) (i : Nat) (active : Bool) : List Row → Deferred
  | [] => ⟨active,constantName⟩
  | .define n v :: before =>
    let env := definitions file i active before
    { active := active
      get := fun m => if m == n then evaluate file i env v else env.get m }
  | .ask .. :: before => definitions file i active before

theorem available (file : String) (i : Nat) (active : Bool) (rows : List Row) :
    Values.indexed (definitions file i active rows) = active := by
  induction rows with
  | nil => rfl
  | cons row _ ih => cases row <;> first | rfl | exact ih

theorem at_definition (file : String) (i : Nat) (active : Bool)
    (x : String) (v : Value) (rows : List Row) (y : String) :
    let env := definitions file i active rows
    Values.read (definitions file i active (.define x v :: rows)) y =
      if y == x then evaluate file i env v else Values.read env y := rfl

theorem more_names (file : String) (i : Nat) (rows : List Row) :
    Values.Extension 0 (definitions file 0 false rows) i (definitions file i true rows) := by
  induction rows with
  | nil => exact ⟨fun _ => .same _,fun h => by contradiction,rfl⟩
  | cons row rest ih =>
    cases row with
    | ask => exact ih
    | define x v =>
      refine ⟨fun n => ?_,fun h => by rw [available] at h; contradiction,rfl⟩
      rw [at_definition,at_definition]
      split
      · exact Values.extension file v ih
      · exact ih.names n

theorem read_names {file : String} {i : Nat} {rows : List Row} {env : Scope}
    (seen : scope file i rows = .ok env) :
    Values.Extension i env i (definitions file i true rows) := by
  induction rows generalizing env with
  | nil =>
    cases Except.ok.inj seen
    exact ⟨fun _ => .same _,fun _ => ⟨rfl,rfl⟩,rfl⟩
  | cons row rest ih =>
    cases row with
    | ask => exact ih seen
    | define x v =>
      obtain ⟨prior,a,read,done,rfl⟩ := scope_define seen
      have agree := ih read
      refine ⟨fun n => ?_,fun _ => ⟨rfl,rfl⟩,rfl⟩
      change Values.Preserves (Values.read (Values.push prior x a) n) _
      rw [Values.read_push,at_definition]
      split
      · rw [Values.extension file v agree a done]
        exact .same _
      · exact agree.names n

namespace Closure

def sample (c : Closure) (file : String) (i : Nat) :=
  evaluate file i (definitions file i true c.before) c.value

def constant (c : Closure) (file : String) :=
  evaluate file 0 (definitions file 0 false c.before) c.value

theorem sample_of_read {c : Closure} {file : String} {i : Nat} {a : Atom}
    (ok : c.read file i = .ok a) : c.sample file i = .ok a := by
  obtain ⟨_,env,value⟩ := bind_ok ok
  exact Values.extension file c.value (read_names env) a value

theorem sample_of_constant {c : Closure} {file : String} {a : Atom}
    (ok : c.constant file = .ok a) (i : Nat) : c.sample file i = .ok a :=
  Values.extension file c.value (more_names file i c.before) a ok

def ready (c : Closure) (file : String) : Bool := (c.constant file).isOk

theorem constant_index {c : Closure} {file : String} (ok : c.ready file) (i j : Nat) :
    c.sample file i = c.sample file j := by
  unfold ready at ok
  cases h : c.constant file with
  | error => rw [h] at ok; contradiction
  | ok a => exact (sample_of_constant h i).trans (sample_of_constant h j).symm

#print axioms sample_of_read
#print axioms sample_of_constant
#print axioms constant_index

end Closure

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
