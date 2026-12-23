module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.FamilyEquality
public import Mettapedia.GSLT.Compilation.Correctness.Families.Declarations

/-!
# The scope of a family expression

A request and the generators it uses can have different sets of
dependencies. Closing over every earlier definition makes them
wait for one another at the same index. Keep just the definitions
on which each expression depends, in their original lexical order.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Value
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open FamilySyntax (Value Row Declaration)
open LbnfDecode (Decode)
open SortReadback (bind_ok)
open Mettapedia.Data.List (mapM_success_forall₂)

abbrev Scope := List (String × Atom)

theorem mapM_congr {A B : Type} {f g : A → Decode B} {xs : List A}
    (same : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,same x (List.mem_cons_self ..),
      ih fun y mem => same y (List.mem_cons_of_mem _ mem)]

def Input.Agrees (i j : Nat) (env env' : Scope) : Input → Prop
  | .index => i = j
  | .name n => env.lookup n = env'.lookup n

private theorem child {P : Input → Prop} {xs : List Value}
    (ok : ∀ a ∈ xs.attach.flatMap (fun x => inputs x.val), P a)
    {x : Value} (mem : x ∈ xs) : ∀ a ∈ inputs x, P a :=
  fun a h => ok a (List.mem_flatMap.mpr ⟨⟨x,mem⟩,List.mem_attach _ _,h⟩)

private theorem bind_agree {env env' : Scope} {i j : Nat} {xs : List Input} {x : String}
    (ok : ∀ a ∈ outside x xs, Input.Agrees i j env env' a) (v : Atom) :
    ∀ a ∈ xs, Input.Agrees i j ((x,v)::env) ((x,v)::env') a := by
  intro a mem
  by_cases eq : a = .name x
  · subst a
    simp [Input.Agrees]
  have same := ok a (List.mem_filter.mpr ⟨mem,bne_iff_ne.mpr eq⟩)
  cases a with
  | index => exact same
  | name n =>
    have ne : n ≠ x := fun h => eq (congrArg _ h)
    simpa only [Input.Agrees,List.lookup_cons,beq_false_of_ne ne,↓reduceIte] using same

/-- Only references free in the expression can affect its evaluation. -/
theorem evaluate_inputs {file : String} {i j : Nat} :
    (v : Value) → {env env' : Scope} →
    (∀ a ∈ inputs v, Input.Agrees i j env env' a) →
    evaluate file i env v = evaluate file j env' v
  | .ref n,_,_,ok => by
    have same := ok (.name n) (by simp [inputs])
    simp only [evaluate,Input.Agrees,Values.read_list] at same ⊢
    rw [same]
  | .text _,_,_,_ | .nat _,_,_,_ | .port _,_,_,_ | .step,_,_,_
  | .path,_,_,_ | .equal,_,_,_ => by simp only [evaluate]
  | .tuple xs,_,_,ok => by
    rw [inputs] at ok
    simp only [evaluate]
    rw [mapM_congr fun x mem => evaluate_inputs x (child ok mem)]
  | .term n xs,_,_,ok => by
    rw [inputs] at ok
    simp only [evaluate]
    rw [mapM_congr fun x mem => evaluate_inputs x (child ok mem)]
  | .abs n body,_,_,ok => by
    rw [inputs] at ok
    simp only [evaluate,Values.push_list]
    rw [evaluate_inputs body (bind_agree ok (.symbol n))]
  | .each n body,env,env',ok => by
    rw [inputs] at ok
    have same : i = j := ok .index List.mem_cons_self
    subst j
    have outer := fun a mem => ok a (List.mem_cons_of_mem _ mem)
    simp only [evaluate,Values.push_list,Values.index_list,Values.checking_list,↓reduceIte]
    rw [evaluate_inputs body (bind_agree outer (number i))]
  | .node tag xs,env,env',ok => by
    rw [inputs] at ok
    have each x (mem : x ∈ xs) : evaluate file i env x = evaluate file j env' x :=
      evaluate_inputs x (child ok mem)
    have under k acc body (mem : Value.abs k (.abs acc body) ∈ xs) (m : Nat) (state : Atom) :
        evaluate file i ((acc,state) :: (k,number m) :: env) body =
          evaluate file j ((acc,state) :: (k,number m) :: env') body := by
      have inside := child ok mem
      rw [inputs,inputs] at inside
      exact evaluate_inputs body (bind_agree (bind_agree inside (number m)) state)
    rw [evaluate.eq_def,evaluate.eq_def file j]
    split
    all_goals try contradiction
    · rename_i count a b eq
      cases eq
      simp only [each count (by simp),each a (by simp),each b (by simp)]
    · rename_i count base k acc body eq
      cases eq
      simp only [each count (by simp),each base (by simp),Values.push_list,under k acc body (by simp)]
    · rename_i tag' xs' _ _ eq
      cases eq
      rw [mapM_congr each]
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals
    have := List.sizeOf_lt_of_mem mem
    try simp only [Value.abs.sizeOf_spec] at this
    omega

/-- The names used in a fixed expression are fixed and there is no
dependence on the index. -/
def steady (fixed : String → Bool) (v : Value) : Bool :=
  (inputs v).all fun | .name n => fixed n | .index => false

theorem steady_iff {fixed : String → Bool} {v : Value} :
    steady fixed v ↔ Input.index ∉ inputs v ∧ ∀ n, Input.name n ∈ inputs v → fixed n := by
  rw [steady,List.all_eq_true]
  constructor
  · intro test
    exact ⟨fun mem => Bool.noConfusion (test .index mem),fun n mem => test (.name n) mem⟩
  · rintro ⟨no,all⟩ (n|_) mem
    · exact all n mem
    · exact (no mem).elim

theorem evaluate_steady {file : String} {i j : Nat} (v : Value) {fixed : String → Bool}
    {env env' : Scope} (same : ∀ n, fixed n → env.lookup n = env'.lookup n)
    (ok : steady fixed v) : evaluate file i env v = evaluate file j env' v := by
  obtain ⟨no,all⟩ := steady_iff.mp ok
  apply evaluate_inputs
  rintro (n|_) mem
  · exact same n (all n mem)
  · exact (no mem).elim

/-- All constructors but the two that choose what they evaluate. -/
theorem evaluate_node {tag : String} (one : tag ≠ "select") (two : tag ≠ "iter") {file : String}
    {i : Nat} {env : Scope} {xs : List Value} : evaluate file i env (.node tag xs) =
      (do build file tag (← xs.mapM (evaluate file i env))) := by
  rw [evaluate.eq_def]
  split
  all_goals try contradiction
  · rename_i eq
    cases eq
    exact (one rfl).elim
  · rename_i eq
    cases eq
    exact (two rfl).elim
  · rename_i eq
    cases eq
    rfl

/-- The definitions before a row at one index, the latest first. -/
def scope (file : String) (i : Nat) : List Row → Decode Scope
  | [] => .ok []
  | .define x v :: before => do
    let env ← scope file i before
    return (x,← evaluate file i env v) :: env
  | .ask .. :: before => scope file i before

/-- The names in the scope of these rows that have the same value at all
indices. A name without a definition always stands for itself. -/
def fixed : List Row → String → Bool
  | [],_ => true
  | .define x v :: before,n => if n = x then steady (fixed before) v else fixed before n
  | .ask .. :: before,n => fixed before n

theorem scope_define {file : String} {i : Nat} {x : String} {v : Value} {before : List Row}
    {env : Scope} (ok : scope file i (.define x v :: before) = .ok env) :
    ∃ env' a, scope file i before = .ok env' ∧ evaluate file i env' v = .ok a ∧
      env = (x,a) :: env' := by
  obtain ⟨env',first,rest⟩ := bind_ok ok
  obtain ⟨a,value,last⟩ := bind_ok rest
  exact ⟨env',a,first,value,(Except.ok.inj last).symm⟩

theorem scope_fixed {file : String} {i j : Nat} : (rows : List Row) → {env env' : Scope} →
    scope file i rows = .ok env → scope file j rows = .ok env' →
    (n : String) → fixed rows n → env.lookup n = env'.lookup n
  | [],_,_,left,right,_,_ => by
    cases Except.ok.inj left
    cases Except.ok.inj right
    rfl
  | .ask .. :: before,_,_,left,right,n,ok => scope_fixed before left right n ok
  | .define x v :: before,_,_,left,right,n,ok => by
    obtain ⟨e,a,first,value,rfl⟩ := scope_define left
    obtain ⟨e',a',first',value',rfl⟩ := scope_define right
    rw [fixed] at ok
    split at ok
    · subst n
      have eq := evaluate_steady (file := file) (i := i) (j := j) v (scope_fixed before first first') ok
      rw [value,value'] at eq
      cases Except.ok.inj eq
      simp
    · rename_i other
      simp only [List.lookup_cons,beq_false_of_ne other]
      exact scope_fixed before first first' n ok

/-- All of these definitions keep their values. -/
def settled : List Row → Bool
  | [] => true
  | .define _ v :: before => steady (fixed before) v && settled before
  | .ask .. :: before => settled before

/-- Such a scope can be read at every index if it can be read at one. -/
theorem scope_settled {file : String} {i j : Nat} : (rows : List Row) → settled rows →
    scope file i rows = scope file j rows
  | [],_ => rfl
  | .ask .. :: before,ok => scope_settled before ok
  | .define _ v :: before,ok => by
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp ok
    simp only [scope,scope_settled (file := file) (i := i) (j := j) before rest,
      evaluate_steady (file := file) (i := i) (j := j) v (fun _ _ => rfl) here]

/-- Trace names backwards through the definitions. On crossing a binder
forget its own requests and add exactly the inputs of its definition. -/
def capture : List Row → List Input → List Row
  | [],_ => []
  | .ask .. :: before,need => capture before need
  | .define x v :: before,need =>
    if .name x ∈ need then .define x v :: capture before (inputs v ++ outside x need)
    else capture before need

private theorem outer {x n : String} {need : List Input} (mem : Input.name n ∈ need)
    (ne : n ≠ x) : Input.name n ∈ outside x need :=
  List.mem_filter.mpr ⟨mem,bne_iff_ne.mpr (mt Input.name.inj ne)⟩

/-- A successful reading of all the preceding definitions gives the
same bindings on the support of the requested expression. -/
theorem scope_capture {file : String} {i : Nat} (rows : List Row) (need : List Input)
    {env : Scope} (read : scope file i rows = .ok env) :
    ∃ kept, scope file i (capture rows need) = .ok kept ∧
      ∀ n, Input.name n ∈ need → env.lookup n = kept.lookup n := by
  induction rows generalizing need env with
  | nil =>
    cases Except.ok.inj read
    exact ⟨[],rfl,fun _ _ => rfl⟩
  | cons row rest ih =>
    cases row with
    | ask => exact ih need read
    | define x v =>
      obtain ⟨base,a,first,value,rfl⟩ := scope_define read
      rw [capture]
      split
      · obtain ⟨kept,here,same⟩ := ih (inputs v ++ outside x need) first
        have agree : evaluate file i base v = evaluate file i kept v := by
          apply evaluate_inputs
          rintro (n|_) mem
          · exact same n (List.mem_append_left _ mem)
          · exact rfl
        refine ⟨(x,a) :: kept,by
          simp only [scope,here,bind,Except.bind,← agree,value]
          rfl,?_⟩
        intro n mem
        by_cases eq : n = x
        · subst n; simp
        · simp only [List.lookup_cons,beq_false_of_ne eq]
          exact same n (List.mem_append_right _ (outer mem eq))
      · rename_i unused
        obtain ⟨kept,here,same⟩ := ih need first
        refine ⟨kept,here,?_⟩
        intro n mem
        have ne : n ≠ x := fun eq => unused (eq ▸ mem)
        simpa only [List.lookup_cons,beq_false_of_ne ne] using same n mem

/-- An unrelated indexed definition cannot force a fixed expression
to wait for a particular index. -/
theorem settled_capture (rows : List Row) (need : List Input)
    (stable : ∀ n, Input.name n ∈ need → fixed rows n) :
    settled (capture rows need) ∧ ∀ n, Input.name n ∈ need → fixed (capture rows need) n := by
  induction rows generalizing need with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons row rest ih =>
    cases row with
    | ask => exact ih need stable
    | define x v =>
      have away (n) (mem : Input.name n ∈ need) (ne : n ≠ x) : fixed rest n := by
        simpa [fixed,ne] using stable n mem
      rw [capture]
      split
      · rename_i here
        have value : steady (fixed rest) v := by simpa [fixed] using stable x here
        have prior (n) (mem : Input.name n ∈ inputs v ++ outside x need) : fixed rest n := by
          rcases List.mem_append.mp mem with item | item
          · exact (steady_iff.mp value).2 n item
          · obtain ⟨part,diff⟩ := List.mem_filter.mp item
            exact away n part (mt (congrArg Input.name) (bne_iff_ne.mp diff))
        obtain ⟨ok,same⟩ := ih _ prior
        have holds : steady (fixed (capture rest (inputs v ++ outside x need))) v :=
          steady_iff.mpr ⟨(steady_iff.mp value).1,fun n h => same n (List.mem_append_left _ h)⟩
        refine ⟨Bool.and_eq_true_iff.mpr ⟨holds,ok⟩,?_⟩
        intro n mem
        rw [fixed]
        split
        · exact holds
        · rename_i ne
          exact same n (List.mem_append_right _ (outer mem ne))
      · rename_i unused
        exact ih need fun n mem => away n mem (fun eq => unused (eq ▸ mem))

/-- A value with the rows before it, the latest first. -/
structure Closure where
  before : List Row
  value : Value

namespace Closure

def read (c : Closure) (file : String) (i : Nat) : Decode Atom := do
  evaluate file i (← scope file i c.before) c.value

end Closure

#print axioms scope_capture
#print axioms settled_capture
#print axioms evaluate_inputs
#print axioms evaluate_steady

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
