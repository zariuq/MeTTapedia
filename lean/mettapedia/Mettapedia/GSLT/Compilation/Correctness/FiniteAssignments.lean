module

public import Mettapedia.GSLT.Compilation.Correctness.InferenceSearch

/-!
# Finite assignments suffice for scoped judgment search

An assignment can contain information at every name, even names that
are absent from the source. There is generally no enumeration of these
functions. A reader which inspects finitely many names for any one term
makes every rule instance replaceable by one with a finite assignment.
This replacement keeps the exact ordered child sequents, including the
assumptions of each port. Thus search for a proof only has to try finite
tables, even when the term model allows infinite assignments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FiniteAssignments

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open InferenceSearch

variable {V : Type} {a : Assign V}

/-- A finite neighborhood in the product of discrete assignment spaces. -/
def Near (a : Assign V) (P : Assign V → Prop) : Prop :=
  ∃ keys : List String, ∀ b : Assign V, (∀ x ∈ keys, b x = a x) → P b

theorem Near.of_all {P : Assign V → Prop} (everywhere : ∀ b, P b) : Near a P :=
  ⟨[],fun b _ => everywhere b⟩

theorem Near.map {P Q : Assign V → Prop} (p : Near a P) (h : ∀ b, P b → Q b) : Near a Q := by
  obtain ⟨xs,support⟩ := p
  exact ⟨xs,fun b e => h b (support b e)⟩

theorem Near.and {P Q : Assign V → Prop} (p : Near a P) (q : Near a Q) :
    Near a (fun b => P b ∧ Q b) := by
  obtain ⟨xs,f⟩ := p
  obtain ⟨ys,g⟩ := q
  exact ⟨xs ++ ys,fun b e =>
    ⟨f b (fun x m => e x (List.mem_append.mpr (.inl m))),
     g b (fun x m => e x (List.mem_append.mpr (.inr m)))⟩⟩

theorem Near.each {α : Type} {P : α → Assign V → Prop}
    (xs : List α) (one : ∀ x, Near a (P x)) : Near a (fun b => ∀ x ∈ xs, P x b) := by
  induction xs with
  | nil => exact Near.of_all (by simp)
  | cons x xs ih =>
    refine ((one x).and ih).map ?_
    intro b h
    rw [List.forall_mem_cons]
    exact h

/-- The finite set can depend on the input assignment. -/
def Finitary (M : Model) : Prop :=
  ∀ (t : TypeExpr) (scope : List String) (a : Assign M.Val) (p : Pattern),
    Near a (fun b => M.read t scope b p = M.read t scope a p)

variable {M : Model} (finite : Finitary M) (ds : List Declaration)

include finite in
theorem arguments (scope : List String) (a : Assign M.Val) (ts : List TypeExpr) (xs : List Pattern) :
    Near a (fun b => readArgs M scope b ts xs = readArgs M scope a ts xs) := by
  induction ts generalizing xs with
  | nil => cases xs <;> exact Near.of_all fun _ => rfl
  | cons t ts ih =>
    cases xs with
    | nil => exact Near.of_all fun _ => rfl
    | cons x xs =>
      refine ((finite t scope a x).and (ih xs)).map ?_
      rintro b ⟨lhs,rhs⟩
      rw [readArgs,readArgs,lhs,rhs]

include finite in
theorem call (scope : List String) (a : Assign M.Val) (c : Call) :
    Near a (fun b => readCall M ds scope b c = readCall M ds scope a c) := by
  unfold readCall
  cases declIndex ds c.head with
  | none => exact Near.of_all fun _ => rfl
  | some i =>
    refine (arguments finite scope a (places ds[i]) c.args).map ?_
    intro b h
    simp only [Option.bind_some,h]

include finite in
theorem facts (depth : Nat) (a : Assign M.Val) (fs : List (List (String × TypeExpr) × Call)) :
    Near a (fun b => readFacts M ds depth b fs = readFacts M ds depth a fs) := by
  induction fs with
  | nil => exact Near.of_all fun _ => rfl
  | cons pair fs ih =>
    obtain ⟨scope,c⟩ := pair
    refine ((call finite ds (names scope) a c).and ih).map ?_
    rintro b ⟨lhs,rhs⟩
    rw [readFacts,readFacts,lhs,rhs]

structure Same (r : Inference) (a b : Assign M.Val) : Prop where
  conclusion : readCall M ds [] b r.conclusion = readCall M ds [] a r.conclusion
  premise : ∀ l ∈ slots r, readCall M ds (names l.scope) b l.call = readCall M ds (names l.scope) a l.call
  assumed : ∀ l ∈ slots r, readFacts M ds l.scope.length b l.facts = readFacts M ds l.scope.length a l.facts
  guards : ∀ c ∈ conditionsList [] r.premises,
    M.read c.input (names c.scope) b c.left = M.read c.input (names c.scope) a c.left ∧
    M.read c.output (names c.scope) b c.right = M.read c.output (names c.scope) a c.right

include finite in
theorem finite_reads (r : Inference) (a : Assign M.Val) : Near a (Same ds r a) := by
  have ps := Near.each (slots r) (fun l => call finite ds (names l.scope) a l.call)
  have hs := Near.each (slots r) (fun l => facts finite ds l.scope.length a l.facts)
  have gs := Near.each (conditionsList [] r.premises) (fun c =>
    (finite c.input (names c.scope) a c.left).and (finite c.output (names c.scope) a c.right))
  exact ((call finite ds [] a r.conclusion).and (ps.and (hs.and gs))).map
    fun _ ⟨c,p,h,g⟩ => ⟨c,p,h,g⟩

variable {ds}

def replace {r : Inference} {j : Judgment M ds} (i : Instance M ds r j)
    {b : Assign M.Val} (same : Same ds r i.assign b) : Instance M ds r j where
  assign := b
  concl := same.conclusion.trans i.concl
  premises l mem := (same.premise l mem).symm ▸ i.premises l mem
  facts l mem := (same.assumed l mem).symm ▸ i.facts l mem
  conditions c mem := by
    obtain ⟨x,y,h,k,e⟩ := i.conditions c mem
    exact ⟨x,y,(same.guards c mem).1.trans h,(same.guards c mem).2.trans k,e⟩

theorem get_same {α : Type} {x y : Option α} (e : x = y) (hx : x.isSome) (hy : y.isSome) :
    x.get hx = y.get hy := by subst y; rfl

theorem same_questions (rules : List Inference) (p : Goal M ds)
    (i : Fin rules.length) (u : Instance M ds (rules.get i) p.concl)
    {b : Assign M.Val} (same : Same ds (rules.get i) u.assign b) :
    JudgmentSearch.questions (TelescopeCalls.Authored.compiled M ds rules) (j := p) (.inr ⟨i,replace u same⟩) =
      JudgmentSearch.questions (TelescopeCalls.Authored.compiled M ds rules) (j := p) (.inr ⟨i,u⟩) := by
  apply congrArg List.ofFn
  funext k
  let l := (slots (rules.get i)).get k
  have mem : l ∈ slots (rules.get i) := List.get_mem _ k
  have callEq := get_same (same.premise l mem) ((replace u same).premises l mem) (u.premises l mem)
  have factEq := get_same (same.assumed l mem) ((replace u same).facts l mem) (u.facts l mem)
  let build := fun (facts : List (Judgment M ds)) (j : Judgment M ds) =>
    (⟨contexts.extAll p.vars (l.scope.map Prod.snd).reverse,
      List.append facts (Mettapedia.TypeTheory.TelescopeJudgment.weakenHyps weakening.wk
        (Jd := judgments M ds) (l.scope.map Prod.snd).reverse p.hyps),j⟩ : Goal M ds)
  exact congrArg₂ build factEq callEq

abbrev Table (V : Type) := List (String × Option (Nat × V))

def read : Table V → Assign V
  | [], _ => none
  | (key,v) :: rest, x => if x = key then v else read rest x

def onKeys (a : Assign V) (keys : List String) : Table V := keys.map (fun x => (x,a x))

theorem agrees (a : Assign V) (keys : List String) (x : String) (mem : x ∈ keys) :
    read (onKeys a keys) x = a x := by
  induction keys with
  | nil => cases mem
  | cons k ks ih =>
    change read ((k,a k) :: onKeys a ks) x = _
    rw [read]
    split
    · subst k; rfl
    · exact ih ((List.mem_cons.mp mem).resolve_left (by assumption))

open Mettapedia.OSLF.MeTTaIL.PatternEnumeration (initial covered)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration

variable (ds : List Declaration) (rules : List Inference) [Encodable M.Val]

def tables : Propose M ds := fun n _ _ => (initial (Table M.Val) n).map read

include finite in
theorem enough : Supplies ds rules (tables (M := M) ds) := by
  intro p i u
  obtain ⟨keys,support⟩ := finite_reads finite ds (rules.get i) u.assign
  let data := onKeys u.assign keys
  have same := support (read data) (agrees u.assign keys)
  refine ⟨replace u same,⟨Encodable.encode data,fun b le => ?_⟩,same_questions rules p i u same⟩
  exact List.mem_map.mpr ⟨data,covered data le,rfl⟩

def discover [DecidableEq M.Val] (test : Tests M) (finite : Finitary M) (p : Goal M ds) :
    OpenTypingSearch.Test (Nonempty (Mettapedia.TypeTheory.JudgmentDerivation.Derivation (source M ds rules) p)) :=
  derive test ds rules (tables ds) (enough finite ds rules) p

#print axioms same_questions
#print axioms enough
#print axioms discover

/-- A faster source of candidates can run ahead of the exhaustive
supply. It contributes no premise to the logical equivalence. -/
def supplement (hints : Propose M ds) : Propose M ds :=
  fun n p r => hints n p r ++ tables ds n p r

include finite in
theorem supplement_enough (hints : Propose M ds) : Supplies ds rules (supplement ds hints) := by
  intro p i u
  obtain ⟨v,⟨n,h⟩,same⟩ := enough finite ds rules p i u
  exact ⟨v,⟨n,fun b le => List.mem_append.mpr (.inr (h b le))⟩,same⟩

def guided [DecidableEq M.Val] (test : Tests M) (finite : Finitary M)
    (hints : Propose M ds) (p : Goal M ds) :=
  derive test ds rules _ (supplement_enough finite ds rules hints) p

#print axioms guided

end Mettapedia.GSLT.Compilation.Correctness.FiniteAssignments
