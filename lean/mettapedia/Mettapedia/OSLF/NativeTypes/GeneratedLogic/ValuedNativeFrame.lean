module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedOperators
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Invariance
public import Mettapedia.GSLT.Coordination.CoalitionLogic.Semitopology3Valued
public import Mathlib.Data.Fin.Rev

/-!
# Many-valued observations on a native OSLF structure

A label induces either its whole successor region or the groups of
a prescribed number of distinct successors. In the latter observation
the thresholds count target classes according to the structure's own
equality, even if an endpoint has several proofs. The same operations
work for predecessors. Unary structural and typed observations use
their own native relations.

The two extreme truth values embed ordinary propositions. They preserve
arbitrary indexed joins and meets, including empty ones.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

namespace Native

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Coordination

variable {X : Type z} {V : Type a} {n : ℕ}

abbrev Parameters (X : Type z) (n : ℕ) :=
  Mettapedia.OSLF.NativeTypes.GeneratedLogic.Env X n

inductive Test where
  | empty (kind : CollType)
  | bound (index : ℕ)
  | typed (t : TypeExpr)
  | named (p : Pattern)
  | member (relation : String)

def Test.holds (S : NativeStructure X) : Test → X → Prop
  | .empty k,x => S.empty x k
  | .bound i,x => S.bound x i
  | .typed t,x => S.typed x t
  | .named p,x => S.named x p
  | .member r,x => S.inRelation x r

def Test.read (neg : Bool) : Test → Formula n
  | .empty k => if neg then .nonEmpty k else .empty k
  | .bound i => if neg then .notBound i else .bound i
  | .typed t => if neg then .untyped t else .typed t
  | .named p => if neg then .isNot p else .is p
  | .member r => if neg then .notInRelation r else .inRelation r

def signed (S : NativeStructure X) (p : Bool × Test) (x : X) : Prop :=
  if p.1 then ¬ p.2.holds S x else p.2.holds S x

theorem test_iff (S : NativeStructure X) (env : Parameters X n) (p : Bool × Test) (x : X) :
    S.sat env (p.2.read p.1) x ↔ signed S p x := by
  obtain ⟨neg,t⟩ := p
  cases t <;> cases neg <;> rfl

inductive Region where
  | along (direction : Direction) (label : StepLabel)
  | single (kind : CollType)
  | body
  | multi (arity : ℕ)
  | sort (type : TypeExpr)

def Region.targets (S : NativeStructure X) : Region → X → Set X
  | .along d l,x => {y | S.stepIn d x l y}
  | .single k,x => {y | S.single x k y}
  | .body,x => {y | S.body x y}
  | .multi m,x => {y | S.multiBody x m y}
  | .sort t,_ => {x | S.typed x t}

def Region.read (mode : Mode) : Region → Formula n → Formula n
  | .along .forward l,p => match mode with
    | .someAll => .necessarily l p
    | .everySome => .possibly l p
  | .along .backward l,p => match mode with
    | .someAll => .alwaysBefore l p
    | .everySome => .sometimeBefore l p
  | .single k,p => match mode with
    | .someAll => .everySingle k p
    | .everySome => .single k p
  | .body,p => match mode with
    | .someAll => .everyBody p
    | .everySome => .body p
  | .multi m,p => match mode with
    | .someAll => .everyMultiBody m p
    | .everySome => .multiBody m p
  | .sort t,p => match mode with
    | .someAll => .everyOf t p
    | .everySome => .someOf t p

theorem region_all (S : NativeStructure X) (env : Parameters X n) (r : Region) (p : Formula n) (x : X) :
    S.sat env (r.read .someAll p) x ↔ ∀ y, y ∈ r.targets S x → S.sat env p y := by
  cases r with
  | along d => cases d <;> rfl
  | _ => rfl

theorem region_some (S : NativeStructure X) (env : Parameters X n) (r : Region) (p : Formula n) (x : X) :
    S.sat env (r.read .everySome p) x ↔ ∃ y ∈ r.targets S x, S.sat env p y := by
  cases r with
  | along d => cases d <;> rfl
  | _ => rfl

inductive Label where
  | region (r : Region)
  | graded (k : ℕ) (d : Direction) (l : StepLabel)

def Label.read (mode : Mode) : Label → Formula n → Formula n
  | .region r,p => r.read mode p
  | .graded k d l,p => match mode with
    | .someAll => .atLeast k d l p
    | .everySome => .allButFewer k d l p

def frame (S : NativeStructure X) : Frame Label X
  | .region r,x => {r.targets S x}
  | .graded k d l,x => {c | ∃ ys : List X, ys.length = k ∧ ys.Pairwise (fun y z => ¬ S.same y z) ∧
      (∀ y ∈ ys, S.stepIn d x l y) ∧ c = {y | y ∈ ys}}

theorem some_group (S : NativeStructure X) (k : ℕ) (d : Direction) (l : StepLabel) (x : X) (p : X → Prop) :
    (∃ c ∈ frame S (.graded k d l) x, ∀ y ∈ c, p y) ↔
      S.AtLeast k (fun y => S.stepIn d x l y ∧ p y) := by
  constructor
  · rintro ⟨_,⟨ys,len,apart,enabled,rfl⟩,ok⟩
    exact ⟨ys,len,apart,fun y mem => ⟨enabled _ mem,ok _ mem⟩⟩
  · rintro ⟨ys,len,apart,ok⟩
    exact ⟨_,⟨ys,len,apart,fun _ m => (ok _ m).1,rfl⟩,fun _ m => (ok _ m).2⟩

theorem truth_some (S : NativeStructure X) (env : Parameters X n) (l : Label) (p : Formula n) (x : X) :
    S.sat env (l.read .someAll p) x ↔ ∃ c ∈ frame S l x, ∀ y ∈ c, S.sat env p y := by
  cases l with
  | region r => simpa [Label.read,frame] using region_all S env r p x
  | graded k d l => exact (some_group S k d l x (S.sat env p)).symm

theorem truth_every (S : NativeStructure X) (env : Parameters X n) (l : Label) (p : Formula n) (x : X) :
    S.sat env (l.read .everySome p) x ↔ ∀ c ∈ frame S l x, ∃ y ∈ c, S.sat env p y := by
  cases l with
  | region r => simpa [Label.read,frame] using region_some S env r p x
  | graded k d l =>
    change (¬ S.AtLeast k (fun y => S.stepIn d x l y ∧ ¬ S.sat env p y)) ↔ _
    rw [← some_group S k d l x (fun y => ¬ S.sat env p y)]
    simp

noncomputable def crisp [LE V] [BoundedOrder V] (p : Prop) : V := by
  classical
  exact if p then ⊤ else ⊥

variable [CompleteLattice V]

theorem crisp_sup {I : Type*} (p : I → Prop) :
    (⨆ i, (crisp (p i) : V)) = crisp (∃ i, p i) := by
  by_cases h : ∃ i, p i
  · rw [show (crisp (∃ i, p i) : V) = ⊤ by simp [crisp,h]]
    obtain ⟨i,yes⟩ := h
    apply top_unique
    exact le_iSup_of_le i (by simp [crisp,yes])
  · have no := not_exists.mp h
    simp [crisp,no]

theorem crisp_inf {I : Type*} (p : I → Prop) :
    (⨅ i, (crisp (p i) : V)) = crisp (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · simp [crisp,h]
  · obtain ⟨i,no⟩ := not_forall.mp h
    rw [show (crisp (∀ i, p i) : V) = ⊥ by simp [crisp,h]]
    apply bot_unique
    exact iInf_le_of_le i (by simp [crisp,no])

theorem grade (S : NativeStructure X) (env : Parameters X n) (mode : Mode)
    (l : Label) (p : Formula n) (x : X) :
    aggregate mode (frame S l) (fun y => (crisp (S.sat env p y) : V)) x =
      crisp (S.sat env (l.read mode p) x) := by
  cases mode with
  | someAll =>
    rw [truth_some]
    change (⨆ c : frame S l x, ⨅ y : c.val, (crisp (S.sat env p y.val) : V)) = _
    simp only [crisp_inf,crisp_sup]
    simp
  | everySome =>
    rw [truth_every]
    change (⨅ c : frame S l x, ⨆ y : c.val, (crisp (S.sat env p y.val) : V)) = _
    simp only [crisp_sup,crisp_inf]
    simp

end Native
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
