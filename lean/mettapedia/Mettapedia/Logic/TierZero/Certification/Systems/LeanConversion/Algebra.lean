module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Source

/-! # The algebra of typed comparisons

A type answer is a set. A head step supplies a reduct together with its
type. The two joins retain the type of the first comparison, converting
the second to it. An operation under a binder receives the reduct or
the proposed proposition, without renumbering any variables in a term. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open ProofLanguage


abbrev Comparison := Expr → Expr → Expr → Prop

structure Methods where
  ask : Comparison
  parts : Comparison
  functionEta : Comparison
  structureEta : Comparison
  head : Bool → Comparison
  change : Expr → Expr → Prop
  proposition : Expr → Prop

structure Value where
  arg : Option Expr := none
  types : Set Expr := ∅
  steps : Set (Expr × Expr) := ∅
  branch : Expr → Set Expr := fun _ => ∅

namespace Value
def term (x : Expr) : Value := {arg := some x}
def result (p : Set Expr) : Value := {types := p}
def opened (f : Value → Value) : Value := {branch := fun x => (f (term x)).types}

structure Covers (x y : Value) : Prop where
  arg : x.arg = y.arg
  types : y.types ⊆ x.types
  steps : y.steps ⊆ x.steps
  branch : ∀ w, y.branch w ⊆ x.branch w

theorem refl (x : Value) : Covers x x := ⟨rfl, fun _ h => h, fun _ h => h, fun _ _ h => h⟩
theorem trans {x y z : Value} (h : Covers x y) (k : Covers y z) : Covers x z :=
  ⟨h.arg.trans k.arg, k.types.trans h.types, k.steps.trans h.steps,
   fun w => (k.branch w).trans (h.branch w)⟩

theorem covers_result {p q : Set Expr} (h : q ⊆ p) : Covers (result p) (result q) :=
  ⟨rfl,h, fun _ h => h, fun _ _ h => h⟩

theorem covers_open {f g : Value → Value} (h : ∀ x, Covers (f x) (g x)) :
    Covers (opened f) (opened g) :=
  ⟨rfl,fun _ e => e,fun _ e => e,fun x => (h (term x)).types⟩
end Value

namespace Methods
open Value
variable (m : Methods)

def askAt (r : Comparison) (s t : Value) : Value :=
  result {A | ∃ x y, s.arg = some x ∧ t.arg = some y ∧ r x y A}

def reduce (expose : Bool) (x : Value) : Value :=
  {steps := {p | ∃ s, x.arg = some s ∧ m.head expose s p.1 p.2}}

def convert (x a : Value) : Value :=
  result {T | a.arg = some T ∧ ∃ U ∈ x.types, m.change U T}

def left (p f : Value) : Value :=
  result {A | ∃ w B, (w,A) ∈ p.steps ∧ B ∈ f.branch w ∧ m.change B A}

def right (p f : Value) : Value :=
  result {A | ∃ w B, (w,B) ∈ p.steps ∧ A ∈ f.branch w ∧ m.change B A}

def proofs (p f : Value) : Value :=
  result {A | A ∈ p.types ∧ m.proposition A ∧ A ∈ f.branch A}

def unary (n : String) (x : Value) : Value :=
  if n = "Compute" then m.reduce false x else
  if n = "Expose" then m.reduce true x else {}

def binary (n : String) (x y : Value) : Value :=
  if n = "compare" then askAt m.ask x y else
  if n = "Congruence" then askAt m.parts x y else
  if n = "FunctionEta" then askAt m.functionEta x y else
  if n = "StructureEta" then askAt m.structureEta x y else
  if n = "Either" then result (x.types ∪ y.types) else
  if n = "Left" then m.left x y else
  if n = "Right" then m.right x y else
  if n = "Proposition" then m.proofs x y else
  if n = "Change" then m.convert x y else {}

def op (n : String) : List Value → Value
  | [x] => m.unary n x
  | [x,y] => m.binary n x y
  | [x,y,a] => if n = "atType" then m.convert (askAt m.ask x y) a else {}
  | _ => {}

def model : FiniteModel Value where
  junk := {}
  lam := opened
  operation := m.op

theorem commutes : LeftCommutes m.model := fun _ _ _ _ _ => rfl

theorem ask_mono {r s : Comparison} (inc : ∀ x y T, s x y T → r x y T)
    {x y u v : Value} (hx : Covers x u) (hy : Covers y v) :
    Covers (askAt r x y) (askAt s u v) := by
  apply covers_result
  rintro T ⟨a,b,ha,hb,h⟩
  exact ⟨a,b,hx.arg.trans ha,hy.arg.trans hb,inc _ _ _ h⟩

theorem convert_mono {x y u v : Value} (hx : Covers x u) (hy : Covers y v) :
    Covers (m.convert x y) (m.convert u v) := by
  apply covers_result
  rintro T ⟨ha,R,hR,h⟩
  exact ⟨hy.arg.trans ha,R,hx.types hR,h⟩

def Refines (n : Methods) :=
  (∀ x y A, n.ask x y A → m.ask x y A) ∧ n.parts = m.parts ∧
  n.functionEta = m.functionEta ∧ n.structureEta = m.structureEta ∧
  n.head = m.head ∧ n.change = m.change ∧ n.proposition = m.proposition

theorem same : m.Refines m := ⟨fun _ _ _ h => h,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem op_mono {n : Methods} (h : m.Refines n) (label : String)
    {xs ys} (args : List.Forall₂ Covers xs ys) : Covers (m.op label xs) (n.op label ys) := by
  obtain ⟨ask, parts, fn, st, head, change, prop⟩ := h
  cases args with
  | nil => exact refl _
  | @cons x u _ _ hx rest =>
    cases rest with
    | nil =>
      simp only [op,unary,reduce,head,hx.arg]
      exact refl _
    | @cons y v _ _ hy rest =>
      cases rest with
      | nil =>
        simp only [op,binary,parts,fn,st]
        split
        · exact ask_mono ask hx hy
        split
        · exact ask_mono (fun _ _ _ h => h) hx hy
        split
        · exact ask_mono (fun _ _ _ h => h) hx hy
        split
        · exact ask_mono (fun _ _ _ h => h) hx hy
        split
        · exact covers_result (Set.union_subset_union hx.types hy.types)
        split
        · apply covers_result
          rintro A ⟨w,B,step,answer,hc⟩
          exact ⟨w,B,hx.steps step,hy.branch w answer,by rwa [← change]⟩
        split
        · apply covers_result
          rintro A ⟨w,B,step,answer,hc⟩
          exact ⟨w,B,hx.steps step,hy.branch w answer,by rwa [← change]⟩
        split
        · apply covers_result
          rintro A ⟨p,hp,q⟩
          exact ⟨hx.types p,by rwa [← prop],hy.branch A q⟩
        split
        · unfold convert
          rw [change]
          exact convert_mono m hx hy
        · exact refl _
      | cons hz rest =>
        cases rest with
        | nil =>
          simp only [op,convert,change]
          split
          · exact convert_mono m (ask_mono ask hx hy) hz
          · exact refl _
        | cons => exact refl _

theorem corresponds {n : Methods} (h : m.Refines n) (names : List String) :
    Corresponds Covers Covers m.model n.model names where
  junk := refl _
  operation label _ := m.op_mono h label
  introduced h := h
  lam := fun h => covers_open (fun x => h x x (refl _))
  lamMulti := fun _ => refl _
  collectionUnit := fun _ => refl _
  collectionJoin := by intros; exact Value.refl _

theorem positive : Positive Covers m.model where
  refl := refl
  trans := trans
  argument label before after x y h := by
    have self (xs : List Value) : List.Forall₂ Covers xs xs := by
      induction xs with
      | nil => exact .nil
      | cons x _ ih => exact .cons (refl x) ih
    exact m.op_mono m.same label (List.rel_append (self before) (.cons h (self after)))
  join _ _ _ _ _ _ _ := refl _
  under _ _ h := covers_open h
  many _ _ _ _ := refl _

end Methods

end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
