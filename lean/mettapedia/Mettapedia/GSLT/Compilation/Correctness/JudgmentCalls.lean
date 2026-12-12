module

public import Mettapedia.GSLT.Compilation.Correctness.CallFirings
public import Mettapedia.TypeTheory.JudgmentDerivation
public import Mathlib.Data.List.OfFn

/-!
# Proof-relevant calls for a finitary judgment signature

The declaration chooses an order for the premise positions of each
rule. A call chooses a local rule instance, invokes each position in
order and returns a tree. The result type permits arbitrary lists of
children. The firing theorem characterizes exactly the lists which
occur and recovers the original dependent derivation uniquely.

A site groups the instances of a schema. Hypothesis selection, for
example, can use a single site whose parameter records the position in
the current context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls

open Mettapedia.TypeTheory.JudgmentDerivation
open Hosting.Premises.CallReturn
open CallFirings (Entry)

variable (S : Signature.{0})

/-- The order concerns positions. A judgment can occur in several of them. -/
structure Layout where
  Site : Type
  site : {j : S.Judgment} → S.Rule j → Site
  count : {j : S.Judgment} → S.Rule j → Nat
  port : {j : S.Judgment} → (r : S.Rule j) → Fin (count r) ≃ S.Premise r

inductive Tree where
  | node (j : S.Judgment) (r : S.Rule j) (children : List Tree)

variable {S} (L : Layout S)

def conclusion (j : S.Judgment) (r : S.Rule j)
    (children : S.Premise r → Tree S) : Tree S :=
  .node j r (List.ofFn fun i => children (L.port r i))

def emit {j : S.Judgment} (d : Derivation S j) : Tree S :=
  interpret (S := S) { Carrier := fun _ => Tree S, conclude := fun {j} r => conclusion L j r } d

theorem emit_node {j : S.Judgment} (r : S.Rule j)
    (ds : ∀ i, Derivation S (S.hypothesis r i)) :
    emit L (.node r ds) = .node j r (List.ofFn fun i => emit L (ds (L.port r i))) := rfl

theorem emit_injective {j : S.Judgment} : Function.Injective (emit L (j := j)) := by
  intro d e
  induction d with
  | node r ds ih =>
    cases e with
    | node s es =>
      rw [emit_node,emit_node]
      intro same
      obtain ⟨_,rule,children⟩ := Tree.node.inj same
      obtain rfl := eq_of_heq rule
      congr 1
      funext i
      apply ih
      obtain ⟨k,rfl⟩ := (L.port r).surjective i
      exact congrFun (List.ofFn_injective children) k

abbrev Block (S : Signature.{0}) := Body S.Judgment (Tree S) Empty
abbrev Model (S : Signature.{0}) := S.Judgment → Tree S → Prop

def Runs (A : Model S) (body : Block S) (t : Tree S) :=
  (withoutFresh body).holdsIn Empty.elim A t

/-- Each return fills exactly one argument of the continuation. -/
def ask : {n : Nat} → (Fin n → S.Judgment) → (List (Tree S) → Block S) → Block S
  | 0, _, k => k []
  | n+1, q, k => .invoke (q 0) fun a => ask (n := n) (fun i => q i.succ) (fun xs => k (a :: xs))

theorem ask_iff (A : Model S) {n : Nat} (q : Fin n → S.Judgment)
    (k : List (Tree S) → Block S) (t : Tree S) :
    Runs A (ask q k) t ↔
      ∃ f : Fin n → Tree S, (∀ i, A (q i) (f i)) ∧ Runs A (k (List.ofFn f)) t := by
  induction n generalizing k with
  | zero =>
    simp only [ask,List.ofFn_zero]
    exact ⟨fun h => ⟨Fin.elim0,fun i => i.elim0,h⟩,fun ⟨_,_,h⟩ => h⟩
  | succ n ih =>
    rw [ask]
    change (∃ head, A (q 0) head ∧
      Runs A (ask (fun i : Fin n => q i.succ) (fun xs => k (head :: xs))) t) ↔ _
    constructor
    · rintro ⟨head,seen,body⟩
      obtain ⟨tail,more,out⟩ := (ih _ _).mp body
      refine ⟨Fin.cons head tail,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact seen
        | succ i => exact more i
      · simpa only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ] using out
    · rintro ⟨f,all,out⟩
      rw [List.ofFn_succ] at out
      exact ⟨f 0,all 0,(ih _ _).mpr ⟨fun i => f i.succ,fun i => all i.succ,out⟩⟩

abbrev Head (S : Signature.{0}) := Σ j : S.Judgment, S.Rule j

def body {j : S.Judgment} (r : S.Rule j) : Block S :=
  ask (fun i => S.hypothesis r (L.port r i)) fun children => .yield (.node j r children)

def entries (site : L.Site) : Entry S.Judgment (Tree S) (Head S) where
  Param := { h : Head S // L.site h.2 = site }
  request p := p.val.1
  name p := p.val
  body p := body L p.val.2

def compile := CallFirings.program (Entry.machine (entries L))
def returns := CallFirings.Returns (compile L)

def Printed (j : S.Judgment) (t : Tree S) := ∃ d : Derivation S j, emit L d = t

theorem closed : (Entry.calls (entries L)).consequence (Printed L) ≤ Printed L := by
  rintro _ t ⟨_,_,⟨site,⟨⟨j,r⟩,_⟩,rfl,rfl,rfl⟩,run⟩
  change Runs _ (body L r) t at run
  rw [body,ask_iff] at run
  obtain ⟨children,valid,out⟩ := run
  change Tree.node j r (List.ofFn children) = t at out
  change ∀ i, ∃ d : Derivation S (S.hypothesis r (L.port r i)), emit L d = children i at valid
  choose ds hd using valid
  let proofs := Equiv.piCongrLeft (fun p => Derivation S (S.hypothesis r p)) (L.port r) ds
  change Printed L j t
  refine ⟨.node r proofs,(emit_node L r proofs).trans (Eq.trans ?_ out)⟩
  apply congrArg (Tree.node j r)
  apply congrArg List.ofFn
  funext i
  simpa only [proofs,Equiv.piCongrLeft_apply_apply] using hd i

theorem complete {j : S.Judgment} (d : Derivation S j) :
    (Entry.calls (entries L)).leastModel j (emit L d) := by
  induction d with
  | @node j r ds ih =>
    rw [← Program.consequence_leastModel]
    refine ⟨_,_,⟨L.site r,⟨⟨j,r⟩,rfl⟩,rfl,rfl,rfl⟩,?_⟩
    change Runs _ (body L r) _
    rw [body,ask_iff]
    exact ⟨_,fun i => ih (L.port r i),rfl⟩

theorem returns_iff (j : S.Judgment) (t : Tree S) :
    returns L j t ↔ ∃! d : Derivation S j, emit L d = t := by
  rw [returns,compile,Entry.returns_iff,← Program.leastModel_iff_derivable]
  constructor
  · intro run
    obtain ⟨d,h⟩ := Program.leastModel_le _ (closed L) j t run
    exact ⟨d,h,fun e eq => emit_injective L (eq.trans h.symm)⟩
  · rintro ⟨d,rfl,_⟩
    exact complete L d

theorem answers_iff (j : S.Judgment) :
    (∃ t, returns L j t) ↔ Nonempty (Derivation S j) := by
  constructor
  · rintro ⟨t,run⟩
    exact ⟨((returns_iff L j t).mp run).exists.choose⟩
  · rintro ⟨d⟩
    exact ⟨_,(returns_iff L _ _).mpr ⟨d,rfl,fun _ e => emit_injective L e⟩⟩

#print axioms emit_injective
#print axioms returns_iff
#print axioms answers_iff

end Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls
