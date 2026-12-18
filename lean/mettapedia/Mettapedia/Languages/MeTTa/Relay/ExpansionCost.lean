module

public import Mettapedia.Languages.MeTTa.Relay.TransparentComparison
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstructorSystemDevelopment

/-!
# Pricing a transparent comparison before expansion

A declaration can duplicate an earlier program without copying its
syntax. Count the resulting tree by a single traversal of each body
with sizes at the references. This is a node count before computation,
not a bound on beta reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ExpansionCost

open Mettapedia.Languages.MeTTa.Relay.SignatureFormation
open Mettapedia.Languages.MeTTa.Relay.TransparentComparison
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization ConstructorSystem

/-- Size of the fully substituted expression before any beta
computation. Traverse a reference once, using the earlier body's
already computed size. A local variable is never a reference. -/
def weight (cost : DeclName → Nat) : {n : Nat} → Tm Nat n → Nat
  | _,.const f => cost f
  | _,.head _ | _,.var _ => 1
  | _,.pi a b | _,.sigma a b | _,.app a b | _,.pair a b =>
      weight cost a + weight cost b + 1
  | _,.id a x y => weight cost a + weight cost x + weight cost y + 1
  | _,.lam a | _,.fst a | _,.snd a | _,.refl a => weight cost a + 1

/-- A charge for transparent bodies, interface types of opaque
constants and the three expressions to compare. The charge is not
a bound on reduction, type checking time, or resident memory. -/
def charge (c : Comparison) : (DeclName → Nat) → List Binding → Nat
  | price, [] => weight price c.left.erase + weight price c.right.erase + weight price c.type.erase
  | price, b::bs =>
    if b.opaqueBody then
      weight price b.type.erase + charge c (fun x => if x = b.name then 1 else price x) bs
    else
      let size := weight price b.value.erase
      size + charge c (fun x => if x = b.name then size else price x) bs

variable {n m k : Nat} {s : Frame} {Q : Rules Tower.Head}
    {env : Names n} {σ : Sub Tower.Head n m} {ρ : Ren k n} {price : DeclName → Nat}

def Priced (env : Names n) (σ : Sub Tower.Head n m) (price : DeclName → Nat) :=
  ∀ x t, resolve env x = some t → nodeCount (subst σ t) = price x

theorem Priced.under (h : Priced env σ price) : Priced (up env) (liftSub σ) price := by
  intro x t
  have move : resolve (up env) x = (resolve env x).map (rename wk) := by
    unfold resolve up
    cases builtin x <;> cases env x <;> rfl
  rw [move,Option.map_eq_some_iff]
  rintro ⟨a,lookup,rfl⟩
  rw [subst_liftSub_wk,nodeCount_rename,h _ _ lookup]

theorem locals (h : ∀ i, nodeCount (σ (ρ i)) = 1) :
    ∀ i, nodeCount (liftSub σ (liftRen ρ i)) = 1 := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change nodeCount (rename wk (σ (ρ i))) = 1
    rw [nodeCount_rename,h]

theorem weight_read (p : Priced env σ price) (localSize : ∀ i, nodeCount (σ (ρ i)) = 1)
    {x : Tm Nat k} {a : Tm Tower.Head n} (yes : bindNames env ρ x = some a) :
    nodeCount (subst σ a) = weight price x := by
  induction x generalizing n m with
  | var i =>
    simp [bindNames] at yes
    subst a
    exact localSize i
  | head => simp [bindNames] at yes; subst a; rfl
  | const x => exact p _ _ yes
  | pi _ _ l r | sigma _ _ l r =>
    simp [bindNames, Option.bind_eq_some_iff] at yes
    obtain ⟨_,hl,_,hr,rfl⟩ := yes
    simp only [subst,nodeCount,weight,l p localSize hl,r p.under (locals localSize) hr]
  | app _ _ l r | pair _ _ l r =>
    simp [bindNames, Option.bind_eq_some_iff] at yes
    obtain ⟨_,hl,_,hr,rfl⟩ := yes
    simp only [subst,nodeCount,weight,l p localSize hl,r p localSize hr]
  | id _ _ _ l r t =>
    simp [bindNames, Option.bind_eq_some_iff] at yes
    obtain ⟨_,hl,_,hr,_,ht,rfl⟩ := yes
    simp only [subst,nodeCount,weight,l p localSize hl,r p localSize hr,t p localSize ht]
  | lam _ ih =>
    simp [bindNames, Option.bind_eq_some_iff] at yes
    obtain ⟨_,body,rfl⟩ := yes
    simp only [subst,nodeCount,weight,ih p.under (locals localSize) body]
  | fst _ ih | snd _ ih | refl _ ih =>
    simp [bindNames, Option.bind_eq_some_iff] at yes
    obtain ⟨_,hx,rfl⟩ := yes
    simp only [subst,nodeCount,weight,ih p localSize hx]

theorem Priced.initial (s : Frame) : Priced s.names (Reading.initial s).assign (fun _ => 1) := by
  intro key t eq
  unfold resolve at eq
  change nodeCount (subst ids t) = 1
  rw [subst_ids]
  split at eq
  · cases eq; rfl
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    rfl

variable {r : Reading s} {b : Binding} {A w : Tm Tower.Head s.size}

def nextPrice (cost : DeclName → Nat) (b : Binding) (x : DeclName) : Nat :=
  if x = b.name then (if b.opaqueBody then 1 else weight cost b.value.erase)
  else cost x

theorem Priced.add (p : Priced s.names r.assign price) (fresh : resolve s.names b.name = none)
    (value : read s.names b.value.erase = some w) :
    Priced (s.add b.name A).names (r.add b A w).assign (nextPrice price b) := by
  have free : builtin b.name = none := by
    unfold resolve at fresh
    split at fresh <;> first | assumption | contradiction
  by_cases sealed : b.opaqueBody = true
  · rw [Reading.add,ite_eq_left sealed]
    change Priced (push s.names b.name) (liftSub r.assign) _
    intro x t
    by_cases same : x = b.name
    · subst x
      rw [newest _ _ free]
      rintro ⟨⟩
      simp only [nextPrice,sealed,ite_true]
      rfl
    · rw [older _ same,Option.map_eq_some_iff]
      rintro ⟨a,lookup,rfl⟩
      rw [subst_liftSub_wk,nodeCount_rename,p _ _ lookup,nextPrice,ite_eq_right same]
  · rw [Reading.add,ite_eq_right sealed]
    change Priced (push s.names b.name) (consSub (subst r.assign w) r.assign) _
    intro x t
    by_cases same : x = b.name
    · subst x
      rw [newest _ _ free]
      rintro ⟨⟩
      simp only [nextPrice,sealed,ite_true]
      exact weight_read p (fun i => Fin.elim0 i) value
    · rw [older _ same,Option.map_eq_some_iff]
      rintro ⟨a,lookup,rfl⟩
      rw [subst_consSub_rename_wk,p _ _ lookup,nextPrice,ite_eq_right same]

def entries : {i j : Nat} → Sub Tower.Head i j → Nat
  | 0,_,_ => 0
  | _+1,_,α => nodeCount (α 0) + entries (fun i => α i.succ)

def domains : {n : Nat} → Ctx Tower.Head n → Nat
  | _,.nil => 0
  | _,.snoc Γ A => nodeCount A + domains Γ

def footprint (r : Reading s) : Nat := entries r.assign + domains r.target

theorem entries_rename {j : Nat} (ρ : Ren m j) (α : Sub Tower.Head n m) :
    entries (fun i => rename ρ (α i)) = entries α := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [entries,nodeCount_rename,ih (fun i => α i.succ)]

def itemCost (price : DeclName → Nat) (b : Binding) : Nat :=
  weight price (if b.opaqueBody then b.type.erase else b.value.erase)

theorem footprint_add (p : Priced s.names r.assign price)
    (ty : read s.names b.type.erase = some A) (value : read s.names b.value.erase = some w) :
    footprint (r.add b A w) + r.size =
      footprint r + itemCost price b + (r.add b A w).size := by
  by_cases h : b.opaqueBody = true
  · rw [Reading.add,ite_eq_left h,itemCost,ite_eq_left h]
    change entries (liftSub r.assign) + (nodeCount (subst r.assign A) + domains r.target)
      + r.size = entries r.assign + domains r.target + weight price b.type.erase + (r.size+1)
    have more : entries (liftSub r.assign) = 1 + entries r.assign := by
      change 1 + entries (fun i => rename wk (r.assign i)) = _
      rw [entries_rename]
    rw [more,weight_read p (fun i => Fin.elim0 i) ty]
    omega
  · rw [Reading.add,ite_eq_right h,itemCost,ite_eq_right h]
    change nodeCount (subst r.assign w) + entries r.assign + domains r.target + r.size =
      entries r.assign + domains r.target + weight price b.value.erase + r.size
    rw [weight_read p (fun i => Fin.elim0 i) value]
    omega

theorem charge_step (c : Comparison) (bs : List Binding) :
    charge c price (b :: bs) =
      itemCost price b + charge c (nextPrice price b) bs := by
  unfold nextPrice
  cases h : b.opaqueBody <;> simp [itemCost,charge,h]

/-- The extra slot for each new opaque constant is a variable, not
an expansion of a body. The two context lengths compensate for those
variables. All other nodes added to the reading and the three expanded
expressions are counted exactly. -/
theorem charge_exact {bs : List Binding} {v : Frame} {out : Reading v}
    {c : Comparison} {x y T : Tm Tower.Head v.size}
    (checked : Expand Q s r bs v out) (start : Priced s.names r.assign price)
    (left : read v.names c.left.erase = some x) (right : read v.names c.right.erase = some y)
    (ty : read v.names c.type.erase = some T) :
    charge c price bs + footprint r + out.size =
      footprint out + r.size + nodeCount (subst out.assign x) +
        nodeCount (subst out.assign y) + nodeCount (subst out.assign T) := by
  induction checked generalizing price with
  | nil =>
    rw [charge,weight_read start (fun i => Fin.elim0 i) left,
        weight_read start (fun i => Fin.elim0 i) right,weight_read start (fun i => Fin.elim0 i) ty]
    omega
  | cons fresh written body _ _ _ _ ih =>
    have val := erase_resolution _ _ _ body
    have formed := erase_resolution _ _ _ written
    have here := footprint_add start formed val
    have later := ih (Priced.add start fresh val) left right ty
    rw [charge_step]
    omega

end Mettapedia.Languages.MeTTa.Relay.ExpansionCost
