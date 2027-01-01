module

public import Mettapedia.Machines.ArgumentBasis
public import Mettapedia.Machines.Places.SpineCongruence

/-!
# Indexed views of a dependent application

Each coordinate carries the domain obtained by opening the preceding
arguments in reverse order. A reference to index k at position j reads
position j − 1 − k. The presentation covers a partial application and
leaves any unconsumed products in its type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineDomains

open Lean4Lean
open _root_.Lean (DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Machines.Places.SpineCongruence
open Mettapedia.Machines.Places.TelescopeFormation
open Mettapedia.Machines.ArgumentBasis

variable {n : Nat}

structure Row (n : Nat) where
  args : List Expr
  size : args.length = n

def Row.atArg (row : Row n) (i : Fin n) := row.args[i.val]'(row.size.symm ▸ i.isLt)

structure Signature (n : Nat) where
  domains : List Expr
  body : Expr
  us : List VLevel
  bound : n ≤ domains.length

namespace Signature

def full (s : Signature n) := (Expr.forallTel s.domains s.body).instL s.us

def raw (s : Signature n) (i : Fin n) :=
  s.domains[i.val]'(Nat.lt_of_lt_of_le i.isLt s.bound)

def opened (s : Signature n) (row : Row n) (i : Fin n) :=
  ((s.raw i).instL s.us).substAll (row.args.take i.val).reverse 0

def result (s : Signature n) (row : Row n) :=
  ((Expr.forallTel (s.domains.drop n) s.body).instL s.us).substAll row.args.reverse 0

/-- An unrelated slot or a domain that has to compute supplies no link. -/
def source (s : Signature n) (enabled : Fin n → Bool) (j : Fin n) : Option Nat :=
  if enabled j then
    match s.raw j with
    | .bvar k => if k < j.val then some (j.val - 1 - k) else none
    | _ => none
  else none

def plan (s : Signature n) (automatic enabled : Fin n → Bool) : Plan n :=
  ⟨automatic,s.source enabled⟩

variable {s : Signature n} {automatic enabled : Fin n → Bool} {i j : Fin n}

theorem reference (link : Link (s.plan automatic enabled) i j) :
    enabled j = true ∧ s.raw j = .bvar (j.val - 1 - i.val) := by
  have found : source s enabled j = some i.val := link.2.2
  unfold source at found
  split at found
  next ok =>
    refine ⟨ok,?_⟩
    cases h : s.raw j <;> simp only [h] at found <;> try contradiction
    split at found
    · have eq := Option.some.inj found
      congr 1; omega
    · contradiction
  next => contradiction

theorem read (link : Link (s.plan automatic enabled) i j) (row : Row n) :
    s.opened row j = row.atArg i := by
  have lt := link.1
  have size := row.size
  have len : (row.args.take j.val).length = j.val := by simp [size, Nat.le_of_lt j.isLt]
  have addr : j.val - 1 - i.val < (row.args.take j.val).reverse.length := by
    rw [List.length_reverse,len]; omega
  rw [opened,(reference link).2,Expr.instL,Expr.substAll]
  simp only [Nat.not_lt_zero,↓reduceIte,Nat.sub_zero,List.getElem?_eq_getElem addr]
  rw [List.getElem_reverse,List.getElem_take]
  unfold Row.atArg
  congr 1
  omega

end Signature

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U V : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {s : Signature n} {x y : Row n}

local notation "J" => TypedDefEq ext pg E eqs U safety Γ
local notation "Pair" => ComparedLeftSpine ext pg E eqs U safety Γ

def At (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl)
    (s : Signature n) (x y : Row n) (i : Fin n) :=
  TypedDefEq ext pg E eqs U safety Γ (x.atArg i) (y.atArg i) (s.opened x i)

local notation "Slot" => At ext pg E eqs U safety Γ

theorem assemble {k : Nat} (width : k ≤ n)
    (entries : ∀ i : Fin n, i.val < k → Slot s x y i) :
    ∃ B, Pair s.full (x.args.take k) (y.args.take k) B := by
  induction k with
  | zero => exact ⟨_,.stop⟩
  | succ k ih =>
    obtain ⟨B,h⟩ := ih (by omega) (fun i ki => entries i (by omega))
    have xl : k < x.args.length := by rw [x.size]; omega
    have yl : k < y.args.length := by rw [y.size]; omega
    have dl : k < s.domains.length := Nat.lt_of_lt_of_le width s.bound
    have xlen : (x.args.take k).length = k := by simp [Nat.le_of_lt xl]
    unfold Signature.full at h ⊢
    have res := h.resTy_forallTel_instL (by omega)
    rw [xlen,List.drop_eq_getElem_cons dl,Expr.forallTel_cons,Expr.instL,Expr.substAll] at res
    rw [res] at h
    rw [List.take_add_one,List.take_add_one,List.getElem?_eq_getElem xl,List.getElem?_eq_getElem yl]
    exact ⟨_,h.snoc (entries ⟨k,width⟩ (Nat.lt_succ_self _))⟩

theorem complete (entries : ∀ i, Slot s x y i) :
    Pair s.full x.args y.args (s.result x) := by
  obtain ⟨B,h⟩ := assemble (Nat.le_refl n) (fun i _ => entries i)
  rw [List.take_of_length_le (x.size.le),List.take_of_length_le (y.size.le)] at h
  change Pair ((Expr.forallTel s.domains s.body).instL s.us) _ _ _ at h
  have res := h.resTy_forallTel_instL (x.size.le.trans s.bound)
  rw [x.size] at res
  rw [res] at h
  exact h

/-- The non-erased spine judgment is equivalent to the indexed checks.
Both argument lists have the full requested length n. -/
theorem individual {B : Expr} (paired : Pair s.full x.args y.args B) (i : Fin n) :
    Slot s x y i := by
  have xl : i.val < x.args.length := by rw [x.size]; exact i.isLt
  have yl : i.val < y.args.length := by rw [y.size]; exact i.isLt
  have len : (x.args.take i.val).length = i.val := by simp [Nat.le_of_lt xl]
  have equal : (x.args.take i.val).length = (y.args.take i.val).length := by
    simp [Nat.le_of_lt xl,Nat.le_of_lt yl]
  have dl : i.val < s.domains.length := Nat.lt_of_lt_of_le i.isLt s.bound
  rw [← List.take_append_drop i.val x.args,← List.take_append_drop i.val y.args] at paired
  obtain ⟨mid,left,right⟩ := paired.split_append equal
  unfold Signature.full at left
  have res := left.resTy_forallTel_instL (by omega)
  rw [len,List.drop_eq_getElem_cons dl,Expr.forallTel_cons,Expr.instL,Expr.substAll] at res
  rw [res,List.drop_eq_getElem_cons xl,List.drop_eq_getElem_cons yl] at right
  cases right with
  | enter h _ => exact h

theorem pointwise :
    (∃ B, Pair s.full x.args y.args B) ↔ ∀ i, Slot s x y i :=
  ⟨fun ⟨_,h⟩ => individual h, fun h => ⟨_,complete h⟩⟩

theorem domain {levels : List VLevel} (closed : EnvClosed E eqs)
    (formed : FormedTelescope ext pg E eqs V safety [] s.domains levels)
    (legal : ∀ l ∈ s.us, l.WF U) (stable : ext = true → ProjGuardStable pg s.us)
    (i : Fin n) (prior : ∀ j, j < i → Slot s x y j) :
    J (s.opened x i) (s.opened y i)
      (.sort ((levels[i.val]'(by rw [← formed.length_eq]; exact Nat.lt_of_lt_of_le i.isLt s.bound)).inst s.us)) := by
  obtain ⟨B,h⟩ := assemble (Nat.le_of_lt i.isLt) (fun j lt => prior j lt)
  have size : (x.args.take i.val).length = i.val := by simp [x.size,Nat.le_of_lt i.isLt]
  exact mixed_domain_congr_of_formedTelescope closed formed legal stable
    (Nat.lt_of_lt_of_le i.isLt s.bound) size h

end Mettapedia.Machines.Places.SpineDomains
