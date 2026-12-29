module

public import Mettapedia.Machines.Places.ContextSeek
public import Mettapedia.Machines.Places.LeanReads
public import Mettapedia.Languages.Lean.Spec.Check

/-!
# Indexed local declarations and dependent lookup

Only the parent is observed on the way to a slot. At the destination
a type read needs the domain, whereas local unfolding needs both value
and domain. The fields live in the context before that declaration.
Consequently the lift uses the original index plus one, including any
binders crossed by a shortcut.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanContextSeek

open Mettapedia.Machines.Order.Spine ContextSeek
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (DefinitionSafety)

def domain (i : Nat) (d : LocalDecl) := d.type.liftN (i + 1) 0

def definition (i : Nat) : LocalDecl → Option (Expr × Expr)
  | .cdecl _ => none
  | .ldecl A v => some (v.liftN (i + 1) 0, A.liftN (i + 1) 0)

private theorem more (e : Expr) (i : Nat) :
    (e.liftN i 0).lift = e.liftN (i + 1) 0 :=
  e.liftN_liftN_merge i 1 0 0 (Nat.le_refl _) (Nat.zero_le _)

theorem read_domain (Γ : List LocalDecl) (i : Nat) :
    Γ[i]?.map (domain i) = localTy? Γ i := by
  induction i generalizing Γ with
  | zero =>
    cases Γ with
    | nil => rfl
    | cons d _ => cases d <;> rfl
  | succ i ih =>
    cases Γ with
    | nil => rfl
    | cons d Γ =>
      rw [List.getElem?_cons_succ, localTy?, ← ih]
      cases Γ[i]? with
      | none => rfl
      | some a => exact congrArg some (more a.type (i+1)).symm

theorem read_definition (Γ : List LocalDecl) (i : Nat) :
    Γ[i]?.bind (definition i) = Check.localVal? Γ i := by
  induction i generalizing Γ with
  | zero =>
    cases Γ with
    | nil => rfl
    | cons d _ => cases d <;> rfl
  | succ i ih =>
    cases Γ with
    | nil => rfl
    | cons d Γ =>
      rw [List.getElem?_cons_succ, Check.localVal?, ← ih]
      cases Γ[i]? with
      | none => rfl
      | some a =>
        cases a with
        | cdecl => rfl
        | ldecl A v =>
          exact congrArg some (congrArg₂ Prod.mk (more v (i+1)).symm (more A (i+1)).symm)

section Accesses

variable {K H : Type*} {before current : View K H} {m : Table K H}
  {field : H → Option LocalDecl} {root : H} {Γ : List LocalDecl}
  {v A : Expr} {i limit : Nat}

/-- A context may be represented by handles. Only the indexed parent
edges must persist when clients move between views. -/
structure Access (before current : View K H) (m : Table K H)
    (field : H → Option LocalDecl) (root : H) (Γ : List LocalDecl) : Prop where
  built : Good before m
  parents : ParentsKept current m
  present : Presents current field root Γ

def typeAt (current : View K H) (m : Table K H) (limit : Nat)
    (field : H → Option LocalDecl) (root : H) (i : Nat) :=
  (lookup current m limit field root i).map (domain i)

def valueAt (current : View K H) (m : Table K H) (limit : Nat)
    (field : H → Option LocalDecl) (root : H) (i : Nat) :=
  (lookup current m limit field root i).bind (definition i)

variable (ok : Access before current m field root Γ)

include ok in
theorem Access.type_eq (limit i : Nat) :
    typeAt current m limit field root i = localTy? Γ i := by
  rw [typeAt, ok.present.lookup_eq ok.built ok.parents, read_domain]

include ok in
theorem Access.value_eq (limit i : Nat) :
    valueAt current m limit field root i = Check.localVal? Γ i := by
  rw [valueAt, ok.present.lookup_eq ok.built ok.parents, read_definition]

include ok in
theorem Access.type_iff :
    typeAt current m limit field root i = some A ↔ LocalTyLookup Γ i A := by
  rw [ok.type_eq]
  refine ⟨localTy?_sound, fun found => ?_⟩
  clear ok
  induction found with
  | zeroC | zeroL => rfl
  | succ _ ih => rw [localTy?, ih]; rfl

include ok in
theorem Access.value_iff :
    valueAt current m limit field root i = some (v,A) ↔ LocalValLookup Γ i v A := by
  rw [ok.value_eq]
  refine ⟨Check.localVal?_sound, fun found => ?_⟩
  clear ok
  induction found with
  | zero => rfl
  | succ _ ih => rw [Check.localVal?, ih]; rfl

variable {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}

include ok in
theorem Access.type_uses (hit : typeAt current m limit field root i = some A) :
    ContextReads.Uses LeanReads.view Γ [(i,.domain)]
      (fun Δ => Revision.Derives t U s Δ (.bvar i) (.bvar i) A) :=
  LeanReads.type_at (ok.type_iff.mp hit)

include ok in
theorem Access.definition_uses (hit : valueAt current m limit field root i = some (v,A)) :
    ContextReads.Uses LeanReads.view Γ [(i,.definition)]
      (fun Δ => Revision.Derives t U s Δ (.bvar i) v A) :=
  LeanReads.value_at (ok.value_iff.mp hit)

end Accesses

namespace Example

def propTy := Expr.sort .zero

def current : View Nat Nat := fun n => if n < 4 then some (n, n+1) else none

def load : Nat → Option LocalDecl
  | 1 | 3 => some (.cdecl propTy)
  | 2 => some (.ldecl propTy (.bvar 0))
  | _ => none

def ctx : List LocalDecl := [.cdecl propTy, .ldecl propTy (.bvar 0), .cdecl propTy]

theorem indexed : Access old current entry load 1 ctx := by
  refine ⟨built, ?_, .cons rfl rfl (.cons rfl rfl (.cons rfl rfl (.nil rfl rfl)))⟩
  intro x e hit
  by_cases h : x = 1
  · subst x
    simp [entry] at hit
    subst e
    rfl
  · simp [entry, h] at hit

theorem crossing (limit : Nat) :
    valueAt current entry limit load 1 1 = some (.bvar 2, propTy) ∧
    typeAt current entry limit load 1 2 = some propTy ∧
    valueAt current entry limit load 1 2 = none ∧
    typeAt current entry limit load 1 3 = none := by
  simp only [indexed.value_eq, indexed.type_eq]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Using the residual distance after skipping one edge captures the
reference in the declaration itself. -/
theorem capture :
    (lookup current entry 1 load 1 1).bind (definition 0) ≠ Check.localVal? ctx 1 := by
  rw [indexed.present.lookup_eq indexed.built indexed.parents]
  change some (Expr.bvar 1, propTy) ≠ some (Expr.bvar 2, propTy)
  simp

end Example

end Mettapedia.Machines.Places.LeanContextSeek
