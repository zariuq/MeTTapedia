module

public import Mettapedia.Machines.Places.SpineWitness
public import Mettapedia.Languages.Lean.Spec.InferenceSupport

/-!
# Recover a typing from an earlier declaration

The type of a local was formed before any of the more recent binders
were introduced. A closed constant instance can have its formation
checked once in the empty context. In either case, obtain the two
judgments used by argument recovery by weakening the original result.
The head of the exposed type can itself be local.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineDomains

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Closures
open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.OpenTerms

/-- Only the stored type of the selected declaration needs a formation
record. The local case covers both hypotheses and local definitions.
The constant case concerns the actual universe instance. -/
inductive Issued (ext : Bool) (E : Env) (U : Nat) (safety : DefinitionSafety) :
    List LocalDecl → Expr → Expr → Prop where
  | slot {base : List LocalDecl} {d : LocalDecl} {depth : Nat} {u : VLevel}
      (above : List LocalDecl) :
      infer ext E U safety depth base d.type = some (.sort u) →
      Issued ext E U safety (above ++ d :: base) (.bvar above.length)
        (d.type.lift.liftN above.length)
  | global {c : Name} {us : List VLevel} {T : Expr} {depth : Nat} {u : VLevel}
      (Γ : List LocalDecl) :
      infer ext E U safety 1 [] (.const c us) = some T →
      infer ext E U safety depth [] T = some (.sort u) →
      Issued ext E U safety Γ (.const c us) T

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

local notation "Find" => infer ext E U safety
local notation "J" => TypedDefEq ext pg E eqs U safety
local notation "Source" => Origin ext pg E eqs U safety Γ

theorem Issued.select {t T : Expr} (issued : Issued ext E U safety Γ t T)
    (closed : EnvClosed E eqs) :
    Find 1 Γ t = some T ∧ ∃ depth v, Find depth Γ T = some (.sort v) := by
  cases issued with
  | @slot base d depth u above formed =>
    constructor
    · have h := localTy?_prepend (Γ := d :: base) 0 above
      rw [Nat.zero_add] at h
      rw [infer,h]
      cases d <;> rfl
    · refine ⟨depth,u,?_⟩
      have prior : Find depth (d :: base) d.type.lift = some (.sort u) := by
        have h := infer_lift (ext := ext) (safety := safety) (U := U)
          closed.type_closed (Γ := base) (.zero [d] rfl) depth d.type
        rw [formed] at h
        exact h
      rw [infer_lift closed.type_closed (.zero above rfl),prior]
      rfl
  | @global c us T depth u Γ read formed =>
    have here : Find 1 Γ (.const c us) = some T := read
    have mask := infer_lift (ext := ext) (safety := safety) (U := U)
      closed.type_closed (Γ := []) (.zero Γ rfl) 1 (.const c us)
    rw [List.append_nil,read,Option.map_some] at mask
    have stable : T = T.liftN Γ.length := Option.some.inj (here.symm.trans mask)
    have h := infer_lift (ext := ext) (safety := safety) (U := U)
      closed.type_closed (Γ := []) (.zero Γ rfl) depth T
    rw [List.append_nil,formed,← stable] at h
    exact ⟨here,depth,u,h⟩

/-- Depth one can only succeed on a head that is insensitive to
additional depth. In particular a head application cannot masquerade
as a previously checked constant. -/
theorem one_step {t T : Expr} (known : Find 1 Γ t = some T) (fuel : Nat) :
    Find (fuel+1) Γ t = some T := by
  cases t with
  | bvar | const | sort => exact known
  | lit l =>
    cases l <;> simp only [infer] at known <;> split at known <;>
      simp at known
  | letE => simp [infer] at known
  | app | lam | forallE | proj => simp [infer] at known

variable {n m : Nat} {s : Signature n} {shape : Signature m}
    {x : Row n} {parts : Row m} {i j : Fin n} {k : Fin m}

/-- No formation search in the caller is a premise. The check of
the original declaration and a one-step lookup at the operator of
its type suffice, together with the static dependency and domain laws. -/
theorem issued_occurrence {F : Expr} {u : VLevel}
    (closed : EnvClosed E eqs)
    (before : i < j)
    (syntaxAt : s.entry j = F.appN parts.args)
    (position : parts.atArg k = .bvar (j.val - 1 - i.val))
    (deps : Earlier shape parts k (j.val - i.val))
    (declared : J ((s.before i.val).map .cdecl ++ Γ)
      (esubst (parts.priorTerms k (j.val - i.val)) (shape.entry k))
      (s.entry i) (.sort u))
    (issued : Issued ext E U safety Γ (x.atArg j) (s.opened x j))
    (head : Find 1 Γ (esubst (x.atPrefix j.val) F) = some shape.full) :
    Source s x i ∧ Source s x j := by
  obtain ⟨arg,depth,v,formed⟩ := issued.select closed
  refine inferred_occurrence before syntaxAt position deps declared arg rfl ?_ formed
  rw [application_domain x syntaxAt] at formed
  obtain ⟨A,fn,_⟩ := from_inference pg eqs formed
  rw [(x.expand j parts).size] at fn
  cases e : depth - m with
  | zero => rw [e] at fn; contradiction
  | succ fuel => exact one_step head fuel

end Mettapedia.Machines.Places.SpineDomains
