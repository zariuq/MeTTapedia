module

public import Mettapedia.Machines.Places.SpineIssued

/-!
# Examples of argument checks exposed by a dependent family

Let F : (A : Type) → A → Prop and suppose P : Prop and h : F Prop P.
The type of h exposes P as an argument checked at Prop. It gives the
second check in the application of (fun A x (_ : F A x) => x) to Prop, P, h.
A bare type reference and an untyped reduction provide different controls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineDomains.Witnesses

open _root_.Lean (DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Closures
open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.OpenTerms

def prop := Expr.sort .zero
def type₀ := Expr.sort (.succ .zero)
def type₁ := Expr.sort (.succ (.succ .zero))

def family : Signature 2 := ⟨[type₀,.bvar 0],prop,[],by decide⟩
def context : List LocalDecl :=
  [.cdecl (.app (.app (.bvar 1) prop) (.bvar 0)),.cdecl prop,.cdecl family.full]
def domain := Expr.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)
def caller : Signature 3 := ⟨[type₀,.bvar 0,domain],.bvar 2,[],by decide⟩
def fn := Expr.lam type₀ (.lam (.bvar 0) (.lam domain (.bvar 1)))
def args : Row 3 := ⟨[prop,.bvar 1,.bvar 0],rfl⟩
def terms : Row 2 := ⟨[.bvar 1,.bvar 0],rfl⟩

local notation "Source" => Origin true ProjGuardPolicy.strictNeverZero Env.empty
  (fun _ => False) 0 DefinitionSafety.safe context caller args
local notation "Find" => infer true Env.empty 0 DefinitionSafety.safe

theorem earlier : Earlier family terms 1 1 := by
  intro q h
  change q ∈ ([0] : List Nat) at h
  simp only [List.mem_singleton] at h
  subst q
  refine ⟨by decide,?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  rfl

theorem stored :
    Issued true Env.empty 0 .safe context (args.atArg 2) (caller.opened args 2) :=
  .slot (base := [.cdecl prop,.cdecl family.full])
    (d := .cdecl (.app (.app (.bvar 1) prop) (.bvar 0))) (depth := 3) (u := .zero) [] rfl

theorem both : Source 1 ∧ Source 2 := by
  apply issued_occurrence (F := .bvar 4) (parts := terms) (k := 1) (shape := family)
    (u := .succ .zero) envClosed_empty
  · decide
  · rfl
  · rfl
  · exact earlier
  · exact .bvar .zeroC
  · exact stored
  · rfl

theorem entire_call :
    TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe context
      (fn.appN args.args) (fn.appN args.args) prop := by
  apply recover_application (s := caller) (x := args) envClosed_empty
  · apply infer_sound (fuel := 6)
    rfl
  · rintro ⟨_|_|_|i,h⟩
    · exact .ordinary (T := type₀) (.sortDF trivial trivial rfl) (.refl _)
    · exact both.1
    · exact both.2
    · omega

/-- Only the domain of the second argument is relevant. This one
reads the newly introduced slot, so the proposed shortcut fails. -/
theorem circular : ¬ Earlier family ⟨[.bvar 0,.bvar 0],rfl⟩ 1 1 := by
  intro h
  have hf := (h 0 (by exact List.mem_cons_self)).2 0 (by decide)
  cases hf

/-- The inferred type of Prop is Type. That does not type Type at
Type, the premise required for the first argument of this call. -/
theorem bare_type :
    Find 1 [] prop = some type₀ ∧ Find 1 [] type₀ = some type₁ ∧
    (∀ n, Find n [] (.app (.app (.lam type₀ (.lam (.bvar 0) (.bvar 0))) type₀) prop) = none) := by
  refine ⟨rfl,rfl,infer_app_none ?_ _⟩
  rintro (_|_|_|_|n) <;> rfl

def erased := Expr.app (.lam type₀ prop) type₀

/-- Beta contraction discards the ill-typed operand. Its reduct is
a perfectly good argument. No inference depth types the original. -/
theorem losing_the_argument :
    prop.inst type₀ = prop ∧ Find 1 [] prop = some type₀ ∧
      (∀ n, Find n [] erased = none) := by
  refine ⟨rfl,rfl,?_⟩
  rintro (_|_|_|n) <;> rfl

/-- A raw entry in an unchecked context still answers a lookup. It
cannot provide the stored formation required by the shortcut. -/
theorem unchecked_lookup :
    Find 1 [.cdecl erased] (.bvar 0) = some erased ∧
    ¬ Issued true Env.empty 0 .safe [.cdecl erased] (.bvar 0) erased := by
  refine ⟨rfl,?_⟩
  intro bad
  obtain ⟨_,depth,v,h⟩ := bad.select envClosed_empty
  have move := infer_lift (ext := true) (safety := .safe) (U := 0)
    envClosed_empty.type_closed (Γ := []) (.zero [.cdecl erased] rfl) depth erased
  rw [losing_the_argument.2.2 depth] at move
  have fail : Find depth [.cdecl erased] erased = none := move
  rw [fail] at h
  contradiction

end Mettapedia.Machines.Places.SpineDomains.Witnesses
