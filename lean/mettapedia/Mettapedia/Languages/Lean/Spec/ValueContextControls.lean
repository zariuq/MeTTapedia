module

public import Mettapedia.Languages.Lean.Spec.ValueRanks

/-!
# Controls for reuse in value contexts

A type that computes to Prop can replace a written redex in the local
context. A syntax-directed attempt can fail on the original text while
the normalized question succeeds. Identifying two assumptions of the
same type is a legal instantiation, but a value cannot then recover
both names on a request that distinguishes them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ValueContexts.Controls

open NatWeakHead Closures OpenTerms

def star := Expr.sort .zero
def typeOne := Expr.sort (.succ .zero)
def redex := Expr.app (.lam typeOne (.bvar 0)) star
def written := [LocalDecl.cdecl redex]
def evaluated := [LocalDecl.cdecl star]
def question := Expr.forallE (.bvar 0) star
def answer := Expr.sort (.imax .zero (.succ .zero))

local notation "J" => TypedDefEq true ProjGuardPolicy.strictNeverZero Env.empty (fun _ => False) 0 _root_.Lean.DefinitionSafety.safe
local notation "fits" => Supplies true ProjGuardPolicy.strictNeverZero Env.empty (fun _ => False) 0 _root_.Lean.DefinitionSafety.safe
local notation "attempt" => infer true Env.empty 0 _root_.Lean.DefinitionSafety.safe

theorem reduction : J [] redex star typeOne :=
  .beta (A := typeOne) (e := .bvar 0) (e' := star) (B := typeOne)
    (.bvar .zeroC) (.sortDF (by decide) (by decide) rfl)

theorem normalized :
    Related .strictNeverZero Env.empty (fun _ => False) 0 _root_.Lean.DefinitionSafety.safe written evaluated :=
  .var (.same []) reduction

theorem different_results (fuel : Nat) :
    attempt (fuel+1) written (.bvar 0) = some redex ∧
    attempt (fuel+1) evaluated (.bvar 0) = some star ∧ redex ≠ star :=
  ⟨rfl,rfl,by decide⟩

theorem different_search (fuel : Nat) :
    attempt (fuel+2) written question = none ∧
    attempt (fuel+2) evaluated question = some answer :=
  ⟨rfl,rfl⟩

theorem accepted_original : J written question question answer :=
  (normalized.iff envClosed_empty).mpr (infer_sound (different_search 0).2)

/-- A declaration of a value can disappear even when its use is
a variable on one side of the equation. -/
theorem inline_definition : fits [.ldecl typeOne star] [] ((Subst.shift 0).cons star) :=
  .bind (.lift [] []) (show J [] star star typeOne from .sortDF trivial trivial rfl)

def coalesce := ((Subst.shift 1).cons (.bvar 0)).cons (.bvar 0)

theorem coalescing :
    fits [.cdecl star,.cdecl star] evaluated coalesce :=
  .bind (.bind (.lift [] evaluated) (show J evaluated (.bvar 0) (.bvar 0) star from .bvar .zeroC))
    (show J evaluated (.bvar 0) (.bvar 0) star from .bvar .zeroC)

theorem no_inverse (τ : Subst) :
    ¬ (Restores coalesce τ (.bvar 0) ∧ Restores coalesce τ (.bvar 1)) := by
  rintro ⟨a,b⟩
  have zero := (restores_iff ..).mpr a
  have one := (restores_iff ..).mpr b
  change τ 0 = .bvar 0 at zero
  change τ 0 = .bvar 1 at one
  cases zero.symm.trans one

end Mettapedia.Languages.Lean.Spec.ValueContexts.Controls
