module

public import Mettapedia.Machines.Places.SpineComparison

/-!
# Two uses of the same polymorphic identity

At a data argument the domain can be recovered by looking at the
type of that argument. At a proof the proposition must be compared
first. Failure of argument search can also be immaterial if the head
function computes away its argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineDomains.Examples

open _root_.Lean (DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.MetatheoryControl
open Mettapedia.Machines.ArgumentBasis

def star := Expr.sort .zero
def one := Expr.sort (.succ .zero)
def redex := Expr.app (.lam one (.bvar 0)) star

local notation "J" => TypedDefEq true ProjGuardPolicy.strictNeverZero Env.empty
  (fun _ => False) 0 DefinitionSafety.safe

theorem contract (Γ : List LocalDecl) : J Γ redex star one :=
  .beta (A := one) (e := .bvar 0) (e' := star) (B := one)
    (.bvar .zeroC) (.sortDF (by decide) (by decide) rfl)

theorem data_left : J [.cdecl star] (.bvar 0) (.bvar 0) star := .bvar .zeroC

theorem data_right : J [.cdecl star] (.bvar 0) (.bvar 0) redex :=
  .defeqDF (contract _).symm data_left

theorem split {P : Fin 2 → Prop} (a : P 0) (b : P 1) : ∀ i, P i
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b

def data : Calls 2 where
  ext := true
  pg := .strictNeverZero
  env := .empty
  eqs := fun _ => False
  U := 0
  V := 0
  safety := .safe
  context := [.cdecl star]
  shape := ⟨[one,.bvar 0],.bvar 1,[],by decide⟩
  levels := [.succ (.succ .zero),.succ .zero]
  left := ⟨[star,.bvar 0],rfl⟩
  right := ⟨[redex,.bvar 0],rfl⟩
  automatic := fun _ => false
  enabled := fun _ => true
  closed := envClosed_empty
  formed := .cons (.sortDF (by decide) (by decide) rfl) (.cons (.bvar .zeroC) .nil)
  legal := by simp
  stable := fun _ => projGuardStable_strict []
  leftTyped := by
    apply split
    · exact (contract _).symm.trans (contract _)
    · exact data_left
  rightTyped := by
    apply split
    · exact (contract _).trans (contract _).symm
    · exact data_right

theorem license_data : data.Licensed := by
  apply data.literal
  · intro _ h; contradiction
  · apply split
    · apply split
      · intro h; exact False.elim (by revert h; decide)
      · intro _; rfl
    · intro j h
      have := h.1
      omega

theorem compare_data :
    J [.cdecl star] ((idVal (.succ .zero)).appN data.left.args)
      ((idVal (.succ .zero)).appN data.right.args) star := by
  apply data.application license_data
  · exact .lamDF (.sortDF (by decide) (by decide) rfl)
      (.lamDF (.bvar .zeroC) (.bvar .zeroC))
  · apply split
    · intro miss
      exact False.elim (miss.2 ⟨1,by decide⟩)
    · intro _
      exact .shared star data_left (.sortDF trivial trivial rfl) (contract _).symm

def proofContext := [LocalDecl.cdecl (.bvar 1),.cdecl (.bvar 0),.cdecl star]

def proofs : Calls 2 where
  ext := true
  pg := .strictNeverZero
  env := .empty
  eqs := fun _ => False
  U := 0
  V := 0
  safety := .safe
  context := proofContext
  shape := ⟨[star,.bvar 0],.bvar 1,[],by decide⟩
  levels := [.succ .zero,.zero]
  left := ⟨[.bvar 2,.bvar 0],rfl⟩
  right := ⟨[.bvar 2,.bvar 1],rfl⟩
  automatic := fun i => i.val == 1
  enabled := fun _ => true
  closed := envClosed_empty
  formed := .cons (.sortDF trivial trivial rfl) (.cons (.bvar .zeroC) .nil)
  legal := by simp
  stable := fun _ => projGuardStable_strict []
  leftTyped := by
    apply split
    · exact .bvar (.succ (.succ .zeroC))
    · exact .bvar .zeroC
  rightTyped := by
    apply split
    · exact .bvar (.succ (.succ .zeroC))
    · exact .bvar (.succ .zeroC)

theorem license_proofs : proofs.Licensed := by
  apply proofs.literal
  · apply split
    · intro h; contradiction
    · intro _; rfl
  · have no : ∀ i j, ¬ Link proofs.plan i j := by decide
    exact fun i j h => (no i j h).elim

theorem compare_proofs :
    J proofContext ((idVal .zero).appN proofs.left.args)
      ((idVal .zero).appN proofs.right.args) (.bvar 2) := by
  apply proofs.application license_proofs
  · exact .lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC))
  · apply split
    · intro _
      exact .plain (by unfold Calls.Informs; decide) (proofs.leftTyped 0)
    · intro h
      cases h.1

theorem roles :
    schedule data.plan 64 0 = [1] ∧ schedule proofs.plan 64 2 = [0] ∧
    data.left.atArg 0 ≠ data.right.atArg 0 ∧ proofs.left.atArg 1 ≠ proofs.right.atArg 1 := by
  decide +kernel

open ProofComparisonControls in
theorem argument_miss {fuel : Nat} (enough : 5 ≤ fuel) :
    Check.run true .strictNeverZero env [] [] 0 .safe fuel
      (.synth [] (.const `P []) (.const `Q [])) = .no ∧
    TypedDefEq true .strictNeverZero env (fun _ => False) 0 .safe []
      (.app (.lam star star) (.const `P []))
      (.app (.lam star star) (.const `Q [])) one := by
  refine ⟨(propositions .strictNeverZero enough).1,?_⟩
  have step (x : Expr) (ok : infer true env 0 .safe 1 [] x = some star) :
      TypedDefEq true .strictNeverZero env (fun _ => False) 0 .safe []
        (.app (.lam star star) x) star one :=
    .beta (B := one) (.sortDF trivial trivial rfl) (infer_sound ok)
  exact (step (.const `P []) rfl).trans (step (.const `Q []) rfl).symm

end Mettapedia.Machines.Places.SpineDomains.Examples
