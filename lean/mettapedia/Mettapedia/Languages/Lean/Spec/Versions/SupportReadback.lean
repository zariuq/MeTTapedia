module

public import Mettapedia.Languages.Lean.Spec.Versions.LooseSupport

/-!
# A bounded domain mask for telescope application

Slots are assigned cyclically. The first n slots cover the lowest
min(n,64) lanes. Saturation is intentional. A collision therefore
sends the operation back to the exact substitution, including lifts
under binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.FreeSupport

open Mettapedia.Machines.SparseOccupancy (Word)
open Mettapedia.Machines.SupportWord
open Expr

def cyclic : Lane Nat := fun i => ⟨i % 64,by omega⟩

def mask (n : Nat) : Word := (BitVec.allOnes (min n 64)).setWidth 64

private theorem marked (xs : List Nat) (i : Nat) (bound : i < 64) :
    (summarize cyclic xs).getLsbD i = true ↔ ∃ k ∈ xs, i = k % 64 := by
  induction xs with
  | nil => simp [summarize]
  | cons k ks ih =>
    rw [summarize,BitVec.getLsbD_or,Bool.or_eq_true,ih,bit,Word.test_change _ _ _ _ bound]
    simp [cyclic]

theorem saturated (n : Nat) : mask n = domain cyclic n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  apply Bool.eq_iff_iff.mpr
  rw [domain,marked _ _ bound]
  simp only [mask,BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes,Bool.and_eq_true,
    decide_eq_true_eq,List.mem_range]
  constructor
  · intro facts
    exact ⟨i,by omega,(Nat.mod_eq_of_lt bound).symm⟩
  · rintro ⟨k,inside,equal⟩
    omega

def apply (body : Expr) (args : Array Expr) :=
  if separated (needed cyclic body 0) (mask args.size)
  then closeGap args.size body 0
  else Demand.instantiate body args

theorem exact_result (body : Expr) (args : Array Expr) :
    apply body args = Demand.instantiate body args := by
  rw [apply,saturated]
  exact (sequential cyclic body args).trans (Demand.sequential body args).symm

open _root_.Lean (DefinitionSafety)
open Mettapedia.Machines.Delayed

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ As Δ : List Expr} {args : Array Expr}
    {k : Nat} {b T : Expr}

theorem typed (closed : EnvClosed E eqs) (fits : k ≤ Γ.length)
    (domains : Domains ext pg E eqs U safety (Γ.drop k) As Δ)
    (body : TypedDefEq ext pg E eqs U safety (Δ.map .cdecl) b b T)
    (arguments : Arguments ext pg E eqs U safety Γ k [] As args.toList) :
    TypedDefEq ext pg E eqs U safety (Γ.map .cdecl)
      (((lamTel As b).liftN k).appN args.toList)
      (apply (b.liftN k args.toList.length) args) (T.substAll args.toList.reverse k) := by
  rw [exact_result,← Demand.residual_eq,Demand.answer_eq,HeadMachine.residual_read]
  exact TypedDefEq.betas closed fits domains body arguments

namespace Controls

def first : Expr := .sort .zero
def outer := Expr.lam first (.bvar 2)
def hidden := Expr.lam first (.bvar 1)

theorem shift_needed :
    separated (needed cyclic outer 0) (mask 1) = true ∧
    apply outer #[first] = .lam first (.bvar 1) ∧ apply outer #[first] ≠ outer := by
  decide +kernel

theorem survives_binder :
    separated (needed cyclic hidden 0) (mask 1) = false ∧
    apply hidden #[.bvar 0] = .lam first (.bvar 1) ∧
    apply hidden #[.bvar 0] ≠ .lam first (.bvar 0) := by decide +kernel

theorem collision_is_inconclusive :
    needed cyclic (.bvar 64) 0 = needed cyclic (.bvar 0) 0 ∧
    apply (.bvar 64) #[first] = .bvar 63 ∧ apply (.bvar 0) #[first] = first ∧
    mask 63 ≠ mask 64 ∧ mask 64 = mask 65 := by decide +kernel

end Controls

end Mettapedia.Languages.Lean.Spec.HeadMachine.FreeSupport
