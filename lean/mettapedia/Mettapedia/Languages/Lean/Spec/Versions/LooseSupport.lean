module

public import Mettapedia.Machines.SupportWord
public import Mettapedia.Languages.Lean.Spec.Versions.DemandReadback

/-!
# Support of delayed Lean substitutions

Slots are numbered from the most recent saved argument. Moving
under a binder changes the cutoff before mapping an index to a
lane. A disjoint word permits all substitutions to be skipped,
but outer variables must still move down across the removed slots.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.FreeSupport

open Mettapedia.Machines.SparseOccupancy (Word)
open Mettapedia.Machines.SupportWord
open Expr

variable (lane : Lane Nat)

def needed : Expr → Nat → Word
  | .bvar i,j => if i < j then 0 else bit (lane (i-j))
  | .app f x,j => needed f j ||| needed x j
  | .lam A b,j | .forallE A b,j => needed A j ||| needed b (j+1)
  | .letE A v b,j => needed A j ||| needed v j ||| needed b (j+1)
  | .proj _ _ obj,j => needed obj j
  | _,_ => 0

theorem covers_read (e : Expr) (j : Nat) :
    Covers lane (fun i => e.hasLooseBVar (j+i)) (needed lane e j) := by
  induction e generalizing j with
  | bvar k =>
    intro i hit
    rw [hasLooseBVar,beq_iff_eq] at hit
    rw [needed,ite_eq_right (by omega),show k-j = i by omega]
    exact bit_own _
  | app f a fn arg =>
    intro i hit
    rw [hasLooseBVar,Bool.or_eq_true] at hit
    exact (fn j).union (arg j) i hit
  | lam A b ty body | forallE A b ty body =>
    intro i hit
    rw [hasLooseBVar,Bool.or_eq_true,show j+i+1 = j+1+i by omega] at hit
    exact (ty j).union (body (j+1)) i hit
  | letE A v b ty val body =>
    intro i hit
    simp only [hasLooseBVar,Bool.or_eq_true,show j+i+1 = j+1+i by omega] at hit
    exact ((ty j).union (val j)).union (body (j+1)) i hit
  | proj _ _ _ obj => exact obj j
  | _ => exact fun _ h => nomatch h

variable {n : Nat} {ρ σ : Fin n → Expr} {e : Expr} {j : Nat} {modified : Word}

/-- A finite summary of all modified slots suffices to reuse readback
from the previous environment. This lemma fixes the environment length. -/
theorem reuse (tracked : Covers lane (fun i => ∃ h : i < n, ρ ⟨i,h⟩ ≠ σ ⟨i,h⟩) modified)
    (clear : separated (needed lane e j) modified) :
    Demand.fill ρ e j = Demand.fill σ e j := by
  apply Demand.congr
  intro i hit
  by_contra changed
  exact disjoint (covers_read lane e j) tracked clear i.val hit ⟨i.isLt,changed⟩

/-- This operation is used only when there are no references in
the gap. The function itself does not inspect any argument. -/
def closeGap (n : Nat) : Expr → Nat → Expr
  | .bvar i,j => .bvar (if i < j then i else i-n)
  | .app f x,j => .app (closeGap n f j) (closeGap n x j)
  | .lam A b,j => .lam (closeGap n A j) (closeGap n b (j+1))
  | .forallE A b,j => .forallE (closeGap n A j) (closeGap n b (j+1))
  | .letE A v b,j => .letE (closeGap n A j) (closeGap n v j) (closeGap n b (j+1))
  | .proj name i s,j => .proj name i (closeGap n s j)
  | other,_ => other

def domain (n : Nat) := summarize lane (List.range n)

theorem shift (ρ : Fin n → Expr) (clear : separated (needed lane e j) (domain lane n)) :
    closeGap n e j = Demand.fill ρ e j := by
  induction e generalizing j with
  | bvar i =>
    have miss := disjoint (covers_read lane (.bvar i) j) (covers lane (List.range n)) clear
    rw [closeGap,Demand.fill]
    split
    · rfl
    · have outside : ¬ i-j < n := by
        intro hit
        exact miss (i-j) (by simp [hasLooseBVar,show j+(i-j) = i by omega]) (List.mem_range.mpr hit)
      rw [dite_eq_right outside]
  | app f x fn arg =>
    rw [needed] at clear
    rw [closeGap,Demand.fill,fn (left clear),arg (right clear)]
  | lam A b ty body | forallE A b ty body =>
    rw [needed] at clear
    rw [closeGap,Demand.fill,ty (left clear),body (right clear)]
  | letE A v b ty val body =>
    rw [needed] at clear
    rw [closeGap,Demand.fill,ty (left (left clear)),val (right (left clear)),body (right clear)]
  | proj _ _ _ obj =>
    rw [needed] at clear
    rw [closeGap,Demand.fill,obj clear]
  | _ => rfl

def instantiate (body : Expr) (args : Array Expr) :=
  if separated (needed lane body 0) (domain lane args.size)
  then closeGap args.size body 0
  else Demand.instantiate body args

theorem sequential (body : Expr) (args : Array Expr) :
    instantiate lane body args = substArgs body args.toList := by
  rw [← Demand.sequential,instantiate]
  split
  · exact shift lane _ (by assumption)
  · rfl

theorem residual (body : Expr) (args : Array Expr) :
    Demand.answer (Mettapedia.Machines.Delayed.residual body args.toList) =
      instantiate lane body args := by
  rw [Demand.residual_eq,sequential,Demand.sequential]

end Mettapedia.Languages.Lean.Spec.HeadMachine.FreeSupport
