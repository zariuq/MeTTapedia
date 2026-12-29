module

public import Mettapedia.OSLF.Syntax.DeepPositionClasses
public import Mettapedia.OSLF.Syntax.BalancedEquationControls

/-!
# Positions inside binders and modulo associativity

The outer-scope derivative keeps a closed subterm under a binder and
rejects extraction of a variable bound there. Even with balanced
equations, reassociation can expose a genuine new factorization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DeepPositions.Controls

section Binder

open BinderControl

theorem deep_returned :
    deepPosition ∈ positions lamc ∧ deepPosition ∉ deriv lamc ∧ (positions lamc).length = 2 :=
  ⟨complete lamc deepPosition,deepPosition_not_enumerated,by decide +kernel⟩

def lam {Γ : Ctx lsig} (body : Term lsig (.tm :: Γ) .tm) : Term lsig Γ .tm :=
  .op .lam (.cons body .nil)

def twiceClosed : Term lsig [] .tm := lam (lam (.op .cst .nil))
def twiceOuter : Term lsig [] .tm := lam (lam (.var (.succ .zero)))
def twiceInner : Term lsig [] .tm := lam (lam (.var .zero))

/-- The subterm in the second example depends on the outer binder.
In the third the inner abstraction as a whole is a closed subterm. -/
theorem nested :
    (positions appcc).length = 3 ∧ (positions twiceClosed).length = 3 ∧
    (positions twiceOuter).length = 1 ∧ (positions twiceInner).length = 2 := by
  decide +kernel

theorem bound_refused :
    here? (S := lsig) (Γ := []) (s := Srt1.tm) (bs := [Srt1.tm])
      (head := .var .zero) (.nil : Args lsig [] [])
      (rootPosition (.var .zero : Term lsig [.tm] .tm)) = none := by
  rfl

end Binder

namespace Rho

open RhoPayloadPresentation Occurrences

theorem input_prefix :
    (positions (inpT (freeT "a") nilT : Term sig [] .pr)).length = 3 ∧
    (positions (inpT (freeT "a") (.var .zero) : Term sig [] .pr)).length = 2 := by
  decide +kernel

abbrev vars : Ctx sig := [.pr,.pr,.pr]

def x : Term sig vars .pr := .var .zero
def y : Term sig vars .pr := .var (.succ .zero)
def z : Term sig vars .pr := .var (.succ (.succ .zero))

def factor := parT x y
def outer : Term sig (.pr :: vars) .pr := parT (.var .zero) (weaken z)
def grouped := parT factor z
def regrouped := parT x (parT y z)

abbrev mark {Γ : Ctx sig} {s : Srt} (t : Term sig Γ s) : TermQ equations Γ s :=
  Quotient.mk _ t

def uses {s : Srt} (t : Term sig vars s) : ℕ × ℕ × ℕ :=
  (countVar .zero t,countVar (.succ .zero) t,countVar (.succ (.succ .zero)) t)

/-- These are occurrence vectors of the candidate redexes. They distinguish
the two paired variables from every subtree of the other association. -/
theorem inventory :
    (positions regrouped).map (fun p => uses p.redex) =
      [(1,1,1),(1,0,0),(0,1,1),(0,1,0),(0,0,1)] := by
  decide +kernel

theorem grouped_has_pair : ListedAt grouped (mark outer) (mark factor) :=
  listedAt_plug outer factor (by decide +kernel)

/-- Even allowing equivalent replacements for both factors does not
produce the pair in the right-associated representative. -/
theorem regrouped_misses_pair : ¬ ListedAt regrouped (mark outer) (mark factor) := by
  rintro ⟨K,r,plug,one,listed,_,eq⟩
  have reached : uses r ∈ (positions regrouped).map (fun p => uses p.redex) :=
    List.mem_map_of_mem (f := fun p => uses p.redex) listed
  have same : EqClosure equations r factor := Quotient.exact eq
  have equal : uses r = uses factor := by
    simp only [uses,count_eq Occurrences.Controls.rho _ same]
  rw [inventory,equal] at reached
  exact (by decide +kernel :
    uses factor ∉ [(1,1,1),(1,0,0),(0,1,1),(0,1,0),(0,0,1)]) reached

/-- The class still has the pair. The exact quotient test recovers it. -/
theorem regrouped_class_has_pair :
    Listed (mark regrouped) (mark outer) (mark factor) ∧
    holeCountQ Occurrences.Controls.rho (mark outer) = 1 ∧
    instQ (mark outer) (mark factor) = mark regrouped := by
  have listed : Listed (mark regrouped) (mark outer) (mark factor) :=
    ⟨grouped,Quotient.sound (parT_assoc x y z),grouped_has_pair⟩
  exact ⟨listed,(listed_iff Occurrences.Controls.rho _ _ _).mp listed⟩

end Rho
end Mettapedia.OSLF.Binding.DeepPositions.Controls
