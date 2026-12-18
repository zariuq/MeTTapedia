module

public import Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarationsSyntax
public import Mettapedia.GSLT.LanguageDef.DependentSignatures
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveRegularity

/-!
# Implicit function arguments in dependent signatures

An omitted body of a bracketed argument opens one local place per product.
A field declared with an arrow alone keeps the supplied function value.
Each place is introduced *inside* the caller's context. A name already
bound at the call is weakened over the new variables. Its meaning is
independent of how many other binders surround this occurrence.

Application of an expanded function contracts by ordinary β reduction.
No η conversion principle is required of the theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentArguments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive (Typing Judgment UniverseRegularity)

variable {H : Type} {n m : Nat}

open Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations (Operation Argument)
open Mettapedia.GSLT.LanguageDef.DependentSignatures (Profile)

def arity : {n : Nat} → Tm H n → Nat
  | _,.pi _ result => arity result + 1
  | _,_ => 0

def expand : {n : Nat} → Nat → Tm H n → Tm H n
  | _,0,t => t
  | _,k+1,t => .lam (expand k (.app (rename wk t) (.var 0)))

theorem substitute (σ : Sub H n m) (k : Nat) (f : Tm H n) :
    subst σ (expand k f) = expand k (subst σ f) := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
    simp only [expand,subst,ih,subst_liftSub_wk,liftSub_zero]

theorem move (ρ : Ren n m) (k : Nat) (f : Tm H n) :
    rename ρ (expand k f) = expand k (rename ρ f) := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
    simp only [expand,rename,ih,rename_comp]
    rfl

theorem next (R : Rules H) (k : Nat) (f x : Tm H n) :
    Step R.headEq (.app (expand (k+1) f) x) (expand k (.app f x)) R.computation := by
  have act : inst0 x (expand k (.app (rename wk f) (.var 0))) = expand k (.app f x) := by
    rw [inst0,substitute]
    change expand _ (.app (inst0 x (rename wk f)) x) = _
    rw [inst0_rename_wk]
  rw [← act,expand]
  exact .betaPi _ _

/-- Instantiating the weakened family at the newest variable restores
the original codomain and all of its older dependencies. -/
theorem restore (result : Tm H (n+1)) :
    inst0 (.var 0) (rename (liftRen wk) result) = result := by
  have same : (fun i : Fin (n+1) => subst0 (.var 0 : Tm H (n+1)) (liftRen wk i)) = ids := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [inst0,subst_rename,same,subst_ids]

theorem typed {R : Rules H} {Γ : Ctx H n} {f A : Tm H n} {u : H}
    (term : Typing R Γ f A) (formed : Typing R Γ A (.head u)) (level : R.isUniverse u)
    {k : Nat} (fits : k ≤ arity A) : Typing R Γ (expand k f) A := by
  induction k generalizing n u with
  | zero => exact term
  | succ k ih =>
    cases A <;> simp [arity] at fits
    rename_i domain result
    obtain ⟨_,_,_,_,_,codomain,valid,_⟩ := formed.piFormation
    have lifted : Typing R (.snoc Γ domain) (rename wk f)
        (.pi (rename wk domain) (rename (liftRen wk) result)) :=
      term.weaken (extension := domain)
    have applied := Typing.appElim lifted (Typing.var 0)
    rw [restore] at applied
    exact .lamIntro formed level (ih applied codomain valid fits)

/-- Only a declaration that opens locals receives an implicit body.
Compute the width before substituting the preceding fields. A caller
may instantiate a sort by a product without binding a new variable. -/
def width (a : Argument) (A : Tm H n) : Nat :=
  if a.locals.isEmpty then 0 else arity A

def widths (operations : List Operation) (label : String) (p : Profile H) : List Nat :=
  let args := ((operations.find? (·.name == label)).map (·.arguments)).getD []
  List.ofFn fun i : Fin p.arity =>
    ((args[i.val]?).map (fun a => width a (p.arguments.lookup i.rev))).getD 0

theorem supplied (a : Argument) (A f : Tm H n) :
    expand (width a A) f = if a.locals = [] then f else expand (arity A) f := by
  cases h : a.locals <;> simp [width,h,expand]

theorem arity_subst (A : Tm H n) (σ : Sub H n m) : arity A ≤ arity (subst σ A) := by
  induction A generalizing m <;> simp [arity,subst, *]

/-- Every originally declared opening is still legal in an instance.
A newly introduced product in the result cannot change the call. -/
theorem supply_typed (a : Argument) (A : Tm H n) (σ : Sub H n m)
    {R : Rules H} {Γ : Ctx H m} {f : Tm H m} {u : H}
    (term : Typing R Γ f (subst σ A)) (formed : Typing R Γ (subst σ A) (.head u))
    (level : R.isUniverse u) : Typing R Γ (expand (width a A) f) (subst σ A) := by
  apply typed term formed level
  rw [width]
  split
  · exact Nat.zero_le _
  · exact arity_subst _ _

theorem supply_substitute (a : Argument) (A f : Tm H n) (σ : Sub H n m) :
    subst σ (expand (width a A) f) = expand (width a A) (subst σ f) :=
  substitute ..

#print axioms supplied
#print axioms arity_subst
#print axioms supply_typed
#print axioms supply_substitute

theorem judgment {R : Rules H} {Γ : Ctx H n} {f A : Tm H n}
    (regular : UniverseRegularity R) (term : Judgment R Γ f A) :
    Judgment R Γ (expand (arity A) f) A := by
  obtain ⟨_,level,formed⟩ := term.regularity regular
  exact ⟨term.context,typed term.typing formed.typing level (Nat.le_refl _)⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentArguments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentArguments.substitute
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentArguments.move
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentArguments.next
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentArguments.judgment
