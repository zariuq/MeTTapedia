module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.NamedPermutation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationCheckedTelescopePrograms

/-!
# An interpretation of a reordered dependent constructor

A source operation can itself be passed as a higher-order operand.
Its image abstracts the source fields and applies the receiving
constructor to the selected arguments. A fully applied occurrence
can permute the actual operands directly. The two calculations agree
by a replayable beta derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive (DeclarationSpine)

variable {H : Type} {p q r : Profile H} {n m : Nat}

namespace TelescopePermutation

open TelescopeAbstraction FormationCheckedTelescopePrograms

/-- Lists in the surface syntax use lexical order. The permutation
is indexed by telescope variables, in the opposite direction. -/
def reorder {α : Type} (positions : Fin n ≃ Fin m) (xs : List α) : Option (List α) :=
  if size : xs.length = n then
    some (List.ofFn fun i : Fin m => xs.get ((positions.symm i.rev).rev.cast size.symm))
  else none

private theorem atIndex {α : Type} (σ : Fin n → α) (i : Fin n) :
    (List.ofFn σ).get (i.cast List.length_ofFn.symm) = σ i := by
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  rfl

theorem supplied {α : Type} (positions : Fin n ≃ Fin m) {xs ys : List α}
    (seen : reorder positions xs = some ys) :
    xs.length = n ∧ ys.length = m ∧
      ∀ i : Fin m, ys[i.rev.val]? = xs[(positions.symm i).rev.val]? := by
  unfold reorder at seen
  split at seen
  · rename_i h
    obtain rfl := Option.some.inj seen
    refine ⟨h,List.length_ofFn,fun i => ?_⟩
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.rev.isLt),
      List.getElem?_eq_getElem (by rw [h]; exact (positions.symm i).rev.isLt)]
    exact congrArg some ((atIndex (fun j : Fin m =>
      xs.get ((positions.symm j.rev).rev.cast h.symm)) i.rev).trans
      (by rw [Fin.rev_rev]; rfl))
  · contradiction

theorem successive {α : Type} {k : Nat} (f : Fin n ≃ Fin m) (g : Fin m ≃ Fin k)
    (xs : List α) :
    (reorder f xs).bind (reorder g) = reorder (f.trans g) xs := by
  unfold reorder
  by_cases size : xs.length = n
  · simp only [dite_eq_left size,Option.bind_some,List.length_ofFn,dite_true]
    apply congrArg some
    apply congrArg List.ofFn
    funext j
    rw [atIndex,Fin.rev_rev]
    rfl
  · simp [size]

variable (f : TelescopePermutation p q)

def body (name : DeclName) : Tm H p.arity :=
  q.apply (.const name) (f.move ids)

def abstraction (name : DeclName) :=
  closeTerm p.arguments (f.body name)

theorem specialized (name : DeclName) (σ : Sub H p.arity n) :
    subst σ (f.body name) = q.apply (.const name) (f.move σ) := by
  rw [body,Profile.apply,applyClosed_subst]
  rfl

theorem reduction (name : DeclName) (σ : Sub H p.arity n) :
    BetaSteps (p.apply (liftClosed (f.abstraction name)) σ)
      (q.apply (.const name) (f.move σ)) := by
  rw [← f.specialized]
  exact applyClosed_beta p.arguments σ (f.body name)

theorem replay [DecidableEq H] (name : DeclName) (σ : Sub H p.arity n) :
    (applicationCode p.arguments σ (f.body name)).check (fun _ _ => False) noRoot
      (p.apply (liftClosed (f.abstraction name)) σ)
      (q.apply (.const name) (f.move σ)) = true := by
  rw [← f.specialized]
  exact applicationCode_checked p.arguments σ (f.body name)

theorem typed_body {R : Rules H} {name : DeclName}
    (symbol : DeclarationSpine R p.arguments (.const name) (liftClosed q.type)) :
    FormationSensitive.Typing R p.arguments (f.body name) p.result := by
  have identitySubstitution : FormationSensitive.CtxMor R p.arguments p.arguments ids := by
    intro i
    rw [subst_ids]
    exact .var i
  have typing := (f.application symbol identitySubstitution).typing
  rwa [subst_ids] at typing

theorem typed_abstraction {R : Rules H} {name : DeclName}
    (universes : FormationSensitive.UniverseRegularity R)
    (joins : ∀ {u v}, R.isUniverse u → R.isUniverse v →
      ∃ w, R.isUniverse w ∧ R.join u v w)
    (context : FormationSensitive.ContextFormation R p.arguments)
    (symbol : DeclarationSpine R p.arguments (.const name) (liftClosed q.type)) :
    FormationSensitive.Typing R .nil (f.abstraction name) p.type :=
  FormationCheckedTelescopePrograms.close_typed universes joins context (f.typed_body symbol)

theorem displayed (σ : Sub H p.arity n) :
    reorder f.slots (List.ofFn fun i => σ i.rev) =
      some (List.ofFn fun j => f.move σ j.rev) := by
  unfold reorder
  rw [dite_eq_left List.length_ofFn]
  apply congrArg some
  apply congrArg List.ofFn
  funext j
  rw [atIndex,Fin.rev_rev]
  rfl

end TelescopePermutation

end Mettapedia.GSLT.LanguageDef.DependentSignatures

#print axioms Mettapedia.GSLT.LanguageDef.DependentSignatures.TelescopePermutation.typed_abstraction
#print axioms Mettapedia.GSLT.LanguageDef.DependentSignatures.TelescopePermutation.replay
