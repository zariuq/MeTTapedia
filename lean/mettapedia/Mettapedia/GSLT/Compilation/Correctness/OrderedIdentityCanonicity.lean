module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentitySpines

/-!
# No closed Down proof in the extended declaration package

A neutral term cannot inhabit an identity type here. The only
computing constant would need a smaller neutral scrutinee at an
identity type. All rigid heads were classified from the actual
declaration table. Identity normalization then rules out a
closed proof between the two distinct constructor heads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

namespace Canonical

open TelescopeAbstraction (applyClosed)

theorem at_eliminator {A p : Term 0} {args : List (Term 0)}
    (len : args.length = 5)
    (typed : Has .nil (appSpine (.const J) (args ++ [p])) A)
    (child : ∀ {B}, Has .nil p B → Shape B) : False := by
  obtain ⟨a,tail1,eq1,len1⟩ := List.length_eq_succ_iff.mp len
  subst eq1
  obtain ⟨x,tail2,eq2,len2⟩ := List.length_eq_succ_iff.mp len1
  subst eq2
  obtain ⟨f,tail3,eq3,len3⟩ := List.length_eq_succ_iff.mp len2
  subst eq3
  obtain ⟨d,tail4,eq4,len4⟩ := List.length_eq_succ_iff.mp len3
  subst eq4
  obtain ⟨y,tail5,eq5,len5⟩ := List.length_eq_succ_iff.mp len4
  subst eq5
  have empty := List.length_eq_zero_iff.mp len5
  subst empty
  have application : Has .nil
      (applyClosed (elimTelescope U U) (elimArgs a x f d y p) (.const J)) A := by
    rw [applyClosed_elim]
    exact typed
  obtain ⟨mor,_,_⟩ := Typed.telescope_inv (S := setting) facts .nil (elimTelescope U U)
    elimBody declared.declared application
  have input : Has .nil p (.id a x y) := mor 0
  exact (child input).no_identity (Typed.isType (S := setting) input .nil)

theorem closed_shape {t : Term 0} (neu : Neutral setting.roles t) :
    ∀ {A : Term 0}, Has .nil t A → Shape A := by
  induction neu with
  | @var i =>
    exact Fin.elim0 i
  | @app f a _ ih =>
    intro A typed
    exact applied typed (fun t => ih t)
  | @fst p _ ih =>
    intro A typed
    obtain ⟨_,_,subject,_⟩ := TypedEquality.Typed.generation typed
    exact False.elim ((ih subject).no_pair (Typed.isType (S := setting) subject .nil))
  | @snd p _ ih =>
    intro A typed
    obtain ⟨_,_,subject,_⟩ := TypedEquality.Typed.generation typed
    exact False.elim ((ih subject).no_pair (Typed.isType (S := setting) subject .nil))
  | @rigid c args role =>
    intro A typed
    exact spine role typed
  | @stuck c arity inspect args kind a role len focus _ _ ih =>
    intro A typed
    have same : c = J := by
      by_contra diff
      simp [setting,TowerEliminatorModel.roles,diff] at role
    subst c
    rw [declared.role] at role
    cases role
    obtain ⟨before,after,count,actual,_,_⟩ := focus.single
    subst args
    simp only [List.length_append,List.length_cons,count] at len
    have empty : after = [] := List.length_eq_zero_iff.mp (by omega)
    subst after
    exact False.elim (at_eliminator count typed (fun t => ih t))

theorem no_neutral_identity {t A x y : Term 0} (neu : Neutral setting.roles t)
    (typed : Has .nil t (.id A x y)) : False :=
  (closed_shape neu typed).no_identity (Typed.isType (S := setting) typed .nil)

end Canonical

theorem no_closed_down (p : Term 0) : ¬ Has .nil p Down := by
  intro candidate
  obtain ⟨_,neu,typed⟩ := normal_identity .nil candidate
  exact Canonical.no_neutral_identity neu typed

#print axioms Canonical.closed_shape
#print axioms no_closed_down

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
