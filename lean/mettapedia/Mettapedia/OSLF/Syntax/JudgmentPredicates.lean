module

public import Mettapedia.GSLT.Topos.PresheafPredicateRecovery
public import Mettapedia.OSLF.Syntax.BindingPredicateFutureLogic

/-!
# Judgment predicates from a single subject

The arguments of a judgment can use the subject any number of times.
Each port has its own result sort and binder list. For a fixed binding
algebra the complete argument tuple with a free subject represents
exactly the operations from subjects to tuples that commute with every
substitution. A proof predicate on tuples pulls back along this operation.

Positive membership and Heyting negation both respect the pullback.
A separate criterion determines when absence at the current stage
already computes that negation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.JudgmentPredicates

open _root_.CategoryTheory
open BindingSubstitutionAlgebra IntrinsicScopedConditionalPresheaf FreeBindingTerms
open Mettapedia.GSLT.LanguageDef.MultiSortedClone
open Mettapedia.GSLT.Topos

universe u

variable {S : Signature} {A : BindingCloneAlgebra.Algebra.{u} S}
variable {s : S.Srt} {ports : List (MetaArity S)}

/-- A context with its typed simultaneous substitutions. -/
abbrev stage (A : BindingCloneAlgebra.Algebra.{u} S) (Γ : Ctx S) : Base A :=
  Opposite.op (ContextObject.ofList A.substitution.toClone Γ)

/-- A judgment template is an ordered tuple in the context of its subject. -/
abbrev Template (A : BindingCloneAlgebra.Algebra.{u} S) (s : S.Srt)
    (ports : List (MetaArity S)) :=
  FamilyArgs S A.substitution.Carrier ports [s]

/-- Every natural choice of judgment arguments has one such template. -/
def representation (A : BindingCloneAlgebra.Algebra.{u} S) (s : S.Srt)
    (ports : List (MetaArity S)) :
    (semanticPrograms A s ⟶ BindingOperationPresheaf.arguments A ports) ≃ Template A s ports :=
  (Iso.homCongr (programsIso A s).symm
    (Iso.refl (BindingOperationPresheaf.arguments A ports))).trans
      (yonedaEquiv (X := ContextObject.ofList A.substitution.toClone [s])
        (F := BindingOperationPresheaf.arguments A ports))

/-- The actual substitution at the subject. -/
def supply {Γ : Ctx S} (x : A.substitution.Carrier Γ s) :
    Environment S A.substitution.Carrier [s] Γ
  | _, .zero => x
  | _, .succ impossible => nomatch impossible

def observe (q : Template A s ports) :
    semanticPrograms A s ⟶ BindingOperationPresheaf.arguments A ports :=
  (representation A s ports).symm q

/-- Evaluation of the represented operation lifts the supplied subject
through the particular telescope at every port. -/
theorem observe_apply (q : Template A s ports) (X : Base A)
    (x : A.substitution.Carrier X.unop.context s) :
    (observe q).app X x = A.substitution.substituteArgs (supply (A := A) x) q := by
  change A.substitution.substituteArgs
    (fromPositions [s] (A.substitution.toClone.operationAsSingletonMorphism x)) q = _
  congr 1
  funext t i
  cases i with
  | zero => rfl
  | succ j => cases j

theorem unique_template
    (f : semanticPrograms A s ⟶ BindingOperationPresheaf.arguments A ports) :
    ∃! q : Template A s ports, ∀ (X : Base A) (x : A.substitution.Carrier X.unop.context s),
      f.app X x = A.substitution.substituteArgs (supply (A := A) x) q := by
  refine ⟨representation A s ports f, ?_, ?_⟩
  · intro X x
    rw [← observe_apply, observe, Equiv.symm_apply_apply]
  · intro q h
    apply (representation A s ports).symm.injective
    rw [Equiv.symm_apply_apply]
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    exact (observe_apply q X x).trans (h X x).symm

/-- In syntax, evaluation is the existing simultaneous capture-avoiding
substitution, including under object binders. -/
theorem terms_apply {Γ : Ctx S} (q : Template (BindingCloneAlgebra.terms S) s ports)
    (x : Term S Γ s) :
    terms.familyToSyntax S ((observe q).app (stage (BindingCloneAlgebra.terms S) Γ) x) =
      bindArgs (supply (A := BindingCloneAlgebra.terms S) x) (terms.familyToSyntax S q) := by
  exact (congrArg (terms.familyToSyntax S)
    (observe_apply q (stage (BindingCloneAlgebra.terms S) Γ) x)).trans
      (BindingCloneAlgebra.familyToSyntax_substituteArgs
        (supply (A := BindingCloneAlgebra.terms S) x) q)

abbrev Relation (A : BindingCloneAlgebra.Algebra.{u} S) (ports : List (MetaArity S)) :=
  Subfunctor (BindingOperationPresheaf.arguments A ports)

/-- Test the relation on the complete tuple. There is no assumption of
independence between the ports. -/
def holds (q : Template A s ports) (rel : Relation A ports) :
    Subfunctor (semanticPrograms A s) :=
  rel.preimage (observe q)

theorem holds_iff (q : Template A s ports) (rel : Relation A ports) (X : Base A)
    (x : A.substitution.Carrier X.unop.context s) :
    x ∈ (holds q rel).obj X ↔
      A.substitution.substituteArgs (supply (A := A) x) q ∈ rel.obj X := by
  rw [← observe_apply]
  exact Iff.rfl

theorem observe_negation (q : Template A s ports) (rel : Relation A ports) :
    holds q (rel ⇨ ⊥) = (holds q rel ⇨ ⊥) := by
  unfold holds
  rw [preimage_himp]
  rfl

/-- The reverse substitution need recover only the argument tuple.
The subject may have distinctions invisible to this judgment. -/
theorem exclusion_iff (q : Template A s ports) (X : Base A)
    (x : A.substitution.Carrier X.unop.context s) :
    (∀ rel : Relation A ports,
        x ∉ (holds q rel).obj X → x ∈ (holds q rel ⇨ ⊥).obj X) ↔
      ∀ (Y : Base A) (f : X ⟶ Y), ¬ ¬ ∃ g : Y ⟶ X,
        (BindingOperationPresheaf.arguments A ports).map g
          ((observe q).app Y ((semanticPrograms A s).map f x)) = (observe q).app X x :=
  PredicateRecovery.observed_exclusion_iff (observe q) x

private theorem closing
    (available : ∀ t : S.Srt, ¬ ¬ Nonempty (A.substitution.Carrier [] t)) :
    ∀ Γ : Ctx S, ¬ ¬ Nonempty (Environment S A.substitution.Carrier Γ [])
  | [], missing => missing ⟨fun _ i => nomatch i⟩
  | t :: Γ, missing => by
    apply available t
    rintro ⟨value⟩
    apply closing available Γ
    rintro ⟨env⟩
    apply missing
    refine ⟨?_⟩
    intro r i
    cases i with
    | zero => exact value
    | succ j => exact env r j

theorem empty_endo (e : stage A [] ⟶ stage A []) : e = 𝟙 _ := by
  apply Quiver.Hom.unop_inj
  funext i
  exact Fin.elim0 i

/-- At a closed subject, the uniform criterion over arbitrary relations
is exactly double-negated availability of a closed value of every sort.
A sort can obstruct the test even if none of its ports mentions the sort.
Finite contexts let us prove sufficiency without choosing global defaults. -/
theorem closed_exclusion_iff (q : Template A s ports) (x : A.substitution.Carrier [] s) :
    (∀ rel : Relation A ports,
        x ∉ (holds q rel).obj (stage A []) →
        x ∈ (holds q rel ⇨ ⊥).obj (stage A [])) ↔
      ∀ t : S.Srt, ¬ ¬ Nonempty (A.substitution.Carrier [] t) := by
  refine (exclusion_iff q (stage A []) x).trans ?_
  constructor
  · intro recover t absent
    let f : stage A [] ⟶ stage A [t] :=
      Quiver.Hom.op (show (stage A [t]).unop ⟶ (stage A []).unop from fun i => Fin.elim0 i)
    apply recover (stage A [t]) f
    rintro ⟨g, _⟩
    exact absent ⟨g.unop (0 : Fin 1)⟩
  · intro available Y f missing
    apply closing (A := A) available Y.unop.context
    rintro ⟨env⟩
    let g : Y ⟶ stage A [] :=
      Quiver.Hom.op (show (stage A []).unop ⟶ Y.unop from
        fun i => env _ (varOfIdx Y.unop.context i))
    apply missing
    refine ⟨g, ?_⟩
    have recover (value : (semanticPrograms A s).obj (stage A [])) :
        (BindingOperationPresheaf.arguments A ports).map g
          ((observe q).app Y ((semanticPrograms A s).map f value)) =
            (observe q).app (stage A []) value := by
      rw [NatTrans.naturality_apply, ← Functor.map_comp_apply, empty_endo (f ≫ g),
        Functor.map_id_apply]
    exact recover x

end Mettapedia.OSLF.Binding.JudgmentPredicates
