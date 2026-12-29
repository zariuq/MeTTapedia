module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingLaws
public import Mettapedia.Languages.Lean.Spec.Versions.BinaryDigits

/-!
# Changing a proof argument at the head of an application

An application returning data cannot have a proposition-valued
function type. Thus the product domains used by two calls to the
same function are connected along the supplied arguments. When
the first argument is a proof, the two calls agree for every common
suffix. In particular a selector whose two verified equations choose
different inputs would identify every pair of those inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {x y A B : Expr}
    {P : Name → Prop}

open Revision.BinaryDigits (choose)

variable {v w f R T S : Expr} {xs : List Expr}
    (ok : Generation t s) (laws : ShapeLaws t U s P)
    (ctx : Entered .introduced U P t s Γ)
include ok laws ctx

theorem ShapeLaws.data_function (arg : Revision.Derives t U s Γ v v A)
    (result : Path t U s Γ (B.inst v) T) (data : ¬ Proposition t U s Γ T) :
    ¬ Proposition t U s Γ (.forallE A B) :=
  fun prop => data (laws.levels.proposition ok ctx (Proposition.apply ok laws.inversion ctx prop arg) result)

variable (proofs : ProofRecords t)
include proofs

theorem ShapeLaws.proof_argument (small : Proposition t U s Γ R)
    (typed : Revision.Derives t U s Γ v v R) (data : ¬ Proposition t U s Γ T)
    (left : Revision.Derives t U s Γ ((Expr.app f v).appN xs) ((Expr.app f v).appN xs) T)
    (right : Revision.Derives t U s Γ ((Expr.app f w).appN xs) ((Expr.app f w).appN xs) S) :
    Revision.Derives t U s Γ ((Expr.app f v).appN xs) ((Expr.app f w).appN xs) T := by
  induction xs using List.reverseRecOn generalizing T S with
  | nil =>
    obtain ⟨_,_,fn,arg,result⟩ := ok.application ctx left
    obtain ⟨_,_,other,value,_⟩ := ok.application ctx right
    have product := (laws.compare ok proofs ctx fn other).resolve_right
      (fun pair => laws.data_function ok ctx arg result data pair.1)
    have cast := (laws.domain ctx product).symm.cast value
    have proofType := (laws.compare ok proofs ctx typed arg).elim
      (fun path => laws.levels.proposition ok ctx small path) And.right
    exact result.cast (.appDF fn (.proofIrrel proofType arg cast))
  | append_singleton ys a ih =>
    simp only [Expr.appN_append] at left right ⊢
    obtain ⟨_,_,fn,arg,result⟩ := ok.application ctx left
    obtain ⟨_,_,other,_,_⟩ := ok.application ctx right
    have proper := laws.data_function ok ctx arg result data
    exact result.cast (.appDF (ih proper fn other) arg)

theorem ShapeLaws.proof_answers (small : Proposition t U s Γ R)
    (typed : Revision.Derives t U s Γ v v R)
    (left : Revision.Derives t U s Γ ((Expr.app f v).appN xs) x T)
    (right : Revision.Derives t U s Γ ((Expr.app f w).appN xs) y T) :
    Revision.Derives t U s Γ x y T := by
  by_cases prop : Proposition t U s Γ T
  · exact .proofIrrel prop (left.symm.trans left) (right.symm.trans right)
  have both := laws.proof_argument ok ctx proofs small typed prop (left.trans left.symm)
    (right.trans right.symm)
  exact (left.symm.trans both).trans right

def Identifies (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (A : Expr) :=
  ∀ ⦃x y⦄, Revision.Derives t U s Γ x x A → Revision.Derives t U s Γ y y A →
    Revision.Derives t U s Γ x y A

theorem ShapeLaws.selector (small : Proposition t U s Γ R)
    (typed : Revision.Derives t U s Γ v v R)
    (first : ∀ {x y}, Revision.Derives t U s Γ x x A → Revision.Derives t U s Γ y y A →
      Revision.Derives t U s Γ (choose f w x y) x A)
    (second : ∀ {x y}, Revision.Derives t U s Γ x x A → Revision.Derives t U s Γ y y A →
      Revision.Derives t U s Γ (choose f v x y) y A) : Identifies t U s Γ A := by
  intro x y tx ty
  exact (laws.proof_answers ok ctx proofs (f := f) (w := w) (xs := [x,y]) small typed
    (second tx ty) (first tx ty)).symm

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
