module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode

/-!
# Comparing typed readings of declarations

The comparison checks the sort declarations before comparing their dependent
signatures. A scheme's ordered list of parameters fixes the types of its
fields. A changed binder, term, conclusion or hypothesis changes the reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode
open Parametric

deriving instance DecidableEq for Judgment
deriving instance DecidableEq for Goal

mutual
  def hypothesisEq {S} [DecidableEq S] (p q : Hypothesis S) : Decidable (p = q) := by
    cases p <;> cases q
    case call.call => simp only [Hypothesis.call.injEq]; infer_instance
    case fresh.fresh _ _ a _ _ b =>
      letI := hypothesesEq a b
      simp only [Hypothesis.fresh.injEq]; infer_instance
    case assuming.assuming _ a _ b =>
      letI := hypothesesEq a b
      simp only [Hypothesis.assuming.injEq]; infer_instance
    case proving.proving => simp only [Hypothesis.proving.injEq]; infer_instance
    case absent.absent => simp only [Hypothesis.absent.injEq]; infer_instance
    case each.each _ _ a _ _ b =>
      letI := hypothesisEq a b
      simp only [Hypothesis.each.injEq]; infer_instance
    all_goals exact isFalse (by intro h; cases h)
  termination_by structural p

  def hypothesesEq {S} [DecidableEq S] (ps qs : List (Hypothesis S)) : Decidable (ps = qs) := by
    cases ps <;> cases qs
    case nil.nil => exact isTrue rfl
    case cons.cons p ps q qs =>
      letI := hypothesisEq p q
      letI := hypothesesEq ps qs
      simp only [List.cons.injEq]; infer_instance
    all_goals exact isFalse (by intro h; cases h)
  termination_by structural ps
end

instance {S} [DecidableEq S] : DecidableEq (Hypothesis S) := hypothesisEq

deriving instance DecidableEq for Rule

/-- A telescope comparison fixes the parameter names before comparing
the dependent bodies. Its proof of distinctness carries no extra data. -/
def byTelescope {A : Type} {B : List String → Type}
    (eq : ∀ xs, DecidableEq (B xs)) (write : A → Sigma B)
    (injective : Function.Injective write) : DecidableEq A :=
  fun p q =>
    letI : ∀ xs, DecidableEq (B xs) := eq
    decidable_of_iff (write p = write q) injective.eq_iff

def schemeEq {H : Sorts} {F : Type → Type} (eq : ∀ xs, DecidableEq (F (InScope H xs))) :
    DecidableEq (Scheme H F) :=
  byTelescope (B := fun xs => F (InScope H xs)) eq (fun p => ⟨p.names,p.body⟩) (by
    rintro ⟨xs,dx,p⟩ ⟨ys,dy,q⟩ h
    cases h
    rfl)

def writtenEq {F : Type → Type} (eq : ∀ xs, DecidableEq (F (SortExpr (Parameter xs)))) :
    DecidableEq (ParametricDeclarations.Written F) :=
  byTelescope (B := fun xs => F (SortExpr (Parameter xs))) eq (fun p => ⟨p.names,p.body⟩) (by
    rintro ⟨xs,dx,p⟩ ⟨ys,dy,q⟩ h
    cases h
    rfl)

instance {H} : DecidableEq (Scheme H Constructor) := schemeEq (fun _ => inferInstance)
instance {H} : DecidableEq (Scheme H Judgment) := schemeEq (fun _ => inferInstance)
instance {H} : DecidableEq (Scheme H Rule) := schemeEq (fun _ => inferInstance)

instance : DecidableEq (ParametricDeclarations.Written Constructor) := writtenEq (fun _ => inferInstance)
instance : DecidableEq (ParametricDeclarations.Written Judgment) := writtenEq (fun _ => inferInstance)
instance : DecidableEq (ParametricDeclarations.Written Rule) := writtenEq (fun _ => inferInstance)

deriving instance DecidableEq for Declarations
deriving instance DecidableEq for Context

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode
