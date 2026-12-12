module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCS

/-!
# The criteria of the class, decided

The two criteria on the reactions of a presentation with a syntactic similarity
(`Presentation.admissible_of_syntactic`) are decided by evaluation.

* **Headedness is decidable** (`BagFormer.decidableHeaded`), by inspection of the head of the term, when the formers
  of the soup sort have decidable equality.
* The criterion on unknowns (every unknown a made member mentions is rigid in a taken member) compares the computed
  lists `mentioned` and `rigidUnknowns`: it is decided when the unknowns of the reaction have decidable equality.
* Positive examples: both criteria at the two reactions of prefix CCS, by evaluation (`Ccs.react_criteria`,
  `Ccs.tau_criteria`). Negative example: the reaction that takes the unit is not headed, by evaluation
  (`Ccs.idle_not_headed`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

variable {S : Signature}

/-- **Headedness is decidable**: a term is headed by a former other than the bag and the unit exactly when its head
is a former, and that former is neither. -/
instance BagFormer.decidableHeaded (B : BagFormer S) [DecidableEq (S.Op B.proc)] {V : Type}
    {D : V → MetaArity S} (t : Term (signature S D) [] B.proc) : Decidable (B.Headed t) :=
  match t with
  | .var v => nomatch v
  | .op (.inl o) args =>
      if isBag : o = B.bag then
        isFalse fun ⟨_, _, same, notBag, _⟩ =>
          notBag ((Sum.inl.inj (Term.op.inj same).1).symm.trans isBag)
      else if isUnit : o = B.unit then
        isFalse fun ⟨_, _, same, _, notUnit⟩ =>
          notUnit ((Sum.inl.inj (Term.op.inj same).1).symm.trans isUnit)
      else isTrue ⟨o, args, rfl, isBag, isUnit⟩
  | .op (.inr _) _ => isFalse fun ⟨_, _, same, _, _⟩ => by cases (Term.op.inj same).1

namespace Ccs

instance decEqProcOp : DecidableEq (Op Srt.proc) := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => nomatch h)

instance : DecidableEq (sig.Op former.proc) := inferInstanceAs (DecidableEq (Op Srt.proc))

/-- **Both criteria hold at the reaction of a prefix and its complement**, by evaluation. -/
theorem react_criteria : (∀ t ∈ react.take, former.Headed t) ∧
    ∀ u ∈ react.make, ∀ i ∈ mentioned u, ∃ t ∈ react.take, i ∈ rigidUnknowns t := by decide

/-- **Both criteria hold at the reaction of the silent prefix**, by evaluation. -/
theorem tau_criteria : (∀ t ∈ tau.take, former.Headed t) ∧
    ∀ u ∈ tau.make, ∀ i ∈ mentioned u, ∃ t ∈ tau.take, i ∈ rigidUnknowns t := by decide

/-- **The reaction that takes the unit is not headed**, by evaluation. -/
theorem idle_not_headed : ¬ ∀ t ∈ idle.take, former.Headed t := by decide

end Ccs

#print axioms BagFormer.decidableHeaded
#print axioms Ccs.react_criteria
#print axioms Ccs.tau_criteria
#print axioms Ccs.idle_not_headed

end Mettapedia.GSLT.Compilation.Hosting.Soup
