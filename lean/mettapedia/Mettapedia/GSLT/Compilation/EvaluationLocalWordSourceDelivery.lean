module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordProgress
public import Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery

/-! # Source delivery for qualified lambda strategies

The named visit descends to a proper subterm, including the body of a
binding operand. This rank and the guest allowance give finite delivery
without a physical reader or an emitted program.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.Sestoft (Term)
open Control.LocalStrategy (Place)
open SestoftAgreement (Active)

theorem field_smaller (p : Program) (t : Pattern) (f : String) (x : Place Pattern)
    (read : p.interface.locate t f = some x) : sizeOf x.child < sizeOf t := by
  obtain ⟨placed,found,rfl⟩ := Option.map_eq_some_iff.mp read
  change place p.presentation t f = some placed at found
  cases t with
  | apply h args =>
    cases pars : (Control.AuthoredEvaluation.Named.parameters p.presentation h).toOption with
    | none => simp [place,pars] at found
    | some ps =>
      cases selected : Control.LocalStrategy.namedSlot ps f with
      | none => simp [place,pars,selected] at found
      | some slot =>
        by_cases within : slot.val < args.length
        · simp only [place,pars,selected,bind,Option.bind_some,dite_eq_left within] at found
          have lt := List.sizeOf_lt_of_mem (List.getElem_mem (l := args) within)
          have whole : sizeOf args < sizeOf (Pattern.apply h args) := by simp only [Pattern.apply.sizeOf_spec]; omega
          split at found
          · cases found; exact lt.trans whole
          all_goals
            split at found <;> try contradiction
            rename_i eq
            cases found
            rw [eq] at lt
            first | (simp only [Pattern.lambda.sizeOf_spec] at lt; dsimp; omega) |
                    (simp only [Pattern.multiLambda.sizeOf_spec] at lt; dsimp; omega)
        · simp [place,pars,selected,within] at found
  | bvar | fvar | lambda | multiLambda | subst | collection => contradiction

theorem source_delivers {mode s} (source : SestoftAgreement.Verified mode s) {t : Pattern} (well : Term s t) (fuel : Nat) :
    ∃ w result, Control.LocalStrategy.Budget.Run source.program.interface fuel
      (.search (.eval (kind := mode.key) t .nil)) w result :=
  Control.LocalStrategy.Budget.delivers (SestoftAgreement.total source.laws) sizeOf (field_smaller _)
    (show Active source.program mode.key from ⟨mode,rfl,source.availableKey⟩) well fuel

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
