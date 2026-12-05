import Mettapedia.GSLT.Compilation.EvaluationLocalWordUniquePublication
import Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery

/-! # A unique finite publication at every guest allowance

An operand selected by the module reader is a proper subterm, including
the open body selected inside a binder. Substitution can grow the subject;
only contractions pay from the guest allowance.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Control.Sestoft (Term)
open Control.LocalStrategy (Place)
open Payload (publicObject)
open PortRules (cells)
open SetExecution (rounds consequence)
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

/-- Finite publication exists without an input source derivation or a
next-redex witness. A repeated configuration is unnecessary. -/
theorem native_delivers {mode text} (image : Frames.CheckedReading mode text) {start : Pattern}
    (well : Term image.functionLast start) (budget : Nat) :
    ∃ b v hist j, observation b v hist ∈ rounds (consequence (code := image.installed.rows))
      {startRow mode.key start budget} j := by
  obtain ⟨w,r,run⟩ := source_delivers image.source well budget
  obtain ⟨events,_,published⟩ := NativeControl.Runs.budget_publication image well run
  cases r with
  | answer v => exact ⟨false,publicObject v,cells events.reverse,published⟩
  | pending t e => exact ⟨true,publicObject t,cells events.reverse,published.2⟩

theorem exactly_one {lib doc mode name text image} (checked : Frames.verifyReading lib doc mode name text = .ok image)
    {start : Pattern} (well : Term image.functionLast start) (budget : Nat) :
    ∃! obs : Bool × Atom × Atom, ∃ j, observation obs.1 obs.2.1 obs.2.2 ∈ rounds
      (consequence (code := image.installed.rows)) {startRow mode.key start budget} j := by
  obtain ⟨b,v,h,j,seen⟩ := native_delivers image well budget
  refine ⟨(b,v,h),⟨j,seen⟩,?_⟩
  rintro ⟨c,u,g⟩ ⟨k,other⟩
  obtain ⟨rfl,rfl,rfl⟩ := unique_publication checked well other seen
  rfl

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
