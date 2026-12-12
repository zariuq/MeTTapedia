module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTClassifyingCategory

/-!
# Calls returning derivations

An admitted rule is an open derivation over its ordered premises. Calling it
collects a closed derivation at each premise position. Plugging those values
into the rule is composition in the classifying category.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CertificateCalls

open Mettapedia.GSLT.LanguageDef (ValidatedCalculusLanguageDef)
open Mettapedia.GSLT.LanguageDef.CertificateGSLT
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open CategoryTheory
open CallReturn

variable {D : ValidatedCalculusLanguageDef}

abbrev Result (D : ValidatedCalculusLanguageDef) := Σ p : Pattern, Derivation D p
abbrev Code (D : ValidatedCalculusLanguageDef) := Body Pattern (Result D) Unit

def collect (goals : List Pattern) (done : DerivationList D goals → Code D) : Code D :=
  match goals with
  | [] => done .nil
  | head :: tail => .invoke head fun ⟨received, proof⟩ =>
      if eq : received = head then
        collect tail (fun children => done (.cons (eq ▸ proof) children))
      else .refuse

def ruleProgram (D : ValidatedCalculusLanguageDef) : Program Pattern (Result D) Unit RuleInstance where
  entry q i code := ∃ (goals : List Pattern) (application : RuleApplication D i goals q),
    code = collect goals (fun children => .yield ⟨q, .byRule i application children⟩)
  holds _ := False

mutual

theorem replay {goal : Pattern} (d : Derivation D goal) : ∃ log,
    Evaluation (ruleProgram D) (.call goal) ⟨goal, d⟩ log := by
  cases d with
  | byRule i application children =>
    obtain ⟨log, steps⟩ := collect_walk children
      (fun kids => .yield ⟨goal, .byRule i application kids⟩) (.yield _)
    exact ⟨.enter i :: log, .enter ⟨_, application, rfl⟩ steps⟩
termination_by structural d

private theorem collect_walk {goals : List Pattern} (children : DerivationList D goals)
    (finish : DerivationList D goals → Code D) {v : Result D} {trace}
    (last : Evaluation (ruleProgram D) (.run (finish children)) v trace) :
    ∃ log, Evaluation (ruleProgram D) (.run (collect goals finish)) v log := by
  cases children with
  | nil => exact ⟨trace, last⟩
  | cons h t =>
    obtain ⟨_, first⟩ := replay h
    obtain ⟨_, rest⟩ := collect_walk t (fun kids => finish (.cons h kids)) last
    exact ⟨_, .invoke first (by simpa [collect] using rest)⟩
termination_by structural children

end

private theorem collect_holds {goals : List Pattern} (finish : DerivationList D goals → Code D)
    {v : Result D}
    (holds : (collect goals finish).holdsIn (fun _ => False) (fun q value => value.1 = q) v) :
    ∃ children, (finish children).holdsIn (fun _ => False) (fun q value => value.1 = q) v := by
  induction goals with
  | nil => exact ⟨.nil, holds⟩
  | cons p ps ih =>
    obtain ⟨⟨received, proof⟩, eq, rest⟩ := holds
    obtain rfl : received = p := eq
    have passed : (collect ps (fun children => finish (.cons proof children))).holdsIn
        (fun _ => False) (fun q value => value.1 = q) v := by simpa using rest
    obtain ⟨children, checked⟩ := ih _ passed
    exact ⟨.cons proof children, checked⟩

theorem returned_goal {q : Pattern} {v : Result D} {log}
    (run : Walk (ruleProgram D) ⟨.call q, []⟩ log ⟨.returned v, []⟩) : v.1 = q := by
  have eval := (walk_iff _).mp run
  refine eval.sound _ (answers := fun p value => value.1 = p) ?_
  rintro p i code result ⟨goals, application, rfl⟩ holds
  obtain ⟨children, exactResult⟩ := collect_holds _ holds
  change (⟨p, .byRule i application children⟩ : Result D) = result at exactResult
  exact (congrArg Sigma.fst exactResult).symm

/-- Call an open proof with its ordered inputs. The result is literally the
    composite arrow, so repeated judgments can carry different proofs. -/
def applyArrow {source : ClassifyingContext D} {goal : Pattern}
    (f : source ⟶ ⟨[goal]⟩) : Code D :=
  collect source.judgments fun proofs =>
    .yield ⟨goal, (ClassifyingContext.closedDerivationEquiv D goal).symm
      (OpenDerivationList.ofClosed proofs ≫ f)⟩

theorem replay_arrow {premises : List Pattern} {goal : Pattern}
    (arrow : (⟨premises⟩ : ClassifyingContext D) ⟶ ⟨[goal]⟩)
    (children : DerivationList D premises) :
    let before : (⟨[]⟩ : ClassifyingContext D) ⟶ ⟨premises⟩ := OpenDerivationList.ofClosed children
    let result := (ClassifyingContext.closedDerivationEquiv D goal).symm (before ≫ arrow)
    ∃ log, Walk (ruleProgram D) ⟨.run (applyArrow arrow), []⟩ log ⟨.returned ⟨goal, result⟩, []⟩ := by
  intro before result
  obtain ⟨log, ev⟩ := collect_walk children
    (fun proofs => .yield ⟨goal, (ClassifyingContext.closedDerivationEquiv D goal).symm
      (OpenDerivationList.ofClosed proofs ≫ arrow)⟩) (.yield _)
  exact ⟨log, ev.walk _ []⟩

#print axioms replay
#print axioms returned_goal
#print axioms replay_arrow

end Mettapedia.GSLT.Compilation.Hosting.Premises.CertificateCalls
