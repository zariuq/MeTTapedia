module

public import Mettapedia.OSLF.NativeTypes.Product.RhoQueries
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedDepth

/-!
# Completeness of finite spatial queries at the ρ entry point

A formula within the stated fragment and budget gets either a positive
or a negative answer on every admitted element, at any positive premise
fuel. This includes arbitrary nesting of plain communication modalities,
decompositions, singleton presentations, constructors and type tests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open GeneratedLogic

namespace GeneratedLogic.Rho

/-- Every interpreted reduct of an admitted canonical state is itself an
admitted, closed process. The listing thus never suspends for plain steps. -/
theorem listsSuccessors (env : RelationEnv) (extra : ℕ) :
    PresentedDescent.ListsSuccessors (formsAt env extra) := by
  intro l t supported good fixed
  change domain t = true at good
  change (formsAt env extra).canon t = t at fixed
  have state {p} (admitted : domain p = true) : isStateBool p = true :=
    isStateBool_of_isState ⟨closed_of_admitted admitted, (lexCanonical env).object admitted⟩
  let entries := (listedAt env rhoCalc (extra + 1) List.singleton t reading.rules).filter
    (fun entry => l.admits entry.1)
  have valid : ∀ entry ∈ entries, domain entry.2 = true := by
    intro entry kept
    obtain ⟨source,mem,step⟩ := mem_listedAt.mp (List.mem_filter.mp kept).1
    have same : source = t := List.mem_singleton.mp mem
    subst source
    have reduced := (ruleValid_of_mem_ruleSteps step).2
    exact domain_of_process (process_of_step (process_of_rhoStep good reduced) reduced)
  refine ⟨entries.map Prod.snd,?_,?_⟩
  · have all : entries.all (fun e => isStateBool e.2 && domain e.2) = true :=
      List.all_eq_true.mpr (fun e h => Bool.and_eq_true_iff.mpr ⟨state (valid e h), valid e h⟩)
    have enough : enoughAt env rhoCalc (extra + 1) List.singleton t reading.rules = true := rfl
    have shown : (List.singleton t).all (fun p => domain p && (formsAt env extra).canon p == t) = true := by
      simp [List.singleton,good,fixed]
    simp only [ownSuccessors,supported,canonicalList.listedOwn,fixed]
    change (if isStateBool t then
              if domain t && enoughAt env rhoCalc (extra + 1) List.singleton t reading.rules &&
                  (List.singleton t).all (fun p => domain p && (formsAt env extra).canon p == t) then
                if entries.all (fun e => isStateBool e.2 && domain e.2) then some (entries.map Prod.snd)
                else none
              else none
            else some []) = _
    rw [state good,good,enough,shown,all]
    rfl
  · intro p mem
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp mem
    exact valid e h

/-- Syntactic coverage of a question at the supplied budget. -/
def within : ℕ → Formula 0 → Bool :=
  PresentedDescent.within domain (fun t => decide (t ∈ elementTypes)) plainLabel

/-- A sufficient budget for this formula on every admitted element. -/
def depth? : Formula 0 → Option ℕ :=
  PresentedDescent.depth? domain (fun t => decide (t ∈ elementTypes)) plainLabel

theorem within_of_depth {f : Formula 0} {depth budget : ℕ} (size : depth? f = some depth)
    (enough : depth ≤ budget) : within budget f = true :=
  (PresentedDescent.within_iff _ _ _ _ _).mpr ⟨depth,size,enough⟩

theorem deciderAt_complete (env : RelationEnv) (extra budget : ℕ) {f : Formula 0} {t : Pattern}
    (supported : within budget f = true) (admitted : domain t = true) :
    ∃ b, (deciderAt env extra budget).decide f t = some b ∧
      ((referenceStructure env rhoCalc reading).sat Env.closed f t ↔ b = true) :=
  PresentedDescent.decider_complete (formsAt env extra) (listing env) (listsSuccessors env extra)
    budget supported admitted

end GeneratedLogic.Rho

namespace Product

private theorem settles {env : RelationEnv} {language : LanguageDef.Source} {reading : LanguageReading}
    {d : Decider env language reading} {f : Formula 0} {t : Pattern} {b : Bool}
    (known : d.decide f t = some b)
    (other : Decider env language reading) (prior : Answer) :
    ∃ e, thenDecide (d.orElse other) f t prior = .proved e ∨
      thenDecide (d.orElse other) f t prior = .refuted e := by
  cases prior with
  | proved e => exact ⟨e,.inl rfl⟩
  | refuted e => exact ⟨e,.inr rfl⟩
  | unknown k =>
    refine ⟨.decided,?_⟩
    cases b <;> simp [thenDecide,Decider.orElse,known]

variable {settings : Settings} {budget : ℕ} {f : Formula 0} {t : Pattern}

theorem rho_answer_settled (positive : 0 < settings.fuel) (supported : Rho.within budget f = true)
    (admitted : Rho.domain t = true) :
    ∃ e, answerWith settings rhoCalc f t budget = .proved e ∨
      answerWith settings rhoCalc f t budget = .refuted e := by
  obtain ⟨extra,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have eq : flattenScoped rhoCalc = rhoCalc := rfl
  rw [answerWith,h,eq,askKnown,certifiedProfileOf_rho,rhoProfile,rhoProfileIn]
  obtain ⟨b,known,_⟩ := Rho.deciderAt_complete RelationEnv.empty extra budget supported admitted
  exact settles known _ _

theorem rho_table_settled (env : RelationEnv) (respects : BagForms.RespectsQueries env)
    (free : BagForms.TuplesSetFree env) (positive : 0 < settings.fuel)
    (supported : Rho.within budget f = true) (admitted : Rho.domain t = true) :
    ∃ e, answerIn env respects free settings rhoCalc f t budget = .proved e ∨
      answerIn env respects free settings rhoCalc f t budget = .refuted e := by
  obtain ⟨fuel,hint,_⟩ := settings
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (show 0 < fuel from positive))
  rw [answerIn,certifiedProfileIn,dite_eq_left rfl,rhoProfileIn]
  obtain ⟨b,known,_⟩ := Rho.deciderAt_complete env extra budget supported admitted
  exact settles known _ _

theorem rho_resumed_settled (positive : 0 < settings.fuel) (supported : Rho.within budget f = true)
    (admitted : Rho.domain t = true) {budgets : List ℕ} {a : Answer}
    (member : (budget,a) ∈ answers settings rhoCalc f t budgets) :
    ∃ e, a = .proved e ∨ a = .refuted e := by
  have same : a = answerWith settings rhoCalc f t budget := answers_eq _ _ _ _ _ _ member
  rw [same]
  exact rho_answer_settled positive supported admitted

private theorem verdict_iff {a : Answer} {P : Prop}
    (positive : ∀ {e}, a = .proved e → P) (negative : ∀ {e}, a = .refuted e → ¬ P)
    (settled : ∃ e, a = .proved e ∨ a = .refuted e) :
    (P ↔ ∃ e, a = .proved e) ∧ (¬ P ↔ ∃ e, a = .refuted e) := by
  obtain ⟨e,result⟩ := settled
  refine ⟨⟨fun h => ?_,fun ⟨_,r⟩ => positive r⟩,⟨fun h => ?_,fun ⟨_,r⟩ => negative r⟩⟩
  · exact ⟨e,result.resolve_right fun r => negative r h⟩
  · exact ⟨e,result.resolve_left fun r => h (positive r)⟩

/-- Every budget at or above the computed depth decides both polarities
of a query. The estimate does not depend on the size of the process. -/
theorem rho_answer_complete {depth : ℕ} (positive : 0 < settings.fuel)
    (size : Rho.depth? f = some depth) (enough : depth ≤ budget) (admitted : Rho.domain t = true) :
    let meaning := (referenceStructure RelationEnv.empty rhoCalc Rho.reading).sat Env.closed f t
    let result := answerWith settings rhoCalc f t budget
    (meaning ↔ ∃ e, result = .proved e) ∧ (¬ meaning ↔ ∃ e, result = .refuted e) :=
  verdict_iff (rho_proved positive) (rho_refuted positive)
    (rho_answer_settled positive (Rho.within_of_depth size enough) admitted)

theorem rho_table_complete (env : RelationEnv) (respects : BagForms.RespectsQueries env)
    (free : BagForms.TuplesSetFree env) {depth : ℕ} (positive : 0 < settings.fuel)
    (size : Rho.depth? f = some depth) (enough : depth ≤ budget) (admitted : Rho.domain t = true) :
    let meaning := (referenceStructure env rhoCalc Rho.reading).sat Env.closed f t
    let result := answerIn env respects free settings rhoCalc f t budget
    (meaning ↔ ∃ e, result = .proved e) ∧ (¬ meaning ↔ ∃ e, result = .refuted e) :=
  verdict_iff (rho_table_proved positive) (rho_table_refuted positive)
    (rho_table_settled env respects free positive (Rho.within_of_depth size enough) admitted)

theorem rho_resumed_complete {depth : ℕ} (positive : 0 < settings.fuel)
    (size : Rho.depth? f = some depth) (enough : depth ≤ budget) (admitted : Rho.domain t = true)
    {budgets : List ℕ} {a : Answer} (member : (budget,a) ∈ answers settings rhoCalc f t budgets) :
    let meaning := (referenceStructure RelationEnv.empty rhoCalc Rho.reading).sat Env.closed f t
    (meaning ↔ ∃ e, a = .proved e) ∧ (¬ meaning ↔ ∃ e, a = .refuted e) := by
  have same : a = answerWith settings rhoCalc f t budget := answers_eq _ _ _ _ _ _ member
  rw [same]
  exact rho_answer_complete positive size enough admitted

/-- Inspecting a split after a communication takes four layers here.
A backward question or a request for a rule label needs another strategy. -/
theorem rho_depth_controls :
    Rho.depth? (.possibly .any (.split .hashBag (.single .hashBag .top) (.nonEmpty .hashBag))) = some 4 ∧
    Rho.depth? (.alwaysBefore .any .top) = none ∧
    Rho.depth? (.necessarily (.rule 0) .top) = none ∧
    Rho.depth? (.mu (.var ⟨0,by decide⟩)) = none := by
  decide +kernel

end Product
end Mettapedia.OSLF.NativeTypes
