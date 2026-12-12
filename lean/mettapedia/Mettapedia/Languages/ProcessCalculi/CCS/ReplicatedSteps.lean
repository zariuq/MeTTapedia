module

public import Mettapedia.Languages.ProcessCalculi.CCS.Replicated
public import Mettapedia.Languages.ProcessCalculi.CCS.Reflection
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationGuardedSums

/-!
# CCS with replication: steps through the canonical form

The steps of CCS with replication are reactions (`ccsRepReactions`): two sums side by side, an action among the
summands of the first and the co-action on its name among those of the second, leave both continuations; a sum with a
silent summand leaves its continuation. The other summands are discarded. A redex records the summands before and
after the one that acts, so its parts are the sums as they stand. The authored rules are finite CCS's, and they fire
as `CCSRawStep` says in any language that has them (`step_iff_raw`).

Its guarded-sum normal-form and canonical-reading infrastructure is instantiated directly from the generic
`RestrictionBlocks.GuardedSums.GuardedSumSpec` theory (`ccsRepGuardedSpec`), following Milner's guarded-summation
presentation of CCS with restriction and replication (Milner 1989; Milner 1992). A step reaches a block with a redex
at its front (`step_block`), so some unfolding of its canonical form steps to an equivalent contractum
(`simulation`), and so does a presentation of the canonical form (`presented`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.CCS.ReplicatedSteps

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Prenex
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks.GuardedSums
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn freeIn_apply)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv DerivedInstance derivedInstance_equivalent)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.Languages.ProcessCalculi.CCS (ccsCalc CCSRawStep ccsReactRewrite ccsTauRewrite ccsParCongRewrite
  ccsResCongRewrite)
open Mettapedia.Languages.ProcessCalculi.CCS.Blocks (ccsBlock)
open Mettapedia.Languages.ProcessCalculi.CCS.Replicated (ccsRepCalc ccsRepRule ccsRepBlock ccsRepCalc_rewrites
  ccsRepBlockSignature)

/-- **The authored rules of CCS with replication fire exactly as the specification says.** -/
theorem step_iff_raw (source target : Pattern) :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises RelationEnv.empty) ccsRepCalc source target ↔
      CCSRawStep source target :=
  Mettapedia.Languages.ProcessCalculi.CCS.step_iff_raw_of ccsRepCalc_rewrites source target

/-! ## Sums and guards -/

/-- A sum of guards. -/
def sum (guards : List Pattern) : Pattern := .apply "CSum" [.collection .hashBag guards none]

/-- An action guard. -/
def act (name continuation : Pattern) : Pattern := .apply "CAct" [name, continuation]

/-- A co-action guard. -/
def coact (name continuation : Pattern) : Pattern := .apply "CCoAct" [name, continuation]

/-- A silent guard. -/
def tau (continuation : Pattern) : Pattern := .apply "CTau" [continuation]

/-- The parameters of the guards and of replication, by label. -/
theorem params_of_label {rule : GrammarRule} (member : rule ∈ ccsRepCalc.terms) :
    (rule.label = "CAct" → rule.params = [.simple "a" (.base "Name"), .simple "p" (.base "Proc")]) ∧
    (rule.label = "CCoAct" → rule.params = [.simple "a" (.base "Name"), .simple "p" (.base "Proc")]) ∧
    (rule.label = "CTau" → rule.params = [.simple "p" (.base "Proc")]) ∧
    (rule.label = "CRep" → rule.params = [.simple "p" (.base "Proc")]) := by
  simp only [ccsRepCalc, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ccsCalc, ccsRepRule]

/-- Every constructor makes a process or a guard. -/
theorem category_of_member {rule : GrammarRule} (member : rule ∈ ccsRepCalc.terms) :
    rule.category = "Proc" ∨ rule.category = "Guard" := by
  simp only [ccsRepCalc, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ccsCalc, ccsRepRule]

/-- A typed guard's constructor is an action, a co-action or a silent prefix. -/
theorem guard_label {free : FreeTypeContext} {bound : List TypeExpr} {label : String} {arguments : List Pattern}
    (typed : HasType ccsRepCalc free bound (.apply label arguments) (.base "Guard")) :
    label = "CAct" ∨ label = "CCoAct" ∨ label = "CTau" := by
  obtain ⟨rule, member, labelIs, -, typeIs, -⟩ := hasType_apply_inversion typed
  simp only [TypeExpr.base.injEq] at typeIs
  subst labelIs
  simp only [ccsRepCalc, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) |
      exact absurd typeIs (by simp [ccsCalc, ccsRepRule])

/-- Guarded-sum specification for `ccsRepCalc`. -/
def ccsRepGuardedSpec : GuardedSumSpec ccsRepCalc ccsRepBlock where
  sumLabel := "CSum"
  guardSort := "Guard"
  multisets_eq := rfl
  emptyUnits_eq := rfl
  guard_ne_proc := by decide
  sum_ne_restrict := by decide
  sum_ne_unit := by decide
  sum_elementSort := by
    intro rule parameterName elementSort member labelIs params
    simp only [ccsRepCalc, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [ccsCalc, ccsRepRule, TypeExpr.bag]
  guard_label_not_special := by
    intro free bound label arguments typed
    rcases guard_label typed with rfl | rfl | rfl <;> decide

/-- **The summands of a typed sum are guards.** -/
theorem sum_guards {free : FreeTypeContext} {bound : List TypeExpr} {guards : List Pattern}
    (typed : HasType ccsRepCalc free bound (sum guards) (.base "Proc")) :
    ∀ guard ∈ guards, HasType ccsRepCalc free bound guard (.base "Guard") :=
  ccsRepGuardedSpec.sum_guards typed

/-- **A typed action or co-action** is on a name, followed by a process. -/
theorem prefix_parts {free : FreeTypeContext} {bound : List TypeExpr} {label : String} {name continuation : Pattern}
    (prefixed : label = "CAct" ∨ label = "CCoAct")
    (typed : HasType ccsRepCalc free bound (.apply label [name, continuation]) (.base "Guard")) :
    HasType ccsRepCalc free bound name (.base "Name") ∧ HasType ccsRepCalc free bound continuation (.base "Proc") := by
  obtain ⟨rule, member, labelIs, -, -, arguments⟩ := hasType_apply_inversion typed
  have paramsIs : rule.params = [.simple "a" (.base "Name"), .simple "p" (.base "Proc")] := by
    rcases prefixed with rfl | rfl
    · exact (params_of_label member).1 labelIs.symm
    · exact (params_of_label member).2.1 labelIs.symm
  rw [paramsIs] at arguments
  cases arguments with
  | cons _ nameType nameTyped rest =>
      cases rest with
      | cons _ continuationType continuationTyped _ =>
          simp only [parameterType?, Option.some.injEq] at nameType continuationType
          subst nameType continuationType
          exact ⟨nameTyped, continuationTyped⟩

/-- **A typed silent guard** is followed by a process. -/
theorem tau_part {free : FreeTypeContext} {bound : List TypeExpr} {continuation : Pattern}
    (typed : HasType ccsRepCalc free bound (.apply "CTau" [continuation]) (.base "Guard")) :
    HasType ccsRepCalc free bound continuation (.base "Proc") := by
  obtain ⟨rule, member, labelIs, -, -, arguments⟩ := hasType_apply_inversion typed
  rw [(params_of_label member).2.2.1 labelIs.symm] at arguments
  cases arguments with
  | cons _ continuationType continuationTyped _ =>
      simp only [parameterType?, Option.some.injEq] at continuationType
      subst continuationType
      exact continuationTyped

theorem object_of_sum {guards : List Pattern} (object : isObjectPattern (sum guards) = true) :
    ∀ guard ∈ guards, isObjectPattern guard = true :=
  ccsRepGuardedSpec.object_of_sum object

theorem binds_of_sum {guards : List Pattern} (binds : restrictionsBind ccsBlock (sum guards) = true) :
    ∀ guard ∈ guards, restrictionsBind ccsBlock guard = true :=
  ccsRepGuardedSpec.binds_of_sum binds

/-! ## Redexes -/

/-- **A redex of CCS with replication**: an action and the co-action on one name, each a summand of a sum, with the
summands before and after each; or a silent summand of a sum, with the summands before and after it. -/
inductive Redex where
  | react (name continuation continuation' : Pattern) (before after before' after' : List Pattern)
  | silent (continuation : Pattern) (before after : List Pattern)

namespace Redex

/-- The sums that react. -/
def parts : Redex → List Pattern
  | react name continuation continuation' before after before' after' =>
      [sum (before ++ act name continuation :: after), sum (before' ++ coact name continuation' :: after')]
  | silent continuation before after => [sum (before ++ tau continuation :: after)]

/-- What they leave: both continuations, or the silent summand's continuation. -/
def result : Redex → List Pattern
  | react _ continuation continuation' _ _ _ _ => [continuation, continuation']
  | silent continuation _ _ => [continuation]

/-- Rename a redex's variables. -/
def rename (relabel : Nat → Nat) : Redex → Redex
  | react name continuation continuation' before after before' after' =>
      react (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel name)
        (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel continuation)
        (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel continuation')
        (before.map (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel))
        (after.map (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel))
        (before'.map (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel))
        (after'.map (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel))
  | silent continuation before after =>
      silent (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel continuation)
        (before.map (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel))
        (after.map (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel))

theorem parts_rename (relabel : Nat → Nat) (redex : Redex) :
    (redex.rename relabel).parts = redex.parts.map (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel) := by
  cases redex <;> simp [rename, parts, sum, act, coact, tau, rename_apply, rename_collection]

theorem result_rename (relabel : Nat → Nat) (redex : Redex) :
    (redex.rename relabel).result = redex.result.map (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel) := by
  cases redex <;> simp [rename, result]

/-- **What a redex leaves are processes.** -/
theorem result_members {free : FreeTypeContext} {bound : List TypeExpr} (redex : Redex)
    (members : Members ccsRepCalc ccsBlock free bound redex.parts) :
    Members ccsRepCalc ccsBlock free bound redex.result := by
  cases redex with
  | react name continuation continuation' before after before' after' =>
      obtain ⟨-, continuationTyped⟩ := prefix_parts (.inl rfl)
        (sum_guards (members _ List.mem_cons_self) (act name continuation) (by simp))
      obtain ⟨-, continuation'Typed⟩ := prefix_parts (.inr rfl)
        (sum_guards (members _ (List.mem_cons_of_mem _ List.mem_cons_self)) (coact name continuation') (by simp))
      intro element member
      simp only [result, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact continuationTyped
      · exact continuation'Typed
  | silent continuation before after =>
      intro element member
      simp only [result, List.mem_singleton] at member
      subst member
      exact tau_part (sum_guards (members _ List.mem_cons_self) (tau element) (by simp))

theorem result_objects (redex : Redex) (objects : ∀ part ∈ redex.parts, isObjectPattern part = true) :
    ∀ element ∈ redex.result, isObjectPattern element = true := by
  cases redex with
  | react name continuation continuation' before after before' after' =>
      have acting := object_of_sum (objects _ List.mem_cons_self) (act name continuation) (by simp)
      have coacting := object_of_sum (objects _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (coact name continuation') (by simp)
      simp only [act, coact, isObjectPattern, isObjectPatternList, Bool.and_true, Bool.and_eq_true] at acting coacting
      intro element member
      simp only [result, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact acting.2
      · exact coacting.2
  | silent continuation before after =>
      have silentObject := object_of_sum (objects _ List.mem_cons_self) (tau continuation) (by simp)
      intro element member
      simp only [result, List.mem_singleton] at member
      subst member
      simpa [tau, isObjectPattern, isObjectPatternList] using silentObject

/-- A variable of a summand is a variable of the sum. -/
theorem freeIn_sum {index : Nat} {guard : Pattern} {guards : List Pattern} (member : guard ∈ guards)
    (free : FreeIn index guard) : FreeIn index (sum guards) :=
  ccsRepGuardedSpec.freeIn_sum member free

theorem freeIn_result (redex : Redex) {index : Nat} {element : Pattern} (member : element ∈ redex.result)
    (free : FreeIn index element) : ∃ part ∈ redex.parts, FreeIn index part := by
  cases redex with
  | react name continuation continuation' before after before' after' =>
      simp only [result, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact ⟨_, List.mem_cons_self, freeIn_sum (guard := act name element) (by simp)
          (freeIn_apply.mpr ⟨element, by simp, free⟩)⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
          freeIn_sum (guard := coact name element) (by simp) (freeIn_apply.mpr ⟨element, by simp, free⟩)⟩
  | silent continuation before after =>
      simp only [result, List.mem_singleton] at member
      subst member
      exact ⟨_, List.mem_cons_self, freeIn_sum (guard := tau element) (by simp)
        (freeIn_apply.mpr ⟨element, by simp, free⟩)⟩

end Redex

/-! ## Canonical guards and sums -/

theorem sumFresh : ccsRepBlock.replicate ∉ ccsRepBlock.emptyUnits :=
  ccsRepGuardedSpec.sumFresh

theorem sumRestrictFresh : ccsRepBlock.replicate ≠ ccsRepBlock.restrict :=
  ccsRepGuardedSpec.sumRestrictFresh

/-- An application of one argument other than restriction and replication reads canonically as one component. -/
theorem canonP_single (label : String) (argument : Pattern) (notRestrict : label ≠ "CNu")
    (notReplicate : label ≠ "CRep") (notEmpty : label ≠ "CSum") :
    canonP ccsRepBlock (.apply label [argument]) =
      Prenex.atom (.apply label [argumentOf ccsRepBlock label argument (canonP ccsRepBlock argument)]) :=
  GuardedSums.canonP_single ccsRepBlock label argument notRestrict notReplicate (by simpa using notEmpty)

theorem canonP_pair (label : String) (first second : Pattern) :
    canonP ccsRepBlock (.apply label [first, second]) =
      Prenex.atom (.apply label (List.zipWith (argumentOf ccsRepBlock label) [first, second]
        (canonsP ccsRepBlock [first, second]))) :=
  GuardedSums.canonP_pair ccsRepBlock label first second

/-- **A typed guard is its own block, not replicated, and reads canonically as one component.** -/
theorem guard_facts {free : FreeTypeContext} {bound : List TypeExpr} {guard : Pattern}
    (typed : HasType ccsRepCalc free bound guard (.base "Guard")) (object : isObjectPattern guard = true) :
    decompose ccsBlock guard = Prenex.atom guard ∧ isReplicated ccsRepBlock guard = false ∧
      canonP ccsRepBlock guard = Prenex.atom (canonR ccsRepBlock guard) :=
  ccsRepGuardedSpec.guard_facts typed object

theorem canonsP_guards {free : FreeTypeContext} {bound : List TypeExpr} {guards : List Pattern}
    (typed : ∀ guard ∈ guards, HasType ccsRepCalc free bound guard (.base "Guard"))
    (objects : ∀ guard ∈ guards, isObjectPattern guard = true) :
    canonsP ccsRepBlock guards = (guards.map (canonR ccsRepBlock)).map Prenex.atom :=
  ccsRepGuardedSpec.canonsP_guards typed objects

/-- **A typed sum with a summand reads canonically as the sum of the canonical block of its summands read
canonically.** -/
theorem canonR_sum {free : FreeTypeContext} {bound : List TypeExpr} {guards : List Pattern}
    (typed : HasType ccsRepCalc free bound (sum guards) (.base "Proc")) (object : isObjectPattern (sum guards) = true)
    (nonempty : guards ≠ []) :
    canonR ccsRepBlock (sum guards) =
      sum (normal ccsRepBlock ⟨0, guards.map (canonR ccsRepBlock)⟩).components :=
  ccsRepGuardedSpec.canonR_sum typed object nonempty

/-- **A sum of atoms read again** is the sum of their canonical block. -/
theorem recanon_sum {guards : List Pattern} (atomic : ∀ guard ∈ guards, decompose ccsBlock guard = Prenex.atom guard) :
    recanon ccsRepBlock (sum guards) = sum (normal ccsRepBlock ⟨0, guards⟩).components :=
  ccsRepGuardedSpec.recanon_sum atomic

theorem prenex_ext {first second : Prenex} (count : first.count = second.count)
    (components : first.components = second.components) : first = second :=
  GuardedSums.prenex_ext count components

/-- Alike components read again alike. -/
theorem recanon_eq_of_alike {first second : Pattern} (alike : AlikeR ccsRepBlock first second) :
    recanon ccsRepBlock first = recanon ccsRepBlock second :=
  GuardedSums.recanon_eq_of_alike alike

/-- A typed argument of a collection type is a collection, its members as they stand. -/
theorem collection_of_typed {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {argument : Pattern} {kind : CollType} {elementType : TypeExpr}
    (typed : HasType ccsRepCalc free bound argument (.collection kind elementType))
    (object : isObjectPattern argument = true) : ∃ elements, argument = .collection kind elements none :=
  GuardedSums.collection_none_of_typed context typed object

/-- **A typed process whose reading again is a sum is a sum.** -/
theorem sum_of_recanon {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {shown : Pattern} {guards : List Pattern} (typed : HasType ccsRepCalc free bound shown (.base "Proc"))
    (object : isObjectPattern shown = true) (read : recanon ccsRepBlock shown = sum guards) :
    ∃ shownGuards, shown = sum shownGuards :=
  ccsRepGuardedSpec.sum_of_recanon context typed object read

/-- **A component read alike to a typed sum's canonical form is a sum with a summand read again as each summand of
the sum read canonically.** -/
theorem matched_summand {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {shown : Pattern} {guards : List Pattern} {guard : Pattern}
    (shownTyped : HasType ccsRepCalc free bound shown (.base "Proc")) (shownObject : isObjectPattern shown = true)
    (sumTyped : HasType ccsRepCalc free bound (sum guards) (.base "Proc"))
    (sumObject : isObjectPattern (sum guards) = true) (member : guard ∈ guards)
    (alike : AlikeR ccsRepBlock shown (canonR ccsRepBlock (sum guards))) :
    ∃ shownGuards, shown = sum shownGuards ∧ ∃ shownGuard ∈ shownGuards,
      recanon ccsRepBlock shownGuard = recanon ccsRepBlock (canonR ccsRepBlock guard) :=
  ccsRepGuardedSpec.matched_summand context shownTyped shownObject sumTyped sumObject member alike

/-! ## Components alike to the canonical parts -/

/-- **A typed object name is a variable**: CCS has no constructor of names. -/
theorem name_cases {free : FreeTypeContext} {bound : List TypeExpr} {name : Pattern}
    (typed : HasType ccsRepCalc free bound name (.base "Name")) (object : isObjectPattern name = true) :
    (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name' :=
  GuardedSums.var_of_typed_no_ctor (block := ccsBlock) (by decide)
    (fun rule member h => by rcases category_of_member member with hc | hc <;> exact absurd (h.symm.trans hc) (by decide))
    typed object

theorem canonP_name {name : Pattern} (isName : (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name') :
    canonP ccsRepBlock name = Prenex.atom name :=
  GuardedSums.canonP_var ccsRepBlock isName

theorem canonArgument_var {name : Pattern} (isName : (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name') :
    canonArgument (canonicalOf ccsRepBlock) name = name :=
  GuardedSums.canonArgument_var ccsRepBlock isName

theorem canonR_act {name continuation : Pattern}
    (nameIs : (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name') :
    canonR ccsRepBlock (act name continuation) = .apply "CAct" [name, canonR ccsRepBlock continuation] := by
  unfold canonR
  rw [act, canonP_pair]
  simp [canonsP, canonP_name nameIs, argumentOf]
  rfl

theorem canonR_coact {name continuation : Pattern}
    (nameIs : (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name') :
    canonR ccsRepBlock (coact name continuation) = .apply "CCoAct" [name, canonR ccsRepBlock continuation] := by
  unfold canonR
  rw [coact, canonP_pair]
  simp [canonsP, canonP_name nameIs, argumentOf]
  rfl

theorem canonR_tau {continuation : Pattern} :
    canonR ccsRepBlock (tau continuation) = .apply "CTau" [canonR ccsRepBlock continuation] := by
  unfold canonR
  rw [tau, canonP_single "CTau" continuation (by decide) (by decide) (by decide)]
  simp [argumentOf]
  rfl

theorem recanon_prefix {label : String} (labelIs : label = "CAct" ∨ label = "CCoAct") {name reading : Pattern}
    (nameIs : (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name') :
    recanon ccsRepBlock (.apply label [name, reading]) =
      .apply label [name, canonArgument (canonicalOf ccsRepBlock) reading] := by
  rw [recanon_apply_other (by rcases labelIs with rfl | rfl <;> simp) (by rcases labelIs with rfl | rfl <;> simp)]
  simp only [List.map_cons, List.map_nil, canonArgument_var nameIs]

theorem recanon_tau (reading : Pattern) :
    recanon ccsRepBlock (.apply "CTau" [reading]) =
      .apply "CTau" [canonArgument (canonicalOf ccsRepBlock) reading] := by
  rw [recanon_apply_other (by simp) (by simp)]
  simp only [List.map_cons, List.map_nil]

/-- The label of a guard read again is its own. -/
theorem recanon_guard {free : FreeTypeContext} {bound : List TypeExpr} {label : String} {arguments : List Pattern}
    (typed : HasType ccsRepCalc free bound (.apply label arguments) (.base "Guard")) :
    recanon ccsRepBlock (.apply label arguments) =
      .apply label (arguments.map (canonArgument (canonicalOf ccsRepBlock))) :=
  ccsRepGuardedSpec.recanon_guard typed

/-- **A guard read again as an action or a co-action reads is that prefix on that name**, its continuation read
canonically as that prefix's continuation. -/
theorem shown_prefix {free : FreeTypeContext} {bound : List TypeExpr} {label : String} {shown name reading : Pattern}
    (labelIs : label = "CAct" ∨ label = "CCoAct")
    (typed : HasType ccsRepCalc free bound shown (.base "Guard")) (object : isObjectPattern shown = true)
    (read : recanon ccsRepBlock shown = .apply label [name, reading]) :
    ∃ continuation, shown = .apply label [name, continuation] ∧
      canonArgument (canonicalOf ccsRepBlock) continuation = reading := by
  obtain ⟨first, second, rfl, nameIs, continuationIs⟩ :=
    GuardedSums.recanon_apply_inversion₂ typed
      (by rcases labelIs with rfl | rfl <;> decide) (by rcases labelIs with rfl | rfl <;> decide) read
  obtain ⟨nameTyped, -⟩ := prefix_parts labelIs typed
  simp only [isObjectPattern, isObjectPatternList, Bool.and_eq_true, Bool.and_true] at object
  rw [canonArgument_var (name_cases nameTyped object.1)] at nameIs
  subst nameIs
  exact ⟨second, rfl, continuationIs⟩

/-- **A guard read again as a silent prefix reads is a silent prefix**, its continuation read canonically as that
prefix's continuation. -/
theorem shown_tau {free : FreeTypeContext} {bound : List TypeExpr} {shown reading : Pattern}
    (typed : HasType ccsRepCalc free bound shown (.base "Guard"))
    (read : recanon ccsRepBlock shown = .apply "CTau" [reading]) :
    ∃ continuation, shown = .apply "CTau" [continuation] ∧
      canonArgument (canonicalOf ccsRepBlock) continuation = reading :=
  GuardedSums.recanon_apply_inversion₁ typed (by decide) (by decide) read

/-- **A typed argument read canonically is equivalent to it.** -/
theorem canonArgument_canonicalOf_equivalent {free : FreeTypeContext} {bound : List TypeExpr}
    (context : BaseContext free bound) {argument : Pattern} {sort : String}
    (typed : HasType ccsRepCalc free bound argument (.base sort)) :
    EquationEquiv (engineBasePremises RelationEnv.empty) ccsRepCalc
      (canonArgument (canonicalOf ccsRepBlock) argument) argument :=
  GuardedSums.canonArgument_canonicalOf_equivalent (block := ccsRepBlock) context typed

/-- Processes whose canonical arguments read alike are equivalent. -/
theorem continuation_equivalent {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {shown original : Pattern} (shownTyped : HasType ccsRepCalc free bound shown (.base "Proc"))
    (originalTyped : HasType ccsRepCalc free bound original (.base "Proc"))
    (read : canonArgument (canonicalOf ccsRepBlock) shown =
      canonArgument (canonicalOf ccsRepBlock) (canonR ccsRepBlock original)) :
    EquationEquiv (engineBasePremises RelationEnv.empty) ccsRepCalc shown original :=
  GuardedSums.continuation_equivalent (block := ccsRepBlock) context shownTyped originalTyped read

/-- A list split around its member at an index. -/
theorem split_at {α : Type} (elements : List α) (index : Nat) (inside : index < elements.length) :
    elements = elements.take index ++ elements[index] :: elements.drop (index + 1) :=
  GuardedSums.split_at elements index inside

theorem getElem_split {α : Type} (before after : List α) (element : α) :
    (before ++ element :: after)[before.length]'(by simp) = element :=
  GuardedSums.getElem_split before after element

/-- **Components read alike to the canonical forms of a redex's parts are a redex** leaving processes equivalent to
what the redex leaves. -/
theorem Redex.alike {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound) (redex : Redex)
    (shown : List Pattern) (partsMembers : Members ccsRepCalc ccsBlock free bound redex.parts)
    (partsObjects : ∀ part ∈ redex.parts, isObjectPattern part = true)
    (shownMembers : Members ccsRepCalc ccsBlock free bound shown)
    (shownObjects : ∀ part ∈ shown, isObjectPattern part = true)
    (related : List.Forall₂ (fun part original => AlikeR ccsRepBlock part (canonR ccsRepBlock original)) shown
      redex.parts) :
    ∃ redex' : Redex, redex'.parts = shown ∧
      List.Forall₂ (EquationEquiv (engineBasePremises RelationEnv.empty) ccsRepCalc) redex'.result redex.result := by
  cases redex with
  | react name continuation continuation' before after before' after' =>
      cases related with
      | cons firstAlike rest =>
          cases rest with
          | cons secondAlike last =>
              cases last
              rename_i firstShown secondShown
              have firstTyped := partsMembers _ List.mem_cons_self
              have secondTyped := partsMembers _ (List.mem_cons_of_mem _ List.mem_cons_self)
              have firstObject := partsObjects _ List.mem_cons_self
              have secondObject := partsObjects _ (List.mem_cons_of_mem _ List.mem_cons_self)
              have actingObject := object_of_sum firstObject (act name continuation) (by simp)
              obtain ⟨nameTyped, continuationTyped⟩ := prefix_parts (.inl rfl)
                (sum_guards firstTyped (act name continuation) (by simp))
              obtain ⟨-, continuation'Typed⟩ := prefix_parts (.inr rfl)
                (sum_guards secondTyped (coact name continuation') (by simp))
              simp only [act, isObjectPattern, isObjectPatternList, Bool.and_true, Bool.and_eq_true] at actingObject
              have nameIs := name_cases nameTyped actingObject.1
              have firstShownTyped := shownMembers _ List.mem_cons_self
              have secondShownTyped := shownMembers _ (List.mem_cons_of_mem _ List.mem_cons_self)
              have firstShownObject := shownObjects _ List.mem_cons_self
              have secondShownObject := shownObjects _ (List.mem_cons_of_mem _ List.mem_cons_self)
              obtain ⟨firstGuards, rfl, actor, actorIn, actorRead⟩ :=
                matched_summand context firstShownTyped firstShownObject firstTyped firstObject
                  (guard := act name continuation) (by simp) firstAlike
              obtain ⟨secondGuards, rfl, coactor, coactorIn, coactorRead⟩ :=
                matched_summand context secondShownTyped secondShownObject secondTyped secondObject
                  (guard := coact name continuation') (by simp) secondAlike
              rw [canonR_act nameIs, recanon_prefix (.inl rfl) nameIs] at actorRead
              rw [canonR_coact nameIs, recanon_prefix (.inr rfl) nameIs] at coactorRead
              have actorTyped := sum_guards firstShownTyped actor actorIn
              have coactorTyped := sum_guards secondShownTyped coactor coactorIn
              obtain ⟨shownContinuation, rfl, continuationRead⟩ := shown_prefix (.inl rfl) actorTyped
                (object_of_sum firstShownObject _ actorIn) actorRead
              obtain ⟨shownContinuation', rfl, continuation'Read⟩ := shown_prefix (.inr rfl) coactorTyped
                (object_of_sum secondShownObject _ coactorIn) coactorRead
              obtain ⟨before1, after1, firstSplit⟩ := List.append_of_mem actorIn
              obtain ⟨before2, after2, secondSplit⟩ := List.append_of_mem coactorIn
              exact ⟨.react name shownContinuation shownContinuation' before1 after1 before2 after2,
                by rw [firstSplit, secondSplit]; rfl,
                .cons (continuation_equivalent context (prefix_parts (.inl rfl) actorTyped).2 continuationTyped
                  continuationRead)
                  (.cons (continuation_equivalent context (prefix_parts (.inr rfl) coactorTyped).2 continuation'Typed
                    continuation'Read) .nil)⟩
  | silent continuation before after =>
      cases related with
      | cons silentAlike last =>
          cases last
          rename_i silentShown
          have silentTyped := partsMembers _ List.mem_cons_self
          have silentObject := partsObjects _ List.mem_cons_self
          have continuationTyped := tau_part (sum_guards silentTyped (tau continuation) (by simp))
          have shownTyped := shownMembers _ List.mem_cons_self
          have shownObject := shownObjects _ List.mem_cons_self
          obtain ⟨guards, rfl, guard, guardIn, guardRead⟩ :=
            matched_summand context shownTyped shownObject silentTyped silentObject (guard := tau continuation)
              (by simp) silentAlike
          rw [canonR_tau, recanon_tau] at guardRead
          have guardTyped := sum_guards shownTyped guard guardIn
          obtain ⟨continuation', rfl, continuationRead⟩ := shown_tau guardTyped guardRead
          obtain ⟨before1, after1, split⟩ := List.append_of_mem guardIn
          exact ⟨.silent continuation' before1 after1, by rw [split]; rfl,
            .cons (continuation_equivalent context (tau_part guardTyped) continuationTyped continuationRead) .nil⟩

/-! ## The reactions of CCS with replication -/

theorem canonP_act_ne_nil (name continuation : Pattern) : canonP ccsRepBlock (act name continuation) ≠ Prenex.nil :=
  GuardedSums.canonP_pair_ne_nil ccsRepBlock "CAct" name continuation

theorem canonP_coact_ne_nil (name continuation : Pattern) :
    canonP ccsRepBlock (coact name continuation) ≠ Prenex.nil :=
  GuardedSums.canonP_pair_ne_nil ccsRepBlock "CCoAct" name continuation

theorem canonP_tau_ne_nil (continuation : Pattern) : canonP ccsRepBlock (tau continuation) ≠ Prenex.nil :=
  GuardedSums.canonP_single_ne_nil ccsRepBlock "CTau" continuation (by decide) (by decide) (by decide)

/-- **A sum with a guard reading as one component is one component**, read canonically as itself. -/
theorem canonP_sum_atom {guards : List Pattern} {guard : Pattern} (member : guard ∈ guards)
    (guardNotNil : canonP ccsRepBlock guard ≠ Prenex.nil) (object : isObjectPattern (sum guards) = true)
    (binds : restrictionsBind ccsBlock (sum guards) = true) :
    canonP ccsRepBlock (sum guards) = Prenex.atom (canonR ccsRepBlock (sum guards)) ∧
      isReplicated ccsRepBlock (canonR ccsRepBlock (sum guards)) = false :=
  ccsRepGuardedSpec.canonP_sum_atom member guardNotNil object binds

theorem Redex.atoms (redex : Redex) : ∀ part ∈ redex.parts, isObjectPattern part = true →
    restrictionsBind ccsBlock part = true →
      canonP ccsRepBlock part = Prenex.atom (canonR ccsRepBlock part) ∧
        isReplicated ccsRepBlock (canonR ccsRepBlock part) = false := by
  intro part member object binds
  cases redex with
  | react name continuation continuation' before after before' after' =>
      simp only [Redex.parts, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact canonP_sum_atom (guard := act name continuation) (by simp) (canonP_act_ne_nil _ _) object binds
      · exact canonP_sum_atom (guard := coact name continuation') (by simp) (canonP_coact_ne_nil _ _) object binds
  | silent continuation before after =>
      simp only [Redex.parts, List.mem_singleton] at member
      subst member
      exact canonP_sum_atom (guard := tau continuation) (by simp) (canonP_tau_ne_nil _) object binds

/-- **A redex reacts in any bag that holds its parts.** -/
theorem Redex.fires {free : FreeTypeContext} {bound : List TypeExpr} (redex : Redex) {components rest : List Pattern}
    (permutation : components.Perm (redex.parts ++ rest))
    (members : Members ccsRepCalc ccsBlock free bound components) :
    ∃ target, CCSRawStep (Prenex.body ccsBlock components) target ∧
      EquationEquiv (engineBasePremises RelationEnv.empty) ccsRepCalc target
        (.collection .hashBag (redex.result ++ rest) none) := by
  have released := redex.result_members fun part member => members part (permutation.mem_iff.mpr
    (List.mem_append_left _ member))
  cases redex with
  | react name continuation continuation' before after before' after' =>
      simp only [Redex.parts, List.cons_append, List.nil_append] at permutation
      have long : 2 ≤ components.length := by rw [permutation.length_eq]; simp
      obtain ⟨i, hi, j, hj, firstAt, secondAt, restPerm⟩ := indices_of_perm_two permutation
      refine ⟨.collection .hashBag (continuation :: continuation' :: (components.eraseIdx i).eraseIdx j) none, ?_,
        GuardedSums.bagPerm_cons2_equiv members (released _ (by simp [Redex.result]))
          (released _ (by simp [Redex.result])) restPerm⟩
      rw [body_of_long long]
      exact .react i hi j hj before.length (by simp) before'.length (by simp) name continuation continuation'
        firstAt secondAt (getElem_split _ _ _) (getElem_split _ _ _)
  | silent continuation before after =>
      simp only [Redex.parts, List.cons_append, List.nil_append] at permutation
      have continuationTyped := released continuation (by simp [Redex.result])
      cases rest with
      | nil =>
          obtain rfl := List.perm_singleton.mp permutation
          refine ⟨continuation, .tau before.length (by simp) continuation (getElem_split _ _ _), ?_⟩
          exact .symm _ _ (derivedInstance_equivalent (ccsRepBlockSignature.singleton continuationTyped))
      | cons other others =>
          have long : 2 ≤ components.length := by rw [permutation.length_eq]; simp
          obtain ⟨i, hi, firstAt, restPerm⟩ := index_of_perm_one permutation
          refine ⟨.collection .hashBag (continuation :: components.eraseIdx i) none, ?_,
            GuardedSums.bagPerm_cons1_equiv members continuationTyped restPerm⟩
          rw [body_of_long long]
          exact .par i hi (by rw [firstAt]; exact .tau before.length (by simp) continuation (getElem_split _ _ _))

/-- **The reactions of CCS with replication**: an action and the co-action on its name in two sums, or a silent
summand. -/
abbrev ccsRepReactions : ReplicationReactions ccsRepCalc ccsRepBlock CCSRawStep where
  Redex := Redex
  parts := Redex.parts
  result := Redex.result
  rename := Redex.rename
  parts_rename := Redex.parts_rename
  result_rename := Redex.result_rename
  canonicalAtoms redex part member object binds := (redex.atoms part member object binds).1
  plain redex part member object binds := (redex.atoms part member object binds).2
  arity := 2
  arity_le redex := by cases redex <;> simp [Redex.parts]
  result_members redex members := redex.result_members members
  result_objects := Redex.result_objects
  freeIn_result := Redex.freeIn_result
  alike context redex shown members objects shownMembers shownObjects related :=
    Redex.alike context redex shown members objects shownMembers shownObjects related
  react redex _ _ permutation members _ := redex.fires permutation members
  restrict stepped := .res none stepped

/-- **A step is a reaction of the components of a block**, up to the static theory. -/
theorem step_block {source target : Pattern} (step : CCSRawStep source target) :
    ∀ {free : FreeTypeContext} {bound : List TypeExpr}, BaseContext free bound →
      HasType ccsRepCalc free bound source (.base "Proc") → isObjectPattern source = true →
        ∃ count redex rest, ReplicationStepAt ccsRepReactions free bound source target count redex rest := by
  induction step with
  | @react elements tail i hi j hj guards guards' sumTail sumTail' k hk l hl name continuation continuation' first
      second acting coacting =>
      intro free bound _ typed object
      cases bag_tail_none object
      have members := members_of_bag (block := ccsBlock) typed
      have objects := bag_objects object
      have firstObject := objects _ (List.getElem_mem hi)
      have secondObject := objects _ (List.mem_of_mem_eraseIdx (List.getElem_mem hj))
      rw [first] at firstObject
      rw [second] at secondObject
      cases bag_tail_none (kind := .hashBag) (elements := guards) (tail := sumTail)
        (by simpa [isObjectPattern, isObjectPatternList] using firstObject)
      cases bag_tail_none (kind := .hashBag) (elements := guards') (tail := sumTail')
        (by simpa [isObjectPattern, isObjectPatternList] using secondObject)
      let redex : Redex := .react name continuation continuation' (guards.take k) (guards.drop (k + 1))
        (guards'.take l) (guards'.drop (l + 1))
      have firstIs : elements[i] = sum (guards.take k ++ act name continuation :: guards.drop (k + 1)) := by
        rw [first, sum, act, ← acting, ← split_at guards k hk]
      have secondIs : (elements.eraseIdx i)[j] =
          sum (guards'.take l ++ coact name continuation' :: guards'.drop (l + 1)) := by
        rw [second, sum, coact, ← coacting, ← split_at guards' l hl]
      have permutation := GuardedSums.perm_two elements i hi j hj
      rw [firstIs, secondIs] at permutation
      exact ⟨0, redex, (elements.eraseIdx i).eraseIdx j,
        ReactsAt.ofPerm typed members objects permutation (.refl _)⟩
  | @tau guards sumTail k hk continuation silent =>
      intro free bound _ typed object
      cases bag_tail_none (kind := .hashBag) (elements := guards) (tail := sumTail)
        (by simpa [isObjectPattern, isObjectPatternList] using object)
      let redex : Redex := .silent continuation (guards.take k) (guards.drop (k + 1))
      have sumIs : Pattern.apply "CSum" [.collection .hashBag guards none] =
          sum (guards.take k ++ tau continuation :: guards.drop (k + 1)) := by
        rw [sum, tau, ← silent, ← split_at guards k hk]
      have continuationTyped := tau_part (sum_guards (sumIs ▸ typed) (tau continuation) (by simp))
      exact ⟨0, redex, [], ReactsAt.single (by simp [redex, Redex.parts, sumIs]) typed object
        (.symm _ _ (derivedInstance_equivalent (ccsRepBlockSignature.singleton continuationTyped)))⟩
  | @par elements tail i hi target inner recurse =>
      intro free bound context typed object
      exact GuardedSums.step_block_par ccsRepReactions context hi typed object recurse
  | @res binder source target inner recurse =>
      intro free bound context typed object
      exact GuardedSums.step_block_res ccsRepReactions context typed object recurse

/-- **A step of a process is matched by a step of an unfolding of its canonical form**, within twice the ceiling read
off that form, to an equivalent contractum. -/
theorem simulation {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {source target : Pattern} (step : CCSRawStep source target)
    (typed : HasType ccsRepCalc free bound source (.base "Proc")) (object : isObjectPattern source = true) :
    ∃ unfolded, UnfoldsWithin ccsRepBlock (2 * ceilingOf ccsRepBlock (canonP ccsRepBlock source))
        (canonP ccsRepBlock source) unfolded ∧
      ∃ target', CCSRawStep (unfolded.toPattern ccsBlock) target' ∧
        EquationEquiv (engineBasePremises RelationEnv.empty) ccsRepCalc target' target := by
  obtain ⟨count, redex, rest, reached⟩ := step_block step context typed object
  exact replication_simulation ccsRepReactions context reached typed object

/-- **A step of a process is matched by a step of a presentation of its canonical form**, to an equivalent
contractum: within two unfoldings when every replicated component of the canonical form copies one component. -/
theorem presented {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {source target : Pattern} (step : CCSRawStep source target)
    (typed : HasType ccsRepCalc free bound source (.base "Proc")) (object : isObjectPattern source = true) :
    ∃ shown ∈ replicationPresentations ccsRepBlock 2 (canonR ccsRepBlock source), ∃ target',
      CCSRawStep shown target' ∧ EquationEquiv (engineBasePremises RelationEnv.empty) ccsRepCalc target' target := by
  obtain ⟨count, redex, rest, reached⟩ := step_block step context typed object
  exact replication_presented ccsRepReactions context reached typed object

/-- **A step keeps a typed object process a typed object.** -/
theorem typed_of_raw {source target : Pattern} (step : CCSRawStep source target) :
    ∀ {free : FreeTypeContext} {bound : List TypeExpr}, HasType ccsRepCalc free bound source (.base "Proc") →
      isObjectPattern source = true →
        HasType ccsRepCalc free bound target (.base "Proc") ∧ isObjectPattern target = true := by
  induction step with
  | @react elements tail i hi j hj guards guards' sumTail sumTail' k hk l hl name continuation continuation' first
      second acting coacting =>
      intro free bound typed object
      have members := members_of_bag (block := ccsBlock) typed
      have objects := bag_objects object
      have firstTyped := members _ (List.getElem_mem hi)
      have secondTyped := members _ (List.mem_of_mem_eraseIdx (List.getElem_mem hj))
      have firstObject := objects _ (List.getElem_mem hi)
      have secondObject := objects _ (List.mem_of_mem_eraseIdx (List.getElem_mem hj))
      rw [first] at firstTyped firstObject
      rw [second] at secondTyped secondObject
      obtain ⟨rfl, actorTyped, actorObject⟩ := ccsRepGuardedSpec.sum_guard_at hk firstTyped firstObject
      obtain ⟨rfl, coactorTyped, coactorObject⟩ := ccsRepGuardedSpec.sum_guard_at hl secondTyped secondObject
      rw [acting] at actorTyped actorObject
      rw [coacting] at coactorTyped coactorObject
      obtain ⟨-, continuationTyped⟩ := prefix_parts (.inl rfl) actorTyped
      obtain ⟨-, continuation'Typed⟩ := prefix_parts (.inr rfl) coactorTyped
      simp only [isObjectPattern, isObjectPatternList, Bool.and_true, Bool.and_eq_true] at actorObject coactorObject
      exact GuardedSums.raw_cons2_bag_typed_object (block := ccsBlock) typed object
        continuationTyped continuation'Typed actorObject.2 coactorObject.2
  | @tau guards sumTail k hk continuation silent =>
      intro free bound typed object
      obtain ⟨rfl, guardTyped, guardObject⟩ := ccsRepGuardedSpec.sum_guard_at hk typed object
      rw [silent] at guardTyped guardObject
      exact ⟨tau_part guardTyped, by simpa [isObjectPattern, isObjectPatternList] using guardObject⟩
  | @par elements tail i hi target inner recurse =>
      intro free bound typed object
      exact GuardedSums.raw_par_typed_object (block := ccsBlock) hi typed object recurse
  | @res binder source target inner recurse =>
      intro free bound typed object
      exact GuardedSums.raw_res_typed_object (block := ccsBlock) typed object recurse

end Mettapedia.Languages.ProcessCalculi.CCS.ReplicatedSteps
