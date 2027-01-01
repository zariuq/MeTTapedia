module

public import Mettapedia.GSLT.Compilation.Hosting.Limits.Judgments
public import Mettapedia.GSLT.Compilation.Hosting.Limits.Undecidable
public import Mettapedia.GSLT.Compilation.Hosting.SourceSemantics

/-!
# The may grade is needed, on a presentation the compiler accepts

The uniform compiler accepts the module of judgments at the sort of judgments (`Limits.judgment_compiled`). Its moves
are not decidable on codes (`judgmentMoves_undecidable`): a judgment that a code halts on `0` moves to `true` exactly
when the code halts on `0` (`judgment_step_iff`), and a computable function sends each code to the code of that
judgment (`haltsJudgment_computable`), so a decision procedure for the moves would decide the halting problem. So the
presentation is hosted in the may sense by the run of the compiled clauses, and no weak correspondence with computable
data carries its moves into any target with computable successor lists (`judgments_may_grade`). No relation
environment is involved: the environment is empty.

**The steps of the presentation.** A step reads of a rule only its left-hand side, its premises and its right-hand
side (`stepAt_transfer`). The presentation the compiler reads has those of the generators and the judgment rules,
which are the rules of `RewritingUniversality.universal c` without the rule of the code's relation. For a code that
halts on no input (`nowhere`), that rule never applies (`RewritingUniversality.relation_sound`), so the judgment steps
are those of `universal nowhere`, where the true judgments are exactly those that step to `true`
(`RewritingUniversality.sound`, `RewritingUniversality.judgments_closed`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Limits

open Mettapedia.Computability
open Mettapedia.GSLT
open Mettapedia.GSLT.ComputabilityClasses
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings matchPattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (StepAt PremisesAt engineBasePremises
  engineBasePremises_language_independent)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext HasType OpenPatternWellSorted isObjectPattern
  isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.LanguageDef.PartialRecursive
open Mettapedia.GSLT.LanguageDef.RewritingUniversality
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence MayHosting)
open RuleSyntax.ComputedConditions (programSystem)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Hosting.DemandRun (runProgram)
open DemandRules (premiseRelations)
open TypedEquations (ObjectMove)
open Nat.Partrec (Code)

/-! ## A step reads of a rule its left-hand side, its premises and its right-hand side -/

/-- **Steps transfer between two presentations** when every rule of the first whose left-hand side matches and whose
premises hold has a rule of the second with the same left-hand side, premises and right-hand side. -/
theorem stepAt_transfer {first second : LanguageDef.Source} {relEnv : RelationEnv}
    (rules : ∀ rule ∈ first.rewrites, ∀ (fuel : ℕ) (source : Pattern) (initial final : Bindings),
      initial ∈ matchPatternForRule first rule source →
      PremisesAt (engineBasePremises relEnv) first fuel initial rule.premises final →
      ∃ rule' ∈ second.rewrites, ruleCore rule' = ruleCore rule) :
    ∀ {fuel : ℕ} {source target : Pattern},
      StepAt (engineBasePremises relEnv) first fuel source target →
        StepAt (engineBasePremises relEnv) second fuel source target := by
  intro fuel
  induction fuel with
  | zero => intro source target evidence; cases evidence
  | succ fuel ih =>
      intro source target evidence
      cases evidence with
      | @rule _ _ _ rule initial final member matched premises applied =>
          obtain ⟨rule', member', same⟩ := rules rule member fuel source initial final matched premises
          simp only [ruleCore, Prod.mk.injEq] at same
          obtain ⟨left, samePremises, right⟩ := same
          have independent : ∀ (bindings : Bindings) (premise : Premise),
              engineBasePremises relEnv first bindings premise = engineBasePremises relEnv second bindings premise :=
            engineBasePremises_language_independent relEnv first second
          refine .rule (initialBindings := initial) (finalBindings := final) member' ?_ ?_ ?_
          · rw [matchPatternForRule_eq_syntactic] at matched ⊢
            rwa [left]
          · rw [samePremises]
            exact premises.imp (fun {bindings _} _ inside => by rwa [← independent bindings])
              (fun {bindings _ _} _ inside => by rwa [← independent bindings]) ih
          · rw [← applied]
            simp only [applyBindingsForRule,
              Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRuleUsing_empty,
              Mettapedia.OSLF.MeTTaIL.Match.applyRuleBindings, left, right]

/-! ## The judgment steps -/

/-- **A code that halts on no input**: unbounded search for a zero of the successor. -/
def nowhere : Code := .rfind' .succ

theorem nowhere_diverges (n : ℕ) : ¬ (nowhere.eval n).Dom := by
  intro defined
  simp only [nowhere, Nat.Partrec.Code.eval, Nat.unpaired, Part.map_Dom] at defined
  obtain ⟨k, found, -⟩ := Nat.rfind_dom.mp defined
  simp at found

/-- The rules of `universal c` are the generators, the judgment rules and the rule of the code's relation. -/
theorem universal_rewrites (c : Code) : (universal c).rewrites = judgmentRewrites ++ [relationRule c] := rfl

/-- **The steps of a presentation with the rules of the judgment module are steps of `universal c`.** -/
theorem stepAt_universal {L : LanguageDef.Source} (cores : L.rewrites.map ruleCore = judgmentRewrites.map ruleCore)
    (c : Code) {fuel : ℕ} {source target : Pattern}
    (stepped : StepAt (engineBasePremises RelationEnv.empty) L fuel source target) :
    StepAt (engineBasePremises RelationEnv.empty) (universal c) fuel source target := by
  refine stepAt_transfer (fun rule member _ _ _ _ _ _ => ?_) stepped
  have listed : ruleCore rule ∈ judgmentRewrites.map ruleCore := cores ▸ List.mem_map_of_mem member
  obtain ⟨rule', member', same⟩ := List.mem_map.mp listed
  exact ⟨rule', by rw [universal_rewrites]; exact List.mem_append_left _ member', same⟩

/-- **The steps of `universal nowhere` are steps of a presentation with the rules of the judgment module**: the rule of
the relation of `nowhere` never applies. -/
theorem stepAt_of_universal {L : LanguageDef.Source} (cores : L.rewrites.map ruleCore = judgmentRewrites.map ruleCore)
    {fuel : ℕ} {source target : Pattern}
    (stepped : StepAt (engineBasePremises RelationEnv.empty) (universal nowhere) fuel source target) :
    StepAt (engineBasePremises RelationEnv.empty) L fuel source target := by
  refine stepAt_transfer (fun rule member fuel source initial final matched premises => ?_) stepped
  rw [universal_rewrites, List.mem_append, List.mem_singleton] at member
  rcases member with judgment | rfl
  · have listed : ruleCore rule ∈ L.rewrites.map ruleCore := cores ▸ List.mem_map_of_mem judgment
    obtain ⟨rule', member', same⟩ := List.mem_map.mp listed
    exact ⟨rule', member', same⟩
  · rw [matchPatternForRule_eq_syntactic] at matched
    obtain rfl := matchPattern_mv matched
    obtain ⟨_, _, _, _, halts⟩ := relation_sound (fun step => sound nowhere fuel step) premises
    exact absurd halts (nowhere_diverges _)

/-- **A judgment that a code halts moves to `true` exactly when the code halts**, in every presentation with the rules
of the judgment module. -/
theorem judgment_step_iff {L : LanguageDef.Source} (cores : L.rewrites.map ruleCore = judgmentRewrites.map ruleCore)
    (d : Code) (n : ℕ) :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises RelationEnv.empty) L
      (haltsP (codePattern d) (num n)) trueP ↔ (d.eval n).Dom := by
  constructor
  · rintro ⟨fuel, stepped⟩
    have valid := spec_true (sound nowhere fuel (stepAt_universal cores nowhere stepped))
    simpa using valid
  · intro halts
    obtain ⟨fuel, stepped⟩ := holds_closed (judgments_closed nowhere) (.halts d n) halts
    exact ⟨fuel, stepAt_of_universal cores stepped⟩

/-! ## Object terms -/

theorem num_object (n : ℕ) : (num n).hasCanonicalBinderMetadata = true ∧ isObjectPattern (num n) = true ∧
    (num n).isWellScopedAt 0 = true := by
  induction n with
  | zero =>
      simp [num, zeroP, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
        isObjectPattern, isObjectPatternList, Pattern.isWellScopedAt, Pattern.isWellScopedListAt]
  | succ n ih =>
      simp [num, succP, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
        isObjectPattern, isObjectPatternList, Pattern.isWellScopedAt, Pattern.isWellScopedListAt, ih.1, ih.2.1,
        ih.2.2]

theorem codePattern_object (d : Code) : (codePattern d).hasCanonicalBinderMetadata = true ∧
    isObjectPattern (codePattern d) = true ∧ (codePattern d).isWellScopedAt 0 = true := by
  induction d with
  | zero | succ | left | right =>
      simp [codePattern, czeroP, csuccP, cleftP, crightP, Pattern.hasCanonicalBinderMetadata,
        Pattern.hasCanonicalBinderMetadataList, isObjectPattern, isObjectPatternList, Pattern.isWellScopedAt,
        Pattern.isWellScopedListAt]
  | pair f g ihf ihg | comp f g ihf ihg | prec f g ihf ihg =>
      simp [codePattern, cpairP, ccompP, cprecP, Pattern.hasCanonicalBinderMetadata,
        Pattern.hasCanonicalBinderMetadataList, isObjectPattern, isObjectPatternList, Pattern.isWellScopedAt,
        Pattern.isWellScopedListAt, ihf.1, ihf.2.1, ihf.2.2, ihg.1, ihg.2.1, ihg.2.2]
  | rfind' f ih =>
      simp [codePattern, crfindP, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
        isObjectPattern, isObjectPatternList, Pattern.isWellScopedAt, Pattern.isWellScopedListAt, ih.1, ih.2.1,
        ih.2.2]

/-- **A halting judgment is an object term of the sort of judgments.** -/
theorem halts_wellSorted {L : LanguageDef.Source} (terms : L.terms = judgmentTerms) (d : Code) (n : ℕ) :
    OpenPatternWellSorted L FreeTypeContext.empty [] judgmentSort (haltsP (codePattern d) (num n)) := by
  refine ⟨HasType.of_terms_subset (source := language) (by rw [terms]; exact List.subset_append_left _ _)
    (HasType.constructor (rule := former "halts" "wff" [codeSort, natSort]) (by simp [language])
      (former_notBare _ _ _ (by simp)) (.cons trivial rfl (hasType_code d) (.cons trivial rfl (hasType_num n) .nil))),
    ?_, ?_, ?_⟩ <;>
  simp [haltsP, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, isObjectPattern,
    isObjectPatternList, Pattern.isWellScopedAt, Pattern.isWellScopedListAt, codePattern_object d, num_object n,
    WellSorted.ScopeSafeAt]

/-- **`true` is an object term of the sort of judgments.** -/
theorem true_wellSorted {L : LanguageDef.Source} (terms : L.terms = judgmentTerms) :
    OpenPatternWellSorted L FreeTypeContext.empty [] judgmentSort trueP := by
  refine ⟨HasType.constructor (rule := former "true" "wff" []) (by rw [terms]; simp [judgmentTerms])
    (former_notBare _ _ _ (by simp)) .nil, ?_, ?_, ?_⟩ <;>
  simp [trueP, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, isObjectPattern,
    isObjectPatternList, Pattern.isWellScopedAt, Pattern.isWellScopedListAt, WellSorted.ScopeSafeAt]

/-! ## Codes of halting judgments -/

/-- The code of an application of a label to two patterns, from their codes. -/
def applyCode (label : String) (first second : ℕ) : ℕ :=
  Nat.pair 2 (Nat.pair (stringCode label) (Nat.succ (Nat.pair first (Nat.succ (Nat.pair second 0)))))

/-- The code of an application of a label to one pattern, from its code. -/
def applyCode₁ (label : String) (argument : ℕ) : ℕ :=
  Nat.pair 2 (Nat.pair (stringCode label) (Nat.succ (Nat.pair argument 0)))

/-- **The code of the pattern of a code**, by recursion on the code. -/
def codePatternCode (d : Code) : ℕ :=
  Nat.Partrec.Code.recOn d (patternCode czeroP) (patternCode csuccP) (patternCode cleftP) (patternCode crightP)
    (fun _ _ first second => applyCode "cpair" first second) (fun _ _ first second => applyCode "ccomp" first second)
    (fun _ _ first second => applyCode "cprec" first second) (fun _ argument => applyCode₁ "crfind" argument)

theorem codePatternCode_eq (d : Code) : codePatternCode d = patternCode (codePattern d) := by
  induction d with
  | zero | succ | left | right => rfl
  | pair f g ihf ihg =>
      rw [show codePatternCode (.pair f g) = applyCode "cpair" (codePatternCode f) (codePatternCode g) from rfl, ihf,
        ihg]
      simp [applyCode, codePattern, cpairP, patternCode, patternListCode]
  | comp f g ihf ihg =>
      rw [show codePatternCode (.comp f g) = applyCode "ccomp" (codePatternCode f) (codePatternCode g) from rfl, ihf,
        ihg]
      simp [applyCode, codePattern, ccompP, patternCode, patternListCode]
  | prec f g ihf ihg =>
      rw [show codePatternCode (.prec f g) = applyCode "cprec" (codePatternCode f) (codePatternCode g) from rfl, ihf,
        ihg]
      simp [applyCode, codePattern, cprecP, patternCode, patternListCode]
  | rfind' f ih =>
      rw [show codePatternCode (.rfind' f) = applyCode₁ "crfind" (codePatternCode f) from rfl, ih]
      simp [applyCode₁, codePattern, crfindP, patternCode, patternListCode]

theorem applyCode_primrec (label : String) : Primrec₂ (applyCode label) :=
  Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp (Primrec.const _) (Primrec.succ.comp
    (Primrec₂.natPair.comp Primrec.fst (Primrec.succ.comp (Primrec₂.natPair.comp Primrec.snd (Primrec.const 0))))))

theorem applyCode₁_primrec (label : String) : Primrec (applyCode₁ label) :=
  Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp (Primrec.const _) (Primrec.succ.comp
    (Primrec₂.natPair.comp Primrec.id (Primrec.const 0))))

/-- The code of the pattern of a code is primitive recursive in the code. -/
theorem codePatternCode_primrec : Primrec codePatternCode := by
  have binary : ∀ label : String, Primrec fun input : Code × Code × Code × ℕ × ℕ =>
      applyCode label input.2.2.2.1 input.2.2.2.2 := fun label =>
    (applyCode_primrec label).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Nat.Partrec.Code.primrec_recOn (c := fun d : Code => d) Primrec.id (Primrec.const _) (Primrec.const _)
    (Primrec.const _) (Primrec.const _) (binary "cpair") (binary "ccomp") (binary "cprec")
    ((applyCode₁_primrec "crfind").comp (Primrec.snd.comp Primrec.snd))

/-- **The code of the judgment that a code halts on `0` is computable.** -/
theorem haltsJudgment_computable : Computable fun d : Code => patternCode (haltsP (codePattern d) (num 0)) := by
  refine ((applyCode_primrec "halts").comp codePatternCode_primrec (Primrec.const (patternCode (num 0)))).to_comp.of_eq
    fun d => ?_
  rw [codePatternCode_eq]
  simp [applyCode, haltsP, patternCode, patternListCode]

/-! ## The moves are not decidable -/

section Moves

variable {out : ModuleProgram.Output judgmentSort}

/-- The empty relation environment answers no query, so its answers are sorted. -/
theorem empty_sortedRows : out.entry.SortedRows RelationEnv.empty := fun _ inside => by
  simp [RelationEnv.empty] at inside

/-- The closed context has no variable of a collection type. -/
theorem closed_legal : ([] : List TypeExpr) ∈ collectionFreeContexts FreeTypeContext.empty :=
  ⟨fun _ _ found => by simp [FreeTypeContext.empty] at found, fun _ inside => absurd inside List.not_mem_nil⟩

/-- **The moves of the module of judgments at the sort of judgments are not decidable on codes.** -/
theorem judgmentMoves_undecidable (compiled : ModuleProgram.compileAt [] judgmentModule judgmentSort [] = .ok out)
    (cores : out.entry.language.eraseBinderMetadata.rewrites.map ruleCore = judgmentRewrites.map ruleCore)
    (terms : out.entry.language.eraseBinderMetadata.terms = judgmentTerms)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) :
    ¬ DecidableSteps (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata [] judgmentSort)
      (ObjectMove RelationEnv.empty out.entry.language.eraseBinderMetadata [] judgmentSort)) := by
  rintro ⟨test, computable, agrees⟩
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨fun d => test (patternCode (haltsP (codePattern d) (num 0)),
    patternCode trueP), computable.comp (haltsJudgment_computable.pair (Computable.const _)), ?_⟩
  funext d
  apply propext
  let judgment : ObjectTerm out.entry.language.eraseBinderMetadata [] judgmentSort :=
    ⟨haltsP (codePattern d) (num 0), halts_wellSorted terms d 0⟩
  let truth : ObjectTerm out.entry.language.eraseBinderMetadata [] judgmentSort := ⟨trueP, true_wellSorted terms⟩
  refine Iff.trans ?_ (agrees judgment truth).symm
  show _ ↔ ObjectMove RelationEnv.empty out.entry.language.eraseBinderMetadata [] judgmentSort judgment truth
  rw [SourceSemantics.objectMove_iff_step compiled free RelationEnv.empty empty_sortedRows closed_legal]
  exact (judgment_step_iff cores d 0).symm

end Moves

/-! ## The may grade is needed -/

/-- **The may grade is needed, on a presentation the compiler accepts.** The compiler accepts the module of judgments
at the sort of judgments; its moves are not decidable on codes; for every infinite type of names the run of the
compiled clauses hosts them in the may sense; and no weak correspondence with computable data carries them into any
target with computable successor lists. -/
theorem judgments_may_grade :
    ∃ out : ModuleProgram.Output judgmentSort, ModuleProgram.compileAt [] judgmentModule judgmentSort [] = .ok out ∧
      ¬ DecidableSteps (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata [] judgmentSort)
        (ObjectMove RelationEnv.empty out.entry.language.eraseBinderMetadata [] judgmentSort)) ∧
      ∀ (O : Type) [DecidableEq O] [Infinite O],
        Nonempty (MayHosting
            (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata [] judgmentSort)
              (ObjectMove RelationEnv.empty out.entry.language.eraseBinderMetadata [] judgmentSort))
            (programSystem O (runProgram (premiseRelations RelationEnv.empty out.entry.language.eraseBinderMetadata)
              out.clauses EquationRules.moves))) ∧
          ∀ (target : GSLT.{0}) [Coded target.Term], ComputableSuccessors target →
            ∀ C : WeakCorrespondence
              (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata [] judgmentSort)
                (ObjectMove RelationEnv.empty out.entry.language.eraseBinderMetadata [] judgmentSort)) target,
              ¬ ComputableData C := by
  obtain ⟨out, compiled, cores, terms, free⟩ := judgment_compiled
  have undecidable := judgmentMoves_undecidable compiled cores terms free
  exact ⟨out, compiled, undecidable, fun O _ _ => may_grade_necessary compiled RelationEnv.empty empty_sortedRows
    (EquationRules.Controls.empty_dataRows _) closed_legal O undecidable⟩

#print axioms stepAt_transfer
#print axioms nowhere_diverges
#print axioms judgment_step_iff
#print axioms halts_wellSorted
#print axioms haltsJudgment_computable
#print axioms judgmentMoves_undecidable
#print axioms judgments_may_grade

end Mettapedia.GSLT.Compilation.Hosting.Limits
