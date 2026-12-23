module

public import Mettapedia.Languages.PartrecMachine.HistoryEquivalence
public import Mettapedia.Languages.PartrecMachine.Rice
public import Mettapedia.GSLT.LanguageDef.EffectiveSection
public import Mettapedia.OSLF.MeTTaIL.LinearEquations
public import Mettapedia.OSLF.MeTTaIL.PatternCoded
public import Mettapedia.Computability.CodedRelations

/-!
# An interactive theory with undecidable static equivalence

The history theory is an interactive GSLT whose static equivalence on the
interacting sort is not decidable, and which therefore has no effective
section.

The witness is one family of pairs of closed histories.  Fix a universal
program of the machine.  For each number `n`, let `c n` be the pending
evaluation of that program on the input `[n, 0]`, which runs the partial
recursive function with code `n` on `0`.  The two histories `Now(c n)` and
`Flag(c n)` are equal exactly when that function halts on `0`.

* The codes of the two histories are computable functions of `n`: only a
  unary numeral varies.
* The predicate "`Now(c n)` equals `Flag(c n)`" is not computable: it is the
  halting problem.
* An effective section would decide the predicate.  So no section of the
  history theory is effective, although, like every theory, it has sections.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.PartrecMachine

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.GSLT.LanguageDef
open Turing.ToPartrec

/-! ## The family -/

/-- The universal program pending on the input `[index, 0]`. -/
noncomputable def probe (index : ℕ) : Pattern :=
  normalTerm universal .halt [index, 0]

theorem probe_inImage (index : ℕ) : InImage (probe index) :=
  .inl ⟨universal, .halt, [index, 0], rfl⟩

/-- The probe halts exactly when the partial recursive function with that
code halts on `0`. -/
theorem probe_halts_iff (index : ℕ) :
    Halts (probe index) ↔ ((Denumerable.ofNat Nat.Partrec.Code index).eval 0).Dom := by
  unfold Halts probe
  simp only [adequacy, universal_eval, Part.map_eq_map, Part.mem_map_iff, Part.dom_iff_mem]
  constructor
  · rintro ⟨output, value, member, -⟩
    exact ⟨value, member⟩
  · rintro ⟨value, member⟩
    exact ⟨[value], value, member, rfl⟩

/-- The halting problem, indexed by the numbers of codes. -/
theorem halting_family_not_computable :
    ¬ ComputablePred fun index : ℕ =>
      ((Denumerable.ofNat Nat.Partrec.Code index).eval 0).Dom := by
  rintro ⟨decidable, computable⟩
  apply ComputablePred.halting_problem 0
  refine ComputablePred.of_eq
    (p := fun code : Nat.Partrec.Code =>
      ((Denumerable.ofNat Nat.Partrec.Code (Encodable.encode code)).eval 0).Dom)
    ⟨fun code => decidable (Encodable.encode code), computable.comp Computable.encode⟩ ?_
  intro code
  rw [Denumerable.ofNat_encode]

/-- Halting of the probe is not decidable. -/
theorem probe_halts_not_computable : ¬ ComputablePred fun index : ℕ => Halts (probe index) :=
  fun decided => halting_family_not_computable (decided.of_eq probe_halts_iff)

/-- `Now` of the probe, as a member of the fibre. -/
noncomputable def nowProbe (index : ℕ) : historyTheory.toGSLT.Term :=
  nowTerm (probe index) (probe_inImage index)

/-- `Flag` of the probe, as a member of the fibre. -/
noncomputable def flagProbe (index : ℕ) : historyTheory.toGSLT.Term :=
  flagTerm (probe index) (probe_inImage index)

/-- **The static equivalence of the history theory is not decidable.**  No
computable procedure decides, given `n`, whether the two histories of the
`n`th probe are equal. -/
theorem equivalence_not_computable :
    ¬ ComputablePred fun index : ℕ =>
      historyTheory.toGSLT.equations.r (nowProbe index) (flagProbe index) := by
  intro decided
  apply probe_halts_not_computable
  refine decided.of_eq fun index => ?_
  exact now_equivalent_flag_iff (probe_inImage index)

/-! ## The codes of the family are computable -/

/-- The code of a constructor application, from the code of its label and the
code of its argument list. -/
def applyCode (label arguments : ℕ) : ℕ := Nat.pair 2 (Nat.pair label arguments)

/-- The code of a nonempty list, from the codes of its head and tail. -/
def consCode (head tail : ℕ) : ℕ := Nat.succ (Nat.pair head tail)

theorem patternCode_apply (label : String) (arguments : List Pattern) :
    patternCode (.apply label arguments) =
      applyCode (stringCode label) (patternListCode arguments) := by
  simp [patternCode, applyCode]

theorem patternListCode_cons (pattern : Pattern) (patterns : List Pattern) :
    patternListCode (pattern :: patterns) =
      consCode (patternCode pattern) (patternListCode patterns) := by
  simp [patternListCode, consCode]

theorem primrec_applyCode : Primrec₂ applyCode :=
  Primrec₂.natPair.comp₂ (Primrec₂.const 2) Primrec₂.natPair

theorem primrec_consCode : Primrec₂ consCode :=
  Primrec.succ.comp₂ Primrec₂.natPair

/-- The code of the successor of a numeral, from the code of the numeral. -/
def successorCode (code : ℕ) : ℕ := applyCode (stringCode "Succ") (consCode code 0)

/-- The code of the unary numeral. -/
def numeralCode (index : ℕ) : ℕ := successorCode^[index] (applyCode (stringCode "Zero") 0)

theorem patternCode_encNat (index : ℕ) : patternCode (encNat index) = numeralCode index := by
  induction index with
  | zero => simp [encNat, numeralCode, patternCode_apply, patternListCode]
  | succ index recurse =>
      rw [numeralCode, Function.iterate_succ_apply', ← numeralCode, ← recurse]
      simp [encNat, successorCode, patternCode_apply, patternListCode, consCode]

theorem primrec_successorCode : Primrec successorCode :=
  primrec_applyCode.comp (Primrec.const _)
    (primrec_consCode.comp Primrec.id (Primrec.const 0))

theorem primrec_numeralCode : Primrec numeralCode :=
  Primrec.nat_iterate Primrec.id (Primrec.const _) (primrec_successorCode.comp₂ Primrec₂.right)

/-- The code of the probe, from the code of its numeral. -/
noncomputable def probeCode (numeral : ℕ) : ℕ :=
  applyCode (stringCode "Normal")
    (consCode (patternCode (encCode universal))
      (consCode (patternCode (encCont .halt))
        (consCode
          (applyCode (stringCode "Cons")
            (consCode numeral (consCode (patternCode (encNats [0])) 0)))
          0)))

theorem patternCode_probe (index : ℕ) :
    patternCode (probe index) = probeCode (numeralCode index) := by
  rw [← patternCode_encNat]
  simp [probe, normalTerm, encNats, probeCode, patternCode_apply, patternListCode, consCode]

theorem primrec_probeCode : Primrec probeCode :=
  primrec_applyCode.comp (Primrec.const _)
    (primrec_consCode.comp (Primrec.const _)
      (primrec_consCode.comp (Primrec.const _)
        (primrec_consCode.comp
          (primrec_applyCode.comp (Primrec.const _)
            (primrec_consCode.comp Primrec.id (Primrec.const _)))
          (Primrec.const 0))))

/-- The code of `Now` of the probe is a computable function of the index. -/
theorem computable_patternCode_now_probe :
    Computable fun index => patternCode (now (probe index)) := by
  have primrec : Primrec fun index =>
      applyCode (stringCode "Now") (consCode (probeCode (numeralCode index)) 0) :=
    primrec_applyCode.comp (Primrec.const _)
      (primrec_consCode.comp (primrec_probeCode.comp primrec_numeralCode) (Primrec.const 0))
  refine primrec.to_comp.of_eq fun index => ?_
  rw [now, patternCode_apply, patternListCode_cons, patternCode_probe]
  rfl

/-- The code of `Flag` of the probe is a computable function of the index. -/
theorem computable_patternCode_flag_probe :
    Computable fun index => patternCode (flag (probe index)) := by
  have primrec : Primrec fun index =>
      applyCode (stringCode "Flag") (consCode (probeCode (numeralCode index)) 0) :=
    primrec_applyCode.comp (Primrec.const _)
      (primrec_consCode.comp (primrec_probeCode.comp primrec_numeralCode) (Primrec.const 0))
  refine primrec.to_comp.of_eq fun index => ?_
  rw [flag, patternCode_apply, patternListCode_cons, patternCode_probe]
  rfl

/-- The same, for the members of the fibre. -/
theorem computable_code_nowProbe :
    Computable fun index => historyTheory.termCode (nowProbe index) :=
  computable_patternCode_now_probe

/-- The same, for the members of the fibre. -/
theorem computable_code_flagProbe :
    Computable fun index => historyTheory.termCode (flagProbe index) :=
  computable_patternCode_flag_probe

/-! ## No effective section -/

/-- **The history theory has no effective section.**  A section tracked by a
computable function on codes would decide the halting problem. -/
theorem historyTheory_no_effective_section
    (canonical : ComputableCanonicalSection historyTheory) : ¬ canonical.Effective :=
  fun effective => equivalence_not_computable
    (effective.computablePred computable_code_nowProbe computable_code_flagProbe)

/-- The history theory has sections, as every theory does, and none of them
is effective: effectiveness, not the existence of a section, is what fails. -/
theorem historyTheory_sections_not_effective :
    Nonempty (ComputableCanonicalSection historyTheory) ∧
      ∀ canonical : ComputableCanonicalSection historyTheory, ¬ canonical.Effective :=
  ⟨⟨ComputableCanonicalSection.ofChoice historyTheory⟩, historyTheory_no_effective_section⟩

/-- The two members of a pair can be different: for the code of a function
that diverges on `0`, `Now` and `Flag` of the probe are not equal. -/
theorem probe_separated {index : ℕ}
    (diverges : ¬ ((Denumerable.ofNat Nat.Partrec.Code index).eval 0).Dom) :
    ¬ historyTheory.toGSLT.equations.r (nowProbe index) (flagProbe index) :=
  now_not_equivalent_flag_of_diverges (probe_inImage index)
    fun halts => diverges ((probe_halts_iff index).mp halts)

/-- And they can be equal: for the code of a function that halts on `0`. -/
theorem probe_identified {index : ℕ}
    (halts : ((Denumerable.ofNat Nat.Partrec.Code index).eval 0).Dom) :
    historyTheory.toGSLT.equations.r (nowProbe index) (flagProbe index) :=
  (now_equivalent_flag_iff (probe_inImage index)).mpr ((probe_halts_iff index).mpr halts)

/-! ## Two unconditional instances -/

/-- The constant-zero program on the empty input, pending. -/
def zeroRun : Pattern := normalTerm .zero' .halt []

theorem zeroRun_inImage : InImage zeroRun := .inl ⟨.zero', .halt, [], rfl⟩

/-- The constant-zero program halts, so its two histories are equal. -/
theorem zeroRun_identified :
    historyTheory.toGSLT.equations.r (nowTerm zeroRun zeroRun_inImage)
      (flagTerm zeroRun zeroRun_inImage) :=
  (now_equivalent_flag_iff zeroRun_inImage).mpr
    ⟨[0], (adequacy .zero' [] [0]).mpr (by simp [Code.eval])⟩

/-- The silent program on the empty input, pending. -/
noncomputable def silentRun : Pattern := normalTerm silent .halt []

theorem silentRun_inImage : InImage silentRun := .inl ⟨silent, .halt, [], rfl⟩

/-- The silent program never halts, so its two histories are different
members of the quotient. -/
theorem silentRun_separated :
    ¬ historyTheory.toGSLT.equations.r (nowTerm silentRun silentRun_inImage)
      (flagTerm silentRun silentRun_inImage) :=
  now_not_equivalent_flag_of_diverges silentRun_inImage fun ⟨output, path⟩ =>
    divergence_has_no_halted_reduct (silent_eval []) output path

end Mettapedia.Languages.PartrecMachine

/-! ## The word problem of the history machine, in the reference semantics

The history machine records the runs of the partial-recursive machine by equations: `Now(c) = Then(c, Now(c'))` and
`Then(c, Flag(c')) = Flag(c)` for each rule `c ⟶ c'` of the machine, and `Now(Halt(w)) = Flag(Halt(w))`. These laws
are unconditional and first order, so on terms without binder names the declared equality of the reference semantics
is the equality the laws generate literally (`equivalent_iff_onePass_of_canonical`). Reading a history as a claim,
every law relates history terms to history terms and preserves the truth of the claim, in every context
(`sameClaim_of_equivalent`).

* For an encoded configuration `c`, `Now(c)` and `Flag(c)` are equal exactly when `c` halts
  (`equivalent_iff_halts`). The declared equality is the word problem of a finite presentation: no test on codes
  decides it, by reduction from Mathlib's `ComputablePred.halting_problem` (`equivalent_not_decidable`). Post and
  Markov proved the word problem of finite semigroup presentations undecidable.
* The single rewrite rule `Meet(Wait(x), Give(y)) ⇒ Meet(x, y)` carries the word problem into the step relation
  modulo the equations: `Meet(Wait(Now(c)), Give(Flag(c)))` steps to `Meet(Flag(c), Flag(c))` modulo the equations
  exactly when `c` halts (`stepModulo_iff_halts`), so that relation is not decidable on codes either
  (`stepModulo_not_decidable`).

References: E. L. Post, *Recursive unsolvability of a problem of Thue*, J. Symbolic Logic 12 (1947) 1–11;
A. A. Markov, *On the impossibility of certain algorithms in the theory of associative systems*, C. R. (Doklady)
Acad. Sci. URSS (N.S.) 55 (1947) 583–586 (Russian original: Doklady Akad. Nauk SSSR 55 (1947) 587–590). -/

namespace Mettapedia.Languages.PartrecMachine

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.MatchBindingExtension
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.EquationSemantics

/-! ### The laws, as data -/

/-- The equations of the history machine are unconditional, first order, read both ways, and matched exactly. -/
theorem historyEquations_plain :
    historyMachine.equations.all (fun equation =>
      equation.premises.isEmpty && Mettapedia.OSLF.MeTTaIL.ReferenceStep.firstOrder equation.left &&
        Mettapedia.OSLF.MeTTaIL.ReferenceStep.firstOrder equation.right &&
          Mettapedia.OSLF.MeTTaIL.ReferenceStep.readsOriented equation .forward &&
            Mettapedia.OSLF.MeTTaIL.ReferenceStep.readsOriented equation .reverse &&
              Pattern.isMatchCorrect equation.left && Pattern.isMatchCorrect equation.right) = true := by
  decide +kernel

theorem historyMachine_firstOrder : Mettapedia.OSLF.MeTTaIL.ReferenceStep.FirstOrderEquations historyMachine := by
  intro equation membership
  have plain := List.all_eq_true.mp historyEquations_plain equation membership
  simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
  obtain ⟨⟨⟨⟨⟨⟨premises, left⟩, right⟩, forward⟩, reverse⟩, -⟩, -⟩ := plain
  exact ⟨premises, left, right, fun orientation => by cases orientation <;> assumption⟩

theorem historyEquations_matchCorrect {equation : Equation} (membership : equation ∈ historyMachine.equations) :
    Pattern.isMatchCorrect equation.left = true ∧ Pattern.isMatchCorrect equation.right = true := by
  have plain := List.all_eq_true.mp historyEquations_plain equation membership
  simp only [Bool.and_eq_true] at plain
  exact ⟨plain.1.2, plain.2⟩

theorem historyMachine_unconditional : Mettapedia.OSLF.MeTTaIL.ReferenceStep.UnconditionalEquations historyMachine :=
  fun equation membership => (historyMachine_firstOrder equation membership).1

theorem historyMachine_aligned : Mettapedia.OSLF.MeTTaIL.ReferenceStep.EquationsAligned historyMachine := by
  have aligned : historyMachine.equations.all Mettapedia.OSLF.MeTTaIL.ReferenceStep.equationAligned = true := by
    decide +kernel
  exact fun equation membership => List.all_eq_true.mp aligned equation membership

/-- The rewrite rule is undeclared and first order, its sites have no binder, and its left side is matched
exactly. -/
theorem meetRule_plain :
    meetRule.bindings = none ∧ Mettapedia.OSLF.MeTTaIL.ReferenceStep.firstOrder meetRule.left = true ∧
      Mettapedia.OSLF.MeTTaIL.ReferenceStep.firstOrder meetRule.right = true ∧
        binderFree (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.schematic.sites meetRule) = true ∧
          Pattern.isMatchCorrect meetRule.left = true :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### History terms are preserved -/

/-- The configuration under `Flag` in a history term is encoded. -/
theorem HistTerm.flag_inv {configuration : Pattern} (term : HistTerm (flag configuration)) :
    InImage configuration := by
  rcases HistTerm.apply_inv term with ⟨wrong, -⟩ | ⟨wrong, -⟩ | ⟨-, _, same, image⟩ |
    ⟨wrong, -⟩ | ⟨wrong, -⟩ | ⟨wrong, -⟩
  · exact absurd wrong (by decide)
  · exact absurd wrong (by decide)
  · obtain rfl : configuration = _ := by simpa using same
    exact image
  all_goals exact absurd wrong (by decide)

theorem canonical_of_histTerm {pattern : Pattern} (term : HistTerm pattern) :
    pattern.hasCanonicalBinderMetadata = true :=
  (HistTerm.typed term).2.2

theorem histTerm_now_iff_flag (configuration : Pattern) :
    HistTerm (now configuration) ↔ HistTerm (flag configuration) :=
  ⟨fun term => .ofFlag (HistTerm.now_inv term), fun term => .ofNow (HistTerm.flag_inv term)⟩

theorem histTerm_now_iff_andThen {first second : Pattern} (reduct : InImage first → InImage second) :
    HistTerm (now first) ↔ HistTerm (andThen first (now second)) :=
  ⟨fun term => .ofThen (HistTerm.now_inv term) (.ofNow (reduct (HistTerm.now_inv term))),
    fun term => .ofNow (HistTerm.andThen_inv term).1⟩

theorem histTerm_flag_iff_andThen {first second : Pattern} (reduct : InImage first → InImage second) :
    HistTerm (flag first) ↔ HistTerm (andThen first (flag second)) :=
  ⟨fun term => .ofThen (HistTerm.flag_inv term) (.ofFlag (reduct (HistTerm.flag_inv term))),
    fun term => .ofFlag (HistTerm.andThen_inv term).1⟩

/-- Matched against `X(l)`, the right side of a machine rule is instantiated to a reduct of its left side. -/
theorem reduct_of_single {rule : RewriteRule} (inRules : rule ∈ rewrites) {label : String}
    {bindings : Bindings} {redex : Pattern} (matched : bindings ∈ matchPattern (.apply label [rule.left]) redex) :
    InImage (applyBindings bindings rule.left) → InImage (applyBindings bindings rule.right) := by
  obtain ⟨term, rfl, inner⟩ := mem_matchPattern_apply_one.mp matched
  rw [matchPattern_correct inner (rule_left_matchCorrect inRules)]
  exact fun image => reduct_inImage image (reduces_of_match inRules inner)

/-- Matched against `Then(l, X(r))`, the same holds: the bindings of the right side extend those of the left. -/
theorem reduct_of_pair {rule : RewriteRule} (inRules : rule ∈ rewrites) {label : String}
    (correct : Pattern.isMatchCorrect (andThen rule.left (.apply label [rule.right])) = true)
    {bindings : Bindings} {redex : Pattern}
    (matched : bindings ∈ matchPattern (andThen rule.left (.apply label [rule.right])) redex) :
    InImage (applyBindings bindings rule.left) → InImage (applyBindings bindings rule.right) := by
  obtain ⟨first, rest, leftBindings, rightBindings, rfl, leftMatched, -, merged⟩ :=
    mem_matchPattern_apply_two matched
  have whole : andThen (applyBindings bindings rule.left) (applyBindings bindings (.apply label [rule.right])) =
      andThen first rest := by
    rw [← applyBindings_andThen]
    exact matchPattern_correct matched correct
  rw [(andThen_injective whole).1]
  intro image
  have step : Reduces first (applyBindings leftBindings rule.right) := reduces_of_match inRules leftMatched
  have same : applyBindings bindings rule.right = applyBindings leftBindings rule.right :=
    applyBindings_eq_of_extends_of_ground (rule_right_matchCorrect inRules)
      (fun _ _ found => mergeBindings_subsumed_left merged found) (inImage_isGround (reduct_inImage image step))
  rw [same]
  exact reduct_inImage image step

/-- **Every instance of a law relates history terms to history terms**, in both directions. -/
theorem equationInstance_histTerm {base : BasePremiseEvaluator} {redex contractum : Pattern}
    (authored : EquationInstance base historyMachine redex contractum) :
    HistTerm redex ↔ HistTerm contractum := by
  obtain ⟨fuel, located⟩ := authored
  cases located with
  | @forward equation _ _ initial final membership _ matched premises applied =>
      obtain ⟨leftCorrect, -⟩ := historyEquations_matchCorrect membership
      rcases mem_historyEquations membership with rfl | ⟨rule, inRules, rfl⟩ | ⟨rule, inRules, rfl⟩
      · cases premises
        rw [← matchPattern_correct matched leftCorrect, ← applied]
        show HistTerm (applyBindings initial (now (.apply "Halt" [.fvar "w"]))) ↔
          HistTerm (applyBindings initial (flag (.apply "Halt" [.fvar "w"])))
        rw [applyBindings_now, applyBindings_flag]
        exact histTerm_now_iff_flag _
      · cases premises
        rw [← matchPattern_correct matched leftCorrect, ← applied]
        show HistTerm (applyBindings initial (now rule.left)) ↔
          HistTerm (applyBindings initial (andThen rule.left (now rule.right)))
        rw [applyBindings_now, applyBindings_andThen, applyBindings_now]
        exact histTerm_now_iff_andThen (reduct_of_single inRules matched)
      · cases premises
        rw [← matchPattern_correct matched leftCorrect, ← applied]
        show HistTerm (applyBindings initial (andThen rule.left (flag rule.right))) ↔
          HistTerm (applyBindings initial (flag rule.left))
        rw [applyBindings_andThen, applyBindings_flag, applyBindings_flag]
        exact (histTerm_flag_iff_andThen (reduct_of_pair inRules (label := "Flag") leftCorrect matched)).symm
  | @reverse equation _ _ initial final membership _ matched premises applied =>
      obtain ⟨-, rightCorrect⟩ := historyEquations_matchCorrect membership
      rcases mem_historyEquations membership with rfl | ⟨rule, inRules, rfl⟩ | ⟨rule, inRules, rfl⟩
      · cases premises
        rw [← matchPattern_correct matched rightCorrect, ← applied]
        show HistTerm (applyBindings initial (flag (.apply "Halt" [.fvar "w"]))) ↔
          HistTerm (applyBindings initial (now (.apply "Halt" [.fvar "w"])))
        rw [applyBindings_now, applyBindings_flag]
        exact (histTerm_now_iff_flag _).symm
      · cases premises
        rw [← matchPattern_correct matched rightCorrect, ← applied]
        show HistTerm (applyBindings initial (andThen rule.left (now rule.right))) ↔
          HistTerm (applyBindings initial (now rule.left))
        rw [applyBindings_now, applyBindings_andThen, applyBindings_now]
        exact (histTerm_now_iff_andThen (reduct_of_pair inRules (label := "Now") rightCorrect matched)).symm
      · cases premises
        rw [← matchPattern_correct matched rightCorrect, ← applied]
        show HistTerm (applyBindings initial (flag rule.left)) ↔
          HistTerm (applyBindings initial (andThen rule.left (flag rule.right)))
        rw [applyBindings_andThen, applyBindings_flag, applyBindings_flag]
        exact histTerm_flag_iff_andThen (reduct_of_single inRules matched)
  | declared membership notRaw _ =>
      rcases mem_historyEquations membership with rfl | ⟨rule, inRules, rfl⟩ | ⟨rule, inRules, rfl⟩ <;>
        rw [readsRaw_of_none rfl] at notRaw <;> cases notRaw
  | moving membership notPlain _ _ _ _ => exact absurd (keepsPlace_of_history membership) (by simp [notPlain])

/-- **History terms are preserved in context**: replacing a term headed by a history constructor inside a history
term by a history term gives a history term. -/
theorem histTerm_fill :
    ∀ (context : OneHoleContext) {redex contractum : Pattern}, 1 ≤ redex.weigh histWeight →
      (HistTerm redex → HistTerm contractum) → HistTerm (context.fill redex) → HistTerm (context.fill contractum)
  | .hole, _, _, _, forward, source => forward source
  | .apply label before inner after, redex, contractum, heavy, forward, source => by
      simp only [OneHoleContext.fill] at source ⊢
      rcases HistTerm.apply_inv source with
        ⟨rfl, configuration, shape, image⟩ |
        ⟨rfl, configuration, history, shape, image, historyTerm⟩ |
        ⟨rfl, configuration, shape, image⟩ |
        ⟨rfl, left, right, shape, leftTerm, rightTerm⟩ |
        ⟨rfl, history, shape, historyTerm⟩ |
        ⟨rfl, history, shape, historyTerm⟩
      · obtain ⟨rfl, rfl, rfl⟩ := append_cons_eq_singleton shape
        exact absurd image (not_inImage_fill heavy)
      · rcases append_cons_eq_pair shape with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd image (not_inImage_fill heavy)
        · exact HistTerm.ofThen image (histTerm_fill inner heavy forward historyTerm)
      · obtain ⟨rfl, rfl, rfl⟩ := append_cons_eq_singleton shape
        exact absurd image (not_inImage_fill heavy)
      · rcases append_cons_eq_pair shape with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact HistTerm.ofMeet (histTerm_fill inner heavy forward leftTerm) rightTerm
        · exact HistTerm.ofMeet leftTerm (histTerm_fill inner heavy forward rightTerm)
      · obtain ⟨rfl, rfl, rfl⟩ := append_cons_eq_singleton shape
        exact HistTerm.ofWait (histTerm_fill inner heavy forward historyTerm)
      · obtain ⟨rfl, rfl, rfl⟩ := append_cons_eq_singleton shape
        exact HistTerm.ofGive (histTerm_fill inner heavy forward historyTerm)
  | .lambda _ _, _, _, _, _, source => by
      obtain ⟨label, arguments, shape⟩ := source.exists_apply
      simp [OneHoleContext.fill] at shape
  | .multiLambda _ _ _, _, _, _, _, source => by
      obtain ⟨label, arguments, shape⟩ := source.exists_apply
      simp [OneHoleContext.fill] at shape
  | .substBody _ _, _, _, _, _, source => by
      obtain ⟨label, arguments, shape⟩ := source.exists_apply
      simp [OneHoleContext.fill] at shape
  | .substReplacement _ _, _, _, _, _, source => by
      obtain ⟨label, arguments, shape⟩ := source.exists_apply
      simp [OneHoleContext.fill] at shape
  | .collection _ _ _ _ _, _, _, _, _, source => by
      obtain ⟨label, arguments, shape⟩ := source.exists_apply
      simp [OneHoleContext.fill] at shape

/-! ### Equal terms make the same claim -/

/-- Two patterns make the same claim: both are history terms or neither is, and when they are, their claims are
equally true. -/
def SameClaim (left right : Pattern) : Prop :=
  (HistTerm left ↔ HistTerm right) ∧ (HistTerm left → (Holds left ↔ Holds right))

theorem zeroRun_halts : Halts zeroRun := (now_equivalent_flag_iff zeroRun_inImage).mp zeroRun_identified

theorem silentRun_diverges : ¬ Halts silentRun :=
  fun halts => silentRun_separated ((now_equivalent_flag_iff silentRun_inImage).mpr halts)

/-- A history term and a term that is not one make different claims. -/
example : ¬ SameClaim (now zeroRun) (.apply "Halt" []) := by
  rintro ⟨same, -⟩
  rcases HistTerm.apply_inv (same.mp (.ofNow zeroRun_inImage)) with ⟨wrong, -⟩ | ⟨wrong, -⟩ | ⟨wrong, -⟩ |
    ⟨wrong, -⟩ | ⟨wrong, -⟩ | ⟨wrong, -⟩ <;> exact absurd wrong (by decide)

/-- A halting run and its finished record make the same claim. -/
example : SameClaim (now zeroRun) (flag zeroRun) :=
  ⟨histTerm_now_iff_flag zeroRun, fun _ => ⟨fun _ => .ofFlag _, fun _ => holds_now_iff.mpr zeroRun_halts⟩⟩

theorem sameClaim_of_contextStep {base : BasePremiseEvaluator} {source target : Pattern}
    (step : EquationContextStep base historyMachine source target) : SameClaim source target := by
  cases step with
  | inContext context generator =>
      rcases generator with authored | derived
      · have preserves := equationInstance_preservesClaim authored
        have terms := equationInstance_histTerm authored
        have forward := histTerm_fill context preserves.1 terms.mp
        have backward := histTerm_fill context preserves.2.1 terms.mpr
        exact ⟨⟨forward, backward⟩, fun term => holds_fill_iff context term (forward term) preserves⟩
      · exact absurd derived (historyMachine_no_derivedInstance _ _)

theorem sameClaim_of_equationEquiv {base : BasePremiseEvaluator} {source target : Pattern}
    (related : EquationEquiv base historyMachine source target) : SameClaim source target := by
  unfold EquationEquiv at related
  induction related with
  | rel _ _ step => exact sameClaim_of_contextStep step
  | refl _ => exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  | symm _ _ _ recurse => exact ⟨recurse.1.symm, fun term => (recurse.2 (recurse.1.mpr term)).symm⟩
  | trans _ _ _ _ _ first second =>
      exact ⟨first.1.trans second.1, fun term => (first.2 term).trans (second.2 (first.1.mp term))⟩

/-- **The declared equality of the history machine preserves claims, up to binder names.** -/
theorem sameClaim_of_equivalent {env : RelationEnv} {source target : Pattern}
    (related : Mettapedia.OSLF.MeTTaIL.ReferenceStep.Equivalent env historyMachine source target) :
    SameClaim source.eraseBinderMetadata target.eraseBinderMetadata :=
  sameClaim_of_equationEquiv
    ((Mettapedia.OSLF.MeTTaIL.ReferenceStep.equivalent_iff_unconditional (relEnv := env) (language := historyMachine)
      historyMachine_unconditional historyMachine_aligned).mpr
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.equivalent_erase historyMachine_firstOrder
        historyMachine_no_derivedInstance related))

/-- The equation steps of the history analysis are steps of the declared equality. -/
theorem equivalent_of_equationEquiv (env : RelationEnv) {source target : Pattern}
    (related : EquationEquiv (engineBasePremises env) historyMachine source target) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Equivalent env historyMachine source target :=
  Mettapedia.OSLF.MeTTaIL.ReferenceStep.literal_inclusion env historyMachine historyMachine_unconditional
    ((Mettapedia.OSLF.MeTTaIL.ReferenceStep.equivalent_iff_unconditional (relEnv := env) (language := historyMachine)
      historyMachine_unconditional historyMachine_aligned).mp related)

theorem equationEquiv_of_history {base : BasePremiseEvaluator} {left right : History}
    (related : Relation.EqvGen (historyStep base) left right) :
    EquationEquiv base historyMachine left.1 right.1 := by
  induction related with
  | rel _ _ step => exact Relation.EqvGen.rel _ _ step
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ recurse => exact Relation.EqvGen.symm _ _ recurse
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

/-! ### The word problem -/

/-- **Conversion in the history machine is halting.** For an encoded configuration `c`, `Now(c)` and `Flag(c)` are
equal under the declared equality of the reference semantics exactly when `c` halts. -/
theorem equivalent_iff_halts (env : RelationEnv) {configuration : Pattern} (image : InImage configuration) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Equivalent env historyMachine (now configuration) (flag configuration) ↔
      Halts configuration := by
  constructor
  · intro related
    have same := sameClaim_of_equivalent related
    rw [Pattern.eraseBinderMetadata_eq_self_of_canonical (canonical_of_histTerm (.ofNow image)),
      Pattern.eraseBinderMetadata_eq_self_of_canonical (canonical_of_histTerm (.ofFlag image))] at same
    exact holds_now_iff.mp ((same.2 (.ofNow image)).mpr (Holds.ofFlag _))
  · intro halts
    exact equivalent_of_equationEquiv env
      (equationEquiv_of_history (now_equivalent_flag_of_halts (engineBasePremises env) image halts))

/-- A configuration that halts: its two histories are equal. -/
example (env : RelationEnv) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Equivalent env historyMachine (now zeroRun) (flag zeroRun) :=
  (equivalent_iff_halts env zeroRun_inImage).mpr zeroRun_halts

/-- A configuration that never halts: its two histories are different. -/
example (env : RelationEnv) :
    ¬ Mettapedia.OSLF.MeTTaIL.ReferenceStep.Equivalent env historyMachine (now silentRun) (flag silentRun) :=
  fun related => silentRun_diverges ((equivalent_iff_halts env silentRun_inImage).mp related)

/-! ### The step relation modulo the equations -/

/-- **The rewrite step of the history machine, up to binder names**: a step under the declared policy turns
`Meet(Wait(x), Give(y))` into `Meet(x, y)`. -/
theorem step_erase {env : RelationEnv} {theory : Setoid Pattern} {redex contractum : Pattern}
    {witness : Mettapedia.OSLF.MeTTaIL.ReferenceStep.Witness}
    (valid : Mettapedia.OSLF.MeTTaIL.ReferenceStep.StepValid env historyMachine redex witness contractum
      (.equational theory)) :
    ∃ first second, redex.eraseBinderMetadata = meet (wait first) (give second) ∧
      contractum.eraseBinderMetadata = meet first second := by
  obtain ⟨undeclared, leftFirst, rightFirst, sitesFree, leftCorrect⟩ := meetRule_plain
  cases valid with
  | @equationalRule _ _ _ index rule initial final witnesses found matched premises reduced =>
      have isMeet : rule = meetRule := by
        rcases index with _ | index
        · simp [historyMachine] at found
          exact found.symm
        · simp [historyMachine] at found
      subst isMeet
      cases premises
      have erased : Mettapedia.OSLF.MeTTaIL.ReferenceStep.eraseBindings initial ∈
          matchPattern meetRule.left redex.eraseBinderMetadata := by
        rw [← Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchLeft_erase undeclared leftFirst]
        exact List.mem_map_of_mem matched
      have instantiated : Mettapedia.OSLF.MeTTaIL.ReferenceStep.ruleReduct? meetRule initial .schematic =
          some (applyBindings initial meetRule.right) :=
        Mettapedia.OSLF.MeTTaIL.ReferenceStep.moved_firstOrder sitesFree initial meetRule.right rightFirst
      rw [instantiated] at reduced
      refine ⟨applyBindings (Mettapedia.OSLF.MeTTaIL.ReferenceStep.eraseBindings initial) (.fvar "x"),
        applyBindings (Mettapedia.OSLF.MeTTaIL.ReferenceStep.eraseBindings initial) (.fvar "y"), ?_, ?_⟩
      · rw [← matchPattern_correct erased leftCorrect]
        simp [meetRule, meet, wait, give, applyBindings]
      · rw [← Option.some.inj reduced,
          Mettapedia.OSLF.MeTTaIL.ReferenceStep.applyBindings_erase initial meetRule.right rightFirst]
        simp [meetRule, meet, applyBindings]

/-- The source and target of the step that asks whether a configuration halts. -/
def askSource (configuration : Pattern) : Pattern := meet (wait (now configuration)) (give (flag configuration))

def askTarget (configuration : Pattern) : Pattern := meet (flag configuration) (flag configuration)

theorem stepModulo_of_halts (env : RelationEnv) {configuration : Pattern} (image : InImage configuration)
    (halts : Halts configuration) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.StepModulo env historyMachine (askSource configuration)
      (askTarget configuration) := by
  obtain ⟨undeclared, leftFirst, rightFirst, sitesFree, -⟩ := meetRule_plain
  have term : HistTerm (askSource configuration) := .ofMeet (.ofWait (.ofNow image)) (.ofGive (.ofFlag image))
  have matched : [("y", flag configuration), ("x", now configuration)] ∈
      matchPattern meetRule.left (askSource configuration) :=
    matchRel_complete (.apply (.cons (.apply (.cons .fvar .nil rfl) rfl)
      (.cons (.apply (.cons .fvar .nil rfl) rfl) .nil rfl) rfl) rfl)
  have instantiated : Mettapedia.OSLF.MeTTaIL.ReferenceStep.ruleReduct? meetRule
      [("y", flag configuration), ("x", now configuration)] .schematic =
        some (meet (now configuration) (flag configuration)) := by
    rw [show Mettapedia.OSLF.MeTTaIL.ReferenceStep.ruleReduct? meetRule
        [("y", flag configuration), ("x", now configuration)] .schematic =
          some (applyBindings [("y", flag configuration), ("x", now configuration)] meetRule.right) from
      Mettapedia.OSLF.MeTTaIL.ReferenceStep.moved_firstOrder sitesFree _ meetRule.right rightFirst]
    simp [meetRule, meet, applyBindings]
  refine ⟨askSource configuration, meet (now configuration) (flag configuration),
    (Mettapedia.OSLF.MeTTaIL.ReferenceStep.equivalentSetoid env historyMachine).iseqv.refl _,
    ⟨.rule 0 [("y", flag configuration), ("x", now configuration)] [],
      .equationalRule (rule := meetRule) rfl ?_ (.equationalNil _) instantiated⟩, ?_⟩
  · rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchLeft_canonical undeclared leftFirst (canonical_of_histTerm term)]
    exact matched
  · exact equivalent_of_equationEquiv env
      (equationEquiv_fill (.apply "Meet" [] .hole [flag configuration])
        (equationEquiv_of_history (now_equivalent_flag_of_halts (engineBasePremises env) image halts)))

theorem halts_of_stepModulo (env : RelationEnv) {configuration : Pattern} (image : InImage configuration)
    (modulo : Mettapedia.OSLF.MeTTaIL.ReferenceStep.StepModulo env historyMachine (askSource configuration)
      (askTarget configuration)) : Halts configuration := by
  obtain ⟨redex, contractum, before, ⟨witness, valid⟩, after⟩ := modulo
  obtain ⟨first, second, redexShape, contractumShape⟩ := step_erase valid
  have sourceTerm : HistTerm (askSource configuration) := .ofMeet (.ofWait (.ofNow image)) (.ofGive (.ofFlag image))
  have targetTerm : HistTerm (askTarget configuration) := .ofMeet (.ofFlag image) (.ofFlag image)
  have afterClaim := sameClaim_of_equivalent after
  rw [contractumShape, Pattern.eraseBinderMetadata_eq_self_of_canonical (canonical_of_histTerm targetTerm)]
    at afterClaim
  have pairHolds : Holds (meet first second) :=
    (afterClaim.2 (afterClaim.1.mpr targetTerm)).mpr (holds_meet_iff.mpr ⟨Holds.ofFlag _, Holds.ofFlag _⟩)
  obtain ⟨firstHolds, secondHolds⟩ := holds_meet_iff.mp pairHolds
  have beforeClaim := sameClaim_of_equivalent before
  rw [redexShape, Pattern.eraseBinderMetadata_eq_self_of_canonical (canonical_of_histTerm sourceTerm)]
    at beforeClaim
  have sourceHolds : Holds (askSource configuration) := (beforeClaim.2 sourceTerm).mpr
    (holds_meet_iff.mpr ⟨holds_wait_iff.mpr firstHolds, holds_give_iff.mpr secondHolds⟩)
  exact holds_now_iff.mp (holds_wait_iff.mp (holds_meet_iff.mp sourceHolds).1)

/-- **A step modulo the equations of the history machine asks whether a configuration halts.** -/
theorem stepModulo_iff_halts (env : RelationEnv) {configuration : Pattern} (image : InImage configuration) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.StepModulo env historyMachine (askSource configuration)
      (askTarget configuration) ↔ Halts configuration :=
  ⟨halts_of_stepModulo env image, stepModulo_of_halts env image⟩

/-- A configuration that halts gives the step. -/
example (env : RelationEnv) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.StepModulo env historyMachine (askSource zeroRun) (askTarget zeroRun) :=
  stepModulo_of_halts env zeroRun_inImage zeroRun_halts

/-- A configuration that never halts gives no step. -/
example (env : RelationEnv) :
    ¬ Mettapedia.OSLF.MeTTaIL.ReferenceStep.StepModulo env historyMachine (askSource silentRun)
      (askTarget silentRun) :=
  fun modulo => silentRun_diverges (halts_of_stepModulo env silentRun_inImage modulo)

/-! ### Not decidable on codes -/

private theorem probe_codeComputable : CodeComputable fun index : ℕ => probe index :=
  ⟨fun index => patternCode (probe index),
    (primrec_probeCode.comp primrec_numeralCode).to_comp.of_eq fun index => (patternCode_probe index).symm,
    fun _ => rfl⟩

private theorem unary_codeComputable (label : String) {argument : ℕ → Pattern} (computes : CodeComputable argument) :
    CodeComputable fun index => Pattern.apply label [argument index] :=
  CodeComputable'.apply (const label) (list_cons computes (const []))

private theorem binary_codeComputable (label : String) {first second : ℕ → Pattern}
    (computesFirst : CodeComputable first) (computesSecond : CodeComputable second) :
    CodeComputable fun index => Pattern.apply label [first index, second index] :=
  CodeComputable'.apply (const label) (list_cons computesFirst (list_cons computesSecond (const [])))

private theorem computable_of_codeComputable {value : ℕ → Pattern} (computes : CodeComputable value) :
    Computable fun index => patternCode (value index) := by
  obtain ⟨track, computable, tracks⟩ := computes
  exact computable.of_eq tracks

/-- **The word problem of the history machine is not decidable on codes.** -/
theorem equivalent_not_decidable (env : RelationEnv) :
    ¬ DecidableOnCodes (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Equivalent env historyMachine) := by
  rintro ⟨test, computable, exact⟩
  apply probe_halts_not_computable
  refine ComputablePred.computable_iff.mpr
    ⟨fun index => test (patternCode (now (probe index)), patternCode (flag (probe index))),
      computable.comp (computable_patternCode_now_probe.pair computable_patternCode_flag_probe), ?_⟩
  funext index
  apply propext
  rw [← equivalent_iff_halts env (probe_inImage index)]
  exact (exact _ _).symm

/-- **The step relation of the history machine modulo its equations is not decidable on codes.** -/
theorem stepModulo_not_decidable (env : RelationEnv) :
    ¬ DecidableOnCodes (Mettapedia.OSLF.MeTTaIL.ReferenceStep.StepModulo env historyMachine) := by
  rintro ⟨test, computable, exact⟩
  apply probe_halts_not_computable
  have source := computable_of_codeComputable (binary_codeComputable "Meet"
    (unary_codeComputable "Wait" (unary_codeComputable "Now" probe_codeComputable))
    (unary_codeComputable "Give" (unary_codeComputable "Flag" probe_codeComputable)))
  have target := computable_of_codeComputable (binary_codeComputable "Meet"
    (unary_codeComputable "Flag" probe_codeComputable) (unary_codeComputable "Flag" probe_codeComputable))
  refine ComputablePred.computable_iff.mpr
    ⟨fun index => test (patternCode (askSource (probe index)), patternCode (askTarget (probe index))),
      computable.comp (source.pair target), ?_⟩
  funext index
  apply propext
  rw [← stepModulo_iff_halts env (probe_inImage index)]
  exact (exact _ _).symm

#print axioms equationInstance_histTerm
#print axioms histTerm_fill
#print axioms sameClaim_of_equivalent
#print axioms equivalent_iff_halts
#print axioms step_erase
#print axioms stepModulo_iff_halts
#print axioms equivalent_not_decidable
#print axioms stepModulo_not_decidable

end Mettapedia.Languages.PartrecMachine
