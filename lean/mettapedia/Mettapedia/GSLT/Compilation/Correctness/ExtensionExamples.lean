module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentReceipts
public import Mettapedia.GSLT.Compilation.Correctness.ContextualBaseChange
public import Mettapedia.GSLT.Compilation.Correctness.PureTypeExtension
public import Mettapedia.GSLT.LanguageDef.ExtensionAlongMorphismsControls
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTInterpretationCanary

/-!
# Examples of admitting and changing judgment layers

A declaration may be refused before proof search. Within an admitted
theory, specialization can make a previously unprovable query provable.
A retract of an assignment is sufficient to reflect both answers and
refusals. Hypotheses can be supplied below a quantifier when their
evidence remains valid in the extended context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ExtensionExamples

open Mettapedia.OSLF.Binding.ContextualFamily (Assignment Judgment generator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ContextualBaseChange

section Admission

open LanguageDef.CalculusExtension
open LanguageDef.InferenceExtension (quote)
open AuthoredExtensions (read? compile)

theorem admission :
    read? canaryLanguage (quote canaryCalculus) = some (compile canaryChecked) ∧
    AuthoredExtensions.Answer (compile canaryChecked) (.apply "Provable" []) ∧
    read? canaryLanguage (quote undeclaredCalculus) = none := by
  refine ⟨?_, ?_, ?_⟩
  · rw [AuthoredExtensions.read_eq]
    simp [admit?, canaryChecked, LanguageDef.CalculusLanguageDef.validate?, canaryValid]
  · exact (AuthoredExtensions.goals_iff canaryLanguage canaryAdmittedCalculus _).mpr
      canary_realization_accepts _ (.head _)
  · rw [read?, undeclared_calculusAdmission_rejected]
    rfl

open Extensions.CallPruning (answers one_inference)
open IdentityPremises (lift label label_surjective)
open Hosting.Premises.CallReturn (Program)

def publicOnly : IndJudgments.Selection canaryChecked := fun {q _} _ => q.head = .judgment

/-- This particular calculus has no side conditions. Refusing every
internal equality call changes the internal answers but leaves every
user question unchanged. -/
theorem discard_unused :
    (∀ x, IndJudgments.Selected publicOnly x ↔
      ∃ p, LanguageDef.InferenceChecker.checkRaw canaryChecked x p = true) ∧
    answers (compile canaryChecked) label publicOnly ≠
      ((compile canaryChecked).firings label).calls.leastModel := by
  constructor
  · intro x
    rw [← AuthoredExtensions.replay_iff]
    refine ⟨IndJudgments.selected_sound publicOnly, ?_⟩
    rintro ⟨j,read,h⟩
    rw [← Program.consequence_leastModel, one_inference] at h
    obtain ⟨c,_⟩ := h
    refine ⟨j, read, ?_⟩
    unfold answers
    rw [← Program.consequence_leastModel, one_inference]
    refine ⟨⟨c,rfl⟩, ?_⟩
    obtain ⟨i,_,same⟩ := Presentation.instance_of_call c
    have no : i.premises = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [← i.cites.length_eq]
      obtain ⟨site,_,_,_,_⟩ := i
      cases site with
      | inl k =>
        have e : k = ⟨0,by decide⟩ := Fin.eq_zero k
        subst k
        rfl
      | inr d => rfl
    change ∀ p ∈ c.choice.premises, _
    rw [← same, no]
    simp
  · let t : Mettapedia.OSLF.Binding.Term (RawPatterns.Sig RawPatterns.objects) [.pattern] .pattern :=
      .var .zero
    let j := IdentityPremises.identity (F := RawPatterns.objectFrame) t t
    have active : ((compile canaryChecked).firings label).calls.leastModel j () :=
      ((compile canaryChecked).transform_iff_holds label label_surjective j ()).mpr
        ((IdentityPremises.identity_holds_iff (IdentityPremises.readable_of_validated canaryChecked)
          (depth := 1) t t).mpr rfl)
    intro same
    rw [← same] at active
    unfold answers at active
    rw [← Program.consequence_leastModel, one_inference] at active
    obtain ⟨⟨_,bad⟩,_⟩ := active
    change IdentityPremises.Head.identity = .judgment at bad
    cases bad

end Admission

section Specialization

open TheoryMaps.Controls.Collapse

def generic : Judgment judgeArity single := okJ (generator single.arity ())

def atC : Assignment single.arity closed.arity := fun _ => cT
def atD : Assignment single.arity closed.arity := fun _ => dT

/-- If the general answer existed, its instance at d would also be an
answer. The instance at c alone is insufficient. -/
theorem pointwise :
    Answer source (B := closed) (generic.instantiate atC) ∧ ¬ Answer source generic := by
  refine ⟨(answer_iff _ _).mpr ok_c_derived, ?_⟩
  intro p
  exact ok_d_underived ((answer_iff _ _).mp (specialize source (C := closed) atD p))

end Specialization

section Indexed

open IntrinsicSorts (typingJudgment)
open IntrinsicSorts.Controls

abbrev parameter : Frame sig := ⟨Unit, fun _ => ([], .ty)⟩
def weaken : Assignment closed.arity parameter.arity := fun x => x.elim
def replace : Assignment parameter.arity closed.arity := fun _ => oT

theorem indexed :
    Answer curry.extrinsic (B := parameter)
      (typingJudgment rawSort ((tmJ (arrT oT oT)).instantiate weaken)
        (apR (apR sR kR) kR)) ∧
    ¬ Answer curry.extrinsic (B := parameter)
      ((typingJudgment rawSort (tmJ oT) kR).instantiate weaken) := by
  have back : Assignment.compose replace weaken = generator closed.arity := funext fun x => x.elim
  exact ⟨typing curry (C := parameter) weaken (tmJ (arrT oT oT))
      (apR (apR sR kR) kR) skk_answered,
    fun h => k_not_answered ((retract_iff curry.extrinsic (C := parameter) weaken replace back _).mp h)⟩

end Indexed

section Hypothetical

open HypotheticalJudgments (Sequent)
open HypotheticalJudgments.Controls
open HypotheticalJudgments.HypothesisSubstitutionControls (missing_hypothesis_refused)

theorem hypothetical :
    Replies logic (B := closed) ⟨[], [truth pF, truth qF], truth (allF (conjF pF pF))⟩ ∧
    ¬ logic.Supports (B := closed) (Γ := []) [] [truth pF] ∧
    ¬ Replies logic (B := closed) ⟨[], [], truth (conjF (impF pF pF) pF)⟩ := by
  have given : Replies logic (B := closed)
      ⟨[], [truth (conjF pF pF)], truth (allF (conjF pF pF))⟩ :=
    (replies_iff _ _).mpr ((derives_iff _ _).mpr
      (.inr (.inr (.inr ⟨conjF pF pF, rfl, .hypothesis (.head [])⟩))))
  have support : logic.Supports (B := closed) (Γ := []) [truth pF] [truth (conjF pF pF)] := by
    intro Γ ρ j member
    obtain rfl := List.mem_singleton.mp member
    change logic.Derives ⟨Γ, [truth pF], truth (conjF pF pF)⟩
    exact (derives_iff _ _).mpr (.inr (.inr (.inl
      ⟨pF, pF, rfl, .hypothesis (.head []), .hypothesis (.head [])⟩)))
  have supplied : Replies logic (B := closed) ⟨[], [truth pF], truth (allF (conjF pF pF))⟩ :=
    apply_open logic given (C := closed) (generator closed.arity) [truth pF] support
  exact ⟨ContextualBaseChange.weakening logic supplied (by simp), missing_hypothesis_refused,
    fun h => escape_underivable ((replies_iff _ _).mp h)⟩

end Hypothetical

section RuleImages

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef.CertificateGSLT
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.InterpretationCanary
open IndJudgments (publicInferences open_iff interpret lifts_iff translates_iff)

/-- A single premise that is not closed still supports both the old
inference and the derivation it translates to. The intermediate goal
is genuinely new in the receiving calculus. -/
theorem open_rules :
    (publicInferences sourceValidated).Derives (· ∈ [judgmentA]) judgmentC ∧
    (publicInferences targetValidated).Derives (· ∈ [judgmentA]) judgmentC ∧
    ¬ (publicInferences sourceValidated).Derives (· ∈ [judgmentA]) judgmentB ∧
    (publicInferences targetValidated).Derives (· ∈ [judgmentA]) judgmentB := by
  refine ⟨(open_iff _ _ _).mpr ⟨sourceACOpen⟩,
    (open_iff _ _ _).mpr ⟨sourceToTarget.mapOpen sourceACOpen⟩, ?_,
    (open_iff _ _ _).mpr ⟨targetABOpen⟩⟩
  intro h
  obtain ⟨p⟩ := (open_iff _ _ _).mp h
  exact source_B_open_empty.false p

/-- Two proof templates agree as entailment maps but use the
hypothesis a different number of times. -/
theorem different_evidence :
    interpret (JudgmentEmbedding.ofInterpretation sourceToTarget) =
      interpret (JudgmentEmbedding.ofInterpretation sourceToTargetShared) ∧
    sourceToTarget.mapOpen sourceACOpen ≠ sourceToTargetShared.mapOpen sourceACOpen := by
  refine ⟨InferenceTheory.Translation.ext rfl, fun same => ?_⟩
  exact parallel_interpretations_change_discharge_ledger
    (congrArg OpenSearchMachine.holeOccurrences same)

/-- Identifying two claims still admits a two-node proof of the mapped
rule. It does not define an embedding of the claim syntax. -/
def identify (x : Pattern) := if x = judgmentB then judgmentA else x

theorem identification :
    ∃ h : publicInferences sourceValidated ⟶ publicInferences targetValidated, h.map = identify ∧
      ¬ ∃ e : JudgmentEmbedding sourceObject targetObject, interpret e = h := by
  have yes : ∃ h : publicInferences sourceValidated ⟶ publicInferences targetValidated,
      h.map = identify := by
    apply (translates_iff _).mpr
    intro z ps x h
    obtain ⟨_,rfl,rfl⟩ := source_application_shape z h
    have a : identify judgmentA = judgmentA := by simp [identify, judgmentA, judgmentB]
    have c : identify judgmentC = judgmentC := by simp [identify, judgmentC, judgmentB]
    simpa only [List.map_cons, List.map_nil, a, c] using
      (show Nonempty (OpenDerivation targetValidated [judgmentA] judgmentC) from ⟨targetACOpen⟩)
  obtain ⟨h, action⟩ := yes
  refine ⟨h, action, fun lifted => ?_⟩
  have inj := (lifts_iff h).mp lifted
  rw [action] at inj
  have bad : judgmentA = judgmentB :=
    inj (by simp [identify, judgmentA, judgmentB])
  simp [judgmentA, judgmentB] at bad

end RuleImages

section IndependentDocuments

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open LanguageDef (CalculusLanguageDef ValidatedCalculusLanguageDef)
open LanguageDef.InferenceExtension (quote)
open LanguageDef.ExtensionAlongMorphismsControls
  (natCore natValidated natCalculus natCalculus_admitted parityCalculus parityCalculus_admitted)
open LanguageDef.CalculusExtension (admit?)
open LanguageDef.InferenceChecker (checkRaw)
open AuthoredExtensions.Assembly (Separate owner? assemble reorder)
open AuthoredExtensions (Answer compile read?)

def numerals : ValidatedCalculusLanguageDef :=
  ⟨CalculusLanguageDef.extend natCore natCalculus, natCalculus_admitted⟩

def parity : ValidatedCalculusLanguageDef :=
  ⟨CalculusLanguageDef.extend natCore parityCalculus, parityCalculus_admitted⟩

private theorem admits_numerals : admit? natCore (quote natCalculus) = some numerals := by
  simp [admit?,LanguageDef.CalculusExtension.elaborateDefinition?,
    CalculusLanguageDef.validate?,natCalculus_admitted,numerals]

private theorem admits_parity : admit? natCore (quote parityCalculus) = some parity := by
  simp [admit?,LanguageDef.CalculusExtension.elaborateDefinition?,
    CalculusLanguageDef.validate?,parityCalculus_admitted,parity]

def documents := [quote natCalculus,quote parityCalculus]

def one := Pattern.apply "IsNat" [.apply "succ" [.apply "zero" []]]
def evenZero := Pattern.apply "Even" [.apply "zero" []]

theorem owners :
    owner? [numerals,parity] one = some 0 ∧
    owner? [numerals,parity] evenZero = some 1 ∧
    owner? [parity,numerals] evenZero = some 0 ∧
    owner? [parity,numerals] (.apply "Even" []) = none := by decide +kernel

/-- Two documents support their own proofs. Their declaration positions
move on reversal, and the same two ordered proof trees still replay. -/
theorem numeral_and_parity :
    ∃ F G, admit? natCore documents.flatten = some F ∧
      admit? natCore documents.reverse.flatten = some G ∧
      Answer (compile F) one ∧ Answer (compile G) evenZero ∧
      ∀ x p, checkRaw F x p = checkRaw G x p := by
  have read : documents.mapM (admit? natValidated.language) = some [numerals,parity] := by
    change documents.mapM (admit? natCore) = _
    simp [documents,List.mapM_cons,admits_numerals,admits_parity]
  have compatible : [numerals,parity].Pairwise Separate :=
    List.pairwise_cons.mpr ⟨by
      intro c m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨by decide +kernel,by decide +kernel,Or.inl rfl⟩,by simp⟩
  obtain ⟨f,ok,_,_,_,_,answers⟩ := assemble natValidated read compatible
  obtain ⟨g,good,trees,back⟩ := reorder natValidated read ok (List.reverse_perm documents).symm
  have first : checkRaw numerals one (.node ⟨⟨"succNat"⟩,[.apply "zero" []]⟩
      [.node ⟨⟨"zeroNat"⟩,[]⟩ []]) = true := by decide +kernel
  have second : checkRaw parity evenZero (.node ⟨⟨"zeroEven"⟩,[]⟩ []) = true := by decide +kernel
  exact ⟨f,g,ok,good,(answers _).mpr ⟨numerals,by simp,(AuthoredExtensions.replay_iff _ _).mpr
    ⟨_,first⟩⟩,(back _).mpr ((answers _).mpr
      ⟨parity,by simp,(AuthoredExtensions.replay_iff _ _).mpr ⟨_,second⟩⟩), fun x p => (trees x p).symm⟩

theorem repeated_document :
    read? natCore (quote natCalculus ++ quote natCalculus) = none := by
  by_contra h
  have yes := (AuthoredExtensions.compatible_iff natValidated admits_numerals admits_numerals).mp (Option.isSome_iff_ne_none.mpr h)
  exact yes.ruleIds ⟨"zeroNat"⟩ (by decide +kernel) (by decide +kernel)

#print axioms numeral_and_parity
#print axioms repeated_document

end IndependentDocuments

namespace Shared

open Mettapedia.OSLF.MeTTaIL.Syntax (RuleSchema Pattern)
open LanguageDef (ValidatedCalculusLanguageDef CalculusLanguageDef)
open LanguageDef.InferenceChecker
open LanguageDef.InferenceRuleSupport.Examples
open AuthoredExtensions (Answer compile answers_iff replay_iff)
open AuthoredExtensions.Assembly (restrict needed Cover)

def facts := restrict selected (fun r => decide (r.id = seed.id))

/-- The subprogram knows only the premise. -/
theorem no_conclusion : ¬ Answer (compile facts) goal := by
  intro yes
  obtain ⟨d⟩ := (answers_iff _ _).mp yes
  cases d with
  | byRule _ app _ =>
    cases app with
    | intro r h _ _ _ result =>
      have mem : r ∈ [seed] := List.mem_of_find?_eq_some h
      obtain rfl := List.mem_singleton.mp mem
      change Instantiates _ _ (.apply "Seed" [.fvar "x"]) (.apply "Verified" [value]) at result
      generalize name : ("Verified" : String) = n at result
      cases result
      exact absurd name (by decide)

/-- Without the seed, every attempt at a closed proof needs a
strictly smaller closed proof. -/
theorem no_seed (x : Pattern) : ¬ Answer (compile missingChild) x := by
  intro yes
  obtain ⟨d⟩ := (answers_iff _ _).mp yes
  refine d.sound_of_ruleApplications (fun _ => False) ?_
  intro i ps y app ih
  cases app with
  | intro r h _ _ prems _ =>
    have mem : r ∈ [lift] := List.mem_of_find?_eq_some h
    obtain rfl := List.mem_singleton.mp mem
    have len : 1 = ps.length := prems.length_eq
    cases ps with
    | nil => contradiction
    | cons t ts => exact ih t List.mem_cons_self

def two : Cover selected Bool where
  part b := if b then facts else missingChild
  rules r := by
    change r ∈ [seed,lift] ↔ _
    simp only [Bool.exists_bool, Bool.false_eq_true, ↓reduceIte]
    change r ∈ [seed,lift] ↔ r ∈ [lift] ∨ r ∈ [seed]
    simp [or_comm]

/-- A new answer really appears when the two parts share a judgment.
Here the shared declarations are retained once, and the rule sets unite. -/
theorem new_answer :
    Answer (compile selected) goal ∧
    (∀ i, ¬ Answer (compile (two.part i)) goal) ∧
    two.hosts [false,true] proof = [] ∧
    (needed selected proof).val.rules = [seed,lift] := by
  refine ⟨(replay_iff _ _).mpr ⟨_,smaller_table_reuses_proof.2.2⟩, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact no_seed _
    · exact no_conclusion
  · decide +kernel
  · decide +kernel

/-- An independent route to the same conclusion. -/
def direct : RuleSchema := {lift with id := ⟨"direct"⟩, premises := []}

def both : ValidatedCalculusLanguageDef := by
  refine ⟨definition [seed,lift,direct],?_⟩
  have valid := selected.property
  simp only [CalculusLanguageDef.isValid, CalculusLanguageDef.hasValidLocalRules,
    Bool.and_eq_true] at valid
  have legal : (definition [seed,lift,direct]).toLanguageDef.validate.isEmpty = true :=
    valid.1.1.1.1.1
  simp only [CalculusLanguageDef.isValid, CalculusLanguageDef.hasValidLocalRules,legal,
    Bool.true_and]
  decide +kernel

def independent := restrict both (fun r => decide (r.id ≠ lift.id))

theorem all_answers (x : Pattern) :
    Answer (compile both) x ↔ Answer (compile independent) x := by
  constructor
  · intro yes
    obtain ⟨d⟩ := (answers_iff _ _).mp yes
    rw [answers_iff]
    cases d with
    | byRule i app _ =>
      cases app with
      | intro r lookup args side _ result =>
        have mem : r ∈ [seed,lift,direct] := List.mem_of_find?_eq_some lookup
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl|rfl|rfl
        · exact ⟨.byRule ⟨seed.id,i.arguments⟩
            (.intro seed rfl args side (.nil 0) result) .nil⟩
        · exact ⟨.byRule ⟨direct.id,i.arguments⟩
            (.intro direct rfl args side (.nil 0) result) .nil⟩
        · exact ⟨.byRule ⟨direct.id,i.arguments⟩
            (.intro direct rfl args side (.nil 0) result) .nil⟩
  · intro yes
    obtain ⟨q,h⟩ := (replay_iff _ _).mp yes
    exact (replay_iff _ _).mpr ⟨q,checkRaw_true_of_ruleLookupRefines
      (AuthoredExtensions.Assembly.refines (AuthoredExtensions.Assembly.restrict_rules both _)) h⟩

/-- Restoring the rule adds a checked proof while leaving every answer
unchanged. Its two justifications have incomparable least rule sets. -/
theorem new_proof :
    checkRaw both goal proof = true ∧ checkRaw independent goal proof = false ∧
    (needed both proof).val.rules = [seed,lift] ∧
    ∃ q, checkRaw independent goal q = true ∧ (needed both q).val.rules = [direct] := by
  refine ⟨?_,?_,?_,.node ⟨direct.id,[value]⟩ [],?_,?_⟩ <;> decide +kernel

#print axioms new_answer
#print axioms all_answers
#print axioms new_proof

section Collapse

open _root_.CategoryTheory
open LanguageDef.CertificateGSLT (EmbeddingObject JudgmentEmbedding)
open IndJudgments (Receipt)

def stage : EmbeddingObject := ⟨⟨both⟩⟩

theorem shortened {i : RuleInstance} {ps : List Pattern} {y : Pattern}
    (app : RuleApplication both i ps y) (uses : i.ruleId = lift.id) :
    RuleApplication both ⟨direct.id,i.arguments⟩ [] y := by
  cases app with
  | intro r h args side _ result =>
    rw [uses,lookupRule?_eq_some_of_mem both (rule := lift)
      (by change lift ∈ [seed,lift,direct]; simp)] at h
    obtain rfl := Option.some.inj h
    exact .intro direct rfl args side (.nil 0) result

/-- The receiving interpretation uses the direct rule for every
application of lift. The unused premise may still have many proofs. -/
def shorten : stage ⟶ stage where
  mapClaim := id
  mapClaim_injective := Function.injective_id
  onRule i {_ _} app :=
    if used : i.ruleId = lift.id then
      .byRule _ (shortened app used) .nil
    else (JudgmentEmbedding.identity _).onRule i app

abbrev growth : Mettapedia.CategoryTheory.IndDiagram EmbeddingObject where
  I := Fin 2
  F :=
    { obj := fun _ => stage
      map := fun {i j} _ => if i = j then 𝟙 stage else shorten
      map_id := by intro i; simp
      map_comp := by
        intro i j k a b
        by_cases ij : i = j
        · subst j; simp
        by_cases jk : j = k
        · subst k; simp
        have := leOfHom a
        have := leOfHom b
        omega }

def indirect : Receipt stage := ⟨goal, proof, new_proof.1⟩
def immediate : Receipt stage := ⟨goal,.node ⟨direct.id,[value]⟩ [],by decide +kernel⟩

/-- At the original stage the same conclusion has two different checked
trees. The identity probe misses and the next probe finds their common image. -/
def compareLater (k : ℕ) :
    Option (Control.FilteredEvaluationSearch.Probe (0 : Fin 2) 0) :=
  if k = 0 then some ⟨0,𝟙 _,𝟙 _⟩
  else some ⟨1,homOfLE (show (0 : Fin 2) ≤ 1 by decide),homOfLE (show (0 : Fin 2) ≤ 1 by decide)⟩

theorem first_miss :
    indirect.claim = immediate.claim ∧ indirect.proof ≠ immediate.proof ∧
    Receipt.atRank (X := growth) (i := 0) (j := 0) indirect immediate compareLater 0 = none := by
  refine ⟨rfl,?_,?_⟩
  · intro eq
    have same := congrArg RuleInstance.ruleId (RawProof.node.inj eq).1
    exact absurd same (by decide)
  · rw [Receipt.atRank,compareLater,ite_eq_left rfl,Option.bind_some,Receipt.compareAt,
      growth.F.map_id,Receipt.map_id,Receipt.map_id]
    rfl

theorem found_later :
    Receipt.verify (X := growth) (i := 0) (j := 0)
      indirect immediate compareLater 1 immediate.proof = true := by
  decide +kernel

theorem coalesced :
    Receipt.includeAt growth 0 indirect = Receipt.includeAt growth 0 immediate :=
  Receipt.sound (X := growth) (i := 0) (j := 0) _ _ _ found_later

#print axioms first_miss
#print axioms found_later
#print axioms coalesced

section Measured

open IndJudgments (Measured Accepted)
open AuthoredExtensions (CompiledJudgment)
open Extensions.CallPruning (Issuance answers_annotated one_inference)
open Hosting.Premises.CallReturn (Event Program walk_iff)
open Mettapedia.GSLT.Dynamics.IndexedEventValuation (additive additive_isTotal)

/-- At the second stage, permit each instance and count one for entry
and one for each citation. The first stage issues no permission. -/
def permit (i : Fin 2) : Issuance CompiledJudgment Unit (compile both).Site ℕ :=
  fun _ _ ps n => i = 1 ∧ n = ps.length + 1

def cost : Event CompiledJudgment Unit PEmpty ((compile both).Site × ℕ) → ℕ
  | .enter (_,n) => n
  | _ => 0

/-- Reusing the unerased first-stage answer to authorize work would
admit a forbidden event. The later observation is genuinely reachable. -/
theorem later_charge :
    Accepted growth 0 goal ∧ ¬ Measured (A := both) (permit 0) (additive cost) goal ∧
      Measured (A := both) (permit 1) (additive cost) goal := by
  have accepted : Accepted growth 0 goal := by
    refine (IndJudgments.source_proof growth 0 goal).mpr ⟨0,𝟙 _,proof,?_⟩
    rw [growth.F.map_id]
    exact new_proof.1
  have blocked (x : Pattern) : ¬ Measured (A := both) (permit 0) (additive cost) x := by
    rintro ⟨_,path,_,_,walk,_⟩
    have run := (Program.leastModel_iff_derivable _ _ _).mpr ⟨path,(walk_iff _).mp walk⟩
    rw [answers_annotated, Extensions.CallPruning.answers, ← Program.consequence_leastModel, one_inference] at run
    obtain ⟨⟨_,_,wrong,_⟩,_⟩ := run
    exact absurd wrong (by decide)
  refine ⟨accepted, blocked _, ?_⟩
  obtain ⟨j,f,observed⟩ := (IndJudgments.annotated_later growth (Tag := fun _ => ℕ)
    permit (fun _ => additive cost) (fun i =>
      ⟨1,⟨homOfLE (show (i : Fin 2) ≤ 1 from Fin.le_last i)⟩, additive_isTotal cost,
        fun _ _ r => ⟨r.premises.length + 1,rfl,rfl⟩⟩) 0 goal).mp accepted
  fin_cases j
  · exact (blocked _ observed).elim
  · exact observed

#print axioms later_charge

end Measured

end Collapse

end Shared

end Mettapedia.GSLT.Compilation.Correctness.ExtensionExamples
