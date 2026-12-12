module

public import Mettapedia.Logic.TierZero.Certification.Signature
public import Mettapedia.Logic.TierZero.Certification.Criterion
public import Mettapedia.GSLT.LanguageDef.KernelAuthority
public import Mettapedia.GSLT.LanguageDef.InferenceChecker.Fixtures
public import Mettapedia.GSLT.Compilation.Correctness.IdentityPremises

/-!
# A validated GSLT calculus on its own terms: its derivations, its checker, its hosting

A validated calculus definition (`ValidatedCalculusLanguageDef`) is judged here against its own
inference rules and its own proof artifacts.

* **Its logic.** A rule instance names an authored rule schema and supplies its arguments. Its
  application (`RuleApplication`) looks the schema up, checks each argument at the binder depth of
  its formal, checks the side conditions, and instantiates the ordered premises and the
  conclusion. The calculus's derivations (`InferenceChecker.Derivation`) are trees of
  applications whose children follow the premise list in order. Its judgment signature
  (`signature`) has the patterns as judgments; a rule at a pattern is an inference concluding it
  (`Inference`: a rule instance, its premise list and its application), and its premise positions
  are the positions of that list. The calculus's derivations form an algebra of the signature
  (`algebra`); reading a derivation of the signature back is the interpretation into it
  (`ofSignature`), and its inverse keeps every rule instance, premise list and child
  (`toSignature`). So the derivations of a pattern on the two sides are in bijection, node for
  node (`derivationEquiv`), and provability in the signature is the calculus's derivability
  (`provable_iff`), equivalently the derivability of its rules at their positions
  (`provable_iff_derives`).
* **Its certificates and checker.** A raw proof (`RawProof`) is a tree of rule instances with its
  children in premise order. The calculus's checker (`checkRaw`) recomputes the application at
  each node, compares its conclusion with the claim and checks the children against its premises
  in order; it never searches. It is sound and certificate-complete, that is, it has exact
  authority for the provability of the signature (`checker_authority`). It establishes more than
  provability: a raw proof is accepted exactly when it is the erasure of a derivation
  (`check_iff_erasure`), erasure is injective (`erase_injective`), so the accepted raw proofs of a
  claim are in bijection with its derivations (`certificate_bijective`), and a raw proof is
  accepted for at most one claim (`claim_unique`). So its proofs are certificates in the sense of
  the criterion: every accepted raw proof reads back as a derivation, one to one (`readBack`). A provable pattern is a ground instance, with
  canonical binder metadata, of a declared judgment head and arity (`groundJudgment_of_provable`).
* **Its hosting on the transform calculus.** The compiled presentation (`compiledPresentation`)
  has one contextual inference per authored rule, at its position, in which every side condition
  is a premise of an identity head, together with the reflexivity rules of identity; its
  compilation to the transform step is correct (`Presentation.compile_correct`). Provability is
  preserved and reflected (`hosting`): a pattern is provable exactly when it reads as an object
  judgment that the transform step of the compiled program answers. At the level of data, the
  runs of the transform step correspond, call trace by call trace, to the derivations of the
  elaborated presentation (`hosting_traces`).

**What is not established here.** No map is constructed between the runs of the transform step,
or the derivations of the elaborated presentation, and the calculus's own derivations: the
passage between them is propositional (`Extensions.derivation_iff_derives`,
`IdentityPremises.derives_iff_holds`), so hosting transports provability, not proofs. The two
kinds of derivation are not shaped alike: a node of the elaborated presentation also cites one
identity premise per side condition, derived by a reflexivity rule, where the calculus tests the
side condition as a Boolean. The rewrite rules and equations of the underlying language
definition are not inference rules of the calculus and are not covered. Single rewrite steps have
their own adequacy on the transform step, in both directions, for rules in the binder class and
given that the rule reader accepts every rule that fires
(`CoreRewrites.transform_adequate_binder_of_reads`); that result concerns the step relation, not
this signature.

Controls (`Controls`), in the generic corpus of rules `fact`, `edge`, and `step` (which chains two
edges into a path): the path from `A` to `C` through `B` is accepted, hence provable, and the
transform step answers it; the same proof with its two children swapped is refused. A second proof
of that path, through `A` itself, is accepted as well and refused for the path from `A` to `B`;
the two derivations stay distinct in the signature, while provability is one. The datum `A` is not
a judgment and the schema `Fact(θ, x)` with a free name is not ground, so neither is provable. In
the corpus without rules nothing is provable, the checker refuses every raw proof, and the
transform step answers no pattern.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.GSLTCalculus

open Mettapedia.TypeTheory
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)

variable (definition : ValidatedCalculusLanguageDef)

/-! ## The calculus's own rules as a judgment signature -/

/-- **An inference of the calculus concluding a pattern**: a rule instance, the ordered premises
its application yields, and the application. The rule instance determines the premises
(`RuleApplication.outputs_unique`); the list is kept because its positions are the premise
positions. -/
structure Inference (conclusion : Pattern) : Type where
  /-- The rule identifier with its arguments. -/
  ruleInstance : InferenceChecker.RuleInstance
  /-- The premises the application yields, in order. -/
  premises : List Pattern
  /-- The application of the rule instance, with these premises and this conclusion. -/
  application : InferenceChecker.RuleApplication definition ruleInstance premises conclusion

/-- **The calculus's own rules as a judgment signature**: the judgments are the patterns, a rule
at a pattern is an inference concluding it, and its premise positions are the positions of its
premise list. -/
abbrev signature : JudgmentDerivation.Signature.{0} where
  Judgment := Pattern
  Rule := Inference definition
  Premise inference := Fin inference.premises.length
  hypothesis inference position := inference.premises[position]

/-! ## The two notions of derivation agree, node for node -/

/-- A family of derivations indexed by the positions of a premise list, as an ordered
derivation list. -/
def listOfFn : {premises : List Pattern} →
    ((position : Fin premises.length) →
      InferenceChecker.Derivation definition premises[position]) →
    InferenceChecker.DerivationList definition premises
  | [], _ => .nil
  | _ :: _, children =>
      .cons (children ⟨0, Nat.zero_lt_succ _⟩)
        (listOfFn fun position => children ⟨position.val + 1, Nat.succ_lt_succ position.isLt⟩)

/-- **The calculus's derivations form an algebra of its signature**: an inference and
derivations of its premises, in order, give a derivation of its conclusion. -/
def algebra : JudgmentDerivation.Algebra.{0, 0} (signature definition) where
  Carrier := InferenceChecker.Derivation definition
  conclude inference children :=
    .byRule inference.ruleInstance inference.application (listOfFn definition children)

/-- **Reading a derivation of the signature back** as a derivation of the calculus: the
interpretation into the calculus's algebra. -/
def ofSignature {conclusion : Pattern} :
    JudgmentDerivation.Derivation (signature definition) conclusion →
      InferenceChecker.Derivation definition conclusion :=
  JudgmentDerivation.interpret (algebra definition)

mutual

/-- **A derivation of the calculus as a derivation of its signature**, keeping at every node the
rule instance, its premise list, its application and its children in order. -/
def toSignature : {conclusion : Pattern} → InferenceChecker.Derivation definition conclusion →
    JudgmentDerivation.Derivation (signature definition) conclusion
  | _, .byRule ruleInstance application children =>
      .node ⟨ruleInstance, _, application⟩ (toSignatureList children)

/-- An ordered derivation list as the premise family of a node. -/
def toSignatureList : {premises : List Pattern} →
    InferenceChecker.DerivationList definition premises →
    (position : Fin premises.length) →
      JudgmentDerivation.Derivation (signature definition) premises[position]
  | _, .nil, position => position.elim0
  | _, .cons head _, ⟨0, _⟩ => toSignature head
  | _, .cons _ tail, ⟨position + 1, inside⟩ =>
      toSignatureList tail ⟨position, Nat.lt_of_succ_lt_succ inside⟩

end

theorem toSignatureList_listOfFn : ∀ {premises : List Pattern}
    (children : (position : Fin premises.length) →
      InferenceChecker.Derivation definition premises[position])
    (position : Fin premises.length),
    toSignatureList definition (listOfFn definition children) position =
      toSignature definition (children position)
  | [], _, position => position.elim0
  | _ :: _, _, ⟨0, _⟩ => rfl
  | _ :: _, children, ⟨position + 1, inside⟩ =>
      toSignatureList_listOfFn
        (fun position => children ⟨position.val + 1, Nat.succ_lt_succ position.isLt⟩)
        ⟨position, Nat.lt_of_succ_lt_succ inside⟩

/-- The translation is a homomorphism from the calculus's algebra to the generated one. -/
def toSignatureHom :
    JudgmentDerivation.Hom (algebra definition)
      (JudgmentDerivation.generated (signature definition)) where
  map := toSignature definition
  map_conclude inference children :=
    congrArg (JudgmentDerivation.Derivation.node inference)
      (funext (toSignatureList_listOfFn definition children))

/-- Translating after reading back is the identity: the translation composed with the
interpretation is the interpretation into the generated algebra, which is the identity. -/
theorem toSignature_ofSignature {conclusion : Pattern}
    (derivation : JudgmentDerivation.Derivation (signature definition) conclusion) :
    toSignature definition (ofSignature definition derivation) = derivation :=
  (JudgmentDerivation.interpret_naturality (toSignatureHom definition) derivation).trans
    (JudgmentDerivation.interpret_generated derivation)

mutual

/-- Reading back after translating is the identity on the calculus's derivations. -/
theorem ofSignature_toSignature : ∀ {conclusion : Pattern}
    (derivation : InferenceChecker.Derivation definition conclusion),
    ofSignature definition (toSignature definition derivation) = derivation
  | _, .byRule ruleInstance application children =>
      congrArg (InferenceChecker.Derivation.byRule ruleInstance application)
        (listOfFn_toSignatureList children)

theorem listOfFn_toSignatureList : ∀ {premises : List Pattern}
    (children : InferenceChecker.DerivationList definition premises),
    listOfFn definition (fun position =>
      ofSignature definition (toSignatureList definition children position)) = children
  | _, .nil => rfl
  | _, .cons head tail =>
      congr (congrArg InferenceChecker.DerivationList.cons (ofSignature_toSignature head))
        (listOfFn_toSignatureList tail)

end

/-- **Derivation-level adequacy**: the calculus's derivations of a pattern are the derivations
of its signature, node for node. -/
def derivationEquiv (conclusion : Pattern) :
    InferenceChecker.Derivation definition conclusion ≃
      JudgmentDerivation.Derivation (signature definition) conclusion where
  toFun := toSignature definition
  invFun := ofSignature definition
  left_inv derivation := ofSignature_toSignature definition derivation
  right_inv derivation := toSignature_ofSignature definition derivation

/-- **Presentation adequacy**: provability in the signature is the calculus's derivability. -/
theorem provable_iff (pattern : Pattern) :
    (signature definition).Provable pattern ↔
      Nonempty (InferenceChecker.Derivation definition pattern) :=
  (derivationEquiv definition pattern).nonempty_congr.symm

/-- Provability in the signature is the derivability of the calculus's rules at their
positions. -/
theorem provable_iff_derives (pattern : Pattern) :
    (signature definition).Provable pattern ↔
      Mettapedia.GSLT.Compilation.Correctness.Extensions.Derives definition.1.rules pattern :=
  (provable_iff definition pattern).trans
    (Mettapedia.GSLT.Compilation.Correctness.Extensions.derivation_iff_derives definition pattern)

/-! ## The calculus's checker of its own certificates -/

/-- **The calculus's own checker**: the claim is a pattern, the certificate a raw proof tree of
rule instances with its children in premise order. -/
def checker : Checker Pattern InferenceChecker.RawProof where
  check := InferenceChecker.checkRaw definition

/-- **The calculus meets the de Bruijn criterion for single proofs**: its checker has exact
authority for the provability of its signature. Every accepted raw proof proves its claim,
whoever wrote it, and every provable claim has an accepted raw proof. -/
theorem checker_authority : (checker definition).Authority (signature definition).Provable where
  sound pattern _ accepted :=
    (provable_iff definition pattern).mpr (InferenceChecker.checkRaw_soundness accepted)
  complete pattern provable :=
    ((provable_iff definition pattern).mp provable).elim fun derivation =>
      ⟨derivation.erase, InferenceChecker.checkRaw_erase derivation⟩

/-- **What an accepted raw proof is**: the checker accepts a raw proof for a claim exactly when
it is the erasure of a derivation of the claim in the signature. -/
theorem check_iff_erasure (claim : Pattern) (proof : InferenceChecker.RawProof) :
    (checker definition).check claim proof = true ↔
      ∃ derivation : JudgmentDerivation.Derivation (signature definition) claim,
        (ofSignature definition derivation).erase = proof :=
  InferenceChecker.G2_checkRaw_iff_exists_derivation_erases_to.trans
    ⟨fun ⟨derivation, erased⟩ => ⟨toSignature definition derivation, by
        rw [ofSignature_toSignature]
        exact erased⟩,
      fun ⟨derivation, erased⟩ => ⟨ofSignature definition derivation, erased⟩⟩

mutual

/-- **Erasure forgets nothing**: two derivations of one claim with the same raw proof are equal.
The rule instance at a node determines its premise list (`RuleApplication.outputs_unique`), and
the application is a proposition. -/
theorem erase_injective : ∀ {claim : Pattern}
    (first second : InferenceChecker.Derivation definition claim),
    first.erase = second.erase → first = second
  | _, .byRule ruleInstance application children,
      .byRule ruleInstance' application' children', same => by
      simp only [InferenceChecker.Derivation.erase, InferenceChecker.RawProof.node.injEq] at same
      obtain ⟨rfl, sameChildren⟩ := same
      obtain ⟨rfl, -⟩ := application.outputs_unique application'
      rw [eraseList_injective children children' sameChildren]

theorem eraseList_injective : ∀ {premises : List Pattern}
    (first second : InferenceChecker.DerivationList definition premises),
    first.erase = second.erase → first = second
  | _, .nil, .nil, _ => rfl
  | _, .cons head tail, .cons head' tail', same => by
      simp only [InferenceChecker.DerivationList.erase, List.cons.injEq] at same
      rw [erase_injective head head' same.1, eraseList_injective tail tail' same.2]

end

/-- **The accepted raw proofs of a claim are its derivations**: erasure is a bijection from the
derivations of the claim in the signature onto the raw proofs the checker accepts for it. -/
theorem certificate_bijective (claim : Pattern) :
    Function.Bijective
      fun derivation : JudgmentDerivation.Derivation (signature definition) claim =>
        (⟨(ofSignature definition derivation).erase, InferenceChecker.checkRaw_erase _⟩ :
          InferenceChecker.CheckedProof definition claim) := by
  constructor
  · intro first second same
    have read := erase_injective definition _ _ (congrArg Subtype.val same)
    exact (toSignature_ofSignature definition first).symm.trans
      ((congrArg (toSignature definition) read).trans (toSignature_ofSignature definition second))
  · rintro ⟨proof, accepted⟩
    obtain ⟨derivation, erased⟩ := (check_iff_erasure definition claim proof).mp accepted
    exact ⟨derivation, Subtype.ext erased⟩

/-- **The calculus's proofs are certificates**: each accepted raw proof reads back as the derivation
it erases from, and every derivation is read from its own erasure (`DeBruijn.ReadBack`). The reading
is the inverse of the bijection `certificate_bijective`, so it is one-to-one. -/
noncomputable def readBack : DeBruijn.ReadBack (signature definition) (checker definition) where
  read claim proof accepted :=
    (Equiv.ofBijective _ (certificate_bijective definition claim)).symm ⟨proof, accepted⟩
  onto {claim} derivation :=
    ⟨(ofSignature definition derivation).erase, InferenceChecker.checkRaw_erase _,
      (Equiv.ofBijective _ (certificate_bijective definition claim)).symm_apply_apply derivation⟩

/-- **A raw proof determines its claim**: it is accepted for at most one pattern. -/
theorem claim_unique {first second : Pattern} {proof : InferenceChecker.RawProof}
    (acceptedFirst : (checker definition).check first proof = true)
    (acceptedSecond : (checker definition).check second proof = true) : first = second :=
  InferenceChecker.checkRaw_goal_unique acceptedFirst acceptedSecond

/-- **What a provable pattern is**: a ground instance, with canonical binder metadata, of a
declared judgment head and arity. -/
theorem groundJudgment_of_provable {pattern : Pattern}
    (provable : (signature definition).Provable pattern) :
    definition.1.hasJudgmentShape pattern = true ∧ pattern.isGround = true ∧
      pattern.hasCanonicalBinderMetadata = true :=
  let ⟨_, accepted⟩ := (checker_authority definition).complete pattern provable
  ⟨InferenceChecker.checkRaw_true_goal_hasJudgmentShape accepted,
    InferenceChecker.checkRaw_true_goal_safety accepted⟩

/-! ## Hosting on the transform calculus -/

section Hosting

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn (OrderedRuleSystem)

/-- **The compiled presentation of the calculus**: at each authored rule's position, the rule
read as one contextual inference whose premises are its premises followed by one identity premise
per side condition; at each depth, reflexivity of identity. -/
abbrev compiledPresentation :=
  IdentityPremises.presentation _ (IdentityPremises.readable_of_validated definition)

/-- **Hosting preserves and reflects provability.** A pattern is provable in the calculus's
signature exactly when it reads as an object judgment that the transform step of the compiled
presentation answers: the least model of the calls of its firings holds at that judgment. This
holds for every validated definition, with every side condition. -/
theorem hosting (pattern : Pattern) :
    (signature definition).Provable pattern ↔
      ∃ judgment, RawPatterns.objectJudgment? pattern = some judgment ∧
        ((compiledPresentation definition).firings IdentityPremises.label).calls.leastModel
          (IdentityPremises.lift judgment) () :=
  (provable_iff definition pattern).trans
    (IdentityPremises.validated_specialization definition pattern)

/-- **At the level of data, runs read back into the elaborated presentation.** A call trace,
with its sites (an authored rule at its position, or reflexivity of identity at a depth), its
requests and its ordered premise replies, is the trace of a run of the transform step exactly when
it is the trace of a derivation of the elaborated presentation. The correspondence is one of call
traces, not a map of derivations, and neither kind of derivation is mapped to the calculus's own
derivations. -/
theorem hosting_traces
    (judgment : Mettapedia.OSLF.Binding.ContextualFamily.Judgment IdentityPremises.arity
      RawPatterns.objectFrame)
    (path : OrderedRuleSystem.Trace
      (Mettapedia.OSLF.Binding.ContextualFamily.Judgment IdentityPremises.arity
        RawPatterns.objectFrame) Unit (Fin definition.1.rules.length ⊕ Nat)) :
    (∃ run : ((compiledPresentation definition).firings IdentityPremises.label).Derivation
        judgment (), OrderedRuleSystem.Derivation.trace _ run = path) ↔
      ∃ proof : ((compiledPresentation definition).inferences IdentityPremises.label).Derivation
        judgment (), OrderedRuleSystem.Derivation.trace _ proof = path :=
  IdentityPremises.specialization_traces (IdentityPremises.readable_of_validated definition)
    judgment path

end Hosting

/-! ## Controls -/

namespace Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.InferenceChecker

/-- In the generic corpus, the path from `A` to `C` through `B`, by `step` over two `edge`
axioms, is accepted. -/
theorem path_accepted :
    (checker corpus).check (judgmentPath theoryData aData cData) stepProof = true :=
  corpus_step_accepts

/-- So the path is provable in the corpus's signature. -/
theorem path_provable : (signature corpus).Provable (judgmentPath theoryData aData cData) :=
  (checker_authority corpus).sound _ _ path_accepted

/-- A second raw proof of the same path, through `A` itself: `step` over the edges `A → A` and
`A → C`. -/
def loopProof : InferenceChecker.RawProof :=
  .node { ruleId := InferenceChecker.ruleId "step"
          arguments := [theoryData, aData, aData, cData] }
    [ .node { ruleId := InferenceChecker.ruleId "edge"
              arguments := [theoryData, aData, aData] } []
    , .node { ruleId := InferenceChecker.ruleId "edge"
              arguments := [theoryData, aData, cData] } [] ]

/-- The second raw proof is accepted too. -/
theorem loop_accepted :
    (checker corpus).check (judgmentPath theoryData aData cData) loopProof = true := by
  simp [checker, checkRaw, checkRawChildren, loopProof, corpus, corpusDefinition, factRule,
    edgeRule, stepRule, instantiateRule?, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, cData, InferenceChecker.ruleId, Pattern.isGroundAt,
    Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

/-- The second raw proof is refused for the path from `A` to `B`: a raw proof determines its
claim. -/
theorem loop_wrongClaim_refused :
    (checker corpus).check (judgmentPath theoryData aData bData) loopProof = false :=
  Bool.eq_false_iff.mpr fun accepted => by
    have same := claim_unique corpus accepted loop_accepted
    simp [judgmentPath, bData, cData] at same

/-- **Two derivations, one provability**: the path from `A` to `C` has a derivation through `B`
and one through `A`, and the signature keeps them apart. -/
theorem two_derivations :
    ∃ first second : JudgmentDerivation.Derivation (signature corpus)
      (judgmentPath theoryData aData cData), first ≠ second := by
  obtain ⟨first, throughB⟩ := (check_iff_erasure corpus _ _).mp path_accepted
  obtain ⟨second, throughA⟩ := (check_iff_erasure corpus _ _).mp loop_accepted
  refine ⟨first, second, fun same => ?_⟩
  subst same
  have sameProof := throughB.symm.trans throughA
  simp [stepProof, loopProof, edgeABProof, edgeBCProof, aData, bData] at sameProof

/-- The transform step of the compiled corpus answers the path from `A` to `C`. -/
theorem path_answered :
    ∃ judgment, RawPatterns.objectJudgment? (judgmentPath theoryData aData cData) = some judgment ∧
      ((compiledPresentation corpus).firings IdentityPremises.label).calls.leastModel
        (IdentityPremises.lift judgment) () :=
  (hosting corpus _).mp path_provable

/-- The proof through `B` with its two children swapped is refused for the same path: children
follow the premise order. -/
theorem swapped_refused :
    (checker corpus).check (judgmentPath theoryData aData cData) swappedStepProof = false :=
  corpus_swapped_children_reject

/-- The datum `A` is not a declared judgment of the corpus, so it is not provable. -/
theorem datum_unprovable : ¬ (signature corpus).Provable aData := fun provable => by
  have shape := (groundJudgment_of_provable corpus provable).1
  simp [corpus, corpusDefinition, aData, CalculusLanguageDef.hasJudgmentShape,
    CalculusLanguageDef.lookupJudgment?, judgmentDecl] at shape

/-- The schema `Fact(θ, x)` with a free name is not ground, so it is not provable: schemas are
not theorems, only their ground instances are. -/
theorem open_unprovable : ¬ (signature corpus).Provable (judgmentFact theoryData (.fvar "x")) :=
  fun provable => by
    have ground := (groundJudgment_of_provable corpus provable).2.1
    simp [judgmentFact, theoryData, Pattern.isGround, Pattern.isGroundAt,
      Pattern.isGroundListAt] at ground

/-- In the corpus without rules no pattern is provable: no inference concludes it. -/
theorem empty_unprovable (pattern : Pattern) : ¬ (signature emptyRuleCorpus).Provable pattern :=
  JudgmentDerivation.Signature.not_provable_of_isEmpty _ ⟨fun inference => by
    obtain ⟨rule, lookup, -, -, -, -⟩ := inference.application
    simp [emptyRuleCorpus, emptyRuleCorpusDefinition, CalculusLanguageDef.lookupRule?] at lookup⟩

/-- So its checker refuses every raw proof of every pattern, whoever wrote it. -/
theorem empty_refuses (pattern : Pattern) (proof : InferenceChecker.RawProof) :
    (checker emptyRuleCorpus).check pattern proof = false :=
  Bool.eq_false_iff.mpr fun accepted =>
    empty_unprovable pattern ((checker_authority emptyRuleCorpus).sound pattern proof accepted)

/-- And, provability being reflected, the transform step of its compiled presentation answers
no pattern. -/
theorem empty_unanswered (pattern : Pattern) :
    ¬ ∃ judgment, RawPatterns.objectJudgment? pattern = some judgment ∧
      ((compiledPresentation emptyRuleCorpus).firings IdentityPremises.label).calls.leastModel
        (IdentityPremises.lift judgment) () :=
  fun answered => empty_unprovable pattern ((hosting emptyRuleCorpus pattern).mpr answered)

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.GSLTCalculus
