module

public import Mettapedia.GSLT.LanguageDef.InferenceProofRelevantSemanticExtension
public import Mettapedia.GSLT.LanguageDef.InferenceProofMaterialization

/-!
# What determines the evidence of a derivation?

An interpretation constructs a witness in the fibre of each conclusion.
On finite derivations it is uniquely determined by the rule equations,
even when the target fibres distinguish different proofs. Only reachable
premise evidence is forced. Restricting observations can forget the
difference between two semantic operations on unreachable inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.InferenceProofRelevantSemanticExtension

open Mettapedia.OSLF.MeTTaIL.Syntax InferenceChecker

universe u v
variable {d : ValidatedCalculusLanguageDef} {M : Pattern → Type u} {N : Pattern → Type v}

/-- Run a family of consumers over the actual ordered child proofs. -/
def visit (f : ∀ {goal}, Derivation d goal → M goal) :
    {goals : List Pattern} → DerivationList d goals → EvidenceList M goals
  | _, .nil => .nil
  | _, .cons head tail => .cons (f head) (visit f tail)

def Interprets (sem : CalculusLanguageSemantics d M) (f : ∀ {g}, Derivation d g → M g) : Prop :=
  ∀ {i premises g} (app : RuleApplication d i premises g) (ds : DerivationList d premises),
    f (.byRule i app ds) = sem.ruleMeaning app (visit f ds)

variable (sem : CalculusLanguageSemantics d M)

theorem visit_interpret {goals : List Pattern} (ds : DerivationList d goals) :
    visit sem.interpret ds = sem.interpretList ds := by
  cases ds with
  | nil => rfl
  | cons _ tail => exact congrArg (EvidenceList.cons _) (visit_interpret tail)

theorem interpret_equation : Interprets sem sem.interpret := by
  intro i premises g app children
  rw [visit_interpret]
  rfl

section Uniqueness

variable {f : ∀ {g}, Derivation d g → M g}

mutual

theorem interpret_unique (law : Interprets sem f) {g : Pattern} (tree : Derivation d g) :
    f tree = sem.interpret tree := by
  cases tree with
  | byRule inst app children =>
    exact (law app children).trans
      (congrArg (sem.ruleMeaning app) (children_unique law children))

theorem children_unique (law : Interprets sem f) {gs : List Pattern} (trees : DerivationList d gs) :
    visit f trees = sem.interpretList trees := by
  cases trees with
  | nil => rfl
  | cons head tail => exact congrArg₂ EvidenceList.cons (interpret_unique law head) (children_unique law tail)

end

end Uniqueness

theorem interpretation_unique :
    ∃! fold : (∀ {g}, Derivation d g → M g), Interprets sem fold := by
  refine ⟨@sem.interpret, interpret_equation sem, ?_⟩
  intro f law
  funext g x
  exact interpret_unique sem law x

variable (other : CalculusLanguageSemantics d N) (translate : ∀ g, M g → N g)

/-- The square needs to commute on realized tuples of premise witnesses,
not necessarily on arbitrary values inhabiting the same fibres. -/
def PreservesRules : Prop :=
  ∀ {i premises g} (app : RuleApplication d i premises g) (ds : DerivationList d premises),
    translate g (sem.ruleMeaning app (sem.interpretList ds)) =
      other.ruleMeaning app (EvidenceList.map translate (sem.interpretList ds))

theorem visit_map {goals : List Pattern} (ds : DerivationList d goals) :
    visit (fun {g} t => translate g (sem.interpret t)) ds =
      EvidenceList.map translate (sem.interpretList ds) := by
  cases ds with
  | nil => rfl
  | cons _ tail => exact congrArg (EvidenceList.cons _) (visit_map tail)

theorem preserves_iff :
    PreservesRules sem other translate ↔
      ∀ {g} (t : Derivation d g), translate g (sem.interpret t) = other.interpret t := by
  let f := fun {g} (t : Derivation d g) => translate g (sem.interpret t)
  have link : PreservesRules sem other translate ↔ Interprets other (@f) := by
    constructor
    · intro ok i ps g app ds
      rw [visit_map]
      exact ok app ds
    · intro ok i ps g app ds
      rw [← visit_map]
      exact ok app ds
  rw [link]
  constructor
  · intro law g tree
    exact interpret_unique other (f := @f) law tree
  · intro all
    have same : @f = @other.interpret := by funext g t; exact all t
    rw [same]
    intro i ps g app ds
    exact interpret_equation other app ds

section Extension

variable {base : ValidatedCalculusLanguageDef} {e : ValidatedCalculusLanguageExtension base}

/-- Rechecking an article recovers the evidence of transporting it.
This concerns checked derivations, not every representation of them. -/
theorem SemanticExtension.same_article (self : SemanticExtension base e M)
    {g : Pattern} (source : Derivation base g) (target : Derivation e.target g)
    (same : target.erase = source.erase) :
    self.targetSemantics.interpret target = self.baseSemantics.interpret source := by
  have eq := erase_injective target (e.transport source)
    (same.trans (Derivation.erase_transport e.refines source).symm)
  rw [eq]
  exact self.interpret_transport source

end Extension

namespace Controls

def counts (extra : ℕ → ℕ) : {gs : List Pattern} → EvidenceList (fun _ => ℕ) gs → ℕ
  | _, .nil => 0
  | _, .cons head tail => extra head + counts extra tail

/-- Count a rule and the sizes of its subderivations. -/
def size (d : ValidatedCalculusLanguageDef) : CalculusLanguageSemantics d (fun _ => ℕ) :=
  ⟨fun _ xs => (counts id xs).succ⟩

/-- Charge at least one node per premise, even for an impossible
zero-sized subderivation. -/
def rounded (d : ValidatedCalculusLanguageDef) : CalculusLanguageSemantics d (fun _ => ℕ) :=
  ⟨fun _ xs => (counts (max 1) xs).succ⟩

theorem positive {g} (t : Derivation d g) : 1 ≤ (size d).interpret t := by
  cases t
  exact Nat.succ_le_succ (Nat.zero_le _)

theorem agree_counts {gs} (ds : DerivationList d gs) :
    counts id ((size d).interpretList ds) =
      counts (max 1) (EvidenceList.map (fun _ => id) ((size d).interpretList ds)) := by
  cases ds with
  | nil => rfl
  | cons h t =>
    simp only [CalculusLanguageSemantics.interpretList, EvidenceList.map_cons, counts,
      id_eq, max_eq_right (positive h), agree_counts t]

theorem on_derivations {g} (t : Derivation d g) :
    (size d).interpret t = (rounded d).interpret t := by
  apply (preserves_iff (size d) (rounded d) (fun _ => id)).mp _ t
  intro i ps x app ds
  exact congrArg Nat.succ (agree_counts ds)

def path := judgmentPath theoryData aData cData
def edge1 := judgmentEdge theoryData aData bData
def edge2 := judgmentEdge theoryData bData cData

def stepInst : RuleInstance := ⟨stepRule.id, [theoryData, aData, bData, cData]⟩

theorem app : RuleApplication corpus stepInst [edge1, edge2] path := by
  apply instantiateRule?_eq_some_iff_application.mp
  simp [stepInst, edge1, edge2, path, corpus, corpusDefinition,
    factRule, edgeRule, stepRule, instantiateRule?, CalculusLanguageDef.lookupRule?,
    argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
    instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentFact,
    judgmentEdge, judgmentPath, theoryData, aData, bData, cData, InferenceChecker.ruleId,
    Pattern.isGroundAt, Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList, RuleSchema.sideConditionsHold]

theorem unrealised_separates :
    let fake : EvidenceList (fun _ => ℕ) [edge1, edge2] := .cons 0 (.cons 1 .nil)
    (size corpus).ruleMeaning app fake ≠ (rounded corpus).ruleMeaning app fake := by decide

theorem path_inhabited : Nonempty (Derivation corpus path) := by
  obtain ⟨derivation, _⟩ := G2_checkRaw_iff_exists_derivation_erases_to.mp corpus_step_accepts
  exact ⟨derivation⟩

end Controls

end Mettapedia.GSLT.LanguageDef.InferenceProofRelevantSemanticExtension
