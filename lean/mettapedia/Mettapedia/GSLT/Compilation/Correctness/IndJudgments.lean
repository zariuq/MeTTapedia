module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentApplications
public import Mettapedia.GSLT.Compilation.Correctness.StrategyObservations
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTJudgmentEmbedding
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTRelationalInterpretation
public import Mettapedia.GSLT.LanguageDef.InferenceSemanticExtension

/-!
# Filtered diagrams of authored proof languages

At every stage the public inferences are the observed Transform calls.
An arrow can interpret a rule by a derivation using the rule's ordered
premises. We forget which such interpretation was used only when taking
the consequence relation. We retain the proof transformation separately.

Every consequence of an arbitrary set of assumptions over the diagram
has an open proof in one finite context at one later stage. Every closed
answer there has an actual source proof and an actual program answer.

The projected rule relation is exactly the authored inference theory
(`public_eq`). Permission, history and cost may be observed at the
witness stage (`annotated_later`). Only the claim needs to travel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.InferenceTheory

universe u

variable (S : InferenceTheory.{u})

theorem weaken {Γ Δ : S.Judgment → Prop} (h : ∀ x, Γ x → Δ x)
    {x} (p : S.Derives Γ x) : S.Derives Δ x :=
  (Translation.id S).derives (fun y given => .hyp (h y given)) p

/-- Finitary inference needs only a finite part of an assumption set. -/
theorem finite_hypotheses (Γ : S.Judgment → Prop) (x : S.Judgment) :
    S.Derives Γ x ↔ ∃ xs : List S.Judgment,
      (∀ y ∈ xs, Γ y) ∧ S.Derives (· ∈ xs) x := by
  constructor
  · intro p
    induction p with
    | @hyp y h => exact ⟨[y],by simpa, .hyp (.head _)⟩
    | @infer y ps r _ ih =>
      have collect (zs : List S.Judgment)
          (each : ∀ z ∈ zs, ∃ xs : List S.Judgment,
            (∀ w ∈ xs, Γ w) ∧ S.Derives (· ∈ xs) z) :
          ∃ xs : List S.Judgment, (∀ w ∈ xs, Γ w) ∧
            ∀ z ∈ zs, S.Derives (· ∈ xs) z := by
        induction zs with
        | nil => exact ⟨[],by simp, by simp⟩
        | cons z zs next =>
          obtain ⟨left,hl,first⟩ := each z (.head _)
          obtain ⟨right,hr,rest⟩ := next (fun w h => each w (List.mem_cons_of_mem _ h))
          refine ⟨left ++ right, ?_, ?_⟩
          · intro w m
            exact (List.mem_append.mp m).elim (hl w) (hr w)
          · intro w m
            rcases List.mem_cons.mp m with rfl | m
            · exact S.weaken (fun _ n => List.mem_append_left _ n) first
            · exact S.weaken (fun _ n => List.mem_append_right _ n) (rest _ m)
      obtain ⟨xs, all, ready⟩ := collect ps ih
      exact ⟨xs, all, .infer r ready⟩
  · rintro ⟨xs,all,p⟩
    exact S.weaken all p

end Mettapedia.GSLT.InferenceTheory

namespace Mettapedia.GSLT.Compilation.Correctness.IndJudgments

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom Represents)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef (ValidatedCalculusLanguageDef)
open Mettapedia.GSLT.LanguageDef.InferenceChecker (Derivation checkRaw RawProof checkRaw_erase
  G2_checkRaw_iff_exists_derivation_erases_to)
open Mettapedia.GSLT.LanguageDef.CertificateGSLT (Object EmbeddingObject OpenDerivation
  OpenDerivationList JudgmentEmbedding)
open AuthoredExtensions (Application application_iff compile Answer answers_iff replay_iff read?)

abbrev publicInferences (D : ValidatedCalculusLanguageDef) : InferenceTheory :=
  ⟨Pattern, Application (compile D)⟩

/-- Compile a stage from its actual calculus declaration and underlying
language, retaining every premise and side condition. -/
theorem authored (X : Object) :
    read? X.definition.val.toLanguageDef X.authoredSource = some (compile X.definition) := by
  rw [AuthoredExtensions.read_eq]
  simp [LanguageDef.CalculusExtension.admit?, X.authoredSource_recovers,
    LanguageDef.CalculusLanguageDef.validate?, X.definition.property]

/-- Compilation preserves the entire public rule relation, before taking
its closure. This also handles new hypotheses arriving at a later stage. -/
theorem public_rules (D : ValidatedCalculusLanguageDef) :
    Application (compile D) = (Extensions.theory D.val.rules).rule :=
  funext fun x => funext fun ps => propext (AuthoredExtensions.application_iff_rule D x ps)

theorem public_eq (D : ValidatedCalculusLanguageDef) :
    publicInferences D = Extensions.theory D.val.rules :=
  congrArg (InferenceTheory.mk Pattern) (public_rules D)

theorem open_iff (D : ValidatedCalculusLanguageDef) (Γ : List Pattern) (x : Pattern) :
    (publicInferences D).Derives (· ∈ Γ) x ↔ Nonempty (OpenDerivation D Γ x) := by
  constructor
  · intro d
    refine InferenceTheory.Derives.rec
      (motive := fun y _ => Nonempty (OpenDerivation D Γ y)) ?_ ?_ d
    · intro y h
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      exact ⟨.assumption i⟩
    · intro y ps r _ ih
      obtain ⟨z, r⟩ := (application_iff D _ _).mp r
      exact ⟨.byRule z r (OpenDerivationList.ofFn ps
        (fun i => Classical.choice (ih (ps.get i) (List.get_mem ps i))))⟩
  · rintro ⟨p⟩
    exact p.sound_of_ruleApplications ((publicInferences D).Derives (· ∈ Γ))
      (fun z ps y r h => .infer ((application_iff D _ _).mpr ⟨z,r⟩) h)
      (fun y h => .hyp h)

theorem closed_iff (D : ValidatedCalculusLanguageDef) (x : Pattern) :
    (publicInferences D).Holds x ↔ Answer (compile D) x := by
  unfold publicInferences
  rw [public_rules]
  exact IdentityPremises.specialization (IdentityPremises.readable_of_validated D) x

section Selection

open IdentityPremises (label lift)
open RawPatterns (objectJudgment?)
open Extensions.CallPruning (answers kept_le)

abbrev Selection (D : ValidatedCalculusLanguageDef) :=
  ∀ {q v}, (compile D).Call label q v → Prop

variable {D : ValidatedCalculusLanguageDef} (keep : Selection D)

/-- The selected calls as seen by an author. Internal identity
questions are hidden, including identities that can never be used. -/
def Selected (x : Pattern) : Prop :=
  ∃ j, objectJudgment? x = some j ∧ answers (compile D) label keep (lift j) ()

theorem selected_sound {x : Pattern} (yes : Selected keep x) : Answer (compile D) x := by
  obtain ⟨j,read,h⟩ := yes
  exact ⟨j, read, kept_le _ _ keep _ _ h⟩

/-- Only closure at public rule applications is necessary, even if the
filter drops some internal identity questions. -/
theorem selection_iff :
    (∀ x, Selected keep x ↔ ∃ p, checkRaw D x p = true) ↔
      ∀ x ps, Application (compile D) x ps →
        (∀ p ∈ ps, Selected keep p) → Selected keep x := by
  constructor
  · intro equality x ps app hs
    apply (equality x).mpr
    apply (replay_iff D x).mp
    apply (closed_iff D x).mp
    exact .infer app (fun p m => (closed_iff D p).mpr (selected_sound keep (hs p m)))
  · intro closed x
    rw [← replay_iff, answers_iff]
    refine ⟨fun h => (answers_iff D x).mp (selected_sound keep h), ?_⟩
    rintro ⟨d⟩
    exact d.sound_of_ruleApplications (Selected keep) (fun z ps y r =>
      closed y ps ((application_iff D y ps).mpr ⟨z,r⟩))

end Selection

/-- The arrow is justified by the open proof supplied at each source
application, even if none of its premises has a closed proof yet. -/
def interpret {X Y : Object} (f : JudgmentEmbedding X Y) :
    publicInferences X.definition ⟶ publicInferences Y.definition :=
  InferenceTheory.Translation.ofRules f.mapClaim (by
    intro x ps r
    obtain ⟨z,app⟩ := (application_iff X.definition _ _).mp r
    exact (open_iff Y.definition _ _).mpr ⟨f.onRule z app⟩)

def program : EmbeddingObject ⥤ InferenceTheory where
  obj X := publicInferences X.object.definition
  map f := interpret f
  map_id _ := InferenceTheory.Translation.ext rfl
  map_comp _ _ := InferenceTheory.Translation.ext rfl

/-- Interpretation of a particular checked tree yields a checked tree,
even when the interpretation uses a derived rule. -/
theorem carry {X Y : Object} (f : JudgmentEmbedding X Y) {x : Pattern} {p : RawProof}
    (checked : checkRaw X.definition x p = true) :
    ∃ d : Derivation X.definition x, d.erase = p ∧
      checkRaw Y.definition (f.mapClaim x) (f.mapDerivation d).erase = true ∧
      Answer (compile Y.definition) (f.mapClaim x) := by
  obtain ⟨d,hd⟩ := G2_checkRaw_iff_exists_derivation_erases_to.mp checked
  exact ⟨d, hd, checkRaw_erase _, (answers_iff _ _).mpr ⟨f.mapDerivation d⟩⟩

section Ground

open Mettapedia.GSLT.LanguageDef.CertificateGSLT (RelationalInterpretation RelatedContext)
open Mettapedia.GSLT.LanguageDef.InferenceChecker (RuleApplication RuleInstance)

variable {D E : ValidatedCalculusLanguageDef}

/-- The exact local condition on a function of public claims.
Duplicate source premises are separate positions in the target context,
even when the map identifies their values. -/
theorem translates_iff (f : Pattern → Pattern) :
    (∃ h : publicInferences D ⟶ publicInferences E, h.map = f) ↔
      ∀ z ps x, RuleApplication D z ps x →
        Nonempty (OpenDerivation E (ps.map f) (f x)) := by
  constructor
  · rintro ⟨h,rfl⟩ z ps x rule
    apply (open_iff E _ _).mp
    apply h.realize ((application_iff D _ _).mpr ⟨z,rule⟩)
    exact fun y m => .hyp (List.mem_map_of_mem m)
  · intro proofs
    refine ⟨InferenceTheory.Translation.ofRules f ?_, rfl⟩
    intro x ps s
    obtain ⟨z,r⟩ := (application_iff D _ _).mp s
    exact (open_iff E _ _).mpr (proofs z ps x r)

/-- On the injective maps the local test recovers a genuine judgment
embedding. It need not recover a unique proof for the rule. -/
theorem lifts_iff (h : publicInferences D ⟶ publicInferences E) :
    (∃ f : JudgmentEmbedding ⟨D⟩ ⟨E⟩, interpret f = h) ↔ Function.Injective h.map := by
  constructor
  · rintro ⟨f,rfl⟩
    exact f.mapClaim_injective
  · intro injective
    have proof := (translates_iff (D := D) (E := E) h.map).mp ⟨h,rfl⟩
    exact ⟨⟨h.map, injective, fun z ps x r => Classical.choice (proof z ps x r)⟩,
      InferenceTheory.Translation.ext rfl⟩

theorem targets_of_graph (f : Pattern → Pattern) {ps : List Pattern}
    (c : RelatedContext (fun x y => PLift (f x = y)) ps) : c.targets = ps.map f := by
  induction c with
  | nil => rfl
  | cons _ e _ ih => exact congrArg₂ List.cons e.down.symm ih

/-- Without injectivity a functional relation realizes the map on
the actual proof data. Only the choice of the open rule witnesses is
noncomputable. -/
noncomputable def relation (h : publicInferences D ⟶ publicInferences E) :
    RelationalInterpretation.{0} ⟨D⟩ ⟨E⟩ where
  Related x y := PLift (h.map x = y)
  onRule z ps x r context :=
    ⟨h.map x, ⟨rfl⟩, by
      rw [targets_of_graph h.map context]
      exact Classical.choice ((translates_iff (D := D) (E := E) h.map).mp ⟨h,rfl⟩ z ps x r)⟩

theorem carry_identifying (h : publicInferences D ⟶ publicInferences E)
    {x : Pattern} (d : Derivation D x) :
    let result := (relation h).mapDerivation d
    h.map x = result.targetGoal ∧
      checkRaw E (h.map x) result.derivation.erase = true ∧
      Answer (compile E) (h.map x) := by
  intro result
  have same : h.map x = result.targetGoal := result.related.down
  refine ⟨same, ?_⟩
  rw [same]
  exact ⟨checkRaw_erase _, (answers_iff E _).mpr ⟨result.derivation⟩⟩

/-- An independent interpretation of the old and newly added rules
extends to open queries of the actual compiled program. -/
theorem extension_sound {extension : LanguageDef.ValidatedCalculusLanguageExtension D}
    {meaning : Pattern → Prop}
    (law : LanguageDef.InferenceSemanticExtension.SemanticExtension D extension meaning)
    {Γ : Pattern → Prop} (hypotheses : ∀ x, Γ x → meaning x)
    {x : Pattern} (answer : (publicInferences extension.target).Derives Γ x) : meaning x := by
  obtain ⟨ps, supported, proof⟩ :=
    ((publicInferences extension.target).finite_hypotheses Γ x).mp answer
  obtain ⟨d⟩ := (open_iff _ _ _).mp proof
  exact d.sound_of_ruleApplications meaning law.targetRuleSound
    (fun p m => hypotheses p (supported p m))

end Ground

noncomputable section

abbrev programInd := IndDiagram.lift program
abbrev outputs (D : IndDiagram EmbeddingObject) := mapDiagram program D
abbrev theory (D : IndDiagram EmbeddingObject) := InferenceTheory.ambient (outputs D).F
abbrev atStage (D : IndDiagram EmbeddingObject) (i : D.I) (x : Pattern) :=
  InferenceTheory.inject (outputs D).F i x
abbrev checked (D : IndDiagram EmbeddingObject) (i : D.I) :=
  (D.F.obj i).object.definition

variable (D : IndDiagram EmbeddingObject)

/-- An open proof at a single later stage and a finite list of
assumptions there suffice. This includes assumptions originally supplied
at incomparable stages or through an infinite set. -/
theorem finite_proof (Γ : (theory D).Judgment → Prop) (i : D.I) (x : Pattern) :
    (theory D).Derives Γ (atStage D i x) ↔
      ∃ (j : D.I) (f : i ⟶ j) (ps : List Pattern), (∀ p ∈ ps, Γ (atStage D j p)) ∧
        Nonempty (OpenDerivation (checked D j) ps ((D.F.map f).mapClaim x)) := by
  apply (InferenceTheory.derives_iff (outputs D).F Γ (i := i) x).trans
  unfold InferenceTheory.Later
  refine exists_congr fun j => exists_congr fun f => ?_
  rw [InferenceTheory.Local, InferenceTheory.finite_hypotheses]
  exact exists_congr fun ps => and_congr_right fun _ => open_iff _ _ _

abbrev Accepted (i : D.I) (x : Pattern) := (theory D).Holds (atStage D i x)

theorem accepted_iff (i : D.I) (x : Pattern) :
    Accepted D i x ↔ ∃ (j : D.I) (f : i ⟶ j),
      Answer (compile (checked D j)) ((D.F.map f).mapClaim x) := by
  apply (InferenceTheory.holds_iff (outputs D).F (i := i) x).trans
  exact exists_congr fun j => exists_congr fun f => closed_iff _ _

theorem source_proof (i : D.I) (x : Pattern) :
    Accepted D i x ↔ ∃ (j : D.I) (f : i ⟶ j) (p : RawProof),
      checkRaw (checked D j) ((D.F.map f).mapClaim x) p = true := by
  rw [accepted_iff]
  exact exists_congr fun j => exists_congr fun f => replay_iff _ _

/-- A stage-local observation may drop evidence. If it always reports
licensed answers and becomes complete at a cofinal set of stages, it
recovers precisely the colimit answers. Only the conclusion is carried. -/
theorem observed_later (observe : D.I → Pattern → Prop)
    (sound : ∀ j x, observe j x → Answer (compile (checked D j)) x)
    (enough : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ ∀ x, Answer (compile (checked D j)) x → observe j x)
    (i : D.I) (x : Pattern) :
    Accepted D i x ↔ ∃ (j : D.I) (f : i ⟶ j), observe j ((D.F.map f).mapClaim x) := by
  constructor
  · intro yes
    obtain ⟨j,f,hit⟩ := (accepted_iff D i x).mp yes
    obtain ⟨k,⟨g⟩,sufficient⟩ := enough j
    refine ⟨k,f ≫ g,sufficient _ ?_⟩
    rw [Functor.map_comp]
    exact (closed_iff (checked D k) _).mp ((program.map (D.F.map g)).holds ((closed_iff _ _).mpr hit))
  · rintro ⟨j,f,yes⟩
    exact (accepted_iff D i x).mpr ⟨j,f,sound j _ yes⟩

/-- Even incomplete choices at many stages suffice, provided every
stage can reach one where the selected answers are closed under the
public rules. This imposes no ordering on the earlier choices. -/
theorem selected_later (keep : ∀ i, Selection (checked D i))
    (enough : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧
      ∀ x ps, Application (compile (checked D j)) x ps →
        (∀ p ∈ ps, Selected (keep j) p) → Selected (keep j) x)
    (i : D.I) (x : Pattern) :
    Accepted D i x ↔ ∃ (j : D.I) (f : i ⟶ j), Selected (keep j) ((D.F.map f).mapClaim x) := by
  refine observed_later D (fun j => Selected (keep j)) (fun j _ => selected_sound (keep j)) ?_ i x
  intro j
  obtain ⟨k,g,closed⟩ := enough j
  exact ⟨k,g,fun x hit => ((selection_iff (keep k)).mpr closed x).mpr ((replay_iff _ _).mp hit)⟩

section Annotations

open Hosting.Premises.CallReturn
open Extensions.CallPruning (annotate Issuance answers_annotated annotate_total)
open IdentityPremises (label lift)
open RawPatterns (objectJudgment?)
open Mettapedia.GSLT.Dynamics.IndexedEventValuation (Valuation)

open AuthoredExtensions (CompiledJudgment)

/-- A measurement witnesses a legal walk with a defined account. -/
def Measured {A : ValidatedCalculusLanguageDef} {T : Type}
    (issue : Issuance CompiledJudgment Unit (compile A).Site T)
    (price : Valuation (Event CompiledJudgment Unit PEmpty ((compile A).Site × T))) (x : Pattern) : Prop :=
  ∃ q path cost, objectJudgment? x = some q ∧
    Walk (annotate ((compile A).firings label) issue).calls
      ⟨.call (lift q), []⟩ path ⟨.returned (), []⟩ ∧ price.historyGrade path = some cost

/-- A positive answer can be observed through a complete annotated walk
at one stage. Earlier stages may withhold permission or fail to price a
trace. Only a cofinal set of stages must admit every source instance and
assign a total account. No map of histories between stages is required. -/
theorem annotated_later {Tag : D.I → Type}
    (issue : ∀ i, Issuance CompiledJudgment Unit (compile (checked D i)).Site (Tag i))
    (price : ∀ i, Valuation (Event CompiledJudgment Unit PEmpty ((compile (checked D i)).Site × Tag i)))
    (enough : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ (price j).IsTotal ∧
      ∀ q v (r : (compile (checked D j)).Instance label q v),
        ∃ tag, issue j (q,v) r.site r.premises tag)
    (i : D.I) (x : Pattern) :
    Accepted D i x ↔ ∃ (j : D.I) (f : i ⟶ j),
      Measured (A := checked D j) (issue j) (price j) ((D.F.map f).mapClaim x) := by
  refine observed_later D (fun j => Measured (A := checked D j) (issue j) (price j)) ?_ ?_ i x
  · rintro j x ⟨q,path,_,read,walk,_⟩
    have run := (walk_iff _).mp walk
    have yes := (Program.leastModel_iff_derivable _ _ _).mpr ⟨path,run⟩
    rw [answers_annotated] at yes
    exact selected_sound _ ⟨q,read,yes⟩
  · intro j
    obtain ⟨k,g,total,available⟩ := enough j
    refine ⟨k,g,?_⟩
    rintro x ⟨q,read,done⟩
    rw [Presentation.leastModel_eq, ← annotate_total _ _ (issue k) available,
      Program.leastModel_iff_derivable] at done
    obtain ⟨path,run⟩ := done
    obtain ⟨cost,charged⟩ := total.historyGrade_some path
    exact ⟨q,path,cost,read,(walk_iff _).mpr run,charged⟩

#print axioms public_eq
#print axioms observed_later
#print axioms annotated_later

end Annotations

variable {X Y : IndDiagram EmbeddingObject}

/-- Two representatives of a proof interpretation agree on the evidence
itself after transport. A single pair of later arrows works for all
proofs over the source stage. Equality of claim actions alone would not
justify this conclusion. -/
theorem same_evidence {f : X.value ⟶ Y.value} {i : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} {b : X.F.obj i ⟶ Y.F.obj k}
    (ha : Represents f i j a) (hb : Represents f i k b) :
    ∃ (l : Y.I) (u : j ⟶ l) (v : k ⟶ l), ∀ {x : Pattern} (d : Derivation (checked X i) x),
      ((Y.F.map u).mapDerivation (a.mapDerivation d)).erase =
      ((Y.F.map v).mapDerivation (b.mapDerivation d)).erase := by
  obtain ⟨l,u,v,same⟩ := (hb.iff a).mp ha
  refine ⟨l,u,v,fun {_} d => ?_⟩
  erw [← JudgmentEmbedding.comp_mapDerivation, ← JudgmentEmbedding.comp_mapDerivation]
  exact congrArg (fun t : X.F.obj i ⟶ Y.F.obj l => (t.mapDerivation d).erase) same

/-- A proof found at a later stage may use rules unavailable at the
stage of the query. Transport it using its own representative, then
reconcile the resulting endpoints at a common receiver. -/
theorem carry_later {f : X.value ⟶ Y.value} {i k : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (h : i ⟶ k)
    {x : Pattern} (d : Derivation (checked X k) ((X.F.map h).mapClaim x)) :
    ∃ (m : Y.I) (b : X.F.obj k ⟶ Y.F.obj m), Represents f k m b ∧
      ∃ (l : Y.I) (u : j ⟶ l) (v : m ⟶ l),
        checkRaw (checked Y l) ((Y.F.map u).mapClaim (a.mapClaim x))
          ((Y.F.map v).mapDerivation (b.mapDerivation d)).erase = true := by
  obtain ⟨m,b,hb⟩ := IndDiagram.exists_rep f k
  have next : Represents f i m (X.F.map h ≫ b) := by
    unfold Represents at *
    rw [Functor.map_comp, Category.assoc, hb, IndDiagram.ι_naturality_assoc]
  obtain ⟨l,u,v,e⟩ := (next.iff a).mp ha
  refine ⟨m,b,hb,l,u,v,?_⟩
  have same := congrArg (fun t : X.F.obj i ⟶ Y.F.obj l => t.mapClaim x) e
  change (Y.F.map u).mapClaim (a.mapClaim x) =
    (Y.F.map v).mapClaim (b.mapClaim ((X.F.map h).mapClaim x)) at same
  rw [same]
  exact checkRaw_erase _

theorem map_answer {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a)
    {x} (hx : Accepted X i x) : Accepted Y j (a.mapClaim x) := by
  have p := (InferenceTheory.transport (mapHom program f)).holds hx
  erw [InferenceTheory.transport_inject (h.map program) x] at p
  exact p

theorem iso_answer_iff {e : X.value ≅ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents e.hom i j a)
    (x : Pattern) : Accepted Y j (a.mapClaim x) ↔ Accepted X i x := by
  have p := InferenceTheory.transport_iff (IndDiagram.mapHomIso program e)
    (fun _ => False) (atStage X i x)
  change (theory Y).Holds ((InferenceTheory.transport (mapHom program e.hom)).map
    (atStage X i x)) ↔ _ at p
  erw [InferenceTheory.transport_inject (h.map program) x] at p
  exact p

theorem reindex_iff {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ D.I) [p.Final] (j : J) (x : Pattern) :
    Accepted (D.reindex p) j x ↔ Accepted D (p.obj j) x :=
  (iso_answer_iff (e := D.reindexIso p) (D.reindex_rep p j) x).symm

end

end Mettapedia.GSLT.Compilation.Correctness.IndJudgments
