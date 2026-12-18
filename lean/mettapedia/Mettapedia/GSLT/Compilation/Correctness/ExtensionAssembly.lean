module

public import Mettapedia.GSLT.Compilation.Correctness.ExtensionTransport
public import Mettapedia.GSLT.Compilation.Correctness.IndJudgments
public import Mettapedia.GSLT.LanguageDef.InferenceRuleSupport

/-!
# Where a checked proof comes from in a union of judgment declarations

A single proof may use rules from several parts of a language. Its entire
ordered proof tree can be replayed in a part precisely when the part
retains the identifiers of all its rules, provided that each retained
rule keeps its schema. Closure of the component's judgments under their
introducing rules suffices for every proof of a local goal to stay local.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleSchema RuleId JudgmentDecl)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef.InferenceRuleSupport
open Mettapedia.GSLT.LanguageDef.InferenceExtension (ProofCalculus CalculusSyntax
  elaborate elaborate_append elaborate_quote)
open Mettapedia.GSLT.LanguageDef.CalculusExtension (admit? admitted_calculus_eq)
open Mettapedia.GSLT.LanguageDef.ExtensionComposition (Compatible)
open Mettapedia.GSLT.LanguageDef.ExtensionGluing (mem_judgmentHeads_of_lookup mergeOf)

namespace Assembly

variable {D E F : ValidatedCalculusLanguageDef} {x : Pattern} {p : RawProof}

/-- Each declaration with a conclusion in the part is present in the part.
Shared judgments may occur in multiple parts. -/
def Closed (D F : ValidatedCalculusLanguageDef) : Prop :=
  ∀ r ∈ F.val.rules, D.val.hasJudgmentShape r.conclusion = true → r ∈ D.val.rules

/-- A finite check of the closure condition on declarations. -/
def closed (D F : ValidatedCalculusLanguageDef) : Bool :=
  F.val.rules.all fun r => !D.val.hasJudgmentShape r.conclusion || decide (r ∈ D.val.rules)

@[simp] theorem closed_iff : closed D F = true ↔ Closed D F := by
  simp only [closed, Closed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  exact forall_congr' fun r => forall_congr' fun _ => by
    cases D.val.hasJudgmentShape r.conclusion <;> simp

/-- Test the identifiers of this proof, including repeated uses. -/
def supplies (D : ValidatedCalculusLanguageDef) (ids : List RuleId) : Bool :=
  ids.all fun i => (D.val.lookupRule? i).isSome

private theorem lookup_id {i : RuleId} {r : RuleSchema}
    (lookup : D.val.lookupRule? i = some r) : r.id = i := by
  simpa using List.find?_some (p := fun s : RuleSchema => decide (s.id = i)) lookup

theorem refines (inc : D.val.rules ⊆ F.val.rules) : RuleLookupRefines D F := by
  intro i r lookup
  have same : r.id = i := lookup_id lookup
  rw [← same]
  exact lookupRule?_eq_some_of_mem F (inc (List.mem_of_find?_eq_some lookup))

private theorem local_application {i : RuleInstance} {ps : List Pattern}
    (app : RuleApplication F i ps x)
    (has : ∀ r, F.val.lookupRule? i.ruleId = some r → r ∈ D.val.rules) :
    RuleApplication D i ps x := by
  cases app with
  | intro r lookup args side prems result =>
    have same : r.id = i.ruleId := lookup_id lookup
    have here : D.val.lookupRule? i.ruleId = some r := by
      rw [← same]
      exact lookupRule?_eq_some_of_mem D (has r lookup)
    exact .intro _ here args side prems result

private theorem shape_before {formals : List (String × ℕ)} {args : List Pattern}
    {k : ℕ} {a b : Pattern} (valid : F.val.hasJudgmentShape a = true)
    (inst : InstantiatesAt formals args k a b) (shape : D.val.hasJudgmentShape b = true) :
    D.val.hasJudgmentShape a = true := by
  cases inst with
  | apply items =>
    simp only [CalculusLanguageDef.hasJudgmentShape] at shape ⊢
    simpa [items.length_eq] using shape
  | bvar | fvar | lambda | multiLambda | subst | collection =>
    simp [CalculusLanguageDef.hasJudgmentShape] at valid

theorem Closed.application (cl : Closed D F) {i : RuleInstance} {ps : List Pattern}
    (app : RuleApplication F i ps x) (shape : D.val.hasJudgmentShape x = true) :
    RuleApplication D i ps x := by
  apply local_application app
  intro r lookup
  apply cl r (List.mem_of_find?_eq_some lookup)
  have valid := RuleSchema.conclusion_hasJudgmentShape_of_validIn (rule_isValidIn_of_lookup F lookup)
  cases app with
  | intro s other _ _ _ inst =>
    obtain rfl := Option.some.inj (other.symm.trans lookup)
    exact shape_before (F := F) (D := D) valid inst shape

/-- Following the ordered proof down from a local conclusion keeps every
applied rule in the same part, including rules with side conditions. -/
theorem Closed.support (cl : Closed D F) (ok : checkRaw F x p = true)
    (shape : D.val.hasJudgmentShape x = true) : supplies D (ruleSupport p) = true := by
  obtain ⟨d,rfl⟩ := G2_checkRaw_iff_exists_derivation_erases_to.mp ok
  refine Derivation.rec
    (motive_1 := fun y e => D.val.hasJudgmentShape y = true →
      supplies D (ruleSupport e.erase) = true)
    (motive_2 := fun ps es => (∀ y ∈ ps, D.val.hasJudgmentShape y = true) →
      supplies D (childrenSupport es.erase) = true)
    ?_ ?_ ?_ d shape
  · intro i ps goal app children ih here
    have own := cl.application app here
    have tail := ih (InferenceNewJudgmentConservativity.RuleApplication.premises_haveJudgmentShape own)
    cases own with
    | intro r h _ _ _ _ =>
      simpa only [Derivation.erase, ruleSupport, supplies, List.all_cons, h,
        Option.isSome_some, Bool.true_and] using tail
  · intro _
    simp [DerivationList.erase, childrenSupport, supplies]
  · intro goal ps e es ih ihs shapes
    rw [List.forall_mem_cons] at shapes
    simp only [DerivationList.erase, childrenSupport, supplies, List.all_append, Bool.and_eq_true]
    exact ⟨ih shapes.1, ihs shapes.2⟩

/-- Under inclusion, having the rules of an accepted proof is also
necessary for its unchanged replay. Retaining identifiers is enough
because validation in the union forces their schemas to agree. -/
theorem replay_in_part (inc : D.val.rules ⊆ F.val.rules) (ok : checkRaw F x p = true) :
    checkRaw D x p = true ↔ supplies D (ruleSupport p) = true := by
  constructor
  · intro yes
    exact Closed.support (D := D) (F := D) (fun _ m _ => m) yes
      (checkRaw_true_goal_hasJudgmentShape yes)
  · intro enough
    apply (checkRaw_eq_of_agreement (source := F) (target := D) x p ?_).trans ok
    intro i member
    obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp enough i member)
    exact h.trans ((refines inc) i r h).symm

theorem Closed.check_iff (cl : Closed D F) (inc : D.val.rules ⊆ F.val.rules)
    (shape : D.val.hasJudgmentShape x = true) :
    checkRaw F x p = true ↔ checkRaw D x p = true :=
  ⟨fun ok => (replay_in_part inc ok).mpr (cl.support ok shape),
    checkRaw_true_of_ruleLookupRefines (refines inc)⟩

#print axioms replay_in_part
#print axioms Closed.check_iff

/-- The order of positions in a table may change. Checker receipts refer
to rule identifiers and keep their original child order. -/
def Closed.equiv (cl : Closed D F) (inc : D.val.rules ⊆ F.val.rules)
    (shape : D.val.hasJudgmentShape x = true) : CheckedProof D x ≃ CheckedProof F x where
  toFun := CheckedProof.transport (refines inc)
  invFun q := ⟨q.1, (cl.check_iff inc shape).mp q.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- All rules in the union come from the given parts. There can be
overlap and a part may omit declarations used by another part. -/
structure Cover (F : ValidatedCalculusLanguageDef) (I : Type*) where
  part : I → ValidatedCalculusLanguageDef
  rules : ∀ r, r ∈ F.val.rules ↔ ∃ i, r ∈ (part i).val.rules

namespace Cover

variable {I : Type*} (C : Cover F I)

theorem subset (i : I) : (C.part i).val.rules ⊆ F.val.rules :=
  fun _ m => (C.rules _).mpr ⟨i,m⟩

theorem application {i : RuleInstance} {ps : List Pattern} (app : RuleApplication F i ps x) :
    ∃ k, RuleApplication (C.part k) i ps x := by
  obtain ⟨r,lookup⟩ : ∃ r, F.val.lookupRule? i.ruleId = some r := by
    cases app with | intro r h _ _ _ _ => exact ⟨r,h⟩
  obtain ⟨k,inside⟩ := (C.rules r).mp (List.mem_of_find?_eq_some lookup)
  refine ⟨k, local_application app ?_⟩
  intro s second
  obtain rfl := Option.some.inj (second.symm.trans lookup)
  exact inside

/-- A proof might use several parts. Its root always belongs to one. -/
theorem goal (ok : checkRaw F x p = true) :
    ∃ k, (C.part k).val.hasJudgmentShape x = true := by
  obtain ⟨d,_⟩ := G2_checkRaw_iff_exists_derivation_erases_to.mp ok
  cases d with
  | byRule _ app _ =>
    obtain ⟨k,own⟩ := C.application app
    exact ⟨k, own.conclusion_hasJudgmentShape⟩

/-- For a fixed accepted proof, compute all its hosts in a list of parts. -/
def hosts (ks : List I) (q : RawProof) : List I :=
  ks.filter fun k => supplies (C.part k) (ruleSupport q)

theorem mem_hosts {ks : List I} {k : I} (ok : checkRaw F x p = true) :
    k ∈ C.hosts ks p ↔ k ∈ ks ∧ checkRaw (C.part k) x p = true := by
  rw [hosts, List.mem_filter, replay_in_part (C.subset k) ok]

theorem closed_of_pairwise (locality : ∀ i j, Closed (C.part i) (C.part j)) (i : I) :
    Closed (C.part i) F := by
  intro r m has
  obtain ⟨j,mem⟩ := (C.rules _).mp m
  exact locality i j _ mem has

theorem replay (locality : ∀ i, Closed (C.part i) F) (x : Pattern) (p : RawProof) :
    checkRaw F x p = true ↔ ∃ i, checkRaw (C.part i) x p = true := by
  constructor
  · intro ok
    obtain ⟨k,shape⟩ := C.goal ok
    exact ⟨k, ((locality k).check_iff (C.subset k) shape).mp ok⟩
  · rintro ⟨k,h⟩
    exact checkRaw_true_of_ruleLookupRefines (refines (C.subset k)) h

theorem answers (locality : ∀ i, Closed (C.part i) F) (x : Pattern) :
    Answer (compile F) x ↔ ∃ i, Answer (compile (C.part i)) x := by
  simp only [replay_iff, C.replay locality x]
  exact exists_comm

/-- A weaker criterion when only answers are observed. Premises may be
supplied by different parts, and the receiving proof of the conclusion
may use other rules entirely. -/
theorem answers_iff_closed :
    (∀ x, Answer (compile F) x ↔ ∃ i, Answer (compile (C.part i)) x) ↔
      ∀ i x ps, Application (compile (C.part i)) x ps →
        (∀ y ∈ ps, ∃ j, Answer (compile (C.part j)) y) →
        ∃ k, Answer (compile (C.part k)) x := by
  constructor
  · intro same i y ps app prem
    apply (same y).mp
    obtain ⟨r,ho⟩ := (application_iff (C.part i) y ps).mp app
    have localRule := ho.transport (refines (C.subset i))
    rw [← IndJudgments.closed_iff]
    exact .infer ((application_iff F y ps).mpr ⟨r,localRule⟩)
      (fun z hz => (IndJudgments.closed_iff F z).mpr ((same z).mpr (prem z hz)))
  · intro closed y
    constructor
    · intro yes
      obtain ⟨d⟩ := (answers_iff F y).mp yes
      apply d.sound_of_ruleApplications (fun z => ∃ j, Answer (compile (C.part j)) z)
      intro inst ps z app
      obtain ⟨i,hi⟩ := C.application app
      exact closed i z ps ((application_iff (C.part i) z ps).mpr ⟨inst,hi⟩)
    · rintro ⟨k,h⟩
      obtain ⟨q,ok⟩ := (replay_iff _ _).mp h
      exact (replay_iff _ _).mpr ⟨q,checkRaw_true_of_ruleLookupRefines (refines (C.subset k)) ok⟩

#print axioms mem_hosts
#print axioms replay
#print axioms answers_iff_closed

end Cover

section Documents

open ExtensionGluing (eraseDups_length_iff_nodup)
open ExtensionAlongMorphisms (compatible_symm append?_eq_mergeOf)

variable {L : ValidatedLanguageDef} {ds : List CalculusSyntax}
    {cs : List ValidatedCalculusLanguageDef}

/-- The declaration test between independently admitted documents. -/
def Separate (D E : ValidatedCalculusLanguageDef) : Prop :=
  Compatible D.val.toCalculus E.val.toCalculus

private theorem compatible_merge {a b c : ProofCalculus} :
    Compatible a (mergeOf b c) ↔ Compatible a b ∧ Compatible a c := by
  have conv : (mergeOf b c).conversion = none ↔ b.conversion = none ∧ c.conversion = none := by
    cases h : c.conversion <;> simp [mergeOf,h]
  constructor
  · intro h
    obtain ⟨heads,ids,root⟩ := h
    simp only [ExtensionGluing.mergeOf_judgments, ExtensionGluing.mergeOf_rules,
      List.map_append, List.mem_append, not_or] at heads ids
    rw [conv, or_and_left] at root
    exact ⟨⟨fun _ m => (heads _ m).1,fun _ m => (ids _ m).1,root.1⟩,
           ⟨fun _ m => (heads _ m).2,fun _ m => (ids _ m).2,root.2⟩⟩
  · rintro ⟨l,r⟩
    constructor
    · intro head member
      simp only [ExtensionGluing.mergeOf_judgments, List.map_append, List.mem_append, not_or]
      exact ⟨l.judgmentHeads _ member,r.judgmentHeads _ member⟩
    · intro id member
      simp only [ExtensionGluing.mergeOf_rules, List.map_append, List.mem_append, not_or]
      exact ⟨l.ruleIds _ member,r.ruleIds _ member⟩
    · rw [conv, or_and_left]
      exact ⟨l.conversion,r.conversion⟩

def joined : List ValidatedCalculusLanguageDef → ProofCalculus
  | [] => .empty
  | c :: rest => mergeOf c.val.toCalculus (joined rest)

private theorem separate_all (D : ValidatedCalculusLanguageDef) :
    Compatible D.val.toCalculus (joined cs) ↔ ∀ E ∈ cs, Separate D E := by
  induction cs with
  | nil =>
    simp only [joined, List.not_mem_nil, false_implies, implies_true, iff_true]
    exact ⟨by simp [ProofCalculus.empty],by simp [ProofCalculus.empty],Or.inr rfl⟩
  | cons E cs ih =>
    rw [joined, compatible_merge, ih, List.forall_mem_cons]
    rfl

private def distinct (a : ProofCalculus) : Prop :=
  (a.judgments.map JudgmentDecl.head).Nodup ∧ (a.rules.map RuleSchema.id).Nodup

private theorem unique_valid (F : ValidatedCalculusLanguageDef) : distinct F.val.toCalculus := by
  have ok := F.property
  simp only [CalculusLanguageDef.isValid, CalculusLanguageDef.hasValidLocalRules,
    CalculusLanguageDef.judgmentSignatureValid, Bool.and_eq_true,
    CalculusLanguageDef.judgmentHeads, CalculusLanguageDef.ruleIds] at ok
  exact ⟨(eraseDups_length_iff_nodup _).mp ok.1.1.2.1.2,
    (eraseDups_length_iff_nodup _).mp ok.1.1.1.2⟩

private theorem split_doc {a : CalculusSyntax}
    (read : (a :: ds).mapM (admit? L.language) = some cs) :
    ∃ d rest, admit? L.language a = some d ∧ ds.mapM (admit? L.language) = some rest ∧
      cs = d :: rest := by
  cases h : admit? L.language a <;> cases t : ds.mapM (admit? L.language) <;>
    simp [List.mapM_cons,h,t] at read ⊢
  exact read.symm

private theorem elaborate_many {c : ProofCalculus}
    (read : ds.mapM (admit? L.language) = some cs) (whole : elaborate ds.flatten = some c) :
    c = joined cs ∧ (distinct c → cs.Pairwise Separate) := by
  induction ds generalizing cs c with
  | nil =>
    simp at read
    simp at whole
    subst c cs
    exact ⟨rfl, fun _ => .nil⟩
  | cons a ds ih =>
    obtain ⟨d,rest,first,tail,rfl⟩ := split_doc (L := L) read
    rw [List.flatten_cons, elaborate_append, admitted_calculus_eq first] at whole
    cases h : elaborate ds.flatten with
    | none => simp [h] at whole
    | some b =>
      rw [h] at whole
      change d.val.toCalculus.append? b = some c at whole
      have conv : d.val.toCalculus.conversion = none ∨ b.conversion = none := by
        cases e : d.val.conversion with
        | none => exact Or.inl e
        | some z =>
          cases f : b.conversion with
          | none => exact Or.inr rfl
          | some w => simp [ProofCalculus.append?,e,f] at whole
      rw [append?_eq_mergeOf conv] at whole
      obtain rfl := Option.some.inj whole
      obtain ⟨rfl,more⟩ := ih tail h
      refine ⟨rfl, fun valid => List.pairwise_cons.mpr ⟨(separate_all d).mp ?_,more ?_⟩⟩
      all_goals
        simp only [distinct,ExtensionGluing.mergeOf_judgments,ExtensionGluing.mergeOf_rules,
          List.map_append,List.nodup_append] at valid
      · exact ⟨fun h m n => valid.1.2.2 h m h n rfl,
               fun i m n => valid.2.2.2 i m i n rfl,conv⟩
      · exact ⟨valid.1.2.1,valid.2.2.1⟩

/-- A list of independently admitted judgment documents on a validated
core can be compiled together exactly when every pair is compatible. -/
theorem read_many (L : ValidatedLanguageDef)
    (read : ds.mapM (admit? L.language) = some cs) :
    (read? L.language ds.flatten).isSome ↔ cs.Pairwise Separate := by
  constructor
  · intro compiled
    rw [read_eq,Option.isSome_map] at compiled
    obtain ⟨d,ok⟩ := Option.isSome_iff_exists.mp compiled
    exact (elaborate_many (L := L) read (admitted_calculus_eq ok)).2 (unique_valid d)
  · induction ds generalizing cs with
    | nil =>
      intro _
      refine (read_iff _ _).mpr ⟨.empty,InferenceExtension.elaborate_empty,?_⟩
      simp [CalculusLanguageDef.isValid, CalculusLanguageDef.hasValidLocalRules,
        CalculusLanguageDef.extend, ProofCalculus.empty, CalculusLanguageDef.ruleIds,
        CalculusLanguageDef.judgmentSignatureValid, CalculusLanguageDef.judgmentHeads,
        CalculusLanguageDef.conversionDeclarationValid,L.valid]
    | cons a ds ih =>
      obtain ⟨d,rest,first,tail,rfl⟩ := split_doc (L := L) read
      intro pairs
      obtain ⟨front,back⟩ := List.pairwise_cons.mp pairs
      have accepted := ih tail back
      rw [read_eq,Option.isSome_map] at accepted
      obtain ⟨e,acc⟩ := Option.isSome_iff_exists.mp accepted
      apply (compatible_iff L first acc).mpr
      rw [(elaborate_many (L := L) tail (admitted_calculus_eq acc)).1]
      exact (separate_all d).mpr front

#print axioms read_many

theorem Separate.apart (h : Separate D E) (here : D.val.hasJudgmentShape x = true)
    (there : E.val.hasJudgmentShape x = true) : False := by
  cases x with
  | apply op xs =>
    exact h.judgmentHeads op (mem_judgmentHeads_of_lookup
      (definition := D.val) (arity := xs.length) here)
      (mem_judgmentHeads_of_lookup (definition := E.val) (arity := xs.length) there)
  | _ => simp [CalculusLanguageDef.hasJudgmentShape] at here

theorem Separate.closed (h : Separate D E) : Closed D E := by
  intro r m has
  exact False.elim (h.apart has (RuleSchema.conclusion_hasJudgmentShape_of_validIn
    (rule_isValidIn_of_mem E m)))

private theorem parts_iff (r : RuleSchema) :
    r ∈ (joined cs).rules ↔ ∃ c ∈ cs, r ∈ c.val.rules := by
  induction cs with
  | nil => simp [joined,ProofCalculus.empty]
  | cons c cs ih => simp [joined,ih]

/-- Positions address the input documents, even if some are empty. -/
def documents (eq : F.val.toCalculus = joined cs) : Cover F (Fin cs.length) where
  part := cs.get
  rules r := by
    change r ∈ F.val.toCalculus.rules ↔ _
    rw [eq, parts_iff]
    constructor
    · rintro ⟨d,h,m⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      exact ⟨i,m⟩
    · rintro ⟨i,m⟩
      exact ⟨_,List.get_mem cs i,m⟩

private theorem apart_indices (pairs : cs.Pairwise Separate) {i j : Fin cs.length} (ne : i ≠ j) :
    Separate (cs.get i) (cs.get j) := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact List.pairwise_iff_get.mp pairs i j h
  · exact compatible_symm (List.pairwise_iff_get.mp pairs j i h)

theorem documents_closed (eq : F.val.toCalculus = joined cs) (pairs : cs.Pairwise Separate) :
    ∀ i, Closed ((documents eq).part i) F := by
  apply Cover.closed_of_pairwise
  intro i j
  by_cases same : i = j
  · subst j
    exact fun _ m _ => m
  · exact (apart_indices pairs same).closed

/-- Select the only document which can discharge the conclusion.
This test uses the declared head and arity, without any proof search. -/
def owner? (cs : List ValidatedCalculusLanguageDef) (x : Pattern) : Option (Fin cs.length) :=
  (List.finRange cs.length).find? fun i => (cs.get i).val.hasJudgmentShape x

theorem owner_some (eq : F.val.toCalculus = joined cs)
    (ok : checkRaw F x p = true) : (owner? cs x).isSome := by
  obtain ⟨i,h⟩ := (documents eq).goal ok
  exact List.find?_isSome.mpr ⟨i, List.mem_finRange i,h⟩

private theorem owner_shape {i : Fin cs.length} (own : owner? cs x = some i) :
    (cs.get i).val.hasJudgmentShape x = true :=
  List.find?_some (p := fun j => (cs.get j).val.hasJudgmentShape x) own

theorem owner_iff (eq : F.val.toCalculus = joined cs) (pairs : cs.Pairwise Separate)
    (ok : checkRaw F x p = true) (i : Fin cs.length) :
    owner? cs x = some i ↔ checkRaw (cs.get i) x p = true := by
  constructor
  · intro own
    exact ((documents_closed eq pairs i).check_iff ((documents eq).subset i)
      (owner_shape own)).mp ok
  · intro here
    obtain ⟨j,h⟩ := Option.isSome_iff_exists.mp (owner_some eq ok)
    by_cases same : j = i
    · exact same ▸ h
    · exact False.elim ((apart_indices pairs same).apart (owner_shape h)
        (checkRaw_true_goal_hasJudgmentShape here))

/-- The compiler accepts exactly the disjoint sum of the checked trees
of the independently admitted documents. Both operations preserve every
rule instance, instantiation argument and ordered child. -/
def split (eq : F.val.toCalculus = joined cs) (pairs : cs.Pairwise Separate) (x : Pattern) :
    CheckedProof F x ≃ (Σ i : Fin cs.length, CheckedProof (cs.get i) x) where
  toFun q := ⟨(owner? cs x).get (owner_some eq q.2), q.1,
    (owner_iff eq pairs q.2 _).mp (Option.some_get _).symm⟩
  invFun q := ⟨q.2.1,checkRaw_true_of_ruleLookupRefines (refines ((documents eq).subset q.1)) q.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv := by
    rintro ⟨i,q⟩
    have ok := checkRaw_true_of_ruleLookupRefines (refines ((documents eq).subset i)) q.2
    have same : (owner? cs x).get (owner_some eq ok) = i :=
      Option.some.inj ((Option.some_get _).trans ((owner_iff eq pairs ok i).mpr q.2))
    apply Sigma.ext same
    exact (Subtype.heq_iff_coe_eq (fun a =>
      iff_of_eq (congrArg (fun j => checkRaw (cs.get j) x a = true) same))).mpr rfl

#print axioms split

/-- Start with the syntax of every separately admitted document. The
concatenation has the original underlying language, and the same raw
receipt works in both directions. -/
theorem assemble (L : ValidatedLanguageDef)
    (read : ds.mapM (admit? L.language) = some cs) (pairs : cs.Pairwise Separate) :
    ∃ F, admit? L.language ds.flatten = some F ∧ F.val.toLanguageDef = L.language ∧
      read? L.language ds.flatten = some (compile F) ∧ F.val.toCalculus = joined cs ∧
      (∀ x p, checkRaw F x p = true ↔ ∃ c ∈ cs, checkRaw c x p = true) ∧
      (∀ x, Answer (compile F) x ↔ ∃ c ∈ cs, Answer (compile c) x) := by
  have success := (read_many L read).mpr pairs
  rw [read_eq,Option.isSome_map] at success
  obtain ⟨f,ok⟩ := Option.isSome_iff_exists.mp success
  have eq := (elaborate_many (L := L) read (admitted_calculus_eq ok)).1
  have members (P : ValidatedCalculusLanguageDef → Prop) :
      (∃ i, P ((documents eq).part i)) ↔ ∃ c ∈ cs, P c := by
    constructor
    · rintro ⟨i,h⟩
      exact ⟨_,List.get_mem cs i,h⟩
    · rintro ⟨c,m,h⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
      exact ⟨i,h⟩
  exact ⟨f,ok,CalculusExtension.admitted_erase_eq ok,by rw [read_eq,ok]; rfl,eq,
    fun x p => ((documents eq).replay (documents_closed eq pairs) x p).trans
      (members (fun c => checkRaw c x p = true)),
    fun x => ((documents eq).answers (documents_closed eq pairs) x).trans
      (members (fun c => Answer (compile c) x))⟩

private theorem reorder_map {α β : Type} {us vs : List α} {parts : List β} (f : α → Option β)
    (perm : us.Perm vs) (load : us.mapM f = some parts) :
    ∃ qs, vs.mapM f = some qs ∧ parts.Perm qs := by
  induction perm generalizing parts with
  | nil =>
    simp at load
    simp [load]
  | cons a _ ih =>
    cases h : f a with
    | none => simp [List.mapM_cons,h] at load
    | some b =>
      rename_i as bs prior
      cases g : as.mapM f with
      | none => simp [List.mapM_cons,h,g] at load
      | some ts =>
        obtain ⟨qs,t,perm⟩ := ih g
        simp [List.mapM_cons,h,g] at load
        subst parts
        exact ⟨b :: qs,by simp [List.mapM_cons,h,t],perm.cons b⟩
  | swap a b rest =>
    cases ha : f a <;> cases hb : f b <;> cases hr : rest.mapM f <;>
      simp [List.mapM_cons,ha,hb,hr] at load ⊢
    subst parts
    exact List.Perm.swap _ _ _
  | trans _ _ left right =>
    obtain ⟨qs,t,u⟩ := left load
    obtain ⟨rs,v,w⟩ := right t
    exact ⟨_,v,u.trans w⟩

/-- Reordering whole documents changes site positions in the generated
program. The proof checker sees exactly the same trees at every goal,
including identical rejections. -/
theorem reorder (L : ValidatedLanguageDef) {es : List CalculusSyntax}
    (read : ds.mapM (admit? L.language) = some cs)
    (first : admit? L.language ds.flatten = some F) (perm : ds.Perm es) :
    ∃ G, admit? L.language es.flatten = some G ∧
      (∀ x p, checkRaw G x p = checkRaw F x p) ∧
      (∀ x, Answer (compile G) x ↔ Answer (compile F) x) := by
  obtain ⟨qs,second,parts⟩ := reorder_map _ perm read
  have pairs := (elaborate_many (L := L) read (admitted_calculus_eq first)).2 (unique_valid F)
  obtain ⟨d,h,_,_,_,a,b⟩ := assemble L read pairs
  obtain rfl := Option.some.inj (h.symm.trans first)
  obtain ⟨g,ok,_,_,_,c,e⟩ := assemble L second (parts.pairwise pairs (fun p => compatible_symm p))
  refine ⟨g,ok,fun x p => Bool.eq_iff_iff.mpr ?_, fun x => ?_⟩
  · simp only [c,a,parts.mem_iff]
  · simp only [b,e,parts.mem_iff]

#print axioms assemble
#print axioms reorder

end Documents

section Open

open IndJudgments (publicInferences open_iff)
open LanguageDef.CertificateGSLT (OpenDerivation)

/-- A rule with a local conclusion can ask only local judgments, even
in an open proof with other assumptions in scope. -/
theorem Closed.relative (cl : Closed D F) {Γ : Pattern → Prop}
    (h : (publicInferences F).Derives Γ x) (shape : D.val.hasJudgmentShape x = true) :
    (publicInferences D).Derives (fun y => Γ y ∧ D.val.hasJudgmentShape y = true) x := by
  refine InferenceTheory.Derives.rec (S := publicInferences F) (Γ := Γ)
    (motive := fun y _ => D.val.hasJudgmentShape y = true →
      (publicInferences D).Derives (fun z => Γ z ∧ D.val.hasJudgmentShape z = true) y)
    ?_ ?_ h shape
  · exact fun p sh => .hyp ⟨p,sh⟩
  · intro y ps a _ ih shape
    obtain ⟨i,r⟩ := (application_iff F y ps).mp a
    have app := cl.application r shape
    exact .infer ((application_iff D y ps).mpr ⟨i,app⟩) (fun z m => ih z m
      (InferenceNewJudgmentConservativity.RuleApplication.premises_haveJudgmentShape app z m))

/-- The subcontext witnessing a conclusion in a part may always be
taken finite, even if the original set of hypotheses is infinite. -/
def InPart (D : ValidatedCalculusLanguageDef) (Γ : Pattern → Prop) (x : Pattern) : Prop :=
  D.val.hasJudgmentShape x = true ∧
    ∃ ps : List Pattern, (∀ y ∈ ps, Γ y ∧ D.val.hasJudgmentShape y = true) ∧
      Nonempty (OpenDerivation D ps x)

/-- A hypothesis supplied directly need not have a declared shape.
Every conclusion obtained from rules belongs to a single closed part. -/
theorem Cover.relative {I : Type*} (C : Cover F I) (cl : ∀ i, Closed (C.part i) F)
    (Γ : Pattern → Prop) (x : Pattern) :
    (publicInferences F).Derives Γ x ↔ Γ x ∨ ∃ i, InPart (C.part i) Γ x := by
  constructor
  · intro h
    have root : Γ x ∨ ∃ i, (C.part i).val.hasJudgmentShape x = true := by
      refine InferenceTheory.Derives.rec (S := publicInferences F) (Γ := Γ)
        (motive := fun y _ => Γ y ∨ ∃ i, (C.part i).val.hasJudgmentShape y = true)
        (fun p => Or.inl p) ?_ h
      · intro _ _ app _ _
        obtain ⟨r,a⟩ := (application_iff F _ _).mp app
        obtain ⟨k,ak⟩ := C.application a
        exact .inr ⟨k,ak.conclusion_hasJudgmentShape⟩
    rcases root with given|⟨k,shape⟩
    · exact .inl given
    obtain ⟨ps,mem,proof⟩ := ((publicInferences _).finite_hypotheses _ _).mp
      ((cl k).relative h shape)
    exact .inr ⟨k,shape,ps,mem,(open_iff _ _ _).mp proof⟩
  · rintro (given | ⟨k,_,ps,mem,proof⟩)
    · exact .hyp given
    obtain ⟨d⟩ := proof
    exact d.sound_of_ruleApplications ((publicInferences F).Derives Γ)
      (fun i ys y a ih => .infer ((application_iff F y ys).mpr
        ⟨i,a.transport (refines (C.subset k))⟩) ih)
      (fun y p => .hyp (mem y p).1)

#print axioms Cover.relative

end Open

section Growth

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open LanguageDef.CertificateGSLT (EmbeddingObject)
open IndJudgments (checked publicInferences outputs theory atStage)

/-- Relate a stage to the proposed decomposition by checking both the
individual documents and the complete source on the same core. -/
structure Presented (F : ValidatedCalculusLanguageDef) (cs : List ValidatedCalculusLanguageDef) : Prop where
  reads : ∃ (L : ValidatedLanguageDef) (ds : List CalculusSyntax),
    ds.mapM (admit? L.language) = some cs ∧ admit? L.language ds.flatten = some F

variable {cs : List ValidatedCalculusLanguageDef}

theorem Presented.data (given : Presented F cs) :
    F.val.toCalculus = joined cs ∧ cs.Pairwise Separate := by
  obtain ⟨L,ds,read,ok⟩ := given.reads
  have info := elaborate_many (L := L) read (admitted_calculus_eq ok)
  exact ⟨info.1,info.2 (unique_valid F)⟩

theorem Presented.relative (given : Presented F cs) (Γ : Pattern → Prop) (x : Pattern) :
    (publicInferences F).Derives Γ x ↔
      Γ x ∨ ∃ i : Fin cs.length, InPart (cs.get i) Γ x :=
  (documents given.data.1).relative (documents_closed given.data.1 given.data.2) Γ x

variable {X Y : IndDiagram EmbeddingObject}

/-- A finite family of open consequences can be read at a single later
stage using only separate document interpreters. Each goal may have a
different owner. The decompositions may change along every arrow, and
are required only arbitrarily far along the diagram. -/
theorem together (X : IndDiagram EmbeddingObject)
    (parts : X.I → List ValidatedCalculusLanguageDef)
    (often : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ Presented (checked X j) (parts j))
    (Γ : (theory X).Judgment → Prop) (i : X.I) (goals : List Pattern) :
    (∀ x ∈ goals, (theory X).Derives Γ (atStage X i x)) ↔
      ∃ (j : X.I) (f : i ⟶ j), Presented (checked X j) (parts j) ∧
        ∀ x ∈ goals, Γ (atStage X j ((X.F.map f).mapClaim x)) ∨
          ∃ k : Fin (parts j).length, InPart ((parts j).get k) (fun z => Γ (atStage X j z))
            ((X.F.map f).mapClaim x) := by
  constructor
  · intro yes
    obtain ⟨j,f,localProof⟩ := InferenceTheory.gather (outputs X).F Γ (i := i) goals
      (fun x mem => (InferenceTheory.derives_iff (outputs X).F Γ (i := i) x).mp (yes x mem))
    obtain ⟨l,⟨g⟩,admitted⟩ := often j
    refine ⟨l,f ≫ g,admitted,fun x mem =>
      (admitted.relative (fun z => Γ (atStage X l z)) ((X.F.map (f ≫ g)).mapClaim x)).mp ?_⟩
    rw [Functor.map_comp]
    exact InferenceTheory.local_map (outputs X).F Γ g (localProof x mem)
  · rintro ⟨j,f,admitted,found⟩ x mem
    exact (InferenceTheory.derives_iff (outputs X).F Γ (i := i) x).mpr
      ⟨j,f,(admitted.relative (fun z => Γ (atStage X j z)) _).mpr (found x mem)⟩

/-- Two representatives of the same ind-morphism agree on the receiving
document and on the entire checked proof after refinement. The same
refinement works for every derivation at the starting stage. -/
theorem same_document
    (parts : Y.I → List ValidatedCalculusLanguageDef)
    (often : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ Presented (checked Y j) (parts j))
    {f : X.value ⟶ Y.value} {i : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} {b : X.F.obj i ⟶ Y.F.obj k}
    (ha : Represents f i j a) (hb : Represents f i k b) :
    ∃ (l : Y.I) (u : j ⟶ l) (v : k ⟶ l), Presented (checked Y l) (parts l) ∧
      ∀ {x : Pattern} (d : Derivation (checked X i) x),
        let left := a ≫ Y.F.map u
        let right := b ≫ Y.F.map v
        (left.mapDerivation d).erase = (right.mapDerivation d).erase ∧
        ∃! q : Fin (parts l).length,
          checkRaw ((parts l).get q) (left.mapClaim x) (left.mapDerivation d).erase = true ∧
          checkRaw ((parts l).get q) (right.mapClaim x) (right.mapDerivation d).erase = true := by
  obtain ⟨m,u,v,e⟩ := (hb.iff a).mp ha
  obtain ⟨l,⟨w⟩,admitted⟩ := often m
  have same : a ≫ Y.F.map (u ≫ w) = b ≫ Y.F.map (v ≫ w) := by
    rw [Functor.map_comp,Functor.map_comp,← Category.assoc,e,Category.assoc]
  refine ⟨l,u ≫ w,v ≫ w,admitted,?_⟩
  intro x d
  dsimp only
  rw [← same]
  refine ⟨rfl,?_⟩
  have ok := checkRaw_erase ((a ≫ Y.F.map (u ≫ w)).mapDerivation d)
  have pick := owner_iff admitted.data.1 admitted.data.2 ok
  obtain ⟨q,h⟩ := Option.isSome_iff_exists.mp (owner_some admitted.data.1 ok)
  exact ⟨q,⟨(pick q).mp h,(pick q).mp h⟩,
    fun r hr => Option.some.inj (((pick r).mpr hr.1).symm.trans h)⟩

#print axioms together
#print axioms same_document

/-- For maps of consequence relations, claims can be identified and
the map has no action on a chosen proof tree. Even here the owner
and the entire set of admissible receiving proofs agree after a
common refinement. -/
theorem same_choices {Z : IndDiagram InferenceTheory}
    (parts : Y.I → List ValidatedCalculusLanguageDef)
    (often : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ Presented (checked Y j) (parts j))
    {f : Z.value ⟶ (outputs Y).value} {i : Z.I} {j k : Y.I}
    {a : Z.F.obj i ⟶ (outputs Y).F.obj j} {b : Z.F.obj i ⟶ (outputs Y).F.obj k}
    (ha : Represents f i j a) (hb : Represents f i k b) :
    ∃ (l : Y.I) (u : j ⟶ l) (v : k ⟶ l), Presented (checked Y l) (parts l) ∧
      ∀ x, (Z.F.obj i).Holds x →
        let left := (a ≫ (outputs Y).F.map u).map x
        let right := (b ≫ (outputs Y).F.map v).map x
        ∃ q : Fin (parts l).length,
          owner? (parts l) left = some q ∧ owner? (parts l) right = some q ∧
          Answer (compile ((parts l).get q)) left ∧
          ∀ p, checkRaw ((parts l).get q) left p = checkRaw (checked Y l) right p := by
  obtain ⟨m,u,v,e⟩ := (hb.iff a).mp ha
  obtain ⟨l,⟨w⟩,admitted⟩ := often m
  have same : a ≫ (outputs Y).F.map (u ≫ w) = b ≫ (outputs Y).F.map (v ≫ w) := by
    rw [Functor.map_comp,Functor.map_comp,← Category.assoc,e,Category.assoc]
  refine ⟨l,u ≫ w,v ≫ w,admitted,?_⟩
  intro x hx
  dsimp only
  rw [← same]
  let r := a ≫ (outputs Y).F.map (u ≫ w)
  have yes := (IndJudgments.closed_iff (checked Y l) (r.map x)).mp (r.holds hx)
  obtain ⟨p,hp⟩ := (replay_iff _ _).mp yes
  obtain ⟨q,h⟩ := Option.isSome_iff_exists.mp (owner_some admitted.data.1 hp)
  refine ⟨q,h,h,(replay_iff _ _).mpr ⟨p,
    (owner_iff admitted.data.1 admitted.data.2 hp q).mp h⟩,fun p' => ?_⟩
  exact Bool.eq_iff_iff.mpr
    ((documents_closed admitted.data.1 admitted.data.2 q).check_iff
      ((documents admitted.data.1).subset q) (owner_shape h)).symm

#print axioms same_choices

end Growth

section Restriction

/-- Keeping a subset of the rules keeps their validation. The judgment
signature, including its conversion interface, stays in force. -/
def restrict (F : ValidatedCalculusLanguageDef) (keep : RuleSchema → Bool) :
    ValidatedCalculusLanguageDef := by
  refine ⟨{ F.val with rules := F.val.rules.filter keep }, ?_⟩
  have ok := F.property
  simp only [CalculusLanguageDef.isValid, CalculusLanguageDef.hasValidLocalRules,
    CalculusLanguageDef.ruleIds, Bool.and_eq_true, List.all_eq_true,
    ExtensionGluing.eraseDups_length_iff_nodup] at ok ⊢
  have sub : (F.val.rules.filter keep).Sublist F.val.rules := List.filter_sublist
  exact ⟨⟨⟨⟨⟨ok.1.1.1.1.1,fun r h => ok.1.1.1.1.2 r (sub.subset h)⟩,
    ok.1.1.1.2.sublist (sub.map RuleSchema.id)⟩,ok.1.1.2⟩,
    fun r h => ok.1.2 r (sub.subset h)⟩,ok.2⟩

theorem restrict_rules (F : ValidatedCalculusLanguageDef) (keep : RuleSchema → Bool) :
    (restrict F keep).val.rules ⊆ F.val.rules := List.filter_sublist.subset

/-- The subprogram needed to run one specific checked proof. -/
def needed (F : ValidatedCalculusLanguageDef) (p : RawProof) :=
  restrict F fun r => decide (r.id ∈ ruleSupport p)

theorem needed_iff {r : RuleSchema} :
    r ∈ (needed F p).val.rules ↔ r ∈ F.val.rules ∧ r.id ∈ ruleSupport p := by
  simp [needed,restrict]

/-- Minimality among rule restrictions is proof-specific. Another
proof of the same answer can have a different least subprogram. -/
theorem least (inc : D.val.rules ⊆ F.val.rules) (ok : checkRaw F x p = true) :
    checkRaw D x p = true ↔ (needed F p).val.rules ⊆ D.val.rules := by
  rw [replay_in_part inc ok]
  constructor
  · intro retained r m
    obtain ⟨full,used⟩ := needed_iff.mp m
    obtain ⟨s,h⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp retained r.id used)
    have same := Option.some.inj ((refines inc r.id s h).symm.trans
      (lookupRule?_eq_some_of_mem F full))
    exact same ▸ List.mem_of_find?_eq_some h
  · intro contains
    have present := (replay_in_part (D := F) (fun _ m => m) ok).mp ok
    apply List.all_eq_true.mpr
    intro i member
    obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp present i member)
    have here := contains (needed_iff.mpr ⟨List.mem_of_find?_eq_some h, (lookup_id h).symm ▸ member⟩)
    exact Option.isSome_iff_exists.mpr ⟨r,by
      rw [← lookup_id h]
      exact lookupRule?_eq_some_of_mem D here⟩

theorem needed_replays (ok : checkRaw F x p = true) :
    checkRaw (needed F p) x p = true ∧ Answer (compile (needed F p)) x := by
  have enough : checkRaw (needed F p) x p = true :=
    (least (D := needed F p) (restrict_rules F _) ok).mpr (fun _ m => m)
  exact ⟨enough,(replay_iff _ _).mpr ⟨_,enough⟩⟩

/-- The data used by two proofs must fit in the same part to replay
the pair there. The rule filter can be built before choosing a host. -/
theorem batch {tasks : List (Pattern × RawProof)}
    (inc : D.val.rules ⊆ F.val.rules)
    (yes : ∀ t ∈ tasks, checkRaw F t.1 t.2 = true) :
    (∀ t ∈ tasks, checkRaw D t.1 t.2 = true) ↔
      (restrict F fun r => decide (r.id ∈ tasks.flatMap (fun t => ruleSupport t.2))).val.rules ⊆
        D.val.rules := by
  constructor
  · intro all r h
    obtain ⟨full,used⟩ := List.mem_filter.mp h
    obtain ⟨t,m,mem⟩ := List.mem_flatMap.mp (of_decide_eq_true used)
    exact (least inc (yes t m)).mp (all t m) (needed_iff.mpr ⟨full,mem⟩)
  · intro fits t m
    apply (least inc (yes t m)).mpr
    intro r belongs
    obtain ⟨full,used⟩ := needed_iff.mp belongs
    exact fits (List.mem_filter.mpr ⟨full,decide_eq_true (List.mem_flatMap.mpr ⟨_,m,used⟩)⟩)

#print axioms least
#print axioms needed_replays
#print axioms batch

end Restriction

end Assembly

end Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions
