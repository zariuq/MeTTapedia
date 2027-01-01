module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.RewriteSchemas
public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Firings
public import Mettapedia.GSLT.Compilation.Hosting.Measures

/-!
# Evaluation contexts on the addressed step, by the language's own rules

A language is a presentation whose root rewrites are premise-free first-order rules, with an evaluation
declaration: value constructors, and for each constructor its strict positions in evaluation order. Its step
contracts a ready redex (strict arguments hold values) under the declaration's evaluation contexts.

The addressed program has one clause per live rewrite (`clauses`): the two sides as trees whose variables are
unknowns, value-sorted at the strict positions of the left side's head, replaced in place. The policy is the
declaration's licence. The frame is that of sorted substitutions.

* `fired_sound`, `fired_complete`: **a firing of the clauses at a permitted part is a source step, and
  conversely**, on a state that holds encoded terms: the firing writes at the address of a ready redex, every
  other occurrence is untouched, and its result reads, at every solution of its knowledge, as the terms with that
  one term stepped.
* `settled_iff`: **the settled step is the source step.** A firing followed by reading the result at its
  knowledge takes a state that holds terms to a state that holds the terms with one of them stepped, exactly for
  the source steps.
* `hosting`, `hosting_strict`: a strict weak correspondence from the source system to the settled step.
* `settled_write`, `settled_present`, `no_residue`: the write is at the redex's address and nothing else changes;
  the present occurrences are the same; no proper part of a hosting state hosts.

The successor of a raw firing holds opened unknowns bound by its knowledge, and a path is selected in the presented
syntax; settling is therefore part of the hosted step. The controls give a two-step run that the raw firing
relation cannot follow.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec Root SourceStep)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
open Mettapedia.GSLT.Compilation.PositionedEvaluation (reaction)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (compile_origins exists_schema)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax
open RuleSyntax.Representation.Hosting (WeakCorrespondence)
open RuleSyntax.Metagraph (Path Edit replace_exact)
open RuleSyntax.Metagraph.RulePositions (Policy probe ContextStep context_exact)
open RuleSyntax.Metagraph.RuleDomains

variable {O : Type}

/-! ## The addressed program -/

/-- The clause of a rewrite: its two sides as schemas, replaced in place. -/
def clause (d : Declaration TermView.ofPattern) (rule : RewriteRule) : Clause Unit :=
  inPlace (schema (sortOf d rule.left) rule.left) (schema (sortOf d rule.left) rule.right)

/-- **The addressed program of a language under a declaration**: one clause per live rewrite. -/
def clauses (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source) : Rules Unit where
  clauses := {c | ∃ rule ∈ lang.rewrites, live d rule.left = true ∧ c = clause d rule}

/-- **One addressed firing** of the language's clauses at the parts the declaration's licence permits, with every
write authorized. -/
def Fired [DecidableEq O] (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source)
    (s t : State (@Values Unit) O) : Prop :=
  Fires (E := extensions d) (.parts (licence d) (clauses d lang)) (frame d) s t (fun _ => true)

theorem clause_shape (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source) :
    ∀ c ∈ (clauses d lang).clauses, ∃ L R, c = inPlace L R := by
  rintro c ⟨rule, _, _, rfl⟩
  exact ⟨_, _, rfl⟩

theorem inPlace_injective {L R L' R' : Tree} (same : inPlace L R = inPlace L' R') : L = L' ∧ R = R' := by
  unfold inPlace at same
  cases same
  exact ⟨rfl, rfl⟩

/-- **One clause per live rewrite**: the clauses are those of the list of the live rewrites. -/
theorem clauses_eq (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source) :
    (clauses d lang).clauses = {c | c ∈ (lang.rewrites.filter fun rule => live d rule.left).map (clause d)} := by
  ext c
  constructor
  · rintro ⟨rule, member, alive, rfl⟩
    exact List.mem_map.mpr ⟨rule, List.mem_filter.mpr ⟨member, alive⟩, rfl⟩
  · intro inList
    obtain ⟨rule, inFilter, rfl⟩ := List.mem_map.mp inList
    obtain ⟨member, alive⟩ := List.mem_filter.mp inFilter
    exact ⟨rule, member, alive, rfl⟩

/-- **The clause count**: at most one clause per rewrite. -/
theorem clauses_count (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source) :
    ((lang.rewrites.filter fun rule => live d rule.left).map (clause d)).length ≤ lang.rewrites.length := by
  rw [List.length_map]
  exact List.length_filter_le _ _

/-! ## States that hold terms -/

/-- **A state holds terms**: it has no knowledge, and each present occurrence is labelled by the encoding of its
term. -/
def Holds (s : State (@Values Unit) O) (present : Finset O) (terms : O → Pattern) : Prop :=
  s.knowledge = [] ∧ s.present = present ∧ ∀ o ∈ present, s.label o = tree (terms o)

/-- The state whose occurrences are labelled by the encodings of terms. -/
def hold (present : Finset O) (terms : O → Pattern) : State (@Values Unit) O :=
  ⟨(), [], present, fun o => tree (terms o)⟩

theorem holds_hold (present : Finset O) (terms : O → Pattern) : Holds (hold present terms) present terms :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Holds.congr {s : State (@Values Unit) O} {present : Finset O} {terms terms' : O → Pattern}
    (holds : Holds s present terms) (same : ∀ o ∈ present, terms o = terms' o) : Holds s present terms' :=
  ⟨holds.1, holds.2.1, fun o member => (holds.2.2 o member).trans (congrArg tree (same o member))⟩

/-- A state holds at most one term at one occurrence. -/
theorem Holds.unique {s : State (@Values Unit) O} {o₀ : O} {a b : Pattern} (one : Holds s {o₀} (fun _ => a))
    (two : Holds s {o₀} (fun _ => b)) : a = b :=
  tree_injective ((one.2.2 o₀ (Finset.mem_singleton_self o₀)).symm.trans
    (two.2.2 o₀ (Finset.mem_singleton_self o₀)))

/-- **A state reads as terms**: its knowledge has a solution, and every solution reads each present label as the
encoding of the occurrence's term. -/
def Reads (d : Declaration TermView.ofPattern) (t : State (@Values Unit) O) (present : Finset O)
    (terms : O → Pattern) : Prop :=
  t.present = present ∧ (frame d).Solvable (a := ()) t.knowledge ∧
    ∀ τ : Sub d, (frame d).Models (a := ()) (b := ()) τ t.knowledge →
      ∀ o ∈ present, instantiate τ.1 (t.label o) = tree (terms o)

theorem Reads.congr {d : Declaration TermView.ofPattern} {t : State (@Values Unit) O} {present : Finset O}
    {terms terms' : O → Pattern} (reads : Reads d t present terms) (same : ∀ o ∈ present, terms o = terms' o) :
    Reads d t present terms' :=
  ⟨reads.1, reads.2.1, fun τ models o member =>
    (reads.2.2 τ models o member).trans (congrArg tree (same o member))⟩

/-- A state reads as at most one term at one occurrence. -/
theorem Reads.unique {d : Declaration TermView.ofPattern} {t : State (@Values Unit) O} {o₀ : O} {a b : Pattern}
    (one : Reads d t {o₀} (fun _ => a)) (two : Reads d t {o₀} (fun _ => b)) : a = b := by
  obtain ⟨_, τ, models⟩ := one.2.1
  exact tree_injective ((one.2.2 τ models o₀ (Finset.mem_singleton_self o₀)).symm.trans
    (two.2.2 τ models o₀ (Finset.mem_singleton_self o₀)))

/-- A state that holds terms reads as them. -/
theorem Holds.reads (d : Declaration TermView.ofPattern) {s : State (@Values Unit) O} {present : Finset O}
    {terms : O → Pattern} (holds : Holds s present terms) : Reads d s present terms := by
  obtain ⟨noKnowledge, presentIs, labelled⟩ := holds
  refine ⟨presentIs, ⟨(), (frame d).id (), fun e member => ?_⟩, fun τ _ o member => ?_⟩
  · rw [noKnowledge] at member
    cases member
  · rw [labelled o member, instantiate_tree]

/-! ## Edits -/

theorem edit_unique {t : Tree} {p : Path} {u v v' : Tree} (one : Edit t p u v) (two : Edit t p u v') : v = v' :=
  Option.some.inj (((replace_exact t p u v).mpr one).symm.trans ((replace_exact t p u v').mpr two))

theorem edit_other {t : Tree} {p : Path} {u v : Tree} (edit : Edit t p u v) (u' : Tree) : ∃ v', Edit t p u' v' := by
  induction edit with
  | root t u => exact ⟨u', .root _ _⟩
  | child get _ ih =>
      obtain ⟨v', inner⟩ := ih
      exact ⟨_, .child get inner⟩

/-! ## The successor of a firing reads as the stepped terms -/

/-- The successor of an in-place firing on a state that holds terms reads as the terms with the fired occurrence's
term edited at the path by the contractum, when the match determines the contractum. -/
theorem reads_after [DecidableEq O] {d : Declaration TermView.ofPattern} {s : State (@Values Unit) O} {present : Finset O}
    {terms : O → Pattern} (holds : Holds s present terms) {o : O} {L R : Tree} {θ σ₀ : Sub d} {p : Path}
    {r a' : Pattern} {v : Tree}
    (determined : ∀ σ σ' : Bool → List Tree → Tree, instantiate σ L = instantiate σ' L →
      instantiate σ R = instantiate σ' R)
    (met : instantiate σ₀.1 (instantiate θ.1 L) = tree r)
    (edit : Edit (tree (terms o)) p (instantiate θ.1 R) v)
    (result : Edit (tree (terms o)) p (instantiate σ₀.1 (instantiate θ.1 R)) (tree a')) :
    Reads d (after (frame d) s θ L o (tree r) v) present (Function.update terms o a') := by
  obtain ⟨noKnowledge, presentIs, labelled⟩ := holds
  have solves : ∀ τ : Sub d,
      (frame d).Models (a := ()) (b := ()) τ (after (frame d) s θ L o (tree r) v).knowledge ↔
        instantiate τ.1 (instantiate θ.1 L) = tree r := by
    intro τ
    constructor
    · intro models
      have solved : instantiate τ.1 (instantiate θ.1 L) = instantiate τ.1 (tree r) :=
        models (instantiate θ.1 L, tree r) (List.mem_append_right _ (List.mem_singleton_self _))
      rwa [instantiate_tree] at solved
    · intro solved e member
      have member' : e ∈ s.knowledge ++ [(instantiate θ.1 L, tree r)] := member
      rw [noKnowledge] at member'
      obtain rfl : e = (instantiate θ.1 L, tree r) := by simpa using member'
      show instantiate τ.1 (instantiate θ.1 L) = instantiate τ.1 (tree r)
      rw [instantiate_tree]
      exact solved
  refine ⟨presentIs, ⟨(), σ₀, (solves σ₀).mpr met⟩, fun τ models o' inPresent => ?_⟩
  have metτ := (solves τ).mp models
  have same : instantiate τ.1 (instantiate θ.1 R) = instantiate σ₀.1 (instantiate θ.1 R) := by
    have composed := determined (fun b n => instantiate τ.1 (θ.1 b n)) (fun b n => instantiate σ₀.1 (θ.1 b n))
      (by rw [instantiate_comp, instantiate_comp, metτ, met])
    rwa [instantiate_comp, instantiate_comp] at composed
  by_cases at' : o' = o
  · rw [at']
    show instantiate τ.1 (Function.update s.label o v o) = tree (Function.update terms o a' o)
    rw [Function.update_self, Function.update_self]
    have moved := edit_instantiate τ.1 edit (terms o) rfl
    rw [same] at moved
    exact edit_unique moved result
  · show instantiate τ.1 (Function.update s.label o v o') = tree (Function.update terms o a' o')
    rw [Function.update_of_ne at', Function.update_of_ne at', labelled o' inPresent, instantiate_tree]

/-! ## A firing is a source step, and conversely -/

/-- **Soundness: every firing of the clauses from a state that holds terms is a source step.** The fired
occurrence `o` is present; the firing writes at a path `p` that the licence permits, where the term has a ready
redex whose root contraction, in context, is the source step `terms o ⟶ a'`; the successor reads as the terms
with that term stepped; the label of `o` is an edit at `p`, and every other label is unchanged. -/
theorem fired_sound [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang)
    {s t : State (@Values Unit) O} {present : Finset O} {terms : O → Pattern} (holds : Holds s present terms)
    (fired : Fired spec.declaration lang s t) :
    ∃ o ∈ present, ∃ (p : Path) (a' : Pattern),
      ContextStep (licence spec.declaration) (reaction spec.declaration (Root env lang spec)) (tree (terms o)) p
        (tree a') ∧
      SourceStep env lang spec (terms o) a' ∧ Reads spec.declaration t present (Function.update terms o a') ∧
      (∃ v, Edit (tree (terms o)) p v (t.label o)) ∧ ∀ o', o' ≠ o → t.label o' = s.label o' := by
  obtain ⟨L, R, θ, o, p, a, v, member, inPresent, found, -, solvable, edit, -, rfl⟩ :=
    fires_inPlace (frame spec.declaration) (clause_shape _ _) fired
  obtain ⟨rule, ruleMember, alive, same⟩ := member
  obtain ⟨rfl, rfl⟩ := inPlace_injective same
  have inPresent' : o ∈ present := holds.2.1 ▸ inPresent
  rw [holds.2.2 o inPresent'] at found edit
  obtain ⟨r, rfl⟩ := probe_tree _ p _ a found
  obtain ⟨compiledSchemas, compiled⟩ := ok.compiled
  obtain ⟨_, _, origin⟩ := exists_schema (compile_origins compiled) ruleMember
  obtain ⟨b, σ₀, models⟩ := solvable
  have solved : instantiate σ₀.1 (instantiate θ.1 (schema (sortOf spec.declaration rule.left) rule.left)) =
      instantiate σ₀.1 (tree r) :=
    models (_, tree r) (List.mem_append_right _ (List.mem_singleton_self _))
  rw [instantiate_tree] at solved
  have contracts : Contracts spec.declaration lang (tree r)
      (instantiate σ₀.1 (instantiate θ.1 (schema (sortOf spec.declaration rule.left) rule.right))) := by
    refine ⟨rule, ruleMember, alive,
      ⟨fun b n => instantiate σ₀.1 (θ.1 b n), fun n => valueLike_instantiate σ₀.2 (θ.2 n)⟩, ?_, ?_⟩
    · show instantiate (fun b n => instantiate σ₀.1 (θ.1 b n)) _ = _
      rw [instantiate_comp]
      exact solved
    · show instantiate (fun b n => instantiate σ₀.1 (θ.1 b n)) _ = _
      rw [instantiate_comp]
  obtain ⟨r', u, sameRedex, madeIs, ready, rooted⟩ := (contracts_iff env spec ok r _).mp contracts
  obtain rfl := tree_injective sameRedex
  have moved : Edit (tree (terms o)) p
      (instantiate σ₀.1 (instantiate θ.1 (schema (sortOf spec.declaration rule.left) rule.right)))
      (instantiate σ₀.1 v) := edit_instantiate σ₀.1 edit (terms o) rfl
  have located : ContextStep (licence spec.declaration) (reaction spec.declaration (Root env lang spec))
      (tree (terms o)) p (instantiate σ₀.1 v) :=
    (context_exact ..).mpr ⟨tree r, tree u, found, ⟨r, u, rfl, rfl, ready, rooted⟩, madeIs ▸ moved⟩
  obtain ⟨a', lowered, encoded⟩ := lowered_of_context spec.declaration (Root env lang spec) located (terms o) rfl
  rw [← encoded] at located moved
  refine ⟨o, inPresent', p, a', located, lowered, ?_,
    ⟨instantiate θ.1 (schema (sortOf spec.declaration rule.left) rule.right), ?_⟩, fun o' other => ?_⟩
  · exact reads_after holds
      (fun σ σ' matched => schema_determined origin (sortOf spec.declaration rule.left) σ σ' matched) solved edit moved
  · show Edit (tree (terms o)) p _ (Function.update s.label o v o)
    rw [Function.update_self]
    exact edit
  · show Function.update s.label o v o' = s.label o'
    exact Function.update_of_ne other _ _

/-- **The identity opening is generic at a state that holds terms**, for every policy and every rule: encoded
terms contain no unknown. -/
theorem generic_hold [DecidableEq O] (d : Declaration TermView.ofPattern) (m : Policy)
    {s : State (@Values Unit) O} {present : Finset O} {terms : O → Pattern} (holds : Holds s present terms)
    (L R : Tree) : Generic (frame d) m s ((frame d).id ()) L R := by
  obtain ⟨noKnowledge, presentIs, labelled⟩ := holds
  intro g h
  refine ⟨h, fun t mentioned => ?_, ?_, ?_⟩
  · rcases mentioned with inFst | inSnd | ⟨slot, slotPresent, rfl⟩
    · have inFst' : t ∈ List.map Prod.fst s.knowledge := inFst
      rw [noKnowledge] at inFst'
      cases inFst'
    · have inSnd' : t ∈ List.map Prod.snd s.knowledge := inSnd
      rw [noKnowledge] at inSnd'
      cases inSnd'
    · cases slot with
      | output address => exact absurd slotPresent (output_not_present _ s address)
      | site address =>
        obtain ⟨o', p'⟩ := address
        obtain ⟨present', readable⟩ := (site_iff _ s o' p').mp slotPresent
        obtain ⟨part, partIs⟩ := Option.isSome_iff_exists.mp readable
        have labelIs : (expose m s).label (Slot.site (o', p')) = part := by
          show (probe m (s.label o') p').getD (.leaf []) = part
          rw [partIs]
          rfl
        rw [labelled o' (presentIs ▸ present')] at partIs
        obtain ⟨r'', rfl⟩ := probe_tree _ p' _ part partIs
        show instantiate h.1 _ = instantiate g.1 _
        rw [labelIs, instantiate_tree, instantiate_tree]
  · show instantiate h.1 (instantiate unknown _) = instantiate h.1 _
    rw [instantiate_id]
  · show instantiate h.1 (instantiate unknown _) = instantiate h.1 _
    rw [instantiate_id]

/-- **A contraction of a ready redex at a part that a policy permits is a firing of the clauses under that
policy**, for every policy; its successor reads as the terms with that term stepped. -/
theorem fires_of_context [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang)
    (m : Policy) {s : State (@Values Unit) O} {present : Finset O} {terms : O → Pattern}
    (holds : Holds s present terms) {o : O} (inPresent : o ∈ present) {p : Path} {a' : Pattern}
    (located : ContextStep m (reaction spec.declaration (Root env lang spec)) (tree (terms o)) p (tree a')) :
    ∃ t, Fires (E := extensions spec.declaration) (.parts m (clauses spec.declaration lang))
        (frame spec.declaration) s t (fun _ => true) ∧
      Reads spec.declaration t present (Function.update terms o a') := by
  obtain ⟨a, b, found, ⟨r, u, rfl, rfl, ready, rooted⟩, edit⟩ := (context_exact ..).mp located
  obtain ⟨rule, ruleMember, alive, σ, metL, metR⟩ :=
    (contracts_iff env spec ok r (tree u)).mpr ⟨r, u, rfl, rfl, ready, rooted⟩
  obtain ⟨compiledSchemas, compiled⟩ := ok.compiled
  obtain ⟨_, _, origin⟩ := exists_schema (compile_origins compiled) ruleMember
  have generic := generic_hold spec.declaration m holds (schema (sortOf spec.declaration rule.left) rule.left)
    (schema (sortOf spec.declaration rule.left) rule.right)
  obtain ⟨noKnowledge, presentIs, labelled⟩ := holds
  obtain ⟨v, opened⟩ := edit_other edit
    (instantiate unknown (schema (sortOf spec.declaration rule.left) rule.right))
  have solvable : (frame spec.declaration).Solvable (a := ()) (s.knowledge ++
      [((frame spec.declaration).act (a := ()) (b := ()) ((frame spec.declaration).id ())
        (schema (sortOf spec.declaration rule.left) rule.left), tree r)]) := by
    refine ⟨(), σ, fun e member => ?_⟩
    rw [noKnowledge] at member
    obtain rfl : e = (instantiate unknown (schema (sortOf spec.declaration rule.left) rule.left), tree r) := by
      simpa using member
    show instantiate σ.1 (instantiate unknown _) = instantiate σ.1 (tree r)
    rw [instantiate_id, instantiate_tree]
    exact metL
  have fires := inPlace_fires (frame spec.declaration) (m := m)
    (rs := clauses spec.declaration lang) (can := fun _ => true) (o := o) (p := p) (v := v)
    ⟨rule, ruleMember, alive, rfl⟩ (presentIs ▸ inPresent)
    (by rw [labelled o inPresent]; exact found) generic solvable
    (by rw [labelled o inPresent]; exact opened) rfl
  refine ⟨_, fires, reads_after (σ₀ := σ) ⟨noKnowledge, presentIs, labelled⟩
    (fun σ σ' matched => schema_determined origin (sortOf spec.declaration rule.left) σ σ' matched) ?_ opened ?_⟩
  · show instantiate σ.1 (instantiate unknown _) = tree r
    rw [instantiate_id]
    exact metL
  · show Edit (tree (terms o)) p (instantiate σ.1 (instantiate unknown _)) (tree a')
    rw [instantiate_id, metR]
    exact edit

/-- **Completeness: every source step of a present term is a firing of the clauses**, whose successor reads as the
terms with that term stepped. -/
theorem fired_complete [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang)
    {s : State (@Values Unit) O} {present : Finset O} {terms : O → Pattern} (holds : Holds s present terms)
    {o : O} (inPresent : o ∈ present) {a' : Pattern} (step : SourceStep env lang spec (terms o) a') :
    ∃ t, Fired spec.declaration lang s t ∧ Reads spec.declaration t present (Function.update terms o a') := by
  obtain ⟨p, located⟩ := context_of_lowered spec.declaration (Root env lang spec) step
  exact fires_of_context env spec ok (licence spec.declaration) holds inPresent located

/-- **A firing exists exactly for the source steps**: from a state that holds a term at one occurrence, a firing
whose successor reads as `b` exists exactly when the source steps to `b`. -/
theorem fired_iff_step [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang)
    {s : State (@Values Unit) O} {o₀ : O} {a : Pattern} (holds : Holds s {o₀} (fun _ => a)) (b : Pattern) :
    (∃ t, Fired spec.declaration lang s t ∧ Reads spec.declaration t {o₀} (fun _ => b)) ↔
      SourceStep env lang spec a b := by
  constructor
  · rintro ⟨t, fired, reads⟩
    obtain ⟨o, inPresent, p, a', -, step, reads', -⟩ := fired_sound env spec ok holds fired
    have same : a' = b := Reads.unique (reads'.congr fun o' member => by
      rw [Finset.mem_singleton.mp member, Finset.mem_singleton.mp inPresent, Function.update_self]) reads
    exact same ▸ step
  · intro step
    obtain ⟨t, fired, reads⟩ := fired_complete env spec ok holds (Finset.mem_singleton_self o₀) step
    exact ⟨t, fired, reads.congr fun o' member => by
      rw [Finset.mem_singleton.mp member, Function.update_self]⟩

/-- **The part a firing contracts**, at every state: a part of a present occurrence that the licence permits and
that, read at a solution of the knowledge, is an instance of the left side of a live clause under a sorted
substitution. -/
theorem fired_part [DecidableEq O] {d : Declaration TermView.ofPattern} {lang : LanguageDef.Source}
    {s t : State (@Values Unit) O} (fired : Fired d lang s t) :
    ∃ o ∈ s.present, ∃ (p : Path) (a : Tree), probe (licence d) (s.label o) p = some a ∧
      ∃ σ : Sub d, (frame d).Models (a := ()) (b := ()) σ s.knowledge ∧
        ∃ b, Contracts d lang (instantiate σ.1 a) b := by
  obtain ⟨L, R, θ, o, p, a, v, member, inPresent, found, -, solvable, -, -, -⟩ :=
    fires_inPlace (frame d) (clause_shape _ _) fired
  obtain ⟨rule, ruleMember, alive, same⟩ := member
  obtain ⟨rfl, rfl⟩ := inPlace_injective same
  obtain ⟨b, σ₀, models⟩ := solvable
  have solved : instantiate σ₀.1 (instantiate θ.1 (schema (sortOf d rule.left) rule.left)) = instantiate σ₀.1 a :=
    models (_, a) (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨o, inPresent, p, a, found, σ₀, fun e inKnowledge => models e (List.mem_append_left _ inKnowledge), _,
    rule, ruleMember, alive,
    ⟨fun b n => instantiate σ₀.1 (θ.1 b n), fun n => valueLike_instantiate σ₀.2 (θ.2 n)⟩, ?_, rfl⟩
  show instantiate (fun b n => instantiate σ₀.1 (θ.1 b n)) _ = _
  rw [instantiate_comp]
  exact solved

/-! ## The settled step -/

/-- **Settling**: the state read at the solutions of its knowledge, with the knowledge discharged. The knowledge
has a solution, and every solution reads each present label as the settled label. -/
def Settles (d : Declaration TermView.ofPattern) (t s' : State (@Values Unit) O) : Prop :=
  s'.knowledge = [] ∧ s'.present = t.present ∧ (frame d).Solvable (a := ()) t.knowledge ∧
    ∀ τ : Sub d, (frame d).Models (a := ()) (b := ()) τ t.knowledge →
      ∀ o ∈ t.present, instantiate τ.1 (t.label o) = s'.label o

/-- **The settled step**: one addressed firing of the language's clauses, then settling. -/
def SettledStep [DecidableEq O] (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source)
    (s s' : State (@Values Unit) O) : Prop :=
  ∃ t, Fired d lang s t ∧ Settles d t s'

/-- A state that reads as terms settles to exactly the states that hold them. -/
theorem settles_iff_holds {d : Declaration TermView.ofPattern} {t s' : State (@Values Unit) O}
    {present : Finset O} {terms : O → Pattern} (reads : Reads d t present terms) :
    Settles d t s' ↔ Holds s' present terms := by
  obtain ⟨presentIs, solvable, readAt⟩ := reads
  constructor
  · rintro ⟨noKnowledge, samePresent, -, settled⟩
    obtain ⟨b, τ, models⟩ := solvable
    refine ⟨noKnowledge, samePresent.trans presentIs, fun o member => ?_⟩
    rw [← settled τ models o (presentIs ▸ member)]
    exact readAt τ models o member
  · rintro ⟨noKnowledge, samePresent, labelled⟩
    refine ⟨noKnowledge, samePresent.trans presentIs.symm, solvable, fun τ models o member => ?_⟩
    rw [labelled o (presentIs ▸ member)]
    exact readAt τ models o (presentIs ▸ member)

/-- **The settled step is the source step**, with its address: on a state that holds terms, a settled step lands
exactly on the states that hold the terms with one present term stepped by the source. -/
theorem settled_iff [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang)
    {s s' : State (@Values Unit) O} {present : Finset O} {terms : O → Pattern} (holds : Holds s present terms) :
    SettledStep spec.declaration lang s s' ↔
      ∃ o ∈ present, ∃ a' : Pattern,
        SourceStep env lang spec (terms o) a' ∧ Holds s' present (Function.update terms o a') := by
  constructor
  · rintro ⟨t, fired, settles⟩
    obtain ⟨o, inPresent, p, a', -, step, reads, -⟩ := fired_sound env spec ok holds fired
    exact ⟨o, inPresent, a', step, (settles_iff_holds reads).mp settles⟩
  · rintro ⟨o, inPresent, a', step, holds'⟩
    obtain ⟨t, fired, reads⟩ := fired_complete env spec ok holds inPresent step
    exact ⟨t, fired, (settles_iff_holds reads).mpr holds'⟩

/-- **Every source step is a settled step**: from a state that holds terms, to the state that holds the stepped
terms. -/
theorem settled_of_step [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang)
    {present : Finset O} {terms : O → Pattern} {o : O} (inPresent : o ∈ present) {a' : Pattern}
    (step : SourceStep env lang spec (terms o) a') :
    SettledStep spec.declaration lang (hold present terms) (hold present (Function.update terms o a')) :=
  (settled_iff env spec ok (holds_hold present terms)).mpr ⟨o, inPresent, a', step, holds_hold _ _⟩

/-- **At one occurrence**: a settled step from a state that holds a term lands exactly on the states that hold
its source successors. -/
theorem settled_single_iff [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec)
    (ok : Admitted lang) {o₀ : O} {a : Pattern} {s s' : State (@Values Unit) O}
    (holds : Holds s {o₀} (fun _ => a)) :
    SettledStep spec.declaration lang s s' ↔
      ∃ b : Pattern, SourceStep env lang spec a b ∧ Holds s' {o₀} (fun _ => b) := by
  rw [settled_iff env spec ok holds]
  constructor
  · rintro ⟨o, inPresent, a', step, holds'⟩
    exact ⟨a', step, holds'.congr fun o' member => by
      rw [Finset.mem_singleton.mp member, Finset.mem_singleton.mp inPresent, Function.update_self]⟩
  · rintro ⟨b, step, holds'⟩
    exact ⟨o₀, Finset.mem_singleton_self o₀, b, step, holds'.congr fun o' member => by
      rw [Finset.mem_singleton.mp member, Function.update_self]⟩

/-! ## Measures -/

/-- **The write is at the redex's address, and nothing else changes.** A settled step from a state that holds
terms edits one present occurrence at a path the licence permits, where the term has a ready redex, by the
encoding of its root contractum; every other present label and the set of present occurrences are unchanged. -/
theorem settled_write [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang)
    {s s' : State (@Values Unit) O} {present : Finset O} {terms : O → Pattern} (holds : Holds s present terms)
    (stepped : SettledStep spec.declaration lang s s') :
    ∃ o ∈ present, ∃ (p : Path) (r u : Pattern),
      probe (licence spec.declaration) (tree (terms o)) p = some (tree r) ∧ spec.declaration.Ready r ∧
      Root env lang spec r u ∧ Edit (tree (terms o)) p (tree u) (s'.label o) ∧
      (∀ o' ∈ present, o' ≠ o → s'.label o' = tree (terms o')) ∧ s'.present = present := by
  obtain ⟨t, fired, settles⟩ := stepped
  obtain ⟨o, inPresent, p, a', located, -, reads, -⟩ := fired_sound env spec ok holds fired
  obtain ⟨-, samePresent, labelled⟩ := (settles_iff_holds reads).mp settles
  obtain ⟨a, b, found, ⟨r, u, rfl, rfl, ready, rooted⟩, edit⟩ := (context_exact ..).mp located
  refine ⟨o, inPresent, p, r, u, found, ready, rooted, ?_, fun o' member other => ?_, samePresent⟩
  · rw [labelled o inPresent, Function.update_self]
    exact edit
  · rw [labelled o' member, Function.update_of_ne other]

/-- **A firing makes no occurrence and removes none.** -/
theorem fired_present [DecidableEq O] {d : Declaration TermView.ofPattern} {lang : LanguageDef.Source} {s t : State (@Values Unit) O}
    (fired : Fired d lang s t) : t.present = s.present := by
  obtain ⟨L, R, θ, o, p, a, v, -, -, -, -, -, -, -, rfl⟩ := fires_inPlace (frame d) (clause_shape _ _) fired
  rfl

/-- **No helper occurrences**: a settled step keeps the set of present occurrences, from every state. -/
theorem settled_present [DecidableEq O] {d : Declaration TermView.ofPattern} {lang : LanguageDef.Source} {s s' : State (@Values Unit) O}
    (stepped : SettledStep d lang s s') : s'.present = s.present := by
  obtain ⟨t, fired, settles⟩ := stepped
  exact settles.2.1.trans (fired_present fired)

/-! ## The hosting -/

/-- **The hosting of a language with an evaluation declaration on the addressed step, by its own rules.** A term is
hosted by the states that hold it at the one occurrence `o₀`. -/
def hosting [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang) (o₀ : O) :
    WeakCorrespondence (equalityGSLT Pattern (SourceStep env lang spec))
      (equalityGSLT (State (@Values Unit) O) (SettledStep spec.declaration lang)) :=
  strictOfMatchingSteps (fun a s => Holds s {o₀} (fun _ => a))
    (by
      rintro a b t ⟨-, -, labelA⟩ ⟨-, -, labelB⟩
      exact tree_injective ((labelA o₀ (Finset.mem_singleton_self o₀)).symm.trans
        (labelB o₀ (Finset.mem_singleton_self o₀))))
    (by
      intro a t t' related stepped
      exact (settled_single_iff env spec ok related).mp stepped)
    (by
      intro a b t related step
      exact ⟨hold {o₀} (fun _ => b),
        (settled_single_iff env spec ok related).mpr ⟨b, step, holds_hold _ _⟩, holds_hold _ _⟩)

/-- **The hosting is strict**: one settled step, hence one firing, for one source step. -/
theorem hosting_strict [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang) (o₀ : O) :
    Strict (hosting env spec ok o₀) := fun _ _ _ => rfl

/-- **State structure**: a term is hosted by the states that hold it at the one occurrence. -/
theorem hosting_related_iff [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang) (o₀ : O)
    {a : Pattern} {s : State (@Values Unit) O} :
    (hosting env spec ok o₀).related a s ↔
      s.knowledge = [] ∧ s.present = {o₀} ∧ s.label o₀ = tree a := by
  constructor
  · rintro ⟨noKnowledge, presentIs, labelled⟩
    exact ⟨noKnowledge, presentIs, labelled o₀ (Finset.mem_singleton_self o₀)⟩
  · rintro ⟨noKnowledge, presentIs, labelled⟩
    exact ⟨noKnowledge, presentIs, fun o member => by rw [Finset.mem_singleton.mp member]; exact labelled⟩

/-- **Every settled step from a hosting state is one source step**, to a state that hosts its result. -/
theorem settled_observed [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang) (o₀ : O)
    {a : Pattern} {s s' : State (@Values Unit) O} (related : (hosting env spec ok o₀).related a s)
    (stepped : SettledStep spec.declaration lang s s') :
    ∃ b, SourceStep env lang spec a b ∧ (hosting env spec ok o₀).related b s' := by
  obtain ⟨b, step, related', -⟩ := (hosting_strict env spec ok o₀).observed related stepped
  exact ⟨b, step, related'⟩

/-- **Every source step is one settled step** from every hosting state: one firing per source step. -/
theorem step_settled [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang) (o₀ : O)
    {a b : Pattern} {s : State (@Values Unit) O} (related : (hosting env spec ok o₀).related a s)
    (stepped : SourceStep env lang spec a b) :
    ∃ s', SettledStep spec.declaration lang s s' ∧ (hosting env spec ok o₀).related b s' := by
  obtain ⟨s', step, related', -⟩ := (hosting_strict env spec ok o₀).forward_one related stepped
  exact ⟨s', step, related'⟩

/-- **No residue**: no state with fewer present occurrences than a hosting state hosts the term. -/
theorem no_residue [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang) (o₀ : O)
    {a : Pattern} {s : State (@Values Unit) O} (related : (hosting env spec ok o₀).related a s) :
    ¬ HoldsResidue (hosting env spec ok o₀).related
      (fun x y : State (@Values Unit) O => x.present ⊂ y.present) a s := by
  rintro ⟨part, smaller, hosts⟩
  have partIs : part.present = {o₀} := hosts.2.1
  have wholeIs : s.present = {o₀} := related.2.1
  have smaller' : part.present ⊂ s.present := smaller
  rw [partIs, wholeIs] at smaller'
  exact (ssubset_irrefl _) smaller'

#print axioms clauses_eq
#print axioms fired_sound
#print axioms fires_of_context
#print axioms fired_part
#print axioms fired_iff_step
#print axioms fired_complete
#print axioms settled_iff
#print axioms settled_write
#print axioms settled_present
#print axioms hosting
#print axioms hosting_strict
#print axioms no_residue

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
