module

public import Mettapedia.Logic.TierZero.QDag
public import Mettapedia.Logic.TierZero.Certification.Systems.GSLTCalculus
public import Mettapedia.Logic.TierZero.Certification.Systems.TransformKernel
public import Mettapedia.Logic.TierZero.ScopedTransform
public import Mettapedia.GSLT.LanguageDef.QDagPresentation

/-!
# Native GSLT Q-DAG proof verification, data-level read-back, and cost bounds

This module instantiates `Mettapedia.Logic.TierZero.QDag` directly over any
validated GSLT calculus (`ValidatedCalculusLanguageDef`) using the real
`InferenceChecker.RuleApplication`, `InferenceChecker.checkNode`, and
`Systems.GSLTCalculus` definitions.

* **Native Q-DAG proof authority.** `ruleWitness definition` provides an exact
  `RuleWitness` for the finitary rule relation `Rule definition`, keeping
  physical Q-DAG layout (`Access`, `Place`, `Layout.Row`) strictly separate
  from logical inference witnesses (`RuleInstance`). Over both single-sorted
  (`Store Unit Pattern`) and multi-sorted (`Store SortKey Pattern`) banks,
  `Authority.evaluate`, `Layout.run` (with `TAKE` / `KEEP` / `BORROW` slot
  reuse), `DerivationGraph.replay`, and `CheckedProofSlice` last-use compaction
  (`checked_slice_iff`) have exact authority for
  `(GSLTCalculus.signature definition).Provable` (`yields_iff`, `derives_iff`,
  `graph_iff`, `compact_iff`, `sorted_yields_iff`, `same_graph`).
* **Constructive data-level read-back.** Every accepted Q-DAG proof tree
  (`readBackEvaluate`) and every accepted shared `Layout.Row` execution
  (`runCertifiedRows`, `readBackRows`, `readBackEmptyRows`) reads back directly
  into a Type-valued `InferenceChecker.Derivation definition claim` and into
  the initial algebra of `GSLTCalculus.signature definition`, recovering any
  encoded derivation node for node (`readBackEvaluate_encodeDerivation`,
  `readBackEmptyRows_encodeDerivationRows`).
* **Recording-off vs recording-on equivalence.** `presentation definition`
  equips any validated GSLT calculus with its sealed LCF Transform kernel store
  (`TierZero.KStep`), proving recording-off (`ReflTransGen KStep`) vs
  recording-on (Q-DAG `Yields` / `Layout.run` + `readBack`) equivalence,
  occurrence-store realization (`Scoped.Physical.Runs`), faithful checked-graph
  compilation to last-use `Layout.Row`s preserving the exact `InferenceChecker.Derivation`,
  and the writable-obligation forgery separation (`TierZero.OpenStep`).
* **Higher-order binder-scoped recorded equality.** Over any binding signature
  and signature-level `LayoutTable` (`QDagPresentation`), `ScopedEqRule` and
  `scopedEqWitness` check explicit `hypRef`, `axiomStep`, `refl`, `symm`,
  `trans`, binder-scoped `congr`, `hypCut`, and `alpha` steps natively inside
  `Store (ScopedSort S) (HypScopedEq T)` with zero first-order flattening,
  explicitly separating local hypothesis references from object binders.
* **Parametric linear DAG verification cost and exponential-sharing separation.**
  `runWithCost` counts exact deterministic rule checks (`= m`), port reads
  (`= P`), store writes (`= m`, total store ops `= P + m`), and explicit
  witness-check work parameterized by a cost function `checkCost` (avoiding any
  unit-cost equality assumption), while `runStepsCount` is bounded by `m` even
  on refusal. Over a validated doubling calculus (`expCorpus`), a family of
  `(k + 1)`-row Q-DAG proofs executes in `k + 1` rule checks, `3 * k + 1` total
  store ops, and peak bank width `1`, while its read-back
  `InferenceChecker.Derivation` tree has exactly `2 ^ (k + 1) - 1 ≥ 2 ^ k`
  nodes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag.GSLTProofs

open Mettapedia.Logic
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.QDag
open Mettapedia.Logic.TierZero.Certification
open Mettapedia.Logic.TierZero.Certification.Systems
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern LanguageDef.Source RuleSchema)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceExtension
open Mettapedia.GSLT.LanguageDef.InferenceChecker

/-! ## Section 1: Native GSLT Q-DAG proof authority -/

section Authority

/-- Finitary inference relation of a validated GSLT calculus: `premises ⊢ conclusion`
when some explicit `RuleInstance` applies cleanly under `RuleApplication`. -/
def Rule (definition : ValidatedCalculusLanguageDef)
    (premises : List Pattern) (conclusion : Pattern) : Prop :=
  ∃ ruleInstance : RuleInstance,
    RuleApplication definition ruleInstance premises conclusion

/-- Exact decidable `RuleWitness` for any `ValidatedCalculusLanguageDef`, backed
directly by `InferenceChecker.checkNode` and `G1_checkNode_iff_application`.
Physical Q-DAG storage ports and bank slots never enter `W`. -/
abbrev ruleWitness (definition : ValidatedCalculusLanguageDef) :
    RuleWitness.{0, 0} (Rule definition) where
  W := RuleInstance
  isInstance ruleInstance premises conclusion :=
    checkNode definition ruleInstance premises conclusion
  sound ruleInstance premises conclusion ok :=
    ⟨ruleInstance, G1_checkNode_iff_application.mp ok⟩
  complete premises conclusion law := by
    obtain ⟨ruleInstance, app⟩ := law
    exact ⟨ruleInstance, G1_checkNode_iff_application.mpr app⟩

private theorem nonempty_derivationList_of_all
    {definition : ValidatedCalculusLanguageDef} :
    ∀ {premises : List Pattern},
      (∀ premise ∈ premises, Nonempty (InferenceChecker.Derivation definition premise)) →
      Nonempty (DerivationList definition premises)
  | [], _ => ⟨.nil⟩
  | p :: ps, h => by
      obtain ⟨hd⟩ := h p List.mem_cons_self
      obtain ⟨tl⟩ := nonempty_derivationList_of_all (fun q mq => h q (List.mem_cons_of_mem _ mq))
      exact ⟨.cons hd tl⟩

/-- Finitary rule closure agrees with Type-valued `InferenceChecker.Derivation` inhabitation. -/
theorem derives_iff_nonempty_derivation (definition : ValidatedCalculusLanguageDef)
    (claim : Pattern) :
    Derives (Rule definition) claim ↔ Nonempty (InferenceChecker.Derivation definition claim) := by
  constructor
  · intro h
    refine Derives.least (fun p => Nonempty (InferenceChecker.Derivation definition p)) ?_ h
    intro premises conclusion law children
    obtain ⟨inst, app⟩ := law
    obtain ⟨dl⟩ := nonempty_derivationList_of_all children
    exact ⟨.byRule inst app dl⟩
  · rintro ⟨d⟩
    exact Derivation.sound_of_ruleApplications (Derives (Rule definition))
      (fun inst premises conclusion app children =>
        .node premises conclusion ⟨inst, app⟩ children) d

/-- Finitary rule closure agrees with provability in `GSLTCalculus.signature`. -/
theorem derives_iff_provable (definition : ValidatedCalculusLanguageDef) (claim : Pattern) :
    Derives (Rule definition) claim ↔ (GSLTCalculus.signature definition).Provable claim :=
  (derives_iff_nonempty_derivation definition claim).trans
    (GSLTCalculus.provable_iff definition claim).symm

/-- Judgment sort key partitioning patterns by outer head and arity. -/
inductive SortKey where
  | headArity (head : String) (arity : Nat)
  | other
  deriving DecidableEq, Repr

/-- Sort assignment of a pattern by its outer constructor head and arity. -/
def sortOfPattern : Pattern → SortKey
  | .apply head args => .headArity head args.length
  | _ => .other

/-- Every provable pattern in a validated calculus has a declared `headArity` sort key. -/
theorem sortOfPattern_declared_of_provable (definition : ValidatedCalculusLanguageDef)
    {claim : Pattern} (h : (GSLTCalculus.signature definition).Provable claim) :
    ∃ head arity decl,
      sortOfPattern claim = .headArity head arity ∧
      definition.1.lookupJudgment? head arity = some decl := by
  have hshape := (GSLTCalculus.groundJudgment_of_provable definition h).1
  cases claim with
  | apply head args =>
      simp only [CalculusLanguageDef.hasJudgmentShape, Option.isSome_iff_exists] at hshape
      obtain ⟨decl, hdecl⟩ := hshape
      exact ⟨head, args.length, decl, rfl, hdecl⟩
  | bvar _ | fvar _ | lambda _ _ | multiLambda _ _ _ | subst _ _ | collection _ _ _ =>
      simp [CalculusLanguageDef.hasJudgmentShape] at hshape

/-- Single-sorted Q-DAG proof store over `Pattern`. -/
abbrev Memory := Store Unit Pattern

/-- Multi-sorted Q-DAG proof store indexed by judgment head and arity. -/
abbrev SortedMemory := Store SortKey Pattern

/-- A Q-DAG proof graph node for a validated GSLT calculus. -/
abbrev ProofNode (O : Type) := DerivationGraph.Node Pattern RuleInstance O

/-- A physical Q-DAG proof row for a validated GSLT calculus at sort index `S`. -/
abbrev ProofRow (S : Type) := Layout.Row S Pattern RuleInstance

/-- A Q-DAG component proof tree for a validated GSLT calculus at sort index `S`. -/
abbrev Component (definition : ValidatedCalculusLanguageDef) (S : Type) :=
  Authority.Proof (ruleWitness definition) S

/-- A sorted Q-DAG store yields `claim` when some component evaluates to `claim`
while preserving the surrounding store identically. -/
def YieldsAt {S : Type} [DecidableEq S] (definition : ValidatedCalculusLanguageDef)
    (m : Store S Pattern) (claim : Pattern) : Prop :=
  ∃ tree : Component definition S,
    Authority.evaluate (ruleWitness definition) m tree = some (claim, m)

/-- Single-sorted Q-DAG yield over `Store Unit Pattern`. -/
abbrev Yields (definition : ValidatedCalculusLanguageDef) (m : Memory) (claim : Pattern) : Prop :=
  YieldsAt definition m claim

/-- Multi-sorted Q-DAG yield over `Store SortKey Pattern`. -/
abbrev SortedYields (definition : ValidatedCalculusLanguageDef)
    (m : SortedMemory) (claim : Pattern) : Prop :=
  YieldsAt definition m claim

/-- Polymorphic Q-DAG authority: over any licensed store of any sort type `S`,
`YieldsAt` agrees exactly with `Derives (Rule definition)`. -/
theorem yieldsAt_derives_iff {S : Type} [DecidableEq S]
    (definition : ValidatedCalculusLanguageDef) (sort : Pattern → S)
    (m : Store S Pattern) (prior : Authority.Licensed (Rule definition) m.bank)
    (claim : Pattern) :
    YieldsAt definition m claim ↔ Derives (Rule definition) claim :=
  Authority.exact_at (ruleWitness definition) sort m prior claim

/-- Polymorphic Q-DAG authority against `GSLTCalculus.signature`. -/
theorem yieldsAt_iff {S : Type} [DecidableEq S]
    (definition : ValidatedCalculusLanguageDef) (sort : Pattern → S)
    (m : Store S Pattern) (prior : Authority.Licensed (Rule definition) m.bank)
    (claim : Pattern) :
    YieldsAt definition m claim ↔ (GSLTCalculus.signature definition).Provable claim :=
  (yieldsAt_derives_iff definition sort m prior claim).trans
    (derives_iff_provable definition claim)

/-- Single-sorted Q-DAG authority (`Store Unit Pattern`) against `GSLTCalculus.signature`. -/
theorem yields_iff (definition : ValidatedCalculusLanguageDef)
    (m : Memory) (prior : Authority.Licensed (Rule definition) m.bank)
    (claim : Pattern) :
    Yields definition m claim ↔ (GSLTCalculus.signature definition).Provable claim :=
  yieldsAt_iff definition (fun _ => ()) m prior claim

/-- Single-sorted Q-DAG authority against `Derives (Rule definition)`. -/
theorem derives_iff (definition : ValidatedCalculusLanguageDef)
    (m : Memory) (prior : Authority.Licensed (Rule definition) m.bank)
    (claim : Pattern) :
    Yields definition m claim ↔ Derives (Rule definition) claim :=
  yieldsAt_derives_iff definition (fun _ => ()) m prior claim

/-- Multi-sorted Q-DAG authority (`Store SortKey Pattern`) against `GSLTCalculus.signature`. -/
theorem sorted_yields_iff (definition : ValidatedCalculusLanguageDef)
    (m : SortedMemory) (prior : Authority.Licensed (Rule definition) m.bank)
    (claim : Pattern) :
    SortedYields definition m claim ↔ (GSLTCalculus.signature definition).Provable claim :=
  yieldsAt_iff definition sortOfPattern m prior claim

/-- Equivalence between Q-DAG evaluation and raw tree checking (`InferenceChecker.checkRaw`). -/
theorem compact_iff (definition : ValidatedCalculusLanguageDef)
    (m : Memory) (prior : Authority.Licensed (Rule definition) m.bank)
    (claim : Pattern) :
    Yields definition m claim ↔
      ∃ raw : RawProof, (GSLTCalculus.checker definition).check claim raw = true := by
  rw [yields_iff definition m prior claim]
  exact ⟨(GSLTCalculus.checker_authority definition).complete claim,
    fun ⟨raw, ok⟩ => (GSLTCalculus.checker_authority definition).sound claim raw ok⟩

/-- Equivalence between Q-DAG evaluation and shared chronological proof graph replay. -/
theorem graph_iff {O : Type} (definition : ValidatedCalculusLanguageDef) (origin : O)
    (m : Memory) (prior : Authority.Licensed (Rule definition) m.bank)
    (claim : Pattern) :
    Yields definition m claim ↔
      ∃ (nodes : List (ProofNode O)) (cache : Array Pattern) (root : Nat),
        DerivationGraph.replay (ruleWitness definition) nodes = some cache ∧
        cache[root]? = some claim :=
  (derives_iff definition m prior claim).trans
    (DerivationGraph.derives_iff_checked_graph (ruleWitness definition) origin claim)

/-- Equivalence between Q-DAG evaluation and compiled Transform hosting (`GSLTCalculus.hosting`). -/
theorem hosting_iff (definition : ValidatedCalculusLanguageDef)
    (m : Memory) (prior : Authority.Licensed (Rule definition) m.bank)
    (claim : Pattern) :
    Yields definition m claim ↔
      ∃ judgment,
        Mettapedia.GSLT.Compilation.Correctness.RawPatterns.objectJudgment? claim = some judgment ∧
        ((GSLTCalculus.compiledPresentation definition).firings
          Mettapedia.GSLT.Compilation.Correctness.IdentityPremises.label).calls.leastModel
          (Mettapedia.GSLT.Compilation.Correctness.IdentityPremises.lift judgment) () :=
  (yields_iff definition m prior claim).trans (GSLTCalculus.hosting definition claim)

/-- Saving a verified Q-DAG result into any sort bank preserves licensing. -/
theorem retainAt {S : Type} [DecidableEq S] (definition : ValidatedCalculusLanguageDef)
    {m : Store S Pattern} (prior : Authority.Licensed (Rule definition) m.bank)
    {claim : Pattern} (h : YieldsAt definition m claim) (s : S) :
    Authority.Licensed (Rule definition) (m.write (s, .save) claim).bank := by
  obtain ⟨tree, ok⟩ := h
  exact Authority.save (ruleWitness definition) prior ok s

/-- Single-sorted bank retention law. -/
theorem retain (definition : ValidatedCalculusLanguageDef)
    {m : Memory} (prior : Authority.Licensed (Rule definition) m.bank)
    {claim : Pattern} (h : Yields definition m claim) :
    Authority.Licensed (Rule definition) (m.write ((), .save) claim).bank :=
  retainAt definition prior h ()

/-- Routed `Layout.Row` execution with `TAKE`/`KEEP`/`BORROW` slot reuse preserves and
reflects the exact root outcome of the chronological proof graph. -/
theorem same_graph {S O : Type} [DecidableEq S] (definition : ValidatedCalculusLanguageDef)
    {k : Nat} {z : Store S (Fin k)}
    {nodes : List (ProofNode O)} {rows : List (ProofRow S)}
    (layout : Layout.Routes (Store.empty : Store S (Fin 0)) nodes rows z)
    {p : Port S} {i : Fin k} {rest : Store S (Fin k)}
    (root : z.read p = some (i, rest)) (claim : Pattern) :
    (∃ m u, Layout.run (ruleWitness definition) Store.empty rows = some m ∧
      m.read p = some (claim, u)) ↔
      ∃ cache, DerivationGraph.replay (ruleWitness definition) nodes = some cache ∧
        cache[i.val]? = some claim :=
  Layout.root_iff (ruleWitness definition) layout root claim

/-- Refusal of a routed `Layout.Row` stream agrees exactly with refusal of graph replay. -/
theorem refusal_iff {S O : Type} [DecidableEq S] (definition : ValidatedCalculusLanguageDef)
    {n k : Nat} {m : Store S (Fin n)} {z : Store S (Fin k)}
    {nodes : List (ProofNode O)} {rows : List (ProofRow S)}
    (layout : Layout.Routes m nodes rows z) (cache : Array Pattern) (size : cache.size = n) :
    Layout.run (ruleWitness definition) (m.map (Layout.atIndex cache size)) rows = none ↔
      DerivationGraph.replayFrom (ruleWitness definition) cache nodes = none :=
  Layout.refusal_iff (ruleWitness definition) layout cache size

/-- Checked-slice compaction into a last-use Q-DAG stream for any sort assignment `kind`:
a chronological proof graph replays to `claim` at `root` iff its least dependency-closed
slice exports and compiles to a last-use bank placement whose final `TAKE` returns `claim`
and drains the logical frontier. -/
theorem checked_slice_iff {S O : Type} [DecidableEq S]
    (definition : ValidatedCalculusLanguageDef) (kind : Nat → S)
    (src : List (ProofNode O)) (root : Nat) (claim : Pattern) :
    (∃ cache, DerivationGraph.replay (ruleWitness definition) src = some cache ∧
      cache[root]? = some claim) ↔
      ∃ (dst : List (ProofNode O)) (k : Nat)
        (p : Layout.Placement (ruleWitness definition) kind dst k),
        CheckedProofSlice.exportRoot (ruleWitness definition) src root = some (dst, k) ∧
        (∀ q, Layout.atSlot (Layout.clearAt p.bank (kind k, p.slot)) q = none) ∧
        ∃ m u, Layout.run (ruleWitness definition) Store.empty p.rows = some m ∧
          m.read (kind k, .take p.slot) = some (claim, u) := by
  refine (Layout.slice_and_place (ruleWitness definition) kind src root claim).trans ?_
  constructor
  · rintro ⟨dst, k, p, hexp, hrun⟩
    exact ⟨dst, k, p, hexp, p.drained, hrun⟩
  · rintro ⟨dst, k, p, hexp, _, hrun⟩
    exact ⟨dst, k, p, hexp, hrun⟩

/-- Generic store membership invariant helper reused across sort tagging, sealed
kernel stores, and occurrence-store Transform runs. -/
def StoreIn {S α : Type} (P : α → Prop) (m : Store S α) : Prop :=
  (∀ s a, a ∈ m.stack s → P a) ∧
  (∀ s i a, Bank.lookup (m.bank s) i = some a → P a)

theorem StoreIn.empty {S α : Type} (P : α → Prop) : StoreIn P (Store.empty : Store S α) :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h => by simp [Store.empty, Bank.lookup] at h⟩

theorem StoreIn.mono {S α : Type} {P Q : α → Prop} {m : Store S α}
    (imp : ∀ a, P a → Q a) (h : StoreIn P m) : StoreIn Q m :=
  ⟨fun s a mem => imp a (h.1 s a mem), fun s i a look => imp a (h.2 s i a look)⟩

theorem StoreIn.read {S α : Type} [DecidableEq S] {P : α → Prop} {m u : Store S α}
    {p : Port S} {a : α} (h : StoreIn P m) (hr : m.read p = some (a, u)) :
    P a ∧ StoreIn P u := by
  rcases p with ⟨s, act⟩
  cases act with
  | pop =>
      simp only [Store.read] at hr
      cases hst : m.stack s with
      | nil => simp [hst] at hr
      | cons x xs =>
          simp only [hst, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine ⟨h.1 s x (by simp [hst]), fun q y hy => ?_, h.2⟩
          by_cases hq : q = s
          · subst hq; simp only [Store.setStack, ↓reduceIte] at hy
            exact h.1 q y (by simp [hst, hy])
          · simp only [Store.setStack, hq, ↓reduceIte] at hy
            exact h.1 q y hy
  | borrow =>
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨h.1 s x (List.mem_of_head? hx), h⟩
  | keep i =>
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨h.2 s i x hx, h⟩
  | take i =>
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨h.2 s i x hx, h.1, fun q k y hy => ?_⟩
      by_cases hq : q = s
      · subst hq; simp only [Store.setBank, ↓reduceIte] at hy
        by_cases hk : i = k
        · subst hk; rw [Bank.released] at hy; cases hy
        · rw [Bank.release_other _ hk] at hy; exact h.2 q k y hy
      · simp only [Store.setBank, hq, ↓reduceIte] at hy
        exact h.2 q k y hy

theorem StoreIn.fetch {S α : Type} [DecidableEq S] {P : α → Prop} {m u : Store S α}
    {ps : List (Port S)} {xs : List α} (h : StoreIn P m) (hf : m.fetch ps = some (xs, u)) :
    (∀ x ∈ xs, P x) ∧ StoreIn P u := by
  induction ps generalizing m xs with
  | nil =>
      simp only [Store.fetch, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨fun _ mem => (by cases mem), h⟩
  | cons p ps ih =>
      simp only [Store.fetch] at hf
      cases hr : m.read p with
      | none => simp [hr] at hf
      | some pair =>
          rcases pair with ⟨x, n⟩
          simp only [hr, Bind.bind, Option.bind] at hf
          cases hf' : n.fetch ps with
          | none => simp [hf'] at hf
          | some pair' =>
              rcases pair' with ⟨ys, z⟩
              simp only [hf', Pure.pure, Option.some.injEq, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl⟩ := hf
              have ⟨hx, hn⟩ := h.read hr
              have ⟨hys, hz⟩ := ih hn hf'
              refine ⟨fun y hy => ?_, hz⟩
              rcases List.mem_cons.mp hy with rfl | hmem
              · exact hx
              · exact hys y hmem

theorem StoreIn.write {S α : Type} [DecidableEq S] {P : α → Prop} {m : Store S α}
    {out : Target S} {a : α} (h : StoreIn P m) (ha : P a) :
    StoreIn P (m.write out a) := by
  rcases out with ⟨s, place⟩
  cases place with
  | push =>
      refine ⟨fun q y hy => ?_, h.2⟩
      by_cases hq : q = s
      · subst hq; simp only [Store.write, Store.setStack, ↓reduceIte, List.mem_cons] at hy
        exact hy.elim (· ▸ ha) (h.1 q y)
      · simp only [Store.write, Store.setStack, hq, ↓reduceIte] at hy
        exact h.1 q y hy
  | save =>
      refine ⟨h.1, fun q k y hy => ?_⟩
      by_cases hq : q = s
      · subst hq; simp only [Store.write, Store.setBank, ↓reduceIte] at hy
        by_cases hfree : Bank.firstFree (m.bank q) = k
        · subst hfree; rw [Bank.saved] at hy; cases hy; exact ha
        · rw [Bank.untouched _ _ _ hfree] at hy; exact h.2 q k y hy
      · simp only [Store.write, Store.setBank, hq, ↓reduceIte] at hy
        exact h.2 q k y hy
  | discard => exact h

/-- Multi-sorted sort-key tag discipline for `Store SortKey Pattern`: every cell in
sort `k`'s stack or bank carries a pattern whose `sortOfPattern` is `k`. -/
def StoreSortTagged (m : SortedMemory) : Prop :=
  (∀ k a, a ∈ m.stack k → sortOfPattern a = k) ∧
  (∀ k i a, Bank.lookup (m.bank k) i = some a → sortOfPattern a = k)

/-- A `SortKey`-indexed row is well-tagged when its output target sort matches its claim's
`sortOfPattern`. -/
def wellTaggedSortRow (r : ProofRow SortKey) : Bool :=
  r.out.1 == sortOfPattern r.claim

theorem empty_storeSortTagged : StoreSortTagged (Store.empty : SortedMemory) :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h => by simp [Store.empty, Bank.lookup] at h⟩

theorem StoreSortTagged.write {m : SortedMemory} {out : Target SortKey} {a : Pattern}
    (h : StoreSortTagged m) (htag : out.1 = sortOfPattern a) :
    StoreSortTagged (m.write out a) := by
  rcases out with ⟨s, place⟩
  dsimp only at htag
  subst htag
  cases place with
  | push =>
      refine ⟨fun q y hy => ?_, h.2⟩
      by_cases hq : q = sortOfPattern a
      · subst hq; simp only [Store.write, Store.setStack, ↓reduceIte, List.mem_cons] at hy
        exact hy.elim (· ▸ rfl) (h.1 _ y)
      · simp only [Store.write, Store.setStack, hq, ↓reduceIte] at hy
        exact h.1 q y hy
  | save =>
      refine ⟨h.1, fun q k y hy => ?_⟩
      by_cases hq : q = sortOfPattern a
      · subst hq; simp only [Store.write, Store.setBank, ↓reduceIte] at hy
        by_cases hfree : Bank.firstFree (m.bank (sortOfPattern a)) = k
        · subst hfree; rw [Bank.saved] at hy; cases hy; rfl
        · rw [Bank.untouched _ _ _ hfree] at hy; exact h.2 _ k y hy
      · simp only [Store.write, Store.setBank, hq, ↓reduceIte] at hy
        exact h.2 q k y hy
  | discard => exact h

theorem StoreSortTagged.read {m u : SortedMemory} {p : Port SortKey} {a : Pattern}
    (h : StoreSortTagged m) (hr : m.read p = some (a, u)) :
    sortOfPattern a = p.1 ∧ StoreSortTagged u := by
  rcases p with ⟨s, act⟩
  cases act with
  | pop =>
      simp only [Store.read] at hr
      cases hst : m.stack s with
      | nil => simp [hst] at hr
      | cons x xs =>
          simp only [hst, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine ⟨h.1 s x (by simp [hst]), fun q y hy => ?_, h.2⟩
          by_cases hq : q = s
          · subst hq; simp only [Store.setStack, ↓reduceIte] at hy
            exact h.1 q y (by simp [hst, hy])
          · simp only [Store.setStack, hq, ↓reduceIte] at hy
            exact h.1 q y hy
  | borrow =>
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨h.1 s x (List.mem_of_head? hx), h⟩
  | keep i =>
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨h.2 s i x hx, h⟩
  | take i =>
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨h.2 s i x hx, h.1, fun q k y hy => ?_⟩
      by_cases hq : q = s
      · subst hq; simp only [Store.setBank, ↓reduceIte] at hy
        by_cases hk : i = k
        · subst hk; rw [Bank.released] at hy; cases hy
        · rw [Bank.release_other _ hk] at hy; exact h.2 q k y hy
      · simp only [Store.setBank, hq, ↓reduceIte] at hy
        exact h.2 q k y hy

theorem StoreSortTagged.fetch {m u : SortedMemory} {ps : List (Port SortKey)} {xs : List Pattern}
    (h : StoreSortTagged m) (hf : m.fetch ps = some (xs, u)) :
    StoreSortTagged u := by
  induction ps generalizing m xs with
  | nil =>
      simp only [Store.fetch, Option.some.injEq, Prod.mk.injEq] at hf
      exact hf.2 ▸ h
  | cons p ps ih =>
      simp only [Store.fetch] at hf
      cases hr : m.read p with
      | none => simp [hr] at hf
      | some pair =>
          rcases pair with ⟨x, n⟩
          simp only [hr, Bind.bind, Option.bind] at hf
          cases hf' : n.fetch ps with
          | none => simp [hf'] at hf
          | some pair' =>
              rcases pair' with ⟨ys, z⟩
              simp only [hf', Pure.pure, Option.some.injEq, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl⟩ := hf
              exact ih (h.read hr).2 hf'

/-- Well-tagged `SortKey` proof rows preserve `StoreSortTagged` across `Layout.run`. -/
theorem run_preserves_sortTagged (definition : ValidatedCalculusLanguageDef)
    {m m' : SortedMemory} {rows : List (ProofRow SortKey)}
    (ht : StoreSortTagged m) (hwt : rows.all wellTaggedSortRow = true)
    (ok : Layout.run (ruleWitness definition) m rows = some m') :
    StoreSortTagged m' := by
  induction rows generalizing m with
  | nil => simp only [Layout.run, Option.some.injEq] at ok; exact ok ▸ ht
  | cons r rs ih =>
      simp only [List.all_cons, Bool.and_eq_true, wellTaggedSortRow, beq_iff_eq] at hwt
      simp only [Layout.run] at ok
      cases hf : m.fetch r.args with
      | none => simp [hf] at ok
      | some pair =>
          rcases pair with ⟨xs, u⟩
          simp only [hf, Bind.bind, Option.bind] at ok
          split at ok
          · exact ih ((ht.fetch hf).write hwt.1) hwt.2 ok
          · cases ok

end Authority

/-! ## Section 2: Constructive data-level read-back (unshared and shared Q-DAGs) -/

section DataReadBack

variable (definition : ValidatedCalculusLanguageDef)

/-- Data-level bank justification: every occupied slot carries an actual
`InferenceChecker.Derivation` rather than merely propositional derivability. -/
structure WitnessedBank (S : Type) (b : S → Bank Pattern) : Type where
  derive : ∀ (s : S) (i : Nat) (claim : Pattern),
    Bank.lookup (b s) i = some claim → InferenceChecker.Derivation definition claim

/-- The empty bank is trivially witnessed. -/
def WitnessedBank.empty (S : Type) :
    WitnessedBank definition S (Store.empty : Store S Pattern).bank where
  derive _ _ _ h := False.elim (by simp [Store.empty, Bank.lookup] at h)

/-- Every witnessed bank satisfies `Authority.Licensed`. -/
theorem WitnessedBank.licensed {S : Type} {b : S → Bank Pattern}
    (wb : WitnessedBank definition S b) :
    Authority.Licensed (Rule definition) b :=
  fun s i claim h => (derives_iff_nonempty_derivation definition claim).mpr ⟨wb.derive s i claim h⟩

/-- Saving a derivation into a witnessed bank extends the data-level witness to the new slot. -/
def WitnessedBank.save {S : Type} [DecidableEq S] {m : Store S Pattern}
    (wb : WitnessedBank definition S m.bank) (s : S) {claim : Pattern}
    (d : InferenceChecker.Derivation definition claim) :
    WitnessedBank definition S (m.write (s, .save) claim).bank where
  derive u i y h :=
    if hu : u = s then
      match u, hu, h with
      | _, rfl, h =>
          if hfree : Bank.firstFree (m.bank s) = i then
            match i, hfree, h with
            | _, rfl, h =>
                have heq : claim = y := by
                  have hs : Bank.lookup (Bank.save claim (m.bank s)) (Bank.firstFree (m.bank s)) = some y := by
                    simpa [Store.write, Store.setBank] using h
                  rw [Bank.saved] at hs
                  exact Option.some.inj hs
                heq ▸ d
          else
            wb.derive s i y (by
              have hs : Bank.lookup (Bank.save claim (m.bank s)) i = some y := by
                simpa [Store.write, Store.setBank] using h
              rwa [Bank.untouched claim (m.bank s) i hfree] at hs)
    else
      wb.derive u i y (by simpa [Store.write, Store.setBank, hu] using h)

mutual

/-- Constructive data-level read-back from an accepted Q-DAG proof tree into
`InferenceChecker.Derivation`. -/
def readBackProofAux {S : Type} {b : S → Bank Pattern}
    (wb : WitnessedBank definition S b) :
    (t : Component definition S) → {claim : Pattern} →
    Tree.meaning (Authority.interpret (ruleWitness definition)) b t = some claim →
    InferenceChecker.Derivation definition claim
  | .ref s i, _, h => wb.derive s i _ h
  | .node _ (inst, proposed) children, claim, h =>
      match hargs : Tree.arguments (Authority.interpret (ruleWitness definition)) b children with
      | none => False.elim (by rw [Tree.meaning, hargs] at h; cases h)
      | some premises =>
          match hcheck : checkNode definition inst premises proposed with
          | false =>
              False.elim (by
                rw [Tree.meaning, hargs] at h
                simp [Authority.interpret, hcheck] at h)
          | true =>
              have heq : proposed = claim := by
                rw [Tree.meaning, hargs] at h
                simpa [Authority.interpret, hcheck] using h
              have happ : RuleApplication definition inst premises claim :=
                heq ▸ G1_checkNode_iff_application.mp hcheck
              .byRule inst happ (readBackProofListAux wb children hargs)

/-- Companion list read-back for ordered child proofs. -/
def readBackProofListAux {S : Type} {b : S → Bank Pattern}
    (wb : WitnessedBank definition S b) :
    (ts : List (Component definition S)) → {premises : List Pattern} →
    Tree.arguments (Authority.interpret (ruleWitness definition)) b ts = some premises →
    DerivationList definition premises
  | [], premises, h =>
      have hnil : [] = premises := by simpa [Tree.arguments] using h
      hnil ▸ .nil
  | t :: ts, premises, h =>
      match ht : Tree.meaning (Authority.interpret (ruleWitness definition)) b t with
      | none => False.elim (by simp [Tree.arguments, ht] at h)
      | some p =>
          match hts : Tree.arguments (Authority.interpret (ruleWitness definition)) b ts with
          | none => False.elim (by simp [Tree.arguments, ht, hts] at h)
          | some ps =>
              have hcons : p :: ps = premises := by simpa [Tree.arguments, ht, hts] using h
              hcons ▸ .cons (readBackProofAux wb t ht) (readBackProofListAux wb ts hts)

end

theorem meaning_of_evaluate {S : Type} [DecidableEq S]
    {m n : Store S Pattern} {t : Component definition S} {claim : Pattern}
    (ok : Authority.evaluate (ruleWitness definition) m t = some (claim, n)) :
    Tree.meaning (Authority.interpret (ruleWitness definition)) m.bank t = some claim := by
  rw [Authority.evaluate, Tree.postorder] at ok
  simp at ok
  exact ok.1

/-- Constructive data-level read-back from an accepted `Authority.evaluate` run directly
into `InferenceChecker.Derivation definition claim`. -/
def readBackEvaluate {S : Type} [DecidableEq S]
    {m n : Store S Pattern} (wb : WitnessedBank definition S m.bank)
    {t : Component definition S} {claim : Pattern}
    (ok : Authority.evaluate (ruleWitness definition) m t = some (claim, n)) :
    InferenceChecker.Derivation definition claim :=
  readBackProofAux definition wb t (meaning_of_evaluate definition ok)

/-- Constructive data-level read-back from an accepted `Authority.evaluate` run into the
initial algebra `JudgmentDerivation.Derivation (GSLTCalculus.signature definition)`. -/
def readBackSignature {S : Type} [DecidableEq S]
    {m n : Store S Pattern} (wb : WitnessedBank definition S m.bank)
    {t : Component definition S} {claim : Pattern}
    (ok : Authority.evaluate (ruleWitness definition) m t = some (claim, n)) :
    Mettapedia.TypeTheory.JudgmentDerivation.Derivation (GSLTCalculus.signature definition) claim :=
  GSLTCalculus.toSignature definition (readBackEvaluate definition wb ok)

/-- Soundness of data-level read-back: the returned derivation witnesses provability and
its raw erasure is accepted by `InferenceChecker.checkRaw`. -/
theorem readBackEvaluate_sound {S : Type} [DecidableEq S]
    {m n : Store S Pattern} (wb : WitnessedBank definition S m.bank)
    {t : Component definition S} {claim : Pattern}
    (ok : Authority.evaluate (ruleWitness definition) m t = some (claim, n)) :
    checkRaw definition claim (readBackEvaluate definition wb ok).erase = true ∧
    (GSLTCalculus.signature definition).Provable claim ∧
    n = m := by
  have heval := Authority.sound (ruleWitness definition) wb.licensed ok
  exact ⟨checkRaw_erase (readBackEvaluate definition wb ok),
    (GSLTCalculus.provable_iff definition claim).mpr ⟨readBackEvaluate definition wb ok⟩,
    heval.2⟩

mutual

/-- Encode any `InferenceChecker.Derivation` as a Q-DAG component proof tree. -/
def encodeDerivation {S : Type} (sort : Pattern → S) :
    {claim : Pattern} → InferenceChecker.Derivation definition claim → Component definition S
  | claim, .byRule inst _ children =>
      .node (sort claim) (inst, claim) (encodeDerivationList sort children)

/-- Companion list encoder for ordered premise derivations. -/
def encodeDerivationList {S : Type} (sort : Pattern → S) :
    {premises : List Pattern} → DerivationList definition premises → List (Component definition S)
  | _, .nil => []
  | _, .cons hd tl => encodeDerivation sort hd :: encodeDerivationList sort tl

end

mutual

theorem meaning_encodeDerivation {S : Type} (sort : Pattern → S) (b : S → Bank Pattern) :
    ∀ {claim : Pattern} (d : InferenceChecker.Derivation definition claim),
      Tree.meaning (Authority.interpret (ruleWitness definition)) b (encodeDerivation definition sort d) =
        some claim
  | claim, .byRule inst app children => by
      have hcheck : checkNode definition inst _ claim = true :=
        G1_checkNode_iff_application.mpr app
      rw [encodeDerivation, Tree.meaning, arguments_encodeDerivationList sort b children]
      simp [Authority.interpret, ruleWitness, hcheck]

theorem arguments_encodeDerivationList {S : Type} (sort : Pattern → S) (b : S → Bank Pattern) :
    ∀ {premises : List Pattern} (ds : DerivationList definition premises),
      Tree.arguments (Authority.interpret (ruleWitness definition)) b (encodeDerivationList definition sort ds) =
        some premises
  | _, .nil => rfl
  | _, .cons hd tl => by
      simp [encodeDerivationList, Tree.arguments,
        meaning_encodeDerivation sort b hd, arguments_encodeDerivationList sort b tl]

end

/-- Every `InferenceChecker.Derivation` realizes as an accepted Q-DAG `Authority.evaluate` run
over any ambient store `m`, leaving `m` unchanged. -/
theorem evaluate_encodeDerivation {S : Type} [DecidableEq S] (sort : Pattern → S)
    (m : Store S Pattern) {claim : Pattern} (d : InferenceChecker.Derivation definition claim) :
    Authority.evaluate (ruleWitness definition) m (encodeDerivation definition sort d) =
      some (claim, m) := by
  rw [Authority.evaluate, Tree.postorder, meaning_encodeDerivation]
  rfl

mutual

/-- Exact node-for-node read-back completeness for `readBackProofAux`. -/
theorem readBackProofAux_encodeDerivation {S : Type} (sort : Pattern → S)
    {b : S → Bank Pattern} (wb : WitnessedBank definition S b) :
    ∀ {claim : Pattern} (d : InferenceChecker.Derivation definition claim)
      (h : Tree.meaning (Authority.interpret (ruleWitness definition)) b
        (encodeDerivation definition sort d) = some claim),
      readBackProofAux definition wb (encodeDerivation definition sort d) h = d
  | claim, .byRule inst app children, h => by
      have hargs := arguments_encodeDerivationList definition sort b children
      have hcheck : checkNode definition inst _ claim = true :=
        G1_checkNode_iff_application.mpr app
      have hih := readBackProofListAux_encodeDerivationList sort wb children hargs
      unfold encodeDerivation readBackProofAux
      split
      · rename_i hnone; rw [hargs] at hnone; cases hnone
      · rename_i premises hsome
        have hp : premises = _ := Option.some.inj (hsome.symm.trans hargs)
        subst hp
        split
        · rename_i hfalse; rw [hcheck] at hfalse; cases hfalse
        · dsimp only
          exact congrArg (InferenceChecker.Derivation.byRule inst app) hih

theorem readBackProofListAux_encodeDerivationList {S : Type} (sort : Pattern → S)
    {b : S → Bank Pattern} (wb : WitnessedBank definition S b) :
    ∀ {premises : List Pattern} (ds : DerivationList definition premises)
      (h : Tree.arguments (Authority.interpret (ruleWitness definition)) b
        (encodeDerivationList definition sort ds) = some premises),
      readBackProofListAux definition wb (encodeDerivationList definition sort ds) h = ds
  | _, .nil, _ => rfl
  | _, .cons hd tl, h => by
      have hhd := meaning_encodeDerivation definition sort b hd
      have htl := arguments_encodeDerivationList definition sort b tl
      have ihHd := readBackProofAux_encodeDerivation sort wb hd hhd
      have ihTl := readBackProofListAux_encodeDerivationList sort wb tl htl
      unfold encodeDerivationList readBackProofListAux
      split
      · rename_i hnone; rw [hhd] at hnone; cases hnone
      · rename_i p hp
        split
        · rename_i hnone; rw [htl] at hnone; cases hnone
        · rename_i ps hps
          have hpeq : p = _ := Option.some.inj (hp.symm.trans hhd)
          have hpseq : ps = _ := Option.some.inj (hps.symm.trans htl)
          subst hpeq; subst hpseq
          exact congr (congrArg DerivationList.cons ihHd) ihTl

end

/-- Exact node-for-node read-back completeness for `readBackEvaluate`: encoding any
`InferenceChecker.Derivation` into a Q-DAG proof and reading it back recovers the
exact same derivation. -/
theorem readBackEvaluate_encodeDerivation {S : Type} [DecidableEq S] (sort : Pattern → S)
    {m : Store S Pattern} (wb : WitnessedBank definition S m.bank)
    {claim : Pattern} (d : InferenceChecker.Derivation definition claim) :
    readBackEvaluate definition wb (evaluate_encodeDerivation definition sort m d) = d :=
  readBackProofAux_encodeDerivation definition sort wb d _

/-- Exact node-for-node read-back completeness for `GSLTCalculus.signature`'s initial algebra. -/
theorem readBackSignature_encodeSignature {S : Type} [DecidableEq S] (sort : Pattern → S)
    {m : Store S Pattern} (wb : WitnessedBank definition S m.bank) {claim : Pattern}
    (d : Mettapedia.TypeTheory.JudgmentDerivation.Derivation (GSLTCalculus.signature definition) claim) :
    readBackSignature definition wb
      (evaluate_encodeDerivation definition sort m (GSLTCalculus.ofSignature definition d)) = d := by
  unfold readBackSignature
  rw [readBackEvaluate_encodeDerivation]
  exact GSLTCalculus.toSignature_ofSignature definition d

/-! ### Shared Q-DAG `Layout.Row` data-level read-back via certified stores -/

/-- A pattern paired with a Type-valued derivation witnessing it. -/
abbrev CertifiedPattern (definition : ValidatedCalculusLanguageDef) : Type :=
  Σ claim : Pattern, InferenceChecker.Derivation definition claim

/-- Extract an ordered `DerivationList` from a list of certified patterns. -/
def derivationListOfCertified :
    (xs : List (CertifiedPattern definition)) →
    DerivationList definition (xs.map Sigma.fst)
  | [] => .nil
  | ⟨_, d⟩ :: rest => .cons d (derivationListOfCertified rest)

/-- Pack an ordered `DerivationList` into a list of certified patterns. -/
def certifiedOfDerivationList :
    {premises : List Pattern} → DerivationList definition premises →
    List (CertifiedPattern definition)
  | _, .nil => []
  | _, .cons hd tl => ⟨_, hd⟩ :: certifiedOfDerivationList tl

@[simp] theorem map_fst_certifiedOfDerivationList :
    ∀ {premises : List Pattern} (ds : DerivationList definition premises),
      (certifiedOfDerivationList definition ds).map Sigma.fst = premises
  | _, .nil => rfl
  | _, .cons _ tl => congrArg _ (map_fst_certifiedOfDerivationList tl)

private theorem derivationList_cons_heq {p : Pattern} {ps₁ ps₂ : List Pattern}
    (hp : ps₁ = ps₂) (hd : InferenceChecker.Derivation definition p)
    {tl₁ : DerivationList definition ps₁} {tl₂ : DerivationList definition ps₂}
    (htl : HEq tl₁ tl₂) :
    HEq (DerivationList.cons hd tl₁) (DerivationList.cons hd tl₂) := by
  subst hp
  cases eq_of_heq htl
  exact HEq.rfl

private theorem heq_derivationListOfCertified :
    ∀ {premises : List Pattern} (ds : DerivationList definition premises),
      HEq (derivationListOfCertified definition (certifiedOfDerivationList definition ds)) ds
  | _, .nil => HEq.rfl
  | _, .cons hd tl =>
      derivationList_cons_heq definition (map_fst_certifiedOfDerivationList definition tl) hd
        (heq_derivationListOfCertified tl)

private theorem derivation_byRule_eq_of_heq {inst : RuleInstance}
    {ps₁ ps₂ : List Pattern} {claim : Pattern} (hp : ps₁ = ps₂)
    (app₁ : RuleApplication definition inst ps₁ claim)
    (app₂ : RuleApplication definition inst ps₂ claim)
    {c₁ : DerivationList definition ps₁} {c₂ : DerivationList definition ps₂}
    (hc : HEq c₁ c₂) :
    InferenceChecker.Derivation.byRule inst app₁ c₁ =
      InferenceChecker.Derivation.byRule inst app₂ c₂ := by
  subst hp
  cases eq_of_heq hc
  rfl

/-- Run a shared `Layout.Row` stream over a derivation-carrying store, constructing an
explicit `InferenceChecker.Derivation` for every accepted row while preserving arbitrary
`TAKE`/`KEEP`/`BORROW`/`SAVE` sharing. -/
def runCertifiedRows {S : Type} [DecidableEq S]
    (M : Store S (CertifiedPattern definition)) :
    List (ProofRow S) → Option (Store S (CertifiedPattern definition))
  | [] => some M
  | r :: rs =>
      match M.fetch r.args with
      | none => none
      | some (xs, U) =>
          if h : checkNode definition r.op (xs.map Sigma.fst) r.claim = true then
            let app : RuleApplication definition r.op (xs.map Sigma.fst) r.claim :=
              G1_checkNode_iff_application.mp h
            let d : InferenceChecker.Derivation definition r.claim :=
              .byRule r.op app (derivationListOfCertified definition xs)
            runCertifiedRows (U.write r.out ⟨r.claim, d⟩) rs
          else none

/-- Certified row execution projects onto `Layout.run` by erasing derivations (`Sigma.fst`). -/
theorem runCertifiedRows_map {S : Type} [DecidableEq S]
    (M : Store S (CertifiedPattern definition)) (rows : List (ProofRow S)) :
    (runCertifiedRows definition M rows).map (Store.map Sigma.fst) =
      Layout.run (ruleWitness definition) (M.map Sigma.fst) rows := by
  induction rows generalizing M with
  | nil => rfl
  | cons r rs ih =>
      simp only [runCertifiedRows, Layout.run, Store.fetch_map]
      cases hf : M.fetch r.args with
      | none => rfl
      | some pair =>
          rcases pair with ⟨xs, U⟩
          simp only [Option.map_some, Bind.bind, Option.bind]
          by_cases h : checkNode definition r.op (xs.map Sigma.fst) r.claim = true
          · simp only [h, ↓reduceDIte, ↓reduceIte]
            rw [ih, ← Store.write_map]
          · simp [h]

/-- `runCertifiedRows` distributes over row-list concatenation. -/
theorem runCertifiedRows_append {S : Type} [DecidableEq S]
    (M : Store S (CertifiedPattern definition)) (r₁ r₂ : List (ProofRow S)) :
    runCertifiedRows definition M (r₁ ++ r₂) =
      (runCertifiedRows definition M r₁).bind fun N => runCertifiedRows definition N r₂ := by
  induction r₁ generalizing M with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.cons_append, runCertifiedRows]
      cases M.fetch r.args with
      | none => rfl
      | some pair =>
          rcases pair with ⟨xs, U⟩
          by_cases h : checkNode definition r.op (xs.map Sigma.fst) r.claim = true
          · simp only [h, ↓reduceDIte]; exact ih _
          · simp [h]

/-- Constructive data-level read-back from any accepted shared `Layout.run` trace starting
from a derivation-carrying store `M` and reading any live output port `p`. -/
def readBackRows {S : Type} [DecidableEq S]
    (M : Store S (CertifiedPattern definition)) {rows : List (ProofRow S)}
    {m' u : Store S Pattern} {p : Port S} {claim : Pattern}
    (ok : Layout.run (ruleWitness definition) (M.map Sigma.fst) rows = some m')
    (hread : m'.read p = some (claim, u)) :
    InferenceChecker.Derivation definition claim :=
  match hcert : runCertifiedRows definition M rows with
  | none =>
      False.elim (by
        have h := runCertifiedRows_map definition M rows
        rw [hcert, ok] at h
        cases h)
  | some M' =>
      have hm : M'.map Sigma.fst = m' := by
        have h := runCertifiedRows_map definition M rows
        rw [hcert, ok] at h
        exact Option.some.inj h
      match hr : M'.read p with
      | none =>
          False.elim (by
            have h := Store.read_map Sigma.fst M' p
            rw [hm, hread, hr] at h
            cases h)
      | some (⟨c, d⟩, _) =>
          have hceq : c = claim := by
            have h := Store.read_map Sigma.fst M' p
            rw [hm, hread, hr] at h
            exact (Prod.mk.inj (Option.some.inj h.symm)).1
          hceq ▸ d

/-- Constructive data-level read-back from any self-contained shared `Layout.run` trace
starting from `Store.empty`. -/
def readBackEmptyRows {S : Type} [DecidableEq S]
    {rows : List (ProofRow S)} {m' u : Store S Pattern} {p : Port S} {claim : Pattern}
    (ok : Layout.run (ruleWitness definition) Store.empty rows = some m')
    (hread : m'.read p = some (claim, u)) :
    InferenceChecker.Derivation definition claim :=
  readBackRows definition (Store.empty : Store S (CertifiedPattern definition)) ok hread

/-- Characterization of `readBackRows` when the certified store execution and port read are given. -/
theorem readBackRows_eq {S : Type} [DecidableEq S]
    (M : Store S (CertifiedPattern definition)) {rows : List (ProofRow S)}
    {M' U : Store S (CertifiedPattern definition)} {m' u : Store S Pattern}
    {p : Port S} {claim : Pattern} {d : InferenceChecker.Derivation definition claim}
    (hcert : runCertifiedRows definition M rows = some M')
    (hreadC : M'.read p = some (⟨claim, d⟩, U))
    (ok : Layout.run (ruleWitness definition) (M.map Sigma.fst) rows = some m')
    (hread : m'.read p = some (claim, u)) :
    readBackRows definition M ok hread = d := by
  unfold readBackRows
  split
  · rename_i hnone; rw [hcert] at hnone; cases hnone
  · rename_i M₁ hsome
    have hMeq : M₁ = M' := Option.some.inj (hsome.symm.trans hcert)
    subst hMeq
    split
    · rename_i hnone; rw [hreadC] at hnone; cases hnone
    · rename_i c₁ d₁ U₁ hr
      have hpair := Option.some.inj (hr.symm.trans hreadC)
      obtain ⟨hcd, -⟩ := Prod.mk.inj hpair
      cases hcd
      rfl

mutual

/-- Compile an `InferenceChecker.Derivation` into a postorder `Layout.Row` stack program. -/
def encodeDerivationRows {S : Type} (sort : Pattern → S) :
    {claim : Pattern} → InferenceChecker.Derivation definition claim → List (ProofRow S)
  | claim, .byRule inst _ (premises := premises) children =>
      encodeDerivationArgsRows sort children ++
        [⟨premises.map fun p => (sort p, .pop), (sort claim, .push), inst, claim⟩]

/-- Compile ordered premise derivations right-to-left so popping yields premises in order. -/
def encodeDerivationArgsRows {S : Type} (sort : Pattern → S) :
    {premises : List Pattern} → DerivationList definition premises → List (ProofRow S)
  | _, .nil => []
  | _, .cons hd tl => encodeDerivationArgsRows sort tl ++ encodeDerivationRows sort hd

end

mutual

/-- Certified execution of `encodeDerivationRows` pushes the exact input derivation onto the stack. -/
theorem runCertifiedRows_encodeDerivationRows {S : Type} [DecidableEq S] (sort : Pattern → S)
    (M : Store S (CertifiedPattern definition)) :
    ∀ {claim : Pattern} (d : InferenceChecker.Derivation definition claim),
      runCertifiedRows definition M (encodeDerivationRows definition sort d) =
        some (M.write (sort claim, .push) ⟨claim, d⟩)
  | claim, .byRule inst app (premises := premises) children => by
      rw [encodeDerivationRows, runCertifiedRows_append]
      have hargs := runCertifiedRows_encodeDerivationArgsRows sort M children
      cases hrun : runCertifiedRows definition M (encodeDerivationArgsRows definition sort children) with
      | none => simp [hrun] at hargs
      | some N =>
          rw [hrun] at hargs
          simp only [Option.bind_some] at hargs ⊢
          have hmap := map_fst_certifiedOfDerivationList definition children
          have hcheck : checkNode definition inst
              ((certifiedOfDerivationList definition children).map Sigma.fst) claim = true := by
            rw [hmap]; exact G1_checkNode_iff_application.mpr app
          simp only [runCertifiedRows, hargs, hcheck, ↓reduceDIte, Option.some.injEq]
          congr 1
          exact congrArg (Sigma.mk claim)
            (derivation_byRule_eq_of_heq definition hmap
              (G1_checkNode_iff_application.mp hcheck) app
              (heq_derivationListOfCertified definition children))

theorem runCertifiedRows_encodeDerivationArgsRows {S : Type} [DecidableEq S] (sort : Pattern → S)
    (M : Store S (CertifiedPattern definition)) :
    ∀ {premises : List Pattern} (ds : DerivationList definition premises),
      (runCertifiedRows definition M (encodeDerivationArgsRows definition sort ds)).bind
        (fun N => N.fetch (premises.map fun p => (sort p, .pop))) =
        some (certifiedOfDerivationList definition ds, M)
  | _, .nil => rfl
  | _, .cons hd tl => by
      rw [encodeDerivationArgsRows, runCertifiedRows_append]
      have htl := runCertifiedRows_encodeDerivationArgsRows sort M tl
      cases hrun : runCertifiedRows definition M (encodeDerivationArgsRows definition sort tl) with
      | none => simp [hrun] at htl
      | some N =>
          rw [hrun] at htl
          simp only [Option.bind_some] at htl ⊢
          rw [runCertifiedRows_encodeDerivationRows sort N hd]
          simp only [List.map_cons, Store.fetch, Store.pop_push,
            Bind.bind, Option.bind, htl, Pure.pure, certifiedOfDerivationList]

end

/-- Plain `Layout.run` on `encodeDerivationRows` pushes `claim` onto any store `m`. -/
theorem run_encodeDerivationRows {S : Type} [DecidableEq S] (sort : Pattern → S)
    (M : Store S (CertifiedPattern definition)) {claim : Pattern}
    (d : InferenceChecker.Derivation definition claim) :
    Layout.run (ruleWitness definition) (M.map Sigma.fst) (encodeDerivationRows definition sort d) =
      some ((M.map Sigma.fst).write (sort claim, .push) claim) := by
  rw [← runCertifiedRows_map, runCertifiedRows_encodeDerivationRows, Option.map_some, ← Store.write_map]

/-- Exact node-for-node read-back completeness for `Layout.Row` streams: encoding any
`InferenceChecker.Derivation` into `Layout.Row`s and reading it back via `readBackEmptyRows`
recovers the exact same derivation. -/
theorem readBackEmptyRows_encodeDerivationRows {S : Type} [DecidableEq S] (sort : Pattern → S)
    {claim : Pattern} (d : InferenceChecker.Derivation definition claim) :
    readBackEmptyRows definition
      (run_encodeDerivationRows definition sort (Store.empty : Store S (CertifiedPattern definition)) d)
      (Store.pop_push (Store.empty : Store S Pattern) (sort claim) claim) = d :=
  readBackRows_eq definition (Store.empty : Store S (CertifiedPattern definition))
    (runCertifiedRows_encodeDerivationRows definition sort Store.empty d)
    (Store.pop_push (Store.empty : Store S (CertifiedPattern definition)) (sort claim) ⟨claim, d⟩)
    _ _

/-! ### Chronological graph certified replay & layout derivation preservation -/

/-- Replay a chronological proof graph directly into an array of `CertifiedPattern`s. -/
def replayCertifiedFrom {O : Type}
    (cache : Array (CertifiedPattern definition)) :
    List (ProofNode O) → Option (Array (CertifiedPattern definition))
  | [] => some cache
  | node :: rest =>
      match DerivationGraph.lookupPremises cache node.parents with
      | none => none
      | some xs =>
          if h : checkNode definition node.witness (xs.map Sigma.fst) node.conclusion = true then
            let app : RuleApplication definition node.witness (xs.map Sigma.fst) node.conclusion :=
              G1_checkNode_iff_application.mp h
            let d : InferenceChecker.Derivation definition node.conclusion :=
              .byRule node.witness app (derivationListOfCertified definition xs)
            replayCertifiedFrom (cache.push ⟨node.conclusion, d⟩) rest
          else none

private theorem lookupPremises_map_fst (cache : Array (CertifiedPattern definition))
    (indices : List Nat) :
    DerivationGraph.lookupPremises (cache.map Sigma.fst) indices =
      (DerivationGraph.lookupPremises cache indices).map (List.map Sigma.fst) := by
  induction indices with
  | nil => rfl
  | cons idx rest ih =>
      simp only [DerivationGraph.lookupPremises, Array.getElem?_map, ih]
      cases cache[idx]? with
      | none => rfl
      | some entry =>
          cases DerivationGraph.lookupPremises cache rest <;> rfl

/-- Certified chronological replay projects onto `DerivationGraph.replayFrom` by erasing derivations. -/
theorem replayCertifiedFrom_map {O : Type}
    (cache : Array (CertifiedPattern definition)) (nodes : List (ProofNode O)) :
    (replayCertifiedFrom definition cache nodes).map (Array.map Sigma.fst) =
      DerivationGraph.replayFrom (ruleWitness definition) (cache.map Sigma.fst) nodes := by
  induction nodes generalizing cache with
  | nil => rfl
  | cons node rest ih =>
      simp only [replayCertifiedFrom, DerivationGraph.replayFrom, DerivationGraph.Node.replay,
        lookupPremises_map_fst]
      cases DerivationGraph.lookupPremises cache node.parents with
      | none => rfl
      | some xs =>
          simp only [Option.map_some, Bind.bind, Option.bind]
          by_cases h : checkNode definition node.witness (xs.map Sigma.fst) node.conclusion = true
          · simp only [h, ↓reduceDIte, ↓reduceIte]
            rw [ih, Array.map_push]
          · simp [h]

/-- Certified replay simulation across any routed `Layout.Routes`: slot reuse and
last-use `TAKE`/`KEEP`/`BORROW` schedules preserve the exact `InferenceChecker.Derivation`
at every live cell of the output store. -/
theorem certified_simulation {S O : Type} [DecidableEq S]
    {n k : Nat} {m : Store S (Fin n)} {z : Store S (Fin k)}
    {nodes : List (ProofNode O)} {rows : List (ProofRow S)}
    (layout : Layout.Routes m nodes rows z)
    (cache : Array (CertifiedPattern definition)) (size : cache.size = n) :
    (replayCertifiedFrom definition cache nodes = none ∧
      runCertifiedRows definition (m.map (Layout.atIndex cache size)) rows = none) ∨
    ∃ (final : Array (CertifiedPattern definition)) (sz : final.size = k),
      replayCertifiedFrom definition cache nodes = some final ∧
      runCertifiedRows definition (m.map (Layout.atIndex cache size)) rows =
        some (z.map (Layout.atIndex final sz)) := by
  induction layout generalizing cache with
  | nil => exact .inr ⟨cache, size, rfl, rfl⟩
  | @cons n k m u z args out xs nodes rows op claim origin read _ ih =>
      have premise := Layout.lookup cache size xs
      simp only [runCertifiedRows, Store.fetch_map, read, Option.map_some,
        replayCertifiedFrom, premise]
      by_cases valid : checkNode definition op
          ((xs.map (Layout.atIndex cache size)).map Sigma.fst) claim = true
      · simp only [valid, ↓reduceDIte]
        let app : RuleApplication definition op
            ((xs.map (Layout.atIndex cache size)).map Sigma.fst) claim :=
          G1_checkNode_iff_application.mp valid
        let entry : CertifiedPattern definition :=
          ⟨claim, .byRule op app (derivationListOfCertified definition (xs.map (Layout.atIndex cache size)))⟩
        have after : (cache.push entry).size = n + 1 := by simp [size]
        have h := ih (cache.push entry) after
        rw [Layout.extend u out cache size entry after] at h
        exact h
      · left
        simp only [valid, Bool.false_eq_true, ↓reduceDIte, and_self]

/-- Reading a root from a routed last-use `Layout.Row` stream via `readBackEmptyRows`
yields the exact same `InferenceChecker.Derivation` as chronological `replayCertifiedFrom`. -/
theorem readBackEmptyRows_routes_eq_certified {S O : Type} [DecidableEq S]
    {k : Nat} {z : Store S (Fin k)} {nodes : List (ProofNode O)} {rows : List (ProofRow S)}
    (layout : Layout.Routes (Store.empty : Store S (Fin 0)) nodes rows z)
    {p : Port S} {i : Fin k} {rest : Store S (Fin k)}
    (root : z.read p = some (i, rest))
    {final : Array (CertifiedPattern definition)} {claim : Pattern}
    {d : InferenceChecker.Derivation definition claim}
    (hcert : replayCertifiedFrom definition #[] nodes = some final)
    (hat : final[i.val]? = some ⟨claim, d⟩)
    {m' u : Store S Pattern}
    (hrun : Layout.run (ruleWitness definition) Store.empty rows = some m')
    (hread : m'.read p = some (claim, u)) :
    readBackEmptyRows definition hrun hread = d := by
  rcases certified_simulation definition layout #[] rfl with ⟨hbad, _⟩ | ⟨final', sz, hgood, hrunC⟩
  · rw [hcert] at hbad; cases hbad
  · have hfeq : final' = final := Option.some.inj (hgood.symm.trans hcert)
    subst hfeq
    have hreadC : (z.map (Layout.atIndex final' sz)).read p =
        some (Layout.atIndex final' sz i, rest.map (Layout.atIndex final' sz)) := by
      rw [Store.read_map, root]; rfl
    have inside : i.val < final'.size := by rw [sz]; exact i.isLt
    have hatVal : Layout.atIndex final' sz i = ⟨claim, d⟩ := by
      have hget : final'[i.val]? = some (Layout.atIndex final' sz i) :=
        Array.getElem?_eq_getElem inside
      exact Option.some.inj (hget.symm.trans hat)
    rw [hatVal] at hreadC
    exact readBackRows_eq definition Store.empty hrunC hreadC hrun hread

end DataReadBack

/-! ## Section 3: Recording-off vs recording-on equivalence (sealed store & Transform) -/

section RecordingEquivalence

variable (definition : ValidatedCalculusLanguageDef)

/-- Tier-0 presentation of any validated GSLT calculus: rules are `RuleInstance`s
instantiated via `instantiateRule?` (which checks schema lookup, relative-depth
arguments, and all schema side conditions). -/
def presentation : TierZero.Presentation.{0} where
  J := Pattern
  R := RuleInstance
  A := PUnit
  inst ruleInstance _ := instantiateRule? definition ruleInstance
  side _ := false

/-- Declarative `TierZero.Derivable` over `presentation definition` agrees with
provability in `GSLTCalculus.signature`. -/
theorem derivable_presentation_iff_provable (claim : Pattern) :
    TierZero.Derivable (presentation definition) [] claim ↔
      (GSLTCalculus.signature definition).Provable claim := by
  rw [← derives_iff_provable]
  constructor
  · intro h
    refine TierZero.Derivable.rec (P := presentation definition) (hyps := [])
      (motive := fun q _ => Derives (Rule definition) q) (fun mem => by cases mem) ?_ h
    intro r _ ps c hi _ ih
    have happ : RuleApplication definition r ps c :=
      instantiateRule?_eq_some_iff_application.mp hi
    exact .node ps c ⟨r, happ⟩ (fun p mem => ih p mem rfl)
  · intro h
    refine Derives.least (TierZero.Derivable (presentation definition) []) ?_ h
    intro ps c law ih
    obtain ⟨r, app⟩ := law
    have hi : (presentation definition).inst r PUnit.unit = some (ps, c) :=
      instantiateRule?_eq_some_iff_application.mpr app
    exact .rule hi (fun p mem _ => ih p mem)

/-- Multi-step sealed-store realization: any accepted `Layout.run` over a store whose live
cells are already theorems in `s.thms` induces a `ReflTransGen KStep` run (`open`,
`discharge_all`, `close` per row) producing every row conclusion as a sealed theorem. -/
theorem rows_to_sealed_store_from {S : Type} [DecidableEq S]
    {m m' : Store S Pattern} {rows : List (ProofRow S)}
    (thms : List Pattern)
    (hm : StoreIn (fun p => p ∈ thms) m)
    (ok : Layout.run (ruleWitness definition) m rows = some m') :
    Relation.ReflTransGen (KStep (P := presentation definition))
      ⟨[], thms⟩ ⟨[], (rows.map Layout.Row.claim).reverse ++ thms⟩ ∧
    StoreIn (fun p => p ∈ (rows.map Layout.Row.claim).reverse ++ thms) m' := by
  induction rows generalizing m thms with
  | nil =>
      simp only [Layout.run, Option.some.injEq] at ok
      subst ok
      exact ⟨.refl, hm⟩
  | cons r rs ih =>
      simp only [Layout.run] at ok
      cases hf : m.fetch r.args with
      | none => simp [hf] at ok
      | some pair =>
          rcases pair with ⟨xs, u⟩
          simp only [hf, Bind.bind, Option.bind] at ok
          by_cases hcheck : checkNode definition r.op xs r.claim = true
          · simp only [ruleWitness, hcheck, ↓reduceIte] at ok
            have ⟨hxs, hu⟩ := hm.fetch hf
            have happ : RuleApplication definition r.op xs r.claim :=
              G1_checkNode_iff_application.mp hcheck
            have hi : (presentation definition).inst r.op PUnit.unit = some (xs, r.claim) :=
              instantiateRule?_eq_some_iff_application.mpr happ
            have hstep1 : KStep (P := presentation definition)
                ⟨[], thms⟩ ⟨[(r.claim, xs)], thms⟩ := KStep.open hi
            have hdis : Relation.ReflTransGen (KStep (P := presentation definition))
                ⟨[(r.claim, xs)], thms⟩ ⟨[(r.claim, [])], thms⟩ :=
              Certification.discharge_all (P := presentation definition)
                (c := r.claim) (rest := []) (thms := thms) xs (fun p mem _ => hxs p mem)
            have hclose : KStep (P := presentation definition)
                ⟨[(r.claim, [])], thms⟩ ⟨[], r.claim :: thms⟩ := KStep.close rfl
            have hone : Relation.ReflTransGen (KStep (P := presentation definition))
                ⟨[], thms⟩ ⟨[], r.claim :: thms⟩ :=
              (Relation.ReflTransGen.head hstep1 hdis).tail hclose
            have hu' : StoreIn (fun p => p ∈ r.claim :: thms) (u.write r.out r.claim) :=
              (hu.mono (fun _ h => List.mem_cons_of_mem _ h)).write List.mem_cons_self
            obtain ⟨hrest, hfinal⟩ := ih (r.claim :: thms) hu' ok
            have hlist : (rs.map Layout.Row.claim).reverse ++ (r.claim :: thms) =
                ((r :: rs).map Layout.Row.claim).reverse ++ thms := by
              simp [List.append_assoc]
            rw [hlist] at hrest hfinal
            exact ⟨hone.trans hrest, hfinal⟩
          · simp [hcheck] at ok

/-- Every accepted self-contained `Layout.run` induces a multi-step sealed LCF `KStep` run
from the empty store, placing every live output cell into the sealed theorem list. -/
theorem rows_to_sealed_store {S : Type} [DecidableEq S]
    {rows : List (ProofRow S)} {m' : Store S Pattern}
    (ok : Layout.run (ruleWitness definition) Store.empty rows = some m') :
    Relation.ReflTransGen (KStep (P := presentation definition))
      ⟨[], []⟩ ⟨[], (rows.map Layout.Row.claim).reverse⟩ ∧
    StoreIn (fun p => p ∈ (rows.map Layout.Row.claim).reverse) m' := by
  have h := rows_to_sealed_store_from definition [] (StoreIn.empty _) ok
  simp only [List.append_nil] at h
  exact h

/-- **Recording-off vs recording-on equivalence**: a pattern is reachable in the sealed
LCF Transform store (`KStep`, recording-off) iff it is yielded by Q-DAG evaluation
(`Yields`, recording-on) iff some shared `Layout.Row` stream produces it with a
constructive data-level `InferenceChecker.Derivation` read-back. -/
theorem recording_off_iff_recording_on (claim : Pattern) :
    (∃ t : KStore (presentation definition),
      Relation.ReflTransGen KStep ⟨[], []⟩ t ∧ claim ∈ t.thms) ↔
    Yields definition Store.empty claim := by
  have hempty : Authority.Licensed (Rule definition) (Store.empty : Memory).bank :=
    (WitnessedBank.empty definition Unit).licensed
  rw [yields_iff definition Store.empty hempty claim, ← derivable_presentation_iff_provable]
  constructor
  · rintro ⟨t, reach, mem⟩
    exact TierZero.reachable_theorem_derivable reach claim mem
  · intro h
    obtain ⟨t, reach, _, _, mem⟩ := Certification.store_complete h ⟨[], []⟩
    exact ⟨t, reach, mem⟩

/-- Recording-on via shared `Layout.Row` execution is equivalent to recording-off sealed
`KStep` reachability. -/
theorem sealed_store_iff_layout_run (claim : Pattern) :
    (∃ t : KStore (presentation definition),
      Relation.ReflTransGen KStep ⟨[], []⟩ t ∧ claim ∈ t.thms) ↔
    ∃ (rows : List (ProofRow Unit)) (m u : Memory) (p : Port Unit),
      Layout.run (ruleWitness definition) Store.empty rows = some m ∧
      m.read p = some (claim, u) := by
  rw [recording_off_iff_recording_on definition claim,
    yields_iff definition Store.empty (WitnessedBank.empty definition Unit).licensed claim]
  constructor
  · intro hprov
    obtain ⟨d⟩ := (GSLTCalculus.provable_iff definition claim).mp hprov
    refine ⟨encodeDerivationRows definition (fun _ => ()) d,
      (Store.empty : Memory).write ((), .push) claim, Store.empty, ((), .pop), ?_,
      Store.pop_push Store.empty () claim⟩
    exact run_encodeDerivationRows definition (fun _ => ())
      (Store.empty : Store Unit (CertifiedPattern definition)) d
  · rintro ⟨rows, m, u, p, ok, hread⟩
    exact (GSLTCalculus.provable_iff definition claim).mpr
      ⟨readBackEmptyRows definition ok hread⟩

/-- Sealed vs writable-obligation contrast for any underivable GSLT pattern:
the sealed store never admits `claim`, while client-writable obligations (`OpenStep`)
immediately forge it. -/
theorem sealed_vs_writable_obligations {claim : Pattern}
    (underivable : ¬ (GSLTCalculus.signature definition).Provable claim) :
    (¬ ∃ t : KStore (presentation definition),
      Relation.ReflTransGen KStep ⟨[], []⟩ t ∧ claim ∈ t.thms) ∧
    (∃ t : KStore (presentation definition),
      Relation.ReflTransGen OpenStep ⟨[], []⟩ t ∧ claim ∈ t.thms) ∧
    (¬ ∀ t : KStore (presentation definition),
      Relation.ReflTransGen OpenStep ⟨[], []⟩ t →
      ∀ k ∈ t.thms, TierZero.Derivable (presentation definition) [] k) := by
  have hnotDer : ¬ TierZero.Derivable (presentation definition) [] claim :=
    fun h => underivable ((derivable_presentation_iff_provable definition claim).mp h)
  refine ⟨?_, TierZero.forgery_of_writable_obligations (P := presentation definition) claim,
    TierZero.not_honest_of_writable_obligations hnotDer⟩
  rintro ⟨t, reach, mem⟩
  exact hnotDer (TierZero.reachable_theorem_derivable reach claim mem)

/-! ### Ground occurrence-store Transform runs (`Scoped.Physical`) -/

/-- Finite installed flat firing image extracted from a list of Q-DAG proof rows. -/
def flatImageOfRows {S : Type} (rows : List (ProofRow S)) : Scoped.Flat.Image Pattern :=
  rows.map fun r => instantiateRule? definition r.op

private theorem rows_to_physical_runs_aux {S : Type} [DecidableEq S]
    (installed : Scoped.Flat.Image Pattern)
    {m m' : Store S Pattern} {rows : List (ProofRow S)}
    (hsub : ∀ r ∈ rows, instantiateRule? definition r.op ∈ installed)
    (s : Scoped.Physical.Store Pattern)
    (hcons : (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects.action Pattern).Consistent s.equations)
    (hm : StoreIn (fun p => p ∈ Scoped.Physical.bag s) m)
    (ok : Layout.run (ruleWitness definition) m rows = some m') :
    ∃ t : Scoped.Physical.Store Pattern,
      Scoped.Physical.Runs installed s t ∧
      StoreIn (fun p => p ∈ Scoped.Physical.bag t) m' := by
  induction rows generalizing m s with
  | nil =>
      simp only [Layout.run, Option.some.injEq] at ok
      subst ok
      exact ⟨s, .refl, hm⟩
  | cons r rs ih =>
      simp only [Layout.run] at ok
      cases hf : m.fetch r.args with
      | none => simp [hf] at ok
      | some pair =>
          rcases pair with ⟨xs, u⟩
          simp only [hf, Bind.bind, Option.bind] at ok
          by_cases hcheck : checkNode definition r.op xs r.claim = true
          · simp only [ruleWitness, hcheck, ↓reduceIte] at ok
            have ⟨hxs, hu⟩ := hm.fetch hf
            have happ : RuleApplication definition r.op xs r.claim :=
              G1_checkNode_iff_application.mp hcheck
            have hi : instantiateRule? definition r.op = some (xs, r.claim) :=
              instantiateRule?_eq_some_iff_application.mpr happ
            have hmem : some (xs, r.claim) ∈ installed :=
              hi ▸ hsub r List.mem_cons_self
            obtain ⟨mid, hstep, hbag⟩ :=
              (Scoped.Physical.one_firing s hcons xs r.claim (Scoped.Physical.bag s + {r.claim})).mpr
                ⟨hxs, rfl⟩
            have hinst : Scoped.Physical.Installed installed s mid :=
              ⟨xs, r.claim, hmem, hstep⟩
            have hu' : StoreIn (fun p => p ∈ Scoped.Physical.bag mid) (u.write r.out r.claim) := by
              rw [hbag]
              exact (hu.mono (fun _ hp => Multiset.mem_add.mpr (.inl hp))).write
                (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))
            obtain ⟨t, hruns, hfinal⟩ :=
              ih (fun q mq => hsub q (List.mem_cons_of_mem _ mq)) mid hstep.consistent hu' ok
            exact ⟨t, Relation.ReflTransGen.head hinst hruns, hfinal⟩
          · simp [hcheck] at ok

/-- Every accepted self-contained `Layout.run` induces a ground occurrence-store Transform
run (`Scoped.Physical.Runs`) over its installed flat image, observing every live cell. -/
theorem rows_to_physical_runs {S : Type} [DecidableEq S]
    {rows : List (ProofRow S)} {m' : Store S Pattern}
    (ok : Layout.run (ruleWitness definition) Store.empty rows = some m') :
    ∃ t : Scoped.Physical.Store Pattern,
      Scoped.Physical.Runs (flatImageOfRows definition rows) ⟨[], ∅⟩ t ∧
      StoreIn (fun p => p ∈ Scoped.Physical.bag t) m' := by
  have hcons : (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects.action Pattern).Consistent [] :=
    ⟨(), fun _ h => by cases h⟩
  exact rows_to_physical_runs_aux definition (flatImageOfRows definition rows)
    (fun r mr => List.mem_map.mpr ⟨r, mr, rfl⟩) ⟨[], ∅⟩ hcons (StoreIn.empty _) ok

/-- Corollary: reading any live port after an accepted `Layout.run` is observed in the
occurrence-store Transform semantics (`Scoped.Physical.Observes`). -/
theorem rows_to_physical_observes {S : Type} [DecidableEq S]
    {rows : List (ProofRow S)} {m' u : Store S Pattern} {p : Port S} {claim : Pattern}
    (ok : Layout.run (ruleWitness definition) Store.empty rows = some m')
    (hread : m'.read p = some (claim, u)) :
    Scoped.Physical.Observes (flatImageOfRows definition rows) [] claim := by
  obtain ⟨t, hruns, hin⟩ := rows_to_physical_runs definition ok
  exact ⟨∅, rfl, t, hruns, (hin.read hread).1⟩

/-- Soundness converse for ground occurrence-store Transform observations: any pattern
observed under `Scoped.Physical.Observes (flatImageOfRows definition rows) []` is
provable in `GSLTCalculus.signature definition`. -/
theorem physical_observes_sound {S : Type}
    {rows : List (ProofRow S)} {claim : Pattern}
    (hobs : Scoped.Physical.Observes (flatImageOfRows definition rows) [] claim) :
    (GSLTCalculus.signature definition).Provable claim := by
  rw [← derives_iff_provable]
  have hder := (Scoped.Physical.observes_iff (flatImageOfRows definition rows) [] claim).mp hobs
  refine TierZero.Derivable.rec
    (P := Scoped.Flat.machine (flatImageOfRows definition rows)) (hyps := [])
    (motive := fun q _ => Derives (Rule definition) q) (fun mem => by cases mem) ?_ hder
  rintro ⟨i⟩ _ ps c hi _ ih
  change ((flatImageOfRows definition rows)[i]?).join = some (ps, c) at hi
  rw [flatImageOfRows, List.getElem?_map] at hi
  cases hrow : rows[i]? with
  | none => simp [hrow] at hi
  | some r =>
      simp only [hrow, Option.map_some, Option.join_some] at hi
      have happ : RuleApplication definition r.op ps c :=
        instantiateRule?_eq_some_iff_application.mp hi
      exact .node ps c ⟨r.op, happ⟩ (fun p mp => ih p mp rfl)

/-- Bidirectional parity between ground occurrence-store Transform observations over
finite flat row images and provability in `GSLTCalculus.signature definition`. -/
theorem physical_observes_iff_provable (claim : Pattern) :
    (∃ (rows : List (ProofRow Unit)),
      Scoped.Physical.Observes (flatImageOfRows definition rows) [] claim) ↔
      (GSLTCalculus.signature definition).Provable claim := by
  constructor
  · rintro ⟨rows, hobs⟩
    exact physical_observes_sound definition hobs
  · intro hprov
    obtain ⟨d⟩ := (GSLTCalculus.provable_iff definition claim).mp hprov
    have hrun : Layout.run (ruleWitness definition) Store.empty
        (encodeDerivationRows definition (fun _ => ()) d) =
        some ((Store.empty : Memory).write ((), .push) claim) :=
      run_encodeDerivationRows definition (fun _ => ())
        (Store.empty : Store Unit (CertifiedPattern definition)) d
    exact ⟨encodeDerivationRows definition (fun _ => ()) d,
      rows_to_physical_observes definition hrun (Store.pop_push Store.empty () claim)⟩

/-- Inverse compilation and faithful data-level read-back for any checked chronological
proof graph: given `DerivationGraph.replay (ruleWitness definition) nodes = some cache`
and `root < nodes.length`, last-use placement compiles `nodes` into a `Layout.Row` stream
whose `readBackEmptyRows` recovers the exact same `InferenceChecker.Derivation` as
`replayCertifiedFrom`. -/
theorem checked_graph_to_layout_and_readBack {S O : Type} [DecidableEq S]
    (kind : Nat → S) {nodes : List (ProofNode O)} {root : Nat}
    {cache : Array Pattern} {claim : Pattern}
    (hreplay : DerivationGraph.replay (ruleWitness definition) nodes = some cache)
    (hroot : cache[root]? = some claim) :
    ∃ (p : Layout.Placement (ruleWitness definition) kind nodes root)
      (m u : Store S Pattern)
      (hrun : Layout.run (ruleWitness definition) Store.empty p.rows = some m)
      (hread : m.read (kind root, .take p.slot) = some (claim, u))
      (final : Array (CertifiedPattern definition)),
      replayCertifiedFrom definition #[] nodes = some final ∧
      final[root]? = some ⟨claim, readBackEmptyRows definition hrun hread⟩ := by
  have hlen : cache.size = nodes.length := by
    have hs := DerivationGraph.replayFrom_size (ruleWitness definition) hreplay
    simpa using hs
  have hlt : root < nodes.length := hlen ▸ (Array.getElem?_eq_some_iff.mp hroot).1
  obtain ⟨p⟩ := Layout.placement (ruleWitness definition) kind nodes root
    (CheckedProofSlice.earlier_replay (ruleWitness definition) nodes #[] cache hreplay) hlt
  obtain ⟨m, u, hrun, hread⟩ := (p.agrees (ruleWitness definition) claim).mpr ⟨cache, hreplay, hroot⟩
  have hmap : (replayCertifiedFrom definition #[] nodes).map (Array.map Sigma.fst) =
      DerivationGraph.replay (ruleWitness definition) nodes := by
    simpa [DerivationGraph.replay] using replayCertifiedFrom_map definition #[] nodes
  cases hcert : replayCertifiedFrom definition #[] nodes with
  | none =>
      rw [hcert] at hmap
      have : DerivationGraph.replay (ruleWitness definition) nodes = none := hmap.symm
      rw [hreplay] at this; cases this
  | some final =>
      rw [hcert] at hmap
      have hcmap : final.map Sigma.fst = cache := Option.some.inj (hmap.trans hreplay)
      have hroot' : (final.map Sigma.fst)[root]? = some claim := hcmap ▸ hroot
      rw [Array.getElem?_map] at hroot'
      cases hget : final[root]? with
      | none => simp [hget] at hroot'
      | some entry =>
          rcases entry with ⟨c, d⟩
          simp only [hget, Option.map_some, Option.some.injEq] at hroot'
          subst hroot'
          have hit : p.bank.read (kind root, .take p.slot) =
              some (p.index, Layout.clearAt p.bank (kind root, p.slot)) := by
            have old := p.found
            simp only [Layout.atSlot] at old
            simp [Store.read, Layout.clearAt, old]
          have hgetIdx : final[p.index.val]? = some ⟨c, d⟩ := by simpa [p.root_eq] using hget
          have heq := readBackEmptyRows_routes_eq_certified definition p.route hit hcert hgetIdx hrun hread
          exact ⟨p, m, u, hrun, hread, final, rfl, heq ▸ hget⟩

end RecordingEquivalence

/-! ## Section 4: Higher-order binder-scoped recorded equality (native binders) -/

section BinderScopedEquality

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.Nominal (Names AlphaEq)
open Mettapedia.GSLT.LanguageDef.QDagPresentation (ScopedSort LayoutTable LayoutTerm LayoutArgs
  StoreTagged empty_storeTagged)

variable {S : Signature} {T : LayoutTable S}

/-- A binder-scoped equality claim `Γ ⊢ lhs ≡ rhs : s` over native higher-order
`LayoutTerm`s with signature-level `LayoutTable T`. Binders stay completely native. -/
structure ScopedEqClaim (T : LayoutTable S) : Type where
  scope : ScopedSort S
  lhs : LayoutTerm T scope.1 scope.2
  rhs : LayoutTerm T scope.1 scope.2

/-- A scoped hypothetical equality sequent `Δ ▷ Γ ⊢ lhs ≡ rhs : s` explicitly separating
local hypothesis assumptions `hyps` from object binders `claim.scope.1 : Ctx S`. -/
structure HypScopedEq (T : LayoutTable S) : Type where
  hyps : List (ScopedEqClaim T)
  claim : ScopedEqClaim T

section DecEqScopedEq

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

def decEqScopedEqClaim (a b : ScopedEqClaim T) : Decidable (a = b) :=
  match a, b with
  | ⟨p₁, l₁, r₁⟩, ⟨p₂, l₂, r₂⟩ =>
      if hp : p₁ = p₂ then
        match p₂, l₂, r₂, hp with
        | _, l₂, r₂, rfl =>
            if hl : l₁ = l₂ then
              if hr : r₁ = r₂ then isTrue (by rw [hl, hr])
              else isFalse (fun h => by cases h; exact hr rfl)
            else isFalse (fun h => by cases h; exact hl rfl)
      else isFalse (fun h => by cases h; exact hp rfl)

instance : DecidableEq (ScopedEqClaim T) := decEqScopedEqClaim

def decEqHypScopedEq (a b : HypScopedEq T) : Decidable (a = b) :=
  match a, b with
  | ⟨h₁, c₁⟩, ⟨h₂, c₂⟩ =>
      if hh : h₁ = h₂ then
        if hc : c₁ = c₂ then isTrue (by rw [hh, hc])
        else isFalse (fun h => by cases h; exact hc rfl)
      else isFalse (fun h => by cases h; exact hh rfl)

instance : DecidableEq (HypScopedEq T) := decEqHypScopedEq

end DecEqScopedEq

/-- Ordered binder-scoped congruence premises for an operator's argument lists, keeping
the ambient local hypothesis list `hyps` separate from each argument's extended object
binder scope `bs ++ Γ`. -/
def eqPremises (hyps : List (ScopedEqClaim T)) :
    {as : List (MetaArity S)} → {Γ : Ctx S} →
    LayoutArgs T as Γ → LayoutArgs T as Γ → List (HypScopedEq T)
  | [], _, .nil, .nil => []
  | (bs, s) :: _, Γ, .cons hdL tlL, .cons hdR tlR =>
      ⟨hyps, ⟨(bs ++ Γ, s), hdL, hdR⟩⟩ :: eqPremises hyps tlL tlR

theorem eqPremises_scopes (hyps : List (ScopedEqClaim T)) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S}
      (argsL argsR : LayoutArgs T as Γ),
      (eqPremises hyps argsL argsR).map (fun j => j.claim.scope) =
        as.map (fun a => (a.1 ++ Γ, a.2))
  | [], _, .nil, .nil => rfl
  | _ :: _, _, .cons _ tlL, .cons _ tlR => congrArg _ (eqPremises_scopes hyps tlL tlR)

/-- Explicit recorded equality and conversion rules over binder-scoped `LayoutTerm`s,
with local hypothesis references (`hypRef`, `hypCut`) kept distinct from object binders
(`LayoutTerm.var` and `congr`'s extended `bs ++ Γ` scopes). -/
inductive ScopedEqRule (T : LayoutTable S) (baseEq : List (ScopedEqClaim T)) :
    List (HypScopedEq T) → HypScopedEq T → Prop where
  | hypRef {hyps : List (ScopedEqClaim T)} {index : Nat} {c : ScopedEqClaim T}
      (h : hyps[index]? = some c) :
      ScopedEqRule T baseEq [] ⟨hyps, c⟩
  | axiomStep {hyps : List (ScopedEqClaim T)} {index : Nat} {c : ScopedEqClaim T}
      (h : baseEq[index]? = some c) :
      ScopedEqRule T baseEq [] ⟨hyps, c⟩
  | refl (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
      (t : LayoutTerm T Γ s) :
      ScopedEqRule T baseEq [] ⟨hyps, ⟨(Γ, s), t, t⟩⟩
  | symm (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
      (a b : LayoutTerm T Γ s) :
      ScopedEqRule T baseEq [⟨hyps, ⟨(Γ, s), a, b⟩⟩] ⟨hyps, ⟨(Γ, s), b, a⟩⟩
  | trans (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
      (a b c : LayoutTerm T Γ s) :
      ScopedEqRule T baseEq
        [⟨hyps, ⟨(Γ, s), a, b⟩⟩, ⟨hyps, ⟨(Γ, s), b, c⟩⟩]
        ⟨hyps, ⟨(Γ, s), a, c⟩⟩
  | congr (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
      (op : S.Op s) (names : Names (T.layout op).slots)
      (argsL argsR : LayoutArgs T (S.arity op) Γ) :
      ScopedEqRule T baseEq (eqPremises hyps argsL argsR)
        ⟨hyps, ⟨(Γ, s), .app op names argsL, .app op names argsR⟩⟩
  | hypCut (hyps : List (ScopedEqClaim T)) (extra target : ScopedEqClaim T) :
      ScopedEqRule T baseEq [⟨hyps, extra⟩, ⟨extra :: hyps, target⟩] ⟨hyps, target⟩
  | alpha (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
      (op : S.Op s) (namesL namesR : Names (T.layout op).slots)
      (args : LayoutArgs T (S.arity op) Γ) :
      ScopedEqRule T baseEq []
        ⟨hyps, ⟨(Γ, s), .app op namesL args, .app op namesR args⟩⟩

/-- Logical witness for one binder-scoped recorded equality step. Contains zero physical
Q-DAG bank or stack addresses. -/
inductive ScopedEqWitness (T : LayoutTable S) : Type where
  | hypRef (hyps : List (ScopedEqClaim T)) (index : Nat)
  | axiomStep (hyps : List (ScopedEqClaim T)) (index : Nat)
  | refl (hyps : List (ScopedEqClaim T)) (Γ : Ctx S) (s : S.Srt) (term : LayoutTerm T Γ s)
  | symm (hyps : List (ScopedEqClaim T)) (Γ : Ctx S) (s : S.Srt)
  | trans (hyps : List (ScopedEqClaim T)) (Γ : Ctx S) (s : S.Srt)
  | congr (hyps : List (ScopedEqClaim T)) (Γ : Ctx S) (s : S.Srt)
      (op : S.Op s) (names : Names (T.layout op).slots)
  | hypCut (hyps : List (ScopedEqClaim T)) (extra : ScopedEqClaim T)
  | alpha (hyps : List (ScopedEqClaim T)) (Γ : Ctx S) (s : S.Srt)
      (op : S.Op s) (namesL namesR : Names (T.layout op).slots)
      (args : LayoutArgs T (S.arity op) Γ)

/-- Exact expected premise scoped-sort list for every `ScopedEqWitness` given the row's
conclusion scoped sort `conclSort` (including `.hypCut`, whose premises carry sorts
`[extra.scope, conclSort]`). -/
def ScopedEqWitness.argSorts (conclSort : ScopedSort S) : ScopedEqWitness T → List (ScopedSort S)
  | .hypRef _ _ | .axiomStep _ _ | .refl _ _ _ _ | .alpha _ _ _ _ _ _ _ => []
  | .symm _ Γ s => [(Γ, s)]
  | .trans _ Γ s => [(Γ, s), (Γ, s)]
  | .congr _ Γ _ op _ => (S.arity op).map fun a => (a.1 ++ Γ, a.2)
  | .hypCut _ extra => [extra.scope, conclSort]

section DecScopedEq

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

/-- Parse ordered binder-scoped congruence premises, verifying exact local hypotheses
and exact extended object-binder contexts `(bs ++ Γ, s)` at every argument position. -/
def readEqArgs? (hyps : List (ScopedEqClaim T)) :
    (as : List (MetaArity S)) → (Γ : Ctx S) → List (HypScopedEq T) →
    Option (LayoutArgs T as Γ × LayoutArgs T as Γ)
  | [], _, [] => some (.nil, .nil)
  | (bs, s) :: as, Γ, ⟨hyps', ⟨(Δ, t), hdL, hdR⟩⟩ :: rest =>
      if h : hyps' = hyps ∧ Δ = bs ++ Γ ∧ t = s then
        match hyps', Δ, t, hdL, hdR, h with
        | _, _, _, hdL, hdR, ⟨rfl, rfl, rfl⟩ =>
            (readEqArgs? hyps as Γ rest).map fun (tlL, tlR) => (.cons hdL tlL, .cons hdR tlR)
      else none
  | _, _, _ => none

theorem readEqArgs?_eqPremises (hyps : List (ScopedEqClaim T)) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (argsL argsR : LayoutArgs T as Γ),
      readEqArgs? hyps as Γ (eqPremises hyps argsL argsR) = some (argsL, argsR)
  | [], _, .nil, .nil => rfl
  | _ :: _, _, .cons _ tlL, .cons _ tlR => by
      simp only [eqPremises, readEqArgs?, and_self, ↓reduceDIte,
        readEqArgs?_eqPremises hyps tlL tlR, Option.map_some]

theorem eqPremises_of_readEqArgs?_eq_some (hyps : List (ScopedEqClaim T)) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} {ps : List (HypScopedEq T)}
      {argsL argsR : LayoutArgs T as Γ},
      readEqArgs? hyps as Γ ps = some (argsL, argsR) →
      ps = eqPremises hyps argsL argsR
  | [], _, [], .nil, .nil, _ => rfl
  | [], _, _ :: _, _, _, h | _ :: _, _, [], _, _, h => by simp [readEqArgs?] at h
  | (bs, s) :: as, Γ, ⟨hyps', ⟨(Δ, t), hdL, hdR⟩⟩ :: rest, argsL, argsR, h => by
      simp only [readEqArgs?] at h
      split at h
      · rename_i heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        obtain ⟨⟨tlL, tlR⟩, htl, hpair⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        rw [eqPremises, eqPremises_of_readEqArgs?_eq_some hyps' htl]
      · cases h

/-- Executable local evaluation of a binder-scoped recorded equality step. -/
def applyEqWitness (baseEq : List (ScopedEqClaim T))
    (w : ScopedEqWitness T) (premises : List (HypScopedEq T)) : Option (HypScopedEq T) :=
  match w with
  | .hypRef hyps idx =>
      if premises.isEmpty then (hyps[idx]?).map (HypScopedEq.mk hyps) else none
  | .axiomStep hyps idx =>
      if premises.isEmpty then (baseEq[idx]?).map (HypScopedEq.mk hyps) else none
  | .refl hyps Γ s t =>
      if premises.isEmpty then some ⟨hyps, ⟨(Γ, s), t, t⟩⟩ else none
  | .symm hyps Γ s =>
      match premises with
      | [⟨hyps', ⟨(Δ, t), a, b⟩⟩] =>
          if h : hyps' = hyps ∧ Δ = Γ ∧ t = s then
            match hyps', Δ, t, a, b, h with
            | _, _, _, a, b, ⟨rfl, rfl, rfl⟩ => some ⟨hyps, ⟨(Γ, s), b, a⟩⟩
          else none
      | _ => none
  | .trans hyps Γ s =>
      match premises with
      | [⟨hyps₁, ⟨(Δ₁, t₁), a, b⟩⟩, ⟨hyps₂, ⟨(Δ₂, t₂), b', c⟩⟩] =>
          if h : hyps₁ = hyps ∧ hyps₂ = hyps ∧ Δ₁ = Γ ∧ t₁ = s ∧ Δ₂ = Γ ∧ t₂ = s then
            match hyps₁, hyps₂, Δ₁, t₁, Δ₂, t₂, a, b, b', c, h with
            | _, _, _, _, _, _, a, b, b', c, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ =>
                if b = b' then some ⟨hyps, ⟨(Γ, s), a, c⟩⟩ else none
          else none
      | _ => none
  | .congr hyps Γ s op names =>
      (readEqArgs? hyps (S.arity op) Γ premises).map fun (argsL, argsR) =>
        ⟨hyps, ⟨(Γ, s), .app op names argsL, .app op names argsR⟩⟩
  | .hypCut hyps extra =>
      match premises with
      | [⟨hyps₁, extra'⟩, ⟨hyps₂, target⟩] =>
          if hyps₁ = hyps ∧ extra' = extra ∧ hyps₂ = extra :: hyps then
            some ⟨hyps, target⟩
          else none
      | _ => none
  | .alpha hyps Γ s op namesL namesR args =>
      if premises.isEmpty then
        some ⟨hyps, ⟨(Γ, s), .app op namesL args, .app op namesR args⟩⟩
      else none

/-- Exact `RuleWitness` connecting `ScopedEqWitness T` to `ScopedEqRule T baseEq`. -/
abbrev scopedEqWitness (T : LayoutTable S) (baseEq : List (ScopedEqClaim T)) :
    RuleWitness.{0, 0} (ScopedEqRule T baseEq) where
  W := ScopedEqWitness T
  isInstance w premises concl := decide (applyEqWitness baseEq w premises = some concl)
  sound w premises concl ok := by
    have h := of_decide_eq_true ok
    cases w with
    | hypRef hyps idx =>
        simp only [applyEqWitness] at h
        cases premises with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, Option.map_eq_some_iff] at h
            obtain ⟨c, hc, rfl⟩ := h
            exact .hypRef hc
        | cons _ _ => simp at h
    | axiomStep hyps idx =>
        simp only [applyEqWitness] at h
        cases premises with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, Option.map_eq_some_iff] at h
            obtain ⟨c, hc, rfl⟩ := h
            exact .axiomStep hc
        | cons _ _ => simp at h
    | refl hyps Γ s t =>
        simp only [applyEqWitness] at h
        cases premises with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
            subst h; exact .refl hyps t
        | cons _ _ => simp at h
    | symm hyps Γ s =>
        simp only [applyEqWitness] at h
        cases premises with
        | nil => cases h
        | cons p1 rest =>
            cases rest with
            | cons _ _ => cases h
            | nil =>
                rcases p1 with ⟨hyps', ⟨⟨Δ, t⟩, a, b⟩⟩
                dsimp only at h
                split at h
                · rename_i heq
                  rcases heq with ⟨rfl, rfl, rfl⟩
                  simp only [Option.some.injEq] at h
                  subst h
                  exact .symm hyps' a b
                · cases h
    | trans hyps Γ s =>
        simp only [applyEqWitness] at h
        cases premises with
        | nil => cases h
        | cons p1 rest1 =>
            cases rest1 with
            | nil => cases h
            | cons p2 rest2 =>
                cases rest2 with
                | cons _ _ => cases h
                | nil =>
                    rcases p1 with ⟨hyps₁, ⟨⟨Δ₁, t₁⟩, a, b⟩⟩
                    rcases p2 with ⟨hyps₂, ⟨⟨Δ₂, t₂⟩, b', c⟩⟩
                    dsimp only at h
                    split at h
                    · rename_i heq
                      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                      dsimp only at h
                      split at h
                      · rename_i hbb
                        subst hbb
                        simp only [Option.some.injEq] at h
                        subst h
                        exact .trans _ a b c
                      · cases h
                    · cases h
    | congr hyps Γ s op names =>
        simp only [applyEqWitness, Option.map_eq_some_iff] at h
        obtain ⟨⟨argsL, argsR⟩, hread, rfl⟩ := h
        rw [eqPremises_of_readEqArgs?_eq_some hyps hread]
        exact .congr hyps op names argsL argsR
    | hypCut hyps extra =>
        simp only [applyEqWitness] at h
        cases premises with
        | nil => cases h
        | cons p1 rest1 =>
            cases rest1 with
            | nil => cases h
            | cons p2 rest2 =>
                cases rest2 with
                | cons _ _ => cases h
                | nil =>
                    rcases p1 with ⟨hyps₁, extra'⟩
                    rcases p2 with ⟨hyps₂, target⟩
                    dsimp only at h
                    split at h
                    · rename_i heq
                      rcases heq with ⟨rfl, rfl, rfl⟩
                      simp only [Option.some.injEq] at h
                      subst h
                      exact .hypCut _ _ target
                    · cases h
    | alpha hyps Γ s op namesL namesR args =>
        simp only [applyEqWitness] at h
        cases premises with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
            subst h; exact .alpha hyps op namesL namesR args
        | cons _ _ => simp at h
  complete premises concl law := by
    cases law with
    | @hypRef hyps idx c hc =>
        exact ⟨.hypRef hyps idx, decide_eq_true (by simp [applyEqWitness, hc])⟩
    | @axiomStep hyps idx c hc =>
        exact ⟨.axiomStep hyps idx, decide_eq_true (by simp [applyEqWitness, hc])⟩
    | @refl hyps Γ s t =>
        exact ⟨.refl hyps Γ s t, decide_eq_true (by simp [applyEqWitness])⟩
    | @symm hyps Γ s a b =>
        exact ⟨.symm hyps Γ s, decide_eq_true (by simp [applyEqWitness])⟩
    | @trans hyps Γ s a b c =>
        exact ⟨.trans hyps Γ s, decide_eq_true (by simp [applyEqWitness])⟩
    | @congr hyps Γ s op names argsL argsR =>
        exact ⟨.congr hyps Γ s op names,
          decide_eq_true (by simp [applyEqWitness, readEqArgs?_eqPremises])⟩
    | @hypCut hyps extra target =>
        exact ⟨.hypCut hyps extra, decide_eq_true (by simp [applyEqWitness])⟩
    | @alpha hyps Γ s op namesL namesR args =>
        exact ⟨.alpha hyps Γ s op namesL namesR args,
          decide_eq_true (by simp [applyEqWitness])⟩

/-- Q-DAG equality store indexed directly by `QDagPresentation.ScopedSort S = Ctx S × S.Srt`. -/
abbrev EqStore (T : LayoutTable S) : Type := Store (ScopedSort S) (HypScopedEq T)

/-- Physical Q-DAG row for a binder-scoped recorded equality proof. -/
abbrev EqRow (T : LayoutTable S) : Type :=
  Layout.Row (ScopedSort S) (HypScopedEq T) (ScopedEqWitness T)

/-- Scope-tag check for a binder-scoped equality row: the output target cell matches
the claim's `ScopedSort`, and fetched operand port sorts match the witness's exact
expected argument scopes (including `.hypCut`). -/
def wellTaggedEqRow (r : EqRow T) : Bool :=
  (r.out.1 == r.claim.claim.scope) &&
  (r.args.map Prod.fst == r.op.argSorts r.claim.claim.scope)

def wellTaggedEqRows (rows : List (EqRow T)) : Bool :=
  rows.all wellTaggedEqRow

/-- Replay binder-scoped equality rows only after verifying every cell/port scope tag. -/
def runEqChecked (baseEq : List (ScopedEqClaim T)) (m : EqStore T) (rows : List (EqRow T)) :
    Option (EqStore T) :=
  if wellTaggedEqRows rows then Layout.run (scopedEqWitness T baseEq) m rows else none

/-- Exact Q-DAG authority for binder-scoped recorded equality over `EqStore T`. -/
theorem scopedEq_authority (baseEq : List (ScopedEqClaim T)) (m : EqStore T)
    (prior : Authority.Licensed (ScopedEqRule T baseEq) m.bank) (j : HypScopedEq T) :
    (∃ t : Authority.Proof (scopedEqWitness T baseEq) (ScopedSort S),
      Authority.evaluate (scopedEqWitness T baseEq) m t = some (j, m)) ↔
      Derives (ScopedEqRule T baseEq) j :=
  Authority.exact_at (scopedEqWitness T baseEq) (fun x => x.claim.scope) m prior j

omit [∀ s, DecidableEq (S.Op s)] in
private theorem eqStore_read_preserves_scoped {m u : EqStore T} {p : Port (ScopedSort S)}
    {a : HypScopedEq T}
    (ht : StoreTagged (fun j : HypScopedEq T => j.claim.scope) m)
    (hr : m.read p = some (a, u)) :
    StoreTagged (fun j : HypScopedEq T => j.claim.scope) u := by
  rcases p with ⟨s, act⟩
  cases act with
  | pop =>
      simp only [Store.read] at hr
      cases hst : m.stack s with
      | nil => simp [hst] at hr
      | cons x xs =>
          simp only [hst, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine ⟨fun q y hy => ?_, ht.2⟩
          by_cases hq : q = s
          · subst hq; simp only [Store.setStack, ↓reduceIte] at hy
            exact ht.1 q y (by simp [hst, hy])
          · simp only [Store.setStack, hq, ↓reduceIte] at hy
            exact ht.1 q y hy
  | borrow =>
      obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hr
      exact (Prod.mk.inj heq).2 ▸ ht
  | keep i =>
      obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hr
      exact (Prod.mk.inj heq).2 ▸ ht
  | take i =>
      obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨ht.1, fun q k y hy => ?_⟩
      by_cases hq : q = s
      · subst hq; simp only [Store.setBank, ↓reduceIte] at hy
        by_cases hk : i = k
        · subst hk; rw [Bank.released] at hy; cases hy
        · rw [Bank.release_other _ hk] at hy; exact ht.2 q k y hy
      · simp only [Store.setBank, hq, ↓reduceIte] at hy
        exact ht.2 q k y hy

omit [∀ s, DecidableEq (S.Op s)] in
private theorem eqStore_fetch_preserves_scoped {m u : EqStore T}
    {ps : List (Port (ScopedSort S))} {xs : List (HypScopedEq T)}
    (ht : StoreTagged (fun j : HypScopedEq T => j.claim.scope) m)
    (hf : m.fetch ps = some (xs, u)) :
    StoreTagged (fun j : HypScopedEq T => j.claim.scope) u := by
  induction ps generalizing m xs with
  | nil =>
      simp only [Store.fetch, Option.some.injEq, Prod.mk.injEq] at hf
      exact hf.2 ▸ ht
  | cons p ps ih =>
      simp only [Store.fetch] at hf
      cases hr : m.read p with
      | none => simp [hr] at hf
      | some pair =>
          rcases pair with ⟨x, n⟩
          simp only [hr, Bind.bind, Option.bind] at hf
          cases hf' : n.fetch ps with
          | none => simp [hf'] at hf
          | some pair' =>
              rcases pair' with ⟨ys, z⟩
              simp only [hf', Pure.pure, Option.some.injEq, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl⟩ := hf
              exact ih (eqStore_read_preserves_scoped ht hr) hf'

omit [∀ s, DecidableEq (S.Op s)] in
private theorem eqStore_write_preserves_scoped {m : EqStore T} {out : Target (ScopedSort S)}
    {a : HypScopedEq T}
    (ht : StoreTagged (fun j : HypScopedEq T => j.claim.scope) m)
    (htag : out.1 = a.claim.scope) :
    StoreTagged (fun j : HypScopedEq T => j.claim.scope) (m.write out a) := by
  rcases out with ⟨s, place⟩
  dsimp only at htag
  subst htag
  cases place with
  | push =>
      refine ⟨fun q y hy => ?_, ht.2⟩
      by_cases hq : q = a.claim.scope
      · subst hq; simp only [Store.write, Store.setStack, ↓reduceIte, List.mem_cons] at hy
        exact hy.elim (· ▸ rfl) (ht.1 _ y)
      · simp only [Store.write, Store.setStack, hq, ↓reduceIte] at hy
        exact ht.1 q y hy
  | save =>
      refine ⟨ht.1, fun q k y hy => ?_⟩
      by_cases hq : q = a.claim.scope
      · subst hq; simp only [Store.write, Store.setBank, ↓reduceIte] at hy
        by_cases hfree : Bank.firstFree (m.bank a.claim.scope) = k
        · subst hfree; rw [Bank.saved] at hy; cases hy; rfl
        · rw [Bank.untouched _ _ _ hfree] at hy; exact ht.2 _ k y hy
      · simp only [Store.write, Store.setBank, hq, ↓reduceIte] at hy
        exact ht.2 q k y hy
  | discard => exact ht

/-- Checked equality rows preserve `StoreTagged (fun j => j.claim.scope)`. -/
theorem runEqChecked_preserves_scoped {baseEq : List (ScopedEqClaim T)}
    {m m' : EqStore T} {rows : List (EqRow T)}
    (ht : StoreTagged (fun j : HypScopedEq T => j.claim.scope) m)
    (ok : runEqChecked baseEq m rows = some m') :
    StoreTagged (fun j : HypScopedEq T => j.claim.scope) m' := by
  unfold runEqChecked at ok
  split at ok
  · rename_i hwt
    induction rows generalizing m with
    | nil => simp only [Layout.run, Option.some.injEq] at ok; exact ok ▸ ht
    | cons r rs ih =>
        simp only [wellTaggedEqRows, List.all_cons, Bool.and_eq_true] at hwt
        have hout : r.out.1 = r.claim.claim.scope := by
          simp only [wellTaggedEqRow, Bool.and_eq_true, beq_iff_eq] at hwt
          exact hwt.1.1
        simp only [Layout.run] at ok
        cases hf : m.fetch r.args with
        | none => simp [hf] at ok
        | some pair =>
            rcases pair with ⟨xs, u⟩
            simp only [hf, Bind.bind, Option.bind] at ok
            split at ok
            · exact ih (eqStore_write_preserves_scoped (eqStore_fetch_preserves_scoped ht hf) hout) hwt.2 ok
            · cases ok
  · cases ok

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
private theorem mem_eqPremises_hyps (hyps : List (ScopedEqClaim T)) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S}
      (argsL argsR : LayoutArgs T as Γ) {p : HypScopedEq T},
      p ∈ eqPremises hyps argsL argsR → p.hyps = hyps
  | [], _, .nil, .nil, _, h => by cases h
  | _ :: _, _, .cons _ tlL, .cons _ tlR, p, h => by
      rcases List.mem_cons.mp h with rfl | htl
      · rfl
      · exact mem_eqPremises_hyps hyps tlL tlR htl

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
private theorem args_eraseLayout_eq_of_eqPremises (hyps : List (ScopedEqClaim T)) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S}
      (argsL argsR : LayoutArgs T as Γ),
      (∀ p ∈ eqPremises hyps argsL argsR, p.claim.lhs.eraseLayout = p.claim.rhs.eraseLayout) →
      argsL.eraseLayout = argsR.eraseLayout
  | [], _, .nil, .nil, _ => rfl
  | _ :: _, _, .cons hdL tlL, .cons hdR tlR, hall => by
      have hhd : hdL.eraseLayout = hdR.eraseLayout :=
        hall _ List.mem_cons_self
      have htl : tlL.eraseLayout = tlR.eraseLayout :=
        args_eraseLayout_eq_of_eqPremises hyps tlL tlR (fun p mp => hall p (List.mem_cons_of_mem _ mp))
      simp [LayoutArgs.eraseLayout, hhd, htl]

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
/-- Hypothetical core-erasure soundness for pure recorded equality (`baseEq = []`):
every derivable sequent `Δ ▷ Γ ⊢ lhs ≡ rhs` preserves core nameless erasure whenever
its hypotheses do. -/
theorem scopedEq_eraseLayout_hyp_sound {j : HypScopedEq T}
    (h : Derives (ScopedEqRule T []) j) :
    (∀ hyp ∈ j.hyps, hyp.lhs.eraseLayout = hyp.rhs.eraseLayout) →
    j.claim.lhs.eraseLayout = j.claim.rhs.eraseLayout := by
  refine Derives.least
    (fun x : HypScopedEq T =>
      (∀ hyp ∈ x.hyps, hyp.lhs.eraseLayout = hyp.rhs.eraseLayout) →
      x.claim.lhs.eraseLayout = x.claim.rhs.eraseLayout) ?_ h
  intro premises concl rule ih hhyps
  cases rule with
  | hypRef hget => exact hhyps _ (List.mem_of_getElem? hget)
  | axiomStep hget => simp at hget
  | refl _ _ => rfl
  | symm _ _ _ => exact (ih _ List.mem_cons_self hhyps).symm
  | trans _ _ _ _ =>
      exact (ih _ List.mem_cons_self hhyps).trans
        (ih _ (List.mem_cons_of_mem _ List.mem_cons_self) hhyps)
  | congr hyps op _ argsL argsR =>
      simp only [LayoutTerm.eraseLayout]
      exact congrArg (Term.op op)
        (args_eraseLayout_eq_of_eqPremises hyps argsL argsR fun p mp =>
          ih p mp (by rw [mem_eqPremises_hyps hyps argsL argsR mp]; exact hhyps))
  | hypCut hyps extra target =>
      have hextra := ih ⟨hyps, extra⟩ List.mem_cons_self hhyps
      refine ih ⟨extra :: hyps, target⟩ (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      intro hyp mhyp
      rcases List.mem_cons.mp mhyp with rfl | mtail
      · exact hextra
      · exact hhyps hyp mtail
  | alpha _ _ _ _ _ => rfl

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
/-- Closed core-erasure soundness for `hyps = []` and `baseEq = []`. -/
theorem scopedEq_eraseLayout_sound {c : ScopedEqClaim T}
    (h : Derives (ScopedEqRule T []) ⟨[], c⟩) :
    c.lhs.eraseLayout = c.rhs.eraseLayout :=
  scopedEq_eraseLayout_hyp_sound h (fun _ m => by cases m)

omit [∀ s, DecidableEq (S.Op s)] in
/-- Nominal alpha-equivalence soundness: any Q-DAG-verified pure recorded equality
between `DistinctScopes` terms produces `Nominal.AlphaEq` on their raw projections. -/
theorem scopedEq_alphaEq_sound {c : ScopedEqClaim T}
    (h : Derives (ScopedEqRule T []) ⟨[], c⟩)
    (ν : Names c.scope.1)
    (hdL : c.lhs.DistinctScopes ν) (hdR : c.rhs.DistinctScopes ν) :
    AlphaEq (c.lhs.toRaw ν) (c.rhs.toRaw ν) :=
  LayoutTerm.alphaEq_of_eraseLayout_eq ν hdL hdR (scopedEq_eraseLayout_sound h)

/-- Bridge to `Pattern`: any Q-DAG-verified pure recorded equality over a `LanguageDef.Source`'s
`LayoutTable` preserves `QDagPresentation.erasePattern`. -/
theorem scopedEq_erasePattern_sound {L : LanguageDef.Source}
    {TL : LayoutTable (BindingSyntax.signatureOf L)}
    {c : ScopedEqClaim TL}
    (h : Derives (ScopedEqRule TL []) ⟨[], c⟩) :
    QDagPresentation.erasePattern c.lhs = QDagPresentation.erasePattern c.rhs := by
  simp only [QDagPresentation.erasePattern, scopedEq_eraseLayout_sound h]

/-- Soundness of `runEqChecked` from `Store.empty`: any live judgment read from the
final store is derivable in `ScopedEqRule T baseEq`. -/
theorem runEqChecked_sound {baseEq : List (ScopedEqClaim T)}
    {rows : List (EqRow T)} {m' u : EqStore T} {p : Port (ScopedSort S)} {j : HypScopedEq T}
    (ok : runEqChecked baseEq Store.empty rows = some m')
    (hread : m'.read p = some (j, u)) :
    Derives (ScopedEqRule T baseEq) j := by
  unfold runEqChecked at ok
  split at ok
  · have hstep : ∀ {m₁ m₂ : EqStore T} {rs : List (EqRow T)},
        StoreIn (Derives (ScopedEqRule T baseEq)) m₁ →
        Layout.run (scopedEqWitness T baseEq) m₁ rs = some m₂ →
        StoreIn (Derives (ScopedEqRule T baseEq)) m₂ := by
      intro m₁ m₂ rs hm hrun
      induction rs generalizing m₁ with
      | nil => simp only [Layout.run, Option.some.injEq] at hrun; exact hrun ▸ hm
      | cons r rs ih =>
          simp only [Layout.run] at hrun
          cases hf : m₁.fetch r.args with
          | none => simp [hf] at hrun
          | some pair =>
              rcases pair with ⟨xs, n⟩
              simp only [hf, Bind.bind, Option.bind] at hrun
              split at hrun
              · rename_i hvalid
                have ⟨hxs, hn⟩ := hm.fetch hf
                have hrule := (scopedEqWitness T baseEq).sound r.op xs r.claim hvalid
                exact ih (hn.write (.node xs r.claim hrule hxs)) hrun
              · cases hrun
    exact ((hstep (StoreIn.empty _) ok).read hread).1
  · cases ok

end DecScopedEq
end BinderScopedEquality

/-! ## Section 5: Parametric linear DAG cost bound and exponential-sharing separation -/

section LinearCostAndSeparation

/-- Exact deterministic verification cost of a Q-DAG `Layout.Row` stream:
- `rowChecks`: number of rows checked,
- `portReads`: exact total storage port fetches across all rows,
- `storeWrites`: exact total store write/discard targets,
- `witnessWork`: cumulative cost of checking each rule/side-condition/conversion witness
  under an explicit caller-supplied cost model `checkCost` (making no unit-cost equality
  assumption). -/
structure VerificationCost where
  rowChecks : Nat
  portReads : Nat
  storeWrites : Nat
  witnessWork : Nat
  deriving DecidableEq, Repr

/-- Total physical stack/bank operations (`portReads + storeWrites`). -/
def VerificationCost.totalStoreOps (c : VerificationCost) : Nat :=
  c.portReads + c.storeWrites

/-- Sum of operand port counts across a row stream. -/
def totalPortReads {S J W : Type} (rows : List (Layout.Row S J W)) : Nat :=
  (rows.map fun r => r.args.length).sum

/-- Exact physical `QDag.Action` schedule generated by a `Layout.Row` stream. -/
def rowActions {S J W : Type} (r : Layout.Row S J W) : List (Action S J) :=
  r.args.map Action.input ++ [.output r.out r.claim]

def rowsActions {S J W : Type} (rows : List (Layout.Row S J W)) : List (Action S J) :=
  rows.flatMap rowActions

theorem rowsActions_length {S J W : Type} (rows : List (Layout.Row S J W)) :
    (rowsActions rows).length = totalPortReads rows + rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
      simp only [rowsActions, rowActions, totalPortReads, List.flatMap_cons, List.length_append,
        List.length_map, List.length_cons, List.length_nil, List.map_cons, List.sum_cons] at ih ⊢
      omega

section CostTheorems

variable {S J : Type} [DecidableEq S] {rules : List J → J → Prop}
variable (w : RuleWitness.{0, 0} rules)

/-- Instrumented deterministic Q-DAG verifier recording exact row checks, port reads,
store writes, and parametric witness-check work. -/
def runWithCost (checkCost : w.W → List J → J → Nat) (m : Store S J) :
    List (Layout.Row S J w.W) → Option (Store S J × VerificationCost)
  | [] => some (m, ⟨0, 0, 0, 0⟩)
  | r :: rs =>
      match m.fetch r.args with
      | none => none
      | some (xs, u) =>
          if w.isInstance r.op xs r.claim then
            match runWithCost checkCost (u.write r.out r.claim) rs with
            | none => none
            | some (z, rest) =>
                some (z, ⟨rest.rowChecks + 1,
                          r.args.length + rest.portReads,
                          rest.storeWrites + 1,
                          checkCost r.op xs r.claim + rest.witnessWork⟩)
          else none

/-- Total deterministic step counter measuring rows visited before halting (accepting or refusing). -/
def runStepsCount (m : Store S J) : List (Layout.Row S J w.W) → Nat
  | [] => 0
  | r :: rs =>
      match m.fetch r.args with
      | none => 1
      | some (xs, u) =>
          if w.isInstance r.op xs r.claim then
            1 + runStepsCount (u.write r.out r.claim) rs
          else 1

/-- Cook–Reckhow linear step upper bound: deterministic Q-DAG verification visits at most
`rows.length` rows, whether it accepts or refuses early. -/
theorem runStepsCount_le (m : Store S J) (rows : List (Layout.Row S J w.W)) :
    runStepsCount w m rows ≤ rows.length := by
  induction rows generalizing m with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
      simp only [runStepsCount, List.length_cons]
      cases hf : m.fetch r.args with
      | none => dsimp only; omega
      | some pair =>
          rcases pair with ⟨xs, u⟩
          dsimp only
          by_cases h : w.isInstance r.op xs r.claim = true
          · simp only [h, ↓reduceIte]
            have hle := ih (u.write r.out r.claim); omega
          · simp only [h, Bool.false_eq_true, ↓reduceIte]; omega

/-- Exact agreement between `runWithCost` and `Layout.run`, with exact linear counts
`rowChecks = m`, `portReads = P`, `storeWrites = m`, `totalStoreOps = P + m`. -/
theorem runWithCost_eq_some_iff (checkCost : w.W → List J → J → Nat)
    (m z : Store S J) (rows : List (Layout.Row S J w.W)) :
    (∃ cost, runWithCost w checkCost m rows = some (z, cost)) ↔
      Layout.run w m rows = some z := by
  induction rows generalizing m with
  | nil =>
      simp [runWithCost, Layout.run]
  | cons r rs ih =>
      simp only [runWithCost, Layout.run]
      cases hf : m.fetch r.args with
      | none => simp
      | some pair =>
          rcases pair with ⟨xs, u⟩
          simp only [Bind.bind, Option.bind]
          by_cases h : w.isInstance r.op xs r.claim = true
          · simp only [h, ↓reduceIte]
            constructor
            · rintro ⟨cost, hcost⟩
              cases hrec : runWithCost w checkCost (u.write r.out r.claim) rs with
              | none => simp [hrec] at hcost
              | some pair' =>
                  rcases pair' with ⟨z', rest⟩
                  simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hcost
                  obtain ⟨rfl, _⟩ := hcost
                  exact (ih (u.write r.out r.claim)).mp ⟨rest, hrec⟩
            · intro hok
              obtain ⟨rest, hrec⟩ := (ih (u.write r.out r.claim)).mpr hok
              exact ⟨⟨rest.rowChecks + 1, r.args.length + rest.portReads,
                rest.storeWrites + 1, checkCost r.op xs r.claim + rest.witnessWork⟩,
                by simp [hrec]⟩
          · simp [h]

/-- Exact linear cost accounting for every accepted Q-DAG verification run, plus parametric
witness-work bound whenever each step's check work is bounded by `B`. -/
theorem runWithCost_exact (checkCost : w.W → List J → J → Nat)
    {m z : Store S J} {rows : List (Layout.Row S J w.W)} {cost : VerificationCost}
    (ok : runWithCost w checkCost m rows = some (z, cost)) :
    Layout.run w m rows = some z ∧
    runStepsCount w m rows = rows.length ∧
    cost.rowChecks = rows.length ∧
    cost.portReads = totalPortReads rows ∧
    cost.storeWrites = rows.length ∧
    cost.totalStoreOps = totalPortReads rows + rows.length := by
  induction rows generalizing m cost with
  | nil =>
      simp only [runWithCost, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons r rs ih =>
      simp only [runWithCost] at ok
      cases hf : m.fetch r.args with
      | none => simp [hf] at ok
      | some pair =>
          rcases pair with ⟨xs, u⟩
          simp only [hf] at ok
          by_cases h : w.isInstance r.op xs r.claim = true
          · simp only [h, ↓reduceIte] at ok
            cases hrec : runWithCost w checkCost (u.write r.out r.claim) rs with
            | none => simp [hrec] at ok
            | some pair' =>
                rcases pair' with ⟨z', rest⟩
                simp only [hrec, Option.some.injEq, Prod.mk.injEq] at ok
                obtain ⟨rfl, rfl⟩ := ok
                obtain ⟨hrun, hsteps, hrc, hpr, hsw, _⟩ := ih hrec
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp [Layout.run, hf, h, hrun]
                · simp only [runStepsCount, hf, h, ↓reduceIte, hsteps, List.length_cons]; omega
                · simp only [hrc, List.length_cons]
                · simp only [totalPortReads, List.map_cons, List.sum_cons, hpr]
                · simp only [hsw, List.length_cons]
                · simp only [VerificationCost.totalStoreOps, totalPortReads, List.map_cons,
                    List.sum_cons, List.length_cons, hpr, hsw]
          · simp [h] at ok

/-- Parametric witness-work bound: if every executed rule/side-condition/conversion check
uses at most `B` work, then total witness work is at most `B * rows.length`. -/
theorem runWithCost_witnessWork_le (checkCost : w.W → List J → J → Nat) (B : Nat)
    (hbound : ∀ op xs c, checkCost op xs c ≤ B)
    {m z : Store S J} {rows : List (Layout.Row S J w.W)} {cost : VerificationCost}
    (ok : runWithCost w checkCost m rows = some (z, cost)) :
    cost.witnessWork ≤ B * rows.length := by
  induction rows generalizing m cost with
  | nil =>
      simp only [runWithCost, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨_, rfl⟩ := ok
      exact Nat.zero_le _
  | cons r rs ih =>
      simp only [runWithCost] at ok
      cases hf : m.fetch r.args with
      | none => simp [hf] at ok
      | some pair =>
          rcases pair with ⟨xs, u⟩
          simp only [hf] at ok
          by_cases h : w.isInstance r.op xs r.claim = true
          · simp only [h, ↓reduceIte] at ok
            cases hrec : runWithCost w checkCost (u.write r.out r.claim) rs with
            | none => simp [hrec] at ok
            | some pair' =>
                rcases pair' with ⟨z', rest⟩
                simp only [hrec, Option.some.injEq, Prod.mk.injEq] at ok
                obtain ⟨rfl, rfl⟩ := ok
                have h1 := hbound r.op xs r.claim
                have h2 := ih hrec
                simp only [List.length_cons, Nat.mul_succ]
                omega
          · simp [h] at ok

/-- Every accepted `Layout.run` realizes an exact `QDag.summarize` trace of length `P + m`
tracking exact stack and bank high-water marks. -/
theorem layout_run_summarize {m z : Store S J} {rows : List (Layout.Row S J w.W)}
    (ok : Layout.run w m rows = some z) :
    ∃ summary, summarize m (rowsActions rows) = some summary ∧
      summary.final = z ∧
      (∀ s, z.width s = max (m.width s) (summary.livePeak s)) := by
  have hadv : advance m (rowsActions rows) = some z := by
    induction rows generalizing m with
    | nil =>
        simp only [Layout.run, Option.some.injEq] at ok
        exact ok ▸ rfl
    | cons r rs ih =>
        simp only [Layout.run] at ok
        cases hf : m.fetch r.args with
        | none => simp [hf] at ok
        | some pair =>
            rcases pair with ⟨xs, u⟩
            simp only [hf, Bind.bind, Option.bind] at ok
            split at ok
            · rw [rowsActions, List.flatMap_cons, advance_append, rowActions, advance_append,
                advance_inputs, hf, Option.map_some, Option.bind_some]
              exact ih ok
            · cases ok
  rw [advance_eq, Option.map_eq_some_iff] at hadv
  obtain ⟨summary, hsum, hfin⟩ := hadv
  exact ⟨summary, hsum, hfin, fun s => by simpa [hfin] using high_water hsum s⟩

end CostTheorems

/-! ### Unfolded tree sizes and exponential-sharing separation witness -/

mutual

/-- Exact node count of an unfolded `InferenceChecker.Derivation` tree. -/
def derivationSize {definition : ValidatedCalculusLanguageDef} :
    {claim : Pattern} → InferenceChecker.Derivation definition claim → Nat
  | _, .byRule _ _ children => 1 + derivationListSize children

def derivationListSize {definition : ValidatedCalculusLanguageDef} :
    {premises : List Pattern} → DerivationList definition premises → Nat
  | _, .nil => 0
  | _, .cons hd tl => derivationSize hd + derivationListSize tl

end

mutual

/-- Exact node count of a raw proof tree (`RawProof`). -/
def rawProofSize : RawProof → Nat
  | .node _ children => 1 + rawProofListSize children

def rawProofListSize : List RawProof → Nat
  | [] => 0
  | p :: ps => rawProofSize p + rawProofListSize ps

end

mutual

/-- `derivationSize` equals `rawProofSize` of the derivation's erasure. -/
theorem derivationSize_eq_rawProofSize {definition : ValidatedCalculusLanguageDef} :
    ∀ {claim : Pattern} (d : InferenceChecker.Derivation definition claim),
      derivationSize d = rawProofSize d.erase
  | _, .byRule _ _ children => by
      simp [derivationSize, Derivation.erase, rawProofSize,
        derivationListSize_eq_rawProofListSize children]

theorem derivationListSize_eq_rawProofListSize {definition : ValidatedCalculusLanguageDef} :
    ∀ {premises : List Pattern} (ds : DerivationList definition premises),
      derivationListSize ds = rawProofListSize ds.erase
  | _, .nil => rfl
  | _, .cons hd tl => by
      simp [derivationListSize, DerivationList.erase, rawProofListSize,
        derivationSize_eq_rawProofSize hd, derivationListSize_eq_rawProofListSize tl]

end

/-! ### Validated binary-doubling calculus (`expCorpus`) -/

def judgmentChain (level src dst : Pattern) : Pattern :=
  .apply "Chain" [level, src, dst]

def expZeroConstructor : Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule :=
  { label := "Zero"
    category := "Level"
    params := []
    syntaxPattern := [] }

def expSuccConstructor : Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule :=
  { label := "Succ"
    category := "Level"
    params := [.simple "prev" (.base "Level")]
    syntaxPattern := [] }

def expCorpusLanguage : LanguageDef.Source :=
  { name := "qdag-doubling-corpus"
    types := [Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl.plain "Level"]
    terms := [expZeroConstructor, expSuccConstructor]
    equations := []
    rewrites := [] }

theorem expCorpusLanguage_validate : expCorpusLanguage.validate = [] := by
  apply LanguageDef.Source.validate_eq_nil_of_constructorOnly
  · rfl
  · rfl
  · decide
  · decide
  · simp [expCorpusLanguage, expZeroConstructor, expSuccConstructor,
      LanguageDef.Source.typeNames, Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl.plain]
  · simp [expCorpusLanguage, expZeroConstructor, expSuccConstructor,
      LanguageDef.Source.typeNames, Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl.plain,
      Mettapedia.OSLF.MeTTaIL.Syntax.TermParam.typeExpr,
      Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr.baseNames]
  · simp [expCorpusLanguage, expZeroConstructor, expSuccConstructor]

/-- Base rule pinned strictly at level `Zero`: no non-zero level can be derived in 1 step. -/
def expBaseRule : RuleSchema :=
  { id := ⟨"base"⟩
    metavariables := [("src", 0), ("dst", 0)]
    premises := []
    conclusion := judgmentChain (.apply "Zero" []) (.fvar "src") (.fvar "dst") }

/-- Doubling composition rule pinned strictly at `Succ(prev)` from two `prev`-level premises. -/
def expComposeRule : RuleSchema :=
  { id := ⟨"compose"⟩
    metavariables := [("prev", 0), ("src", 0), ("mid", 0), ("dst", 0)]
    premises :=
      [ judgmentChain (.fvar "prev") (.fvar "src") (.fvar "mid")
      , judgmentChain (.fvar "prev") (.fvar "mid") (.fvar "dst") ]
    conclusion := judgmentChain (.apply "Succ" [.fvar "prev"]) (.fvar "src") (.fvar "dst") }

def expCorpusDefinition : CalculusLanguageDef :=
  { toSource := expCorpusLanguage
    judgments := [judgmentDecl "Chain" 3]
    rules := [expBaseRule, expComposeRule] }

theorem expCorpusDefinition_valid : expCorpusDefinition.isValid = true := by
  simp [expCorpusDefinition, CalculusLanguageDef.isValid,
    CalculusLanguageDef.judgmentSignatureValid, CalculusLanguageDef.judgmentHeads,
    CalculusLanguageDef.hasValidLocalRules, CalculusLanguageDef.ruleIds,
    expCorpusLanguage, expZeroConstructor, expSuccConstructor,
    expBaseRule, expComposeRule, judgmentDecl, judgmentChain,
    RuleSchema.isValidIn, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, fixedConstructorsValid,
    languageHasConstructorArity, RuleSchema.isLocallyValid,
    RuleSchema.metavariableNames, RuleSchema.occurrences, RuleSchema.patterns,
    patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest,
    fixedConstructorListsValid,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead,
    Pattern.isWellScoped, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  decide

/-- Validated GSLT calculus with `Zero`-pinned base and `Succ(prev)`-pinned binary
composition rules over declared `Level` constructors `Zero` and `Succ`. -/
def expCorpus : ValidatedCalculusLanguageDef :=
  ⟨expCorpusDefinition, expCorpusDefinition_valid⟩

/-- Ground level pattern encoding depth `n : Nat`. -/
def expLevelPattern : Nat → Pattern
  | 0 => .apply "Zero" []
  | n + 1 => .apply "Succ" [expLevelPattern n]

theorem expLevelPattern_valid (n : Nat) :
    (expLevelPattern n).isGroundAt 0 = true ∧
    (expLevelPattern n).hasCanonicalBinderMetadata = true := by
  induction n with
  | zero =>
      simp [expLevelPattern, Pattern.isGroundAt, Pattern.isGroundListAt,
        Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  | succ n ih =>
      simp [expLevelPattern, Pattern.isGroundAt, Pattern.isGroundListAt,
        Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, ih.1, ih.2]

theorem expLevelPattern_injective {m n : Nat} (h : expLevelPattern m = expLevelPattern n) :
    m = n := by
  induction m generalizing n with
  | zero => cases n with | zero => rfl | succ _ => simp [expLevelPattern] at h
  | succ m ih =>
      cases n with
      | zero => simp [expLevelPattern] at h
      | succ n =>
          simp only [expLevelPattern, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at h
          exact congrArg Nat.succ (ih h)

def expClaim (n : Nat) : Pattern :=
  judgmentChain (expLevelPattern n) aData aData

def expBaseInst : RuleInstance :=
  { ruleId := ⟨"base"⟩, arguments := [aData, aData] }

def expComposeInst (n : Nat) : RuleInstance :=
  { ruleId := ⟨"compose"⟩, arguments := [expLevelPattern n, aData, aData, aData] }

theorem expBase_checkNode :
    checkNode expCorpus expBaseInst [] (expClaim 0) = true := by
  simp [checkNode, instantiateRule?, expCorpus, expCorpusDefinition, expBaseRule, expComposeRule,
    expBaseInst, expClaim, expLevelPattern, aData, judgmentChain,
    CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?,
    lookupArgumentAt?, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

theorem expCompose_checkNode (n : Nat) :
    checkNode expCorpus (expComposeInst n) [expClaim n, expClaim n] (expClaim (n + 1)) = true := by
  have ⟨hg0, hc0⟩ := expLevelPattern_valid n
  have ha : aData.isGroundAt 0 = true ∧ aData.hasCanonicalBinderMetadata = true := by
    simp [aData, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  simp [checkNode, instantiateRule?, expCorpus, expCorpusDefinition, expBaseRule, expComposeRule,
    expComposeInst, expClaim, expLevelPattern, judgmentChain,
    CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?,
    lookupArgumentAt?, hg0, hc0, ha.1, ha.2]

private theorem not_instantiates_apply_ne {formals arguments depth c₁ c₂ xs ys}
    (hne : c₁ ≠ c₂)
    (h : InstantiatesAt formals arguments depth (.apply c₁ xs) (.apply c₂ ys)) : False := by
  generalize he₁ : Pattern.apply c₁ xs = p₁ at h
  generalize he₂ : Pattern.apply c₂ ys = p₂ at h
  cases h <;> first | (cases he₁; cases he₂; exact hne rfl) | cases he₁

/-- **Unconditional tree-size invariant for `expCorpus`**: EVERY derivation of any
`Chain(expLevelPattern k, src, dst)` in `expCorpus` has exact tree size `2 ^ (k + 1) - 1`. -/
theorem expCorpus_every_derivation_size :
    ∀ (k : Nat) (src dst : Pattern)
      (d : InferenceChecker.Derivation expCorpus (judgmentChain (expLevelPattern k) src dst)),
      derivationSize d = 2 ^ (k + 1) - 1 := by
  intro k
  induction k with
  | zero =>
      intro src dst d
      cases d with
      | byRule inst app children =>
          obtain ⟨rule, hlookup, _, _, hpremInst, hconclInst⟩ := app
          have hmem : rule ∈ expCorpus.1.rules := List.mem_of_find?_eq_some hlookup
          simp only [expCorpus, expCorpusDefinition, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · cases hpremInst
            cases children
            rfl
          · simp only [expComposeRule, judgmentChain, expLevelPattern] at hconclInst
            cases hconclInst with
            | apply items =>
                cases items with
                | cons hhead _ => exact False.elim (not_instantiates_apply_ne (by decide) hhead)
  | succ k ih =>
      intro src dst d
      cases d with
      | byRule inst app children =>
          obtain ⟨rule, hlookup, _, _, hpremInst, hconclInst⟩ := app
          have hmem : rule ∈ expCorpus.1.rules := List.mem_of_find?_eq_some hlookup
          simp only [expCorpus, expCorpusDefinition, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · simp only [expBaseRule, judgmentChain, expLevelPattern] at hconclInst
            cases hconclInst with
            | apply items =>
                cases items with
                | cons hhead _ => exact False.elim (not_instantiates_apply_ne (by decide) hhead)
          · simp only [expComposeRule, judgmentChain, expLevelPattern] at hconclInst hpremInst
            cases hconclInst with
            | apply items =>
                cases items with
                | cons hsucc items1 =>
                    cases hsucc with
                    | apply succItems =>
                        cases succItems with
                        | cons hprev succNil =>
                            cases succNil
                            cases hprev with
                            | fvar hlookPrev =>
                                cases items1 with
                                | cons hsrc items2 =>
                                    cases hsrc with
                                    | fvar hlookSrc =>
                                        cases items2 with
                                        | cons hdst itemsNil =>
                                            cases hdst with
                                            | fvar hlookDst =>
                                                cases itemsNil
                                                cases hpremInst with
                                                | cons hp1 premRest1 =>
                                                    cases premRest1 with
                                                    | cons hp2 premNil =>
                                                        cases premNil
                                                        cases hp1 with
                                                        | apply p1Items =>
                                                            cases p1Items with
                                                            | cons p1Prev p1Rest1 =>
                                                                cases p1Prev with
                                                                | fvar hp1Prev =>
                                                                    cases p1Rest1 with
                                                                    | cons p1Src p1Rest2 =>
                                                                        cases p1Src with
                                                                        | fvar hp1Src =>
                                                                            cases p1Rest2 with
                                                                            | cons p1Mid p1Nil =>
                                                                                cases p1Mid with
                                                                                | fvar hp1Mid =>
                                                                                    cases p1Nil
                                                                                    cases hp2 with
                                                                                    | apply p2Items =>
                                                                                        cases p2Items with
                                                                                        | cons p2Prev p2Rest1 =>
                                                                                            cases p2Prev with
                                                                                            | fvar hp2Prev =>
                                                                                                cases p2Rest1 with
                                                                                                | cons p2Mid p2Rest2 =>
                                                                                                    cases p2Mid with
                                                                                                    | fvar hp2Mid =>
                                                                                                        cases p2Rest2 with
                                                                                                        | cons p2Dst p2Nil =>
                                                                                                            cases p2Dst with
                                                                                                            | fvar hp2Dst =>
                                                                                                                cases p2Nil
                                                                                                                have ePrev1 := Option.some.inj (hp1Prev.symm.trans hlookPrev)
                                                                                                                have ePrev2 := Option.some.inj (hp2Prev.symm.trans hlookPrev)
                                                                                                                have eSrc := Option.some.inj (hp1Src.symm.trans hlookSrc)
                                                                                                                have eDst := Option.some.inj (hp2Dst.symm.trans hlookDst)
                                                                                                                have eMid := Option.some.inj (hp2Mid.symm.trans hp1Mid)
                                                                                                                subst ePrev1; subst ePrev2; subst eSrc; subst eDst; subst eMid
                                                                                                                cases children with
                                                                                                                | cons d1 restC =>
                                                                                                                    cases restC with
                                                                                                                    | cons d2 nilC =>
                                                                                                                        cases nilC
                                                                                                                        have hs1 : derivationSize d1 = 2 ^ (k + 1) - 1 := ih _ _ d1
                                                                                                                        have hs2 : derivationSize d2 = 2 ^ (k + 1) - 1 := ih _ _ d2
                                                                                                                        simp only [derivationSize, derivationListSize]
                                                                                                                        rw [hs1, hs2]
                                                                                                                        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
                                                                                                                        have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
                                                                                                                          rw [Nat.pow_succ]; omega
                                                                                                                        omega

/-- Unconditional universal lower bound over EVERY `InferenceChecker.Derivation` of `expClaim k`. -/
theorem expClaim_every_derivation_size (k : Nat)
    (d : InferenceChecker.Derivation expCorpus (expClaim k)) :
    derivationSize d = 2 ^ (k + 1) - 1 ∧ 2 ^ k ≤ derivationSize d := by
  have hs : derivationSize d = 2 ^ (k + 1) - 1 :=
    expCorpus_every_derivation_size k aData aData d
  refine ⟨hs, ?_⟩
  rw [hs]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  omega

/-- Unconditional universal lower bound over EVERY accepted `RawProof` of `expClaim k`. -/
theorem expClaim_every_rawProof_size (k : Nat) (raw : RawProof)
    (ok : checkRaw expCorpus (expClaim k) raw = true) :
    rawProofSize raw = 2 ^ (k + 1) - 1 ∧ 2 ^ k ≤ rawProofSize raw := by
  obtain ⟨d, rfl⟩ := G2_checkRaw_iff_exists_derivation_erases_to.mp ok
  rw [← derivationSize_eq_rawProofSize d]
  exact expClaim_every_derivation_size k d

/-- Single doubling row at level `n`: fetches slot `0` twice (`KEEP 0`, then `TAKE 0`),
freeing slot `0` and immediately reusing slot `0` via `SAVE`. -/
def expComposeRow (n : Nat) : ProofRow Unit :=
  ⟨[((), .keep 0), ((), .take 0)], ((), .save), expComposeInst n, expClaim (n + 1)⟩

/-- Base row at level `0`: saves `expClaim 0` into slot `0`. -/
def expBaseRow : ProofRow Unit :=
  ⟨[], ((), .save), expBaseInst, expClaim 0⟩

/-- Shared Q-DAG doubling proof family of depth `k`: `k + 1` rows reusing a single bank slot. -/
def expRows : Nat → List (ProofRow Unit)
  | 0 => [expBaseRow]
  | k + 1 => expRows k ++ [expComposeRow k]

theorem expRows_length (k : Nat) : (expRows k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [expRows, ih]

theorem expRows_portReads (k : Nat) : totalPortReads (expRows k) = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [expRows, totalPortReads, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, expComposeRow, List.length_cons, List.length_nil]
      change totalPortReads (expRows k) + 2 = 2 * (k + 1)
      omega

/-- Canonical exponential-size unfolded derivation of `expClaim k`. -/
def expDerivation : (k : Nat) → InferenceChecker.Derivation expCorpus (expClaim k)
  | 0 => .byRule expBaseInst (G1_checkNode_iff_application.mp expBase_checkNode) .nil
  | k + 1 =>
      .byRule (expComposeInst k) (G1_checkNode_iff_application.mp (expCompose_checkNode k))
        (.cons (expDerivation k) (.cons (expDerivation k) .nil))

theorem expDerivation_size (k : Nat) :
    derivationSize (expDerivation k) = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [expDerivation, derivationSize, derivationListSize, ih]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; omega
      omega

theorem expDerivation_size_ge_pow (k : Nat) :
    2 ^ k ≤ derivationSize (expDerivation k) := by
  rw [expDerivation_size]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  omega

/-- Certified store state after executing `expRows k`: a single occupied slot `0`
holding `⟨expClaim k, expDerivation k⟩`. -/
def expCertStore (k : Nat) : Store Unit (CertifiedPattern expCorpus) :=
  (Store.empty : Store Unit (CertifiedPattern expCorpus)).write ((), .save)
    ⟨expClaim k, expDerivation k⟩

private theorem expCertStore_step (k : Nat) :
    runCertifiedRows expCorpus (expCertStore k) [expComposeRow k] = some (expCertStore (k + 1)) := by
  have hfetch : (expCertStore k).fetch [((), .keep 0), ((), .take 0)] =
      some ([⟨expClaim k, expDerivation k⟩, ⟨expClaim k, expDerivation k⟩],
        (expCertStore k).setBank () [none]) := by
    simp [expCertStore, Store.fetch, Store.read, Store.write, Store.setBank, Store.empty,
      Bank.save, Bank.lookup, Bank.release]
  have hcheck : checkNode expCorpus (expComposeInst k) [expClaim k, expClaim k] (expClaim (k + 1)) = true :=
    expCompose_checkNode k
  have hwrite : ((expCertStore k).setBank () [none]).write ((), .save)
      ⟨expClaim (k + 1),
        .byRule (expComposeInst k) (G1_checkNode_iff_application.mp hcheck)
          (derivationListOfCertified expCorpus
            [⟨expClaim k, expDerivation k⟩, ⟨expClaim k, expDerivation k⟩])⟩ =
      expCertStore (k + 1) := by
    simp only [expCertStore, expDerivation, derivationListOfCertified, Store.write, Store.setBank,
      Store.empty, Bank.save]
    rfl
  simp only [runCertifiedRows, expComposeRow, hfetch, List.map_cons, List.map_nil, hcheck, ↓reduceDIte]
  exact congrArg some hwrite

theorem runCertifiedRows_expRows (k : Nat) :
    runCertifiedRows expCorpus Store.empty (expRows k) = some (expCertStore k) := by
  induction k with
  | zero =>
      simp only [expRows, expBaseRow, runCertifiedRows, Store.fetch, List.map_nil,
        expBase_checkNode, ↓reduceDIte, Option.some.injEq]
      rfl
  | succ k ih =>
      rw [expRows, runCertifiedRows_append, ih, Option.bind_some]
      exact expCertStore_step k

theorem run_expRows (k : Nat) :
    Layout.run (ruleWitness expCorpus) Store.empty (expRows k) =
      some ((expCertStore k).map Sigma.fst) := by
  have h := runCertifiedRows_map expCorpus Store.empty (expRows k)
  rw [runCertifiedRows_expRows] at h
  exact h.symm

theorem read_expRows_final (k : Nat) :
    ((expCertStore k).map Sigma.fst).read ((), .take 0) =
      some (expClaim k, (Store.empty : Memory).setBank () [none]) := by
  simp only [expCertStore, Store.map, Store.write, Store.read, Store.setBank, Store.empty,
    Bank.save, Bank.map, Bank.lookup, Bank.release]
  rfl

private theorem summarize_append_unit (m : Store Unit Unit)
    (as bs : List (Action Unit Unit)) (z₁ z₂ : Summary Unit Unit)
    (h1 : summarize m as = some z₁) (h2 : summarize z₁.final bs = some z₂) :
    summarize m (as ++ bs) =
      some ⟨z₂.final, fun s => max (z₁.stackPeak s) (z₂.stackPeak s),
        fun s => max (z₁.livePeak s) (z₂.livePeak s)⟩ := by
  induction as generalizing m z₁ with
  | nil =>
      simp only [summarize, Option.some.injEq] at h1
      subst h1
      simp only [List.nil_append, h2, Option.some.injEq]
      cases z₂ with
      | mk fin sp lp =>
          simp only [Summary.mk.injEq, true_and]
          have hgeS : ∀ s, m.depth s ≤ sp s := by
            intro s
            cases bs with
            | nil => simp only [summarize, Option.some.injEq] at h2; cases h2; exact Nat.le_refl _
            | cons b bs' =>
                simp only [summarize, Bind.bind, Option.bind] at h2
                cases hb : b.step m with
                | none => simp [hb] at h2
                | some mid =>
                    simp only [hb] at h2
                    cases hs : summarize mid bs' with
                    | none => simp [hs] at h2
                    | some w =>
                        simp only [hs, Pure.pure, Option.some.injEq, Summary.prepend] at h2
                        cases h2; exact Nat.le_max_left _ _
          have hgeL : ∀ s, Bank.live (m.bank s) ≤ lp s := Summary.ge_initial h2
          exact ⟨funext fun s => (Nat.max_eq_right (hgeS s)).symm,
            funext fun s => (Nat.max_eq_right (hgeL s)).symm⟩
  | cons a as iha =>
      simp only [summarize, Bind.bind, Option.bind] at h1
      cases hstep : a.step m with
      | none => simp [hstep] at h1
      | some mid =>
          simp only [hstep] at h1
          cases hrest : summarize mid as with
          | none => simp [hrest] at h1
          | some u₁ =>
              simp only [hrest, Pure.pure, Option.some.injEq] at h1
              subst h1
              simp only [List.cons_append, summarize, hstep, Bind.bind, Option.bind,
                iha mid u₁ hrest h2, Pure.pure, Summary.prepend, Option.some.injEq]
              refine congrArg₂ (Summary.mk z₂.final) ?_ ?_
              · funext s; exact (Nat.max_assoc _ _ _).symm
              · funext s; exact (Nat.max_assoc _ _ _).symm

private theorem expRows_summarize_shape (k : Nat) :
    let sf : Store Unit Unit := (Store.empty : Store Unit Unit).setBank () [none]
    summarize (Store.empty : Store Unit Unit)
      ((rowsActions (expRows k) ++ [Action.input ((), .take 0)]).map (Action.map fun _ => ())) =
      some ⟨sf, fun _ => 0, fun _ => 1⟩ := by
  let u0 : Store Unit Unit := (Store.empty : Store Unit Unit).write ((), .save) ()
  let sf : Store Unit Unit := (Store.empty : Store Unit Unit).setBank () [none]
  have hstep_keep : Action.step u0 (.input ((), .keep 0)) = some u0 := by
    simp [Action.step, u0, Store.read, Store.write, Store.setBank, Store.empty, Bank.save, Bank.lookup]
  have hstep_take : Action.step u0 (.input ((), .take 0)) = some sf := by
    simp only [Action.step, u0, sf, Store.read, Store.write, Store.setBank, Store.empty,
      Bank.save, Bank.lookup, Bank.release]
    rfl
  have hstep_save : Action.step sf (.output ((), .save) ()) = some u0 := by
    simp only [Action.step, u0, sf, Store.write, Store.setBank, Store.empty, Bank.save]
    rfl
  have haux : ∀ n : Nat,
      summarize (Store.empty : Store Unit Unit)
        ((rowsActions (expRows n)).map (Action.map fun _ => ())) =
        some ⟨u0, fun _ => 0, fun _ => 1⟩ := by
    intro n
    induction n with
    | zero =>
        simp only [expRows, rowsActions, rowActions, expBaseRow, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_nil, List.nil_append, List.map_cons, Action.map, summarize,
          show Action.step (Store.empty : Store Unit Unit) (.output ((), .save) ()) = some u0 from rfl,
          Bind.bind, Option.bind, Pure.pure, Summary.prepend]
        apply congrArg some
        refine congrArg₂ (Summary.mk u0) ?_ ?_ <;> (funext u; cases u; rfl)
    | succ n ih =>
        have hsplit : (rowsActions (expRows (n + 1))).map (Action.map fun _ => ()) =
            (rowsActions (expRows n)).map (Action.map fun _ => ()) ++
            [.input ((), .keep 0), .input ((), .take 0), .output ((), .save) ()] := by
          simp [expRows, rowsActions, rowActions, expComposeRow, Action.map]
        rw [hsplit]
        have htail : summarize u0 [.input ((), .keep 0), .input ((), .take 0), .output ((), .save) ()] =
            some ⟨u0, fun _ => 0, fun _ => 1⟩ := by
          simp only [summarize, hstep_keep, hstep_take, hstep_save, Bind.bind, Option.bind,
            Pure.pure, Summary.prepend]
          apply congrArg some
          refine congrArg₂ (Summary.mk u0) ?_ ?_ <;> (funext u; cases u; rfl)
        rw [summarize_append_unit _ _ _ _ _ ih htail]
        apply congrArg some
        refine congrArg₂ (Summary.mk u0) ?_ ?_ <;> (funext u; cases u; rfl)
  have htakeSum : summarize u0 [.input ((), .take 0)] = some ⟨sf, fun _ => 0, fun _ => 1⟩ := by
    simp only [summarize, hstep_take, Bind.bind, Option.bind, Pure.pure, Summary.prepend]
    apply congrArg some
    refine congrArg₂ (Summary.mk sf) ?_ ?_ <;> (funext u; cases u; rfl)
  have hmapTail : ((rowsActions (expRows k) ++ [Action.input ((), .take 0)]).map (Action.map fun _ => ())) =
      (rowsActions (expRows k)).map (Action.map fun _ => ()) ++ [.input ((), .take 0)] := by
    simp [Action.map]
  rw [hmapTail, summarize_append_unit _ _ _ _ _ (haux k) htakeSum]
  apply congrArg some
  refine congrArg₂ (Summary.mk sf) ?_ ?_ <;> (funext u; cases u; rfl)

/-- **Unconditional exponential-sharing separation theorem (for arbitrary depth `k : Nat`
and arbitrary step-cost model `checkCost`)**:
`expRows k` has `k + 1` Q-DAG rows, executes deterministically in `k + 1` rule checks
and `3 * k + 1` total store ops with peak bank width `1 ≤ 2` (draining cleanly to `clear`),
while EVERY `InferenceChecker.Derivation` and EVERY accepted `RawProof` of `expClaim k`
MUST have exact tree size `2 ^ (k + 1) - 1 ≥ 2 ^ k`. -/
theorem exponential_sharing_separation (k : Nat)
    (checkCost : (ruleWitness expCorpus).W → List Pattern → Pattern → Nat) :
    (expRows k).length = k + 1 ∧
    (∃ cost,
      runWithCost (ruleWitness expCorpus) checkCost Store.empty (expRows k) =
        some (((expCertStore k).map Sigma.fst), cost) ∧
      cost.rowChecks = k + 1 ∧
      cost.portReads = 2 * k ∧
      cost.storeWrites = k + 1 ∧
      cost.totalStoreOps = 3 * k + 1) ∧
    (∃ z,
      summarize (Store.empty : Memory) (rowsActions (expRows k) ++ [Action.input ((), .take 0)]) = some z ∧
      z.livePeak () = 1 ∧ z.final.width () = 1 ∧ z.final.clear) ∧
    derivationSize (readBackEmptyRows expCorpus (run_expRows k) (read_expRows_final k)) =
      2 ^ (k + 1) - 1 ∧
    (∀ d : InferenceChecker.Derivation expCorpus (expClaim k),
      derivationSize d = 2 ^ (k + 1) - 1 ∧ 2 ^ k ≤ derivationSize d) ∧
    (∀ raw : RawProof, checkRaw expCorpus (expClaim k) raw = true →
      rawProofSize raw = 2 ^ (k + 1) - 1 ∧ 2 ^ k ≤ rawProofSize raw) := by
  obtain ⟨cost, hcost⟩ :=
    (runWithCost_eq_some_iff (ruleWitness expCorpus) checkCost
      Store.empty ((expCertStore k).map Sigma.fst) (expRows k)).mpr (run_expRows k)
  obtain ⟨_, _, hrc, hpr, hsw, htot⟩ := runWithCost_exact (ruleWitness expCorpus) _ hcost
  have hshape := expRows_summarize_shape k
  obtain ⟨z, hz, hfin, _, hpeak⟩ := (static_exact (Store.empty : Memory) _ _).mp hshape
  have hclr : ((Store.empty : Store Unit Unit).setBank () [none]).clear := by
    intro u; cases u; simp [Store.depth, Store.setBank, Store.empty, Bank.live]
  have hreadC : (expCertStore k).read ((), .take 0) =
      some (⟨expClaim k, expDerivation k⟩,
        (Store.empty : Store Unit (CertifiedPattern expCorpus)).setBank () [none]) := by
    simp only [expCertStore, Store.read, Store.write, Store.setBank, Store.empty,
      Bank.save, Bank.lookup, Bank.release]
    rfl
  have hrb : readBackEmptyRows expCorpus (run_expRows k) (read_expRows_final k) = expDerivation k :=
    readBackRows_eq expCorpus Store.empty (runCertifiedRows_expRows k) hreadC
      (run_expRows k) (read_expRows_final k)
  have hfinMap : z.final.map (fun _ : Pattern => ()) = (Store.empty : Store Unit Unit).setBank () [none] := hfin
  refine ⟨expRows_length k,
    ⟨cost, hcost, by rw [hrc, expRows_length], by rw [hpr, expRows_portReads],
      by rw [hsw, expRows_length], by rw [htot, expRows_portReads, expRows_length]; omega⟩,
    ⟨z, hz, by simp [hpeak], by rw [empty_high_water hz, hpeak],
      (Store.clear_map (fun _ : Pattern => ()) z.final).mp (by rw [hfinMap]; exact hclr)⟩,
    by rw [hrb]; exact expDerivation_size k,
    expClaim_every_derivation_size k,
    expClaim_every_rawProof_size k⟩

end LinearCostAndSeparation

/-! ## Section 6: Rich positive and negative separating controls -/

namespace Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.QDagPresentation (ScopedSort LayoutTerm LayoutArgs)

/-! ### Helper rule instances over `GSLTCalculus.Controls.corpus` -/

def edgeABInst : RuleInstance :=
  { ruleId := ⟨"edge"⟩, arguments := [theoryData, aData, bData] }

def edgeBCInst : RuleInstance :=
  { ruleId := ⟨"edge"⟩, arguments := [theoryData, bData, cData] }

def edgeAAInst : RuleInstance :=
  { ruleId := ⟨"edge"⟩, arguments := [theoryData, aData, aData] }

def edgeACInst : RuleInstance :=
  { ruleId := ⟨"edge"⟩, arguments := [theoryData, aData, cData] }

def factAInst : RuleInstance :=
  { ruleId := ⟨"fact"⟩, arguments := [theoryData, aData] }

def stepABCInst : RuleInstance :=
  { ruleId := ⟨"step"⟩, arguments := [theoryData, aData, bData, cData] }

def stepAACInst : RuleInstance :=
  { ruleId := ⟨"step"⟩, arguments := [theoryData, aData, aData, cData] }

def stepAAAInst : RuleInstance :=
  { ruleId := ⟨"step"⟩, arguments := [theoryData, aData, aData, aData] }

def edgeSort : SortKey := .headArity "Edge" 3
def pathSort : SortKey := .headArity "Path" 3
def factSort : SortKey := .headArity "Fact" 2

private theorem checkNode_edgeAB :
    checkNode corpus edgeABInst [] (judgmentEdge theoryData aData bData) = true := by
  simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
    edgeABInst, InferenceChecker.ruleId, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, bData, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

private theorem checkNode_edgeBC :
    checkNode corpus edgeBCInst [] (judgmentEdge theoryData bData cData) = true := by
  simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
    edgeBCInst, InferenceChecker.ruleId, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

private theorem checkNode_edgeAA :
    checkNode corpus edgeAAInst [] (judgmentEdge theoryData aData aData) = true := by
  simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
    edgeAAInst, InferenceChecker.ruleId, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

private theorem checkNode_edgeAC :
    checkNode corpus edgeACInst [] (judgmentEdge theoryData aData cData) = true := by
  simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
    edgeACInst, InferenceChecker.ruleId, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

private theorem checkNode_factA :
    checkNode corpus factAInst [] (judgmentFact theoryData aData) = true := by
  simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
    factAInst, InferenceChecker.ruleId, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

private theorem checkNode_stepABC :
    checkNode corpus stepABCInst
      [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
      (judgmentPath theoryData aData cData) = true := by
  simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
    stepABCInst, InferenceChecker.ruleId, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

private theorem checkNode_stepAAA :
    checkNode corpus stepAAAInst
      [judgmentEdge theoryData aData aData, judgmentEdge theoryData aData aData]
      (judgmentPath theoryData aData aData) = true := by
  simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
    stepAAAInst, InferenceChecker.ruleId, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

private theorem checkNode_stepABC_swapped :
    checkNode corpus stepABCInst
      [judgmentEdge theoryData bData cData, judgmentEdge theoryData aData bData]
      (judgmentPath theoryData aData cData) = false := by
  simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
    stepABCInst, InferenceChecker.ruleId, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

private theorem checkNode_stepAAC_wrongClaim :
    checkNode corpus stepAACInst
      [judgmentEdge theoryData aData aData, judgmentEdge theoryData aData cData]
      (judgmentPath theoryData aData bData) = false := by
  simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
    stepAACInst, InferenceChecker.ruleId, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

/-! ### Positive Controls -/

/-- Q-DAG proof tree for `Path(θ, A, C)` via `B` over `Store SortKey Pattern`. -/
def pathSortedTree : Component corpus SortKey :=
  .node pathSort (stepABCInst, judgmentPath theoryData aData cData)
    [ .node edgeSort (edgeABInst, judgmentEdge theoryData aData bData) []
    , .node edgeSort (edgeBCInst, judgmentEdge theoryData bData cData) [] ]

/-- Positive control 1: `path` over `GSLTCalculus.Controls.corpus` succeeds in multi-sorted
`Authority.evaluate`, reads back to the exact `stepProof` derivation, and induces both
sealed `KStep` and occurrence-store `Scoped.Physical.Runs` executions. -/
theorem corpus_path_qdag_positive :
    (∃ ok : Authority.evaluate (ruleWitness corpus) (Store.empty : SortedMemory) pathSortedTree =
        some (judgmentPath theoryData aData cData, Store.empty),
      (readBackEvaluate corpus (WitnessedBank.empty corpus SortKey) ok).erase = stepProof) ∧
    (∃ t : KStore (presentation corpus),
      Relation.ReflTransGen KStep ⟨[], []⟩ t ∧ judgmentPath theoryData aData cData ∈ t.thms) ∧
    (∃ rows : List (ProofRow SortKey),
      rows.all wellTaggedSortRow = true ∧
      ∃ m, Layout.run (ruleWitness corpus) Store.empty rows = some m ∧
        StoreSortTagged m ∧
        Scoped.Physical.Observes (flatImageOfRows corpus rows) []
          (judgmentPath theoryData aData cData)) := by
  let dEdgeAB : InferenceChecker.Derivation corpus (judgmentEdge theoryData aData bData) :=
    .byRule edgeABInst (G1_checkNode_iff_application.mp checkNode_edgeAB) .nil
  let dEdgeBC : InferenceChecker.Derivation corpus (judgmentEdge theoryData bData cData) :=
    .byRule edgeBCInst (G1_checkNode_iff_application.mp checkNode_edgeBC) .nil
  let dPath : InferenceChecker.Derivation corpus (judgmentPath theoryData aData cData) :=
    .byRule stepABCInst (G1_checkNode_iff_application.mp checkNode_stepABC)
      (.cons dEdgeAB (.cons dEdgeBC .nil))
  have htree : pathSortedTree = encodeDerivation corpus sortOfPattern dPath := rfl
  have heval : Authority.evaluate (ruleWitness corpus) (Store.empty : SortedMemory) pathSortedTree =
      some (judgmentPath theoryData aData cData, Store.empty) :=
    htree ▸ evaluate_encodeDerivation corpus sortOfPattern Store.empty dPath
  have herase : (readBackEvaluate corpus (WitnessedBank.empty corpus SortKey) heval).erase = stepProof := by
    have hrb := readBackEvaluate_encodeDerivation corpus sortOfPattern
      (WitnessedBank.empty corpus SortKey) dPath
    change (readBackEvaluate corpus (WitnessedBank.empty corpus SortKey)
      (evaluate_encodeDerivation corpus sortOfPattern Store.empty dPath)).erase = stepProof
    rw [hrb]
    rfl
  let rows : List (ProofRow SortKey) :=
    [ ⟨[], (edgeSort, .push), edgeBCInst, judgmentEdge theoryData bData cData⟩
    , ⟨[], (edgeSort, .push), edgeABInst, judgmentEdge theoryData aData bData⟩
    , ⟨[(edgeSort, .pop), (edgeSort, .pop)], (pathSort, .push), stepABCInst,
        judgmentPath theoryData aData cData⟩ ]
  have hwt : rows.all wellTaggedSortRow = true := by
    simp [rows, wellTaggedSortRow, edgeSort, pathSort, sortOfPattern, judgmentEdge, judgmentPath]
  have hrun : Layout.run (ruleWitness corpus) (Store.empty : SortedMemory) rows =
      some ((Store.empty : SortedMemory).write (pathSort, .push) (judgmentPath theoryData aData cData)) := by
    simp [rows, Layout.run, Store.fetch, Store.pop_push,
      checkNode_edgeAB, checkNode_edgeBC, checkNode_stepABC]
  have htag := run_preserves_sortTagged corpus empty_storeSortTagged hwt hrun
  have hobs := rows_to_physical_observes corpus hrun
    (Store.pop_push (Store.empty : SortedMemory) pathSort (judgmentPath theoryData aData cData))
  have hsealed := (recording_off_iff_recording_on corpus (judgmentPath theoryData aData cData)).mpr
    ((yields_iff corpus Store.empty (WitnessedBank.empty corpus Unit).licensed _).mpr
      GSLTCalculus.Controls.path_provable)
  exact ⟨⟨heval, herase⟩, hsealed, ⟨rows, hwt, _, hrun, htag, hobs⟩⟩

/-- Shared 2-row Q-DAG loop proof over `corpus`: `edge(θ, A, A)` saved to slot `0`,
fetched twice via `[KEEP 0, TAKE 0]` by `step(θ, A, A, A)`, then `SAVE` reuses slot `0`. -/
def loopSharedRows : List (ProofRow Unit) :=
  [ ⟨[], ((), .save), edgeAAInst, judgmentEdge theoryData aData aData⟩
  , ⟨[((), .keep 0), ((), .take 0)], ((), .save), stepAAAInst, judgmentPath theoryData aData aData⟩ ]

/-- Positive control 2: repeated-use `KEEP 0`, `TAKE 0`, then `SAVE` slot reuse at slot `0`
over `GSLTCalculus.Controls.corpus`, with exact peak bank width `1` and data-level read-back. -/
theorem corpus_loop_shared_reuse_positive :
    ∃ (m u : Memory)
      (hrun : Layout.run (ruleWitness corpus) Store.empty loopSharedRows = some m)
      (hread : m.read ((), .take 0) = some (judgmentPath theoryData aData aData, u)),
      (readBackEmptyRows corpus hrun hread).erase =
        .node stepAAAInst [.node edgeAAInst [], .node edgeAAInst []] ∧
      ∃ z, summarize (Store.empty : Memory) (rowsActions loopSharedRows ++ [Action.input ((), .take 0)]) = some z ∧
        z.livePeak () = 1 ∧ z.final.width () = 1 ∧ z.final.clear := by
  let dEdge : InferenceChecker.Derivation corpus (judgmentEdge theoryData aData aData) :=
    .byRule edgeAAInst (G1_checkNode_iff_application.mp checkNode_edgeAA) .nil
  let dLoop : InferenceChecker.Derivation corpus (judgmentPath theoryData aData aData) :=
    .byRule stepAAAInst (G1_checkNode_iff_application.mp checkNode_stepAAA)
      (.cons dEdge (.cons dEdge .nil))
  let M0 : Store Unit (CertifiedPattern corpus) :=
    (Store.empty : Store Unit (CertifiedPattern corpus)).write ((), .save) ⟨_, dEdge⟩
  let M1 : Store Unit (CertifiedPattern corpus) :=
    (Store.empty : Store Unit (CertifiedPattern corpus)).write ((), .save) ⟨_, dLoop⟩
  have hstep0 : runCertifiedRows corpus Store.empty
      [⟨[], ((), .save), edgeAAInst, judgmentEdge theoryData aData aData⟩] = some M0 := by
    simp only [runCertifiedRows, Store.fetch, List.map_nil, checkNode_edgeAA, ↓reduceDIte]
    rfl
  have hfC : M0.fetch [((), .keep 0), ((), .take 0)] =
      some ([⟨_, dEdge⟩, ⟨_, dEdge⟩],
        (Store.empty : Store Unit (CertifiedPattern corpus)).setBank () [none]) := by
    simp only [M0, Store.fetch, Store.read, Store.write, Store.setBank, Store.empty,
      Bank.save, Bank.lookup, Bank.release]
    rfl
  have hstep1 : runCertifiedRows corpus M0
      [⟨[((), .keep 0), ((), .take 0)], ((), .save), stepAAAInst, judgmentPath theoryData aData aData⟩] =
      some M1 := by
    simp only [runCertifiedRows, hfC, List.map_cons, List.map_nil, checkNode_stepAAA, ↓reduceDIte]
    simp only [M1, dLoop, derivationListOfCertified, Store.write, Store.setBank, Store.empty, Bank.save]
    rfl
  have hrunC : runCertifiedRows corpus Store.empty loopSharedRows = some M1 := by
    change runCertifiedRows corpus Store.empty
      ([⟨[], ((), .save), edgeAAInst, judgmentEdge theoryData aData aData⟩] ++
       [⟨[((), .keep 0), ((), .take 0)], ((), .save), stepAAAInst, judgmentPath theoryData aData aData⟩]) =
      some M1
    rw [runCertifiedRows_append, hstep0, Option.bind_some, hstep1]
  have hrun : Layout.run (ruleWitness corpus) Store.empty loopSharedRows = some (M1.map Sigma.fst) := by
    have h := runCertifiedRows_map corpus Store.empty loopSharedRows
    rw [hrunC] at h
    exact h.symm
  have hreadC : M1.read ((), .take 0) =
      some (⟨_, dLoop⟩, (Store.empty : Store Unit (CertifiedPattern corpus)).setBank () [none]) := by
    simp only [M1, Store.read, Store.write, Store.setBank, Store.empty, Bank.save, Bank.lookup,
      Bank.release]
    rfl
  have hread : (M1.map Sigma.fst).read ((), .take 0) =
      some (judgmentPath theoryData aData aData, (Store.empty : Memory).setBank () [none]) := by
    rw [Store.read_map, hreadC]; rfl
  have hrb := readBackRows_eq corpus Store.empty hrunC hreadC hrun hread
  let u0 : Store Unit Unit := (Store.empty : Store Unit Unit).write ((), .save) ()
  let sf : Store Unit Unit := (Store.empty : Store Unit Unit).setBank () [none]
  have hshape : summarize (Store.empty : Memory).shape
      ((rowsActions loopSharedRows ++ [Action.input ((), .take 0)]).map (Action.map fun _ => ())) =
      some ⟨sf, fun _ => 0, fun _ => 1⟩ := by
    have h1 : Action.step u0 (.input ((), .keep 0)) = some u0 := by
      simp [Action.step, u0, Store.read, Store.write, Store.setBank, Store.empty, Bank.save, Bank.lookup]
    have h2 : Action.step u0 (.input ((), .take 0)) = some sf := by
      simp only [Action.step, u0, sf, Store.read, Store.write, Store.setBank, Store.empty,
        Bank.save, Bank.lookup, Bank.release]
      rfl
    have h3 : Action.step sf (.output ((), .save) ()) = some u0 := by
      simp only [Action.step, u0, sf, Store.write, Store.setBank, Store.empty, Bank.save]
      rfl
    change summarize (Store.empty : Store Unit Unit)
      [.output ((), .save) (), .input ((), .keep 0), .input ((), .take 0),
       .output ((), .save) (), .input ((), .take 0)] =
      some ⟨sf, fun _ => 0, fun _ => 1⟩
    simp only [summarize,
      show Action.step (Store.empty : Store Unit Unit) (.output ((), .save) ()) = some u0 from rfl,
      h1, h2, h3, Bind.bind, Option.bind, Pure.pure, Summary.prepend]
    apply congrArg some
    refine congrArg₂ (Summary.mk sf) ?_ ?_ <;> (funext u; cases u; rfl)
  obtain ⟨z, hz, hfin, _, hpeak⟩ := (static_exact (Store.empty : Memory) _ _).mp hshape
  have hclr : sf.clear := by intro u; cases u; simp [sf, Store.depth, Store.setBank, Store.empty, Bank.live]
  have hfinMap : z.final.map (fun _ : Pattern => ()) = sf := hfin
  exact ⟨M1.map Sigma.fst, _, hrun, hread,
    by change (readBackRows corpus Store.empty hrun hread).erase = _; rw [hrb]; rfl,
    z, hz, by simp [hpeak], by rw [empty_high_water hz, hpeak],
    (Store.clear_map (fun _ : Pattern => ()) z.final).mp (by rw [hfinMap]; exact hclr)⟩

/-- Positive control 3: checked-slice compaction drops the unused `fact` node from a
3-node chronological `corpus` proof graph and compiles the exact 2-node slice (`dst.length = 2`,
`k = 1`, `p.rows.length = 2`) into a drained last-use Q-DAG stream. -/
theorem corpus_slice_compaction_positive :
    let src : List (ProofNode Unit) :=
      [ ⟨judgmentFact theoryData aData, factAInst, [], ()⟩
      , ⟨judgmentEdge theoryData aData aData, edgeAAInst, [], ()⟩
      , ⟨judgmentPath theoryData aData aData, stepAAAInst, [1, 1], ()⟩ ]
    ∃ (dst : List (ProofNode Unit)) (k : Nat)
      (p : Layout.Placement (ruleWitness corpus) (fun _ => ()) dst k),
      CheckedProofSlice.exportRoot (ruleWitness corpus) src 2 = some (dst, k) ∧
      dst.length = 2 ∧ k = 1 ∧ p.rows.length = 2 ∧
      (∀ q, Layout.atSlot (Layout.clearAt p.bank ((), p.slot)) q = none) ∧
      ∃ m u, Layout.run (ruleWitness corpus) Store.empty p.rows = some m ∧
        m.read ((), .take p.slot) = some (judgmentPath theoryData aData aData, u) := by
  intro src
  have hrep : DerivationGraph.replay (ruleWitness corpus) src =
      some #[judgmentFact theoryData aData, judgmentEdge theoryData aData aData,
        judgmentPath theoryData aData aData] := by
    simp [src, DerivationGraph.replay, DerivationGraph.replayFrom, DerivationGraph.Node.replay,
      DerivationGraph.lookupPremises, checkNode_factA, checkNode_edgeAA,
      checkNode_stepAAA]
  obtain ⟨dst, k, p, hexp, hdrain, hrun⟩ :=
    (checked_slice_iff corpus (fun _ => ()) src 2 (judgmentPath theoryData aData aData)).mp
      ⟨_, hrep, rfl⟩
  have hlive : CheckedProofSlice.live {2} 0 src = {1, 2} := by decide
  have hexpExact : CheckedProofSlice.exportRoot (ruleWitness corpus) src 2 =
      some ([ ⟨judgmentEdge theoryData aData aData, edgeAAInst, [], ()⟩
            , ⟨judgmentPath theoryData aData aData, stepAAAInst, [0, 0], ()⟩ ], 1) := by
    unfold CheckedProofSlice.exportRoot CheckedProofSlice.slice
    rw [hlive]
    change (DerivationGraph.replay (ruleWitness corpus) src).bind _ = _
    rw [hrep]
    simp [src, CheckedProofSlice.emit, CheckedProofSlice.relocate]
  have hpair := Option.some.inj (hexp.symm.trans hexpExact)
  obtain ⟨hdstEq, hkEq⟩ := Prod.mk.inj hpair
  have hlen : dst.length = 2 := by rw [hdstEq]; rfl
  have hrowsLen : p.rows.length = 2 := by
    have hr := QDagPresentation.routes_length p.route
    rw [hr, hlen]
  exact ⟨dst, k, p, hexp, hlen, hkEq, hrowsLen, hdrain, hrun⟩

/-- Positive control 4: concrete exponential-sharing witness at `k = 4` for arbitrary
`checkCost` (`5` Q-DAG rows, `5` rule checks, `13` total store ops, peak bank width `1 ≤ 2`,
while EVERY `Derivation` and EVERY accepted `RawProof` of `expClaim 4` has size `31 ≥ 16`). -/
theorem exp_sharing_k4_positive
    (checkCost : (ruleWitness expCorpus).W → List Pattern → Pattern → Nat) :
    (expRows 4).length = 5 ∧
    (∃ cost,
      runWithCost (ruleWitness expCorpus) checkCost Store.empty (expRows 4) =
        some (((expCertStore 4).map Sigma.fst), cost) ∧
      cost.rowChecks = 5 ∧ cost.portReads = 8 ∧ cost.storeWrites = 5 ∧ cost.totalStoreOps = 13) ∧
    (∃ z,
      summarize (Store.empty : Memory) (rowsActions (expRows 4) ++ [Action.input ((), .take 0)]) = some z ∧
      z.livePeak () = 1 ∧ z.final.width () = 1 ∧ z.final.clear) ∧
    (∀ d : InferenceChecker.Derivation expCorpus (expClaim 4),
      derivationSize d = 31 ∧ 16 ≤ derivationSize d) ∧
    (∀ raw : RawProof, checkRaw expCorpus (expClaim 4) raw = true →
      rawProofSize raw = 31 ∧ 16 ≤ rawProofSize raw) := by
  obtain ⟨h1, h2, h3, _, h4, h5⟩ := exponential_sharing_separation 4 checkCost
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Higher-order binder-scoped recorded equality & hyp-vs-binder controls -/

open Mettapedia.GSLT.LanguageDef.QDagPresentation.Controls (T bodyVar bodyVac jointTerm)
open Mettapedia.GSLT.LanguageDef.BindingLayout.Controls (expr joint)

abbrev eqSortClosed : ScopedSort QDagPresentation.Controls.S := ([], expr)
abbrev eqSortBound : ScopedSort QDagPresentation.Controls.S := ([expr], expr)

def eqVarRefl : ScopedEqClaim T := ⟨eqSortBound, bodyVar, bodyVar⟩
def eqVacRefl : ScopedEqClaim T := ⟨eqSortBound, bodyVac, bodyVac⟩
def eqJoint42Refl : ScopedEqClaim T := ⟨eqSortClosed, jointTerm 42, jointTerm 42⟩
def eqJoint42To108 : ScopedEqClaim T := ⟨eqSortClosed, jointTerm 42, jointTerm 108⟩

/-- Shared Q-DAG recorded equality proof over native higher-order binders:
1. `refl` on object bound variable `bodyVar` at scope `[expr]`,
2. `refl` on `bodyVac` at scope `[expr]`,
3. `congr` through the shared-binder operator `joint.op` (extending `[]` to `[expr]`),
4. `alpha` renaming `jointTerm 42 ≡ jointTerm 108`,
5. `trans` composing `jointTerm 42 ≡ jointTerm 42` with `jointTerm 42 ≡ jointTerm 108`. -/
def scopedEqDemoRows : List (EqRow T) :=
  [ ⟨[], (eqSortBound, .save), .refl [] [expr] expr bodyVar, ⟨[], eqVarRefl⟩⟩
  , ⟨[], (eqSortBound, .save), .refl [] [expr] expr bodyVac, ⟨[], eqVacRefl⟩⟩
  , ⟨[(eqSortBound, .take 0), (eqSortBound, .take 1)], (eqSortClosed, .save),
      .congr [] [] expr joint.op (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil)),
      ⟨[], eqJoint42Refl⟩⟩
  , ⟨[], (eqSortClosed, .push),
      .alpha [] [] expr joint.op
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 108 .nil))
        (.cons bodyVar (.cons bodyVac .nil)),
      ⟨[], eqJoint42To108⟩⟩
  , ⟨[(eqSortClosed, .take 0), (eqSortClosed, .pop)], (eqSortClosed, .push),
      .trans [] [] expr, ⟨[], eqJoint42To108⟩⟩ ]

/-- Positive control 5: concrete binder-scoped recorded equality Q-DAG proof over native
binders (`QDagPresentation.Controls.T`), yielding `Nominal.AlphaEq` without flattening. -/
theorem scoped_eq_binder_congr_alpha_positive :
    ∃ m u, runEqChecked (T := T) [] Store.empty scopedEqDemoRows = some m ∧
      m.read (eqSortClosed, .pop) = some (⟨[], eqJoint42To108⟩, u) ∧
      Mettapedia.OSLF.Binding.Nominal.AlphaEq ((jointTerm 42).toRaw .nil) ((jointTerm 108).toRaw .nil) := by
  have hwt : wellTaggedEqRows scopedEqDemoRows = true := by
    simp [wellTaggedEqRows, wellTaggedEqRow, scopedEqDemoRows, ScopedEqWitness.argSorts,
      eqSortBound, eqSortClosed, eqVarRefl, eqVacRefl, eqJoint42Refl, eqJoint42To108,
      joint, expr, Mettapedia.GSLT.LanguageDef.BindingLayout.Controls.pair]
  have hw0 : (scopedEqWitness T []).isInstance (.refl [] [expr] expr bodyVar) [] ⟨[], eqVarRefl⟩ = true :=
    decide_eq_true rfl
  have hw1 : (scopedEqWitness T []).isInstance (.refl [] [expr] expr bodyVac) [] ⟨[], eqVacRefl⟩ = true :=
    decide_eq_true rfl
  have hw2 : (scopedEqWitness T []).isInstance
      (.congr [] [] expr joint.op
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil)))
      [⟨[], eqVarRefl⟩, ⟨[], eqVacRefl⟩] ⟨[], eqJoint42Refl⟩ = true :=
    decide_eq_true (by
      simp [applyEqWitness, readEqArgs?, eqVarRefl, eqVacRefl, eqJoint42Refl, jointTerm,
        eqSortBound, eqSortClosed, joint, expr, Mettapedia.GSLT.LanguageDef.BindingLayout.Controls.pair])
  have hw3 : (scopedEqWitness T []).isInstance
      (.alpha [] [] expr joint.op
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 108 .nil))
        (.cons bodyVar (.cons bodyVac .nil)))
      [] ⟨[], eqJoint42To108⟩ = true :=
    decide_eq_true (by simp [applyEqWitness, eqJoint42To108, jointTerm, eqSortClosed])
  have hw4 : (scopedEqWitness T []).isInstance (.trans [] [] expr)
      [⟨[], eqJoint42Refl⟩, ⟨[], eqJoint42To108⟩] ⟨[], eqJoint42To108⟩ = true :=
    decide_eq_true (by simp [applyEqWitness, eqJoint42Refl, eqJoint42To108, eqSortClosed])
  have hne : eqSortClosed ≠ eqSortBound := by decide
  let s1 : EqStore T := (Store.empty : EqStore T).write (eqSortBound, .save) ⟨[], eqVarRefl⟩
  let s2 : EqStore T := s1.write (eqSortBound, .save) ⟨[], eqVacRefl⟩
  let s2' : EqStore T := (Store.empty : EqStore T).setBank eqSortBound [none, none]
  let s3 : EqStore T := s2'.write (eqSortClosed, .save) ⟨[], eqJoint42Refl⟩
  let s4 : EqStore T := s3.write (eqSortClosed, .push) ⟨[], eqJoint42To108⟩
  let s4' : EqStore T := s2'.setBank eqSortClosed [none]
  let s5 : EqStore T := s4'.write (eqSortClosed, .push) ⟨[], eqJoint42To108⟩
  have hf2 : s2.fetch [(eqSortBound, .take 0), (eqSortBound, .take 1)] =
      some ([⟨[], eqVarRefl⟩, ⟨[], eqVacRefl⟩], s2') := by
    simp [s2, s1, s2', Store.fetch, Store.read, Store.write, Store.setBank, Store.empty,
      Bank.save, Bank.lookup, Bank.release]
    funext k; by_cases hk : k = eqSortBound <;> simp [hk]
  have hf4 : s4.fetch [(eqSortClosed, .take 0), (eqSortClosed, .pop)] =
      some ([⟨[], eqJoint42Refl⟩, ⟨[], eqJoint42To108⟩], s4') := by
    simp [s4, s3, s4', s2', Store.fetch, Store.read, Store.write, Store.setBank, Store.setStack,
      Store.empty, Bank.save, Bank.lookup, Bank.release, hne]
    constructor
    · funext k; by_cases hk : k = eqSortClosed <;> simp [hk]
    · funext k; by_cases hk : k = eqSortClosed <;> simp [hk]
  have hstep : ∀ (m u : EqStore T) (r : EqRow T) (rs : List (EqRow T)) (xs : List (HypScopedEq T)),
      m.fetch r.args = some (xs, u) →
      (scopedEqWitness T []).isInstance r.op xs r.claim = true →
      Layout.run (scopedEqWitness T []) m (r :: rs) =
        Layout.run (scopedEqWitness T []) (u.write r.out r.claim) rs := by
    intro m u r rs xs hf hok
    simp only [Layout.run, hf, Bind.bind, Option.bind]
    have hok' : decide (applyEqWitness [] r.op xs = some r.claim) = true := hok
    simp only [hok', ↓reduceIte]
  have hrunL : Layout.run (scopedEqWitness T []) Store.empty scopedEqDemoRows = some s5 := by
    unfold scopedEqDemoRows
    rw [hstep Store.empty Store.empty _ _ [] rfl hw0]
    rw [hstep s1 s1 _ _ [] rfl hw1]
    rw [hstep s2 s2' _ _ [⟨[], eqVarRefl⟩, ⟨[], eqVacRefl⟩] hf2 hw2]
    rw [hstep s3 s3 _ _ [] rfl hw3]
    rw [hstep s4 s4' _ _ [⟨[], eqJoint42Refl⟩, ⟨[], eqJoint42To108⟩] hf4 hw4]
    rfl
  have hrun : runEqChecked (T := T) [] Store.empty scopedEqDemoRows = some s5 := by
    simp [runEqChecked, hwt, hrunL]
  have hread : s5.read (eqSortClosed, .pop) = some (⟨[], eqJoint42To108⟩, s4') :=
    Store.pop_push s4' eqSortClosed ⟨[], eqJoint42To108⟩
  have hder := runEqChecked_sound hrun hread
  have hd : ∀ n, (jointTerm n).DistinctScopes .nil := fun n =>
    ⟨List.nodup_nil, List.nodup_singleton _, ⟨List.nodup_singleton _, trivial⟩, trivial⟩
  exact ⟨s5, s4', hrun, hread, scopedEq_alphaEq_sound hder .nil (hd 42) (hd 108)⟩

def eqJoint108To42 : ScopedEqClaim T := ⟨eqSortClosed, jointTerm 108, jointTerm 42⟩

/-- 4-row Q-DAG equality stream demonstrating `.hypRef` and a non-trivial `.hypCut`
where `extra = eqJoint42To108 ≠ eqJoint108To42 = target` (deriving `target` by `.symm`
under local hypothesis `[extra]`, then discharging `[extra]` via `.hypCut`). -/
def hypCutDemoRows : List (EqRow T) :=
  [ ⟨[], (eqSortClosed, .save),
      .alpha [] [] expr joint.op
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 108 .nil))
        (.cons bodyVar (.cons bodyVac .nil)),
      ⟨[], eqJoint42To108⟩⟩
  , ⟨[], (eqSortClosed, .push), .hypRef [eqJoint42To108] 0, ⟨[eqJoint42To108], eqJoint42To108⟩⟩
  , ⟨[(eqSortClosed, .pop)], (eqSortClosed, .push), .symm [eqJoint42To108] [] expr,
      ⟨[eqJoint42To108], eqJoint108To42⟩⟩
  , ⟨[(eqSortClosed, .take 0), (eqSortClosed, .pop)], (eqSortClosed, .push),
      .hypCut [] eqJoint42To108, ⟨[], eqJoint108To42⟩⟩ ]

/-- 3-row Q-DAG stream carrying local hypothesis `[eqJoint42To108]` across an object-binder
congruence step under `[expr]` (`bodyVar` and `bodyVac` at scope `[expr]`, concluded at `[]`),
confirming object binders and local hypotheses evolve orthogonally. -/
def hypUnderBinderRows : List (EqRow T) :=
  [ ⟨[], (eqSortBound, .save), .refl [eqJoint42To108] [expr] expr bodyVar, ⟨[eqJoint42To108], eqVarRefl⟩⟩
  , ⟨[], (eqSortBound, .save), .refl [eqJoint42To108] [expr] expr bodyVac, ⟨[eqJoint42To108], eqVacRefl⟩⟩
  , ⟨[(eqSortBound, .take 0), (eqSortBound, .take 1)], (eqSortClosed, .push),
      .congr [eqJoint42To108] [] expr joint.op
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil)),
      ⟨[eqJoint42To108], eqJoint42Refl⟩⟩ ]

/-- Positive & negative control 6 (explicit end-to-end separation of local hypothesis
references vs object binders):
- `eqJoint42To108 ≠ eqJoint108To42`;
- End-to-end `runEqChecked` on `hypCutDemoRows` uses `.hypRef` + `.symm` + `.hypCut`
  (`extra ≠ target`) to derive `⟨[], eqJoint108To42⟩` cleanly;
- End-to-end `runEqChecked` on `hypUnderBinderRows` descends under object binder `[expr]`
  while carrying local hypothesis `[eqJoint42To108]`;
- With object binder `[expr]` in scope and NO local hypotheses (`hyps = []`), `.hypRef [] 0`
  is refused (`none`) while object-binder `.refl [] [expr] expr bodyVar` succeeds. -/
theorem local_hyp_vs_object_binder_separation :
    eqJoint42To108 ≠ eqJoint108To42 ∧
    (∃ m u, runEqChecked (T := T) [] Store.empty hypCutDemoRows = some m ∧
      m.read (eqSortClosed, .pop) = some (⟨[], eqJoint108To42⟩, u)) ∧
    (∃ m u, runEqChecked (T := T) [] Store.empty hypUnderBinderRows = some m ∧
      m.read (eqSortClosed, .pop) = some (⟨[eqJoint42To108], eqJoint42Refl⟩, u)) ∧
    applyEqWitness (T := T) [] (.hypRef [eqJoint42To108] 0) [] = some ⟨[eqJoint42To108], eqJoint42To108⟩ ∧
    applyEqWitness (T := T) [] (.hypRef [] 0) [] = none ∧
    applyEqWitness (T := T) [] (.refl [] [expr] expr bodyVar) [] = some ⟨[], eqVarRefl⟩ := by
  have hneClaim : eqJoint42To108 ≠ eqJoint108To42 := by
    intro h
    simp only [eqJoint42To108, eqJoint108To42, ScopedEqClaim.mk.injEq, true_and, heq_eq_eq] at h
    exact QDagPresentation.LayoutTerm.app_ne_of_names_ne joint.op (fun e => by cases e) _ h.1
  have hstep : ∀ (m u : EqStore T) (r : EqRow T) (rs : List (EqRow T)) (xs : List (HypScopedEq T)),
      m.fetch r.args = some (xs, u) →
      (scopedEqWitness T []).isInstance r.op xs r.claim = true →
      Layout.run (scopedEqWitness T []) m (r :: rs) =
        Layout.run (scopedEqWitness T []) (u.write r.out r.claim) rs := by
    intro m u r rs xs hf hok
    simp only [Layout.run, hf, Bind.bind, Option.bind]
    have hok' : decide (applyEqWitness [] r.op xs = some r.claim) = true := hok
    simp only [hok', ↓reduceIte]
  -- Part A: end-to-end `runEqChecked` on `hypCutDemoRows`
  have hwtA : wellTaggedEqRows hypCutDemoRows = true := by
    simp [wellTaggedEqRows, wellTaggedEqRow, hypCutDemoRows, ScopedEqWitness.argSorts,
      eqSortClosed, eqJoint42To108, eqJoint108To42]
  have ha0 : (scopedEqWitness T []).isInstance
      (.alpha [] [] expr joint.op
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 108 .nil))
        (.cons bodyVar (.cons bodyVac .nil))) [] ⟨[], eqJoint42To108⟩ = true :=
    decide_eq_true (by simp [applyEqWitness, eqJoint42To108, jointTerm, eqSortClosed])
  have ha1 : (scopedEqWitness T []).isInstance (.hypRef [eqJoint42To108] 0) []
      ⟨[eqJoint42To108], eqJoint42To108⟩ = true := decide_eq_true rfl
  have ha2 : (scopedEqWitness T []).isInstance (.symm [eqJoint42To108] [] expr)
      [⟨[eqJoint42To108], eqJoint42To108⟩] ⟨[eqJoint42To108], eqJoint108To42⟩ = true :=
    decide_eq_true (by simp [applyEqWitness, eqJoint42To108, eqJoint108To42, eqSortClosed])
  have ha3 : (scopedEqWitness T []).isInstance (.hypCut [] eqJoint42To108)
      [⟨[], eqJoint42To108⟩, ⟨[eqJoint42To108], eqJoint108To42⟩] ⟨[], eqJoint108To42⟩ = true :=
    decide_eq_true (by simp [applyEqWitness])
  let a1 : EqStore T := (Store.empty : EqStore T).write (eqSortClosed, .save) ⟨[], eqJoint42To108⟩
  let a2 : EqStore T := a1.write (eqSortClosed, .push) ⟨[eqJoint42To108], eqJoint42To108⟩
  let a3 : EqStore T := a1.write (eqSortClosed, .push) ⟨[eqJoint42To108], eqJoint108To42⟩
  let a3' : EqStore T := (Store.empty : EqStore T).setBank eqSortClosed [none]
  let a4 : EqStore T := a3'.write (eqSortClosed, .push) ⟨[], eqJoint108To42⟩
  have hfa2 : a2.fetch [(eqSortClosed, .pop)] = some ([⟨[eqJoint42To108], eqJoint42To108⟩], a1) := by
    simp [a2, Store.fetch, Store.pop_push]
  have hfa3 : a3.fetch [(eqSortClosed, .take 0), (eqSortClosed, .pop)] =
      some ([⟨[], eqJoint42To108⟩, ⟨[eqJoint42To108], eqJoint108To42⟩], a3') := by
    simp [a3, a1, a3', Store.fetch, Store.read, Store.write, Store.setBank, Store.setStack,
      Store.empty, Bank.save, Bank.lookup, Bank.release]
    constructor
    · funext k; by_cases hk : k = eqSortClosed <;> simp [hk]
    · funext k; by_cases hk : k = eqSortClosed <;> simp [hk]
  have hrunA : runEqChecked (T := T) [] Store.empty hypCutDemoRows = some a4 := by
    simp only [runEqChecked, hwtA, ↓reduceIte]
    unfold hypCutDemoRows
    rw [hstep Store.empty Store.empty _ _ [] rfl ha0]
    rw [hstep a1 a1 _ _ [] rfl ha1]
    rw [hstep a2 a1 _ _ [⟨[eqJoint42To108], eqJoint42To108⟩] hfa2 ha2]
    rw [hstep a3 a3' _ _ [⟨[], eqJoint42To108⟩, ⟨[eqJoint42To108], eqJoint108To42⟩] hfa3 ha3]
    rfl
  -- Part B: end-to-end `runEqChecked` on `hypUnderBinderRows`
  have hwtB : wellTaggedEqRows hypUnderBinderRows = true := by
    simp [wellTaggedEqRows, wellTaggedEqRow, hypUnderBinderRows, ScopedEqWitness.argSorts,
      eqSortBound, eqSortClosed, eqVarRefl, eqVacRefl, eqJoint42Refl,
      joint, expr, Mettapedia.GSLT.LanguageDef.BindingLayout.Controls.pair]
  have hb0 : (scopedEqWitness T []).isInstance (.refl [eqJoint42To108] [expr] expr bodyVar) []
      ⟨[eqJoint42To108], eqVarRefl⟩ = true := decide_eq_true rfl
  have hb1 : (scopedEqWitness T []).isInstance (.refl [eqJoint42To108] [expr] expr bodyVac) []
      ⟨[eqJoint42To108], eqVacRefl⟩ = true := decide_eq_true rfl
  have hb2 : (scopedEqWitness T []).isInstance
      (.congr [eqJoint42To108] [] expr joint.op
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil)))
      [⟨[eqJoint42To108], eqVarRefl⟩, ⟨[eqJoint42To108], eqVacRefl⟩]
      ⟨[eqJoint42To108], eqJoint42Refl⟩ = true :=
    decide_eq_true (by
      simp [applyEqWitness, readEqArgs?, eqVarRefl, eqVacRefl, eqJoint42Refl, jointTerm,
        eqSortBound, eqSortClosed, joint, expr, Mettapedia.GSLT.LanguageDef.BindingLayout.Controls.pair])
  let b1 : EqStore T := (Store.empty : EqStore T).write (eqSortBound, .save) ⟨[eqJoint42To108], eqVarRefl⟩
  let b2 : EqStore T := b1.write (eqSortBound, .save) ⟨[eqJoint42To108], eqVacRefl⟩
  let b2' : EqStore T := (Store.empty : EqStore T).setBank eqSortBound [none, none]
  let b3 : EqStore T := b2'.write (eqSortClosed, .push) ⟨[eqJoint42To108], eqJoint42Refl⟩
  have hfb2 : b2.fetch [(eqSortBound, .take 0), (eqSortBound, .take 1)] =
      some ([⟨[eqJoint42To108], eqVarRefl⟩, ⟨[eqJoint42To108], eqVacRefl⟩], b2') := by
    simp [b2, b1, b2', Store.fetch, Store.read, Store.write, Store.setBank, Store.empty,
      Bank.save, Bank.lookup, Bank.release]
    funext k; by_cases hk : k = eqSortBound <;> simp [hk]
  have hrunB : runEqChecked (T := T) [] Store.empty hypUnderBinderRows = some b3 := by
    simp only [runEqChecked, hwtB, ↓reduceIte]
    unfold hypUnderBinderRows
    rw [hstep Store.empty Store.empty _ _ [] rfl hb0]
    rw [hstep b1 b1 _ _ [] rfl hb1]
    rw [hstep b2 b2' _ _ [⟨[eqJoint42To108], eqVarRefl⟩, ⟨[eqJoint42To108], eqVacRefl⟩] hfb2 hb2]
    rfl
  exact ⟨hneClaim,
    ⟨a4, a3', hrunA, Store.pop_push a3' eqSortClosed ⟨[], eqJoint108To42⟩⟩,
    ⟨b3, b2', hrunB, Store.pop_push b2' eqSortClosed ⟨[eqJoint42To108], eqJoint42Refl⟩⟩,
    rfl, rfl, rfl⟩

/-! ### Negative (Separating) Controls -/

/-- Negative control 1: swapped premise order on `step(θ, A, B, C)` is refused (`none`)
by both `Authority.evaluate` and `Layout.run`. -/
theorem swapped_premises_refused :
    let badTree : Component corpus Unit :=
      .node () (stepABCInst, judgmentPath theoryData aData cData)
        [ .node () (edgeBCInst, judgmentEdge theoryData bData cData) []
        , .node () (edgeABInst, judgmentEdge theoryData aData bData) [] ]
    let badRows : List (ProofRow Unit) :=
      [ ⟨[], ((), .push), edgeABInst, judgmentEdge theoryData aData bData⟩
      , ⟨[], ((), .push), edgeBCInst, judgmentEdge theoryData bData cData⟩
      , ⟨[((), .pop), ((), .pop)], ((), .push), stepABCInst, judgmentPath theoryData aData cData⟩ ]
    Authority.evaluate (ruleWitness corpus) Store.empty badTree = none ∧
    Layout.run (ruleWitness corpus) Store.empty badRows = none := by
  intro badTree badRows
  refine ⟨?_, ?_⟩
  · rw [Authority.evaluate, Tree.postorder]
    simp [badTree, Tree.meaning, Tree.arguments, Authority.interpret,
      checkNode_edgeAB, checkNode_edgeBC, checkNode_stepABC_swapped]
  · simp [badRows, Layout.run, Store.fetch, Store.pop_push,
      checkNode_edgeBC, checkNode_stepABC_swapped]

/-- Negative control 2: reversing `TAKE 0` before `KEEP 0` on a repeated premise is
refused (`none`) by `Layout.run`. -/
theorem take_before_keep_refused :
    let badRows : List (ProofRow Unit) :=
      [ ⟨[], ((), .save), edgeAAInst, judgmentEdge theoryData aData aData⟩
      , ⟨[((), .take 0), ((), .keep 0)], ((), .save), stepAAAInst, judgmentPath theoryData aData aData⟩ ]
    Layout.run (ruleWitness corpus) Store.empty badRows = none := by
  simp [Layout.run, Store.fetch, Store.read, Store.write, Store.setBank, Store.empty,
    Bank.save, Bank.lookup, Bank.release, checkNode_edgeAA]

/-- Negative control 3: stale read after `TAKE 0` and unallocated slot read on empty store
are refused (`none`). -/
theorem stale_read_and_unallocated_slot_refused :
    let afterTake := (Store.empty : Memory).setBank () [none]
    afterTake.read ((), .keep 0) = none ∧
    afterTake.read ((), .take 0) = none ∧
    Authority.evaluate (ruleWitness corpus) (Store.empty : Memory) (.ref () 0) = none ∧
    Layout.run (ruleWitness corpus) (Store.empty : Memory)
      [⟨[((), .keep 0), ((), .keep 0)], ((), .push), stepAAAInst, judgmentPath theoryData aData aData⟩] =
      none := by
  refine ⟨rfl, rfl, ?_, by simp [Layout.run, Store.fetch, Store.read, Store.empty, Bank.lookup]⟩
  rw [Authority.evaluate, Tree.postorder]
  simp [Tree.meaning, Store.empty, Bank.lookup]

/-- Negative control 4: valid rule instance and premises with wrong conclusion claim
are refused (`none`) by both `Authority.evaluate` and `Layout.run`. -/
theorem wrong_claim_refused :
    let badTree : Component corpus Unit :=
      .node () (stepAACInst, judgmentPath theoryData aData bData)
        [ .node () (edgeAAInst, judgmentEdge theoryData aData aData) []
        , .node () (edgeACInst, judgmentEdge theoryData aData cData) [] ]
    let badRows : List (ProofRow Unit) :=
      [ ⟨[], ((), .push), edgeACInst, judgmentEdge theoryData aData cData⟩
      , ⟨[], ((), .push), edgeAAInst, judgmentEdge theoryData aData aData⟩
      , ⟨[((), .pop), ((), .pop)], ((), .push), stepAACInst, judgmentPath theoryData aData bData⟩ ]
    Authority.evaluate (ruleWitness corpus) Store.empty badTree = none ∧
    Layout.run (ruleWitness corpus) Store.empty badRows = none := by
  intro badTree badRows
  refine ⟨?_, ?_⟩
  · rw [Authority.evaluate, Tree.postorder]
    simp [badTree, Tree.meaning, Tree.arguments, Authority.interpret,
      checkNode_edgeAA, checkNode_edgeAC, checkNode_stepAAC_wrongClaim]
  · simp [badRows, Layout.run, Store.fetch, Store.pop_push,
      checkNode_edgeAA, checkNode_stepAAC_wrongClaim]

/-- Negative control 5: reading an `Edge`-bank cell from the `Path`-bank in multi-sorted
`Store SortKey Pattern` is refused (`none`). -/
theorem wrong_sort_bank_refused :
    ((Store.empty : SortedMemory).write (edgeSort, .save)
      (judgmentEdge theoryData aData bData)).read (pathSort, .keep 0) = none := by
  have hne : pathSort ≠ edgeSort := by decide
  simp [Store.write, Store.read, Store.setBank, Store.empty, Bank.lookup, hne]

/-- Negative control 6: missing equality witness, mismatched `trans` middle term,
ill-scoped binder congruence premise (closed `[]` where `[expr]` is required), wrong bank
sort tag in `runEqChecked`, and wrong `.hypCut` input-port sort statically rejected by
`wellTaggedEqRow` / `runEqChecked` are all refused (`none` / `false`). -/
theorem scoped_eq_negative_controls :
    let badCongrPrem : HypScopedEq T := ⟨[], eqJoint42Refl⟩
    let badTransPrem1 : HypScopedEq T := ⟨[], eqJoint42Refl⟩
    let badTransPrem2 : HypScopedEq T := ⟨[], ⟨eqSortClosed, jointTerm 108, jointTerm 108⟩⟩
    let badTagRow : EqRow T :=
      ⟨[], (eqSortClosed, .save), .refl [] [expr] expr bodyVar, ⟨[], eqVarRefl⟩⟩
    let badHypCutRow : EqRow T :=
      ⟨[(eqSortBound, .pop), (eqSortClosed, .pop)], (eqSortClosed, .push),
        .hypCut [] eqJoint42To108, ⟨[], eqJoint108To42⟩⟩
    applyEqWitness (T := T) [] (.axiomStep [] 0) [] = none ∧
    applyEqWitness (T := T) [] (.trans [] [] expr) [badTransPrem1, badTransPrem2] = none ∧
    applyEqWitness (T := T) []
      (.congr [] [] expr joint.op
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil)))
      [badCongrPrem, badCongrPrem] = none ∧
    runEqChecked (T := T) [] Store.empty [badTagRow] = none ∧
    wellTaggedEqRow badHypCutRow = false ∧
    runEqChecked (T := T) [] Store.empty [badHypCutRow] = none := by
  intro badCongrPrem badTransPrem1 badTransPrem2 badTagRow badHypCutRow
  have hne42 : jointTerm 42 ≠ jointTerm 108 :=
    QDagPresentation.LayoutTerm.app_ne_of_names_ne joint.op (fun h => by cases h) _
  have hsortNe : eqSortClosed ≠ eqSortBound := by decide
  have hbadCut : wellTaggedEqRow badHypCutRow = false := by
    simp [wellTaggedEqRow, badHypCutRow, ScopedEqWitness.argSorts,
      eqJoint42To108, eqJoint108To42, hsortNe.symm]
  refine ⟨rfl, ?_, ?_, ?_, hbadCut, by simp [runEqChecked, wellTaggedEqRows, hbadCut]⟩
  · simp [applyEqWitness, badTransPrem1, badTransPrem2, eqJoint42Refl, eqSortClosed, hne42]
  · simp [applyEqWitness, readEqArgs?, badCongrPrem, eqJoint42Refl, eqSortClosed,
      joint, Mettapedia.GSLT.LanguageDef.BindingLayout.Controls.pair]
  · simp [runEqChecked, wellTaggedEqRows, wellTaggedEqRow, badTagRow, eqVarRefl, hsortNe]

/-- Negative control 7: writable-obligation forgery contrast on `aData` in `corpus`.
Neither Q-DAG evaluation nor the sealed LCF Transform store can ever derive `aData`,
whereas client-writable obligations (`OpenStep`) forge `aData` immediately. -/
theorem writable_obligations_forgery_contrast :
    ¬ (GSLTCalculus.signature corpus).Provable aData ∧
    ¬ Yields corpus Store.empty aData ∧
    (¬ ∃ t : KStore (presentation corpus),
      Relation.ReflTransGen KStep ⟨[], []⟩ t ∧ aData ∈ t.thms) ∧
    (∃ t : KStore (presentation corpus),
      Relation.ReflTransGen OpenStep ⟨[], []⟩ t ∧ aData ∈ t.thms) ∧
    (¬ ∀ t : KStore (presentation corpus),
      Relation.ReflTransGen OpenStep ⟨[], []⟩ t →
      ∀ k ∈ t.thms, TierZero.Derivable (presentation corpus) [] k) := by
  have hnot := GSLTCalculus.Controls.datum_unprovable
  have hny : ¬ Yields corpus Store.empty aData :=
    fun hy => hnot ((yields_iff corpus Store.empty (WitnessedBank.empty corpus Unit).licensed aData).mp hy)
  obtain ⟨hns, hforge, hnotHonest⟩ := sealed_vs_writable_obligations corpus hnot
  exact ⟨hnot, hny, hns, hforge, hnotHonest⟩

/-! ### Nonstructural binder side-condition positive & negative controls -/

def judgmentBeta (fn arg res : Pattern) : Pattern :=
  .apply "Beta" [fn, arg, res]

def betaRule : RuleSchema :=
  { id := ⟨"beta"⟩
    metavariables := [("body", 1), ("arg", 0), ("result", 0)]
    premises := []
    conclusion := judgmentBeta (.lambda none (.fvar "body")) (.fvar "arg") (.fvar "result")
    sideConditions := [.explicitSubstitution 0 0 1 2] }

def betaCorpusDefinition : CalculusLanguageDef :=
  { toSource := LanguageDef.Source.empty "qdag-beta-sidecond-corpus"
    judgments := [judgmentDecl "Beta" 3]
    rules := [betaRule] }

theorem betaCorpusDefinition_valid : betaCorpusDefinition.isValid = true := by
  simp [betaCorpusDefinition, CalculusLanguageDef.isValid,
    CalculusLanguageDef.judgmentSignatureValid, CalculusLanguageDef.judgmentHeads,
    CalculusLanguageDef.hasValidLocalRules, CalculusLanguageDef.ruleIds,
    emptyLanguage_validate, betaRule, judgmentDecl, judgmentBeta,
    RuleSchema.isValidIn, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, fixedConstructorsValid,
    RuleSchema.isLocallyValid, RuleSideCondition.isValidFor,
    RuleSchema.metavariableNames, RuleSchema.occurrences, RuleSchema.patterns,
    patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest,
    fixedConstructorListsValid,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead,
    Pattern.isWellScoped, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  decide

/-- Validated GSLT calculus with a binder-bearing rule carrying an explicit substitution
side condition (`RuleSideCondition.explicitSubstitution`). -/
def betaCorpus : ValidatedCalculusLanguageDef :=
  ⟨betaCorpusDefinition, betaCorpusDefinition_valid⟩

def betaGoodInst : RuleInstance :=
  { ruleId := ⟨"beta"⟩, arguments := [.bvar 0, aData, aData] }

def betaBadInst : RuleInstance :=
  { ruleId := ⟨"beta"⟩, arguments := [.bvar 0, aData, bData] }

private theorem checkNode_betaGood :
    checkNode betaCorpus betaGoodInst [] (judgmentBeta (.lambda none (.bvar 0)) aData aData) = true := by
  simp [checkNode, instantiateRule?, betaCorpus, betaCorpusDefinition, betaRule, betaGoodInst,
    judgmentBeta, aData, CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
    RuleSchema.sideConditionsHold, RuleSideCondition.holds,
    Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVar,
    Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVarAt,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?,
    lookupArgumentAt?, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  decide

private theorem checkNode_betaBad :
    checkNode betaCorpus betaBadInst [] (judgmentBeta (.lambda none (.bvar 0)) aData bData) = false := by
  simp [checkNode, instantiateRule?, betaCorpus, betaCorpusDefinition, betaRule, betaBadInst,
    judgmentBeta, aData, bData, CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
    RuleSchema.sideConditionsHold, RuleSideCondition.holds,
    Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVar,
    Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVarAt,
    Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  decide

/-- Positive & negative control 8: a binder-bearing GSLT rule with an explicit substitution
side condition (`betaCorpus`) accepts the valid substitution witness (`(λ. #0)[A] = A`) in
`Layout.run` with data-level read-back, and refuses the false substitution claim
(`(λ. #0)[A] = B`) in both `Authority.evaluate` and `Layout.run`. -/
theorem beta_side_condition_separation :
    let goodRow : ProofRow Unit :=
      ⟨[], ((), .push), betaGoodInst, judgmentBeta (.lambda none (.bvar 0)) aData aData⟩
    let badRow : ProofRow Unit :=
      ⟨[], ((), .push), betaBadInst, judgmentBeta (.lambda none (.bvar 0)) aData bData⟩
    let badTree : Component betaCorpus Unit :=
      .node () (betaBadInst, judgmentBeta (.lambda none (.bvar 0)) aData bData) []
    (∃ (m u : Memory)
        (hrun : Layout.run (ruleWitness betaCorpus) Store.empty [goodRow] = some m)
        (hread : m.read ((), .pop) = some (judgmentBeta (.lambda none (.bvar 0)) aData aData, u)),
      checkRaw betaCorpus (judgmentBeta (.lambda none (.bvar 0)) aData aData)
        (readBackEmptyRows betaCorpus hrun hread).erase = true) ∧
    Authority.evaluate (ruleWitness betaCorpus) Store.empty badTree = none ∧
    Layout.run (ruleWitness betaCorpus) Store.empty [badRow] = none := by
  intro goodRow badRow badTree
  have hrun : Layout.run (ruleWitness betaCorpus) Store.empty [goodRow] =
      some ((Store.empty : Memory).write ((), .push) (judgmentBeta (.lambda none (.bvar 0)) aData aData)) := by
    simp [goodRow, Layout.run, Store.fetch, checkNode_betaGood]
  have hread := Store.pop_push (Store.empty : Memory) () (judgmentBeta (.lambda none (.bvar 0)) aData aData)
  refine ⟨⟨_, _, hrun, hread, checkRaw_erase _⟩, ?_, ?_⟩
  · rw [Authority.evaluate, Tree.postorder]
    simp [badTree, Tree.meaning, Tree.arguments, Authority.interpret, checkNode_betaBad]
  · simp [badRow, Layout.run, Store.fetch, checkNode_betaBad]

end Controls

end Mettapedia.Logic.TierZero.QDag.GSLTProofs
