module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Providers
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.DecodingBounds
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Checker
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Decoding
public import Mettapedia.GSLT.Compilation.Correctness.RequestInputControls
public import Mettapedia.GSLT.Control.ResumableSearch.Effective
public import Mettapedia.GSLT.LanguageDef.RewritingUniversality

/-!
# One program lists the public scoped step

Every number is read as a witness, and the public checker computes, for a source and a witness, the target the
witness proves, if any. Both are computable on codes once the tuples of the environment are, so listing, for
each source, the witnesses read from the numbers below a bound together with their targets is computable on codes
(`listing_computable`). Reading a number never gives a witness with a larger code, so a pair is listed within a
bound exactly when the code of its witness is below the bound and the witness is valid for it (`mem_listing_iff`):
the public relation with its witnesses, its projection to steps and the finite paths of steps are enumerable on
codes (`public_step_enumerable`). Checking a witness is decidable on codes (`witnessed_decidable`). Requests that
mention a name for the first time, scope movement across binders, shared assignments, all premise kinds and
distinct proofs of one step are covered because the listing calls the public checker itself
(`stepValid_iff_listed`).

The public reading asks its provider only positive questions. So it suffices that the tuples form a relation
enumerable on codes: the tuples a program accepts within a bound approximate the provider, and the listing at a
bound uses the approximation known at that bound (`public_step_enumerable_of_provider`). For the language with
one rule and one relation with at most one tuple per request, the step is enumerable exactly when the provider's
tuples are (`accept_step_iff_provider`).

A family of environments over one language is listed by one program when its tuples are enumerable on codes in
the index as well (`uniform_enumerable_of_provider`). The checker reads a language only through its rules and is
computable on codes uniformly in them (`Uniform.checkStep_uniform`, `Uniform.checkStep_rules`). So a family of
languages and environments is listed by one program when its rules are computable on codes in the index and its
tuples are computable, or only enumerable, on codes in it (`family_enumerable`, `family_enumerable_of_provider`,
`pairs_enumerable_of_provider`). Languages with the same rules have the same checker (`Uniform.checkStep_language`),
so without external tuples one program lists the public step of every language, read from its rules, paths included
(`every_language_enumerable`, `rule_lists_enumerable`). Being effective at each index
separately is not enough: constant providers, each computable, have no single listing (`stages_not_uniform`), and
neither do languages that each have a finite description (`languages_not_uniform`).

The listing enumerates successes; it does not decide absence. A checker run within too small a fuel misses a step
that a larger fuel finds (`fuel_miss`, `fuel_discovery`), and within the bound one past the code of one proof a
second proof of the same step is not yet listed (`miss_beside_hit`).

The binder example holds at the level of steps: by inversion over its three rules, `Box(λ. Ask(#0))` steps to
`Box(λ. Yes)` publicly exactly when the echoed name is not private, and with fixed inputs exactly when it is; in the
two failing cases there is no step from it at all (`binder_steps`).

The relation listed is the public step at the presentation boundary (`ReferenceStep.Step`). It never consults the
language's equations: a premise's reply is matched as written, up to binder display names. Matching replies modulo
an equational theory (`ReferenceStep.InternalBoundaryPolicy.equational`, `.presented`) is outside this module.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SchematicEnumeration

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep PatternCode
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (Decoder TuplesComputable checkStep_computable mapOf
  checkWithin checkWithin_code stageEnv enumerated stages_computable)
open CodeComputable
open Nat.Partrec (Code)

/-! ## One listing for a family of environments -/

section Listing

variable {ι : Type} [Coded ι] (env : ι → RelationEnv) (language : LanguageDef.Source)

/-- **The public steps of a source listed within a bound**: every witness read from a number below the bound,
with the target the public checker computes for it. -/
def listing (index : ι) (bound : ℕ) (source : Pattern) : List (Witness × Pattern) :=
  (EngineCoded.Schematic.witness.upTo bound).filterMap fun w =>
    (checkStep (env index) language source w).map fun target => (w, target)

omit [Coded ι] in
theorem mem_listing {index : ι} {bound : ℕ} {source : Pattern} {w : Witness} {target : Pattern} :
    (w, target) ∈ listing env language index bound source ↔
      (∃ m < bound, EngineCoded.Schematic.witness.read m = w) ∧
        StepValid (env index) language source w target := by
  simp only [listing, List.mem_filterMap, Decoder.upTo, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨read, ⟨m, below, rfl⟩, mapped⟩
    cases checked : checkStep (env index) language source (EngineCoded.Schematic.witness.read m) with
    | none => rw [checked] at mapped; cases mapped
    | some reached =>
        rw [checked] at mapped
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at mapped
        obtain ⟨rfl, rfl⟩ := mapped
        exact ⟨⟨m, below, rfl⟩, (checkStep_eq_some_iff (env index) language _).mp checked⟩
  · rintro ⟨⟨m, below, rfl⟩, valid⟩
    refine ⟨_, ⟨m, below, rfl⟩, ?_⟩
    rw [(checkStep_eq_some_iff (env index) language _).mpr valid]
    rfl

omit [Coded ι] in
/-- **A pair is listed within a bound exactly when the code of its witness is below the bound and the witness is
valid**: reading a number never gives a witness with a larger code (`witness_read_le`). -/
theorem mem_listing_iff {index : ι} {bound : ℕ} {source : Pattern} {w : Witness} {target : Pattern} :
    (w, target) ∈ listing env language index bound source ↔
      code w < bound ∧ StepValid (env index) language source w target := by
  rw [mem_listing]
  refine and_congr ⟨?_, fun below => ⟨code w, below, EngineCoded.Schematic.witness.read_code w⟩⟩ Iff.rfl
  rintro ⟨m, below, rfl⟩
  exact (EngineCoded.Schematic.witness_read_le m).trans_lt below

omit [Coded ι] in
/-- **A witnessed public step is listed exactly from some bound on.** -/
theorem stepValid_iff_listed (index : ι) (source : Pattern) (w : Witness) (target : Pattern) :
    StepValid (env index) language source w target ↔ ∃ bound, (w, target) ∈ listing env language index bound source :=
  ⟨fun valid => ⟨code w + 1, (mem_listing env language).mpr
      ⟨⟨code w, Nat.lt_succ_self _, EngineCoded.Schematic.witness.read_code w⟩, valid⟩⟩,
    fun ⟨_, listed⟩ => ((mem_listing env language).mp listed).2⟩

/-- **The listing is computable on codes** in the index of the environment, the bound and the source. -/
theorem listing_computable (relations : TuplesComputable env) :
    CodeComputable fun x : ι × ℕ × Pattern => listing env language x.1 x.2.1 x.2.2 :=
  list_filterMap (image := fun x w => (checkStep (env x.1) language x.2.2 w).map fun target => (w, target))
    (EngineCoded.Schematic.witness.upTo_computable.comp (fst.comp snd))
    (mapOf (fun y target => (y.2, target)) ((checkStep_computable language relations).comp
      (pair (fst.comp fst) (pair (snd.comp (snd.comp fst)) snd))) (pair (snd.comp fst) snd))

end Listing

theorem witnessTarget_injective : Function.Injective (code : Witness × Pattern → ℕ) := by
  rintro ⟨w, a⟩ ⟨v, b⟩ same
  obtain ⟨hw, ha⟩ := Nat.pair_eq_pair.mp same
  exact Prod.ext (EnumerableSteps.witness_injective w v hw) (patternCode_injective' ha)

/-! ## A fixed presentation -/

/-- **The public scoped step is enumerable on codes**, with its witnesses, as a step relation and along finite
paths, for every language and every relation environment whose tuples are computable on codes. -/
theorem public_step_enumerable (L : LanguageDef.Source) (E : RelationEnv) (relations : CodeComputable₂ E.tuples) :
    EnumerableOnCodes (fun s (p : Witness × Pattern) => StepValid E L s p.1 p.2) ∧
      EnumerableOnCodes (Step E L) ∧ EnumerableOnCodes (Relation.ReflTransGen (Step E L)) := by
  have family : TuplesComputable (fun _ : ℕ => E) := relations.comp snd
  exact ScopedSearch.witnessed_and_reachable (fun s w t => StepValid E L s w t)
    (next := fun n s => listing (fun _ : ℕ => E) L 0 n s)
    ((listing_computable (fun _ : ℕ => E) L family).comp (pair (const 0) (pair fst snd)))
    (fun s w t => stepValid_iff_listed (fun _ : ℕ => E) L 0 s w t)

/-- **A closed presentation**: without external tuples the public step is enumerable on codes. -/
theorem closed_enumerable (L : LanguageDef.Source) :
    EnumerableOnCodes (fun s (p : Witness × Pattern) => StepValid RelationEnv.empty L s p.1 p.2) ∧
      EnumerableOnCodes (Step RelationEnv.empty L) ∧
      EnumerableOnCodes (Relation.ReflTransGen (Step RelationEnv.empty L)) :=
  public_step_enumerable L .empty ((const []).of_eq fun _ => rfl)

/-- **One program supplies the contextual interpreter**: a single partial recursive code reads every public step
through the generic pairing of the contextual search. -/
theorem contextual_program (L : LanguageDef.Source) (E : RelationEnv) (relations : CodeComputable₂ E.tuples) :
    ∃ c : Nat.Partrec.Code, ∀ x y, Step E L x y ↔
      RelationalHosting.Effective.Produced c RelationalHosting.Effective.pairs id x y :=
  (RelationalHosting.Effective.coded_iff (Step E L) RelationalHosting.Effective.pairs_cover).mp
    (public_step_enumerable L E relations).2.1

/-! ## The proof cursor -/

local instance : DecidableEq Witness := witnessEq

/-- **The public steps as a presentation for the proof cursor**: offers at a source within a bound are the
listed witnesses with their targets. -/
def schematicSteps (E : RelationEnv) (L : LanguageDef.Source) :
    Control.ResumableSearch.Presentation Pattern (Pattern × Witness × Pattern)
      (fun s => StepValid E L s.1 s.2.1 s.2.2) where
  offer x n := (listing (fun _ : ℕ => E) L 0 n x).map fun p => (x, p)
  sound x _ s member := by
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp member
    exact ((mem_listing (fun _ : ℕ => E) L).mp inside).2
  complete s valid := by
    obtain ⟨bound, listed⟩ := (stepValid_iff_listed (fun _ : ℕ => E) L 0 s.1 s.2.1 s.2.2).mp valid
    exact ⟨s.1, bound, List.mem_map.mpr ⟨(s.2.1, s.2.2), listed, rfl⟩⟩

theorem schematicSteps_effective (E : RelationEnv) (L : LanguageDef.Source) (relations : CodeComputable₂ E.tuples) :
    (schematicSteps E L).Effective :=
  ⟨Control.ResumableSearch.Effective.codes_injective,
    list_map (image := fun (x : ℕ × Pattern) (p : Witness × Pattern) => (x.2, p))
      ((listing_computable (fun _ : ℕ => E) L (relations.comp snd)).comp (pair (const 0) (pair fst snd)))
      (pair (snd.comp fst) snd)⟩

/-- **Every public step with every witness is eventually published by the proof cursor**, including steps whose
request mentions a name first and distinct witnesses of one step. -/
theorem schematic_published (E : RelationEnv) (L : LanguageDef.Source) {s : Control.ResumableSearch.Schedule Pattern}
    (covers : s.Covers) (c : Control.ResumableSearch.Cursor (Control.ResumableSearch.batchOf (schematicSteps E L) s))
    {x y : Pattern} {w : Witness} (valid : StepValid E L x w y) :
    ∃ k, (x, w, y) ∈ (c.resume k).published :=
  (schematicSteps E L).eventually covers c valid

/-! ## A presented family over one language -/

section Uniform

variable {ι : Type} [Coded ι] (env : ι → RelationEnv) (L : LanguageDef.Source)

/-- A step within one stage of the family. -/
def StageStep (x y : ι × Pattern) : Prop := x.1 = y.1 ∧ Step (env x.1) L x.2 y.2

omit [Coded ι] in
theorem stage_paths {index : ι} {source target : Pattern} :
    Relation.ReflTransGen (StageStep env L) (index, source) (index, target) ↔
      Relation.ReflTransGen (Step (env index) L) source target := by
  constructor
  · intro path
    have general : ∀ y, Relation.ReflTransGen (StageStep env L) (index, source) y →
        y.1 = index ∧ Relation.ReflTransGen (Step (env index) L) source y.2 := by
      intro y reach
      induction reach with
      | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
      | tail _ last recurse =>
          obtain ⟨same, earlier⟩ := recurse
          obtain ⟨stage, step⟩ := last
          refine ⟨stage.symm.trans same, earlier.tail ?_⟩
          rw [← same]
          exact step
    exact (general _ path).2
  · intro path
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ last recurse => exact recurse.tail ⟨rfl, last⟩

/-- **Uniformity over a family of environments**: when the tuples are computable on codes in the index too, one
program lists the witnessed public steps, the steps and the paths of every stage of the family. -/
theorem uniform_enumerable (injective : Function.Injective (code : ι → ℕ)) (relations : TuplesComputable env) :
    EnumerableOnCodes (fun (x : ι × Pattern) (p : Witness × Pattern) => StepValid (env x.1) L x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : ι × Pattern) (t : Pattern) => Step (env x.1) L x.2 t) ∧
      EnumerableOnCodes (Relation.ReflTransGen (StageStep env L)) := by
  have listed := listing_computable env L relations
  have next : CodeComputable₂ fun (n : ℕ) (x : ι × Pattern) => listing env L x.1 n x.2 :=
    listed.comp (pair (fst.comp snd) (pair fst (snd.comp snd)))
  have targets : CodeComputable₂ fun (n : ℕ) (x : ι × Pattern) => (listing env L x.1 n x.2).map Prod.snd :=
    list_map next (snd.comp snd)
  have steps : ∀ (x : ι × Pattern) (t : Pattern),
      Step (env x.1) L x.2 t ↔ ∃ n, t ∈ (listing env L x.1 n x.2).map Prod.snd := by
    intro x t
    constructor
    · rintro ⟨w, valid⟩
      obtain ⟨n, inside⟩ := (stepValid_iff_listed env L x.1 x.2 w t).mp valid
      exact ⟨n, List.mem_map.mpr ⟨_, inside, rfl⟩⟩
    · rintro ⟨n, member⟩
      obtain ⟨⟨w, y⟩, inside, rfl⟩ := List.mem_map.mp member
      exact ⟨w, (stepValid_iff_listed env L x.1 x.2 w y).mpr ⟨n, inside⟩⟩
  have pairs : Function.Injective (code : ι × Pattern → ℕ) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ same
    obtain ⟨hi, ha⟩ := Nat.pair_eq_pair.mp same
    exact Prod.ext (injective hi) (patternCode_injective' ha)
  refine ⟨enumerableOnCodes_of_bounded witnessTarget_injective next
      (fun x p => stepValid_iff_listed env L x.1 x.2 p.1 p.2),
    enumerableOnCodes_of_bounded patternCode_injective' targets steps, ?_⟩
  have stage : CodeComputable₂ fun (n : ℕ) (x : ι × Pattern) =>
      (listing env L x.1 n x.2).map fun p => (x.1, p.2) :=
    list_map (image := fun y (p : Witness × Pattern) => (y.2.1, p.2)) next (pair (fst.comp (snd.comp fst)) (snd.comp snd))
  refine EnumerableSteps.paths_enumerable pairs stage fun x y => ?_
  constructor
  · rintro ⟨same, step⟩
    obtain ⟨n, member⟩ := (steps x y.2).mp step
    obtain ⟨p, inside, reached⟩ := List.mem_map.mp member
    refine ⟨n, List.mem_map.mpr ⟨p, inside, ?_⟩⟩
    rw [reached, same]
  · rintro ⟨n, member⟩
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp member
    exact ⟨rfl, (steps x p.2).mpr ⟨n, List.mem_map.mpr ⟨p, inside, rfl⟩⟩⟩

end Uniform

/-! ## Boundaries -/

open ScopedSearch.Parameter (accept language answer)

/-- A relation with at most one tuple per request, given by a computable test, has tuples computable on codes. -/
theorem accept_tuples_computable (test : Pattern → Bool) (computes : CodeComputable test) :
    CodeComputable₂ (accept test).tuples :=
  (CodeComputable.ite (nat_eq (list_length snd) (const 1))
    (CodeComputable.ite (computes.comp (list_getD (.bvar 0) snd (const 0)))
      (list_cons (list_cons (list_getD (.bvar 0) snd (const 0)) list_nil) list_nil) (const []))
    (const [])).of_eq fun input => by
    rcases input with ⟨relation, arguments⟩
    rcases arguments with _ | ⟨first, _ | ⟨second, rest⟩⟩ <;> simp [accept]

/-- **The provider is the only field that can fail to be effective**: one language, two relations with at most
one tuple per request. With a computable test the public step is listed; with the divergence oracle it is not, so
the divergence oracle's tuples are not computable on codes (nor enumerable, by `accept_step_iff_provider`). -/
theorem provider_boundary (test : Pattern → Bool) (computes : CodeComputable test) :
    EnumerableOnCodes (Step (accept test) language) ∧
      ¬ EnumerableOnCodes (Step (accept ScopedSearch.Parameter.oracle) language) ∧
      ¬ CodeComputable₂ (accept ScopedSearch.Parameter.oracle).tuples :=
  ⟨(public_step_enumerable language (accept test) (accept_tuples_computable test computes)).2.1,
    ScopedSearch.Parameter.no_effective_step,
    fun tuples => ScopedSearch.Parameter.no_effective_step (public_step_enumerable language _ tuples).2.1⟩

/-- The verdict of stage `n` of a family of constant providers: whether the program with that code fails to halt
on zero. A mathematical counterexample, not an algorithm. -/
noncomputable def stageBit (n : ℕ) : Bool := by
  classical
  exact decide (ComputabilityExamples.doesNotHalt (Denumerable.ofNat Nat.Partrec.Code n))

/-- Stage `n` accepts every request of one argument exactly when its verdict holds. -/
noncomputable def stageEnvironment (n : ℕ) : RelationEnv := accept fun _ => stageBit n

/-- **Each stage is effective**: a constant test is computable. -/
theorem stage_effective (n : ℕ) : CodeComputable₂ (stageEnvironment n).tuples :=
  accept_tuples_computable _ (const (stageBit n))

/-- **No program lists all stages at once**, although every stage is effective: the tuples of this family are not
enumerable uniformly in the index. -/
theorem stages_not_uniform :
    ¬ EnumerableOnCodes fun (x : ℕ × Pattern) (t : Pattern) => Step (stageEnvironment x.1) language x.2 t := by
  classical
  rintro ⟨listed, effective, agrees⟩
  have re : REPred fun c : Nat.Partrec.Code =>
      listed (Nat.pair (Encodable.encode c) (code answer), code answer) :=
    Partrec.comp effective ((Primrec₂.natPair.to_comp.comp Computable.encode (Computable.const _)).pair
      (Computable.const _))
  apply ComputablePred.halting_problem_not_re 0
  apply re.of_eq
  intro c
  have same := agrees (Encodable.encode c, answer) answer
  rw [code_pair, code_nat] at same
  refine same.trans ?_
  change Step (accept fun _ => stageBit (Encodable.encode c)) language answer answer ↔ _
  rw [ScopedSearch.Parameter.steps]
  simp only [stageBit, and_true, Denumerable.ofNat_encode, decide_eq_true_iff]
  rfl

/-! ## Decisive examples -/

section Examples

def ask := Pattern.apply "Ask" []
def pick (p : Pattern) := Pattern.apply "Pick" [p]
def look (p : Pattern) := Pattern.apply "Look" [p]
def seen (p : Pattern) := Pattern.apply "Seen" [p]
def item (name : String) := Pattern.apply name []

/-- `Ask → Pick(y)` when `Look(x) → Seen(y)`: the first occurrence of `x` is in the request. -/
def choose : RewriteRule :=
  ⟨"Choose", [], [.congruence (look (.fvar "x")) (seen (.fvar "y"))], ask, pick (.fvar "y"), none⟩

def observe (name x y : String) : RewriteRule := ⟨name, [], [], look (item x), seen (item y), none⟩

def premiseOnly := LanguageDef.Source.ofRows "PremiseOnly" [] [] [] [choose, observe "First" "A" "B", observe "Second" "C" "B"]

/-- A proof of `Ask → Pick(B)` that supplies `x` from its recorded result. -/
def chosen (index : ℕ) (x : String) : Witness :=
  .rule 0 [] [.premiseStep (.rule index [] []) (seen (item "B")) [("y", item "B")]
    [("y", item "B"), ("x", item x)]]

theorem premise_only :
    checkStep .empty premiseOnly ask (chosen 1 "A") = some (pick (item "B")) ∧
      checkStep .empty premiseOnly ask (chosen 2 "C") = some (pick (item "B")) ∧
      Fixed.checkStep .empty premiseOnly ask (chosen 1 "A") = none ∧
      Fixed.checkStep .empty premiseOnly ask (chosen 2 "C") = none := by decide +kernel

/-- **The premise-only input is listed, and two distinct proofs reach one endpoint.** -/
theorem premise_only_listed :
    chosen 1 "A" ≠ chosen 2 "C" ∧
      (∃ n, (chosen 1 "A", pick (item "B")) ∈ listing (fun _ : ℕ => RelationEnv.empty) premiseOnly 0 n ask) ∧
      ∃ n, (chosen 2 "C", pick (item "B")) ∈ listing (fun _ : ℕ => RelationEnv.empty) premiseOnly 0 n ask := by
  refine ⟨by simp [chosen], ?_, ?_⟩
  · exact (stepValid_iff_listed _ _ 0 _ _ _).mp ((checkStep_eq_some_iff _ _ _).mp premise_only.1)
  · exact (stepValid_iff_listed _ _ 0 _ _ _).mp ((checkStep_eq_some_iff _ _ _).mp premise_only.2.1)

/-- **The fixed-input executor never lists these proofs.** -/
theorem premise_only_missed (n : ℕ) :
    (chosen 1 "A", pick (item "B")) ∉ stepsAt .empty premiseOnly n ask ∧
      (chosen 2 "C", pick (item "B")) ∉ stepsAt .empty premiseOnly n ask := by
  constructor <;> intro member <;> have valid := stepValid_of_mem_stepsAt .empty premiseOnly member
  · cases ((Fixed.checkStep_eq_some_iff .empty premiseOnly _).mpr valid).symm.trans premise_only.2.2.1
  · cases ((Fixed.checkStep_eq_some_iff .empty premiseOnly _).mpr valid).symm.trans premise_only.2.2.2

theorem premiseOnly_rewrites :
    premiseOnly.rewrites = [choose, observe "First" "A" "B", observe "Second" "C" "B"] := rfl

theorem choose_premises : choose.premises = [.congruence (look (.fvar "x")) (seen (.fvar "y"))] := rfl

/-- A literal request `Look(x)` has no fixed-input step. -/
theorem look_unanswered : ∀ n, stepsAt .empty premiseOnly n (look (.fvar "x")) = []
  | 0 => rfl
  | n + 1 => by
      have m0 : matchRule choose (look (.fvar "x")) = [] := by decide +kernel
      have m1 : matchRule (observe "First" "A" "B") (look (.fvar "x")) = [] := by decide +kernel
      have m2 : matchRule (observe "Second" "C" "B") (look (.fvar "x")) = [] := by decide +kernel
      simp [stepsAt, premiseOnly_rewrites, List.range_succ, m0, m1, m2]

/-- **The fixed-input reading has no step at all from `Ask`**: its request keeps `x` literal. -/
theorem fixed_no_step (target : Pattern) : ¬ Fixed.Step .empty premiseOnly ask target := by
  have m0 : matchRule choose ask = [[]] := by decide +kernel
  have m1 : matchRule (observe "First" "A" "B") ask = [] := by decide +kernel
  have m2 : matchRule (observe "Second" "C" "B") ask = [] := by decide +kernel
  have request : applyBindingsMoved? (captureSites choose) []
      (stepDepth (captureSites choose) (.congruence (look (.fvar "x")) (seen (.fvar "y")))) (look (.fvar "x")) =
        some (look (.fvar "x")) := by decide +kernel
  have nothing : ∀ n, stepsAt .empty premiseOnly n ask = [] := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
        simp [stepsAt, premiseOnly_rewrites, List.range_succ, m0, m1, m2, choose_premises,
          EngineCoded.premiseAtUsing_congruence, EngineCoded.stepPremiseAt, request, look_unanswered,
          ReferenceStep.premisesAtUsing]
  rintro ⟨w, valid⟩
  have listed := mem_stepsAt_of_stepValid .empty premiseOnly valid le_rfl
  rw [nothing] at listed
  cases listed

open RequestInputControls in
/-- **The binder example**: the public listing keeps the step whose reply mentions the outer variable and never
lists the one whose reply is private; the fixed-input executor does the reverse. -/
theorem binder_verdicts :
    (∃ n, (proof false, under yes) ∈ listing (fun _ : ℕ => RelationEnv.empty) (exampleLanguage false) 0 n subject) ∧
      (∀ n, (proof true, under yes) ∉
        listing (fun _ : ℕ => RelationEnv.empty) (exampleLanguage true) 0 n subject) ∧
      (∃ n, (proof true, under yes) ∈ stepsAt .empty (exampleLanguage true) n subject) ∧
      ∀ n, (proof false, under yes) ∉ stepsAt .empty (exampleLanguage false) n subject := by
  refine ⟨(stepValid_iff_listed _ _ 0 _ _ _).mp ((checkStep_eq_some_iff _ _ _).mp outer_recovered), ?_, ?_, ?_⟩
  · intro n member
    have := (checkStep_eq_some_iff _ _ _).mpr ((mem_listing _ _).mp member).2
    rw [private_declined] at this
    cases this
  · exact ⟨(proof true).depth, mem_stepsAt_of_stepValid .empty (exampleLanguage true)
      ((Fixed.checkStep_eq_some_iff .empty _ _).mp equal_indices_do_not_identify_binders.2) le_rfl⟩
  · intro n member
    have := (Fixed.checkStep_eq_some_iff .empty _ _).mpr (stepValid_of_mem_stepsAt .empty _ member)
    rw [equal_indices_do_not_identify_binders.1] at this
    cases this

def grid (lines : Pattern) := Pattern.apply "Grid" [lines]
def check (p : Pattern) := Pattern.apply "Check" [p]
def fine := Pattern.apply "Fine" []
def vec (elements : List Pattern) := Pattern.collection .vec elements none

/-- Every cell of every line passes: a quantified premise whose body is quantified. -/
def everyCell : RewriteRule :=
  ⟨"EveryCell", [], [.forAll "lines" "line" (.forAll "line" "cell" (.congruence (check (.fvar "cell")) fine))],
    grid (.fvar "lines"), fine, none⟩

def checkA : RewriteRule := ⟨"CheckA", [], [], check (item "A"), fine, none⟩

def nested := LanguageDef.Source.ofRows "Nested" [] [] [] [everyCell, checkA]

def table := vec [vec [item "A"], vec [item "A", item "A"]]

def cellProof (line : Pattern) : Witness :=
  .premiseStep (.rule 1 [] []) fine [] [("cell", item "A"), ("line", line), ("lines", table)]

def nestedProof : Witness :=
  .rule 0 [("lines", table)] [.forAll [.forAll [cellProof (vec [item "A"])],
    .forAll [cellProof (vec [item "A", item "A"]), cellProof (vec [item "A", item "A"])]]]

/-- **A nested quantified premise is checked publicly, and its step is listed.** -/
theorem nested_listed :
    checkStep .empty nested (grid table) nestedProof = some fine ∧
      ∃ n, (nestedProof, fine) ∈ listing (fun _ : ℕ => RelationEnv.empty) nested 0 n (grid table) := by
  have checked : checkStep .empty nested (grid table) nestedProof = some fine := by decide +kernel
  exact ⟨checked, (stepValid_iff_listed _ _ 0 _ _ _).mp ((checkStep_eq_some_iff _ _ _).mp checked)⟩

/-- **A bounded miss followed by discovery**: within fuel one the checker cannot yet answer the claim the
premise makes, within fuel two it does. A miss at a bound is not absence. -/
theorem fuel_miss : checkWithin .empty premiseOnly 1 (ask, chosen 1 "A") = none := by decide +kernel

theorem fuel_discovery : checkWithin .empty premiseOnly 2 (ask, chosen 1 "A") = some (pick (item "B")) := by
  decide +kernel

/-- **Nothing is listed within bound zero**, while every valid witness is listed from one more than its code on. -/
theorem listing_zero {ι : Type} [Coded ι] (env : ι → RelationEnv) (L : LanguageDef.Source) (index : ι) (source : Pattern) :
    listing env L index 0 source = [] := rfl

/-- **A miss beside a hit**: within the bound one past the code of the first proof of `Ask → Pick(B)`, that proof is
listed and the second proof of the same step is not yet; the second is listed from one past its own code. -/
theorem miss_beside_hit :
    (chosen 1 "A", pick (item "B")) ∈
        listing (fun _ : ℕ => RelationEnv.empty) premiseOnly 0 (code (chosen 1 "A") + 1) ask ∧
      (chosen 2 "C", pick (item "B")) ∉
        listing (fun _ : ℕ => RelationEnv.empty) premiseOnly 0 (code (chosen 1 "A") + 1) ask ∧
      (chosen 2 "C", pick (item "B")) ∈
        listing (fun _ : ℕ => RelationEnv.empty) premiseOnly 0 (code (chosen 2 "C") + 1) ask := by
  have smaller : code (chosen 1 "A") < code (chosen 2 "C") := by decide +kernel
  refine ⟨(mem_listing_iff _ _).mpr ⟨Nat.lt_succ_self _, (checkStep_eq_some_iff _ _ _).mp premise_only.1⟩,
    fun member => ?_, (mem_listing_iff _ _).mpr ⟨Nat.lt_succ_self _, (checkStep_eq_some_iff _ _ _).mp
      premise_only.2.1⟩⟩
  have below := ((mem_listing_iff _ _).mp member).1
  omega

end Examples

/-! ## The binder example, step by step -/

section Binder

open RequestInputControls (under echo yes outer consume produce exampleLanguage subject outer_recovered
  equal_indices_do_not_identify_binders)

/-- The rules of the binder example. -/
theorem binder_rule {privateName : Bool} {index : ℕ} {rule : RewriteRule}
    (found : (exampleLanguage privateName).rewrites[index]? = some rule) :
    rule = outer ∨ rule = consume ∨ rule = produce privateName := by
  have rules : (exampleLanguage privateName).rewrites = [outer, consume, produce privateName] := rfl
  rw [rules] at found
  rcases index with _ | _ | _ | index <;> simp at found
  · exact .inl found.symm
  · exact .inr (.inl found.symm)
  · exact .inr (.inr found.symm)

/-- A request whose names are all known reads no name from the result. -/
theorem enter_known {bs : Bindings} {source : Pattern} (known : Inputs.missing bs source = [])
    (result : Bindings) : Inputs.schematic.enter? bs source result = some bs := by
  simp only [Inputs.enter?, known, Inputs.additions, List.mapM_nil]
  rfl

theorem literal_request (sites : Frame) (bs : Bindings) (d : ℕ) (source : Pattern) (result : Bindings) :
    Inputs.literal.request? sites bs d source result = Inputs.literal.send sites bs d source := rfl

theorem literal_outputs (sites : Frame) (d : ℕ) (target value : Pattern) (entered : Option Bindings) :
    Inputs.literal.outputs sites d target value entered = matchPattern target value := rfl

theorem literal_resolve (bs : Bindings) (source : Pattern) (matched result : Bindings) :
    Inputs.literal.resolve? bs source matched result = mergeBindings bs matched := rfl

/-- The premise of `Body`, `p → q`, and the premise of `Receive`, `Echo(x) → Box(λ. x)`. -/
abbrev bodyPremise : Premise := .congruence (.fvar "p") (.fvar "q")
abbrev receivePremise : Premise := .congruence (echo (.fvar "x")) (under (.fvar "x"))

/-- The request of `Body` at `Box(λ. Ask(#0))` is `Ask(#0)`, whatever the premise returns. -/
theorem body_request (input : Inputs) (result : Bindings) :
    input.request? (input.start outer) [("p", RequestInputControls.ask (.bvar 0))]
      (input.level (input.start outer) bodyPremise) (.fvar "p") result =
        some (RequestInputControls.ask (.bvar 0)) := by
  cases input with
  | literal =>
      rw [literal_request]
      decide +kernel
  | schematic =>
      have entered := enter_known (bs := [("p", RequestInputControls.ask (.bvar 0))]) (source := .fvar "p")
        (by decide +kernel) result
      simp only [Inputs.request?, entered]
      decide +kernel

/-- The request of `Receive` at `Ask(#0)` is `Echo(#0)`, whatever the premise returns. -/
theorem receive_request (input : Inputs) (result : Bindings) :
    input.request? (input.start consume) [("x", .bvar 0)] (input.level (input.start consume) receivePremise)
      (echo (.fvar "x")) result = some (echo (.bvar 0)) := by
  cases input with
  | literal =>
      rw [literal_request]
      decide +kernel
  | schematic =>
      have entered := enter_known (bs := [("x", .bvar 0)]) (source := echo (.fvar "x")) (by decide +kernel) result
      simp only [Inputs.request?, entered]
      decide +kernel

/-- **Every step from `Echo(#0)` returns the reduct of `Echo`**: `Box(λ. #0)`, private to the box, when the name is
private, and `Box(λ. #1)`, the outer variable, when it is not. -/
theorem echo_target (input : Inputs) (privateName : Bool) {w : Witness} {c : Pattern}
    (valid : Inputs.StepValid input .empty (exampleLanguage privateName) (echo (.bvar 0)) w c) :
    ruleReduct? (produce privateName) [("z", .bvar 0)] input = some c := by
  cases valid with
  | rule found matched premises reduct =>
      rcases binder_rule found with rfl | rfl | rfl
      · have none' : input.matchLeft outer (echo (.bvar 0)) = [] := by cases input <;> decide +kernel
        rw [none'] at matched
        cases matched
      · have none' : input.matchLeft consume (echo (.bvar 0)) = [] := by cases input <;> decide +kernel
        rw [none'] at matched
        cases matched
      · have one : input.matchLeft (produce privateName) (echo (.bvar 0)) = [[("z", .bvar 0)]] := by
          cases input <;> cases privateName <;> decide +kernel
        rw [one, List.mem_singleton] at matched
        subst matched
        have empty : (produce privateName).premises = [] := rfl
        rw [empty] at premises
        cases premises
        exact reduct

/-- **No public step from `Ask(#0)` when the echoed name is private**: the only reply, `Box(λ. #0)`, names the
box's own binder, not the variable `x` of the request. -/
theorem private_ask {w : Witness} {c : Pattern} :
    ¬ StepValid .empty (exampleLanguage true) (RequestInputControls.ask (.bvar 0)) w c := by
  intro valid
  cases valid with
  | rule found matched premises _ =>
      rcases binder_rule found with rfl | rfl | rfl
      · have none' : Inputs.schematic.matchLeft outer (RequestInputControls.ask (.bvar 0)) = [] := by decide +kernel
        rw [none'] at matched
        cases matched
      · have one : Inputs.schematic.matchLeft consume (RequestInputControls.ask (.bvar 0)) = [[("x", .bvar 0)]] := by
          decide +kernel
        rw [one, List.mem_singleton] at matched
        subst matched
        have stated : consume.premises = [receivePremise] := rfl
        rw [stated] at premises
        cases premises with
        | cons first _ =>
            cases first with
            | base based _ => exact absurd based (by decide)
            | step ends requested inner outputs _ =>
                simp only [stepEndpoints, Option.some.injEq, Prod.mk.injEq] at ends
                obtain ⟨rfl, rfl⟩ := ends
                rw [receive_request] at requested
                cases requested
                have reply := echo_target .schematic true inner
                have reduced : ruleReduct? (produce true) [("z", .bvar 0)] .schematic = some (under (.bvar 0)) := by
                  decide +kernel
                rw [reduced] at reply
                cases reply
                rw [enter_known (bs := [("x", .bvar 0)]) (source := echo (.fvar "x")) (by decide +kernel)] at outputs
                have declined : Inputs.schematic.outputs (Inputs.schematic.start consume)
                    (Inputs.schematic.level (Inputs.schematic.start consume) receivePremise) (under (.fvar "x"))
                    (under (.bvar 0)) (some [("x", .bvar 0)]) = [] := by decide +kernel
                rw [declined] at outputs
                cases outputs
      · have none' : Inputs.schematic.matchLeft (produce true) (RequestInputControls.ask (.bvar 0)) = [] := by
          decide +kernel
        rw [none'] at matched
        cases matched

/-- **No step from `Ask(#0)` with fixed inputs when the echoed name is not private**: the reply `Box(λ. #1)` is read
literally, so `x` would be both `#0` and `#1`. -/
theorem literal_ask {w : Witness} {c : Pattern} :
    ¬ Fixed.StepValid .empty (exampleLanguage false) (RequestInputControls.ask (.bvar 0)) w c := by
  intro valid
  cases valid with
  | rule found matched premises _ =>
      rcases binder_rule found with rfl | rfl | rfl
      · have none' : Inputs.literal.matchLeft outer (RequestInputControls.ask (.bvar 0)) = [] := by decide +kernel
        rw [none'] at matched
        cases matched
      · have one : Inputs.literal.matchLeft consume (RequestInputControls.ask (.bvar 0)) = [[("x", .bvar 0)]] := by
          decide +kernel
        rw [one, List.mem_singleton] at matched
        subst matched
        have stated : consume.premises = [receivePremise] := rfl
        rw [stated] at premises
        cases premises with
        | cons first _ =>
            cases first with
            | base based _ => exact absurd based (by decide)
            | step ends requested inner outputs resolved =>
                simp only [stepEndpoints, Option.some.injEq, Prod.mk.injEq] at ends
                obtain ⟨rfl, rfl⟩ := ends
                rw [receive_request] at requested
                cases requested
                have reply := echo_target .literal false inner
                have reduced : ruleReduct? (produce false) [("z", .bvar 0)] .literal = some (under (.bvar 1)) := by
                  decide +kernel
                rw [reduced] at reply
                cases reply
                have read : matchPattern (under (.fvar "x")) (under (.bvar 1)) = [[("x", .bvar 1)]] := by
                  decide +kernel
                rw [literal_outputs, read, List.mem_singleton] at outputs
                subst outputs
                have clash : mergeBindings [("x", .bvar 0)] [("x", .bvar 1)] = none := by decide +kernel
                rw [literal_resolve, clash] at resolved
                cases resolved
      · have none' : Inputs.literal.matchLeft (produce false) (RequestInputControls.ask (.bvar 0)) = [] := by
          decide +kernel
        rw [none'] at matched
        cases matched

/-- A step from `Box(λ. Ask(#0))` asks for a step from `Ask(#0)`. -/
theorem subject_asks (input : Inputs) (privateName : Bool) {w : Witness} {c : Pattern}
    (valid : Inputs.StepValid input .empty (exampleLanguage privateName) subject w c) :
    ∃ step candidate, Inputs.StepValid input .empty (exampleLanguage privateName)
      (RequestInputControls.ask (.bvar 0)) step candidate := by
  cases valid with
  | rule found matched premises _ =>
      rcases binder_rule found with rfl | rfl | rfl
      · have one : input.matchLeft outer subject = [[("p", RequestInputControls.ask (.bvar 0))]] := by
          cases input <;> decide +kernel
        rw [one, List.mem_singleton] at matched
        subst matched
        have stated : outer.premises = [bodyPremise] := rfl
        rw [stated] at premises
        cases premises with
        | cons first _ =>
            cases first with
            | base based _ => exact absurd based (by decide)
            | step ends requested inner _ _ =>
                simp only [stepEndpoints, Option.some.injEq, Prod.mk.injEq] at ends
                obtain ⟨rfl, rfl⟩ := ends
                rw [body_request] at requested
                cases requested
                exact ⟨_, _, inner⟩
      · have none' : input.matchLeft consume subject = [] := by cases input <;> decide +kernel
        rw [none'] at matched
        cases matched
      · have none' : input.matchLeft (produce privateName) subject = [] := by
          cases input <;> cases privateName <;> decide +kernel
        rw [none'] at matched
        cases matched

/-- **The binder example at the level of steps**, by inversion over its three rules: `Box(λ. Ask(#0))` steps to
`Box(λ. Yes)` publicly exactly when the echoed name is not private, and with fixed inputs exactly when it is. In
the two failing cases there is no step from `Box(λ. Ask(#0))` at all. -/
theorem binder_steps :
    Step .empty (exampleLanguage false) subject (under yes) ∧
      (∀ t, ¬ Step .empty (exampleLanguage true) subject t) ∧
      Fixed.Step .empty (exampleLanguage true) subject (under yes) ∧
      ∀ t, ¬ Fixed.Step .empty (exampleLanguage false) subject t := by
  refine ⟨⟨_, (checkStep_eq_some_iff _ _ _).mp outer_recovered⟩, ?_,
    ⟨_, (Fixed.checkStep_eq_some_iff .empty _ _).mp equal_indices_do_not_identify_binders.2⟩, ?_⟩
  · rintro t ⟨w, valid⟩
    obtain ⟨_, _, asked⟩ := subject_asks .schematic true valid
    exact private_ask asked
  · rintro t ⟨w, valid⟩
    obtain ⟨_, _, asked⟩ := subject_asks .literal false valid
    exact literal_ask asked

end Binder

/-! ## Checking is decidable -/

theorem decidable_of_computable {α β : Type} [Coded α] [Coded β] {R : α → β → Prop} [∀ a b, Decidable (R a b)]
    (computes : CodeComputable fun x : α × β => decide (R x.1 x.2)) : DecidableOnCodes R := by
  obtain ⟨track, computable, tracks⟩ := computes
  refine ⟨fun p => track (Nat.pair p.1 p.2) == 1, ?_, fun a b => ?_⟩
  · exact (Primrec.beq.to_comp).comp (computable.comp (Primrec₂.natPair.to_comp.comp Computable.fst
      Computable.snd)) (Computable.const 1)
  · have tracked := tracks (a, b)
    rw [code_pair] at tracked
    show (track (Nat.pair (code a) (code b)) == 1) = true ↔ R a b
    rw [tracked]
    by_cases holds : R a b <;> simp [holds]

/-- **Checking a witness is decidable on codes** when the tuples are computable. -/
theorem witnessed_decidable (L : LanguageDef.Source) (E : RelationEnv) (relations : CodeComputable₂ E.tuples) :
    DecidableOnCodes (fun s (p : Witness × Pattern) => StepValid E L s p.1 p.2) := by
  have base := checkStep_computable (env := fun _ : ℕ => E) L (relations.comp snd)
  have checker : CodeComputable fun x : Pattern × (Witness × Pattern) =>
      decide (checkStep E L x.1 x.2.1 = some x.2.2) :=
    (beq_of_injective (EngineCoded.Schematic.option_code_injective patternCode_injective')).comp
      (pair (base.comp (pair (const 0) (pair fst (fst.comp snd)))) (option_some (snd.comp snd)))
  have : ∀ (s : Pattern) (p : Witness × Pattern), Decidable (StepValid E L s p.1 p.2) := fun s p =>
    decidable_of_iff _ (checkStep_eq_some_iff E L p.1)
  exact decidable_of_computable (checker.of_eq fun x => decide_eq_decide.mpr (checkStep_eq_some_iff E L x.2.1))

/-! ## Providers known through an enumeration -/

/-- **The tuples of a family of environments are enumerable on codes**, in the index as well. -/
def ProviderEnumerable {ι : Type} [Coded ι] (env : ι → RelationEnv) : Prop :=
  EnumerableOnCodes fun (q : ι × String × List Pattern) (tuple : List Pattern) => tuple ∈ (env q.1).tuples q.2.1 q.2.2

theorem program_of_provider {ι : Type} [Coded ι] {env : ι → RelationEnv} (provider : ProviderEnumerable env) :
    ∃ program : Code, ∀ (q : ι × String × List Pattern) (tuple : List Pattern),
      (program.eval (Encodable.encode (code q, code tuple))).Dom ↔ tuple ∈ (env q.1).tuples q.2.1 q.2.2 := by
  obtain ⟨listed, re, agrees⟩ := provider
  obtain ⟨program, compiled⟩ := RelationalHosting.Effective.implement re
  exact ⟨program, fun q tuple => ((RelationalHosting.Effective.available program _).symm.trans
    (compiled _).symm).trans (agrees q tuple)⟩

/-- **The listing of an index within a bound**, using the tuples a program accepts within that bound. -/
def providerListing {ι : Type} [Coded ι] (program : Code) (L : LanguageDef.Source) (index : ι) (bound : ℕ)
    (source : Pattern) : List (Witness × Pattern) :=
  listing (fun x : ι × ℕ => stageEnv program x.1 x.2) L (index, bound) bound source

theorem providerListing_computable {ι : Type} [Coded ι] (program : Code) (L : LanguageDef.Source) :
    CodeComputable fun x : ι × ℕ × Pattern => providerListing program L x.1 x.2.1 x.2.2 :=
  ((listing_computable (fun x : ι × ℕ => stageEnv program x.1 x.2) L (stages_computable program)).comp
    (pair (pair fst (fst.comp snd)) (pair (fst.comp snd) (snd.comp snd)))).of_eq fun _ => rfl

/-- **A witnessed public step is listed exactly from some bound on**, with a provider known only through a
program enumerating its tuples. -/
theorem providerListing_iff {ι : Type} [Coded ι] (env : ι → RelationEnv) (L : LanguageDef.Source) (program : Code)
    (graph : ∀ (q : ι × String × List Pattern) (tuple : List Pattern),
      (program.eval (Encodable.encode (code q, code tuple))).Dom ↔ tuple ∈ (env q.1).tuples q.2.1 q.2.2)
    (index : ι) (source : Pattern) (w : Witness) (target : Pattern) :
    StepValid (env index) L source w target ↔ ∃ bound, (w, target) ∈ providerListing program L index bound source := by
  let approx := enumerated env program graph index
  constructor
  · intro valid
    obtain ⟨n, checked⟩ := EngineCoded.Schematic.checkStep_exhaust approx ((checkStep_eq_some_iff _ L w).mpr valid)
    refine ⟨max n (code w + 1), (mem_listing _ L).mpr ⟨⟨code w, by omega,
      EngineCoded.Schematic.witness.read_code w⟩, ?_⟩⟩
    exact (checkStep_eq_some_iff _ L w).mp
      (EngineCoded.Schematic.checkStep_mono (approx.mono (le_max_left _ _)) checked)
  · rintro ⟨bound, listed⟩
    exact (checkStep_eq_some_iff _ L w).mp (EngineCoded.Schematic.checkStep_mono (approx.sub bound)
      ((checkStep_eq_some_iff _ L w).mpr ((mem_listing _ L).mp listed).2))

/-! ## A computable family of languages -/

section Languages

variable {ι : Type} [Coded ι] (env : ι → RelationEnv) (language : ι → LanguageDef.Source)

/-- **The listing is computable on codes uniformly in the language**: for a family of environments whose tuples are
computable on codes and a family of languages whose rules are, in the index, the bound and the source. -/
theorem listing_uniform (relations : TuplesComputable env)
    (rewrites : CodeComputable fun i => (language i).rewrites) :
    CodeComputable fun x : ι × ℕ × Pattern => listing env (language x.1) x.1 x.2.1 x.2.2 :=
  list_filterMap (image := fun (x : ι × ℕ × Pattern) w =>
      (checkStep (env x.1) (language x.1) x.2.2 w).map fun target => (w, target))
    (EngineCoded.Schematic.witness.upTo_computable.comp (fst.comp snd))
    (mapOf (fun (y : (ι × ℕ × Pattern) × Witness) target => (y.2, target))
      ((EngineCoded.Schematic.Uniform.checkStep_uniform relations rewrites).comp
        (pair (fst.comp fst) (pair (snd.comp (snd.comp fst)) snd)))
      (pair (snd.comp fst) snd))

/-- A step within one stage of a family of languages. -/
def FamilyStep (x y : ι × Pattern) : Prop := x.1 = y.1 ∧ Step (env x.1) (language x.1) x.2 y.2

omit [Coded ι] in
theorem family_paths {index : ι} {source target : Pattern} :
    Relation.ReflTransGen (FamilyStep env language) (index, source) (index, target) ↔
      Relation.ReflTransGen (Step (env index) (language index)) source target := by
  constructor
  · intro path
    have general : ∀ y, Relation.ReflTransGen (FamilyStep env language) (index, source) y →
        y.1 = index ∧ Relation.ReflTransGen (Step (env index) (language index)) source y.2 := by
      intro y reach
      induction reach with
      | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
      | tail _ last recurse =>
          obtain ⟨same, earlier⟩ := recurse
          obtain ⟨stage, step⟩ := last
          refine ⟨stage.symm.trans same, earlier.tail ?_⟩
          rw [← same]
          exact step
    exact (general _ path).2
  · intro path
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ last recurse => exact recurse.tail ⟨rfl, last⟩

/-- Any exact listing computable on codes, uniform in the index, lists the witnessed steps and the steps of every
stage of a family of languages. -/
theorem family_steps_of_listing {next : ℕ → ι × Pattern → List (Witness × Pattern)}
    (computes : CodeComputable₂ next)
    (exact : ∀ x w t, StepValid (env x.1) (language x.1) x.2 w t ↔ ∃ n, (w, t) ∈ next n x) :
    EnumerableOnCodes (fun (x : ι × Pattern) (p : Witness × Pattern) =>
        StepValid (env x.1) (language x.1) x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : ι × Pattern) (t : Pattern) => Step (env x.1) (language x.1) x.2 t) := by
  have targets : CodeComputable₂ fun (n : ℕ) (x : ι × Pattern) => (next n x).map Prod.snd :=
    list_map computes (snd.comp snd)
  have steps : ∀ (x : ι × Pattern) (t : Pattern),
      Step (env x.1) (language x.1) x.2 t ↔ ∃ n, t ∈ (next n x).map Prod.snd := by
    intro x t
    constructor
    · rintro ⟨w, valid⟩
      obtain ⟨n, inside⟩ := (exact x w t).mp valid
      exact ⟨n, List.mem_map.mpr ⟨_, inside, rfl⟩⟩
    · rintro ⟨n, member⟩
      obtain ⟨⟨w, y⟩, inside, rfl⟩ := List.mem_map.mp member
      exact ⟨w, (exact x w y).mpr ⟨n, inside⟩⟩
  exact ⟨enumerableOnCodes_of_bounded witnessTarget_injective computes (fun x p => exact x p.1 p.2),
    enumerableOnCodes_of_bounded patternCode_injective' targets steps⟩

/-- Any exact listing computable on codes, uniform in the index, lists the stage-tagged relations of a family of
languages, its paths included. -/
theorem family_of_listing (injective : Function.Injective (code : ι → ℕ))
    {next : ℕ → ι × Pattern → List (Witness × Pattern)} (computes : CodeComputable₂ next)
    (exact : ∀ x w t, StepValid (env x.1) (language x.1) x.2 w t ↔ ∃ n, (w, t) ∈ next n x) :
    EnumerableOnCodes (fun (x : ι × Pattern) (p : Witness × Pattern) =>
        StepValid (env x.1) (language x.1) x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : ι × Pattern) (t : Pattern) => Step (env x.1) (language x.1) x.2 t) ∧
      EnumerableOnCodes (Relation.ReflTransGen (FamilyStep env language)) := by
  obtain ⟨witnessed, stepped⟩ := family_steps_of_listing env language computes exact
  have steps : ∀ (x : ι × Pattern) (t : Pattern),
      Step (env x.1) (language x.1) x.2 t ↔ ∃ n, t ∈ (next n x).map Prod.snd := by
    intro x t
    constructor
    · rintro ⟨w, valid⟩
      obtain ⟨n, inside⟩ := (exact x w t).mp valid
      exact ⟨n, List.mem_map.mpr ⟨_, inside, rfl⟩⟩
    · rintro ⟨n, member⟩
      obtain ⟨⟨w, y⟩, inside, rfl⟩ := List.mem_map.mp member
      exact ⟨w, (exact x w y).mpr ⟨n, inside⟩⟩
  have pairs : Function.Injective (code : ι × Pattern → ℕ) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ same
    obtain ⟨hi, ha⟩ := Nat.pair_eq_pair.mp same
    exact Prod.ext (injective hi) (patternCode_injective' ha)
  refine ⟨witnessed, stepped, ?_⟩
  have stage : CodeComputable₂ fun (n : ℕ) (x : ι × Pattern) => (next n x).map fun p => (x.1, p.2) :=
    list_map (image := fun (y : ℕ × (ι × Pattern)) (p : Witness × Pattern) => (y.2.1, p.2)) computes
      (pair (fst.comp (snd.comp fst)) (snd.comp snd))
  refine EnumerableSteps.paths_enumerable pairs stage fun x y => ?_
  constructor
  · rintro ⟨same, step⟩
    obtain ⟨n, member⟩ := (steps x y.2).mp step
    obtain ⟨p, inside, reached⟩ := List.mem_map.mp member
    refine ⟨n, List.mem_map.mpr ⟨p, inside, ?_⟩⟩
    rw [reached, same]
  · rintro ⟨n, member⟩
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp member
    exact ⟨rfl, (steps x p.2).mpr ⟨n, List.mem_map.mpr ⟨p, inside, rfl⟩⟩⟩

/-- **One program lists every language of a computable family**: when the tuples are computable on codes in the
index and the rules are too, the witnessed public steps and the steps of every stage are enumerable on codes. -/
theorem family_steps_enumerable (relations : TuplesComputable env)
    (rewrites : CodeComputable fun i => (language i).rewrites) :
    EnumerableOnCodes (fun (x : ι × Pattern) (p : Witness × Pattern) =>
        StepValid (env x.1) (language x.1) x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : ι × Pattern) (t : Pattern) => Step (env x.1) (language x.1) x.2 t) :=
  family_steps_of_listing env language (next := fun n x => listing env (language x.1) x.1 n x.2)
    (((listing_uniform env language relations rewrites).comp (pair (fst.comp snd) (pair fst (snd.comp snd)))).of_eq
      fun _ => rfl)
    (fun x w t => stepValid_iff_listed env (language x.1) x.1 x.2 w t)

/-- **Uniformity over a computable family of languages and environments**, paths included. -/
theorem family_enumerable (injective : Function.Injective (code : ι → ℕ)) (relations : TuplesComputable env)
    (rewrites : CodeComputable fun i => (language i).rewrites) :
    EnumerableOnCodes (fun (x : ι × Pattern) (p : Witness × Pattern) =>
        StepValid (env x.1) (language x.1) x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : ι × Pattern) (t : Pattern) => Step (env x.1) (language x.1) x.2 t) ∧
      EnumerableOnCodes (Relation.ReflTransGen (FamilyStep env language)) :=
  family_of_listing env language injective (next := fun n x => listing env (language x.1) x.1 n x.2)
    (((listing_uniform env language relations rewrites).comp (pair (fst.comp snd) (pair fst (snd.comp snd)))).of_eq
      fun _ => rfl)
    (fun x w t => stepValid_iff_listed env (language x.1) x.1 x.2 w t)

/-- **Uniformity over a computable family of languages with enumerable providers**: the tuples need only be
enumerable on codes in the index, the rules computable on codes in it. -/
theorem family_enumerable_of_provider (injective : Function.Injective (code : ι → ℕ))
    (provider : ProviderEnumerable env) (rewrites : CodeComputable fun i => (language i).rewrites) :
    EnumerableOnCodes (fun (x : ι × Pattern) (p : Witness × Pattern) =>
        StepValid (env x.1) (language x.1) x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : ι × Pattern) (t : Pattern) => Step (env x.1) (language x.1) x.2 t) ∧
      EnumerableOnCodes (Relation.ReflTransGen (FamilyStep env language)) := by
  obtain ⟨program, graph⟩ := program_of_provider provider
  exact family_of_listing env language injective
    (next := fun n x => providerListing program (language x.1) x.1 n x.2)
    (((listing_uniform (fun y : ι × ℕ => stageEnv program y.1 y.2) (fun y => language y.1)
      (stages_computable program) (rewrites.comp fst)).comp
        (pair (pair (fst.comp snd) fst) (pair fst (snd.comp snd)))).of_eq fun _ => rfl)
    (fun x w t => providerListing_iff env (language x.1) program graph x.1 x.2 w t)

end Languages

/-- **The provider form for a family of presented pairs** `ι → LanguageDef.Source × RelationEnv`: one program lists the
family when its rules are computable on codes in the index and its tuples are enumerable on codes in it. -/
theorem pairs_enumerable_of_provider {ι : Type} [Coded ι] (family : ι → LanguageDef.Source × RelationEnv)
    (injective : Function.Injective (code : ι → ℕ)) (provider : ProviderEnumerable fun i => (family i).2)
    (rewrites : CodeComputable fun i => (family i).1.rewrites) :
    EnumerableOnCodes (fun (x : ι × Pattern) (p : Witness × Pattern) =>
        StepValid (family x.1).2 (family x.1).1 x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : ι × Pattern) (t : Pattern) => Step (family x.1).2 (family x.1).1 x.2 t) ∧
      EnumerableOnCodes (Relation.ReflTransGen (FamilyStep (fun i => (family i).2) fun i => (family i).1)) :=
  family_enumerable_of_provider (fun i => (family i).2) (fun i => (family i).1) injective provider rewrites

/-- **The languages with given rules, as a family indexed by the rules**: without external tuples, the public step,
its witnesses and its finite paths are enumerable on codes as relations of the rules, the source and the target.
Lists of rules are determined by their codes (`Uniform.Decode.rules_injective`). -/
theorem rule_lists_enumerable (base : LanguageDef.Source) :
    EnumerableOnCodes (fun (x : List RewriteRule × Pattern) (p : Witness × Pattern) =>
        StepValid RelationEnv.empty { base with rewrites := x.1 } x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : List RewriteRule × Pattern) (t : Pattern) =>
        Step RelationEnv.empty { base with rewrites := x.1 } x.2 t) ∧
      EnumerableOnCodes (Relation.ReflTransGen (FamilyStep (fun _ : List RewriteRule => RelationEnv.empty)
        fun rules => { base with rewrites := rules })) :=
  family_enumerable (fun _ : List RewriteRule => RelationEnv.empty) (fun rules => { base with rewrites := rules })
    EngineCoded.Schematic.Uniform.Decode.rules_injective ((const []).of_eq fun _ => rfl)
    (CodeComputable.id.of_eq fun _ => rfl)

/-- Languages with the same rules have the same witnessed public steps (`Uniform.checkStep_language`). -/
theorem stepValid_language {E : RelationEnv} {L L' : LanguageDef.Source} (same : L.rewrites = L'.rewrites)
    {s t : Pattern} {w : Witness} : StepValid E L s w t ↔ StepValid E L' s w t := by
  rw [← checkStep_eq_some_iff E L w, ← checkStep_eq_some_iff E L' w,
    EngineCoded.Schematic.Uniform.checkStep_language E same]

/-- Languages with the same rules have the same public step. -/
theorem step_language {E : RelationEnv} {L L' : LanguageDef.Source} (same : L.rewrites = L'.rewrites) :
    Step E L = Step E L' := by
  funext s t
  exact propext (exists_congr fun _ => stepValid_language same)

/-- **One program lists the public step of every language**: without external tuples, one relation enumerable on
codes gives, for every language read from the code of its rules, the witnessed public step, the step and its finite
paths. -/
theorem every_language_enumerable :
    (∃ listed : ℕ × ℕ → Prop, REPred listed ∧ ∀ (L : LanguageDef.Source) (s : Pattern) (p : Witness × Pattern),
        listed (code (L.rewrites, s), code p) ↔ StepValid RelationEnv.empty L s p.1 p.2) ∧
      (∃ listed : ℕ × ℕ → Prop, REPred listed ∧ ∀ (L : LanguageDef.Source) (s t : Pattern),
        listed (code (L.rewrites, s), code t) ↔ Step RelationEnv.empty L s t) ∧
      (∃ listed : ℕ × ℕ → Prop, REPred listed ∧ ∀ (L : LanguageDef.Source) (s t : Pattern),
        listed (code (L.rewrites, s), code (L.rewrites, t)) ↔
          Relation.ReflTransGen (Step RelationEnv.empty L) s t) := by
  obtain ⟨⟨witnessed, enumerable, agrees⟩, ⟨stepped, enumerable', agrees'⟩, ⟨reached, enumerable'', agrees''⟩⟩ :=
    rule_lists_enumerable (LanguageDef.Source.empty "")
  refine ⟨⟨witnessed, enumerable, fun L s p => ?_⟩, ⟨stepped, enumerable', fun L s t => ?_⟩,
    ⟨reached, enumerable'', fun L s t => ?_⟩⟩
  · exact (agrees (L.rewrites, s) p).trans
      (stepValid_language (L := { LanguageDef.Source.empty "" with rewrites := L.rewrites }) (L' := L) rfl)
  · exact (agrees' (L.rewrites, s) t).trans (iff_of_eq (congrFun (congrFun
      (step_language (E := RelationEnv.empty) (L := { LanguageDef.Source.empty "" with rewrites := L.rewrites }) (L' := L)
        rfl) s) t))
  · exact (agrees'' (L.rewrites, s) (L.rewrites, t)).trans ((family_paths _ _).trans (iff_of_eq
      (congrArg (fun R => Relation.ReflTransGen R s t)
        (step_language (E := RelationEnv.empty) (L := { LanguageDef.Source.empty "" with rewrites := L.rewrites })
          (L' := L) rfl))))

/-- Any exact listing computable on codes, uniform in the index, lists the stage-tagged relations. -/
theorem uniform_of_listing {ι : Type} [Coded ι] (env : ι → RelationEnv) (L : LanguageDef.Source)
    (injective : Function.Injective (code : ι → ℕ)) {next : ℕ → ι × Pattern → List (Witness × Pattern)}
    (computes : CodeComputable₂ next) (exact : ∀ x w t, StepValid (env x.1) L x.2 w t ↔ ∃ n, (w, t) ∈ next n x) :
    EnumerableOnCodes (fun (x : ι × Pattern) (p : Witness × Pattern) => StepValid (env x.1) L x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : ι × Pattern) (t : Pattern) => Step (env x.1) L x.2 t) ∧
      EnumerableOnCodes (Relation.ReflTransGen (StageStep env L)) :=
  family_of_listing env (fun _ => L) injective computes exact

/-- **Uniformity over a family of environments with enumerable providers**: one program lists the witnessed
steps, the steps and the paths of every stage when the tuples are enumerable on codes in the index as well. -/
theorem uniform_enumerable_of_provider {ι : Type} [Coded ι] (env : ι → RelationEnv) (L : LanguageDef.Source)
    (injective : Function.Injective (code : ι → ℕ)) (provider : ProviderEnumerable env) :
    EnumerableOnCodes (fun (x : ι × Pattern) (p : Witness × Pattern) => StepValid (env x.1) L x.2 p.1 p.2) ∧
      EnumerableOnCodes (fun (x : ι × Pattern) (t : Pattern) => Step (env x.1) L x.2 t) ∧
      EnumerableOnCodes (Relation.ReflTransGen (StageStep env L)) := by
  obtain ⟨program, graph⟩ := program_of_provider provider
  exact uniform_of_listing env L injective (next := fun n x => providerListing program L x.1 n x.2)
    (((providerListing_computable program L).comp (pair (fst.comp snd) (pair fst (snd.comp snd)))).of_eq
      fun _ => rfl)
    (fun x w t => providerListing_iff env L program graph x.1 x.2 w t)

/-- **The strongest boundary for one environment**: the public step is enumerable on codes, with its witnesses
and along paths, when the tuples the environment provides form a relation enumerable on codes. -/
theorem public_step_enumerable_of_provider (L : LanguageDef.Source) (E : RelationEnv)
    (provider : EnumerableOnCodes fun (q : String × List Pattern) (tuple : List Pattern) => tuple ∈ E.tuples q.1 q.2) :
    EnumerableOnCodes (fun s (p : Witness × Pattern) => StepValid E L s p.1 p.2) ∧
      EnumerableOnCodes (Step E L) ∧ EnumerableOnCodes (Relation.ReflTransGen (Step E L)) := by
  have lifted : ProviderEnumerable (fun _ : ℕ => E) := by
    obtain ⟨listed, re, agrees⟩ := provider
    refine ⟨fun p => listed (p.1.unpair.2, p.2), Partrec.comp re ((Primrec.pair (Primrec.snd.comp
      (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to_comp), fun q tuple => ?_⟩
    show listed ((code q).unpair.2, code tuple) ↔ _
    rw [code_pair, Nat.unpair_pair]
    exact agrees q.2 tuple
  obtain ⟨program, graph⟩ := program_of_provider lifted
  exact ScopedSearch.witnessed_and_reachable (fun s w t => StepValid E L s w t)
    (next := fun n s => providerListing program L (0 : ℕ) n s)
    (((providerListing_computable program L).comp (pair (const 0) (pair fst snd))).of_eq fun _ => rfl)
    (fun s w t => providerListing_iff (fun _ : ℕ => E) L program graph 0 s w t)

/-- Computable tuples form an enumerable relation, so `public_step_enumerable` is a special case. -/
theorem provider_of_computable (E : RelationEnv) (relations : CodeComputable₂ E.tuples) :
    EnumerableOnCodes fun (q : String × List Pattern) (tuple : List Pattern) => tuple ∈ E.tuples q.1 q.2 :=
  (decidable_of_computable (R := fun (q : String × List Pattern) (tuple : List Pattern) => tuple ∈ E.tuples q.1 q.2)
    ((EngineCoded.Schematic.mem_computable (EngineCoded.Schematic.list_code_injective patternCode_injective')
      (relations.comp fst) snd).of_eq fun _ => rfl)).enumerable

theorem computable_of_tracked {f : ℕ × ℕ → ℕ} (tracked : CodeComputable f) : Computable f := by
  obtain ⟨track, computable, tracks⟩ := tracked
  exact (computable.comp (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)).of_eq fun x => by
    have same := tracks x
    rw [code_pair, code_nat, code_nat, code_nat] at same
    exact same

/-- **For one rule and one relation with at most one tuple per request, the step is enumerable exactly when the
tuples are.** -/
theorem accept_step_iff_provider (test : Pattern → Bool) :
    EnumerableOnCodes (Step (accept test) language) ↔
      EnumerableOnCodes fun (q : String × List Pattern) (tuple : List Pattern) =>
        tuple ∈ (accept test).tuples q.1 q.2 := by
  constructor
  · rintro ⟨listed, re, agrees⟩
    let read := EngineCoded.Schematic.patterns.read
    let guard : ℕ × ℕ → ℕ := fun x => if code (read x.1.unpair.2) = x.1.unpair.2 ∧ code (read x.2) = x.2 ∧
      (read x.1.unpair.2).length = 1 ∧ x.2 = x.1.unpair.2 then 1 else 0
    have guarded : Computable guard := by
      have readComputable := EngineCoded.Schematic.patterns.computable
      refine computable_of_tracked ((CodeComputable.ite (and (nat_eq (code'.comp (readComputable.comp
          (Decoder.unpair_snd.comp fst))) (Decoder.unpair_snd.comp fst)) (and (nat_eq (code'.comp
          (readComputable.comp snd)) snd) (and (nat_eq (list_length (readComputable.comp
          (Decoder.unpair_snd.comp fst))) (const 1)) (nat_eq snd (Decoder.unpair_snd.comp fst)))))
        (const 1) (const 0)).of_eq fun x => ?_)
      simp only [guard, Bool.and_eq_true, decide_eq_true_eq]
      rfl
    let head : ℕ × ℕ → ℕ := fun x => code ((read x.1.unpair.2).getD 0 (.bvar 0))
    have headed : Computable head := computable_of_tracked (code'.comp (list_getD _
      (EngineCoded.Schematic.patterns.computable.comp (Decoder.unpair_snd.comp fst)) (const 0)))
    have runs : Partrec fun x : ℕ × ℕ => cond (guard x == 1)
        (Part.assert (listed (head x, code answer)) fun _ => Part.some ()) Part.none :=
      Partrec.cond ((Primrec.beq.to_comp).comp guarded (Computable.const 1))
        (Partrec.comp re (headed.pair (Computable.const _))) Partrec.none
    refine ⟨_, (Partrec.dom_re runs), fun q tuple => ?_⟩
    rcases q with ⟨name, request⟩
    have unfolded : guard (code (name, request), code tuple) =
        if request.length = 1 ∧ tuple = request then 1 else 0 := by
      simp only [guard, read, code_pair, Nat.unpair_pair, EngineCoded.Schematic.patterns.read_code, true_and]
      congr 1
      exact propext ⟨fun h => ⟨h.1, EngineCoded.Schematic.list_code_injective patternCode_injective' h.2⟩,
        fun h => ⟨h.1, h.2 ▸ rfl⟩⟩
    have headIs : head (code (name, request), code tuple) = code (request.getD 0 (.bvar 0)) := by
      simp only [head, read, code_pair, Nat.unpair_pair, EngineCoded.Schematic.patterns.read_code]
    show (cond (guard (code (name, request), code tuple) == 1)
      (Part.assert (listed (head (code (name, request), code tuple), code answer)) fun _ => Part.some ())
        Part.none).Dom ↔ _
    rw [unfolded, headIs]
    rcases request with _ | ⟨p, _ | ⟨other, rest⟩⟩
    · simp [accept]
    · by_cases same : tuple = [p]
      · subst same
        simp only [List.length_singleton, and_self, ↓reduceIte, beq_self_eq_true, Bool.cond_true]
        change (Part.assert (listed (code p, code answer)) fun _ => Part.some ()).Dom ↔
          [p] ∈ (accept test).tuples name [p]
        rw [show (Part.assert (listed (code p, code answer)) fun _ => Part.some ()).Dom ↔
            listed (code p, code answer) from ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩,
          agrees, ScopedSearch.Parameter.steps]
        simp [accept]
      · have no : ¬ ([p].length = 1 ∧ tuple = [p]) := fun h => same h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false no)]
        simp [accept, same]
    · simp [accept]
  · intro provider
    exact (public_step_enumerable_of_provider language (accept test) provider).2.1

/-! ## Languages that vary -/

/-- `Ask` steps to the answer. -/
def answerRule : RewriteRule := ⟨"Answer", [], [], ask, answer, none⟩

/-- Stage `n` has the answer rule exactly when its verdict holds. Each stage is a finite description; the family is
not effective. -/
noncomputable def stageLanguage (n : ℕ) : LanguageDef.Source :=
  if stageBit n then LanguageDef.Source.ofRows "Answer" [] [] [] [answerRule] else LanguageDef.Source.ofRows "Silent" [] [] [] []

theorem stageLanguage_step (n : ℕ) : Step RelationEnv.empty (stageLanguage n) ask answer ↔ stageBit n = true := by
  unfold stageLanguage
  cases verdict : stageBit n with
  | true =>
      simp only [↓reduceIte]
      exact iff_of_true ⟨.rule 0 [] [], (checkStep_eq_some_iff _ _ _).mp (by decide +kernel)⟩ trivial
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine iff_of_false ?_ (by simp)
      rintro ⟨w, valid⟩
      have checked := (checkStep_eq_some_iff _ _ w).mpr valid
      cases w <;> simp [ReferenceStep.checkStep, Inputs.checkStep, LanguageDef.Source.ofRows] at checked

/-- **Each stage language is effective.** -/
theorem stage_language_effective (n : ℕ) : EnumerableOnCodes (Step RelationEnv.empty (stageLanguage n)) :=
  (closed_enumerable _).2.1

/-- **No program lists every stage language at once**, although every stage is a finite language whose step is
enumerable: this family of languages is not effectively generated. -/
theorem languages_not_uniform :
    ¬ EnumerableOnCodes fun (x : ℕ × Pattern) (t : Pattern) => Step RelationEnv.empty (stageLanguage x.1) x.2 t := by
  classical
  rintro ⟨listed, effective, agrees⟩
  have re : REPred fun c : Nat.Partrec.Code =>
      listed (Nat.pair (Encodable.encode c) (code ask), code answer) :=
    Partrec.comp effective ((Primrec₂.natPair.to_comp.comp Computable.encode (Computable.const _)).pair
      (Computable.const _))
  apply ComputablePred.halting_problem_not_re 0
  apply re.of_eq
  intro c
  have same := agrees (Encodable.encode c, ask) answer
  rw [code_pair, code_nat] at same
  refine same.trans ((stageLanguage_step _).trans ?_)
  simp only [stageBit, Denumerable.ofNat_encode, decide_eq_true_iff]
  rfl

/-! ## One step can carry a halting question -/

/-- **Without external tuples, one fixed-input step can be undecidable.** The language of a code steps a numeral `m`
to a numeral `n` exactly when the code halts on `pair m n` (`RewritingUniversality.reference_numeral_step_iff`); the
premises of that one step carry the whole computation. So every recursively enumerable relation on numerals is the
fixed-input one-step relation of some language (`RewritingUniversality.re_iff_steps`), and for the relation of
halting on `0` no computable test on codes decides the step. -/
theorem fixed_step_undecidable : ∃ L : LanguageDef.Source, ¬ DecidableOnCodes (Fixed.Step RelationEnv.empty L) := by
  have enumerable : REPred fun p : ℕ × ℕ => ((Denumerable.ofNat Code p.1).eval 0).Dom :=
    Partrec.comp (ComputablePred.halting_problem_re 0) ((Computable.ofNat Code).comp Computable.fst)
  obtain ⟨L, steps⟩ := (GSLT.LanguageDef.RewritingUniversality.re_iff_steps
    fun m (_ : ℕ) => ((Denumerable.ofNat Code m).eval 0).Dom).mp enumerable
  refine ⟨L, fun ⟨test, computable, agrees⟩ => ComputablePred.halting_problem 0 ?_⟩
  obtain ⟨track, tracked, tracks⟩ := GSLT.LanguageDef.RewritingUniversality.num_codeComputable
  refine ComputablePred.computable_iff.mpr ⟨fun c => test (track (Encodable.encode c), track 0),
    computable.comp ((tracked.comp Computable.encode).pair (Computable.const _)), funext fun c => ?_⟩
  have hit := (agrees (GSLT.LanguageDef.PartialRecursive.num (Encodable.encode c))
    (GSLT.LanguageDef.PartialRecursive.num 0)).trans (steps (Encodable.encode c) 0)
  rw [Denumerable.ofNat_encode, ← tracks, ← tracks] at hit
  exact propext hit.symm

/-! ## Inputs supplied by a request and shared across premises -/

def pairOf (p q : Pattern) := Pattern.apply "Pair" [p, q]
def done := Pattern.apply "Done" []

/-- `Ask → Pair(x, y)` when `Look(x) → Seen(y)`. -/
def both : RewriteRule :=
  ⟨"Both", [], [.congruence (look (.fvar "x")) (seen (.fvar "y"))], ask, pairOf (.fvar "x") (.fvar "y"), none⟩

/-- `Ask → Done` when `Look(x) → Seen(y)` and `Look(x) → Seen(z)`. -/
def twice : RewriteRule :=
  ⟨"Twice", [], [.congruence (look (.fvar "x")) (seen (.fvar "y")),
    .congruence (look (.fvar "x")) (seen (.fvar "z"))], ask, done, none⟩

def sharedLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Shared" [] [] [] [both, twice, observe "First" "A" "B", observe "Second" "C" "B"]

def firstFound : Bindings := [("y", item "B"), ("x", item "A")]

def bothProof : Witness := .rule 0 [] [.premiseStep (.rule 2 [] []) (seen (item "B")) [("y", item "B")] firstFound]

def sharedProof (second : ℕ) (result : Bindings) : Witness :=
  .rule 1 [] [.premiseStep (.rule 2 [] []) (seen (item "B")) [("y", item "B")] firstFound,
    .premiseStep (.rule second [] []) (seen (item "B")) [("z", item "B")] result]

/-- **An input introduced by a request reaches the conclusion** publicly; the fixed reading rejects it. -/
theorem both_public :
    checkStep .empty sharedLanguage ask bothProof = some (pairOf (item "A") (item "B")) ∧
      Fixed.checkStep .empty sharedLanguage ask bothProof = none := by decide +kernel

/-- **A later request must use the input an earlier one fixed.** -/
theorem shared_switch_rejected :
    checkStep .empty sharedLanguage ask (sharedProof 2 (("z", item "B") :: firstFound)) = some done ∧
      checkStep .empty sharedLanguage ask (sharedProof 3 [("z", item "B"), ("y", item "B"), ("x", item "C")]) =
        none ∧
      checkStep .empty sharedLanguage ask (sharedProof 3 (("z", item "B") :: firstFound)) = none := by
  decide +kernel

#print axioms witnessed_decidable
#print axioms providerListing_iff
#print axioms uniform_enumerable_of_provider
#print axioms public_step_enumerable_of_provider
#print axioms provider_of_computable
#print axioms accept_step_iff_provider
#print axioms languages_not_uniform
#print axioms both_public
#print axioms shared_switch_rejected
#print axioms public_step_enumerable
#print axioms closed_enumerable
#print axioms contextual_program
#print axioms schematic_published
#print axioms uniform_enumerable
#print axioms provider_boundary
#print axioms stages_not_uniform
#print axioms premise_only_listed
#print axioms premise_only_missed
#print axioms fixed_no_step
#print axioms binder_verdicts
#print axioms nested_listed
#print axioms fuel_miss
#print axioms fuel_discovery
#print axioms mem_listing_iff
#print axioms miss_beside_hit
#print axioms binder_steps
#print axioms listing_uniform
#print axioms family_steps_enumerable
#print axioms family_enumerable
#print axioms family_enumerable_of_provider
#print axioms every_language_enumerable
#print axioms rule_lists_enumerable
#print axioms uniform_of_listing
#print axioms pairs_enumerable_of_provider
#print axioms fixed_step_undecidable

end Mettapedia.GSLT.Compilation.Correctness.SchematicEnumeration
