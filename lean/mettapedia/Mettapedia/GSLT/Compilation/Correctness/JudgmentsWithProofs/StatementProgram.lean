module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.FoundValues
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComparableJudgments

/-!
# The program that finds the statement of a proof

A proof shows its last inference and the sorts of this inference. Its arguments are the values that `record` lists, and
a proof of every premise. From this the judgment that it proves can be computed (`statement`):

* A variable proves the hypothesis that has it.
* At an inference go through the premises in their order (`visit`). Find the statement of the proof of a premise, under
  the variables and the hypotheses of this premise, and learn further values from it. When there is a value for every
  unknown, compare each statement that was found with the judgment that the inference asks for.

An inference may also ask for a claim that has no proof, for example that two terms are equal. Such a claim is a test.
The program does not decide tests. It returns them, each with its context and its hypotheses.

**`p` proves `j` exactly when the program finds the statement `j` for `p` and all tests that it leaves are derivable**
(`derivable_iff`). So what is left to check in a proof is a finite list of tests. If tests can be decided, then it can
be decided whether `p` proves `j` (`decidable`). If no inference of the page asks for a test, then nothing is left
(`derivable_iff_statement`, `decidableUntested`).

The hypotheses are named: the proof of each of them is a variable, and different hypotheses have different variables.
The operations can be any that can be read back (`Readable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (children fill fillFields fill_own)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Head lower lowerArgs index)
open Mettapedia.OSLF.Binding.ContextualFamily.CommonABT (skeletonArgs variables_selfArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open CollectionSplices (extend)
open RecordedProofs (Known Stage Values mentioned determined inputs record value)

variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}

/-! ## Tests and answers -/

/-- **A test that a proof leaves**: a claim of the table `tests`, with its context and the hypotheses at its place. -/
structure Test (P : ProofSort H) (decl tests : Schemes H Relation) {V : Type}
    (B : Frame (Constructor.signature cs V)) where
  context : List (Ty H V)
  hypotheses : Facts (table (withProofs P decl) tests) B context
  claim : JudgmentAt (arities cs tests V) B context

/-- A test as a sequent. -/
abbrev Test.query {P : ProofSort H} {V : Type} {B : Frame (Constructor.signature cs V)} (t : Test P decl tests B) :
    Query (table (withProofs P decl) tests) B :=
  ⟨t.context, t.hypotheses, tested t.claim⟩

section
variable {P : ProofSort H} {V : Type} {B : Frame (Constructor.signature cs V)}

/-- A test as data. -/
def Test.key (t : Test P decl tests B) :
    List (Ty H V) × List (RecordedProofs.Tree (table (withProofs P decl) tests) B) × RecordedProofs.Tree tests B :=
  (t.context, t.hypotheses.map RecordedProofs.tree, RecordedProofs.tree t.claim)

theorem Test.key_injective : Function.Injective (Test.key (P := P) (decl := decl) (tests := tests) (B := B)) := by
  rintro ⟨Γ, hs, c⟩ ⟨Γ', hs', c'⟩ same
  obtain ⟨contexts, same⟩ := Prod.mk.inj same
  obtain rfl : Γ = Γ' := contexts
  obtain ⟨hypotheses, claims⟩ := Prod.mk.inj same
  obtain rfl := List.map_injective_iff.mpr RecordedProofs.tree_injective hypotheses
  obtain rfl := RecordedProofs.tree_injective claims
  rfl

-- as for the equality of operations, the usual bound is too small for the parts of this instance
set_option synthInstance.maxSize 256 in
instance [DecidableEq cs.Site] [DecidableEq decl.Site] [DecidableEq tests.Site] [DecidableEq V] [DecidableEq B.Names] :
    DecidableEq (Test P decl tests B) := Test.key_injective.decidableEq

/-- A judgment that is proved is one that gets a proof. -/
theorem proved_decorate {Γ : List (Ty H V)} (p : Term (ParameterTerms cs B) Γ (P.at V)) :
    ∀ j : JudgmentAt (arities cs (table decl tests) V) B Γ, Proved (decorate p j) ↔ Proved j
  | ⟨⟨.inl _, _⟩, _⟩ => Iff.rfl
  | ⟨⟨.inr _, _⟩, _⟩ => Iff.rfl

/-- The hypotheses of a premise are judgments with proofs if the premise and the caller assume only such judgments. -/
theorem proved_provedFacts {U : Type} {A : Frame (Constructor.signature cs U)} {Ω : List (Ty H V)} {bs : List (Ty H U)}
    {hyps : List (JudgmentAt (arities cs (table decl tests) U) A (bs ++ []))} (own : ∀ h ∈ hyps, Proved h)
    {σ : U → Ty H V} (θ : Values (table decl tests) A B Ω σ) {hs : Facts (table (withProofs P decl) tests) B Ω}
    (given : ∀ h ∈ hs, Proved h) : ∀ h ∈ provedFacts σ hyps θ hs, Proved h := by
  intro h mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact (proved_decorate _ _).mpr (own _ (List.get_mem hyps i))
  · obtain ⟨h, inside, rfl⟩ := List.mem_map.mp mem
    exact given h inside
end

/-- What a checker answers to a proof: its statement, and the tests that are left. -/
abbrev Answer (P : ProofSort H) (decl tests : Schemes H Relation) {V : Type}
    (B : Frame (Constructor.signature cs V)) (Γ : List (Ty H V)) :=
  JudgmentAt (arities cs decl V) B Γ × List (Test P decl tests B)

/-- A checker for one proof: it answers in every context and under all hypotheses. -/
abbrev Asker (P : ProofSort H) (decl tests : Schemes H Relation) {V : Type} (B : Frame (Constructor.signature cs V)) :=
  (Γ : List (Ty H V)) → Facts (table (withProofs P decl) tests) B Γ → Option (Answer P decl tests B Γ)

namespace Page
variable (L : Page cs decl tests) {P : ProofSort H} {V : Type} {B : Frame (Constructor.signature (extend cs) V)}

/-- A test of an inference, once sorts and values are supplied. -/
def testAt {Ω : List (Ty H V)} {s : L.Site} (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
    (hs : Facts (table (withProofs P decl) tests) B Ω)
    (c : Claim (extend cs) (table decl tests) tests (L.frame s)) : Test P decl tests B :=
  ⟨_, provedFacts σ c.hypotheses θ hs, renamed (across P σ _ _) (read (rs := tests) σ θ _ c.judgment)⟩

/-! ## One inference -/

section Inference
variable [∀ s, DecidableEq (L.frame s).Names] {rest : ∀ s, Known (L.Parameters s) (L.frame s).Names}
  (every : ∀ s n, n ∈ (rest s).terms) [DecidableEq V] [DecidableEq cs.Site] [DecidableEq decl.Site]
  [DecidableEq B.Names] {s : L.Site} {σ : L.Parameters s → Ty H V} {Ω : List (Ty H V)}
  (hs : Facts (table (withProofs P decl) tests) B Ω) (ask : Fin (L.asks s).length → Asker P decl tests B)

/-- **Go through premises in their order.** For each of them compute its hypotheses, ask for the statement of its proof,
and learn values from the answer. When all premises are through, every unknown must have a value, and then the statement
of each premise is compared with the judgment that the inference asks for. -/
def visit : List (Fin (L.asks s).length) → Found (L.frame s) B Ω σ →
    Option (L.Values B Ω s σ × List (Test P decl tests B))
  | [], found => (found.all? (rs := table decl tests) (every s)).map (·, [])
  | k :: ks, found => do
      let a := (L.asks s).get k
      let facts ← found.premiseFacts? a.hypotheses hs
      let (answered, ts) ← ask k _ facts
      let j ← withoutProofs? a.hypotheses.length a.binders answered
      let (θ, ts') ← visit ks (found ++ Found.proposed a.binders a.judgment j)
      if j = read (rs := decl) σ θ a.binders a.judgment then some (θ, ts ++ ts') else none

/-- **The statement of a proof whose last inference is `s`**: the conclusion with the values that are found. The tests
of the inference are left. -/
def infer (recorded : Found (L.frame s) B Ω σ) : Option (Answer P decl tests B Ω) := do
  let (θ, ts) ← L.visit every hs ask (List.finRange _) recorded
  let j ← declared? (answer (rs := table decl tests) σ θ (L.conclusion s))
  some (j, ts ++ (L.checks s).map (L.testAt σ θ hs))

/-- What `visit` finds: values that agree with what was known, and for each premise the statement that belongs to these
values. The tests are those of the premises. -/
theorem visit_sound : ∀ {ks : List (Fin (L.asks s).length)} {found : Found (L.frame s) B Ω σ}
    {θ : L.Values B Ω s σ} {ts}, L.visit every hs ask ks found = some (θ, ts) →
      found.Agrees (rs := table decl tests) θ ∧
      (∀ k ∈ ks, ∃ ts', (∀ q ∈ ts', q ∈ ts) ∧
        ask k _ (provedFacts σ ((L.asks s).get k).hypotheses θ hs) = some (renamed (across P σ _ _)
          (read (rs := decl) σ θ ((L.asks s).get k).binders ((L.asks s).get k).judgment), ts')) ∧
      ∀ q ∈ ts, ∃ k a, ask k _ (provedFacts σ ((L.asks s).get k).hypotheses θ hs) = some a ∧ q ∈ a.2
  | [], found, θ, ts, done => by
      obtain ⟨θ', all, same⟩ := Option.map_eq_some_iff.mp done
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨Found.agrees_of_all (every s) all, fun _ mem => (List.not_mem_nil mem).elim,
        fun _ mem => (List.not_mem_nil mem).elim⟩
  | k :: ks, found, θ, ts, done => by
      simp only [visit, Option.bind_eq_bind, Option.bind_eq_some_iff] at done
      obtain ⟨facts, given, ⟨answered, ts₁⟩, asked, j, back, ⟨θ', ts₂⟩, later, done⟩ := done
      split at done
      case isFalse => cases done
      case isTrue same =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
        obtain ⟨agrees, others, sources⟩ := visit_sound later
        have before := agrees.first
        rw [Found.premiseFacts?_eq before] at given
        split at given
        case isFalse => cases given
        case isTrue =>
          obtain rfl := Option.some.inj given
          refine ⟨before, fun k' mem => ?_, fun q mem => (List.mem_append.mp mem).elim (fun mem => ⟨k, _, asked, mem⟩)
            (sources q)⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · obtain rfl := same
            exact ⟨ts₁, fun q => List.mem_append_left _,
              asked.trans (congrArg (fun j => some (j, ts₁)) (withoutProofs?_iff.mp back).symm)⟩
          · obtain ⟨ts', inside, asked'⟩ := others k' mem
            exact ⟨ts', fun q mem => List.mem_append_right _ (inside q mem), asked'⟩

/-- What `infer` finds: values with which the premises and the conclusion are the statements that were computed. The
tests are those of the premises and those of the inference. -/
theorem infer_sound {recorded : Found (L.frame s) B Ω σ} {j ts} (done : L.infer every hs ask recorded = some (j, ts)) :
    ∃ θ : L.Values B Ω s σ, recorded.Agrees (rs := table decl tests) θ ∧
      answer (rs := table decl tests) σ θ (L.conclusion s) = plain j ∧
      (∀ k, ∃ ts', (∀ q ∈ ts', q ∈ ts) ∧
        ask k _ (provedFacts σ ((L.asks s).get k).hypotheses θ hs) = some (renamed (across P σ _ _)
          (read (rs := decl) σ θ ((L.asks s).get k).binders ((L.asks s).get k).judgment), ts')) ∧
      (∀ c ∈ L.checks s, L.testAt σ θ hs c ∈ ts) ∧
      ∀ q ∈ ts, (∃ k a, ask k _ (provedFacts σ ((L.asks s).get k).hypotheses θ hs) = some a ∧ q ∈ a.2) ∨
        ∃ c ∈ L.checks s, L.testAt σ θ hs c = q := by
  simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at done
  obtain ⟨⟨θ, ts₁⟩, visited, j', concluded, done⟩ := done
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
  obtain ⟨agrees, premises, sources⟩ := L.visit_sound every hs ask visited
  refine ⟨θ, agrees, declared?_iff.mp concluded, fun k => ?_, fun c mem =>
    List.mem_append_right _ (List.mem_map_of_mem mem), fun q mem => (List.mem_append.mp mem).imp (sources q)
      List.mem_map.mp⟩
  obtain ⟨ts', inside, asked⟩ := premises k (List.mem_finRange k)
  exact ⟨ts', fun q mem => List.mem_append_left _ (inside q mem), asked⟩

variable [∀ s, DecidableEq (L.Parameters s)]

/-- A premise that asks for a proof, as `record` sees it. -/
abbrev claimAt (s : L.Site) (k : Fin (L.asks s).length) :
    HypotheticalPremise (arities (extend cs) (table decl tests) (L.Parameters s)) (L.frame s) [] :=
  ⟨((L.asks s).get k).binders, ((L.asks s).get k).hypotheses, plain ((L.asks s).get k).judgment⟩

/-- **`visit` finds the values `θ`** when each premise has the statement that belongs to `θ`, and the values that are
recorded were given. The tests have any property that the tests of the premises have. -/
theorem visit_complete {θ : L.Values B Ω s σ} {Q : Test P decl tests B → Prop}
    (answers : ∀ k, ∃ ts, ask k _ (provedFacts σ ((L.asks s).get k).hypotheses θ hs) = some (renamed (across P σ _ _)
      (read (rs := decl) σ θ ((L.asks s).get k).binders ((L.asks s).get k).judgment), ts) ∧ ∀ q ∈ ts, Q q) :
    ∀ (ks : List (Fin (L.asks s).length)) {found : Found (L.frame s) B Ω σ}
      {stage : Stage (L.Parameters s) (L.frame s).Names}, found.Agrees (rs := table decl tests) θ →
      found.covers stage.known.terms = true →
      found.covers ((((ks.map (L.claimAt s)).foldl Stage.visit stage).require
        (mentioned (L.conclusion s))).require (rest s)).recorded.terms = true →
      ∃ ts, L.visit every hs ask ks found = some (θ, ts) ∧ ∀ q ∈ ts, Q q
  | [], found, stage, agrees, known, recorded => by
      have first := Found.covers_require (need := mentioned (L.conclusion s)) known
        (Found.covers_mono (Stage.require_within _ _).terms recorded)
      have all := Found.covers_mono (fun n mem => mem_require mem)
        (Found.covers_require (need := rest s) first recorded)
      refine ⟨[], ?_, fun _ mem => (List.not_mem_nil mem).elim⟩
      exact congrArg (Option.map (·, [])) (Found.all_of_agrees (every s) agrees all)
  | k :: ks, found, stage, agrees, known, recorded => by
      obtain ⟨ts, asked, tested⟩ := answers k
      have needed := Found.covers_require (need := inputs (L.claimAt s k)) known (Found.covers_mono
        (((Stage.visits_within (ks.map (L.claimAt s)) (stage.visit (L.claimAt s k))).trans
          (Stage.require_within _ _)).trans (Stage.require_within _ _)).terms recorded)
      have facts : found.premiseFacts? ((L.asks s).get k).hypotheses hs =
          some (provedFacts σ ((L.asks s).get k).hypotheses θ hs) := by
        rw [Found.premiseFacts?_eq agrees, ite_eq_left]
        refine List.all_eq_true.mpr fun h mem => Found.covers_mono (fun n inside => ?_) needed
        exact mem_require (mem_inputs mem inside)
      have back := withoutProofs?_iff (P := P) (m := ((L.asks s).get k).hypotheses.length)
        (i := read (rs := decl) σ θ ((L.asks s).get k).binders ((L.asks s).get k).judgment).mpr rfl
      have proposed := Found.proposed_read (rs := decl) θ ((L.asks s).get k).binders ((L.asks s).get k).judgment
      obtain ⟨ts', later, tested'⟩ := visit_complete answers ks
        (found := found ++ Found.proposed ((L.asks s).get k).binders ((L.asks s).get k).judgment
          (read (rs := decl) σ θ ((L.asks s).get k).binders ((L.asks s).get k).judgment))
        (stage := stage.visit (L.claimAt s k)) (agrees.append fun p mem => by
          rw [proposed] at mem
          obtain ⟨n, _, rfl⟩ := List.mem_map.mp mem
          rfl)
        (Found.covers_iff.mpr fun n mem => by
          change n ∈ (RecordedProofs.close _).terms at mem
          rw [terms_close] at mem
          rcases List.mem_append.mp mem with mem | mem
          · exact Found.covers_iff.mp (Found.covers_append needed) n mem
          · refine Option.isSome_iff_exists.mp (List.dlookup_isSome.mpr ?_)
            rw [proposed]
            exact List.mem_keys_of_mem (List.mem_append_right _ (List.mem_map_of_mem mem)))
        (Found.covers_append recorded)
      refine ⟨ts ++ ts', ?_, fun q mem => (List.mem_append.mp mem).elim (tested q) (tested' q)⟩
      simp only [visit, Option.bind_eq_bind, facts, Option.bind_some, asked, back, later, ↓reduceIte]

/-- **`infer` finds the conclusion** when each premise has the statement that belongs to `θ`, and the values that are
recorded were given. -/
theorem infer_complete {θ : L.Values B Ω s σ} {Q : Test P decl tests B → Prop} {recorded : Found (L.frame s) B Ω σ} {j}
    (agrees : recorded.Agrees (rs := table decl tests) θ) (covered : recorded.covers (L.recorded rest s).terms = true)
    (concluded : answer (rs := table decl tests) σ θ (L.conclusion s) = plain j)
    (answers : ∀ k, ∃ ts, ask k _ (provedFacts σ ((L.asks s).get k).hypotheses θ hs) = some (renamed (across P σ _ _)
      (read (rs := decl) σ θ ((L.asks s).get k).binders ((L.asks s).get k).judgment), ts) ∧ ∀ q ∈ ts, Q q)
    (checked : ∀ c ∈ L.checks s, Q (L.testAt σ θ hs c)) :
    ∃ ts, L.infer every hs ask recorded = some (j, ts) ∧ ∀ q ∈ ts, Q q := by
  have listed : (List.finRange (L.asks s).length).map (L.claimAt s) = L.claims s := by
    unfold claims
    conv_rhs => rw [← List.map_get_finRange (L.asks s), List.map_map]
    rfl
  obtain ⟨ts, visited, all⟩ := L.visit_complete every hs ask answers (List.finRange _) (stage := ⟨⟨[], []⟩, ⟨[], []⟩⟩)
    agrees (Found.covers_iff.mpr fun _ mem => (List.not_mem_nil mem).elim) (by rw [listed]; exact covered)
  refine ⟨ts ++ (L.checks s).map (L.testAt σ θ hs), ?_, fun q mem =>
    (List.mem_append.mp mem).elim (all q) fun mem => ?_⟩
  · simp only [infer, Option.bind_eq_bind, visited, Option.bind_some, declared?_iff.mpr concluded]
  · obtain ⟨c, inside, rfl⟩ := List.mem_map.mp mem
    exact checked c inside

end Inference

/-! ## A whole proof -/

section General

/-- Pairs of an element with its value. -/
theorem lookup_zip_map {X Y : Type} [BEq X] [LawfulBEq X] (g : X → Y) {x : X} :
    ∀ {xs : List X}, x ∈ xs → (xs.zip (xs.map g)).lookup x = some (g x)
  | y :: ys, mem => by
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
      cases same : x == y with
      | true => exact congrArg (fun x => some (g x)) (eq_of_beq same).symm
      | false => exact lookup_zip_map g ((List.mem_cons.mp mem).resolve_left (ne_of_beq_false same))

/-- Without repetitions, a list of the same length gives each element a value. -/
theorem exists_values {X Y : Type} [DecidableEq X] (y : Y) : ∀ {xs : List X} {ys : List Y}, xs.Nodup →
    ys.length = xs.length → ∃ g : X → Y, ys = xs.map g
  | [], [], _, _ => ⟨fun _ => y, rfl⟩
  | x :: xs, z :: ys, nodup, same => by
      obtain ⟨g, rfl⟩ := exists_values y (List.nodup_cons.mp nodup).2 (Nat.succ.inj same)
      refine ⟨Function.update g x z, ?_⟩
      rw [List.map_cons, Function.update_self]
      exact congrArg (z :: ·) (List.map_congr_left fun x' mem => (Function.update_of_ne
        (fun equal : x' = x => (List.nodup_cons.mp nodup).1 (equal ▸ mem)) ..).symm)

end General

/-- The arguments of an operation at unknowns, each at its own variables, are the values of these unknowns. -/
theorem children_ownArgs {U : Type} {cs : Schemes H Constructor} {A : Frame (Constructor.signature cs U)} {K : Type}
    (operation : Head (Constructor.signature cs U) → K) (v : A.Names → SignatureIndexedABT.Term K) :
    ∀ ns : List A.Names, children (fillFields operation v 0 (skeletonArgs (ownArgs A ns))) = ns.map v
  | [] => rfl
  | n :: ns => by
      refine congrArg₂ List.cons ?_ (children_ownArgs operation v ns)
      have own := variables_selfArgs (S := Constructor.signature cs U) (d := A.arity) (A.arity n).1
        (fun _ v => injPrefix (S := ParameterTerms cs A) (Γ := []) (A.arity n).1 v) 0
        fun _ v => CommonABT.index_prefix (S := ParameterTerms cs A) (A.arity n).1 v
      exact fill_own operation v n (by rw [Nat.zero_add]; exact own)

namespace Operations
variable {L} [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names]
  {rest : ∀ s, Known (L.Parameters s) (L.frame s).Names} (O : L.Operations P rest)

/-- **Operations that can be read back**: a use of an operation shows its inference and all sorts, and no unknown is
shown twice. -/
structure Readable (V : Type) where
  read : Occurrence (extend cs) V → Option (Σ s, L.Parameters s → Ty H V)
  read_iff : ∀ {o s σ}, read o = some ⟨s, σ⟩ ↔ ∃ proved, (O.operation s proved).subst σ = o
  nodup : ∀ s, (O.shown s).Nodup

variable {O}

/-- The inference that an operation belongs to, and its sorts. -/
def Readable.head (R : O.Readable V) : Head (ParameterTerms (extend cs) B) → Option (Σ s, L.Parameters s → Ty H V)
  | ⟨_, .inl ⟨.declared o, _⟩⟩ => R.read o
  | _ => none

theorem Readable.of_head (R : O.Readable V) {s σ u} : ∀ {o : (ParameterTerms (extend cs) B).Op u},
    R.head ⟨u, o⟩ = some ⟨s, σ⟩ → ∃ proved result, o = .inl ⟨.declared ((O.operation s proved).subst σ), result⟩
  | .inl ⟨.declared _, result⟩, found => by
      obtain ⟨proved, rfl⟩ := R.read_iff.mp found
      exact ⟨proved, result, rfl⟩
  | .inl ⟨.lambda _ _, _⟩, found => by cases found
  | .inl ⟨.multiLambda _ _ _, _⟩, found => by cases found
  | .inl ⟨.substitute _ _, _⟩, found => by cases found
  | .inl ⟨.collection _ _ _, _⟩, found => by cases found
  | .inr _, found => by cases found

variable [DecidableEq V] [DecidableEq cs.Site] [DecidableEq decl.Site] [DecidableEq B.Names]

/-- The recorded values among the arguments of a proof. The proof shows the names `shown`, and `trees` are their
values. -/
def recordedIn (s : L.Site) (σ : L.Parameters s → Ty H V) (Ω : List (Ty H V))
    (shown : List (extended (L.frame s) (L.proofs P s)).Names)
    (trees : List (SignatureIndexedABT.Term (Head (ParameterTerms (extend cs) B)))) : Found (L.frame s) B Ω σ :=
  (shown.zip trees).filterMap fun
    | (.inl n, tree) => (CommonABT.read (S := ParameterTerms (extend cs) B) tree _ _).map (Sigma.mk n)
    | (.inr _, _) => none

variable (every : ∀ s n, n ∈ (rest s).terms) (R : O.Readable V)

mutual
/-- **The program**, on the tree of a proof. A variable proves the hypothesis that has it. At an operation it finds the
inference, reads the recorded values from the arguments, and goes through the premises, whose proofs are arguments
too. What the operation shows is computed once. -/
def check : SignatureIndexedABT.Term (Head (ParameterTerms (extend cs) B)) → Asker P decl tests B
  | .idx i, _, hs => (cited i hs).map (·, [])
  | .node h fields, Ω, hs => (R.head h).bind fun ⟨s, σ⟩ =>
      let shown := O.shown s
      let asks := shown.zip (checks fields)
      L.infer every hs (fun k Γ hs' => (asks.lookup (.inr k)).bind fun ask => ask Γ hs')
        (recordedIn s σ Ω shown (children fields))

/-- The program on every argument. -/
def checks : SignatureIndexedABT.Fields (Head (ParameterTerms (extend cs) B)) → List (Asker P decl tests B)
  | .nil => []
  | .cons _ tree fields => check tree :: checks fields
end

/-- **The statement of a proof**, together with the tests that are left. -/
def statement {Γ : List (Ty H V)} (hs : Facts (table (withProofs P decl) tests) B Γ)
    (p : Term (ParameterTerms (extend cs) B) Γ (P.at V)) : Option (Answer P decl tests B Γ) :=
  check every R (shape p) Γ hs

theorem checks_eq : ∀ fields : SignatureIndexedABT.Fields (Head (ParameterTerms (extend cs) B)),
    checks (tests := tests) every R fields = (children fields).map (check every R)
  | .nil => rfl
  | .cons _ _ fields => congrArg (_ :: ·) (checks_eq fields)

/-! ### The recorded values -/

omit [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names] [DecidableEq cs.Site]
  [DecidableEq decl.Site] [DecidableEq B.Names] in
theorem mem_recordedIn {s : L.Site} {σ : L.Parameters s → Ty H V} {Ω : List (Ty H V)}
    {shown : List (extended (L.frame s) (L.proofs P s)).Names}
    {g : (extended (L.frame s) (L.proofs P s)).Names → SignatureIndexedABT.Term (Head (ParameterTerms (extend cs) B))}
    {n : (L.frame s).Names} {x} : Sigma.mk n x ∈ recordedIn (B := B) s σ Ω shown (shown.map g) ↔
      .inl n ∈ shown ∧ CommonABT.read (S := ParameterTerms (extend cs) B) (g (.inl n)) _ _ = some x := by
  unfold recordedIn
  rw [← List.map_prod_left_eq_zip, List.filterMap_map, List.mem_filterMap]
  constructor
  · rintro ⟨m | k, mem, same⟩
    · obtain ⟨y, found, same⟩ := Option.map_eq_some_iff.mp same
      cases same
      exact ⟨mem, found⟩
    · cases same
  · rintro ⟨mem, found⟩
    refine ⟨.inl n, mem, ?_⟩
    dsimp only [Function.comp_apply]
    rw [found]
    rfl

omit [∀ s, DecidableEq (L.Parameters s)] [DecidableEq cs.Site] [DecidableEq decl.Site] [DecidableEq B.Names] in
/-- **The recorded value of an unknown** is the argument at its place. -/
theorem dlookup_recordedIn {s : L.Site} {σ : L.Parameters s → Ty H V} {Ω : List (Ty H V)}
    {shown : List (extended (L.frame s) (L.proofs P s)).Names}
    {g : (extended (L.frame s) (L.proofs P s)).Names → SignatureIndexedABT.Term (Head (ParameterTerms (extend cs) B))}
    {n : (L.frame s).Names} (mem : .inl n ∈ shown) {x} (same : shape x = g (.inl n)) :
    (recordedIn (B := B) s σ Ω shown (shown.map g)).dlookup n = some x := by
  have readback : CommonABT.read (S := ParameterTerms (extend cs) B) (g (.inl n)) _ _ = some x := by
    rw [← same]
    exact CommonABT.read_lower (S := ParameterTerms (extend cs) B) x
  obtain ⟨y, found⟩ := Option.isSome_iff_exists.mp
    (List.dlookup_isSome.mpr (List.mem_keys_of_mem (mem_recordedIn.mpr ⟨mem, readback⟩)))
  exact found.trans ((mem_recordedIn.mp (List.of_mem_dlookup found)).2.symm.trans readback)

/-! ### What a proof looks like -/

omit [DecidableEq V] [DecidableEq cs.Site] [DecidableEq decl.Site] [DecidableEq B.Names] in
/-- The proof of a conclusion is the operation of the inference, and its arguments are the values of what it shows. -/
theorem shape_conclusion {Ω : List (Ty H V)} {s : L.Site} (I : L.Use B Ω s) (p : L.Given B P Ω s I.1) {t} {j}
    (judged : answer (rs := table (withProofs P decl) tests) I.1 (L.values I.2 p) (O.proofs.answer s) = asked t j) :
    ∃ proved result fields,
      shape t = .node ⟨P.at V, .inl ⟨.declared ((O.operation s proved).subst I.1), result⟩⟩ fields ∧
        children fields = (O.shown s).map (value (rs := table decl tests)
          (A := extended (L.frame s) (L.proofs P s)) ⟨I.1, L.values I.2 p⟩) := by
  obtain ⟨x, found, same⟩ := shape_answer I p judged
  obtain ⟨proved, rfl⟩ := O.proofOf_proofs found
  rw [O.skeleton_term] at same
  exact ⟨proved, _, _, same, children_ownArgs _ _ _⟩

/-! ### The theorem -/

section Sound
variable {D : Query (table (withProofs P decl) tests) B → Prop}

/-- **A checked proof is a proof**, when its tests are in `D`: one step of the program. The proofs of the premises are
arguments, for which this is known. -/
theorem check_sound_node (holds : L.ClosedWithProofs B O.proofs D) {h} {fields} {Γ : List (Ty H V)}
    {hs : Facts (table (withProofs P decl) tests) B Γ} {t : Term (ParameterTerms (extend cs) B) Γ (P.at V)} {j} {ts}
    (before : ∀ tree ∈ children fields, ∀ {Γ} {hs : Facts (table (withProofs P decl) tests) B Γ}
      {t : Term (ParameterTerms (extend cs) B) Γ (P.at V)} {j ts}, shape t = tree →
      check every R tree Γ hs = some (j, ts) → (∀ q ∈ ts, D q.query) → D ⟨Γ, hs, asked t j⟩)
    (same : shape t = .node h fields) (found : check every R (.node h fields) Γ hs = some (j, ts))
    (all : ∀ q ∈ ts, D q.query) : D ⟨Γ, hs, asked t j⟩ := by
  obtain ⟨o, args, rfl, rfl, rfl⟩ := CommonABT.op_of_lower same
  obtain ⟨⟨s, σ⟩, belongs, inferred⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨θ, agrees, judged, premises, left, _⟩ := L.infer_sound _ _ _ inferred
  obtain ⟨proved, result, rfl⟩ := R.of_head belongs
  -- the arguments, one for each unknown that the operation shows
  have places : (ParameterTerms (extend cs) B).arity (.inl ⟨.declared ((O.operation s proved).subst σ), result⟩) =
      (O.shown s).map fun m => mapArity (Ty.subst σ) ((extended (L.frame s) (L.proofs P s)).arity m) :=
    (Occurrence.arity_subst _ _ _).trans ((congrArg (mapArities (Ty.subst σ)) (O.arity s proved)).trans List.map_map)
  obtain ⟨g, spread⟩ := exists_values (.idx 0) (R.nodup s) (ys := children (lowerArgs args))
    (by rw [CommonABT.length_children, places, List.length_map])
  have typed : ∀ m ∈ O.shown s, ∃ x : Term (ParameterTerms (extend cs) B)
      ((mapArity (Ty.subst σ) ((extended (L.frame s) (L.proofs P s)).arity m)).1 ++ Γ)
      (mapArity (Ty.subst σ) ((extended (L.frame s) (L.proofs P s)).arity m)).2, shape x = g m := by
    intro m mem
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨x, same⟩ := CommonABT.exists_child args (i := i) (a := _) (by rw [places, List.getElem?_map, at_]; rfl)
    rw [spread, List.getElem?_map, at_] at same
    exact ⟨x, (Option.some.inj same).symm⟩
  -- the proofs of the premises
  have proofs : ∀ k, ∃ x : Term (ParameterTerms (extend cs) B)
      ((guarded P ((L.asks s).get k).hypotheses.length ((L.asks s).get k).binders).map (Ty.subst σ) ++ Γ) (P.at V),
      shape x = g (.inr k) ∧ D ⟨_, provedFacts σ ((L.asks s).get k).hypotheses θ hs, asked x (renamed (across P σ _ _)
        (read (rs := decl) σ θ ((L.asks s).get k).binders ((L.asks s).get k).judgment))⟩ := by
    intro k
    obtain ⟨x, same⟩ := typed (.inr k) (O.premises s k)
    obtain ⟨ts', inside, answered⟩ := premises k
    rw [checks_eq, spread, List.map_map, lookup_zip_map _ (O.premises s k)] at answered
    exact ⟨x, same, before _ (spread ▸ List.mem_map_of_mem (O.premises s k)) same answered
      fun q mem => all q (inside q mem)⟩
  choose p shapes derived using proofs
  have concluded := holds.rule s σ θ p hs derived fun c mem => all _ (left c mem)
  obtain ⟨t', judged'⟩ := forget_eq_plain ((L.forget_conclusion O.proofs ⟨σ, θ⟩ p).trans judged)
  rw [judged'] at concluded
  -- they are proved by the given proof
  obtain ⟨_, _, _, shaped, shown⟩ := O.shape_conclusion ⟨σ, θ⟩ p judged'
  obtain ⟨o, args', rfl, operation, rfl⟩ := CommonABT.op_of_lower shaped
  obtain rfl := eq_of_heq (Sigma.mk.inj operation).2
  have equal : args' = args := by
    refine CommonABT.args_of_children _ _ (shown.trans (Eq.trans (List.map_congr_left fun m mem => ?_) spread.symm))
    match m, mem with
    | .inl n, mem =>
        obtain ⟨x, same⟩ := typed (.inl n) mem
        rw [spread] at agrees
        exact (congrArg shape (agrees n x (dlookup_recordedIn mem same))).trans same
    | .inr k, _ => exact shapes k
  rwa [equal] at concluded

mutual
/-- **A checked proof is a proof**, when its tests are in `D`. -/
theorem check_sound (holds : L.ClosedWithProofs B O.proofs D) :
    ∀ (tree : SignatureIndexedABT.Term (Head (ParameterTerms (extend cs) B))) {Γ}
    {hs : Facts (table (withProofs P decl) tests) B Γ} {t : Term (ParameterTerms (extend cs) B) Γ (P.at V)} {j ts},
    shape t = tree → check every R tree Γ hs = some (j, ts) → (∀ q ∈ ts, D q.query) → D ⟨Γ, hs, asked t j⟩
  | .idx i, Γ, hs, t, j, ts, same, found, _ => by
      obtain ⟨v, rfl, place⟩ := CommonABT.var_of_lower same
      obtain ⟨j', cites, same⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      obtain ⟨v', place', mem⟩ := cited_sound cites
      obtain rfl := CommonABT.index_injective (S := ParameterTerms (extend cs) B) (place.trans place'.symm)
      exact holds.hypothesis mem
  | .node _ fields, _, _, _, _, _, same, found, all =>
      check_sound_node every R holds (checks_sound holds fields) same found all

theorem checks_sound (holds : L.ClosedWithProofs B O.proofs D) :
    ∀ (fields : SignatureIndexedABT.Fields (Head (ParameterTerms (extend cs) B))), ∀ tree ∈ children fields, ∀ {Γ}
      {hs : Facts (table (withProofs P decl) tests) B Γ} {t : Term (ParameterTerms (extend cs) B) Γ (P.at V)} {j ts},
      shape t = tree → check every R tree Γ hs = some (j, ts) → (∀ q ∈ ts, D q.query) → D ⟨Γ, hs, asked t j⟩
  | .nil, _, mem => (List.not_mem_nil mem).elim
  | .cons _ tree fields, tree', mem => by
      rcases List.mem_cons.mp mem with same | mem
      · rw [same]
        exact check_sound holds tree
      · exact checks_sound holds fields tree' mem
end
end Sound

section Theorem
variable (C : GuardedPremises.Interpretation B) (E : Laws tests B)

/-- **The program finds the statement of every proof**, and the tests that it leaves are derivable. The hypotheses are
named: their proofs are different variables. -/
theorem check_complete {q : Query (table (withProofs P decl) tests) B} (derived : L.Derivable O.proofs B C E q) :
    Named q.hypotheses → ∀ {t j}, q.conclusion = asked t j →
      ∃ ts, check every R (shape t) _ q.hypotheses = some (j, ts) ∧
        ∀ test ∈ ts, L.Derivable O.proofs B C E test.query := by
  obtain ⟨closed, further⟩ :=
    FamilyFormation.derivesWith_closed (L.checker O.proofs) B C (E.instances (withProofs P decl))
  have holds := (L.closed_checker B C O.proofs _).mp closed
  have both : L.Derivable O.proofs B C E q ∧ (Named q.hypotheses → ∀ {t j}, q.conclusion = asked t j →
      ∃ ts, check every R (shape t) _ q.hypotheses = some (j, ts) ∧
        ∀ test ∈ ts, L.Derivable O.proofs B C E test.query) := by
    refine derived (fun q => L.Derivable O.proofs B C E q ∧ (Named q.hypotheses → ∀ {t j}, q.conclusion = asked t j →
      ∃ ts, check every R (shape t) _ q.hypotheses = some (j, ts) ∧
        ∀ test ∈ ts, L.Derivable O.proofs B C E test.query)) ((L.closed_checker B C O.proofs _).mpr ⟨?_, ?_⟩) ?_
    · intro Γ hs i mem
      refine ⟨holds.hypothesis mem, ?_⟩
      dsimp only
      rintro named t j rfl
      obtain ⟨v, rfl⟩ := named.names mem
      exact ⟨[], congrArg (Option.map (·, [])) (cited_complete named mem), fun _ mem => (List.not_mem_nil mem).elim⟩
    · intro s Ω σ θ p hs asks checked
      refine ⟨holds.rule s σ θ p hs (fun k => (asks k).1) fun c mem => (checked c mem).1, ?_⟩
      dsimp only
      intro named t j judged
      obtain ⟨proved, result, fields, shaped, shown⟩ := O.shape_conclusion ⟨σ, θ⟩ p judged
      rw [shaped]
      have belongs :
          R.head (B := B) ⟨P.at V, .inl ⟨.declared ((O.operation s proved).subst σ), result⟩⟩ = some ⟨s, σ⟩ :=
        R.read_iff.mpr ⟨proved, rfl⟩
      have agrees : (recordedIn (B := B) s σ Ω (O.shown s) (children fields)).Agrees (rs := table decl tests) θ := by
        intro n v known
        rw [shown] at known
        exact Option.some.inj ((CommonABT.read_lower (S := ParameterTerms (extend cs) B) (θ n)).symm.trans
          (mem_recordedIn.mp (List.of_mem_dlookup known)).2)
      have covered :
          (recordedIn (B := B) s σ Ω (O.shown s) (children fields)).covers (L.recorded rest s).terms = true :=
        Found.covers_iff.mpr fun n mem => ⟨θ n, by rw [shown]; exact dlookup_recordedIn (O.terms s n mem) rfl⟩
      obtain ⟨ts, inferred, all⟩ := L.infer_complete every hs
        (fun k Γ hs' => (((O.shown s).zip (checks every R fields)).lookup (.inr k)).bind fun ask => ask Γ hs')
        (Q := fun test => L.Derivable O.proofs B C E test.query) agrees covered
        ((L.forget_conclusion O.proofs ⟨σ, θ⟩ p).symm.trans (congrArg forget judged))
        (fun k => by
          rw [checks_eq, shown, List.map_map, lookup_zip_map _ (O.premises s k)]
          exact (asks k).2 (named.premise σ _ θ) rfl)
        fun c mem => (checked c mem).1
      exact ⟨ts, (congrArg (Option.bind · _) belongs).trans inferred, all⟩
    · intro ps q instanced all
      refine ⟨further ps q instanced fun p mem => (all p mem).1, ?_⟩
      obtain ⟨hs, _⟩ := instanced
      dsimp only
      intro named t j judged
      cases judged
  exact both.2

/-- **What is left to check in a proof is a finite list of tests, and it is computed from the proof.** A term `p` proves
`j` exactly when the program finds the statement `j` for it and all tests that it leaves are derivable. -/
theorem derivable_iff {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) tests) B Γ} (named : Named hs) {p j} :
    L.Derivable O.proofs B C E ⟨Γ, hs, asked p j⟩ ↔
      ∃ ts, statement every R hs p = some (j, ts) ∧ ∀ test ∈ ts, L.Derivable O.proofs B C E test.query := by
  refine ⟨fun derived => check_complete every R C E derived named rfl, fun ⟨ts, found, all⟩ => ?_⟩
  have closed := (FamilyFormation.derivesWith_closed (L.checker O.proofs) B C (E.instances (withProofs P decl))).1
  exact check_sound every R ((L.closed_checker B C O.proofs _).mp closed) _ rfl found all

/-- **If the tests can be decided, proofs can be checked.** -/
def decidable {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) tests) B Γ} (named : Named hs) (p j)
    [∀ test : Test P decl tests B, Decidable (L.Derivable O.proofs B C E test.query)] :
    Decidable (L.Derivable O.proofs B C E ⟨Γ, hs, asked p j⟩) :=
  match found : statement every R hs p with
  | none => .isFalse fun derived => by
      obtain ⟨ts, found', _⟩ := (derivable_iff every R C E named).mp derived
      exact Option.some_ne_none _ (found'.symm.trans found)
  | some (i, ts) => decidable_of_iff (i = j ∧ ∀ test ∈ ts, L.Derivable O.proofs B C E test.query) <| by
      rw [derivable_iff every R C E named, found]
      simp only [Option.some.injEq, Prod.mk.injEq, and_assoc, exists_and_left, exists_eq_left']
end Theorem

/-! ### The tests -/

section Tests
variable {I : (Γ : List (Ty H V)) → Facts (table (withProofs P decl) tests) B Γ → Prop}

mutual
/-- **The tests that are left belong to the inferences of the page**, at the sorts and values that the proof has for
them. Their hypotheses have every property `I` that the given hypotheses have and that every premise passes on. -/
theorem check_tests (further : ∀ s {Ω} (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
      (hs : Facts (table (withProofs P decl) tests) B Ω), I Ω hs →
        ∀ a ∈ L.asks s, I _ (provedFacts σ a.hypotheses θ hs)) :
    ∀ (tree : SignatureIndexedABT.Term (Head (ParameterTerms (extend cs) B))) {Γ}
      {hs : Facts (table (withProofs P decl) tests) B Γ} {a}, I Γ hs → check every R tree Γ hs = some a →
        ∀ test ∈ a.2, ∃ (s : L.Site) (Ω : List (Ty H V)) (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
          (hs : Facts (table (withProofs P decl) tests) B Ω), I Ω hs ∧ ∃ c ∈ L.checks s, L.testAt σ θ hs c = test
  | .idx _, _, _, _, _, found => by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
      exact fun _ mem => (List.not_mem_nil mem).elim
  | .node _ fields, Γ, hs, (j, ts), given, found => by
      obtain ⟨⟨s, σ⟩, _, inferred⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨θ, _, _, _, _, sources⟩ := L.infer_sound _ _ _ inferred
      intro test mem
      rcases sources test mem with ⟨k, a, answered, inside⟩ | own
      · obtain ⟨ask, chosen, answered⟩ := Option.bind_eq_some_iff.mp answered
        obtain ⟨_, _, listed, _⟩ := List.lookup_eq_some_iff.mp chosen
        exact checks_tests further fields ask
          (List.of_mem_zip (listed ▸ List.mem_append_right _ List.mem_cons_self)).2
          (further s σ θ hs given _ (List.get_mem _ _)) answered test inside
      · exact ⟨s, Γ, σ, θ, hs, given, own⟩

theorem checks_tests (further : ∀ s {Ω} (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
      (hs : Facts (table (withProofs P decl) tests) B Ω), I Ω hs →
        ∀ a ∈ L.asks s, I _ (provedFacts σ a.hypotheses θ hs)) :
    ∀ (fields : SignatureIndexedABT.Fields (Head (ParameterTerms (extend cs) B))), ∀ ask ∈ checks every R fields,
      ∀ {Γ} {hs : Facts (table (withProofs P decl) tests) B Γ} {a}, I Γ hs → ask Γ hs = some a →
        ∀ test ∈ a.2, ∃ (s : L.Site) (Ω : List (Ty H V)) (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
          (hs : Facts (table (withProofs P decl) tests) B Ω), I Ω hs ∧ ∃ c ∈ L.checks s, L.testAt σ θ hs c = test
  | .nil, _, mem => (List.not_mem_nil mem).elim
  | .cons _ tree fields, ask, mem => by
      rcases List.mem_cons.mp mem with same | mem
      · rw [same]
        exact check_tests further tree
      · exact checks_tests further fields ask mem
end

/-- **Every test that is left is a test of an inference of the page.** -/
theorem statement_tests {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) tests) B Γ} {p} {a}
    (found : statement every R hs p = some a) : ∀ test ∈ a.2, ∃ (s : L.Site) (Ω : List (Ty H V))
      (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ) (hs : Facts (table (withProofs P decl) tests) B Ω),
        ∃ c ∈ L.checks s, L.testAt σ θ hs c = test := by
  intro test mem
  obtain ⟨s, Ω, σ, θ, hs, _, own⟩ :=
    check_tests every R (I := fun _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) _ trivial found test mem
  exact ⟨s, Ω, σ, θ, hs, own⟩
end Tests

section Hypotheses

/-- **A test is left under hypotheses with proofs only**, if neither the inferences of the page nor the caller assumes a
claim that is tested. -/
theorem statement_hypotheses (own : ∀ s, (∀ a ∈ L.asks s, ∀ h ∈ a.hypotheses, Proved h) ∧
      ∀ c ∈ L.checks s, ∀ h ∈ c.hypotheses, Proved h) {Γ : List (Ty H V)}
    {hs : Facts (table (withProofs P decl) tests) B Γ} (given : ∀ h ∈ hs, Proved h) {p} {a}
    (found : statement every R hs p = some a) : ∀ test ∈ a.2, ∀ h ∈ test.hypotheses, Proved h := by
  intro test mem
  obtain ⟨s, Ω, σ, θ, hs, given, c, inside, rfl⟩ := check_tests every R (I := fun _ hs => ∀ h ∈ hs, Proved h)
    (fun s _ σ θ hs given a mem => proved_provedFacts ((own s).1 a mem) θ given) _ given found test mem
  exact proved_provedFacts ((own s).2 c inside) θ given
end Hypotheses

section Untested
variable (none : ∀ s, L.checks s = [])
include none

/-- If no inference of a page asks for a test, then no test is left. -/
theorem statement_untested {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) tests) B Γ} {p} {a}
    (found : statement every R hs p = some a) : a.2 = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun test mem => ?_
  obtain ⟨s, _, _, _, _, c, inside, _⟩ := statement_tests every R found test mem
  rw [none s] at inside
  cases inside

variable (C : GuardedPremises.Interpretation B) (E : Laws tests B)

/-- **On a page whose inferences test nothing, the program checks proofs**: `p` proves `j` exactly when `j` is the
statement that it finds. -/
theorem derivable_iff_statement {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) tests) B Γ}
    (named : Named hs) {p j} :
    L.Derivable O.proofs B C E ⟨Γ, hs, asked p j⟩ ↔ (statement every R hs p).map Prod.fst = some j := by
  rw [derivable_iff every R C E named]
  constructor
  · rintro ⟨ts, found, _⟩
    exact congrArg (Option.map Prod.fst) found
  · intro found
    obtain ⟨⟨j', ts⟩, finds, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain rfl := statement_untested every R none finds
    exact ⟨[], finds, fun _ mem => (List.not_mem_nil mem).elim⟩

/-- **So it is decided whether `p` proves `j`.** -/
def decidableUntested {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) tests) B Γ} (named : Named hs) (p j) :
    Decidable (L.Derivable O.proofs B C E ⟨Γ, hs, asked p j⟩) :=
  decidable_of_iff _ (derivable_iff_statement every R none C E named).symm
end Untested

end Operations

end Page

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
