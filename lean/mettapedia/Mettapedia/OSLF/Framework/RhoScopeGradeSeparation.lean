module

public import Mettapedia.OSLF.Framework.RhoScopeExpressionDecomposition
public import Mettapedia.OSLF.Syntax.RhoScopedOriginDecision
public import Mettapedia.OSLF.Syntax.RhoScopedScopeUnnamedControls
public import Mettapedia.OSLF.Syntax.RhoScopeOperationalSeparation
import all Init.Data.List.Sort.Basic

/-!
# Grade-zero separation and quotation in the rho scope language

Finding Mind, draft 26, Proposition 18.1 (draft 35, Proposition 20.1)
claims unique process halves under disjoint name extensions and
grade-zero separation. Its first inference requires quotation to be
injective. The equation QuoteDrop and the operational rule Drop have
different roles in the rho presentation.

We use two positive formulas on the source equation classes. Each
process predicate accepts the entire fibre of its quoted name. The
first name is the quote of an output on a non-null name. The second
is the quote of zero. Every pair of processes in the two scopes has
disjoint canonical channel support, even if a drop also contributes
its own operand. Hence every namespace, including each member of a
grading vector, gives zero shared names. Even their component
inventories separate. Nevertheless there are two process splits
of a single name.

This concerns structural equality with the parallel unit and name eta.
It does not concern a calculus identifying drop-after-quote with its
payload by an additional process equation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.RhoScopeGradeSeparation

open Mettapedia.OSLF.Binding RhoSchema RhoQuotationClassFibres RhoScopedParallelInventory
open RhoScopedScopeDecomposition RhoScopedScopeDecision RhoFiniteQuotationOrigins
open RhoScopedNameSeparatedDecomposition RhoScopedOriginDecision
open RhoSchema.IntrinsicEncoding RhoIntrinsicCanonicalBag RhoIntrinsicReadback
open RhoScopedScopeDecompositionControls (secondOutput secondPrime read_second)
open RhoScopedScopeUnnamedControls (idle idlePrime read_idle idle_support_empty second_channel)
open RhoScopeExpression RhoScopeExpressionDecomposition
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Context
open Mettapedia.OSLF.MeTTaIL.Syntax

local instance processDec : DecidableEq (Process []) := equationClassDecision [] Srt.pr
local instance nameDec : DecidableEq (Name []) := equationClassDecision [] Srt.nm

/-- Two characteristic predicates on closed process classes. -/
def body : Bool → Process []
  | true => secondOutput
  | false => zero []

def atoms (bit : Bool) (p : Process []) : Prop := p = body bit

def closedEnv : Environment [] := fun _ _ => False

/-- Admit both the given body and the drop of its quote. -/
def scope (bit : Bool) : Expression Bool .pr :=
  .or (.atom bit) (.drop (.quote (.atom bit)))

def accepted (bit : Bool) := reading atoms closedEnv (scope bit)

theorem accepted_iff (bit : Bool) (p : Process []) :
    accepted bit p ↔ p = body bit ∨ p = drop (quote (body bit)) := by
  change (p = body bit ∨ ∃ n, (∃ q, q = body bit ∧ quote q = n) ∧ drop n = p) ↔ _
  constructor
  · rintro (eq | ⟨_,⟨_,rfl,rfl⟩,rfl⟩)
    · exact Or.inl eq
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨_,⟨_,rfl,rfl⟩,rfl⟩

instance (bit : Bool) : DecidablePred (accepted bit) :=
  fun p => decidable_of_iff _ (accepted_iff bit p).symm

theorem exposed (bit : Bool) : Exposed (body bit) := by
  cases bit <;> unfold Exposed <;> rfl

/-- The example is independent of which origin a reader supplies. -/
theorem saturated (bit : Bool) (p : Process []) :
    accepted bit p ↔ quote p = quote (body bit) := by
  rw [accepted_iff]
  constructor
  · rintro (rfl | rfl)
    · rfl
    · exact quote_drop _
  · intro eq
    rcases quotation_fibre_complete _ _ eq with suspension | bodyRead
    · exact Or.inr suspension
    · exact Or.inl (Option.some.inj (bodyRead.symm.trans (exposed_body_readback (exposed bit))))

theorem extension_iff (bit : Bool) (n : Name []) :
    reading atoms closedEnv (.quote (scope bit)) n ↔ n = quote (body bit) := by
  change (∃ p, accepted bit p ∧ quote p = n) ↔ _
  constructor
  · rintro ⟨p,h,rfl⟩
    exact (saturated bit p).mp h
  · rintro rfl
    exact ⟨_,(saturated bit _).mpr rfl,rfl⟩

theorem name_extensions_disjoint (n : Name []) :
    ¬ (reading atoms closedEnv (.quote (scope true)) n ∧
        reading atoms closedEnv (.quote (scope false)) n) := by
  rw [extension_iff, extension_iff]
  rintro ⟨rfl,eq⟩
  exact (by decide +kernel : quote (body true) ≠ quote (body false)) eq

abbrev resting : Process [] := drop (quote secondOutput)

def restingPrime : Prime [] :=
  ⟨encodeEquationClass resting, contents_prime resting (by decide +kernel)⟩

theorem read_resting : read resting = {restingPrime} := by
  apply values_injective []
  rw [values_read, components_bagContents]
  decide +kernel

/-- Count a dropped name as well as every canonical communication
channel. The two support readings give the same zero-overlap verdict. -/
def support (p : Process []) : Set Pattern :=
  channelSupport p ∪ {x | ∃ prime ∈ read p, dropBody prime.val = some x}

theorem right_support {p : Process []} (ok : accepted false p) :
    support p ⊆ {encodeEquationClass (quote (zero []))} := by
  rcases (accepted_iff false p).mp ok with rfl | rfl
  · change support (zero []) ⊆ _
    unfold support
    have empty : channelSupport (zero []) = ∅ := RhoScopeQuotientControls.null_support_empty
    simp [empty,read_zero]
  · change support idle ⊆ _
    unfold support
    simp only [idle_support_empty, read_idle, Set.empty_union, Multiset.mem_singleton,
      exists_eq_left]
    intro x h
    change some (encodeEquationClass (quote (zero []))) = some x at h
    exact (Option.some.inj h).symm

theorem left_support {p : Process []} (ok : accepted true p) :
    encodeEquationClass (quote (zero [])) ∉ support p := by
  rcases (accepted_iff true p).mp ok with rfl | rfl
  · change _ ∉ support secondOutput
    rw [support, second_channel, read_second]
    simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,
      Multiset.mem_singleton,exists_eq_left]
    decide +kernel
  · change _ ∉ support resting
    have carried : channelSupport resting = {encodeEquationClass (quote visible)} := by
      change freeNames (.apply "PDrop" [.apply "NQuote" [
        .apply "POutput" [encodeEquationClass (quote visible), .apply "PZero" []]]]) = _
      simp [freeNames]
    rw [support, carried, read_resting]
    simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,
      Multiset.mem_singleton,exists_eq_left]
    decide +kernel

theorem zero_overlap {p q : Process []} (lp : accepted true p) (rq : accepted false q) :
    Disjoint (support p) (support q) := by
  apply Set.disjoint_left.mpr
  intro x left right
  have eq : x = encodeEquationClass (quote (zero [])) := right_support rq right
  exact left_support lp (eq ▸ left)

theorem separated : NameSeparated (accepted true) (accepted false) := by
  intro p q lp rq
  exact (zero_overlap lp rq).mono Set.subset_union_left Set.subset_union_left

theorem canonical_grade_zero (region : Set Pattern) {p q : Process []}
    (lp : accepted true p) (rq : accepted false q) :
    (channelSupport p ∩ channelSupport q ∩ region).Finite ∧
      Nat.card ↥(channelSupport p ∩ channelSupport q ∩ region) = 0 := by
  rw [Set.disjoint_iff_inter_eq_empty.mp (separated p q lp rq),Set.empty_inter]
  simp

/-- A grade is the finite cardinality of the shared names selected
by a namespace. Empty intersection works for every selection. -/
theorem grade_zero (region : Set Pattern) {p q : Process []}
    (lp : accepted true p) (rq : accepted false q) :
    (support p ∩ support q ∩ region).Finite ∧
      Nat.card ↥(support p ∩ support q ∩ region) = 0 := by
  rw [Set.disjoint_iff_inter_eq_empty.mp (zero_overlap lp rq),Set.empty_inter]
  simp

/-- The two scopes also separate complete parallel components. -/
def colour (p : Prime []) : Bool := decide (p.val ≠ idlePrime.val)

theorem coloured_left : LeftSupported colour (accepted true) := by
  intro inventory ok prime inside
  rcases (accepted_iff true _).mp ok with left | left
  · have eq : inventory = read secondOutput := by
      exact (read_write inventory).symm.trans (congrArg read left)
    rw [eq, read_second, Multiset.mem_singleton] at inside
    subst prime
    decide +kernel
  · have eq : inventory = read resting := by
      exact (read_write inventory).symm.trans (congrArg read left)
    rw [eq, read_resting, Multiset.mem_singleton] at inside
    subst prime
    decide +kernel

theorem coloured_right : RightSupported colour (accepted false) := by
  intro inventory ok prime inside
  rcases (accepted_iff false _).mp ok with right | right
  · have eq : inventory = read (zero []) := by
      exact (read_write inventory).symm.trans (congrArg read right)
    rw [eq,read_zero] at inside
    exact (Multiset.notMem_zero _ inside).elim
  · have eq : inventory = read idle := by
      exact (read_write inventory).symm.trans (congrArg read right)
    rw [eq,read_idle,Multiset.mem_singleton] at inside
    subst prime
    simp [colour]

theorem components_separate : ComponentSeparated (accepted true) (accepted false) :=
  classified_component_separation coloured_left coloured_right

/-- Even a communication under the parallel context would need an input. -/
theorem no_communication {p q : Process []} (lp : accepted true p) (rq : accepted false q) :
    ¬ ∃ occurrence : ScopedEquationEvents.Event RhoScopedEquationEventControls.rules
      RhoScopedEquationEventControls.parallelPermission ([], Srt.pr),
        occurrence.sourceClass rhoSourceE = join p q := by
  have empty : RhoSourceInputInventory.count (join p q) = 0 := by
    rcases (accepted_iff true _).mp lp with rfl | rfl <;>
      rcases (accepted_iff false _).mp rq with rfl | rfl <;> rfl
  rintro ⟨occurrence,readout⟩
  have positive := RhoSourceInputInventory.event_source_has_input occurrence
  rw [readout,empty] at positive
  exact Nat.lt_irrefl _ positive

abbrev common := quote secondOutput
abbrev direct := (secondOutput,zero [])
abbrev delayed := (resting,zero [])

theorem distinct : direct ≠ delayed := by
  intro eq
  exact (exposed_iff_not_drop _).mp (exposed true) ⟨common,congrArg Prod.fst eq⟩

theorem direct_admitted : Admitted (accepted true) (accepted false) common direct :=
  ⟨(accepted_iff _ _).mpr (Or.inl rfl), (accepted_iff _ _).mpr (Or.inl rfl),
    congrArg quote (join_zero_right secondOutput)⟩

theorem delayed_admitted : Admitted (accepted true) (accepted false) common delayed :=
  ⟨(accepted_iff _ _).mpr (Or.inr rfl), (accepted_iff _ _).mpr (Or.inl rfl),
    (congrArg quote (join_zero_right resting)).trans (quote_drop common)⟩

/-- The independently enumerated catalogue contains precisely both pairs. -/
theorem catalogue_exact :
    admittedCatalogue (accepted true) (accepted false) common = {direct,delayed} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p inside
    rw [Finset.mem_insert, Finset.mem_singleton] at inside
    apply (mem_admittedCatalogue _ _).mpr
    rcases inside with rfl | rfl
    · exact direct_admitted
    · exact delayed_admitted
  · rw [Finset.card_pair distinct]
    exact at_most_two components_separate _

theorem classified_exact :
    classified colour (accepted true) (accepted false) common = {direct,delayed} :=
  (classified_eq_catalogue coloured_left coloured_right common).trans catalogue_exact

/-- A statement in the sorted scope language. Grades are zero even
when the channels of dropped names are counted. The pair inequality
is already on structural congruence classes. -/
theorem grade_zero_does_not_determine_parts :
    (∀ n, ¬ (reading atoms closedEnv (.quote (scope true)) n ∧
      reading atoms closedEnv (.quote (scope false)) n)) ∧
    (∀ p q, accepted true p → accepted false q → ∀ region : Set Pattern,
      (support p ∩ support q ∩ region).Finite ∧ Nat.card ↥(support p ∩ support q ∩ region) = 0) ∧
    ComponentSeparated (accepted true) (accepted false) ∧
    reading atoms closedEnv (.quote (.par (scope true) (scope false))) common ∧
    ¬ ∃! pair, Admitted (accepted true) (accepted false) common pair := by
  refine ⟨name_extensions_disjoint, fun _ _ lp rq region => grade_zero region lp rq,
    components_separate, ?_, ?_⟩
  · rw [reading_quote_parallel]
    exact ⟨direct.1,direct.2,direct_admitted⟩
  · intro unique
    exact distinct (unique.unique direct_admitted delayed_admitted)

/-- The two tests below separately require the two different origins.
Splitting the name before seeing its predicates cannot implement both,
even when the scopes of each test have disjoint support. -/
theorem no_predicate_independent_split :
    ¬ ∃ choose : Name [] → Process [] × Process [],
      ∀ φ ψ : Expression Bool .pr,
        NameSeparated (reading atoms closedEnv φ) (reading atoms closedEnv ψ) →
        (∀ n, ¬ (reading atoms closedEnv (.quote φ) n ∧ reading atoms closedEnv (.quote ψ) n)) →
        ∀ n, reading atoms closedEnv (.quote (.par φ ψ)) n →
          Admitted (reading atoms closedEnv φ) (reading atoms closedEnv ψ) n (choose n) := by
  rintro ⟨choose,correct⟩
  have recover (φ : Expression Bool .pr) (subset : ∀ p, reading atoms closedEnv φ p → accepted true p)
      (p : Process []) (member : reading atoms closedEnv φ p) (same : quote p = common) :
      reading atoms closedEnv φ (choose common).1 := by
    have disjoint : NameSeparated (reading atoms closedEnv φ) (accepted false) :=
      fun a b ha hb => separated a b (subset a ha) hb
    have images (n : Name []) :
        ¬ (reading atoms closedEnv (.quote φ) n ∧ reading atoms closedEnv (.quote (scope false)) n) := by
      rintro ⟨⟨a,ha,eq⟩,hb⟩
      exact name_extensions_disjoint n ⟨⟨a,subset a ha,eq⟩,hb⟩
    apply (correct φ (scope false) disjoint images common ?_).1
    rw [reading_quote_parallel]
    exact ⟨p,zero [],member,(accepted_iff _ _).mpr (Or.inl rfl),
      (congrArg quote (join_zero_right p)).trans same⟩
  have directEq : (choose common).1 = secondOutput :=
    recover (.atom true) (fun _ h => Or.inl h) secondOutput rfl rfl
  have delayedEq := recover (.drop (.quote (.atom true))) (fun _ h => Or.inr h)
    resting ⟨common,⟨secondOutput,rfl,rfl⟩,rfl⟩ (quote_drop common)
  obtain ⟨n,_,eq⟩ := delayedEq
  exact (exposed_iff_not_drop _).mp (exposed true) ⟨n,(eq.trans directEq).symm⟩

end Mettapedia.OSLF.Framework.RhoScopeGradeSeparation
