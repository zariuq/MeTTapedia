module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ClausesInWorlds
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Semantics

/-!
# Judgments that hold only by their inferences

A judgment can be given its meaning by inferences: it holds where one of them gives it, and only there. So what such
judgments have in common can be shown by cases and by induction. This file has these meanings in worlds.

* `Ground`: worlds in which the judgments of a logic hold as they are derived. Some of the worlds are states, where all
  judgments hold but those that speak about them.
* `Least`: what holds by some inferences, where it is known what holds already. A premise is about all later worlds.
* `Layers`: inferences with a rank for each judgment. A premise may be about judgments of the same rank, but its
  hypotheses have a lower one. `Layers.Holds` is what holds by all of them.
* `Layers.valid`: the inferences are valid.
* `Layers.inverted`: a judgment holds only by one of them.
* `Layers.induction`: a statement about a judgment can be shown by induction over them.
* `Layers.moved_text`: judgments about texts, whose inferences have only plain premises about texts, hold for all terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (underBinders_zero)
open CodedWorlds (Kept Stands Valid)

/-! ## The judgment of an instance -/

theorem statedBy_fill (ρ : Nat → Tree) (depth : Nat) :
    ∀ {t : SchemeTree} {i : Nat}, judgmentOf t = some i → statedBy (fill id ρ depth t) = some i
  | .node (.inl (.judgment _ _)) _, _, rfl => rfl

theorem statedBy_substitute (σ : Nat → Tree) : ∀ {t : Tree} {i : Nat}, statedBy t = some i →
    statedBy (t.substituteMany σ) = some i
  | .node (.judgment _ _) _, _, rfl => rfl

theorem statedBy_schemeAt (ρ : Nat → Tree) (terms : List Tree) {t : SchemeTree} {i : Nat}
    (states : judgmentOf t = some i) : statedBy (schemeAt ρ terms t) = some i :=
  statedBy_substitute _ (statedBy_fill ρ _ states)

/-! ## A logic in worlds -/

/-- **Kinds of judgments**, by their numbers. -/
structure Kinds where
  /-- The judgments of the logic, and those that speak about states. -/
  own : Nat → Bool
  /-- The judgments that do not speak about states. -/
  quiet : Nat → Bool
  /-- Judgments of the logic that no hypothesis states: they hold only by its inferences. -/
  settled : Nat → Bool
  /-- Judgments whose first term is a variable where they hold. -/
  declares : Nat → Bool
  /-- The sorts that variables may have. -/
  sort : SortCode → Bool
  /-- What may be assumed below variables of these sorts. -/
  assumable : List SortCode → SchemeTree → Bool

/-- **A logic in worlds.** Its judgments, those of the kind `own`, hold in the worlds as they are derived. The others
hold only in the states. -/
structure Ground (W : CodedWorlds) (A : HeadCode → Option (List Arity × SortCode)) (kinds : Kinds)
    (logic : List InferenceCode) where
  /-- What holds in a world. -/
  Holds : W.World → Tree → Prop
  kept : Kept Holds
  arity : ∀ h x, A h = some x → W.arity h = some x
  /-- The inferences of the logic are valid. -/
  valid : ∀ c ∈ logic, Valid Holds c
  /-- The worlds in which every judgment holds that does not speak about them. -/
  State : W.World → Prop
  states : ∀ {w}, State w → ∀ {t i}, statedBy t = some i → kinds.quiet i = true → Holds w t
  owned : ∀ {w}, ¬ State w → ∀ {t i}, statedBy t = some i → Holds w t → kinds.own i = true
  /-- A judgment that no hypothesis states holds only by an inference. -/
  inverted : ∀ {w}, ¬ State w → ∀ {t i}, statedBy t = some i → kinds.settled i = true → Holds w t →
    ∃ c ∈ logic, judgmentOf c.conclusion = some i ∧ ∃ ρ, W.Values c.unknowns w ρ ∧ fill id ρ 0 c.conclusion = t ∧
      ∀ p ∈ c.premises, Stands Holds c.unknowns w ρ p
  declared : ∀ {w}, ¬ State w → ∀ {i sorts n t rest}, kinds.declares i = true →
    Holds w (.node (.judgment i sorts) (.cons n t rest)) → ∃ x, t = .idx x
  /-- There is a later world with further variables and hypotheses. -/
  extended : ∀ {w}, ¬ State w → ∀ {us ρ}, W.Values us w ρ → ∀ (qs : List SortCode) (hs : List SchemeTree),
    (∀ q ∈ qs, kinds.sort q = true) →
      (∀ h ∈ hs, kinds.assumable qs h = true ∧ h.sorted (schemeArity A us) qs stated = true) →
        ∃ v, ¬ State v ∧ W.context v = qs ++ W.context w ∧ W.Later w v (fun i => .idx (qs.length + i)) ∧
          ∀ h ∈ hs, Holds v (fill id ρ qs.length h)

/-! ## What holds by inferences -/

/-- **What holds by the inferences `cs`**, where `T` says what holds already. The hypotheses of a premise are about what
holds already, and its judgment may hold by the inferences again. -/
inductive Least (W : CodedWorlds) (T : W.World → Tree → Prop) (cs : List InferenceCode) : W.World → Tree → Prop
  | already {w t} (holds : T w t) : Least W T cs w t
  | inference {w} (c : InferenceCode) (mem : c ∈ cs) (ρ : Nat → Tree) (values : W.Values c.unknowns w ρ)
      (premises : ∀ p ∈ c.premises, ∀ v δ, W.Later w v δ → ∀ terms, TermsOf W.arity (W.context v) terms p.binders →
        (∀ h ∈ p.hypotheses, T v (schemeAt (movedValues c.unknowns δ ρ) terms h)) →
          Least W T cs v (schemeAt (movedValues c.unknowns δ ρ) terms p.judgment)) :
      Least W T cs w (fill id ρ 0 c.conclusion)

/-- What a clause concludes is moved by moving the values. -/
theorem InferenceCode.conclusion_moved {A : HeadCode → Option (List Arity × SortCode)} {c : InferenceCode}
    (sorted : c.sorted A = true) (ρ δ : Nat → Tree) :
    (fill id ρ 0 c.conclusion : Tree).substituteMany δ = fill id (movedValues c.unknowns δ ρ) 0 c.conclusion := by
  have law := instance_moved (operation := (id : HeadCode → HeadCode)) ρ δ (c.sorted_conclusion sorted)
  rwa [List.length_nil, underBinders_zero] at law

theorem Least.kept {W : CodedWorlds} {A : HeadCode → Option (List Arity × SortCode)} {T : W.World → Tree → Prop}
    {cs : List InferenceCode} (kept : Kept T) (sorted : ∀ c ∈ cs, c.sorted A = true) : Kept (Least W T cs) := by
  intro v w δ later t holds
  cases holds with
  | already holds => exact .already (kept later t holds)
  | inference c mem ρ values premises =>
      rw [c.conclusion_moved (sorted c mem)]
      refine .inference c mem _ (values.moved later) fun p there u ε next terms sorts hyps => ?_
      rw [movedValues_movedValues] at hyps ⊢
      exact premises p there u _ (W.after later next) terms sorts hyps

/-! ## Ranks -/

/-- The rank of the judgment that a scheme states. -/
def rankOf (rank : Nat → Nat) (t : SchemeTree) : Nat :=
  match judgmentOf t with
  | some i => rank i
  | none => 0

theorem rankOf_eq {rank : Nat → Nat} {t : SchemeTree} {i : Nat} (states : judgmentOf t = some i) :
    rankOf rank t = rank i := by rw [rankOf, states]

theorem exists_ranked {rank : Nat → Nat} {t : SchemeTree} {n : Nat} (is : rankOf rank t = n + 1) :
    ∃ i, judgmentOf t = some i ∧ rank i = n + 1 := by
  unfold rankOf at is
  split at is
  · rename_i i states
    exact ⟨i, states, is⟩
  · cases is

/-- **Whether an inference fits the ranks**: its conclusion has one, no premise has a higher one, and the hypotheses
have lower ones. -/
def InferenceCode.ranked (rank : Nat → Nat) (c : InferenceCode) : Bool :=
  Nat.blt 0 (rankOf rank c.conclusion) && c.premises.all fun p =>
    Nat.ble (rankOf rank p.judgment) (rankOf rank c.conclusion) && ((judgmentOf p.judgment).isSome &&
      p.hypotheses.all fun h => Nat.blt (rankOf rank h) (rankOf rank c.conclusion) && (judgmentOf h).isSome)

/-- **Inferences that give judgments their meaning**, in ranks. The judgments of rank zero have theirs already. -/
structure Layers where
  inferences : List InferenceCode
  rank : Nat → Nat
  /-- The highest rank. -/
  height : Nat

namespace Layers
variable (L : Layers) {W : CodedWorlds}

/-- The inferences of one rank. -/
def layer (n : Nat) : List InferenceCode := L.inferences.filter fun c => Nat.beq (rankOf L.rank c.conclusion) n

/-- What holds by the inferences up to a rank. -/
def upTo (T : W.World → Tree → Prop) : Nat → W.World → Tree → Prop
  | 0 => T
  | n + 1 => Least W (upTo T n) (L.layer (n + 1))

/-- **What holds by the inferences**, where `T` says what holds already. -/
def Holds (T : W.World → Tree → Prop) : W.World → Tree → Prop := L.upTo T L.height

/-- Whether all inferences consist of judgments and fit the ranks. -/
def fits (A : HeadCode → Option (List Arity × SortCode)) : Bool :=
  L.inferences.all fun c => c.sorted A && (c.ranked L.rank && Nat.ble (rankOf L.rank c.conclusion) L.height)

variable {L} {A : HeadCode → Option (List Arity × SortCode)} {T : W.World → Tree → Prop}

theorem mem_layer {n : Nat} {c : InferenceCode} :
    c ∈ L.layer n ↔ c ∈ L.inferences ∧ rankOf L.rank c.conclusion = n := by
  rw [layer, List.mem_filter, Nat.beq_eq]

/-- A judgment of another rank does not hold by the inferences of this rank. -/
theorem upTo_succ {n : Nat} {w : W.World} {t : Tree} {i : Nat} (states : statedBy t = some i)
    (other : L.rank i ≠ n + 1) : L.upTo T (n + 1) w t ↔ L.upTo T n w t := by
  constructor
  · intro holds
    cases holds with
    | already holds => exact holds
    | inference c mem ρ _ _ =>
        obtain ⟨j, states', is⟩ := exists_ranked (mem_layer.mp mem).2
        obtain rfl := Option.some.inj ((statedBy_fill ρ 0 states').symm.trans states)
        exact (other is).elim
  · exact .already

/-- What holds for a judgment is settled at its rank. -/
theorem upTo_iff {n : Nat} {w : W.World} {t : Tree} {i : Nat} (states : statedBy t = some i) (below : L.rank i ≤ n) :
    ∀ m, n ≤ m → (L.upTo T m w t ↔ L.upTo T n w t) := by
  intro m above
  induction above with
  | refl => rfl
  | @step m above ih =>
      have more := Nat.le_trans below above
      exact (upTo_succ states (by omega)).trans ih

theorem holds_iff {n : Nat} {w : W.World} {t : Tree} {i : Nat} (states : statedBy t = some i) (below : L.rank i ≤ n)
    (inside : n ≤ L.height) : L.Holds T w t ↔ L.upTo T n w t := upTo_iff states below _ inside

/-- The judgments that have their meaning already keep it. -/
theorem holds_already {w : W.World} {t : Tree} {i : Nat} (states : statedBy t = some i) (is : L.rank i = 0) :
    L.Holds T w t ↔ T w t := holds_iff (n := 0) states (by omega) (Nat.zero_le _)

theorem holds_of_already {w : W.World} {t : Tree} (holds : T w t) : L.Holds T w t := by
  unfold Holds
  induction L.height with
  | zero => exact holds
  | succ n ih => exact .already ih

section Fits
variable (fits : L.fits A = true)
include fits

theorem fits_sorted {c : InferenceCode} (mem : c ∈ L.inferences) : c.sorted A = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits c mem)).1

theorem fits_height {c : InferenceCode} (mem : c ∈ L.inferences) : rankOf L.rank c.conclusion ≤ L.height :=
  Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits c mem)).2).2

theorem fits_conclusion {c : InferenceCode} (mem : c ∈ L.inferences) :
    ∃ i n, judgmentOf c.conclusion = some i ∧ L.rank i = n + 1 ∧ rankOf L.rank c.conclusion = n + 1 := by
  have ranked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits c mem)).2).1
  have positive := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp ranked).1
  obtain ⟨n, is⟩ := Nat.exists_eq_add_of_le' positive
  obtain ⟨i, states, same⟩ := exists_ranked is
  exact ⟨i, n, states, same, is⟩

theorem fits_premise {c : InferenceCode} (mem : c ∈ L.inferences) {p : PremiseCode} (there : p ∈ c.premises) :
    (∃ i, judgmentOf p.judgment = some i ∧ L.rank i ≤ rankOf L.rank c.conclusion) ∧
      ∀ h ∈ p.hypotheses, ∃ i, judgmentOf h = some i ∧ L.rank i < rankOf L.rank c.conclusion := by
  have ranked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits c mem)).2).1
  obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ranked).2 p there)
  obtain ⟨is, hyps⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨i, states⟩ := Option.isSome_iff_exists.mp is
  refine ⟨⟨i, states, rankOf_eq (rank := L.rank) states ▸ Nat.le_of_ble_eq_true first⟩, fun h inside => ?_⟩
  obtain ⟨lower, is⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hyps h inside)
  obtain ⟨j, states⟩ := Option.isSome_iff_exists.mp is
  exact ⟨j, states, rankOf_eq (rank := L.rank) states ▸ Nat.le_of_ble_eq_true lower⟩

/-- What holds by the inferences holds in later worlds. -/
theorem upTo_kept (kept : Kept T) : ∀ n, Kept (L.upTo T n)
  | 0 => kept
  | n + 1 => Least.kept (upTo_kept kept n) fun _ mem => fits_sorted fits (mem_layer.mp mem).1

theorem kept (known : Kept T) : Kept (L.Holds T) := upTo_kept fits known _

/-- **The inferences are valid.** -/
theorem valid {c : InferenceCode} (mem : c ∈ L.inferences) : Valid (L.Holds T) c := by
  intro w ρ values premises
  obtain ⟨i, n, states, rank, is⟩ := fits_conclusion fits mem
  have inside : n + 1 ≤ L.height := is ▸ fits_height fits mem
  refine (holds_iff (statedBy_fill ρ 0 states) (Nat.le_of_eq rank) inside).mpr ?_
  refine .inference c (mem_layer.mpr ⟨mem, is⟩) ρ values fun p there v δ later terms sorts hyps => ?_
  obtain ⟨⟨j, judges, below⟩, lower⟩ := fits_premise fits mem there
  refine (holds_iff (statedBy_schemeAt _ _ judges) (is ▸ below) inside).mp (premises p there v δ later terms sorts ?_)
  intro h mem'
  obtain ⟨k, names, less⟩ := lower h mem'
  exact (holds_iff (statedBy_schemeAt _ _ names) (n := n) (by omega) (by omega)).mpr (hyps h mem')

/-- A judgment holds in a world only by an inference of its rank, or it holds already. -/
theorem upTo_inverted {w : W.World} {t : Tree} {i : Nat} (states : statedBy t = some i) :
    ∀ n ≤ L.height, L.upTo T n w t → T w t ∨ L.rank i ≤ n ∧ ∃ c ∈ L.inferences, judgmentOf c.conclusion = some i ∧
      ∃ ρ, W.Values c.unknowns w ρ ∧ fill id ρ 0 c.conclusion = t ∧ ∀ p ∈ c.premises,
        Stands (L.Holds T) c.unknowns w ρ p
  | 0, _, holds => .inl holds
  | n + 1, inside, holds => by
      cases holds with
      | already holds => exact (upTo_inverted states n (by omega) holds).imp_right fun ⟨below, rest⟩ => ⟨by omega, rest⟩
      | inference c mem ρ values premises =>
          obtain ⟨mem, is⟩ := mem_layer.mp mem
          obtain ⟨j, states', rank⟩ := exists_ranked is
          obtain rfl := Option.some.inj ((statedBy_fill ρ 0 states').symm.trans states)
          refine .inr ⟨Nat.le_of_eq rank, c, mem, states', ρ, values, rfl, fun p there v δ later terms sorts hyps => ?_⟩
          obtain ⟨⟨j, judges, below⟩, lower⟩ := fits_premise fits mem there
          refine (holds_iff (statedBy_schemeAt _ _ judges) (is ▸ below) inside).mpr
            (premises p there v δ later terms sorts fun h mem' => ?_)
          obtain ⟨k, names, less⟩ := lower h mem'
          exact (holds_iff (statedBy_schemeAt _ _ names) (n := n) (by omega) (by omega)).mp (hyps h mem')
end Fits
end Layers

/-! ## The meanings on a ground -/

namespace Ground
variable {W : CodedWorlds} {A : HeadCode → Option (List Arity × SortCode)} {kinds : Kinds}
  {logic : List InferenceCode} (G : Ground W A kinds logic) {L : Layers} (fits : L.fits A = true)

/-- What holds of a judgment that has no meaning in the logic. -/
theorem holds_state {w : W.World} (state : G.State w) {t : Tree} {i : Nat} (states : statedBy t = some i)
    (is : kinds.quiet i = true) : L.Holds G.Holds w t := Layers.holds_of_already (G.states state states is)

include fits in
/-- **A judgment holds only by its inferences**, outside the states. -/
theorem only_by_inference (apart : ∀ i, kinds.own i = true → L.rank i = 0) {w : W.World} (list : ¬ G.State w)
    {t : Tree} {i : Nat} (states : statedBy t = some i) (ranked : L.rank i ≠ 0) (holds : L.Holds G.Holds w t) :
    ∃ c ∈ L.inferences, judgmentOf c.conclusion = some i ∧ ∃ ρ, W.Values c.unknowns w ρ ∧
      fill id ρ 0 c.conclusion = t ∧ ∀ p ∈ c.premises, Stands (L.Holds G.Holds) c.unknowns w ρ p :=
  ((Layers.upTo_inverted fits states _ (Nat.le_refl _) holds).resolve_left fun already =>
    ranked (apart i (G.owned list states already))).2

/-- Whether a premise consists of judgments of the logic. -/
def _root_.Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PremiseCode.consistsOf (own : Nat → Bool)
    (p : PremiseCode) : Bool :=
  (judgmentOf p.judgment).any own && p.hypotheses.all fun h => (judgmentOf h).any own

/-- Whether an inference consists of judgments of the logic. -/
def _root_.Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.InferenceCode.consistsOf (own : Nat → Bool)
    (c : InferenceCode) : Bool :=
  (judgmentOf c.conclusion).any own && c.premises.all (·.consistsOf own)

/-- A premise with judgments of the logic stands as it does in the logic. -/
theorem stands_logic (apart : ∀ i, kinds.own i = true → L.rank i = 0) {p : PremiseCode}
    (consists : p.consistsOf kinds.own = true) {us : List Arity} {w : W.World} {ρ : Nat → Tree} :
    Stands (L.Holds G.Holds) us w ρ p ↔ Stands G.Holds us w ρ p := by
  obtain ⟨judges, assumes⟩ := Bool.and_eq_true_iff.mp consists
  have same {t : SchemeTree} (is : (judgmentOf t).any kinds.own = true) (v : W.World) (σ : Nat → Tree)
      (terms : List Tree) : L.Holds G.Holds v (schemeAt σ terms t) ↔ G.Holds v (schemeAt σ terms t) := by
    obtain ⟨i, states, is⟩ := exists_judgment is
    exact Layers.holds_already (statedBy_schemeAt _ _ states) (apart i is)
  constructor
  · intro stands v δ later terms sorts hyps
    exact (same judges ..).mp (stands v δ later terms sorts fun h mem =>
      (same (List.all_eq_true.mp assumes h mem) ..).mpr (hyps h mem))
  · intro stands v δ later terms sorts hyps
    exact (same judges ..).mpr (stands v δ later terms sorts fun h mem =>
      (same (List.all_eq_true.mp assumes h mem) ..).mp (hyps h mem))

/-- **The inferences of the logic stay valid** when other judgments get a meaning. -/
theorem valid_logic (apart : ∀ i, kinds.own i = true → L.rank i = 0) {c : InferenceCode} (mem : c ∈ logic)
    (consists : c.consistsOf kinds.own = true) : Valid (L.Holds G.Holds) c := by
  obtain ⟨concludes, premises⟩ := Bool.and_eq_true_iff.mp consists
  obtain ⟨i, states, is⟩ := exists_judgment concludes
  exact fun w ρ values stand => (Layers.holds_already (statedBy_fill ρ 0 states) (apart i is)).mpr
    (G.valid c mem w ρ values fun p there =>
      (G.stands_logic apart (List.all_eq_true.mp premises p there)).mp (stand p there))

/-- A judgment of the logic that no hypothesis states holds only by an inference of the logic. -/
theorem only_by_logic (apart : ∀ i, kinds.own i = true → L.rank i = 0)
    (consists : ∀ c ∈ logic, c.consistsOf kinds.own = true) {w : W.World} (list : ¬ G.State w) {t : Tree} {i : Nat}
    (states : statedBy t = some i) (is : kinds.own i = true) (settled : kinds.settled i = true)
    (holds : L.Holds G.Holds w t) : ∃ c ∈ logic, judgmentOf c.conclusion = some i ∧ ∃ ρ,
      W.Values c.unknowns w ρ ∧ fill id ρ 0 c.conclusion = t ∧
        ∀ p ∈ c.premises, Stands (L.Holds G.Holds) c.unknowns w ρ p := by
  obtain ⟨c, mem, concludes, ρ, values, same, premises⟩ :=
    G.inverted list states settled ((Layers.holds_already states (apart i is)).mp holds)
  exact ⟨c, mem, concludes, ρ, values, same, fun p there => (G.stands_logic apart
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (consists c mem)).2 p there)).mpr (premises p there)⟩

/-! ### Induction -/

include fits in
/-- **Induction over the inferences of one rank.** The statement `C` has to hold in the states, and for the conclusion
of an inference wherever its premises stand and the statement holds for those of this rank. -/
theorem induction (apart : ∀ i, kinds.own i = true → L.rank i = 0) {n : Nat} {C : W.World → Tree → Prop}
    (inStates : ∀ {w}, G.State w → ∀ t, C w t)
    (step : ∀ c ∈ L.inferences, rankOf L.rank c.conclusion = n + 1 → ∀ w ρ, ¬ G.State w → W.Values c.unknowns w ρ →
      (∀ p ∈ c.premises, Stands (L.Holds G.Holds) c.unknowns w ρ p) →
        (∀ p ∈ c.premises, rankOf L.rank p.judgment = n + 1 → ∀ v δ, W.Later w v δ → ∀ terms,
          TermsOf W.arity (W.context v) terms p.binders →
            (∀ h ∈ p.hypotheses, L.Holds G.Holds v (schemeAt (movedValues c.unknowns δ ρ) terms h)) →
              C v (schemeAt (movedValues c.unknowns δ ρ) terms p.judgment)) →
          C w (fill id ρ 0 c.conclusion)) {w : W.World} {t : Tree} {i : Nat} (states : statedBy t = some i)
    (rank : L.rank i = n + 1) (holds : L.Holds G.Holds w t) : C w t := by
  by_cases inside : n + 1 ≤ L.height
  · have here : Least W (L.upTo G.Holds n) (L.layer (n + 1)) w t :=
      (Layers.holds_iff states (Nat.le_of_eq rank) inside).mp holds
    clear holds
    induction here generalizing i with
    | @already w t holds =>
        by_cases state : G.State w
        · exact inStates state t
        · rcases Layers.upTo_inverted fits states n (by omega) holds with already | ⟨below, _⟩
          · have := apart i (G.owned state states already)
            omega
          · omega
    | @inference w c mem ρ values premises ih =>
        obtain ⟨mem, is⟩ := Layers.mem_layer.mp mem
        by_cases state : G.State w
        · exact inStates state _
        · have lower {p : PremiseCode} (there : p ∈ c.premises) {v : W.World} {δ : Nat → Tree} {terms : List Tree}
              (hyps : ∀ h ∈ p.hypotheses, L.Holds G.Holds v (schemeAt (movedValues c.unknowns δ ρ) terms h)) :
              ∀ h ∈ p.hypotheses, L.upTo G.Holds n v (schemeAt (movedValues c.unknowns δ ρ) terms h) := by
            intro h mem'
            obtain ⟨k, names, less⟩ := (Layers.fits_premise fits mem there).2 h mem'
            exact (Layers.holds_iff (statedBy_schemeAt _ _ names) (n := n) (by omega) (by omega)).mp (hyps h mem')
          refine step c mem is w ρ state values (fun p there v δ later terms sorts hyps => ?_)
            fun p there same v δ later terms sorts hyps => ?_
          · obtain ⟨j, judges, below⟩ := (Layers.fits_premise fits mem there).1
            exact (Layers.holds_iff (statedBy_schemeAt _ _ judges) (is ▸ below) inside).mpr
              (premises p there v δ later terms sorts (lower there hyps))
          · obtain ⟨j, judges, ranked⟩ := exists_ranked same
            exact ih p there v δ later terms sorts (lower there hyps) (statedBy_schemeAt _ _ judges) ranked
  · by_cases state : G.State w
    · exact inStates state t
    · rcases Layers.upTo_inverted fits states _ (Nat.le_refl _) holds with already | ⟨below, _⟩
      · have := apart i (G.owned state states already)
        omega
      · omega

/-! ### Judgments about texts -/

/-- Whether the inferences for the judgments with a number in `text` have only plain premises about such judgments. -/
def _root_.Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Layers.textual (L : Layers) (text : Nat → Bool) :
    Bool :=
  L.inferences.all fun c => !(judgmentOf c.conclusion).any text || c.premises.all fun p =>
    p.binders.isEmpty && (p.hypotheses.isEmpty && (judgmentOf p.judgment).any text)

include fits in
theorem upTo_moved (apart : ∀ i, kinds.own i = true → L.rank i = 0) {text : Nat → Bool}
    (textual : L.textual text = true)
    (ranked : ∀ i, text i = true → L.rank i ≠ 0) :
    ∀ (n : Nat) {w : W.World} {t : Tree} {i : Nat}, ¬ G.State w → statedBy t = some i → text i = true →
      L.upTo G.Holds n w t → ∀ v (δ : Nat → Tree),
        (∀ j q, (W.context w)[j]? = some q → (δ j).sorted W.arity (W.context v) q = true) →
          L.upTo G.Holds n v (t.substituteMany δ)
  | 0, _, _, i, list, states, is, holds, _, _, _ => (ranked i is (apart i (G.owned list states holds))).elim
  | n + 1, w, t, i, list, states, is, holds, v, δ, terms => by
      change Least W (L.upTo G.Holds n) (L.layer (n + 1)) w t at holds
      induction holds generalizing i v δ with
      | already holds => exact .already (upTo_moved apart textual ranked n list states is holds v δ terms)
      | @inference w c mem ρ values premises ih =>
          have inside := (Layers.mem_layer.mp mem).1
          obtain ⟨j, _, states', _⟩ := Layers.fits_conclusion fits inside
          obtain rfl := Option.some.inj ((statedBy_fill ρ 0 states').symm.trans states)
          have sorted := Layers.fits_sorted fits inside
          have plain := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp textual c inside)).resolve_left (by
            rw [states', Option.any_some, is]
            exact Bool.false_ne_true)
          rw [c.conclusion_moved sorted]
          refine .inference c mem _ (values.moved_terms terms) fun p there u ε next none sorts _ => ?_
          obtain ⟨bs, hs, j⟩ := p
          obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp plain _ there)
          obtain ⟨second, judges⟩ := Bool.and_eq_true_iff.mp rest
          obtain rfl := List.isEmpty_iff.mp first
          obtain rfl := List.isEmpty_iff.mp second
          obtain rfl := List.length_eq_zero_iff.mp sorts.1
          obtain ⟨k, names, is⟩ := exists_judgment judges
          have moved := ih _ there w .idx (W.here w) [] ⟨rfl, fun _ _ no => by simp at no⟩ (fun _ no => nomatch no) _
            list
            (statedBy_schemeAt _ _ names) is u (fun i => (δ i).substituteMany ε) fun i q found =>
              Term.sorted_substitute _ _ _ _ _ (W.sorted next) (terms i q found)
          have law := instance_moved (operation := (id : HeadCode → HeadCode)) ρ (fun i => (δ i).substituteMany ε)
            (PremiseCode.sorted_judgment (c.sorted_premise sorted there))
          rw [List.length_nil, underBinders_zero] at law
          rw [movedValues_idx, schemeAt_nil, law] at moved
          rw [movedValues_movedValues, schemeAt_nil]
          exact moved

include fits in
/-- **A judgment about texts holds for all terms**, whether they lead to a later world or not. -/
theorem moved_text (apart : ∀ i, kinds.own i = true → L.rank i = 0) {text : Nat → Bool}
    (textual : L.textual text = true)
    (ranked : ∀ i, text i = true → L.rank i ≠ 0) {w : W.World} (list : ¬ G.State w) {t : Tree} {i : Nat}
    (states : statedBy t = some i) (is : text i = true) (holds : L.Holds G.Holds w t) (v : W.World) {δ : Nat → Tree}
    (terms : ∀ j q, (W.context w)[j]? = some q → (δ j).sorted W.arity (W.context v) q = true) :
    L.Holds G.Holds v (t.substituteMany δ) :=
  G.upTo_moved fits apart textual ranked _ list states is holds v δ terms
end Ground

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
