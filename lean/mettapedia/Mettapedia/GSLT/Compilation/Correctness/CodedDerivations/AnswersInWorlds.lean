module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WorldsOfLogic

/-!
# What a longer page answers, in the worlds of a logic

The judgments of a logic hold in its worlds as they are derived, and further judgments have a meaning there. A longer
page has inferences for all these judgments. This file shows that whatever it derives from its lines holds.

* `HoldsInWorlds`: a sequent holds if in every world its judgment holds for all terms for which its hypotheses do.
* `holdsInWorlds_closed`: these sequents are closed under a page if its inferences are right in the worlds. An inference
  may ask more than is needed for its conclusion.
* `Widely`: the logic may assume judgments that no list of its worlds has. Where a list may have them too, a judgment of
  the logic holds as it is derived, and a further judgment holds if it does in all later worlds of the logic.
* `Excepting`: the meaning where nothing is said of some judgments.
* `Answering`: what is asked of the inferences and of the lines of a longer page.
* `Answering.holds`: **what the page derives from its lines holds** where nothing is given.
* `Answering.derived`: **so the logic derives it**, if this is what the judgment means.
* `holds_fails`: the condition on lines is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open JudgmentsWithProofs hiding supplied
open CodedWorlds (Kept Stands Valid)

/-! ## Inferences that ask more than is needed -/

/-- **An inference that asks no more than `c`**, for the same conclusion. -/
structure InferenceCode.AsksNoMore (r c : InferenceCode) : Prop where
  parameters : r.parameters = c.parameters
  unknowns : r.unknowns = c.unknowns
  premises : ∀ p ∈ r.premises, p ∈ c.premises
  conclusion : r.conclusion = c.conclusion

theorem InferenceCode.asksNoMore_self (c : InferenceCode) : c.AsksNoMore c := ⟨rfl, rfl, fun _ mem => mem, rfl⟩

/-! ## Judgments of which nothing is said -/

/-- **Nothing is said of the judgments `p`**: they hold everywhere. The others have the meaning `T`. -/
def Excepting {W : CodedWorlds} (p : Nat → Bool) (T : W.World → Tree → Prop) (w : W.World) (t : Tree) : Prop :=
  (statedBy t).any p = true ∨ T w t

section Excepted
variable {W : CodedWorlds} {p : Nat → Bool} {T : W.World → Tree → Prop} {r : InferenceCode}

theorem excepting_iff {t : Tree} {i : Nat} (states : statedBy t = some i) (other : p i = false) (w : W.World) :
    Excepting p T w t ↔ T w t := by
  rw [Excepting, states, Option.any_some, other]
  exact or_iff_right Bool.false_ne_true

theorem excepting_kept (kept : Kept T) : Kept (Excepting p T) := by
  rintro v w δ later t (is | holds)
  · cases states : statedBy t with
    | none => rw [states] at is; exact (Bool.false_ne_true is).elim
    | some i => rw [states] at is; exact .inl (by rw [statedBy_substitute _ states]; exact is)
  · exact .inr (kept later t holds)

/-- An inference for one of these judgments is valid. -/
theorem valid_excepted (concludes : (judgmentOf r.conclusion).any p = true) : Valid (Excepting p T) r := by
  intro w ρ _ _
  obtain ⟨i, states, is⟩ := exists_judgment concludes
  exact .inl (by rw [statedBy_fill ρ 0 states]; exact is)

/-- An inference that asks none of them is as valid as before. -/
theorem valid_excepting (consists : r.consistsOf (fun i => !p i) = true) (valid : Valid T r) :
    Valid (Excepting p T) r := by
  intro w ρ values stands
  refine .inr (valid w ρ values fun q mem v δ later terms sorts hyps => ?_)
  obtain ⟨judges, _⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp consists).2 q mem)
  obtain ⟨i, states, other⟩ := exists_judgment judges
  exact (excepting_iff (statedBy_schemeAt _ _ states) ((Bool.not_eq_true' _).mp other) v).mp
    (stands q mem v δ later terms sorts fun h inside => .inr (hyps h inside))
end Excepted

section Pages
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {m : Semantics} {kinds : LogicKinds} {D : Query (table own (nothing H)) B → Prop} {K : Page cs own (nothing H)}
  {A : HeadCode → Option (List Arity × SortCode)}

/-- The premises of an inference of a page consist of judgments. -/
theorem CodeOf.judged {s : K.Site} {c : InferenceCode} (code : CodeOf N K s c) {p : PremiseCode}
    (mem : p ∈ c.premises) :
    (∃ i, judgmentOf p.judgment = some i) ∧ ∀ h ∈ p.hypotheses, ∃ i, judgmentOf h = some i := by
  obtain ⟨a, _, rfl⟩ := code.exists_premise mem
  refine ⟨⟨_, judgmentOf_code N _ _ (plain a.judgment)⟩, fun h inside => ?_⟩
  obtain ⟨h₀, _, rfl⟩ := List.mem_map.mp inside
  exact ⟨_, judgmentOf_code N _ _ h₀⟩

/-! ## The sequents that hold in the worlds -/

/-- **A sequent holds in the worlds**: in every world its judgment holds for all terms for which its hypotheses do. -/
def HoldsInWorlds (T : LogicWorld N X M m kinds D → Tree → Prop) (q : Query (table own (nothing H)) B) : Prop :=
  ∀ (w : LogicWorld N X M m kinds D) (μ : Local B q.context w.scope),
    (∀ h ∈ q.hypotheses, T w (codeJudgment N X M (moved μ h))) → T w (codeJudgment N X M (moved μ q.conclusion))

/-- **An inference of a page is right in the worlds** if it is valid, or if a valid one asks no more for the same
conclusion. It is right as well if the judgment that it concludes holds anyway. -/
def RightInWorlds (A : HeadCode → Option (List Arity × SortCode)) (T : LogicWorld N X M m kinds D → Tree → Prop)
    (s : K.Site) : Prop :=
  (∃ c r, Nonempty (CodeOf N K s c) ∧ r.AsksNoMore c ∧ r.sorted A = true ∧
    Valid (W := logicWorlds N X M m kinds D) T r) ∨
  ∀ w t, statedBy t = some (N.place (K.conclusion s).head.index) → T w t

/-- **The sequents that hold are closed under a page** whose inferences are right in the worlds. -/
theorem holdsInWorlds_closed [IsEmpty V] {T : LogicWorld N X M m kinds D → Tree → Prop}
    (kept : Kept (W := logicWorlds N X M m kinds D) T) (sites : ∀ s : K.Site, RightInWorlds A T s) :
    K.Closed B (HoldsInWorlds T) := by
  refine ⟨fun mem w μ given => given _ mem, fun s Ω σ θ hs asks _ w μ given => ?_⟩
  rcases sites s with ⟨c, r, ⟨code⟩, less, sorted, valid⟩ | anyway
  swap
  · exact anyway w _ (statedBy_code N X M _)
  have none : c.parameters = 0 := less.parameters ▸ InferenceCode.sorted_parameters sorted
  obtain ⟨ρ, values, conclusion, reads⟩ := code.exists_values (X := X) (M := M) none (push μ θ)
  have made := valid w ρ (less.unknowns ▸ values) fun p mem v δ later terms sorts hyps => ?_
  · rw [less.conclusion, conclusion, answer_push] at made
    exact made
  · obtain ⟨a, there, rfl⟩ := code.exists_premise (less.premises p mem)
    obtain ⟨ε, judges, assumes, moves⟩ :=
      code.exists_reading none reads a (r.sorted_premise sorted mem) later.1 sorts
    have both (j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B
        (a.binders.map (Ty.subst σ) ++ Ω)) :
        T v (codeJudgment N X M (moved (fun s x => bind ε (liftSub μ (a.binders.map (Ty.subst σ)) s x)) j)) ↔
          T v (codeJudgment N X M (moved ε (moved (liftSub μ (a.binders.map (Ty.subst σ))) j))) :=
      iff_of_eq (congrArg (fun j => T v (codeJudgment N X M j)) (moved_moved _ ε j).symm)
    have holds := asks a there v (fun s x => bind ε (liftSub μ (a.binders.map (Ty.subst σ)) s x)) fun h inside => ?_
    · rw [← judges, read_push]
      exact (both _).mp holds
    · refine (both h).mpr ?_
      rcases List.mem_append.mp inside with inside | inside
      · obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp inside
        rw [← read_push, assumes h₀ mem₀]
        exact hyps _ (List.mem_map_of_mem mem₀)
      · obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp inside
        rw [moved_weaken, moves]
        exact kept later _ (given h₀ mem₀)

/-- **What a page derives from lines that hold in all worlds holds in the worlds.** -/
theorem holdsInWorlds_of_derived [IsEmpty V] {T : LogicWorld N X M m kinds D → Tree → Prop}
    (kept : Kept (W := logicWorlds N X M m kinds D) T) (sites : ∀ s : K.Site, RightInWorlds A T s)
    {A' : ClosedJudgment (table own (nothing H)) B → Prop} (lines : ∀ j, A' j → ∀ w, T w (codeJudgment N X M j))
    {q : Query (table own (nothing H)) B} (derived : K.DerivesBy (Lines A') q) : HoldsInWorlds T q := by
  refine derived _ (holdsInWorlds_closed kept sites) ?_
  rintro _ _ @⟨Γ, hs, j, line⟩ - w μ -
  change T w (codeJudgment N X M (moved μ (everywhere Γ j)))
  rw [moved_everywhere, code_everywhere]
  exact lines j line w
end Pages

/-! ## Lists that may have more -/

/-- **By the second kinds a list may have more** than by the first ones. -/
structure LogicKinds.Wider (kinds wide : LogicKinds) : Prop where
  given : ∀ i, kinds.given i = true → wide.given i = true
  declares : ∀ i, wide.declares i = true → kinds.declares i = true

theorem LogicKinds.Wider.assumed {kinds wide : LogicKinds} (more : kinds.Wider wide) {m : Semantics} {t : Tree} :
    kinds.Assumed m t → wide.Assumed m t := fun ⟨i, states, old, given, first⟩ =>
  ⟨i, states, old, more.given i given, fun declares => first (more.declares i declares)⟩

section Wide
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {m : Semantics} {kinds wide : LogicKinds} {D : Query (table own (nothing H)) B → Prop} (more : kinds.Wider wide)

/-- A world of the logic, among those where a list may have more. -/
def LogicWorld.widened (w : LogicWorld N X M m kinds D) : LogicWorld N X M m wide D :=
  ⟨w.scope, w.given.map (fun hs => ⟨hs.1, fun h mem => more.assumed (hs.2.assumed h mem), hs.2.holds⟩) id⟩

theorem LogicWorld.widened_holds (w : LogicWorld N X M m kinds D) (t : Tree) :
    (w.widened more).Holds t ↔ w.Holds t := by
  obtain ⟨_, hs | r⟩ := w
  · exact Iff.rfl
  · exact Iff.rfl

theorem later_widened {v w : LogicWorld N X M m kinds D} {δ : Nat → Tree} :
    (logicWorlds N X M m wide D).Later (v.widened more) (w.widened more) δ ↔
      (logicWorlds N X M m kinds D).Later v w δ :=
  and_congr_right fun _ => forall_congr' fun _ => imp_congr (v.widened_holds more _) (w.widened_holds more _)

/-- **What holds where a list may have more**: a `known` judgment as it is derived, and every other one if it holds in
all later worlds of the logic. -/
def Widely (known : Nat → Bool) (T : LogicWorld N X M m kinds D → Tree → Prop) (w : LogicWorld N X M m wide D)
    (t : Tree) : Prop :=
  ∃ i, statedBy t = some i ∧ (known i = true → w.Holds t) ∧
    (known i = false → ∀ v δ, (logicWorlds N X M m wide D).Later w (v.widened more) δ → T v (t.substituteMany δ))

variable {known : Nat → Bool} {T : LogicWorld N X M m kinds D → Tree → Prop} {w : LogicWorld N X M m wide D} {t : Tree}
  {i : Nat}

theorem widely_known (states : statedBy t = some i) (is : known i = true) : Widely more known T w t ↔ w.Holds t := by
  constructor
  · rintro ⟨j, same, holds, _⟩
    obtain rfl := Option.some.inj (states.symm.trans same)
    exact holds is
  · exact fun holds => ⟨i, states, fun _ => holds, fun no => (Bool.false_ne_true (no.symm.trans is)).elim⟩

theorem widely_other (states : statedBy t = some i) (is : known i = false) : Widely more known T w t ↔
    ∀ v δ, (logicWorlds N X M m wide D).Later w (v.widened more) δ → T v (t.substituteMany δ) := by
  constructor
  · rintro ⟨j, same, _, holds⟩
    obtain rfl := Option.some.inj (states.symm.trans same)
    exact holds is
  · exact fun holds => ⟨i, states, fun yes => (Bool.false_ne_true (is.symm.trans yes)).elim, fun _ => holds⟩

theorem widely_kept : Kept (W := logicWorlds N X M m wide D) (Widely more known T) := by
  rintro v w δ later t ⟨i, states, first, second⟩
  refine ⟨i, statedBy_substitute _ states, fun is => later.2 t (first is), fun is u ε next => ?_⟩
  have holds := second is u _ ((logicWorlds N X M m wide D).after later next)
  rwa [← SignatureIndexedABT.Term.substituteMany_comp] at holds

variable (kept : Kept (W := logicWorlds N X M m kinds D) T)
  (same : ∀ (w : LogicWorld N X M m kinds D) {t i}, statedBy t = some i → known i = true → (T w t ↔ w.Holds t))
include kept same

/-- In the worlds of the logic this is the meaning that the judgments have there. -/
theorem widely_widened (states : statedBy t = some i) (w : LogicWorld N X M m kinds D) :
    Widely more known T (w.widened more) t ↔ T w t := by
  cases is : known i with
  | true => exact (widely_known more states is).trans ((w.widened_holds more t).trans (same w states is).symm)
  | false =>
      rw [widely_other more states is]
      constructor
      · intro all
        have here := all w .idx ((logicWorlds N X M m wide D).here _)
        rwa [SignatureIndexedABT.Term.substituteMany_ids] at here
      · exact fun holds v δ later => kept ((later_widened more).mp later) t holds

omit kept same in
/-- **An inference of the logic stays valid** where a list may have more, if it is valid there for the logic. -/
theorem valid_widely_known {r : InferenceCode} (consists : r.consistsOf known = true)
    (valid : Valid (W := logicWorlds N X M m wide D) LogicWorld.Holds r) :
    Valid (W := logicWorlds N X M m wide D) (Widely more known T) r := by
  intro w ρ values stands
  obtain ⟨concludes, premises⟩ := Bool.and_eq_true_iff.mp consists
  obtain ⟨i, states, is⟩ := exists_judgment concludes
  refine (widely_known more (statedBy_fill ρ 0 states) is).mpr
    (valid w ρ values fun p mem v δ later terms sorts hyps => ?_)
  obtain ⟨judges, assumes⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp premises p mem)
  obtain ⟨j, states', is'⟩ := exists_judgment judges
  refine (widely_known more (statedBy_schemeAt _ _ states') is').mp
    (stands p mem v δ later terms sorts fun h inside => ?_)
  obtain ⟨k, states'', is''⟩ := exists_judgment (List.all_eq_true.mp assumes h inside)
  exact (widely_known more (statedBy_schemeAt _ _ states'') is'').mpr (hyps h inside)

/-- **An inference for a further judgment is valid where a list may have more**, if it is valid in the worlds of the
logic. -/
theorem valid_widely_other {A : HeadCode → Option (List Arity × SortCode)} {r : InferenceCode}
    (sorted : r.sorted A = true)
    (judged : ∀ p ∈ r.premises, (∃ i, judgmentOf p.judgment = some i) ∧ ∀ h ∈ p.hypotheses, ∃ i, judgmentOf h = some i)
    (states : judgmentOf r.conclusion = some i) (is : known i = false)
    (valid : Valid (W := logicWorlds N X M m kinds D) T r) :
    Valid (W := logicWorlds N X M m wide D) (Widely more known T) r := by
  intro w ρ values stands
  refine (widely_other more (statedBy_fill ρ 0 states) is).mpr fun v δ later => ?_
  rw [r.conclusion_moved sorted]
  refine valid v _ (values.moved later) fun p mem u ε next terms sorts hyps => ?_
  obtain ⟨⟨_, judges⟩, assumes⟩ := judged p mem
  rw [movedValues_movedValues] at hyps ⊢
  refine (widely_widened more kept same (statedBy_schemeAt _ _ judges) u).mp (stands p mem (u.widened more) _
    ((logicWorlds N X M m wide D).after later ((later_widened more).mpr next)) terms sorts fun h inside => ?_)
  obtain ⟨_, states⟩ := assumes h inside
  exact (widely_widened more kept same (statedBy_schemeAt _ _ states) u).mpr (hyps h inside)
end Wide

/-! ## What the longer page answers -/

section Answers
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} (N : Numbers H cs own (nothing H))
  {V : Type} (X : Places V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (M : Places B.Names)
  (m : Semantics) (kinds wide : LogicKinds) (D : Query (table own (nothing H)) B → Prop)

/-- **What is asked of a longer page `K` and of its lines `A'`.** The logic derives the sequents `D`, and `T` says what
holds in its worlds. The `known` judgments have their meaning in the logic, also where a list may have more. So an
inference that concludes one of them asks only such judgments. -/
structure Answering (A : HeadCode → Option (List Arity × SortCode)) (known : Nat → Bool)
    (T : LogicWorld N X M m kinds D → Tree → Prop) (K : Page cs own (nothing H))
    (A' : ClosedJudgment (table own (nothing H)) B → Prop) : Prop where
  wider : kinds.Wider wide
  kept : Kept (W := logicWorlds N X M m kinds D) T
  same : ∀ (w : LogicWorld N X M m kinds D) {t i}, statedBy t = some i → known i = true → (T w t ↔ w.Holds t)
  /-- For each inference there is one that asks no more. If it consists of known judgments, it is valid for the logic
  where a list may have more. Otherwise its conclusion is not known, and it is valid in the worlds of the logic. -/
  sites : ∀ s : K.Site, ∃ c r, Nonempty (CodeOf N K s c) ∧ r.AsksNoMore c ∧ r.sorted A = true ∧
    (r.consistsOf known = true ∧ Valid (W := logicWorlds N X M m wide D) LogicWorld.Holds r ∨
      (judgmentOf r.conclusion).any known = false ∧ Valid (W := logicWorlds N X M m kinds D) T r)
  /-- A line with a known judgment holds in the logic, also where a list may have more. -/
  known_lines : ∀ j, A' j → known (N.place j.head.index) = true →
    ∀ w : LogicWorld N X M m wide D, w.Holds (codeJudgment N X M j)
  /-- Every other line holds in the worlds of the logic. -/
  other_lines : ∀ j, A' j → known (N.place j.head.index) = false →
    ∀ w : LogicWorld N X M m kinds D, T w (codeJudgment N X M j)

variable {N X M m kinds wide D} {A : HeadCode → Option (List Arity × SortCode)} {known : Nat → Bool}
  {T : LogicWorld N X M m kinds D → Tree → Prop} {K : Page cs own (nothing H)}
  {A' : ClosedJudgment (table own (nothing H)) B → Prop} (answering : Answering N X M m kinds wide D A known T K A')

section Empty
variable [IsEmpty V]
include answering

/-- **Every sequent that the page derives holds**, also where a list may have more. -/
theorem Answering.sequents {q : Query (table own (nothing H)) B} (answered : K.DerivesBy (Lines A') q) :
    HoldsInWorlds (Widely answering.wider known T) q := by
  refine holdsInWorlds_of_derived (A := A) (widely_kept answering.wider) (fun s => .inl ?_) (fun j line w => ?_)
    answered
  · obtain ⟨c, r, ⟨code⟩, less, sorted, consists | ⟨other, valid⟩⟩ := answering.sites s
    · exact ⟨c, r, ⟨code⟩, less, sorted, valid_widely_known answering.wider consists.1 consists.2⟩
    · have states : judgmentOf r.conclusion = some (N.place (K.conclusion s).head.index) := by
        rw [less.conclusion, ← code.conclusion_eq, judgmentOf_code]
      rw [states, Option.any_some] at other
      exact ⟨c, r, ⟨code⟩, less, sorted, valid_widely_other answering.wider answering.kept answering.same sorted
        (fun p mem => code.judged (less.premises p mem)) states other valid⟩
  · have states := statedBy_code N X M j
    cases is : known (N.place j.head.index) with
    | true => exact (widely_known answering.wider states is).mpr (answering.known_lines j line is w)
    | false =>
        refine (widely_other answering.wider states is).mpr fun v δ _ => ?_
        rw [SignatureIndexedABT.Term.substituteMany_congr_scoped (τ := .idx)
          (fun _ below => (Nat.not_lt_zero _ below).elim) _ (supported_judgment N X M j),
          SignatureIndexedABT.Term.substituteMany_ids]
        exact answering.other_lines j line is v

/-- **What the page answers holds** where nothing is given. -/
theorem Answering.holds {j : ClosedJudgment (table own (nothing H)) B} (answered : K.DerivesBy (Lines A') ⟨[], [], j⟩) :
    T .nothingGiven (codeJudgment N X M j) := by
  have holds := answering.sequents answered (LogicWorld.widened answering.wider .nothingGiven)
    (fun _ (v : Var [] _) => nomatch v) fun _ none => (List.not_mem_nil none).elim
  change Widely answering.wider known T _ (codeJudgment N X M (moved _ j)) at holds
  rw [moved_closed, code_everywhere] at holds
  exact (widely_widened answering.wider answering.kept answering.same (statedBy_code N X M j) _).mp holds

/-- **So the logic derives what the page answers**, if this is what the judgment means. -/
theorem Answering.derived {j : ClosedJudgment (table own (nothing H)) B} (old : m.old (N.place j.head.index) = true)
    (means : T .nothingGiven (codeJudgment N X M j) →
      (LogicWorld.nothingGiven : LogicWorld N X M m kinds D).Holds (codeJudgment N X M j))
    (answered : K.DerivesBy (Lines A') ⟨[], [], j⟩) : D ⟨[], [], j⟩ :=
  derived_of_holds old (means (answering.holds answered))
end Empty

/-- **The condition on lines is needed**: a page answers each of its lines. So if one of them does not hold where
nothing is given, then something is answered that does not hold. -/
theorem holds_fails {j : ClosedJudgment (table own (nothing H)) B} (line : A' j)
    (fails : ¬ T .nothingGiven (codeJudgment N X M j)) :
    ¬ ∀ {j : ClosedJudgment (table own (nothing H)) B}, K.DerivesBy (Lines A') ⟨[], [], j⟩ →
      T .nothingGiven (codeJudgment N X M j) := fun all =>
  fails (all (fun _ _ further => line_holds further line))
end Answers

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
