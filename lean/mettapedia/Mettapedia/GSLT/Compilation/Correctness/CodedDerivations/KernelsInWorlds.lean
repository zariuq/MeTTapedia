module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AnswersInWorlds
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts

/-!
# What a kernel answers, in the worlds of its logic

A kernel is a text `k` that extends the text of a logic by further judgments. It is told some closed judgments of the
logic, and it answers others. Here this is trusted because each inference of the kernel is right in the worlds of the
logic (`Answering`). No inference needs a derivation, and the further judgments need no definition.

* `mem_of_answered`: what a text answers belongs to every set of sequents that is closed under its inferences, if the
  claims and what it is told belong to it.
* `answers_of_part`: a text with fewer inferences answers no more.
* `Answering.closed`, `Answering.line_mem`: the sequents that hold in the worlds are such a set.
* `follows_of_recorded`: what the logic derives among the judgments of the kernel, it derives.
* `Answering.answered`: **what a kernel answers about closed judgments, its logic derives.**

A claim is a statement about terms that is no judgment, such as `t == u`. Nothing is said of claims here, so the
condition is that they hold in all worlds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding supplied
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (DerivesWith EqualityLaw Instances closed_iff_readings readings reconstructed)
open FamilyImports (Embedding)
open GuardedPremises (Query Facts Local)
open HypotheticalJudgments (JudgmentAt)
open ParametricDecode (Declarations)
open ParametricSource (objects)
open SortInstantiation (arities)
open SuppliedJudgments
open CodedWorlds (Kept Valid)

/-! ## Inferences about judgments that have their meaning already -/

/-- **An inference about judgments of the logic is as valid as before** when other judgments get a meaning. -/
theorem Ground.valid_already {W : CodedWorlds} {A : HeadCode → Option (List Arity × SortCode)} {kinds : Kinds}
    {logic : List InferenceCode} (G : Ground W A kinds logic) {L : Layers}
    (apart : ∀ i, kinds.own i = true → L.rank i = 0) {c : InferenceCode} (consists : c.consistsOf kinds.own = true)
    (valid : Valid G.Holds c) : Valid (L.Holds G.Holds) c := by
  obtain ⟨concludes, premises⟩ := Bool.and_eq_true_iff.mp consists
  obtain ⟨i, states, is⟩ := exists_judgment concludes
  exact fun w ρ values stand => (Layers.holds_already (statedBy_fill ρ 0 states) (apart i is)).mpr
    (valid w ρ values fun p there =>
      (G.stands_logic apart (List.all_eq_true.mp premises p there)).mp (stand p there))

/-! ## Sets of sequents that contain the answers of a text -/

section Answers
variable {K : Sorts} {k : Declarations K} {V : Type} [DecidableEq V] {B : Frame (objects k V)}
  {C : GuardedPremises.Interpretation B} {told : Query (table (declared k.judgments) (claims K)) B → Prop}
  {D : Query (table (table (declared k.judgments) (claims K)) (nothing K)) B → Prop}

set_option smartUnfolding false in
/-- **What a text answers belongs to every set of sequents** that is closed under its inferences, if the claims and
what the text is told belong to it. -/
theorem mem_of_answered (closed : (pageOf k).proving.Closed B D)
    (claimed : ∀ {Γ : List (Ty K V)} (hs : Facts (table (table (declared k.judgments) (claims K)) (nothing K)) B Γ)
      (j : JudgmentAt (arities (CollectionSplices.extend (.ofList k.constructors)) (claims K) V) B Γ),
      D ⟨Γ, hs, plain (tested j)⟩)
    (known : (Told told).Holds fun q => D (allProved q)) {q : Query (table (declared k.judgments) (claims K)) B}
    (answered : Answers k C told q) : D (allProved q) := by
  refine derivesWith_split_of (inferences k) C ((answers_iff q).mp answered) (fun q => D (allProved q))
    (((pageOf k).closed_logic B C _).mpr (((pageOf k).closed_proving D).mp closed))
    ((Instances.holds_sup _ _ _).mpr ⟨?_, known⟩)
  rintro _ _ @⟨Γ, hs, ps, j, law⟩ -
  exact claimed _ j

set_option smartUnfolding false in
/-- **A text with fewer inferences answers no more.** The inferences at some places of a text answer nothing that the
whole text does not answer. -/
theorem answers_of_part (accepted : (readings k).isOk = true) {places : List Nat}
    (inside : ∀ i ∈ places, i < k.rules.length) {q : Query (table (declared k.judgments) (claims K)) B}
    (answered : Answers (withRules k (part k.rules places)) C told q) : Answers k C told q := by
  intro D closed further
  obtain ⟨assumed, holds⟩ := (closed_iff_readings (readings_found accepted) B C D).mp closed
  refine answered D ((closed_iff_readings (readings_part accepted inside) B C D).mpr ⟨assumed, fun r mem => ?_⟩) further
  obtain ⟨r, there, rfl⟩ := List.mem_map.mp mem
  exact holds r (mem_of_part there)
end Answers

/-! ## The sequents that hold in the worlds -/

section Worlds
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} [IsEmpty V] {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {M : Places B.Names} {m : Semantics} {kinds wide : LogicKinds} {D : Query (table own (nothing H)) B → Prop}
  {A : HeadCode → Option (List Arity × SortCode)} {known : Nat → Bool}
  {T : LogicWorld N X M m kinds D → Tree → Prop} {K : Page cs own (nothing H)}
  {A' : ClosedJudgment (table own (nothing H)) B → Prop} (answering : Answering N X M m kinds wide D A known T K A')

include answering

/-- **The sequents that hold in the worlds are closed under the inferences of the page.** -/
theorem Answering.closed : K.Closed B (HoldsInWorlds (Widely answering.wider known T)) := by
  refine holdsInWorlds_closed (A := A) (widely_kept answering.wider) fun s => .inl ?_
  obtain ⟨c, r, ⟨code⟩, less, sorted, consists | ⟨other, valid⟩⟩ := answering.sites s
  · exact ⟨c, r, ⟨code⟩, less, sorted, valid_widely_known answering.wider consists.1 consists.2⟩
  · have states : judgmentOf r.conclusion = some (N.place (K.conclusion s).head.index) := by
      rw [less.conclusion, ← code.conclusion_eq, judgmentOf_code]
    rw [states, Option.any_some] at other
    exact ⟨c, r, ⟨code⟩, less, sorted, valid_widely_other answering.wider answering.kept answering.same sorted
      (fun p mem => code.judged (less.premises p mem)) states other valid⟩

omit [IsEmpty V] in
/-- **They contain every line.** -/
theorem Answering.line_mem {j : ClosedJudgment (table own (nothing H)) B} (line : A' j) {Γ : List (Ty H V)}
    (hs : Facts (table own (nothing H)) B Γ) :
    HoldsInWorlds (Widely answering.wider known T) ⟨Γ, hs, everywhere Γ j⟩ := by
  intro w μ _
  change Widely answering.wider known T w (codeJudgment N X M (moved μ (everywhere Γ j)))
  rw [moved_everywhere, code_everywhere]
  have states := statedBy_code N X M j
  cases is : known (N.place j.head.index) with
  | true => exact (widely_known answering.wider states is).mpr (answering.known_lines j line is w)
  | false =>
      refine (widely_other answering.wider states is).mpr fun v δ _ => ?_
      rw [SignatureIndexedABT.Term.substituteMany_congr_scoped (τ := .idx)
        (fun _ small => (Nat.not_lt_zero _ small).elim) _ (supported_judgment N X M j),
        SignatureIndexedABT.Term.substituteMany_ids]
      exact answering.other_lines j line is v

omit [IsEmpty V] in
/-- A judgment that is not known belongs to them if it holds in all worlds. -/
theorem Answering.mem_of_everywhere {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ}
    (is : known (N.place j.head.index) = false)
    (holds : ∀ w t, statedBy t = some (N.place j.head.index) → T w t) :
    HoldsInWorlds (Widely answering.wider known T) ⟨Γ, hs, j⟩ := by
  intro w μ _
  have states : statedBy (codeJudgment N X M (moved μ j)) = some (N.place j.head.index) := statedBy_code N X M _
  exact (widely_other answering.wider states is).mpr fun v δ _ => holds v _ (statedBy_substitute _ states)

omit [IsEmpty V] in
/-- What a closed judgment means where nothing is given. -/
theorem Answering.holds_of_mem {j : ClosedJudgment (table own (nothing H)) B}
    (mem : HoldsInWorlds (Widely answering.wider known T) ⟨[], [], j⟩) : T .nothingGiven (codeJudgment N X M j) := by
  have holds := mem (LogicWorld.widened answering.wider .nothingGiven)
    (fun _ (v : Var [] _) => nomatch v) fun _ none => (List.not_mem_nil none).elim
  change Widely answering.wider known T _ (codeJudgment N X M (moved _ j)) at holds
  rw [moved_closed, code_everywhere] at holds
  exact (widely_widened answering.wider answering.kept answering.same (statedBy_code N X M j) _).mp holds
end Worlds

/-! ## A kernel and its logic -/

section Kernel
variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} (E : Embedding h d k) {V : Type}
  {B₀ : Frame (objects d V)}

/-- A closed judgment of the logic among the judgments of the kernel. -/
abbrev onKernel (j : ClosedJudgment (table (declared d.judgments) (claims H)) B₀) :
    ClosedJudgment (table (declared k.judgments) (claims K)) (movedFrame E.withSplices B₀) :=
  (E.declared.withTests (claims K)).judgment (inKernel E j)

/-- The lines of the logic, on the page on which everything is proved. -/
abbrev recordedLines (A₀ : ClosedJudgment (table (declared d.judgments) (claims H)) B₀ → Prop) :
    ClosedJudgment (table (table (declared k.judgments) (claims K)) (nothing K)) (movedFrame E.withSplices B₀) → Prop :=
  fun j => ∃ i, A₀ i ∧ plain (onKernel E i) = j

variable {E} [DecidableEq V] {A₀ : ClosedJudgment (table (declared d.judgments) (claims H)) B₀ → Prop}

/-- A text without definitions. -/
theorem introduces_nothing (F : FormerPlaces K) (E : Embedding h d k) :
    Introducing F E [] (defs := []) [] where
  read := rfl
  old_levels _ := rfl
  no_more := Nat.zero_le _
  all_settled _ none := (List.not_mem_nil none).elim
  all_stratified _ none := (List.not_mem_nil none).elim
  all_apart := rfl

set_option smartUnfolding false in
/-- **What the logic derives among the judgments of the kernel, it derives.** -/
theorem derived_of_recorded (F : FormerPlaces K) (fit : fits d = true) (r : Retraction h V)
    (given : Replacements E.withSplices r B₀) (C₀ : GuardedPremises.Interpretation B₀)
    {q : Query (table (declared d.judgments) (claims H)) B₀}
    (derived : (E.recorded k).DerivesBy (Lines (recordedLines E A₀)) (allProved (kernelSequent E q))) :
    DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A₀) q := by
  refine ((introduces_nothing F E).follows_iff_derived fit r given C₀ q).mp fun D hold => ?_
  refine (recorded_allProved _).mp (derived _ (closed_recorded_logic (E := E) hold) ?_)
  have lines := ((Instances.holds_sup _ _ _).mp hold.further).2
  rintro _ _ @⟨Γ, hs, _, i, line, rfl⟩ -
  exact lines _ _ (.line _ ⟨_, ⟨i, line, rfl⟩, rfl⟩) fun _ none => (List.not_mem_nil none).elim

variable [IsEmpty V] {F : FormerPlaces K} {X : Places V} {M : Places (movedFrame E.withSplices B₀).Names}
  {m : Semantics} {kinds wide : LogicKinds} {A : HeadCode → Option (List Arity × SortCode)} {known : Nat → Bool}
  {T : LogicWorld (provedNumbers F k.constructors k.judgments) X M m kinds
    ((E.recorded k).DerivesBy (Lines (recordedLines E A₀))) → Tree → Prop}
  {rules : List (Scheme K ParametricDecode.Rule)}

set_option smartUnfolding false in
/-- **What a kernel answers about closed judgments, its logic derives.** `A₀` are the closed judgments of the logic that
the kernel is told. Its inferences `rules` are right in the worlds of the logic, claims hold there, and the judgment
`j` means that it is derived. If the kernel answers `j`, then the logic derives `j` from `A₀`. -/
theorem Answering.answered
    (answering : Answering (provedNumbers F k.constructors k.judgments) X M m kinds wide
      ((E.recorded k).DerivesBy (Lines (recordedLines E A₀))) A known T (pageOf (withRules k rules)).proving
      (recordedLines E A₀))
    (claimed : ∀ c, known ((provedNumbers F k.constructors k.judgments).judgment (.inr c)) = false ∧
      ∀ w t, statedBy t = some ((provedNumbers F k.constructors k.judgments).judgment (.inr c)) → T w t)
    (fit : fits d = true) (r : Retraction h V) (given : Replacements E.withSplices r B₀)
    {C : GuardedPremises.Interpretation (movedFrame E.withSplices B₀)} (C₀ : GuardedPremises.Interpretation B₀)
    {j : ClosedJudgment (table (declared d.judgments) (claims H)) B₀}
    (old : m.old (numberOf F (onKernel E j)) = true)
    (means : T .nothingGiven (codeJudgment (provedNumbers F k.constructors k.judgments) X M (plain (onKernel E j))) →
      (LogicWorld.nothingGiven : LogicWorld (provedNumbers F k.constructors k.judgments) X M m kinds
        ((E.recorded k).DerivesBy (Lines (recordedLines E A₀)))).Holds
          (codeJudgment (provedNumbers F k.constructors k.judgments) X M (plain (onKernel E j))))
    (answered : Answers (withRules k rules) C (closedSequents fun i => ∃ j, A₀ j ∧ onKernel E j = i)
      ⟨[], [], onKernel E j⟩) :
    DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A₀) ⟨[], [], j⟩ := by
  refine derived_of_recorded F fit r given C₀ (q := ⟨[], [], j⟩) ?_
  refine derived_of_holds old (means (answering.holds_of_mem ?_))
  refine mem_of_answered (k := withRules k rules) (q := ⟨[], [], onKernel E j⟩) answering.closed (fun hs c => ?_) ?_
    answered
  · exact answering.mem_of_everywhere (claimed _).1 (claimed _).2
  · rintro _ _ @⟨_, ⟨_, ⟨i, line, rfl⟩, rfl⟩, Δ, δ, hs⟩ -
    have same : plain (tests := nothing K) (moved δ (onKernel E i)) = everywhere Δ (plain (onKernel E i)) :=
      moved_closed δ (plain (tests := nothing K) (onKernel E i))
    exact cast (congrArg (fun j => HoldsInWorlds _ ⟨Δ, hs.map plain, j⟩) same.symm)
      (answering.line_mem ⟨i, line, rfl⟩ (hs.map plain))
end Kernel

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
