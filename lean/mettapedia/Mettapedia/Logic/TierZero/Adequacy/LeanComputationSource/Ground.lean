module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AnswersInWorlds
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AnswersInWorlds
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Logic
import all Init.Data.Repr

/-!
# Where the judgments of Lean's logic hold

`WorldsOfLogic` says what is asked of a logic, so that its judgments have a ground: worlds in which they hold as they
are derived. Here this is shown for Lean's logic, by tests of its inferences in numbers.

* `leanKinds`: which judgments belong to the logic, which of them a list may have, and which hold only by inferences.
  With `wideKinds` a list may have whatever an inference of the logic assumes.
* `tested_of_parts`: inferences that pass the tests are valid in the worlds.
* `ground_holds`: **the judgments of Lean's logic have a ground**, for all lines that are allowed.
* `groundAndMore_valid`: all inferences of the logic are valid where a list may have more.
* `logic_sites`: so each of them has its place in a longer page (`Answering`).
* `lookup_line_fails` and `numerals_line_fails`: two lines that are not allowed, and the field that fails for them.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open CodedDerivations
open ParametricSource (objects)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The kinds of judgments -/

/-- **The kinds of judgments for Lean's logic.** To it belong the first judgments of the text and the claims. A list may
have what its inferences assume, without the issued declarations and the motives of a recursor. -/
def leanKinds : LogicKinds where
  logic i := Nat.blt i (evaluated% logicText.judgments.length) || Nat.ble firstClaim i
  given i := (evaluated% (["eq", "lookup", "level", "vlookup", "among", "new", "method"].map
    judgmentNames.idxOf) : List Nat).any (Nat.beq i)
  settled i := Nat.beq i (evaluated% (judgmentNames.idxOf "numerals"))
  declares i := Nat.beq i (evaluated% (judgmentNames.idxOf "lookup"))

/-- The kinds by which a list may have whatever an inference of the logic assumes. Nothing more is said of what holds
there. -/
def wideKinds : LogicKinds where
  logic := leanKinds.logic
  given i := leanKinds.given i ||
    (evaluated% (["issued", "motive"].map judgmentNames.idxOf) : List Nat).any (Nat.beq i)
  settled _ := false
  declares _ := false

theorem leanKinds_wider : leanKinds.Wider wideKinds :=
  ⟨fun _ is => Bool.or_eq_true_iff.mpr (.inl is), fun _ no => (Bool.false_ne_true no).elim⟩

/-- **The judgments that are asked where the motive of a recursor is assumed.** -/
def belowMotives (i : Nat) : Bool := (evaluated% (["new", "motive", "method", "at", "recursive", "every", "minor",
  "rule", "extensional", "recursion", "methods"].map judgmentNames.idxOf) : List Nat).any (Nat.beq i)

/-- The judgment about articles. -/
def aboutArticles (i : Nat) : Bool := Nat.beq i (evaluated% (judgmentNames.idxOf "checked"))

/-- Whether a list may have all hypotheses of an inference of the logic. -/
def passes (k : LogicKinds) (c : InferenceCode) : Bool := c.premises.all fun p => levelSemantics.isOld p.judgment &&
  p.hypotheses.all ((k.kinds levelSemantics formers.arities).assumable p.binders)

/-! ## The inferences in numbers -/

/-- **The inferences that hold in all worlds** are those of the logic whose hypotheses a list may have, those about the
values of levels, and two facts about levels. -/
theorem ground_eq : ground = (codes.take firstOwn).filter (passes leanKinds) ++ part codes levelPlaces := by
  kernel_reflexivity

/-- All inferences of the logic, those about the values of levels, and the two facts. -/
def groundAndMore : List InferenceCode := evaluated% (codes.take firstOwn ++ part codes levelPlaces)

/-- What is asked of each inference: it consists of judgments, and it keeps the values of levels. -/
def keepsLevels (c : InferenceCode) : Bool := c.sorted (arityIn table judgmentArities) &&
  ((judgmentOf c.conclusion).isSome && (levelSemantics.isUsual c.conclusion || decide (c ∈ aboutLevelsAlone)))

/-- What the logic concludes: judgments that belong to it. The inferences for a judgment that holds only by them are
such that a list may have their hypotheses. -/
def concludesOwn (k : LogicKinds) (c : InferenceCode) : Bool := (judgmentOf c.conclusion).any fun i =>
  k.logic i && (!k.declares i && (!k.settled i || (passes k c && levelSemantics.unfoldable c)))

theorem groundAndMore_keeps : groundAndMore.all keepsLevels = true := by kernel_reflexivity

theorem levels_old : (part codes levelPlaces).all (fun c => !levelSemantics.isOld c.conclusion ||
    decide (c = evaluated% (codeOf "FactEqual"))) = true := by kernel_reflexivity

theorem claims_kinds : (List.range 4).all (fun c => leanKinds.logic (firstClaim + c) &&
    (!leanKinds.declares (firstClaim + c) && !leanKinds.settled (firstClaim + c))) = true := by kernel_reflexivity

theorem equations_among : ∀ r ∈ equations, r ∈ codes.take firstOwn := by
  have all : equations.all (fun r => decide (r ∈ codes.take firstOwn)) = true := by kernel_reflexivity
  exact fun r mem => of_decide_eq_true (List.all_eq_true.mp all r mem)

/-! ## The page of the logic -/

/-- The judgments of the text and the claims. -/
abbrev TextJudgments : Schemes K Relation := JudgmentsWithProofs.table (declared text.judgments) (claims K)

/-- The numbers of the text. -/
abbrev inNumbers : Numbers K (.ofList text.constructors) TextJudgments (nothing K) :=
  provedNumbers formers text.constructors text.judgments

/-- The operations of the text, without inferences. -/
def operationsAlone : DefinitionCode := tableOf inNumbers [] []

set_option smartUnfolding false in
/-- An inference of the logic in numbers is one of its page. -/
theorem exists_site {c : InferenceCode} (mem : c ∈ codes.take firstOwn) :
    ∃ s, Nonempty (CodeOf inNumbers (logic.recorded text) s c) := by
  rw [← logic_coded.2] at mem
  obtain ⟨r, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨s, rfl⟩ := (reading_mem (readings_found logic_coded.1) r).mp inside
  exact ⟨.inl s, ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, rfl⟩⟩

set_option smartUnfolding false in
/-- **Inferences that pass the tests** are those that a ground asks for. The kinds `k` say what a list may have. -/
theorem tested_of_parts {k : LogicKinds} {rules : List InferenceCode}
    (same : rules = (codes.take firstOwn).filter (passes k) ++ part codes levelPlaces)
    (keeps : rules.all keepsLevels = true) (concludes : (codes.take firstOwn).all (concludesOwn k) = true)
    (claims : (List.range 4).all (fun c => k.logic (firstClaim + c) &&
      (!k.declares (firstClaim + c) && !k.settled (firstClaim + c))) = true) :
    levelSemantics.Grounds inNumbers k (logic.recorded text) operationsAlone (codes.take firstOwn)
      (arityIn table judgmentArities) rules where
  sorted c mem := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp keeps c mem)).1
  concludes c mem := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp keeps c mem)).2).1
  keeps c mem := (Bool.or_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp keeps c mem)).2).2).elim
      levelSemantics.keeps_of_usual fun there => keeps_aboutLevels c (of_decide_eq_true there)
  derived c mem old := by
    rw [same] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨there, good⟩ := List.mem_filter.mp mem
      obtain ⟨s, code⟩ := exists_site there
      refine .inl ⟨s, code, fun p inside => ?_⟩
      obtain ⟨old, all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good p inside)
      exact ⟨old, List.all_eq_true.mp all⟩
    · have is := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp levels_old c mem)).resolve_left
        (by rw [old]; exact Bool.false_ne_true)
      rw [of_decide_eq_true is]
      exact .inr (derives_equal (by kernel_reflexivity) equations_among)
  sites s _ := by
    match s with
    | .inl s =>
      have mem : codeLogic formers logic s.reading ∈ codes.take firstOwn := logic_coded.2 ▸
        List.mem_map_of_mem ((reading_mem (readings_found logic_coded.1) s.reading).mpr ⟨s, rfl⟩)
      have code : CodeOf inNumbers (logic.recorded text) (.inl s) (codeLogic formers logic s.reading) :=
        ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, rfl⟩
      have all := List.all_eq_true.mp concludes _ mem
      rw [concludesOwn, ← code.conclusion_eq, judgmentOf_code, Option.any_some] at all
      obtain ⟨isLogic, all⟩ := Bool.and_eq_true_iff.mp all
      obtain ⟨plain, all⟩ := Bool.and_eq_true_iff.mp all
      refine ⟨isLogic, (Bool.not_eq_true' _).mp plain, fun settled => ?_⟩
      obtain ⟨good, unfolds⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp all).resolve_left
        (by rw [settled]; exact Bool.false_ne_true))
      exact ⟨_, same ▸ List.mem_append_left _ (List.mem_filter.mpr ⟨mem, good⟩), ⟨code⟩, unfolds⟩
    | .inr x =>
      have small (c : Judgments.Claim) : claimNumber c < 4 := by
        rcases c with (⟨_ | _⟩ | _ | _) <;> decide
      have all := List.all_eq_true.mp claims _
        (List.mem_range.mpr (small ((equationsOf text).conclusion x).head.index))
      rw [← firstClaim_eq] at all
      obtain ⟨isLogic, all⟩ := Bool.and_eq_true_iff.mp all
      obtain ⟨plain, open_⟩ := Bool.and_eq_true_iff.mp all
      exact ⟨isLogic, (Bool.not_eq_true' _).mp plain, fun settled =>
        absurd (settled.symm.trans ((Bool.not_eq_true' _).mp open_)) (by decide)⟩

theorem ground_tested : levelSemantics.Grounds inNumbers leanKinds (logic.recorded text) operationsAlone
    (codes.take firstOwn) (arityIn table judgmentArities) ground :=
  tested_of_parts ground_eq (by kernel_reflexivity) (by kernel_reflexivity) claims_kinds

theorem groundAndMore_tested : levelSemantics.Grounds inNumbers wideKinds (logic.recorded text) operationsAlone
    (codes.take firstOwn) (arityIn table judgmentArities) groundAndMore :=
  tested_of_parts (by kernel_reflexivity) groundAndMore_keeps (by kernel_reflexivity) (by kernel_reflexivity)

/-! ## The ground -/

/-- There are no sort parameters. -/
abbrev noParameters : Places Empty := ⟨⟨[], nofun, nofun⟩, nofun⟩

theorem operationsAlone_coded : Coded inNumbers ((logic.recorded text).withInferences (logic.recorded text)) newOnes
    operationsAlone :=
  coded_tableOf (P := logic.recorded text) (Q := logic.recorded text) (old := []) (new := [])
    (fun _ none => (List.not_mem_nil none).elim) fun _ none => (List.not_mem_nil none).elim

theorem arities_right {B : Frame (objects text Empty)} (M : Places B.Names) : ∀ h x,
    arityIn table judgmentArities h = some x → treeArity inNumbers noParameters M h = some x := by
  have plain : text.judgments.all (·.names.isEmpty) = true := by kernel_reflexivity
  have written : judgmentArities = text.judgments.map fun s => s.body.form.fields.map fun p =>
      codeField inNumbers (Listed.parameters s.names).number p.arity := by kernel_reflexivity
  have same : arityIn table judgmentArities = arityIn operationsAlone judgmentArities := by
    have formers : table.formers = operationsAlone.formers := by kernel_reflexivity
    have operations : table.operations = operationsAlone.operations := by kernel_reflexivity
    funext h
    cases h <;> simp only [arityIn, arityOf, formers, operations]
  rw [same]
  refine treeArity_of_table operationsAlone_coded fun i as found => ?_
  rw [written, List.getElem?_map] at found
  obtain ⟨s, there, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp there
  exact exists_occurrence inNumbers noParameters (own := TextJudgments) (.inl ⟨i, inside⟩)
    (List.isEmpty_iff.mp (List.all_eq_true.mp plain _ (List.getElem_mem inside)))

variable {B : Frame (objects text Empty)} (M : Places B.Names)
  {A : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B → Prop}

/-- The worlds of Lean's logic with the lines `A`. -/
noncomputable abbrev leanWorlds (A : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B → Prop) :
    CodedWorlds :=
  logicWorlds inNumbers noParameters M levelSemantics leanKinds ((logic.recorded text).DerivesBy (Lines A))

theorem logic_inside : ∀ r ∈ codes.take firstOwn, InPage inNumbers (logic.recorded text) r :=
  logic_coded.2 ▸ inPage_logic formers logic (equationsOf text) (readings_found logic_coded.1)

/-- **The judgments of Lean's logic have a ground.** They hold in the worlds as they are derived from the lines `A`. No
line may state `numerals`, which holds only by its inferences, and none may state `lookup`, which declares a
variable. -/
def ground_holds (lines : ∀ j, A j → leanKinds.Admits levelSemantics (inNumbers.place j.head.index)) :
    Ground (leanWorlds M A) (arityIn table judgmentArities) (leanKinds.kinds levelSemantics formers.arities) ground :=
  levelSemantics.ground (arities_right M) operationsAlone_coded logic_inside ground_tested lines

/-- The worlds of Lean's logic where a list may have more. -/
noncomputable abbrev wideWorlds (A : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B → Prop) :
    CodedWorlds :=
  logicWorlds inNumbers noParameters M levelSemantics wideKinds ((logic.recorded text).DerivesBy (Lines A))

/-- **All inferences of the logic are valid where a list may have more**, whatever the lines are. -/
theorem groundAndMore_valid :
    ∀ c ∈ groundAndMore, CodedWorlds.Valid (W := wideWorlds M A) LogicWorld.Holds c :=
  ground_valid (arities_right M) operationsAlone_coded logic_inside groundAndMore_tested

/-! ## The inferences of the logic in a longer page -/

/-- Whether an inference consists of judgments that are asked below a motive. If not, it concludes none of them, and it
is one of `ground`, or it concludes the judgment about articles, which no other inference asks. -/
def placed (c : InferenceCode) : Bool := c.consistsOf belowMotives || (!(judgmentOf c.conclusion).any belowMotives &&
  ((judgmentOf c.conclusion).any aboutArticles || (c.consistsOf (fun i => !aboutArticles i) && passes leanKinds c)))

theorem logic_placed : (codes.take firstOwn).all placed = true := by kernel_reflexivity

theorem groundAndMore_eq : groundAndMore = codes.take firstOwn ++ part codes levelPlaces := by kernel_reflexivity

/-- **What a longer page needs to know of the inferences of the logic.** Those that conclude a judgment asked below a
motive ask only such judgments, and they are valid where a list may have more. The others are valid in the worlds of the
logic, if nothing is said of articles, and if the inferences `ground` are valid. -/
theorem logic_sites {T : (leanWorlds M A).World → Tree → Prop} (valid : ∀ c ∈ ground, CodedWorlds.Valid T c) :
    ∀ c ∈ codes.take firstOwn,
      c.consistsOf belowMotives = true ∧ CodedWorlds.Valid (W := wideWorlds M A) LogicWorld.Holds c ∨
      (judgmentOf c.conclusion).any belowMotives = false ∧ CodedWorlds.Valid (Excepting aboutArticles T) c := by
  intro c mem
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp logic_placed c mem) with inside | other
  · exact .inl ⟨inside, groundAndMore_valid M c (groundAndMore_eq ▸ List.mem_append_left _ mem)⟩
  · obtain ⟨none, about⟩ := Bool.and_eq_true_iff.mp other
    refine .inr ⟨(Bool.not_eq_true' _).mp none, ?_⟩
    rcases Bool.or_eq_true_iff.mp about with about | good
    · exact valid_excepted about
    · obtain ⟨consists, good⟩ := Bool.and_eq_true_iff.mp good
      exact valid_excepting consists
        (valid c (ground_eq ▸ List.mem_append_left _ (List.mem_filter.mpr ⟨mem, good⟩)))

/-! ## Lines that are not allowed -/

/-- The operation with this name. -/
def operationNamed (label : String) : HeadCode := .operation ((text.constructors.map (·.body.label)).idxOf label) []

/-- `Prop`, as a tree. -/
def propTree : Tree := evaluated% (.node (operationNamed "lean:sort")
  (.cons 0 (.node (operationNamed "lean:zero") .nil) .nil))

/-- The line `Prop ∈ Prop`. -/
def lookupLine : Tree := evaluated% (.node (.judgment (judgmentNames.idxOf "lookup") [])
  (.cons 0 propTree (.cons 0 propTree .nil)))

/-- The line that says that the numbers are the elements of `Prop`, with `Prop` as zero and as successor. -/
def numeralsLine : Tree := evaluated% (.node (.judgment (judgmentNames.idxOf "numerals") [])
  (.cons 0 (.node (operationNamed "Declared") (.cons 0 (.node (operationNamed "lean:anonymous") .nil) .nil))
    (.cons 0 propTree (.cons 0 propTree (.cons 0 propTree .nil)))))

/-- A tree with the fields of a judgment of the text is a judgment. -/
theorem exists_line {t : Tree} (sorted : t.sorted (arityIn table judgmentArities) [] stated = true) :
    ∃ j : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B,
      codeJudgment inNumbers noParameters M j = t :=
  exists_judgment_of_sorted inNumbers noParameters M (Γ := [])
    (SignatureIndexedABT.Term.sorted_mono (arities_right M) sorted)

/-- **With the line `Prop ∈ Prop` the first term of a declaration need not be a variable.** -/
theorem lookup_line_fails : ∃ j : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B,
    codeJudgment inNumbers noParameters M j = lookupLine ∧ ¬ ∀ {i sorts n t rest}, leanKinds.declares i = true →
      (LogicWorld.nothingGiven : (leanWorlds M (· = j)).World).Holds (.node (.judgment i sorts) (.cons n t rest)) →
        ∃ x, t = .idx x := by
  obtain ⟨j, same⟩ := exists_line M (t := lookupLine) (by kernel_reflexivity)
  have states := (statedBy_code inNumbers noParameters M j).symm.trans (congrArg statedBy same)
  exact ⟨j, same, declared_fails (A' := (· = j)) rfl (by rw [Option.some.inj states]; kernel_reflexivity)
    (by kernel_reflexivity) same⟩

/-- **With the line about numbers something holds of them that is no instance of the inference for it.** -/
theorem numerals_line_fails : ∃ j : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B,
    codeJudgment inNumbers noParameters M j = numeralsLine ∧ ¬ ∀ {t i}, statedBy t = some i →
      leanKinds.settled i = true → (LogicWorld.nothingGiven : (leanWorlds M (· = j)).World).Holds t →
        ∃ c ∈ ground, ∃ ρ : Nat → Tree, SignatureIndexedABT.Scheme.fill id ρ 0 c.conclusion = t := by
  obtain ⟨j, same⟩ := exists_line M (t := numeralsLine) (by kernel_reflexivity)
  have states := (statedBy_code inNumbers noParameters M j).symm.trans (congrArg statedBy same)
  refine ⟨j, same, inverted_fails (A' := (· = j)) rfl (by rw [Option.some.inj states]; kernel_reflexivity)
    (by rw [Option.some.inj states]; kernel_reflexivity) fun c mem ρ equal => ?_⟩
  have only : ground.all (fun c => (judgmentOf c.conclusion).any (fun i => !leanKinds.settled i) ||
      decide (c = evaluated% (codeOf "Numerals"))) = true := by kernel_reflexivity
  rw [same] at equal
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp only c mem) with other | is
  · obtain ⟨i, concludes, other⟩ := exists_judgment other
    have here := (statedBy_fill ρ 0 concludes).symm.trans (congrArg statedBy equal)
    rw [Option.some.inj here] at other
    exact absurd other (by decide)
  · rw [of_decide_eq_true is] at equal
    have second := congrArg (fun t : Tree => match t with
      | .node _ (.cons _ _ (.cons _ (.node h _) _)) => some h
      | _ => none) equal
    cases second

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
