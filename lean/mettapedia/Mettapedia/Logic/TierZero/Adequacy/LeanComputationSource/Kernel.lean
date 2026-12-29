module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.KernelsInWorlds
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OneThing
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OneThing
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Page
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Proofs.Computation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Proofs.Facts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Proofs.Programs
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Proofs.Runs
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Proofs.Typing
import all Init.Data.Repr

/-!
# Every inference of the witnessed kernel page is right

The text of `LeanComputationSource.Text` extends Lean's logic by a kernel. Its two lower-bound rules carry the
arithmetic witnesses specified by `BoundEvidence.supply`. The argument below concerns that text.

* `everyPlace`, `counted`: each inference of the text stands in one of six lists, and in no two of them. The lists have
  the inferences of the logic, those about the values of universe levels, two facts about names, the inferences that say
  what the further judgments mean, the facts about these, and the inferences of the kernel.
* `unclaimed`: the judgments that only guide the kernel. Nothing is claimed about them.
* `rules_valid`: **the inferences in `rules` hold in the worlds of the logic.** Those of the logic hold because it
  derives what they conclude. Those about levels hold by the values of levels, and the two facts about names by an
  induction over the derivations of the logic. The meanings hold by definition. The others have proofs that Lean's
  kernel has checked. Three inferences of the logic are not in `rules`: they assume a declaration or the motive of a
  recursor, and what they derive is derived in the logic.
* `answering`: so whatever the text answers, holds in these worlds (`Answering`). Nothing is said of articles and of
  claims.

The lines from which the text answers have to be of one kind: `issued(c, S)`, at most one for each name `c`
(`DeclaresOnce`).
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
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill schemeArity)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied stated
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open CodedDerivations
open CodedWorlds (Kept)
open ParametricSource (objects)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Every inference has its place -/

/-- Two increasing lists of numbers as one. The first number bounds the steps. -/
def merged : Nat → List Nat → List Nat → List Nat
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | n + 1, x :: xs, y :: ys => bif Nat.ble x y then x :: merged n xs (y :: ys) else y :: merged n (x :: xs) ys

theorem merged_perm : ∀ (n : Nat) (xs ys : List Nat), (merged n xs ys).Perm (xs ++ ys)
  | 0, [], _ | _ + 1, [], _ => .refl _
  | 0, x :: xs, [] | _ + 1, x :: xs, [] => .of_eq (List.append_nil (x :: xs)).symm
  | 0, _ :: _, _ :: _ => .refl _
  | n + 1, x :: xs, y :: ys => by
      rw [merged]
      cases Nat.ble x y with
      | true => exact (merged_perm n xs (y :: ys)).cons x
      | false => exact ((merged_perm n (x :: xs) ys).cons y).trans List.perm_middle.symm

/-- The places of the two facts about names. -/
def namePlaces : List Nat := evaluated% (["FactSame", "FactName"].map names.idxOf)

/-- The places of all inferences that are not of the logic, in the order of `rules`. -/
def furtherPlaces : List Nat :=
  evaluated% (levelPlaces ++ (namePlaces ++ (meaningPlaces ++ (factPlaces ++ clausePlaces))))

theorem furtherPlaces_eq : furtherPlaces =
    levelPlaces ++ (namePlaces ++ (meaningPlaces ++ (factPlaces ++ clausePlaces))) := by kernel_reflexivity

/-- **Every inference of the text stands in exactly one of the six lists.** -/
theorem everyPlace : (List.range firstOwn ++
    (levelPlaces ++ (namePlaces ++ (meaningPlaces ++ (factPlaces ++ clausePlaces))))).Perm
      (List.range text.rules.length) := by
  have same : List.range firstOwn ++ merged 2000 levelPlaces (merged 2000 namePlaces (merged 2000 meaningPlaces
      (merged 2000 factPlaces clausePlaces))) = List.range text.rules.length := by kernel_reflexivity
  rw [← same]
  refine .append_left _ ((merged_perm _ _ _).trans (.append_left _ ?_)).symm
  exact (merged_perm _ _ _).trans (.append_left _ ((merged_perm _ _ _).trans (.append_left _ (merged_perm _ _ _))))

/-- The 1468 inferences include 310 of the logic, 26 about the values of levels, 2 facts about names,
371 that say what the further judgments mean, 75 facts about these, and 684 of the kernel. -/
theorem counted : text.rules.length = 310 + (26 + (2 + (371 + (75 + 684)))) ∧
    [firstOwn, levelPlaces.length, namePlaces.length, meaningPlaces.length, factPlaces.length, clausePlaces.length] =
      [310, 26, 2, 371, 75, 684] := by
  constructor <;> kernel_reflexivity

/-- Whether a scheme is an unknown whose arguments are the variables from `n` to `k - 1`. -/
def isUnknownAt (k : Nat) : Nat → Fields (HeadCode ⊕ Nat) → Bool
  | n, .nil => Nat.beq n k
  | n, .cons 0 (.idx i) rest => Nat.beq i n && isUnknownAt k (n + 1) rest
  | _, _ => false

/-- The unknowns that are the fields of a judgment, if each field is an unknown and nothing else. -/
def unknownFields : Fields (HeadCode ⊕ Nat) → Option (List Nat)
  | .nil => some []
  | .cons k (.node (.inr n) args) rest => if isUnknownAt k 0 args then (unknownFields rest).map (n :: ·) else none
  | _ => none

/-- Whether an inference says that a judgment holds of all terms: it has no premises, and the fields of its conclusion
are different unknowns. -/
def holdsOfAll (c : InferenceCode) : Bool := c.premises.isEmpty && match c.conclusion with
  | .node (.inl (.judgment _ _)) fields => match unknownFields fields with
    | some ns => decide ns.Nodup
    | none => false
  | _ => false

/-- **The judgments of which nothing is claimed**: what they mean holds of all terms. They guide the kernel, for example
by the height of a definition. An inference that asks for one of them is right whatever its answer is. -/
def unclaimed : List Nat := evaluated% ((meanings.filter holdsOfAll).filterMap fun c => judgmentOf c.conclusion)

theorem unclaimed_eq : (meanings.filter holdsOfAll).filterMap (fun c => judgmentOf c.conclusion) = unclaimed := by
  kernel_reflexivity

/-- Of 76 judgments nothing is claimed. Of the 684 kernel inferences 185 conclude one of these. -/
theorem unclaimed_counted : unclaimed.length = 76 ∧ ((part codes clausePlaces).filter fun c =>
    (judgmentOf c.conclusion).any unclaimed.contains).length = 185 := by
  constructor <;> kernel_reflexivity

/-- The place of the first of `rules` that is not of the logic. -/
def firstFurther : Nat := evaluated% (ground.length - levelPlaces.length)

/-- Whether the inference at the `i`-th further place is the `i`-th further one of `rules`, without its claims. -/
def furtherAt (i : Nat) : Bool := match furtherPlaces[i]? with
  | some p => (codes[p]?).any fun c => (rules[firstFurther + i]?).any (withoutClaims c).same
  | none => true

/-- The same for 60 of them. -/
def furtherPortion (k : Nat) : Bool := (List.range 60).all fun i => furtherAt (k * 60 + i)

kernel_checks furtherPortions : furtherPortion below 20

/-- **Every inference that is not of the logic is one of the further `rules`**, without its claims. -/
theorem further_rules {p : Nat} (place : p ∈ furtherPlaces) {c : InferenceCode} (there : codes[p]? = some c) :
    withoutClaims c ∈ rules.drop firstFurther := by
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem place
  have count := everyPlace.length_eq
  rw [← furtherPlaces_eq, List.length_append, List.length_range, List.length_range] at count
  have total := counted.1
  have initial := (List.cons.inj counted.2).1
  have here := List.all_eq_true.mp (furtherPortions (i / 60) (by omega)) (i % 60)
    (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rw [Nat.div_add_mod', furtherAt, List.getElem?_eq_getElem inside] at here
  dsimp only at here
  rw [there, Option.any_some, ← List.getElem?_drop] at here
  cases found : (rules.drop firstFurther)[i]? with
  | none => rw [found] at here; cases here
  | some r =>
      rw [found, Option.any_some] at here
      exact (InferenceCode.same_iff _ _).mp here ▸ List.mem_of_getElem? found

theorem withoutClaims_asksNoMore (c : InferenceCode) : (withoutClaims c).AsksNoMore c :=
  ⟨rfl, rfl, fun _ mem => (List.mem_filter.mp mem).1, rfl⟩

/-- An inference of the text is one of the logic, or it is one of `rules` with some further claims as premises. -/
theorem covered {c : InferenceCode} (mem : c ∈ codes) :
    c ∈ codes.take firstOwn ∨ withoutClaims c ∈ rules.drop firstFurther := by
  obtain ⟨i, there⟩ := List.getElem?_of_mem mem
  have count : text.rules.length = codes.length := by kernel_reflexivity
  have inside : i < text.rules.length := count ▸ (List.getElem?_eq_some_iff.mp there).1
  rcases List.mem_append.mp (everyPlace.mem_iff.mpr (List.mem_range.mpr inside)) with small | further
  · refine .inl (List.mem_of_getElem? (i := i) ?_)
    rw [List.getElem?_take_of_lt (List.mem_range.mp small)]
    exact there
  · exact .inr (further_rules (furtherPlaces_eq ▸ further) there)

/-! ## Everything is valid -/

/-- All stored proofs. -/
noncomputable def allProofs : List (Nat × Reasoning.Proof) :=
  factProofs ++ (typingProofs ++ (computationProofs ++ (programProofs ++ runProofs)))

theorem allProofs_places : allProofs.map (·.1) = List.range' firstShown (rules.length - firstShown) := by
  kernel_reflexivity

theorem allProofs_right : ∀ e ∈ allProofs, reasoning.shows rules limitAt e = true :=
  List.forall_mem_append.mpr ⟨factProofs_right, List.forall_mem_append.mpr ⟨typingProofs_right,
    List.forall_mem_append.mpr ⟨computationProofs_right, List.forall_mem_append.mpr ⟨programProofs_right,
      runProofs_right⟩⟩⟩⟩

theorem rules_sorted : ∀ c ∈ rules, c.sorted (arityIn table judgmentArities) = true :=
  List.all_eq_true.mp (by kernel_reflexivity : rules.all (·.sorted (arityIn table judgmentArities)) = true)

/-- `FactName`: from `says(h, S)` and `says(h, R)` follows that `S` and `R` are the same scheme. -/
def factName : InferenceCode := evaluated% (codeOf "FactName")

/-- The number of the judgment that two schemes are the same. -/
def sameSchemeNumber : Nat := evaluated% (judgmentNames.idxOf "samescheme")

/-- The fact, written out. -/
theorem factName_eq : factName = ⟨0, factName.unknowns,
    [plainPremise (.node (.inl (.judgment saysNumber [])) (.cons 0 (unknownAt 0) (.cons 0 (unknownAt 1) .nil))),
      plainPremise (.node (.inl (.judgment saysNumber [])) (.cons 0 (unknownAt 0) (.cons 0 (unknownAt 2) .nil)))],
    .node (.inl (.judgment sameSchemeNumber [])) (.cons 0 (unknownAt 1) (.cons 0 (unknownAt 2) .nil))⟩ := by
  kernel_reflexivity

/-- The inference for `samescheme`: every scheme is the same as itself. -/
def sameSchemeHere : InferenceCode := evaluated% (codeOf "SameSchemeHere")

theorem sameSchemeHere_eq : sameSchemeHere = ⟨0, (factName.unknowns[2]?).toList, [],
    .node (.inl (.judgment sameSchemeNumber [])) (.cons 0 (unknownAt 0) (.cons 0 (unknownAt 0) .nil))⟩ := by
  kernel_reflexivity

theorem sameSchemeHere_mem : sameSchemeHere ∈ meanings := by
  have found : meanings.any (·.same sameSchemeHere) = true := by kernel_reflexivity
  obtain ⟨c, mem, same⟩ := List.any_eq_true.mp found
  exact (InferenceCode.same_iff _ _).mp same ▸ mem

theorem aboutNames_eq : aboutNames = [factSame, factName] := by kernel_reflexivity

theorem rules_known : rules.take firstShown = ground ++ (aboutNames ++ meanings) := by kernel_reflexivity

section Rules
variable {B : Frame (objects text Empty)} (M : Places B.Names)
  {A : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B → Prop}

/-- **The lines declare each name once**: each of them is `issued(c, S)`, and there is at most one for each `c`. -/
structure DeclaresOnce (A : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B → Prop) : Prop where
  issues : ∀ j, A j → inNumbers.place j.head.index = issuedNumber
  once : ∀ j j', A j → A j' → partAt [0] (codeJudgment inNumbers noParameters M j) =
    partAt [0] (codeJudgment inNumbers noParameters M j') →
      codeJudgment inNumbers noParameters M j = codeJudgment inNumbers noParameters M j'

variable {M}

theorem DeclaresOnce.admits (lines : DeclaresOnce M A) :
    ∀ j, A j → leanKinds.Admits levelSemantics (inNumbers.place j.head.index) := by
  intro j line _
  rw [lines.issues j line]
  exact ⟨by kernel_reflexivity, by kernel_reflexivity, by kernel_reflexivity⟩

/-- **What the judgments mean in the worlds of Lean's logic.** One of the logic holds as it is derived, and a further
one by the inferences `meanings`. -/
abbrev Meaning (lines : DeclaresOnce M A) : (leanWorlds M A).World → Tree → Prop :=
  reasoning.layers.Holds (ground_holds M lines.admits).Holds

theorem meaning_kept (lines : DeclaresOnce M A) : Kept (W := leanWorlds M A) (Meaning lines) :=
  Layers.kept reasoning_right.fits (lean_kept M)

/-- **A name says one thing.** -/
theorem factName_valid (lines : DeclaresOnce M A) : CodedWorlds.Valid (Meaning lines) factName := by
  intro w ρ values stands
  rw [factName_eq] at stands ⊢
  have told {t : SchemeTree} (passes : t.sorted (schemeArity (arityIn table judgmentArities) factName.unknowns) []
      stated = true) (stand : CodedWorlds.Stands (Meaning lines) factName.unknowns w ρ (plainPremise t)) :=
    (CodedWorlds.stands_plain (meaning_kept lines) passes).mp stand
  have first := told (by kernel_reflexivity) (stands _ List.mem_cons_self)
  have second := told (by kernel_reflexivity) (stands _ (List.mem_cons_of_mem _ List.mem_cons_self))
  by_cases list : w.given.isRight = true
  · exact (ground_holds M lines.admits).holds_state list (i := sameSchemeNumber) rfl (by kernel_reflexivity)
  · have inLogic {t : Tree} (states : statedBy t = some saysNumber) (holds : Meaning lines w t) : w.Holds t :=
      (Layers.holds_already states (by kernel_reflexivity)).mp holds
    have one : fill id ρ 0 (unknownAt 1) = fill id ρ 0 (unknownAt 2) :=
      says_one_thing M lines.issues lines.once (Bool.eq_false_iff.mpr list) (h := fill id ρ 0 (unknownAt 0))
        (inLogic rfl first) (inLogic rfl second)
    have here := Layers.valid (T := (ground_holds M lines.admits).Holds) reasoning_right.fits sameSchemeHere_mem w
      (fun _ => ρ 2)
    rw [sameSchemeHere_eq] at here
    refine cast ?_ (here (fun _ a there => values 2 a (Option.mem_toList.mp (List.mem_of_getElem? there)))
      fun _ none => (List.not_mem_nil none).elim)
    exact congrArg (fun t => Meaning lines w (.node (.judgment sameSchemeNumber [])
      (.cons 0 t (.cons 0 (fill id ρ 0 (unknownAt 2)) .nil)))) one.symm

/-- **All of `rules` are valid in the worlds of Lean's logic.** -/
theorem rules_valid (lines : DeclaresOnce M A) : ∀ c ∈ rules, CodedWorlds.Valid (Meaning lines) c := by
  refine Reasoning.all_valid_of_entries (R := reasoning) (ground_holds M lines.admits) reasoning_right rules_sorted
    (first := firstShown) (fun k c small there => ?_) limitAt_le allProofs_places allProofs_right
  have mem : c ∈ rules.take firstShown := List.mem_of_getElem? (i := k)
    (by rw [List.getElem?_take_of_lt small]; exact there)
  rw [rules_known, List.mem_append, List.mem_append] at mem
  rcases mem with mem | mem | mem
  · exact (ground_holds M lines.admits).valid_logic reasoning_right.apart mem (reasoning_right.consists c mem)
  · rw [aboutNames_eq] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (ground_holds M lines.admits).valid_already reasoning_right.apart (by kernel_reflexivity)
        (same_valid M lines.issues)
    · exact List.mem_singleton.mp mem ▸ factName_valid lines
  · exact Layers.valid reasoning_right.fits mem

/-! ## What the text answers -/

/-- What the judgments mean, where nothing is said of articles and of claims. -/
abbrev MeaningApart (lines : DeclaresOnce M A) : (leanWorlds M A).World → Tree → Prop :=
  Excepting aboutArticles (Excepting aboutClaims (Meaning lines))

/-- What a longer page needs of an inference that is not of the logic: it concludes no judgment that is asked below a
motive, and it says nothing of articles and of claims. -/
def ofKernel (c : InferenceCode) : Bool := !(judgmentOf c.conclusion).any belowMotives &&
  (c.consistsOf (fun i => !aboutArticles i) && c.consistsOf (fun i => !aboutClaims i))

theorem further_ofKernel : (rules.drop firstFurther).all ofKernel = true := by kernel_reflexivity

theorem ground_claims : ground.all (·.consistsOf fun i => !aboutClaims i) = true := by kernel_reflexivity

theorem ground_rules : ∀ c ∈ ground, c ∈ rules := by
  have same : rules = ground ++ rules.drop ground.length := by kernel_reflexivity
  exact fun c mem => same ▸ List.mem_append_left _ mem

/-- The judgments asked below a motive are of the logic, and they are no claims and not about articles. -/
theorem belowMotives_plain {i : Nat} (is : belowMotives i = true) :
    aboutArticles i = false ∧ aboutClaims i = false ∧ rankAt i = 0 := by
  have all : (List.range firstClaim).all (fun i => !belowMotives i ||
      (!aboutArticles i && (!aboutClaims i && Nat.beq (rankAt i) 0))) = true := by kernel_reflexivity
  have small : i < firstClaim := by
    obtain ⟨n, mem, same⟩ := List.any_eq_true.mp is
    have bounded : (evaluated% (["new", "motive", "method", "at", "recursive", "every", "minor", "rule", "extensional",
      "recursion", "methods"].map judgmentNames.idxOf) : List Nat).all (Nat.blt · firstClaim) = true := by
      kernel_reflexivity
    exact Nat.eq_of_beq_eq_true same ▸ Nat.blt_eq.mp (List.all_eq_true.mp bounded n mem)
  have here := List.all_eq_true.mp all i (List.mem_range.mpr small)
  rw [is, Bool.not_true, Bool.false_or, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at here
  exact ⟨(Bool.not_eq_true' _).mp here.1, (Bool.not_eq_true' _).mp here.2.1, Nat.eq_of_beq_eq_true here.2.2⟩

set_option smartUnfolding false in
/-- **Every inference of the text is right in the worlds of Lean's logic**, if the lines declare each name once. -/
theorem answering (lines : DeclaresOnce M A) : Answering inNumbers noParameters M levelSemantics leanKinds wideKinds
    ((logic.recorded text).DerivesBy (Lines A)) (arityIn table judgmentArities) belowMotives (MeaningApart lines)
      (pageOf text).proving A where
  wider := leanKinds_wider
  kept := excepting_kept (excepting_kept (meaning_kept lines))
  same w t i states is := by
    obtain ⟨article, claim, rank⟩ := belowMotives_plain is
    have first := excepting_iff (T := Excepting aboutClaims (Meaning lines)) states article w
    have second := excepting_iff (T := Meaning lines) states claim w
    exact first.trans (second.trans (Layers.holds_already states rank))
  sites s := by
    have mem : clauseOf formers s.reading ∈ codes := text_coded.2 ▸
      List.mem_map_of_mem ((reading_mem (readings_found text_coded.1) s.reading).mpr ⟨s, rfl⟩)
    have code : CodeOf inNumbers (pageOf text).proving s (clauseOf formers s.reading) :=
      ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed,
        codeProved_site (d := text) formers s⟩
    rcases covered mem with inside | inside
    · refine ⟨_, _, ⟨code⟩, InferenceCode.asksNoMore_self _, groundAndMore_tested.sorted _
        (groundAndMore_eq ▸ List.mem_append_left _ inside), ?_⟩
      exact logic_sites M (fun c there => valid_excepting (List.all_eq_true.mp ground_claims c there)
        (rules_valid lines c (ground_rules c there))) _ inside
    · have plain := List.all_eq_true.mp further_ofKernel _ inside
      rw [ofKernel, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at plain
      have there := List.mem_of_mem_drop inside
      exact ⟨_, _, ⟨code⟩, withoutClaims_asksNoMore _, rules_sorted _ there, .inr ⟨(Bool.not_eq_true' _).mp plain.1,
        valid_excepting plain.2.1 (valid_excepting plain.2.2 (rules_valid lines _ there))⟩⟩
  known_lines j line is := by
    rw [lines.issues j line, show belowMotives issuedNumber = false by kernel_reflexivity] at is
    exact (Bool.false_ne_true is).elim
  other_lines j line _ w := .inr (.inr (Layers.holds_of_already (holds_of_line line
    (by rw [lines.issues j line]; kernel_reflexivity) w)))
end Rules

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
