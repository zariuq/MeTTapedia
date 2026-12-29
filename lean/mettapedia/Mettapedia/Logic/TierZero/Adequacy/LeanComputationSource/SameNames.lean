module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.InductionInNumbers
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofsByCases
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofsByCases
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Ground
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Ground
import all Init.Data.Repr

/-!
# A name that says something is the same as itself

In Lean's logic `says(h, S)` tells what is known of a head `h`: of a declared name, of a member of an inductive block,
of its constructors and its recursor. Two heads are the same by inferences of their own, and `Constant` asks for this.
So one wants to know that a head of which something is said is the same as itself. This is shown by induction over the
derivation: each inference that says something of a head has the premises that the inference for `same` asks. For a
recursor one needs as well that `into(E, m)` gives `m ≈ m`.

* `reflexive` and `claimed`: what is claimed of these judgments, and what is to be shown for an inference.
* `names_shown`: a derivation for each of the 13 inferences.
* `logic_holds`: whatever is derived from a list of the logic holds there, also a judgment about levels.
* `same_valid`: **from `says(h, S)` follows `same(h, h)`** in the worlds of the logic.
* `says_line_fails`: with a line that states what a name says, this is not so.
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
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open CodedDerivations
open ParametricSource (objects)

/-! ## What is claimed -/

/-- The numbers of the judgments `says`, `same`, `into` and `issued`. -/
def saysNumber : Nat := evaluated% (judgmentNames.idxOf "says")
def sameNumber : Nat := evaluated% (judgmentNames.idxOf "same")
def intoNumber : Nat := evaluated% (judgmentNames.idxOf "into")
def issuedNumber : Nat := evaluated% (judgmentNames.idxOf "issued")

/-- The judgments that are looked at: what a head says, and into which level is eliminated. -/
def aboutHeads (i : Nat) : Bool := Nat.beq i saysNumber || Nat.beq i intoNumber

section Terms
variable {Q : Type}

/-- The first term of some fields, if it stands below no variable. -/
def firstTerm : SignatureIndexedABT.Fields Q → SignatureIndexedABT.Term Q
  | .cons 0 t _ => t
  | _ => .idx 0

/-- The fields after the first one. -/
def laterFields : SignatureIndexedABT.Fields Q → SignatureIndexedABT.Fields Q
  | .cons _ _ rest => rest
  | .nil => .nil

/-- A judgment about a term and itself. -/
def withItself (h : Q) (t : SignatureIndexedABT.Term Q) : SignatureIndexedABT.Term Q :=
  .node h (.cons 0 t (.cons 0 t .nil))

/-- **What is claimed of a judgment with the number `i` and these fields**: a head that says something is the same as
itself, and so is a level into which is eliminated. -/
def reflexive (states : Nat → Q) (i : Nat) (fields : SignatureIndexedABT.Fields Q) : SignatureIndexedABT.Term Q :=
  bif Nat.beq i saysNumber then withItself (states sameNumber) (firstTerm fields)
  else withItself (states equalAt) (firstTerm (laterFields fields))
end Terms

/-- What is claimed of a judgment with unknowns. -/
def claimedOf : SchemeTree → SchemeTree
  | .node (.inl (.judgment i _)) fields => reflexive (fun j => .inl (.judgment j [])) i fields
  | t => t

theorem fill_firstTerm (ρ : Nat → Tree) : ∀ fields : SignatureIndexedABT.Fields (HeadCode ⊕ Nat),
    fill id ρ 0 (firstTerm fields) = firstTerm (fillFields id ρ 0 fields)
  | .nil => rfl
  | .cons 0 _ _ => rfl
  | .cons (_ + 1) _ _ => rfl

theorem fillFields_laterFields (ρ : Nat → Tree) : ∀ fields : SignatureIndexedABT.Fields (HeadCode ⊕ Nat),
    fillFields id ρ 0 (laterFields fields) = laterFields (fillFields id ρ 0 fields)
  | .nil => rfl
  | .cons _ _ _ => rfl

theorem fill_claimedOf (ρ : Nat → Tree) (i : Nat) (sorts : List SortCode)
    (fields : SignatureIndexedABT.Fields (HeadCode ⊕ Nat)) :
    fill id ρ 0 (claimedOf (.node (.inl (.judgment i sorts)) fields)) =
      reflexive (.judgment · []) i (fillFields id ρ 0 fields) := by
  have twice (j : Nat) (t : SchemeTree) : fill id ρ 0 (withItself (.inl (.judgment j [])) t) =
      withItself (.judgment j []) (fill id ρ 0 t) := rfl
  rw [claimedOf, reflexive, reflexive]
  cases Nat.beq i saysNumber with
  | true => exact (twice _ _).trans (congrArg _ (fill_firstTerm ρ fields))
  | false => exact (twice _ _).trans (congrArg _ ((fill_firstTerm ρ _).trans
      (congrArg _ (fillFields_laterFields ρ fields))))

/-- **What is to be shown for an inference**: what is claimed of its conclusion, from its premises without variables and
hypotheses, and from what is claimed of them. -/
def claimed (c : InferenceCode) : InferenceCode :=
  ⟨0, c.unknowns, c.premises.filter (fun p => p.binders.isEmpty && p.hypotheses.isEmpty) ++
    (c.premises.filter fun p => p.binders.isEmpty && (p.hypotheses.isEmpty &&
      (judgmentOf p.judgment).any aboutHeads)).map fun p => plainPremise (claimedOf p.judgment), claimedOf c.conclusion⟩

/-! ## The derivations -/

/-- The inferences that say something of a head, or into which level is eliminated. -/
def forNames : List InferenceCode :=
  evaluated% ((codes.take firstOwn).filter fun c => (judgmentOf c.conclusion).any aboutHeads)

/-- The unknown `n`. -/
def unknownAt (n : Nat) : SchemeTree := .node (.inr n) .nil

/-- An operation of the text with some terms. -/
def termOf (label : String) (terms : List SchemeTree) : SchemeTree :=
  .node (.inl (operationNamed label)) (terms.foldr (.cons 0) .nil)

/-- The places in `ground` of the inferences for heads that are the same, and of `zero ≈ zero`. -/
def placesSame : List Nat := evaluated% (["SameStart", "SameLevel", "SameMember", "SameConstructor", "SameRecursor",
  "SameInduction", "Zero"].map fun name => ground.idxOf (codeOf name))

/-- A derivation that ends with one of these inferences. -/
def byPlace (k : Nat) (values : List SchemeTree) (parts : List Reasoning.Proof) : Reasoning.Proof :=
  .step (.clause (placesSame[k]?.getD 0) values) (parts.foldr .cons .nil)

/-- A premise of the inference, by its place. -/
def premiseAt (k : Nat) : Reasoning.Proof := .step (.given k []) .nil

/-- A member of the block of the first unknown is the same as itself. -/
def memberSame (place : SchemeTree) (premise : Nat) : Reasoning.Proof :=
  byPlace 2 [unknownAt 0, unknownAt 0, place] [premiseAt premise]

/-- The member with the place `k` in the block of the first unknown. -/
def memberTerm (k : SchemeTree) : SchemeTree := termOf "Member" [unknownAt 0, k]

/-- The first member of a block. -/
def firstMember : SchemeTree := memberTerm (termOf "First" [])

/-- **A derivation for each of the inferences** `forNames`, in their order. -/
def whySame : List Reasoning.Proof :=
  [byPlace 0 [unknownAt 0, unknownAt 1] [premiseAt 0],
   byPlace 1 [unknownAt 0, unknownAt 0, unknownAt 2, unknownAt 2] [premiseAt 2, premiseAt 1],
   memberSame (unknownAt 1) 2,
   byPlace 3 [memberTerm (unknownAt 1), memberTerm (unknownAt 1), unknownAt 2] [memberSame (unknownAt 1) 2],
   byPlace 4 [memberTerm (unknownAt 1), memberTerm (unknownAt 1), unknownAt 3, unknownAt 3]
     [memberSame (unknownAt 1) 3, premiseAt 4],
   premiseAt 0, byPlace 6 [] [], byPlace 6 [] [], premiseAt 1,
   premiseAt 1, memberSame (termOf "First" []) 2,
   byPlace 3 [firstMember, firstMember, termOf "First" []] [memberSame (termOf "First" []) 1],
   byPlace 4 [firstMember, firstMember, unknownAt 3, unknownAt 3] [memberSame (termOf "First" []) 2, premiseAt 1],
   byPlace 5 [firstMember, firstMember] [memberSame (termOf "First" []) 1]]

/-- What these derivations rest on: the inferences `ground`, and no further judgments. -/
def groundAlone : Reasoning where
  arity := arityIn table judgmentArities
  kinds := leanKinds.kinds levelSemantics formers.arities
  logic := ground
  layers := ⟨[], fun _ => 0, 0⟩
  text _ := false
  fuel := 0

theorem groundAlone_right : groundAlone.Right where
  fits := rfl
  apart _ _ := rfl
  sorted := ground_tested.sorted
  consists := List.all_eq_true.mp (by kernel_reflexivity)
  textual := rfl
  ranked _ no := nomatch no

/-- **Each derivation shows what is claimed.** -/
theorem names_shown : (Nat.beq forNames.length whySame.length && (forNames.zip whySame).all fun x =>
    (claimed x.1).sorted (arityIn table judgmentArities) &&
      x.2.proves groundAlone (ground[·]?) (claimed x.1)) = true := by kernel_reflexivity

/-! ## What is derived holds -/

/-- The claims come after the judgments of the text. -/
def aboutClaims (i : Nat) : Bool := Nat.ble firstClaim i

theorem logic_without_claims : (codes.take firstOwn).all (·.consistsOf fun i => !aboutClaims i) = true := by
  kernel_reflexivity

set_option smartUnfolding false in
/-- An inference of the page of the logic concludes a claim, or it is one of the text. -/
theorem logic_site (s : (logic.recorded text).Site) :
    aboutClaims (inNumbers.place ((logic.recorded text).conclusion s).head.index) = true ∨
      ∃ c ∈ codes.take firstOwn, Nonempty (CodeOf inNumbers (logic.recorded text) s c) := by
  match s with
  | .inl s =>
    exact .inr ⟨codeLogic formers logic s.reading, logic_coded.2 ▸ List.mem_map_of_mem
      ((reading_mem (readings_found logic_coded.1) s.reading).mpr ⟨s, rfl⟩),
      ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, rfl⟩⟩
  | .inr x =>
    have above (c : Judgments.Claim) : aboutClaims (text.judgments.length + claimNumber c) = true := by
      rw [aboutClaims, firstClaim_eq]
      exact Nat.ble_eq_true_of_le (Nat.le_add_right _ _)
    exact .inl (above ((equationsOf text).conclusion x).head.index)

variable {B : Frame (objects text Empty)} (M : Places B.Names)
  {A : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B → Prop}

theorem lean_kept : CodedWorlds.Kept (W := leanWorlds M A) LogicWorld.Holds := fun later t holds => later.2 t holds

/-- **Whatever is derived from a list of the logic holds there.** -/
theorem logic_holds (lines : ∀ j, A j → levelSemantics.usual (inNumbers.place j.head.index) = true)
    {Γ : List (Ty K Empty)} {hs : GuardedPremises.Facts (JudgmentsWithProofs.table TextJudgments (nothing K)) B Γ}
    (given : Given inNumbers noParameters M levelSemantics leanKinds ((logic.recorded text).DerivesBy (Lines A)) hs)
    {t : Tree} {i : Nat} (states : statedBy t = some i) (is : aboutClaims i = false)
    (derived : derivedFrom inNumbers noParameters M ((logic.recorded text).DerivesBy (Lines A)) hs t) :
    LogicWorld.Holds (⟨Γ, .inl ⟨hs, given⟩⟩ : (leanWorlds M A).World) t := by
  refine holds_of_derived leanKinds_wider (A := arityIn table judgmentArities) (other := aboutClaims) (fun s => ?_)
    lines given states is derived
  rcases logic_site s with is | ⟨c, mem, code⟩
  · exact .inl is
  · have there : c ∈ groundAndMore := groundAndMore_eq ▸ List.mem_append_left _ mem
    exact .inr ⟨c, code, groundAndMore_tested.sorted c there, List.all_eq_true.mp logic_without_claims c mem,
      groundAndMore_valid M c there⟩

/-! ## The fact -/

theorem exists_partner {P Q : Type} : ∀ {ps : List P} {qs : List Q}, ps.length = qs.length → ∀ p ∈ ps,
    ∃ q, (p, q) ∈ ps.zip qs
  | p :: ps, q :: qs, same, x, mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨q, List.mem_cons_self⟩
      · obtain ⟨q', there⟩ := exists_partner (Nat.succ.inj same) x mem
        exact ⟨q', List.mem_cons_of_mem _ there⟩

/-- What is claimed of the conclusion of each of the inferences holds where its premises do. -/
theorem claimed_valid (issues : ∀ j, A j → inNumbers.place j.head.index = issuedNumber) {c : InferenceCode}
    (mem : c ∈ forNames) : (claimed c).sorted (arityIn table judgmentArities) = true ∧
      CodedWorlds.Valid (W := leanWorlds M A) LogicWorld.Holds (claimed c) := by
  obtain ⟨count, all⟩ := Bool.and_eq_true_iff.mp names_shown
  obtain ⟨p, there⟩ := exists_partner (Nat.eq_of_beq_eq_true count) c mem
  obtain ⟨sorted, proves⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ there)
  have admits : leanKinds.Admits levelSemantics issuedNumber := fun _ => ⟨by decide, by decide, by decide⟩
  exact ⟨sorted, Reasoning.Proof.valid (R := groundAlone) (ground_holds M fun j line => (issues j line).symm ▸ admits)
    groundAlone_right (fun k r found => ⟨ground_tested.sorted r (List.mem_of_getElem? found),
      ground_valid (arities_right M) operationsAlone_coded logic_inside ground_tested r
        (List.mem_of_getElem? found)⟩) _ _ sorted proves⟩

theorem forNames_eq : forNames = (codes.take firstOwn).filter fun c => (judgmentOf c.conclusion).any aboutHeads := by
  kernel_reflexivity

/-- **What is claimed holds in every list**: a head that says something is the same as itself, and a level into which is
eliminated as well. -/
theorem names_hold (issues : ∀ j, A j → inNumbers.place j.head.index = issuedNumber) {w : (leanWorlds M A).World}
    (list : w.given.isRight = false) {i : Nat} {sorts : List SortCode} {fields : SignatureIndexedABT.Fields HeadCode}
    (about : aboutHeads i = true) (holds : w.Holds (.node (.judgment i sorts) fields)) :
    w.Holds (reflexive (.judgment · []) i fields) := by
  have both {p : Nat → Bool} {b : Bool} (first : p saysNumber = b) (second : p intoNumber = b) (i : Nat)
      (about : aboutHeads i = true) : p i = b := by
    rcases Bool.or_eq_true_iff.mp about with is | is
    · rw [Nat.eq_of_beq_eq_true is]; exact first
    · rw [Nat.eq_of_beq_eq_true is]; exact second
  have noClaim := both (p := aboutClaims) (b := false) (by decide) (by decide)
  refine holds_by_induction (K := logic.recorded text) (about := aboutHeads) (rules := forNames)
    (R := fun w t => (statedBy t).any aboutClaims = false → w.Holds t)
    (Q := fun w t => ∀ i sorts fields, t = .node (.judgment i sorts) fields →
      w.Holds (reflexive (.judgment · []) i fields))
    (fun s about => ?_) (both (by decide) (by decide)) (both (by decide) (by decide))
    (fun j line => by rw [issues j line]; decide) (fun given _ derived other => ?_)
    (fun c mem about w list ρ values premises i sorts fields same => ?_) list
    (by rw [show statedBy _ = some i from rfl]; exact about) holds i sorts fields rfl
  · rcases logic_site s with claim | ⟨c, mem, ⟨code⟩⟩
    · exact absurd ((noClaim _ about).symm.trans claim) Bool.false_ne_true
    · refine ⟨c, forNames_eq ▸ List.mem_filter.mpr ⟨mem, ?_⟩, ⟨code⟩, InferenceCode.sorted_parameters
        (groundAndMore_tested.sorted c (groundAndMore_eq ▸ List.mem_append_left _ mem))⟩
      rw [← code.conclusion_eq, judgmentOf_code]
      exact about
  · obtain ⟨j, rfl, made⟩ := derived
    rw [statedBy_code] at other
    exact logic_holds M (fun j line => by rw [issues j line]; decide) given (statedBy_code _ _ _ j) other ⟨j, rfl, made⟩
  · obtain ⟨sorted, valid⟩ := claimed_valid M issues mem
    have inside : c ∈ codes.take firstOwn := (List.mem_filter.mp (forNames_eq ▸ mem)).1
    have consists := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp logic_without_claims c inside)).2
    have made := valid.used (lean_kept M) sorted ρ values fun p there => ?_
    · obtain ⟨k, states, _⟩ := exists_judgment about
      match concludes : c.conclusion, states with
      | .node (.inl (.judgment k ss)) fs, _ =>
        rw [concludes] at same
        obtain ⟨⟨rfl, _⟩, rfl⟩ : (k = i ∧ ss = sorts) ∧ fillFields id ρ 0 fs = fields := by
          simpa only [fill, SignatureIndexedABT.Term.node.injEq, id_eq, HeadCode.judgment.injEq] using same
        rw [← fill_claimedOf ρ k ss fs, ← concludes]
        exact made
    · rcases List.mem_append.mp there with there | there
      · obtain ⟨there, plain⟩ := List.mem_filter.mp there
        obtain ⟨direct, none⟩ := Bool.and_eq_true_iff.mp plain
        obtain ⟨bs, hyps, t⟩ := p
        obtain rfl := List.isEmpty_iff.mp direct
        obtain rfl := List.isEmpty_iff.mp none
        refine ⟨rfl, rfl, (premises t there).1 ?_⟩
        obtain ⟨k, states, other⟩ := exists_judgment (Bool.and_eq_true_iff.mp (List.all_eq_true.mp consists _ there)).1
        rw [statedBy_fill ρ 0 states]
        exact (Bool.not_eq_true' _).mp other
      · obtain ⟨q, among, rfl⟩ := List.mem_map.mp there
        obtain ⟨there, plain⟩ := List.mem_filter.mp among
        obtain ⟨direct, plain⟩ := Bool.and_eq_true_iff.mp plain
        obtain ⟨none, about⟩ := Bool.and_eq_true_iff.mp plain
        obtain ⟨bs, hyps, t⟩ := q
        obtain rfl := List.isEmpty_iff.mp direct
        obtain rfl := List.isEmpty_iff.mp none
        obtain ⟨k, states, _⟩ := exists_judgment about
        refine ⟨rfl, rfl, ?_⟩
        match t, states with
        | .node (.inl (.judgment k ss)) fs, _ =>
          exact (fill_claimedOf ρ k ss fs).symm ▸ (premises _ there).2 about k ss _ rfl

/-- `FactSame`: from `says(h, S)` follows `same(h, h)`. -/
def factSame : InferenceCode := evaluated% (codeOf "FactSame")

/-- The fact, written out. -/
theorem factSame_eq : factSame = ⟨0, (judgmentArities[saysNumber]?).getD [],
    [plainPremise (.node (.inl (.judgment saysNumber [])) (.cons 0 (unknownAt 0) (.cons 0 (unknownAt 1) .nil)))],
    withItself (.inl (.judgment sameNumber [])) (unknownAt 0)⟩ := by kernel_reflexivity

theorem factSame_sorted : factSame.sorted (arityIn table judgmentArities) = true := by kernel_reflexivity

/-- **A head that says something is the same as itself**, in all worlds of the logic whose lines only tell what is
issued. -/
theorem same_valid (issues : ∀ j, A j → inNumbers.place j.head.index = issuedNumber) :
    CodedWorlds.Valid (W := leanWorlds M A) LogicWorld.Holds factSame := by
  intro w ρ values stands
  have told := (CodedWorlds.stands_plain (lean_kept M) (A := arityIn table judgmentArities) (us := factSame.unknowns)
    (by kernel_reflexivity)).mp (stands _ (List.mem_singleton_self _))
  match w with
  | ⟨_, .inr r⟩ => exact levelSemantics.says_old (i := sameNumber) rfl (by decide) r
  | ⟨_, .inl _⟩ => exact names_hold M issues (i := saysNumber) rfl (by decide) told

/-! ## A line that is not allowed -/

/-- **No inference of the logic concludes what is issued.** -/
theorem issued_only_given (s : (logic.recorded text).Site) :
    Nat.beq issuedNumber (inNumbers.place ((logic.recorded text).conclusion s).head.index) = false := by
  have none : (codes.take firstOwn).all (fun c => !(judgmentOf c.conclusion).any (Nat.beq issuedNumber)) = true := by
    kernel_reflexivity
  rcases logic_site s with claim | ⟨c, mem, ⟨code⟩⟩
  · refine Bool.eq_false_iff.mpr fun is => ?_
    rw [← Nat.eq_of_beq_eq_true is] at claim
    exact absurd claim (by decide)
  · have other := List.all_eq_true.mp none c mem
    rw [← code.conclusion_eq, judgmentOf_code] at other
    exact (Bool.not_eq_true' _).mp other

/-- A tree without variables with a sort in the text has it in all worlds. -/
theorem sorted_closed {t : Tree} {q : SortCode} (sorted : t.sorted (arityIn table judgmentArities) [] q = true) :
    t.sorted (treeArity inNumbers noParameters M) [] q = true :=
  SignatureIndexedABT.Term.sorted_mono (arities_right M) sorted

/-- A head that was never issued. -/
def strangeHead : Tree := evaluated% (.node (operationNamed "Declared")
  (.cons 0 (.node (operationNamed "lean:anonymous") .nil) .nil))

/-- What a line says of it: that it is a quotient. -/
def strangeScheme : Tree := evaluated% (.node (operationNamed "Quotient")
  (.cons 0 strangeHead (.cons 0 (.node (operationNamed "lean:zero") .nil)
    (.cons 0 (.node (operationNamed "FromFeatures") .nil) .nil))))

/-- The line that says this. -/
def saysLine : Tree := evaluated% (.node (.judgment saysNumber []) (.cons 0 strangeHead (.cons 0 strangeScheme .nil)))

/-- The operation `Declared`. -/
def declaredHead : HeadCode := evaluated% (operationNamed "Declared")

/-- Whether a judgment is about another head than a declared name. -/
def notDeclared : SchemeTree → Bool
  | .node (.inl _) (.cons _ (.node (.inl h) _) _) => decide (h ≠ declaredHead)
  | _ => false

/-- **With a line that states what a name says, it need not be the same as itself.** -/
theorem says_line_fails : ∃ j : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B,
    codeJudgment inNumbers noParameters M j = saysLine ∧
      ¬ CodedWorlds.Valid (W := leanWorlds M (· = j)) LogicWorld.Holds factSame := by
  obtain ⟨j, same⟩ := exists_line M (t := saysLine) (by kernel_reflexivity)
  have place : inNumbers.place j.head.index = saysNumber :=
    Option.some.inj ((statedBy_code inNumbers noParameters M j).symm.trans (congrArg statedBy same))
  refine ⟨j, same, fun valid => ?_⟩
  have line : LogicWorld.Holds (LogicWorld.nothingGiven : (leanWorlds M (· = j)).World) saysLine :=
    same ▸ holds_of_line (A' := (· = j)) rfl (by rw [place]; decide) _
  have made := valid.used (lean_kept M) factSame_sorted (w := .nothingGiven)
    (fun n => [strangeHead, strangeScheme][n]?.getD (.idx 0)) (fun n a found => ?_) (fun p mem => ?_)
  · have only : (codes.take firstOwn).all (fun c => !(judgmentOf c.conclusion).any (Nat.beq sameNumber) ||
        (notDeclared c.conclusion || decide (c = evaluated% (codeOf "SameStart")))) = true := by kernel_reflexivity
    have derived := Semantics.Holds.derived made (by decide)
    refine absurd (derivesBy_numbers (about := Nat.beq sameNumber) (rules := codes.take firstOwn)
      (P := fun hs t => t = withItself (.judgment sameNumber []) strangeHead → ∃ h ∈ hs,
        codeJudgment inNumbers noParameters M h = t ∨
          (statedBy (codeJudgment inNumbers noParameters M h)).any (Nat.beq issuedNumber) = true)
      (fun s is => ?_) (fun {_ _ h} mem _ _ => ⟨h, mem, .inl rfl⟩) (fun _ _ line is => ?_)
      (fun c mem _ hs ρ _ about premises is => ?_) derived (by decide) rfl)
      fun ⟨_, no, _⟩ => (List.not_mem_nil no).elim
    · rcases logic_site s with claim | ⟨c, mem, ⟨code⟩⟩
      · rw [← Nat.eq_of_beq_eq_true is] at claim
        exact absurd claim (by decide)
      · exact ⟨c, mem, ⟨code⟩, InferenceCode.sorted_parameters
          (groundAndMore_tested.sorted c (groundAndMore_eq ▸ List.mem_append_left _ mem))⟩
    · rw [show _ = j from line, place] at is
      exact absurd is (by decide)
    · rcases Bool.or_eq_true_iff.mp ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp only c mem)).resolve_left
        (by rw [about]; decide)) with other | start
      · exfalso
        match c.conclusion, other, is with
        | .node (.inl _) (.cons _ (.node (.inl h) _) _), other, is =>
          have first : some h = some declaredHead := congrArg (fun t : Tree => match t with
            | .node _ (.cons _ (.node h _) _) => some h
            | _ => none) is
          exact of_decide_eq_true other (Option.some.inj first)
      · rw [of_decide_eq_true start] at premises
        obtain ⟨bs, js, direct, empty, asked, _⟩ := premises _ (List.mem_singleton_self _)
        rcases given_of_derived (about := Nat.beq issuedNumber) issued_only_given (holds_plain_instance
            (P := fun hs t => derivedFrom inNumbers noParameters M
              ((logic.recorded text).DerivesBy (Lines (· = j))) hs t)
            direct empty asked) rfl with ⟨h, mem, is⟩ | ⟨_, rfl, is⟩
        · exact ⟨h, mem, .inr (by rw [is]; rfl)⟩
        · have states := (statedBy_code inNumbers noParameters M _).symm.trans (congrArg statedBy is)
          rw [place] at states
          exact absurd (Option.some.inj (states.trans (rfl : _ = some issuedNumber))) (by decide)
  · match n, found with
    | 0, found => cases Option.some.inj found; exact sorted_closed M (t := strangeHead) (by kernel_reflexivity)
    | 1, found => cases Option.some.inj found; exact sorted_closed M (t := strangeScheme) (by kernel_reflexivity)
    | _ + 2, found => cases (show (none : Option Arity) = some a from found)
  · rw [List.mem_singleton.mp mem]
    exact ⟨rfl, rfl, line⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
