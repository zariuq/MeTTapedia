module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelAgreement
public import Mettapedia.Languages.Lean.Spec.Versions.Quotient
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The quotient universe in each declaration language

A primitive declaration specifies the level expression itself. Ordinary
conversion may later compare this expression with another of equal value.
The two tests differ even on the level of a quotient.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAgreement

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec
open LogicRange
open LevelAgreement (lvl tree encode)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

def place : Nat := evaluated% (judgmentNames.idxOf "classSort")
def start : Nat := evaluated% (names.idxOf "ClassesAtSource")
def entries : List InferenceCode := evaluated% (["ClassesAtSource", "ClassesAtData"].map codeOf)
def selected (i : Nat) := Nat.beq i place

theorem cover : LogicRange.Covers selected start entries where
  read := by kernel_reflexivity
  only := by kernel_reflexivity

theorem edition_arity : H "Edition" = some 0 := by decide +kernel
abbrev edition {V : Type} : Ty H V := .con "Edition" [] edition_arity

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  (X : Places V) (M : Places B.Names)

def tag : Revision → T B Γ edition
  | .v436 => .op (.inl ⟨.declared ⟨.inl (59 : Fin LevelAgreement.count), noSorts⟩, rfl⟩) .nil
  | .v438 => .op (.inl ⟨.declared ⟨.inl (60 : Fin LevelAgreement.count), noSorts⟩, rfl⟩) .nil

def asks (v : Revision) (l m : T B Γ lvl) : J B Γ :=
  ⟨⟨.inl (⟨place, by decide +kernel⟩ : Fin judgmentCount), noSorts⟩, .cons (tag v) (.cons l (.cons m .nil))⟩

def answer (v : Revision) (l : T B Γ lvl) : T B Γ lvl :=
  encode (fun _ => l) (v.quotSort (.param 0))

theorem answer_encode (f : Nat → T B Γ lvl) (v : Revision) (l : VLevel) :
    answer v (encode f l) = encode f (v.quotSort l) := by cases v <;> rfl

def expression (v : Revision) (l : Tree) : Tree :=
  write (fun _ => l) (v.quotSort (.param 0))

def spelling (v : Revision) (l m : Tree) : Tree :=
  .node (.judgment place []) (.cons 0 (.node (.operation (match v with | .v436 => 59 | .v438 => 60) []) .nil)
    (.cons 0 l (.cons 0 m .nil)))

theorem code_asks (v : Revision) (l m : T B Γ lvl) :
    codeJudgment numbers X M (plain (asks v l m)) = spelling v (tree X M l) (tree X M m) := by
  cases v <;> rfl

theorem code_answer (v : Revision) (l : T B Γ lvl) :
    tree X M (answer v l) = expression v (tree X M l) := by cases v <;> rfl

def agrees (t : Tree) : Prop := ∀ v l m, t = spelling v l m → m = expression v l

def exactAt (q : SequentCode) : Prop :=
  (∀ h ∈ q.hypotheses, agrees h) → agrees q.conclusion

theorem introductions : ∀ r ∈ entries, r.Keeps exactAt := by
  simp only [entries, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor <;> intro sorts values Δ hs _ _ v l m h <;> cases v <;>
    simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll, spelling, place, here] at h
  all_goals obtain ⟨rfl, rfl⟩ := h; rfl

theorem elsewhere {t : Tree} {i : Nat} (tagged : statedBy t = some i) (outside : selected i = false) : agrees t := by
  rintro v l m rfl
  change some place = some i at tagged
  rw [← Option.some.inj tagged] at outside
  exact False.elim (Bool.false_ne_true (outside.symm.trans (Nat.beq_refl place)))

theorem closed :
    (pageOf logicText).Closed B fun q => exactAt (codeSequent X M numbers (allProved q)) := by
  refine cover.closed X M ?_ (fun _ _ t mem yes => yes t mem)
    (fun q i tagged outside _ => elsewhere tagged outside) introductions
  rintro (⟨_ | _⟩ | _ | _) <;> decide +kernel

include X M in
theorem available {D : Query Judged B → Prop} (d : (pageOf logicText).Closed B D) (hs : Facts Judged B Γ)
    (v : Revision) (l : T B Γ lvl) : D ⟨Γ, hs, asks v l (answer v l)⟩ := by
  have kept : ∀ r ∈ entries, r.KeptBy numbers X M (Recorded D) := by
    intro r mem
    obtain ⟨s, rfl⟩ := LogicRange.site_of_code cover.read mem
    exact (kept_iff (codeOfSite logicFormers s)).mpr fun σ θ hs premises =>
      ((pageOf logicText).closed_recorded.mpr d).rule s σ θ hs premises fun _ none => (List.not_mem_nil none).elim
  have plainRules : ∀ r ∈ entries, r.isPlain = true := by decide +kernel
  have all := fun r mem => (keptBy_iff_plain (plainRules r mem)).mp (kept r mem) hs
  have variableLevel {P : List Tree → Prop} {fields : List Arity} :
      ForValues numbers X M Γ P (([], .former 1 []) :: fields) ↔
        ∀ a : T B Γ lvl, ForValues numbers X M Γ (fun us => P (tree X M a :: us)) fields :=
    forValues_cons ([], lvl)
  simp only [entries, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    true_implies, List.map_cons, List.map_nil, fieldAt, SortCode.substAll, SortCode.subst, variableLevel,
    forValues_nil, instanceOf, fill, fillFields, children, HeadCode.subst, here, Nat.reduceAdd,
    List.getElem?_cons_zero, Option.getD_some] at all
  refine (hasTree_iff (N := numbers) (X := X) (M := M) _).mp ?_
  cases v
  · exact all.1 l
  · exact all.2 l


set_option smartUnfolding false

/-- An unrelated hypothesis never supplies an alternative output for
the primitive quotient universe. -/
def separate (j : J B Γ) : Prop := numbers.judgment j.head.index ≠ place

theorem separate_agrees {j : J B Γ} (h : separate j) : agrees (codeJudgment numbers X M (plain j)) :=
  elsewhere (statedBy_code numbers X M (plain j))
    (Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e))

theorem separate_lines {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j) :
    ∀ ps q, (EqualityLaw ⊔ Lines A) ps q → separate q.conclusion := by
  rintro ps q (law | ⟨_, line⟩)
  · have quiet (c : Judgments.Claim) : numbers.judgment (.inr c) ≠ place := by
      rcases c with (⟨_ | _⟩ | _ | _) <;> decide +kernel
    cases law <;> exact quiet _
  · exact lines _ line

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

include X M in
/-- Each declaration language returns exactly the level specified by
its revision. The result is a literal term equality. -/
theorem derives_iff {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    {hs : Facts Judged B Γ} (localFacts : ∀ j ∈ hs, separate j)
    (v : Revision) (l m : T B Γ lvl) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A) ⟨Γ, hs, asks v l m⟩ ↔
      m = answer v l := by
  constructor
  · intro derived
    have right : exactAt (codeSequent X M numbers (allProved (rs := Judged) (B := B) ⟨Γ, hs, asks v l m⟩)) := by
      refine derived (fun q => exactAt (codeSequent X M numbers (allProved q))) ?_ ?_
      · exact (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
          (((pageOf logicText).closed_logic B C _).mpr (closed X M))
      · intro ps q rule _ _
        exact separate_agrees X M (separate_lines lines ps q rule)
    have ok : ∀ t ∈ LevelAgreement.written X M hs, agrees t := by
      intro t mem
      obtain ⟨_, a, rfl⟩ := List.mem_map.mp mem
      obtain ⟨j, b, rfl⟩ := List.mem_map.mp a
      exact separate_agrees X M (localFacts j b)
    have same := right ok v _ _ (code_asks X M v l m)
    exact (coding numbers X M).tree_injective (same.trans (code_answer X M v l).symm)
  · rintro rfl D under _
    exact available X M (((pageOf logicText).closed_logic B C D).mp
      ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mpr under)) hs v l

include X M in
theorem specification {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    {hs : Facts Judged B Γ} (localFacts : ∀ j ∈ hs, separate j)
    (v : Revision) (f : Nat → T B Γ lvl) (l : VLevel) (out : T B Γ lvl) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, asks v (encode f l) out⟩ ↔ out = encode f (v.quotSort l) := by
  rw [derives_iff X M C lines localFacts, answer_encode]

include X M in
/-- The two revisions do not make the same declaration at Prop.
Even the expression max 0 0, whose value is zero, cannot be written
in place of zero in the earlier primitive declaration. -/
theorem controls {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    {hs : Facts Judged B Γ} (localFacts : ∀ j ∈ hs, separate j) :
    let f : Nat → T B Γ lvl := fun _ => LevelAgreement.zero
    let atLevel := fun v l =>
      DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
        ⟨Γ, hs, asks v (encode f .zero) (encode f l)⟩
    atLevel .v436 .zero ∧ ¬ atLevel .v436 (.max .zero .zero) ∧
      atLevel .v438 (.max (.succ .zero) .zero) ∧ ¬ atLevel .v438 .zero := by
  dsimp only
  simp only [specification X M C lines localFacts]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro same
    have eq := congrArg (tree X M) same
    rw [LevelAgreement.tree_encode, LevelAgreement.tree_encode] at eq
    cases eq
  · intro same
    have eq := congrArg (tree X M) same
    rw [LevelAgreement.tree_encode, LevelAgreement.tree_encode] at eq
    cases eq

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAgreement
