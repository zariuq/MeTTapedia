module

public import Mettapedia.Languages.Lean.Spec.LevelJoins
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LogicRange
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
import all Init.Data.Repr
import all Lean.Level

/-!
# Universe equality in the full Lean logic

The comparison here is with the universe levels of lean4lean. The language
includes the other judgments of the file, including the inductive and
quotient declarations. We isolate the introductions of level equality in
that language, with all their binders, and interpret the declared parameters
as independent natural numbers.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelAgreement

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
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
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

def isEquation (i : Nat) : Bool := Nat.beq i equalAt

/-- All fifteen level inferences, including the two premises under the zero
and successor cases, are read from the original logic. -/
def portion (k : Nat) : Bool :=
  codedFrom codeOfReading (14 + k * 5) ((equations.drop (k * 5)).take 5)

kernel_checks portions : portion below 3

theorem cover : Covers isEquation 14 equations where
  read := codedFrom_portions 5 3 (by decide +kernel) portions
  only := by kernel_reflexivity

theorem known : signature.operations.take 4 = levelOperations := by kernel_reflexivity

theorem other {t : Tree} {i : Nat} (tag : statedBy t = some i) (outside : isEquation i = false) (ρ : Nat → Nat) :
    HoldsAt ρ t := by
  unfold HoldsAt
  split
  · intro eq
    subst_vars
    simp [statedBy] at tag
    simp [isEquation, ← tag] at outside
  · trivial

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  (X : Places V) (M : Places B.Names) {Γ : List (Ty H V)}

/-- In particular, adding other kinds of declarations cannot license
a new level equation through any of the other introductions. -/
theorem valid_closed :
    (pageOf logicText).Closed B fun q => Valid (codeSequent X M numbers (allProved q)) := by
  refine cover.closed X M ?_ (fun _ _ t mem ρ given => given t mem)
    (fun q i tag outside ρ _ => other tag outside ρ) equations_keep
  rintro (⟨_ | _⟩ | _ | _) <;> decide +kernel

theorem level_arity : H "Level" = some 0 := by decide +kernel
abbrev lvl : Ty H V := .con "Level" [] level_arity
abbrev count : Nat := evaluated% logicText.constructors.length

def zero : T B Γ lvl :=
  .op (.inl ⟨.declared ⟨.inl (0 : Fin count), noSorts⟩, rfl⟩) .nil

def encode (f : Nat → T B Γ lvl) : VLevel → T B Γ lvl
  | .zero => zero
  | .param i => f i
  | .succ l => .op (.inl ⟨.declared ⟨.inl (1 : Fin count), noSorts⟩, rfl⟩) (.cons (encode f l) .nil)
  | .max l m => .op (.inl ⟨.declared ⟨.inl (2 : Fin count), noSorts⟩, rfl⟩)
      (.cons (encode f l) (.cons (encode f m) .nil))
  | .imax l m => .op (.inl ⟨.declared ⟨.inl (3 : Fin count), noSorts⟩, rfl⟩)
      (.cons (encode f l) (.cons (encode f m) .nil))

def equation (a b : T B Γ lvl) : J B Γ :=
  ⟨⟨.inl (2 : Fin judgmentCount), noSorts⟩, .cons a (.cons b .nil)⟩

abbrev tree (a : T B Γ lvl) : Tree := (coding numbers X M).tree a

theorem tree_encode (f : Nat → T B Γ lvl) :
    ∀ l, tree X M (encode f l) = write (fun i => tree X M (f i)) l
  | .zero => rfl
  | .param _ => rfl
  | .succ l => by
    change SignatureIndexedABT.Term.node _ (.cons 0 (tree X M (encode f l)) .nil) = _
    rw [tree_encode]
    rfl
  | .max l m => by
    change SignatureIndexedABT.Term.node _ (.cons 0 (tree X M (encode f l))
      (.cons 0 (tree X M (encode f m)) .nil)) = _
    rw [tree_encode, tree_encode]
    rfl
  | .imax l m => by
    change SignatureIndexedABT.Term.node _ (.cons 0 (tree X M (encode f l))
      (.cons 0 (tree X M (encode f m)) .nil)) = _
    rw [tree_encode, tree_encode]
    rfl

theorem code_equation (a b : T B Γ lvl) :
    codeJudgment numbers X M (plain (equation a b)) = equal (tree X M a) (tree X M b) := rfl


/-! ## Declared parameters, under any local binders -/

def context (Δ : List (Ty H V)) (U : Nat) := Δ ++ List.replicate U (lvl (V := V))

theorem variable_exists (Δ : List (Ty H V)) {U i : Nat} (hi : i < U) :
    ∃ t : T B (context Δ U) lvl, tree X M t = .idx (Δ.length + i) := by
  obtain ⟨x, e⟩ := (coding numbers X M).exists_variable (s := lvl) (Γ := context Δ U)
    (i := Δ.length + i) (by
      rw [List.getElem?_map, context, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [hi])
  exact ⟨.var x, congrArg SignatureIndexedABT.Term.idx e⟩

/-- A total substitution for use in structural recursion. A well-scoped
level only consults the first U entries. -/
noncomputable def parameters (Δ : List (Ty H V)) (U i : Nat) : T B (context Δ U) lvl :=
  if hi : i < U then (variable_exists X M Δ hi).choose else zero

def positions (k U i : Nat) : Tree :=
  if i < U then .idx (k + i) else .node (.operation 0 []) .nil

theorem code_parameter (Δ : List (Ty H V)) (U i : Nat) :
    tree X M (parameters X M Δ U i) = positions Δ.length U i := by
  unfold parameters positions
  split
  · exact (variable_exists X M Δ ‹i < U›).choose_spec
  · rfl

noncomputable def hypotheses (Δ : List (Ty H V)) (U : Nat) : Facts Judged B (context Δ U) :=
  (List.range U).map fun i => equation (parameters X M Δ U i) (parameters X M Δ U i)

abbrev written (hs : Facts Judged B Γ) := (hs.map plain).map (codeJudgment numbers X M)

theorem code_hypotheses (Δ : List (Ty H V)) (U : Nat) :
    written X M (hypotheses X M Δ U) = (List.range U).map fun i =>
      equal (positions Δ.length U i) (positions Δ.length U i) := by
  simp only [written, hypotheses, List.map_map, Function.comp_def, code_equation, code_parameter]

/-- At every valuation the represented level has the value assigned by
lean4lean, independently of the number of surrounding term binders. -/
theorem evaluation (k U : Nat) (ρ : List Nat) :
    ∀ l : VLevel, l.WF U → value (fun i => ρ.getD (i - k) 0) (write (positions k U) l) = l.eval ρ
  | .zero, _ => rfl
  | .param i, hi => by
    change i < U at hi
    simp only [write, positions, ite_eq_left hi, value, Nat.add_sub_cancel_left]
    rfl
  | .succ l, h => congrArg (· + 1) (evaluation k U ρ l h)
  | .max l m, h => congrArg₂ Nat.max (evaluation k U ρ l h.1) (evaluation k U ρ m h.2)
  | .imax l m, h => congrArg₂ Lean.Nat.imax (evaluation k U ρ l h.1) (evaluation k U ρ m h.2)

variable {D : Query Judged B → Prop}

theorem zero_always (closed : (pageOf logicText).Closed B D) (Γ : List SortCode) (hs : List Tree) :
    InNumbers X M numbers (Recorded D)
      ⟨Γ, hs, equal (.node (.operation 0 []) .nil) (.node (.operation 0 []) .nil)⟩ := by
  have z := cover.available X M closed (evaluated% (codeOf "Zero")) (by decide +kernel)
  exact z Γ hs [] [] rfl rfl rfl (by simp)

theorem stands (closed : (pageOf logicText).Closed B D) (Δ : List (Ty H V)) (U : Nat)
    (hs : Facts Judged B (context Δ U)) (i : Nat) :
    Stands signature (environment X M) (InNumbers X M numbers (Recorded D))
      ((context Δ U).map (codeTy numbers.formers X.number)) (written X M (hypotheses X M Δ U ++ hs))
      (positions Δ.length U i) where
  sorted := by
    unfold positions
    split
    · unfold SignatureIndexedABT.Term.sorted
      rw [List.getElem?_map, context, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [List.getElem?_replicate, Nat.add_sub_cancel_left, ite_eq_left ‹i < U›]
      rfl
    · unfold SignatureIndexedABT.Term.sorted
      rw [(arityOf_level known).1]
      rfl
  same Γ is := by
    by_cases inside : i < U
    · refine assumed X M closed _ _ _ (List.mem_append_right _ (List.mem_map_of_mem ?_))
      have init : written X M (hypotheses X M Δ U ++ hs) =
          written X M (hypotheses X M Δ U) ++ written X M hs := by simp only [written, List.map_append]
      rw [init, code_hypotheses]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr inside))
    · simp only [positions, ite_eq_right inside]
      exact zero_always X M closed _ _


/-! ## Exact agreement with level comparison -/

noncomputable def goal (Δ : List (Ty H V)) (U : Nat) (l m : VLevel) : J B (context Δ U) :=
  equation (encode (parameters X M Δ U) l) (encode (parameters X M Δ U) m)

theorem code_goal (Δ : List (Ty H V)) (U : Nat) (l m : VLevel) :
    codeJudgment numbers X M (plain (goal X M Δ U l m)) =
      equal (write (positions Δ.length U) l) (write (positions Δ.length U) m) := by
  simp only [goal, code_equation, tree_encode, code_parameter]

theorem closed_of_equal (closed : (pageOf logicText).Closed B D) (Δ : List (Ty H V)) {U : Nat}
    (hs : Facts Judged B (context Δ U)) {l m : VLevel} (same : LevelInferences.Equal U l m) :
    D ⟨context Δ U, hypotheses X M Δ U ++ hs, goal X M Δ U l m⟩ := by
  apply (hasTree_iff (N := numbers) (X := X) (M := M) _).mp
  rw [code_goal]
  refine (inNumbers_recorded (N := numbers) (X := X) (M := M) (D := D)
    (hs := hypotheses X M Δ U ++ hs) _).mp ?_
  exact derived_of_equal (cover.available X M closed) (assumed X M closed) known same (stands X M closed Δ U hs)

set_option smartUnfolding false

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

theorem derives_of_equal {I : Instances Judged B} (Δ : List (Ty H V)) {U : Nat}
    (hs : Facts Judged B (context Δ U)) {l m : VLevel} (same : LevelInferences.Equal U l m) :
    DerivesWith (reconstructed logicText) B C I
      ⟨context Δ U, hypotheses X M Δ U ++ hs, goal X M Δ U l m⟩ := by
  intro D closed _
  exact closed_of_equal X M (((pageOf logicText).closed_logic B C D).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mpr closed)) Δ hs same

/-- A new assumption about terms, constants or declarations introduces no
new equation of universe levels. -/
def separate (j : J B Γ) : Prop := numbers.judgment j.head.index ≠ equalAt

omit [DecidableEq V] in
theorem separate_holds {j : J B Γ} (away : separate j) (ρ : Nat → Nat) :
    HoldsAt ρ (codeJudgment numbers X M (plain j)) :=
  other (statedBy_code numbers X M (plain j))
    (Bool.eq_false_iff.mpr fun h => away (Nat.eq_of_beq_eq_true h)) ρ

omit [DecidableEq V] in
theorem separate_lines {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j) :
    ∀ ps q, (EqualityLaw ⊔ Lines A) ps q → separate q.conclusion := by
  rintro ps q (law | ⟨_, line⟩)
  · have quiet (c : Judgments.Claim) : numbers.judgment (.inr c) ≠ equalAt := by
      rcases c with (⟨_ | _⟩ | _ | _) <;> decide +kernel
    cases law <;> exact quiet _
  · exact lines _ line

/-- Necessity allows arbitrary term binders and local declarations.
Only nontrivial extra equations between levels are excluded. -/
theorem equal_of_derives {I : Instances Judged B}
    (extra : ∀ ps q, I ps q → separate q.conclusion)
    (Δ : List (Ty H V)) {U : Nat} {hs : Facts Judged B (context Δ U)}
    (localFacts : ∀ j ∈ hs, separate j)
    {l m : VLevel} (hl : l.WF U) (hm : m.WF U)
    (derived : DerivesWith (reconstructed logicText) B C I
      ⟨context Δ U, hypotheses X M Δ U ++ hs, goal X M Δ U l m⟩) :
    l ≈ m := by
  have valid : Valid (codeSequent X M numbers
      (allProved (rs := Judged) (B := B) ⟨context Δ U, hypotheses X M Δ U ++ hs, goal X M Δ U l m⟩)) := by
    refine derived (fun q => Valid (codeSequent X M numbers (allProved q))) ?_ ?_
    · exact (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
        (((pageOf logicText).closed_logic B C _).mpr (valid_closed X M))
    · intro ps q rule _ ρ _
      exact separate_holds X M (extra ps q rule) ρ
  apply VLevel.equiv_def.mpr
  intro ρ
  let σ : Nat → Nat := fun i => ρ.getD (i - Δ.length) 0
  have holds : ∀ h ∈ written X M (hypotheses X M Δ U ++ hs), HoldsAt σ h := by
    have parts : written X M (hypotheses X M Δ U ++ hs) =
        written X M (hypotheses X M Δ U) ++ written X M hs := by simp only [written, List.map_append]
    rw [parts, code_hypotheses]
    rw [List.forall_mem_append]
    constructor
    · intro h mem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
      exact fun _ => rfl
    · intro h mem
      obtain ⟨mapped, given, rfl⟩ := List.mem_map.mp mem
      obtain ⟨j, inside, rfl⟩ := List.mem_map.mp given
      exact separate_holds X M (localFacts j inside) σ
  have same : HoldsAt σ (codeJudgment numbers X M (plain (goal X M Δ U l m))) := valid σ holds
  rw [code_goal] at same
  exact (evaluation Δ.length U ρ l hl).symm.trans ((same rfl).trans (evaluation Δ.length U ρ m hm))

/-- The actual judgment of the authored logic agrees in both directions
with universe equality, under independently chosen parameters. -/
theorem derives_iff {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    (Δ : List (Ty H V)) {U : Nat} {hs : Facts Judged B (context Δ U)}
    (localFacts : ∀ j ∈ hs, separate j)
    {l m : VLevel} (hl : l.WF U) (hm : m.WF U) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨context Δ U, hypotheses X M Δ U ++ hs, goal X M Δ U l m⟩ ↔ l ≈ m :=
  ⟨equal_of_derives X M C (separate_lines lines) Δ localFacts hl hm,
   fun same => derives_of_equal X M C Δ hs (LevelInferences.equal_iff.mpr ⟨hl, hm, same⟩)⟩


/-- The file may only ask about levels in the declared scope. This test
runs before constructing a term, even for a reflexive comparison. -/
noncomputable def readEquation (Δ : List (Ty H V)) (U : Nat) (l m : VLevel) :
    Option (J B (context Δ U)) :=
  if l.WF U ∧ m.WF U then some (goal X M Δ U l m) else none

/-- Agreement including scope rejection. No interpretation is assigned
to an unknown parameter. -/
theorem read_and_derive_iff {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    (Δ : List (Ty H V)) {U : Nat} {hs : Facts Judged B (context Δ U)}
    (localFacts : ∀ j ∈ hs, separate j) (l m : VLevel) :
    (∃ j, readEquation X M Δ U l m = some j ∧
        DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
          ⟨context Δ U, hypotheses X M Δ U ++ hs, j⟩) ↔ LevelInferences.Equal U l m := by
  rw [LevelInferences.equal_iff, readEquation]
  split
  · next valid =>
      simp only [Option.some.injEq, exists_eq_left', derives_iff X M C lines Δ localFacts valid.1 valid.2,
        valid.1, valid.2, true_and]
  · next invalid =>
      simp only [reduceCtorEq, false_and, exists_false, false_iff]
      exact fun h => invalid ⟨h.1, h.2.1⟩

/-- The guarded maximum shortcut and the general comparison decide the
same authored question at every budget for trying the shortcut. This
includes the failure to form the question when an index is out of scope. -/
theorem strategy_iff {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    (Δ : List (Ty H V)) {U : Nat} {hs : Facts Judged B (context Δ U)}
    (localFacts : ∀ j ∈ hs, separate j) (depth : Nat) (l m : VLevel) :
    LevelJoins.check depth U l m = true ↔
      ∃ j, readEquation X M Δ U l m = some j ∧
        DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
          ⟨context Δ U, hypotheses X M Δ U ++ hs, j⟩ :=
  (LevelJoins.check_iff _ _ _ _).trans (read_and_derive_iff X M C lines Δ localFacts l m).symm

/-- A product into Prop, two independent parameters, and a missing
parameter exercise three different outcomes at the same interface. -/
theorem controls (Δ : List (Ty H V)) :
    DerivesWith (reconstructed logicText) B C EqualityLaw
      ⟨context Δ 1, hypotheses X M Δ 1, goal X M Δ 1 (.imax (.param 0) .zero) .zero⟩ ∧
    ¬ DerivesWith (reconstructed logicText) B C EqualityLaw
      ⟨context Δ 2, hypotheses X M Δ 2, goal X M Δ 2 (.imax (.param 0) (.param 1)) (.max (.param 0) (.param 1))⟩ ∧
    readEquation X M Δ 1 (.param 1) (.param 1) = none := by
  refine ⟨?_, ?_, by rw [readEquation, ite_eq_right (by decide)]⟩
  · simpa only [List.append_nil] using derives_of_equal X M C (I := EqualityLaw) Δ []
      LevelInferences.controls.2.1
  · have quiet : ∀ ps q, (EqualityLaw : Instances Judged B) ps q → separate q.conclusion :=
      fun ps q rule => separate_lines (A := fun _ => False) (fun _ no => no.elim) ps q (.inl rule)
    intro bad
    exact LevelInferences.controls.2.2.1 (LevelInferences.equal_iff.mpr ⟨by decide, by decide,
      equal_of_derives X M C quiet Δ (U := 2) (l := .imax (.param 0) (.param 1))
        (m := .max (.param 0) (.param 1)) (hs := []) (fun _ no => nomatch no) (by decide) (by decide)
        (by simpa only [List.append_nil] using bad)⟩)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelAgreement
