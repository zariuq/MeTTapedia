module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource.Lines
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Inferences
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.KernelAnswers
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Files
import all Init.Data.Repr

/-!
# What Megalodon's kernel checks is a theorem of its logic

`Declared` is what a file of Megalodon declares: constants with their sorts, definitions, and formulas that it takes as
axioms or has proved. Constants and formulas can have sort parameters.

For the logic a definition is the equation `c == t`, and an axiom or a proved formula `p` is `theorem(p)`, both at every
choice of sorts (`Declared.Says`). The kernel is told more, and in its own vocabulary: `stands(c, t)` and
`height(c, h)`, and for every formula a new proof `k` with `shown(k, p)`, at every choice of its sorts
(`Declared.Told`).

* `Declared.theorem_of_checked`: if the kernel's page derives `checks(d, p)` from what it is told of a file, then the
  logic derives `theorem(p)` from what the file says. `theorem_at_of_checked` says the same of a formula with sort
  parameters.
* `Declared.file_proved`: let the kernel check each theorem of a file when it has been told what stands before it. Then
  the logic derives every theorem of the file, at all sorts for its parameters, from the definitions and the axioms
  alone.

The sorts `Height` and `Proof` are not sorts of the logic. For the proof they go to the sort `Fun(Prop, Prop)`, and
every operation and name of these sorts goes to the function `fun p => p`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations (withRules definition_holds Answers answers_closed answers_of_lines derived_iff)
open FamilyFormation (DerivesWith EqualityLaw reconstructed equation)
open FamilyFormation.WrittenOut (T)

/-! ## Files -/

/-- **What a file of Megalodon declares.** -/
structure Declared where
  constants : Constants MegalodonLogicSource.H
  /-- The definitions, the constant that each of them defines, and its value. -/
  Definition : Type
  name : Definition → constants.Name
  value : ∀ d, MegalodonLogicSource.T (constants.frame (MegalodonLogicSource.Terms []) (constants.Parameters (name d)))
    [] (constants.sort (name d))
  /-- The axioms and the proved theorems, their sort parameters, and their formulas. -/
  Known : Type
  Parameters : Known → Type
  formula : ∀ k, MegalodonLogicSource.T (constants.frame (MegalodonLogicSource.Terms []) (Parameters k)) []
    MegalodonLogicSource.prop

namespace Declared

section
variable (F : Declared)

/-- The constants of the file as names, at all sorts of the logic. -/
abbrev frame (V : Type) : Frame (Constructor.signature (MegalodonLogicSource.Terms []) V) :=
  F.constants.frame (MegalodonLogicSource.Terms []) V

/-- **What a file says in the logic**: every definition as an equation, every known formula as a theorem, at every
choice of sorts. -/
inductive Says (V : Type) : ClosedJudgment MegalodonLogicSource.Judged (F.frame V) → Prop
  | definition (d : F.Definition) (σ : F.constants.Parameters (F.name d) → Ty MegalodonLogicSource.H V) :
      Says V (equation (js := MegalodonLogicSource.judgments)
        (F.constants.constant (MegalodonLogicSource.Terms []) (F.name d) σ) (F.constants.term σ (F.value d)))
  | known (k : F.Known) (σ : F.Parameters k → Ty MegalodonLogicSource.H V) :
      Says V (MegalodonLogicSource.«theorem» (F.constants.term σ (F.formula k)))

/-- A name for every known formula, at every choice of its sorts: a proof of it. -/
abbrev names : Constants K := ⟨F.Known, F.Parameters, fun _ => proofs⟩

/-- The constants and the proofs as names for the kernel, at all sorts of the kernel. -/
abbrev kernelFrame (V : Type) : Frame (Constructor.signature Terms V) :=
  ((F.constants.weaken extends_logic).beside F.names).frame Terms V
end

section
variable {F : Declared} {U V : Type}

/-- A constant for the kernel. -/
abbrev constant (c : F.constants.Name) (σ : F.constants.Parameters c → Ty K V) :
    T (F.kernelFrame V) [] (((F.constants.sort c).weaken extends_logic).subst σ) :=
  ((F.constants.weaken extends_logic).beside F.names).constant Terms (.inl c) σ

/-- The proof that stands for a known formula. -/
abbrev proof (k : F.Known) (σ : F.Parameters k → Ty K V) : T (F.kernelFrame V) [] proofs :=
  ((F.constants.weaken extends_logic).beside F.names).constant Terms (.inr k) σ

/-- A term of the logic over the constants of the file, for the kernel. -/
abbrev read (σ : U → Ty K V) {a : Ty MegalodonLogicSource.H U} (t : MegalodonLogicSource.T (F.frame U) [] a) :
    T (F.kernelFrame V) [] ((a.weaken extends_logic).subst σ) :=
  F.constants.termIn logic.withSplices F.names σ t
end

section
variable (F : Declared)

/-- **What the kernel is told of a file**: the definitions with their heights, and for every known formula a proof, at
every choice of sorts. A height is a hint and can be any. -/
inductive Told (V : Type) : ClosedJudgment Judged (F.kernelFrame V) → Prop
  | definition (d : F.Definition) (σ : F.constants.Parameters (F.name d) → Ty K V) :
      Told V (stands (constant (F.name d) σ) (read σ (F.value d)))
  | height (c : F.constants.Name) (σ : F.constants.Parameters c → Ty K V) (h : T (F.kernelFrame V) [] heights) :
      Told V (height (constant c σ) h)
  | known (k : F.Known) (σ : F.Parameters k → Ty K V) : Told V (shown (proof k σ) (read σ (F.formula k)))

set_option smartUnfolding false in
/-- The file over the page of the logic. -/
def file : File (MegalodonLogicSource.Terms []) (JudgmentsWithProofs.table
    (declared MegalodonLogicSource.signature.judgments) (claims MegalodonLogicSource.H)) where
  constants := F.constants
  Line := F.Definition ⊕ F.Known
  Parameters := Sum.elim (fun d => F.constants.Parameters (F.name d)) F.Parameters
  statement
    | .inl d => equation (js := MegalodonLogicSource.judgments)
        (F.constants.itself (MegalodonLogicSource.Terms []) (F.name d)) (F.value d)
    | .inr k => MegalodonLogicSource.«theorem» (F.formula k)
end

variable {F : Declared} {U V : Type}

theorem at_equation (σ : U → Ty MegalodonLogicSource.H V) {a : Ty MegalodonLogicSource.H U}
    (l r : MegalodonLogicSource.T (F.frame U) [] a) :
    F.constants.at σ (equation (js := MegalodonLogicSource.judgments) l r) =
      equation (js := MegalodonLogicSource.judgments) (F.constants.term σ l) (F.constants.term σ r) := by
  kernel_rfl

theorem at_theorem (σ : U → Ty MegalodonLogicSource.H V)
    (p : MegalodonLogicSource.T (F.frame U) [] MegalodonLogicSource.prop) :
    F.constants.at σ (MegalodonLogicSource.«theorem» p) = MegalodonLogicSource.«theorem» (F.constants.term σ p) :=
  .trans (by kernel_rfl)
    (MegalodonLogicSource.theoremAt_eq (Ty.subst σ ∘ MegalodonLogicSource.sortsAt [] [] rfl) (F.constants.term σ p))

set_option smartUnfolding false in
/-- What the file says as a file over the page of the logic. -/
theorem lines_file : F.file.lines V = F.Says V := by
  funext j
  refine propext ⟨?_, ?_⟩
  · rintro ⟨d | k, σ, rfl⟩
    · refine cast (congrArg (F.Says V) ?_) (Says.definition (F := F) d σ)
      exact .trans (congrArg (equation (js := MegalodonLogicSource.judgments) · _)
        (F.constants.term_itself (F.name d) σ).symm) (at_equation (F := F) σ _ _).symm
    · exact cast (congrArg (F.Says V) (at_theorem (F := F) σ _).symm) (Says.known (F := F) k σ)
  · rintro (⟨d, σ⟩ | ⟨k, σ⟩)
    · refine ⟨.inl d, σ, .trans (at_equation (F := F) σ _ _) ?_⟩
      exact congrArg (equation (js := MegalodonLogicSource.judgments) · _) (F.constants.term_itself (F.name d) σ)
    · exact ⟨.inr k, σ, at_theorem (F := F) σ _⟩

/-! ## What the kernel is told follows from what the file says -/

/-- The judgments of the logic with the sorts of the kernel. -/
abbrev Said : Schemes K Relation :=
  JudgmentsWithProofs.table (weakened extends_logic (declared MegalodonLogicSource.signature.judgments)) (claims K)

set_option smartUnfolding false in
/-- The judgments of the logic on the kernel's page. -/
abbrev spoken : TableMap Terms Said (JudgmentsWithProofs.table (declared kernel.judgments) (claims K)) :=
  logic.declared.withTests (claims K)

/-- A closed judgment about the constants of a file, in the vocabulary of the kernel. -/
abbrev inKernel (σ : U → Ty K V) (j : ClosedJudgment (JudgmentsWithProofs.table
    (declared MegalodonLogicSource.signature.judgments) (claims MegalodonLogicSource.H)) (F.frame U)) :
    ClosedJudgment Said (F.kernelFrame V) :=
  F.constants.within logic.withSplices (both extends_logic _ _) F.names σ j

set_option smartUnfolding false in
theorem spoken_equation (σ : U → Ty K V) {a : Ty MegalodonLogicSource.H U}
    (l r : MegalodonLogicSource.T (F.frame U) [] a) :
    spoken.judgment (inKernel σ (equation (js := MegalodonLogicSource.judgments) l r)) =
      equation (js := kernel.judgments) (read σ l) (read σ r) := by
  kernel_rfl

set_option smartUnfolding false in
theorem spoken_theorem (σ : U → Ty K V) (p : MegalodonLogicSource.T (F.frame U) [] MegalodonLogicSource.prop) :
    spoken.judgment (inKernel σ (MegalodonLogicSource.«theorem» p)) = «theorem» (read σ p) :=
  .trans (by kernel_rfl) (theorem_eq
    (fun x => ((MegalodonLogicSource.sortsAt [] [] rfl x).weaken extends_logic).subst σ) (p := read σ p) rfl)

set_option smartUnfolding false in
theorem spoken_definition (d : F.Definition) (σ : F.constants.Parameters (F.name d) → Ty K V) :
    spoken.judgment (inKernel σ (equation (js := MegalodonLogicSource.judgments)
      (F.constants.itself (MegalodonLogicSource.Terms []) (F.name d)) (F.value d))) =
      equation (js := kernel.judgments) (constant (F.name d) σ) (read σ (F.value d)) :=
  (spoken_equation σ _ _).trans (congrArg (equation (js := kernel.judgments) · (read σ (F.value d)))
    (F.constants.termIn_itself logic.withSplices F.names (F.name d) σ))

/-- The lines of the file in the vocabulary of the kernel. -/
abbrev Spoken (F : Declared) (V : Type) : ClosedJudgment Said (F.kernelFrame V) → Prop :=
  F.file.linesIn logic.withSplices (both extends_logic _ _) F.names V

theorem meanings_fit : fits (withRules kernel meanings) = true := by kernel_reflexivity

set_option smartUnfolding false in
/-- **What the kernel is told follows from what the file says**, by what the judgments mean. -/
theorem told_follows [DecidableEq V] {j : ClosedJudgment Judged (F.kernelFrame V)} (told : F.Told V j) :
    logic.Follows meanings (F.Spoken V) ⟨[], [], j⟩ := by
  obtain ⟨C⟩ := exists_interpretation (F.kernelFrame V)
  intro D hold
  have line (i) (there : F.Spoken V i) : D ⟨[], [], spoken.judgment i⟩ :=
    line_holds ((FamilyFormation.Instances.holds_sup _ _ _).mp hold.further).2 ⟨i, there, rfl⟩
  cases told with
  | definition d σ =>
      refine stands_of_equal [] (definition_holds hold meanings_fit meanings_accepted C
        (List.mem_of_getElem? defStands_found)) _ _ ?_
      exact cast (congrArg (fun j => D ⟨[], [], j⟩) (spoken_definition d σ)) (line _ ⟨.inl d, σ, rfl⟩)
  | height c σ h =>
      exact height_stands [] (definition_holds hold meanings_fit meanings_accepted C
        (List.mem_of_getElem? defHeight_found)) _ _
  | known k σ =>
      refine shown_of_theorem [] (definition_holds hold meanings_fit meanings_accepted C
        (List.mem_of_getElem? defShown_found)) _ _ ?_
      exact cast (congrArg (fun j => D ⟨[], [], j⟩) (spoken_theorem σ (F.formula k))) (line _ ⟨.inr k, σ, rfl⟩)

/-! ## The way back -/

/-- `Height` and `Proof` go to the sort of the functions from formulas to formulas. -/
abbrev wayBack (V : Type) : Retraction extends_logic V :=
  .onto extends_logic (MegalodonLogicSource.fn MegalodonLogicSource.prop MegalodonLogicSource.prop)

/-- The function that takes every formula to itself. -/
def unchanged : MegalodonLogicSource.T (F.frame V) []
    (MegalodonLogicSource.fn MegalodonLogicSource.prop MegalodonLogicSource.prop) :=
  MegalodonLogicSource.Lam (.var .zero)

theorem height_goes : (wayBack V).back heights =
    MegalodonLogicSource.fn MegalodonLogicSource.prop MegalodonLogicSource.prop :=
  Retraction.onto_new extends_logic _ (by decide +kernel) height_arity

theorem proof_goes : (wayBack V).back proofs =
    MegalodonLogicSource.fn MegalodonLogicSource.prop MegalodonLogicSource.prop :=
  Retraction.onto_new extends_logic _ (by decide +kernel) proof_arity

/-- Every operation that the logic does not have makes a height or a proof. -/
theorem new_goes {o : Constructor.Operator Terms V}
    (new : (wayBack V).operator logic.withSplices o = none) : (wayBack V).back o.result =
      MegalodonLogicSource.fn MegalodonLogicSource.prop MegalodonLogicSource.prop := by
  obtain ⟨i, τ, rfl, none⟩ := (wayBack V).operator_none new
  match i with
  | .inr s => exact (none (.inr s) rfl).elim
  | .inl ⟨k, bound⟩ =>
      have count : kernel.constructors.length = 10 := by kernel_reflexivity
      by_cases old : k < 4
      · exact (none (.inl ⟨k, old⟩) rfl).elim
      · have few : k < 10 := count ▸ bound
        have cases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
        rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
        · exact .trans (by kernel_rfl) height_goes
        · exact .trans (by kernel_rfl) height_goes
        · exact .trans (by kernel_rfl) proof_goes
        · exact .trans (by kernel_rfl) proof_goes
        · exact .trans (by kernel_rfl) proof_goes
        · exact .trans (by kernel_rfl) proof_goes

/-- Every operation of the kernel goes to the function that takes every formula to itself. -/
def ground : Replacements logic.withSplices (wayBack V) (F.frame V) := fun _ new =>
  CommonABT.castSort (new_goes new).symm unchanged

/-- And so does every proof that the file names. -/
def groundProof (k : F.names.Name) (τ : F.names.Parameters k → Ty K V) :
    MegalodonLogicSource.T (F.frame V) [] ((wayBack V).back ((F.names.sort k).subst τ)) :=
  CommonABT.castSort (proof_goes (V := V)).symm unchanged

/-! ## The theorem -/

theorem logic_fits : fits MegalodonLogicSource.signature = true := by kernel_reflexivity

section
variable [DecidableEq V]

set_option smartUnfolding false in
/-- **What follows from a file at some sorts for the parameters of a formula, the logic proves** at the sorts to which
they go. The sorts of the logic go to themselves. -/
theorem theorem_at_of_follows (C₀ : GuardedPremises.Interpretation (F.frame V)) (σ : U → Ty K V)
    (p : MegalodonLogicSource.T (F.frame U) [] MegalodonLogicSource.prop)
    (follows : logic.Follows meanings (F.Spoken V) ⟨[], [], «theorem» (read σ p)⟩) :
    DerivesWith (reconstructed MegalodonLogicSource.signature) (F.frame V) C₀ (EqualityLaw ⊔ Lines (F.Says V))
      ⟨[], [], MegalodonLogicSource.«theorem» (F.constants.term ((wayBack V).back ∘ σ) p)⟩ := by
  obtain ⟨C⟩ := exists_interpretation (F.kernelFrame V)
  have inLogic := kernel_sound.defines.derived_of_follows (A := F.Spoken V) C
    (q := ⟨[], [], inKernel σ (MegalodonLogicSource.«theorem» p)⟩)
    (cast (congrArg (fun j => logic.Follows meanings (F.Spoken V) ⟨[], [], j⟩) (spoken_theorem σ p).symm) follows)
  have back := (derived_iff logic_fits C₀ _).mp (F.file.derivesWith_back logic.withSplices (wayBack V) F.names ground
    groundProof (pageOf MegalodonLogicSource.signature) (C := C₀) (equality_back _ _ _ _) σ _ inLogic)
  rw [lines_file] at back
  exact cast (congrArg (fun j => DerivesWith (reconstructed MegalodonLogicSource.signature) (F.frame V) C₀
    (EqualityLaw ⊔ Lines (F.Says V)) ⟨[], [], j⟩) (at_theorem ((wayBack V).back ∘ σ) p)) back

set_option smartUnfolding false in
/-- **A formula that follows from a file is a theorem of the logic**, from what the file says. -/
theorem theorem_of_follows (C₀ : GuardedPremises.Interpretation (F.frame V))
    (p : MegalodonLogicSource.T (F.frame V) [] MegalodonLogicSource.prop)
    (follows : logic.Follows meanings (F.Spoken V) ⟨[], [], «theorem» (read Ty.param p)⟩) :
    DerivesWith (reconstructed MegalodonLogicSource.signature) (F.frame V) C₀ (EqualityLaw ⊔ Lines (F.Says V))
      ⟨[], [], MegalodonLogicSource.«theorem» p⟩ := by
  have proved := theorem_at_of_follows C₀ Ty.param p follows
  rw [show (wayBack V).back ∘ Ty.param = Ty.param from funext (wayBack V).param, F.constants.term_param] at proved
  exact proved

variable {C : GuardedPremises.Interpretation (F.kernelFrame V)}

set_option smartUnfolding false in
/-- **What the kernel's page derives from what it is told of a file, follows from the file.** -/
theorem follows_of_told {q : Query Judged (F.kernelFrame V)}
    (derived : DerivesWith (reconstructed kernel) (F.kernelFrame V) C (EqualityLaw ⊔ Lines (F.Told V)) q) :
    logic.Follows meanings (F.Spoken V) q :=
  kernel_sound.follows (by rintro _ ⟨j, told, rfl⟩; exact told_follows told) (answers_of_lines derived)

set_option smartUnfolding false in
/-- What the kernel's page checks, it derives as a theorem. -/
theorem derived_of_checked {a : Query Judged (F.kernelFrame V) → Prop} {p : T (F.kernelFrame V) [] prop}
    {d : T (F.kernelFrame V) [] proofs} (checked : Answers kernel C a ⟨[], [], checks d p⟩) :
    Answers kernel C a ⟨[], [], «theorem» p⟩ :=
  theorem_of_checks [] (answers_closed kernel_accepted (List.mem_of_getElem? meansChecks_found)) d p checked

set_option smartUnfolding false in
/-- **What the kernel checks at some sorts for the parameters of a formula, the logic proves** at the sorts to which
they go. -/
theorem theorem_at_of_checked (C₀ : GuardedPremises.Interpretation (F.frame V)) (σ : U → Ty K V)
    (p : MegalodonLogicSource.T (F.frame U) [] MegalodonLogicSource.prop) (d : T (F.kernelFrame V) [] proofs)
    (checked : DerivesWith (reconstructed kernel) (F.kernelFrame V) C (EqualityLaw ⊔ Lines (F.Told V))
      ⟨[], [], checks d (read σ p)⟩) :
    DerivesWith (reconstructed MegalodonLogicSource.signature) (F.frame V) C₀ (EqualityLaw ⊔ Lines (F.Says V))
      ⟨[], [], MegalodonLogicSource.«theorem» (F.constants.term ((wayBack V).back ∘ σ) p)⟩ :=
  theorem_at_of_follows C₀ σ p (kernel_sound.follows (by rintro _ ⟨j, told, rfl⟩; exact told_follows told)
    (derived_of_checked (answers_of_lines checked)))

set_option smartUnfolding false in
/-- **What Megalodon's kernel checks is a theorem of its logic.** Let the kernel's page derive that `d` is a proof of
the formula `p`, from what it is told of a file. Then the logic derives `p` from what the file says: from its
definitions as equations, its axioms and its proved theorems. -/
theorem theorem_of_checked (C₀ : GuardedPremises.Interpretation (F.frame V))
    (p : MegalodonLogicSource.T (F.frame V) [] MegalodonLogicSource.prop) (d : T (F.kernelFrame V) [] proofs)
    (checked : DerivesWith (reconstructed kernel) (F.kernelFrame V) C (EqualityLaw ⊔ Lines (F.Told V))
      ⟨[], [], checks d (read Ty.param p)⟩) :
    DerivesWith (reconstructed MegalodonLogicSource.signature) (F.frame V) C₀ (EqualityLaw ⊔ Lines (F.Says V))
      ⟨[], [], MegalodonLogicSource.«theorem» p⟩ :=
  theorem_of_follows C₀ p (kernel_sound.follows (by rintro _ ⟨j, told, rfl⟩; exact told_follows told)
    (derived_of_checked (answers_of_lines checked)))
end

/-! ## Files that the kernel checks theorem by theorem -/

/-- The file with some of its definitions, axioms and theorems. -/
def taking (F : Declared) (A : F.file.Line → Prop) : Declared where
  constants := F.constants
  Definition := {d // A (.inl d)}
  name d := F.name d.1
  value d := F.value d.1
  Known := {k // A (.inr k)}
  Parameters k := F.Parameters k.1
  formula k := F.formula k.1

set_option smartUnfolding false in
theorem lines_taking (F : Declared) (A : F.file.Line → Prop) (V : Type) :
    (F.file.taking A).lines V = (F.taking A).Says V := by
  rw [← lines_file (F := F.taking A)]
  funext j
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨d | k, there⟩, σ, rfl⟩
    · exact ⟨.inl ⟨d, there⟩, σ, rfl⟩
    · exact ⟨.inr ⟨k, there⟩, σ, rfl⟩
  · rintro ⟨⟨d, there⟩ | ⟨k, there⟩, σ, rfl⟩
    · exact ⟨⟨.inl d, there⟩, σ, rfl⟩
    · exact ⟨⟨.inr k, there⟩, σ, rfl⟩

set_option smartUnfolding false in
/-- **A file that the kernel checks theorem by theorem is proved in the logic.** Let every known formula be an axiom, or
have a proof that the kernel's page checks from what it is told of the definitions, axioms and theorems before it. Then
the logic derives every known formula, at all sorts for its parameters, from the definitions and the axioms alone. -/
theorem file_proved (F : Declared) [∀ d, DecidableEq (F.constants.Parameters (F.name d))]
    [∀ k, DecidableEq (F.Parameters k)] (assumed : F.Known → Prop) {before : F.file.Line → F.file.Line → Prop}
    (order : WellFounded before) (checked : ∀ k, assumed k ∨ ∃ (C : GuardedPremises.Interpretation
        ((F.taking (before · (.inr k))).kernelFrame (F.Parameters k)))
      (d : T ((F.taking (before · (.inr k))).kernelFrame (F.Parameters k)) [] proofs),
      DerivesWith (reconstructed kernel) ((F.taking (before · (.inr k))).kernelFrame (F.Parameters k)) C
        (EqualityLaw ⊔ Lines ((F.taking (before · (.inr k))).Told (F.Parameters k)))
        ⟨[], [], checks d (read (F := F.taking (before · (.inr k))) Ty.param (F.formula k))⟩)
    {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (F.frame V)) (k : F.Known)
    (σ : F.Parameters k → Ty MegalodonLogicSource.H V) :
    DerivesWith (reconstructed MegalodonLogicSource.signature) (F.frame V) C
      (EqualityLaw ⊔ Lines ((F.taking (Sum.elim (fun _ => True) assumed)).Says V))
      ⟨[], [], MegalodonLogicSource.«theorem» (F.constants.term σ (F.formula k))⟩ := by
  let _ : ∀ l, DecidableEq (F.file.Parameters l) := fun
    | .inl d => inferInstanceAs (DecidableEq (F.constants.Parameters (F.name d)))
    | .inr k => inferInstanceAs (DecidableEq (F.Parameters k))
  have split {W : Type} [DecidableEq W] (C : GuardedPremises.Interpretation (F.frame W)) (A : F.file.Line → Prop) (q) :
      DerivesWith (pageOf MegalodonLogicSource.signature).logic (F.frame W) C
        (equality.instances _ ⊔ Lines ((F.file.taking A).lines W)) q ↔
      DerivesWith (reconstructed MegalodonLogicSource.signature) (F.frame W) C
        (EqualityLaw ⊔ Lines ((F.taking A).Says W)) q := by
    rw [lines_taking]
    exact derived_iff logic_fits C q
  have made := F.file.derived_line_by_line (pageOf MegalodonLogicSource.signature) (fun _ => equality)
    (fun _ => equality_stable) (fun σ => equality_atSorts _ _ _) (Sum.elim (fun _ => True) assumed) order (by
      rintro (d | k)
      · exact .inl trivial
      · rcases checked k with assumption | ⟨C', d, checked⟩
        · exact .inl assumption
        · obtain ⟨C₀⟩ := exists_interpretation (F.frame (F.Parameters k))
          exact .inr ⟨C₀, (split C₀ _ _).mpr (theorem_of_checked (F := F.taking (before · (.inr k))) C₀
            (F.formula k) d checked)⟩) C (.inr k) σ
  exact cast (congrArg (fun j => DerivesWith (reconstructed MegalodonLogicSource.signature) (F.frame V) C
    (EqualityLaw ⊔ Lines ((F.taking (Sum.elim (fun _ => True) assumed)).Says V)) ⟨[], [], j⟩)
      (at_theorem σ (F.formula k))) ((split C _ _).mp made)

end Declared
end Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource
