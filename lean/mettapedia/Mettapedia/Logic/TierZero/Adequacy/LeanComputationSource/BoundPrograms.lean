module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundAdmission
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SelectedPrograms

/-!
# Executing the authored kernel with written arithmetic inputs

The program uses the original page. All sites other than the two comparison
shortcuts are selected verbatim. Each shortcut uses the original assignment,
ordered premises and conclusion. Its domain restricts the digit inputs and
rules out local assumptions that manufacture a predecessor or a difference.

`original` embeds a successful execution into the unmodified page, and
`certified` into the page with explicit numerical evidence. Both statements
are independent of any search order.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundEvidence

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation
open ParametricSource (objects)
open CodedDerivations
open Arithmetic (partOf kernelPlaces kernel_inside)
open Arithmetic.Kernel

theorem read_source : (readings sourceText).isOk = true := Kind.source_read text_coded.1

abbrev originalPage := selectRules sourceText kernelPlaces

theorem source_inside : ∀ i ∈ kernelPlaces, i < sourceText.rules.length := by
  rw [← same_number_of_rules]
  exact kernel_inside

theorem pair_inside : ∀ i ∈ positions, i < sourceText.rules.length :=
  fun i mem => source_inside i (within i mem)

theorem original_fits : fits (selectRules sourceText positions) = true := by kernel_reflexivity

/-- A successful reading at a selected position determines its code in the
selection. Reading the other positions only supplies the indexing invariant. -/
private theorem selected_code {H : Sorts} {d : ParametricDecode.Declarations H}
    {A : Type} [DecidableEq A] {code : Reading d → A} {places : List Nat}
    {i : Nat} {a : A} (accepted : (readings d).isOk = true) (at_pos : i ∈ places)
    (written : codedAt code i a = true) :
    a ∈ part ((found d).map code) places := by
  obtain ⟨bound, r, read, same⟩ := codedAt_iff.mp written
  have small : i < (found d).length := by rw [found_length accepted]; exact bound
  obtain ⟨_, actual⟩ := reading_found accepted (List.getElem?_eq_getElem small)
  refine List.mem_filterMap.mpr ⟨i, at_pos, ?_⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem small,
    Except.ok.inj (actual.symm.trans read), Option.map_some, same]

theorem raw_place (k : Kind) : k.raw ∈ (found (selectRules sourceText positions)).map
    (codeProved (d := selectRules sourceText positions) (js := sourceText.judgments)
      (is := (selectRules sourceText positions).rules) formers) := by
  have mapped : (found (selectRules sourceText positions)).map
      (codeProved (d := selectRules sourceText positions) (js := sourceText.judgments)
        (is := (selectRules sourceText positions).rules) formers) =
        part ((found sourceText).map (clauseOf formers)) positions :=
    codes_part read_source pair_inside formers rfl
  have site : k.place ∈ positions := by cases k <;> simp [positions]
  exact (congrArg (k.raw ∈ ·) mapped).mpr (selected_code read_source site k.as_written)

/-- Every other inference of the authored program, in the original order. -/
def ordinary : List Nat := kernelPlaces.filter fun i => !(positions.contains i)

theorem ordinary_member {i : Nat} :
    i ∈ ordinary ↔ i ∈ kernelPlaces ∧ i ≠ Kind.power.place ∧ i ≠ Kind.shift.place := by
  simp [ordinary, positions]

theorem part_congr {α : Type} {xs ys : List α} {ps : List Nat}
    (same : ∀ i ∈ ps, xs[i]? = ys[i]?) : part xs ps = part ys ps := by
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    have tail := ih (fun j m => same j (List.mem_cons_of_mem i m))
    unfold part at *
    rw [List.filterMap_cons, List.filterMap_cons, same i List.mem_cons_self, tail]

theorem ordinary_same : part sourceText.rules ordinary = part text.rules ordinary := by
  refine part_congr fun i m => ?_
  obtain ⟨mem, hp, hs⟩ := ordinary_member.mp m
  rw [List.getElem?_eq_getElem (source_inside i mem), List.getElem?_eq_getElem (kernel_inside i mem),
    Kind.same_at (source_inside i mem) hp hs]

/-- Reuse a run on a larger selection, even if the two texts differ away
from the selected positions. All extra instances need actual derivations
in the target. -/
private theorem discharge_sites {S : Sorts} {d : ParametricDecode.Declarations S}
    {rs : List (Scheme S ParametricDecode.Rule)} {selected places : List Nat}
    {V : Type} [DecidableEq V] {B : Frame (objects d V)} {C : GuardedPremises.Interpretation B}
    {I E : Instances (ParametricSource.relations d) B} {q : Query (ParametricSource.relations d) B}
    (read : (readings d).isOk = true) (bounded : ∀ i ∈ places, i < d.rules.length)
    (subset : ∀ i ∈ selected, i ∈ places) (same : part rs selected = part d.rules selected)
    (ran : Selection.Runs (withRules d rs) C selected (I ⊔ E) q)
    (realize : E.Holds (DerivesWith (reconstructed (selectRules d places)) B C I)) :
    DerivesWith (reconstructed (selectRules d places)) B C I q := by
  have execution : DerivesWith (reconstructed (withRules d (part rs selected))) B C (I ⊔ E) q :=
    (executionWith_iff _ _ _ _ _).mp ran
  rw [same] at execution
  have base := derivesWith_closed (reconstructed (selectRules d places)) B C I
  obtain ⟨assumed, holds⟩ := (closed_iff_readings (readings_part read bounded) B C _).mp base.1
  have small : ∀ i ∈ selected, i < d.rules.length := fun i m => bounded i (subset i m)
  refine execution _ ((closed_iff_readings (readings_part read small) B C _).mpr
    ⟨assumed, fun r mem => ?_⟩) ((Instances.holds_sup _ _ _).mpr ⟨base.2, realize⟩)
  obtain ⟨r, there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, m, found⟩ := List.mem_filterMap.mp there
  exact holds _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨i, subset i m, found⟩))

section
variable {V : Type} {B : Frame (objects text V)} {Γ : List (Ty K V)}
  (X : Places V) (M : Places B.Names)

/-- Ordered partial contributions to a plain rule in a single binding context. -/
abbrev encoded (j : J B Γ) : Tree := codeJudgment numbers X M (plain j)

/-- An instance of an original shortcut, before adding any arithmetic evidence. -/
inductive Use : Instances questions B where
  | rule (k : Kind) {Δ : List (Ty K V)} (hs : Facts questions B Δ)
      (us : List (Value B Δ)) (fields : valueFields numbers X us = k.raw.unknowns.map (fieldAt []))
      (written : k.Inputs (valueTrees numbers X M us))
      (clean : ∀ h ∈ hs, isArithmetic (numberOf h) = false)
      (ps : List (J B Δ)) (j : J B Δ)
      (requested : ps.map (encoded X M) =
        k.raw.premises.map fun p => instanceOf [] (valueTrees numbers X M us) 0 p.judgment)
      (returned : encoded X M j = instanceOf [] (valueTrees numbers X M us) 0 k.raw.conclusion) :
      Use (ps.map fun p => ⟨Δ, hs, p⟩) ⟨Δ, hs, j⟩

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {told : Query questions B → Prop}
  {q : Query questions B}

theorem raw_kept (k : Kind) :
    k.raw.KeptBy numbers X M (Recorded (Answers originalPage C told)) := by
  have closed : (pageOf (selectRules sourceText positions)).Closed B (Answers originalPage C told) :=
    closed_part read_source source_inside within original_fits
      (derivesWith_closed (reconstructed originalPage) B C _).1
  intro Δ hs τ us
  exact ((closed_text_iff (d := selectRules sourceText positions) (F := formers) (X := X) (M := M)
    (readings_found (accepted_part read_source pair_inside))).mp closed).2 _ (raw_place k) hs τ us

omit [DecidableEq V] in
theorem use_of_instances {D : Query questions B → Prop} (provide : ∀ (k : Kind) {Δ : List (Ty K V)}
    (hs : Facts questions B Δ) (us : List (Value B Δ)),
    valueFields numbers X us = k.raw.unknowns.map (fieldAt []) →
    k.Inputs (valueTrees numbers X M us) →
    (∀ h ∈ hs, isArithmetic (numberOf h) = false) →
    (∀ a ∈ k.raw.premises, Has numbers X M D hs (instanceOf [] (valueTrees numbers X M us) 0 a.judgment)) →
    HasTree numbers X M D hs (instanceOf [] (valueTrees numbers X M us) 0 k.raw.conclusion)) :
    Instances.Holds (Use X M) D := by
  rintro _ _ ⟨k, hs, us, fields, args, clean, ps, j, requested, returned⟩ given
  refine provide k hs us fields args clean (fun a mem => ?_) j returned
  have found := List.mem_map_of_mem (f := fun b : PremiseCode =>
    instanceOf [] (valueTrees numbers X M us) 0 b.judgment) mem
  rw [← requested] at found
  obtain ⟨p, here, same⟩ := List.mem_map.mp found
  exact ⟨p, same, given _ (List.mem_map_of_mem here)⟩

variable (C told) in
/-- The selected program evaluates the requested sequent, with the original two
rules available on their domain. There is no result or additive gap in `Use`. -/
def Runs (q : Query questions B) : Prop :=
  Selection.Runs sourceText C ordinary ((EqualityLaw ⊔ Told told) ⊔ Use X M) q

variable {X M}

theorem original (ran : Runs X M C told q) : Answers originalPage C told q := by
  have realize : Instances.Holds (Use X M) (Answers originalPage C told) := by
    refine use_of_instances X M ?_
    intro k Δ hs us fields _ _ old
    exact (keptBy_iff_plain k.sizes.2.2.1).mp (raw_kept X M (C := C) (told := told) k) hs us fields
      (fun a m => (old a m).hasTree)
  exact discharge_sites (d := sourceText) (rs := sourceText.rules) (selected := ordinary)
    (places := kernelPlaces) (B := B) (C := C) (I := EqualityLaw ⊔ Told told) (E := Use X M)
    read_source source_inside (fun _ m => (ordinary_member.mp m).1) (Eq.refl _) ran realize

/-- A successful call with written operands extends to an answer of the witnessed page. -/
theorem certified (quiet : ∀ p, told p → isArithmetic (numberOf p.conclusion) = false)
    (ran : Runs X M C told q) : Answers (partOf kernelPlaces) C told q := by
  refine discharge_sites (rs := sourceText.rules) (selected := ordinary)
    (I := EqualityLaw ⊔ Told told) (E := Use X M) text_coded.1 kernel_inside
    (fun _ m => (ordinary_member.mp m).1) ordinary_same ran (use_of_instances X M ?_)
  intro k Δ hs us fields args clean old
  exact admit_bound k us fields args quiet clean old

end

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundEvidence
