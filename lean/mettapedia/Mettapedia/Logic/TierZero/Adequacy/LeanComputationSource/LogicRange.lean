module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.Compilation.Correctness.ReadingsWrittenOut
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Logic
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# Isolating a judgment in the authored logic

A list of inferences at a particular position can be used in a proof of
sufficiency. For necessity there is a second obligation. Every inference
of the full source with the given conclusion must lie in that range.
The two tests together permit a local characterization even when the file
also contains declarations, recursors, and computations over literals.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LogicRange

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open CodedDerivations FamilyFormation
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

abbrev Judged : Schemes H Relation := JudgmentsWithProofs.table (declared logicText.judgments) (claims H)
abbrev Terms : Schemes H Constructor := FamilyFormation.WrittenOut.Terms logicText.constructors
abbrev J {V : Type} (F : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Terms Judged V) F Γ

theorem logic_distinct : (logicFamilies.map (·.head.name)).Nodup := by decide +kernel

def logicFormers : FormerPlaces H := .heads logic_distinct

abbrev numbers : Numbers H (.ofList logicText.constructors) Judged (nothing H) :=
  provedNumbers logicFormers logicText.constructors logicText.judgments

abbrev codeOfReading (r : Reading logicText) : InferenceCode :=
  codeProved (d := logicText) (js := logicText.judgments) (is := logicText.rules) logicFormers r

abbrev judgmentCount : Nat := evaluated% logicText.judgments.length

set_option smartUnfolding false in
/-- Moving a conclusion to the computing presentation preserves the index of its judgment. -/
theorem number_of_conclusion (r : Reading logicText) {i : Fin judgmentCount}
    (concludes : (conclusionOf (d := logicText) (js := logicText.judgments) (is := logicText.rules) r).head.index =
      .inl i) :
    judgmentOf (codeLogic formers logic r).conclusion = some i.val := by
  refine (judgmentOf_code _ _ _ _).trans (congrArg some ?_)
  change (provedNumbers formers text.constructors text.judgments).judgment
    ((logic.declared.withTests (claims K)).judgment (carried logic.withSplices
      (both extends_logic (declared logicText.judgments) (claims H)) []
        (conclusionOf (d := logicText) (js := logicText.judgments) (is := logicText.rules) r))).head.index = _
  revert concludes
  generalize (conclusionOf (d := logicText) (js := logicText.judgments) (is := logicText.rules) r) = j
  obtain ⟨⟨k, σ⟩, xs⟩ := j
  rintro rfl
  exact congrArg (provedNumbers formers text.constructors text.judgments).judgment
    (congrArg Sum.inl (TableMap.judgmentAt_index _ _ _))

/-- The selected inferences are present, and every introduction of a selected judgment is present among them. -/
structure Covers (p : Nat → Bool) (start : Nat) (rs : List InferenceCode) : Prop where
  read : codedFrom codeOfReading start rs = true
  only : ((codes.take firstOwn).zipIdx.all fun c =>
    !(judgmentOf c.1.conclusion).any p || (Nat.ble start c.2 && Nat.blt c.2 (start + rs.length))) = true

variable {p : Nat → Bool} {start : Nat} {rs : List InferenceCode}

theorem site_of_code (read : codedFrom codeOfReading start rs = true) {c : InferenceCode} (mem : c ∈ rs) :
    ∃ s : Site logicText, codeOfReading s.reading = c := by
  obtain ⟨k, there⟩ := List.getElem?_of_mem mem
  obtain ⟨_, r, read, same⟩ := codedAt_iff.mp (codedFrom_iff.mp read k c there)
  obtain ⟨s, rfl⟩ := site_of_reading read
  exact ⟨s, same⟩

theorem Covers.in_page (cover : Covers p start rs) (r : InferenceCode) (mem : r ∈ rs) :
    InPage numbers (pageOf logicText).proving r := by
  obtain ⟨s, rfl⟩ := site_of_code cover.read mem
  exact ⟨s, .parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed,
    rfl, rfl⟩

set_option smartUnfolding false in
theorem Covers.contains (cover : Covers p start rs) (s : Site logicText) {i : Fin judgmentCount}
    (concludes : ((pageOf logicText).conclusion s).head.index = .inl i) (selected : p i.val = true) :
    codeOfReading s.reading ∈ rs := by
  have there : (codes.take firstOwn)[s.position.val]? = some (codeLogic formers logic s.reading) := by
    rw [← logic_coded.2, List.getElem?_map, reading_at (readings_found logic_coded.1) s]
    rfl
  have checked := List.all_eq_true.mp cover.only (codeLogic formers logic s.reading, s.position.val)
    (List.mem_zipIdx_iff_getElem?.mpr there)
  rw [number_of_conclusion s.reading concludes, Option.any_some, selected, Bool.not_true, Bool.false_or,
    Bool.and_eq_true_iff] at checked
  have first : start ≤ s.position.val := Nat.le_of_ble_eq_true checked.1
  have last : s.position.val < start + rs.length := Nat.blt_eq.mp checked.2
  have inside : s.position.val - start < rs.length := by omega
  obtain ⟨_, r, read, same⟩ := codedAt_iff.mp (codedFrom_iff.mp cover.read _ _ (List.getElem?_eq_getElem inside))
  have here : reading logicText s.position = .ok r := by
    refine Eq.trans (congrArg _ (Fin.ext ?_)) read
    exact (Nat.add_sub_of_le first).symm
  rw [reading_site s here, same]
  exact List.getElem_mem inside


/-- Introductions may live in several modules. Each index is checked
against the source independently. The second test rules out an extra
introduction anywhere else, including in an imported theory. -/
structure Scattered (p : Nat → Bool) (entries : List (Nat × InferenceCode)) : Prop where
  read : entries.all (fun e => codedAt codeOfReading e.1 e.2) = true
  only : ((codes.take firstOwn).zipIdx.all fun c =>
    !(judgmentOf c.1.conclusion).any p || (entries.map Prod.fst).contains c.2) = true

variable {entries : List (Nat × InferenceCode)}

theorem Scattered.site (cover : Scattered p entries) {r : InferenceCode}
    (mem : r ∈ entries.map Prod.snd) : ∃ s : Site logicText, codeOfReading s.reading = r := by
  obtain ⟨⟨idx, code⟩, there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨_, v, read, same⟩ := codedAt_iff.mp (List.all_eq_true.mp cover.read _ there)
  obtain ⟨s, rfl⟩ := site_of_reading read
  exact ⟨s, same⟩

set_option smartUnfolding false in
theorem Scattered.contains (cover : Scattered p entries) (s : Site logicText) {i : Fin judgmentCount}
    (concludes : ((pageOf logicText).conclusion s).head.index = .inl i) (selected : p i.val = true) :
    codeOfReading s.reading ∈ entries.map Prod.snd := by
  have there : (codes.take firstOwn)[s.position.val]? = some (codeLogic formers logic s.reading) := by
    rw [← logic_coded.2, List.getElem?_map, reading_at (readings_found logic_coded.1) s]
    rfl
  have checked := List.all_eq_true.mp cover.only (codeLogic formers logic s.reading, s.position.val)
    (List.mem_zipIdx_iff_getElem?.mpr there)
  rw [number_of_conclusion s.reading concludes, Option.any_some, selected, Bool.not_true, Bool.false_or,
    List.contains_iff_mem] at checked
  obtain ⟨⟨idx, r⟩, h, atIdx⟩ := List.mem_map.mp checked
  obtain ⟨bound, v, read, same⟩ := codedAt_iff.mp (List.all_eq_true.mp cover.read _ h)
  have here : reading logicText s.position = .ok v :=
    (congrArg (reading logicText) (Fin.ext atIdx.symm)).trans read
  rw [reading_site s here, same]
  exact List.mem_map_of_mem h

def Exhausts (p : Nat → Bool) (rs : List InferenceCode) : Prop :=
  ∀ (s : Site logicText) {i : Fin judgmentCount},
    ((pageOf logicText).conclusion s).head.index = .inl i → p i.val = true → codeOfReading s.reading ∈ rs

/-- Soundness of a local test in the entire source. All conclusions
outside the selected range are immaterial to the test. -/
theorem Exhausts.closed (allSites : Exhausts p rs) {P : SequentCode → Prop}
    {V : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)
    (external : ∀ c, p (numbers.judgment (.inr c)) = false)
    (assumed : ∀ Γ hs, ∀ t ∈ hs, P ⟨Γ, hs, t⟩)
    (other : ∀ q i, statedBy q.conclusion = some i → p i = false → P q)
    (kept : ∀ c ∈ rs, c.Keeps P) :
    (pageOf logicText).Closed B fun q => P (codeSequent X M numbers (allProved q)) := by
  refine ((pageOf logicText).closed_proving ..).mp (closed_of_keeps (codeOfSite logicFormers) assumed ?_)
  intro s
  let j := (pageOf logicText).conclusion s
  let i := numbers.judgment j.head.index
  by_cases selected : p i = true
  · have place : ∃ k : Fin judgmentCount, j.head.index = .inl k ∧ p k.val = true := by
      unfold i at selected
      cases h : j.head.index with
      | inl k =>
        rw [h] at selected
        exact ⟨k, rfl, selected⟩
      | inr c =>
        rw [h, external] at selected
        contradiction
    obtain ⟨k, h, chosen⟩ := place
    exact kept _ (allSites s h chosen)
  · have states : judgmentOf (codeOfReading s.reading).conclusion = some i := by
      rw [← (codeOfSite logicFormers s).conclusion_eq, judgmentOf_code]
      rfl
    intro sorts values Γ hs _
    exact other _ i (statedBy_instanceOf sorts values 0 states) (Bool.not_eq_true _ |>.mp selected)

theorem Covers.closed (cover : Covers p start rs) {P : SequentCode → Prop}
    {V : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)
    (external : ∀ c, p (numbers.judgment (.inr c)) = false)
    (assumed : ∀ Γ hs, ∀ t ∈ hs, P ⟨Γ, hs, t⟩)
    (other : ∀ q i, statedBy q.conclusion = some i → p i = false → P q)
    (kept : ∀ c ∈ rs, c.Keeps P) :
    (pageOf logicText).Closed B fun q => P (codeSequent X M numbers (allProved q)) :=
  Exhausts.closed (p := p) (rs := rs) cover.contains X M external assumed other kept

/-- The signature used by the local soundness and completeness arguments. -/
def signature : DefinitionCode := tableOf numbers [] []

theorem signature_coded : Coded numbers
    ((pageOf logicText).proving.withInferences (pageOf logicText).proving) newOnes signature :=
  coded_tableOf (P := (pageOf logicText).proving) (Q := (pageOf logicText).proving) (old := []) (new := [])
    (fun _ none => (List.not_mem_nil none).elim) fun _ none => (List.not_mem_nil none).elim

variable {V : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)

/-- The arities of the parameters that may occur in this environment. -/
def environment : InferenceCode :=
  ⟨X.all.length, M.all.map fun n => codeField numbers X.number (B.arity n), [], .idx 0⟩

/-- Each typed instance of a selected inference is available in every
set closed under the full page. This includes premises under binders. -/
theorem Covers.available (cover : Covers p start rs) {D : GuardedPremises.Query Judged B → Prop}
    (closed : (pageOf logicText).Closed B D) (r : InferenceCode) (mem : r ∈ rs) :
    r.Closes signature (environment X M) (InNumbers X M numbers (Recorded D)) := by
  obtain ⟨s, Y, L, same, untested⟩ := cover.in_page r mem
  intro Γ hs sorts values count formed passes premises
  exact inference_inNumbers ((pageOf logicText).closed_recorded.mpr closed)
    (arityOf_right signature_coded X M [] (.idx 0)) same untested count formed passes premises

/-- The numerically represented hypotheses of a larger context are still available. -/
theorem assumed {D : GuardedPremises.Query Judged B → Prop} (closed : (pageOf logicText).Closed B D)
    (Γ : List SortCode) (hs : List Tree) (t : Tree) (mem : t ∈ hs) :
    InNumbers X M numbers (Recorded D) ⟨Γ, hs, t⟩ := by
  rintro ⟨Ω, hs', j⟩ same
  obtain ⟨rfl, rfl, rfl⟩ : Γ = Ω.map _ ∧ hs = hs'.map _ ∧ t = codeJudgment numbers X M j :=
    SequentCode.mk.inj same
  obtain ⟨i, there, same⟩ := List.mem_map.mp mem
  exact ((pageOf logicText).closed_recorded.mpr closed).hypothesis (codeJudgment_injective numbers X M same ▸ there)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LogicRange
