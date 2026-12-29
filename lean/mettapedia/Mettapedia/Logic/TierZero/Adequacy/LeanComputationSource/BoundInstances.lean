module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# The two lower-bound inferences as written and with evidence

Read each original inference directly from `sourceText`. Compare its full code,
including the argument order and the binders, with the corresponding entry
of `text`. Extending an assignment by the computed number and its distance
above the bound leaves the old premises and conclusion unchanged. The two
new premises share the same result, including its spelling.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundEvidence

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields fill_congr heads)
open Mettapedia.GSLT.Compilation.Correctness
open JudgmentsWithProofs (everyReading everyReading_iff testedAt_iff)
open CodedDerivations
open Arithmetic
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

inductive Kind where
  | power
  | shift
  deriving DecidableEq

namespace Kind

def label : Kind → String
  | .power => "BoundPower"
  | .shift => "BoundShift"

def place : Kind → Nat
  | .power => evaluated% (names.idxOf "BoundPower")
  | .shift => evaluated% (names.idxOf "BoundShift")

def operator : Kind → Nat
  | .power => evaluated% (operationNames.idxOf "Pow")
  | .shift => evaluated% (operationNames.idxOf "ShiftLeft")

/-- The order of the last two unknowns in the source is different in the two rules. -/
def exponent : Kind → Nat
  | .power => 13
  | .shift => 12

def originalArity : Kind → Nat
  | .power => 10
  | .shift => 9

theorem source_label (k : Kind) : (sourceText.rules[k.place]?).map (·.body.label) = some k.label := by
  cases k <;> kernel_reflexivity

theorem beforeFacts (k : Kind) : k.place < firstFact := by cases k <;> decide +kernel

/-- Only the two codes of interest. -/
def pair : List InferenceCode :=
  evaluated% (["BoundPower", "BoundShift"].filterMap fun name => codes[names.idxOf name]?)

def witnessed : Kind → InferenceCode
  | .power => pair[0]'(by decide +kernel)
  | .shift => pair[1]'(by decide +kernel)

theorem at_place (k : Kind) : codes[k.place]? = some k.witnessed := by
  cases k <;> kernel_reflexivity

/-- Remove the two additional premises and their unknowns. The next theorem checks the
result against the independent reading of the original text. -/
def raw (k : Kind) : InferenceCode :=
  { k.witnessed with
    unknowns := k.witnessed.unknowns.take 14
    premises := k.witnessed.premises.take k.originalArity }

theorem as_written (k : Kind) :
    codedAt (d := sourceText) (clauseOf formers) k.place k.raw = true := by
  cases k <;> kernel_reflexivity

def digitField : Arity := ([], .former (evaluated% (families.findIdx (·.head.name == "Digits"))) [])

def arg (i : Nat) : SchemeTree := .node (.inr i) .nil

def gives (k : Kind) : PremiseCode := ⟨[], [], .node (.inl (.judgment Label.gives []))
  (.cons 0 (.node (.inl (.operation k.operator [])) .nil)
    (.cons 0 (arg 11) (.cons 0 (arg k.exponent) (.cons 0 (arg 14) .nil))))⟩

def sum : PremiseCode := ⟨[], [], .node (.inl (.judgment Label.sum []))
  (.cons 0 (arg 3) (.cons 0 (arg 15) (.cons 0 (arg 14) .nil)))⟩

theorem extension (k : Kind) : k.witnessed =
    { k.raw with
      unknowns := k.raw.unknowns ++ [digitField, digitField]
      premises := k.raw.premises ++ [k.gives, sum] } := by
  cases k <;> kernel_reflexivity

theorem sizes (k : Kind) : k.raw.unknowns.length = 14 ∧ k.raw.premises.length = k.originalArity ∧
    k.raw.isPlain = true ∧ k.witnessed.isPlain = true := by
  cases k <;> decide +kernel

/-- No premise or conclusion reads the two fresh slots. -/
def inRange (t : SchemeTree) : Bool := (heads t).all fun h =>
  match h with
  | .inr n => Nat.blt n 14
  | .inl _ => true

theorem in_range (k : Kind) : inRange k.raw.conclusion = true ∧
    k.raw.premises.all (fun a => inRange a.judgment) = true := by
  cases k <;> decide +kernel

/-- In particular, simultaneous substitution below binders leaves these instances intact. -/
theorem append_values {t : SchemeTree} (ok : inRange t = true) {vs : List Tree} (len : vs.length = 14)
    (tail : List Tree) (depth : Nat) :
    instanceOf [] (vs ++ tail) depth t = instanceOf [] vs depth t := by
  refine fill_congr depth t ⟨fun _ _ => rfl, fun n mem => ?_⟩
  have lt : Nat.blt n 14 = true := List.all_eq_true.mp ok _ mem
  rw [List.getElem?_append_left (len.symm ▸ Nat.blt_eq.mp lt : n < vs.length)]

def value (vs : List Tree) (i : Nat) : Tree := vs[i]?.getD (.idx 0)

def resultTree (k : Kind) (vs : List Tree) (p : Tree) : Tree :=
  .node (.judgment Label.gives []) (.cons 0 (.node (.operation k.operator []) .nil)
    (.cons 0 (value vs 11) (.cons 0 (value vs k.exponent) (.cons 0 p .nil))))

def sumTree (vs : List Tree) (d p : Tree) : Tree :=
  .node (.judgment Label.sum []) (.cons 0 (value vs 3) (.cons 0 d (.cons 0 p .nil)))

theorem result_instance (k : Kind) {vs : List Tree} (len : vs.length = 14) (p d : Tree) :
    instanceOf [] (vs ++ [p, d]) 0 k.gives.judgment = k.resultTree vs p := by
  have before : k.exponent < vs.length := by rw [len]; cases k <;> decide
  simp only [instanceOf, gives, resultTree, value, arg, fill, fillFields, Nat.reduceAdd,
    SignatureIndexedABT.Scheme.children, here, List.getElem?_append_left before,
    List.getElem?_append_left (show 11 < vs.length by omega),
    List.getElem?_append_right (show vs.length ≤ 14 by omega), len]
  rfl

theorem sum_instance {vs : List Tree} (len : vs.length = 14) (p d : Tree) :
    instanceOf [] (vs ++ [p, d]) 0 sum.judgment = sumTree vs d p := by
  simp only [instanceOf, sum, sumTree, value, arg, fill, fillFields, Nat.reduceAdd,
    SignatureIndexedABT.Scheme.children, here, List.getElem?_append_left (show 3 < vs.length by omega),
    List.getElem?_append_right (show vs.length ≤ 14 by omega),
    List.getElem?_append_right (show vs.length ≤ 15 by omega), len]
  rfl

/-- Exactly the old questions, in order, and the two arithmetic questions. -/
theorem instances (k : Kind) {vs : List Tree} (len : vs.length = 14) (p d : Tree) :
    instanceOf [] (vs ++ [p, d]) 0 k.witnessed.conclusion = instanceOf [] vs 0 k.raw.conclusion ∧
    k.witnessed.premises.map (fun a => instanceOf [] (vs ++ [p, d]) 0 a.judgment) =
      k.raw.premises.map (fun a => instanceOf [] vs 0 a.judgment) ++ [k.resultTree vs p, sumTree vs d p] := by
  rw [extension]
  refine ⟨append_values (in_range k).1 len _ _, ?_⟩
  simp only [List.map_append, List.map_cons, List.map_nil, result_instance k len, sum_instance len]
  exact congrArg (· ++ _) (List.map_congr_left fun a mem =>
    append_values (List.all_eq_true.mp (in_range k).2 a mem) len _ _)

/-! ## The other sites require no additional evidence -/

theorem exclusive :
    sourceText.rules.zipIdx.filterMap (fun x => (operation x.1.body.label).map (fun _ => x.2)) =
      [power.place, shift.place] := by decide +kernel

theorem same_at {i : Nat} (hi : i < sourceText.rules.length) (hp : i ≠ power.place)
    (hs : i ≠ shift.place) :
    text.rules[i]'(by rw [same_number_of_rules]; exact hi) = sourceText.rules[i] := by
  have other : operation sourceText.rules[i].body.label = none := by
    cases how : operation sourceText.rules[i].body.label with
    | none => rfl
    | some op =>
      have mem : i ∈ sourceText.rules.zipIdx.filterMap
          (fun x => (operation x.1.body.label).map (fun _ => x.2)) :=
        List.mem_filterMap.mpr ⟨(sourceText.rules[i], i),
          List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), by simp [how]⟩
      rw [exclusive] at mem
      simp [hp, hs] at mem
  change (sourceText.rules.map onRule)[i]'(by rw [List.length_map]; exact hi) = _
  rw [List.getElem_map]
  simp only [onRule, unchanged _ other]

/-- At every other position the original page has the very same reading, with all
scope and capture information retained. -/
theorem reading_other {i : Nat} (hi : i < sourceText.rules.length) (hp : i ≠ power.place)
    (hs : i ≠ shift.place) :
    FamilyFormation.reading sourceText ⟨i, hi⟩ =
      (FamilyFormation.reading text ⟨i, by rw [same_number_of_rules]; exact hi⟩).map
        (fun r => FamilyFormation.Reading.within (k := text) (is := text.rules) sourceText.rules r) :=
  reading_within (k := text) (is := text.rules) (rs := sourceText.rules)
    (i := ⟨i, by rw [same_number_of_rules]; exact hi⟩) (j := ⟨i, hi⟩) (same_at hi hp hs)

open Mettapedia.GSLT.LanguageDef.Parametric in
theorem read_all {S : Sorts} {page : ParametricDecode.Declarations S}
    (each : ∀ i : FamilyFormation.Position page, ∃ r, FamilyFormation.reading page i = .ok r) :
    (FamilyFormation.readings page).isOk = true := by
  have all := (everyReading_iff (test := fun _ : FamilyFormation.Reading page => true)).mpr
    fun i => by
      obtain ⟨r, read⟩ := each i
      exact testedAt_iff.mpr ⟨r, read, rfl⟩
  unfold everyReading at all
  cases h : FamilyFormation.readings page with
  | ok rs => rfl
  | error e => rw [h] at all; cases all

/-- Once the witnessed page has been read, the two checks of `as_written` suffice
to recover the entire reading of the original source. -/
theorem source_read (ok : (FamilyFormation.readings text).isOk = true) :
    (FamilyFormation.readings sourceText).isOk = true := by
  have each (i : FamilyFormation.Position sourceText) :
      ∃ r, FamilyFormation.reading sourceText i = .ok r := by
    have bound (k : Kind) (h : i.val = k.place) : ∃ r, FamilyFormation.reading sourceText i = .ok r := by
      obtain ⟨b, r, read, _⟩ := codedAt_iff.mp k.as_written
      exact ⟨r, (congrArg (FamilyFormation.reading sourceText) (Fin.ext h : i = ⟨k.place, b⟩)).trans read⟩
    by_cases hp : i.val = power.place
    · exact bound _ hp
    by_cases hs : i.val = shift.place
    · exact bound _ hs
    have h : i.val < (found text).length := by rw [found_length ok, same_number_of_rules]; exact i.isLt
    obtain ⟨_, read⟩ := reading_found ok (List.getElem?_eq_getElem h)
    rw [reading_other i.isLt hp hs, read]
    exact ⟨_, rfl⟩
  exact read_all each

/-! ## Transport of instantiated inferences -/

section
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
variable {U : Sorts} {cs : Schemes U Constructor} {own : Schemes U Relation}
  {N : Numbers U cs own (nothing U)} {V : Type} {X : Places V}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {Ω : List (Ty U V)} {D : Query own B → Prop}

/-- What is needed to pass from the source instance to its witnessed instance, for
a fixed context and hypotheses. Each additional value must have the digit sort. -/
theorem extend (k : Kind) (kept : k.witnessed.KeptBy N X M (Recorded D)) (hs : Facts own B Ω)
    (us : List (Value B Ω)) (fields : valueFields N X us = k.raw.unknowns.map (fieldAt []))
    (p d : Value B Ω) (fp : codeField N X.number p.1 = digitField)
    (fd : codeField N X.number d.1 = digitField)
    (old : ∀ a ∈ k.raw.premises, HasTree N X M D hs (instanceOf [] (valueTrees N X M us) 0 a.judgment))
    (result : HasTree N X M D hs (k.resultTree (valueTrees N X M us) ((coding N X M).tree p.2)))
    (gap : HasTree N X M D hs
      (sumTree (valueTrees N X M us) ((coding N X M).tree d.2) ((coding N X M).tree p.2))) :
    HasTree N X M D hs (instanceOf [] (valueTrees N X M us) 0 k.raw.conclusion) := by
  have len : (valueTrees N X M us).length = 14 := by
    rw [valueTrees, List.length_map, ← List.length_map (f := fun u : Value B Ω => codeField N X.number u.1)]
    rw [← valueFields, fields, List.length_map, k.sizes.1]
  have types : valueFields N X (us ++ [p,d]) = k.witnessed.unknowns.map (fieldAt []) := by
    rw [k.extension]
    simp only [valueFields, List.map_append, List.map_cons, List.map_nil, fp, fd]
    rw [← valueFields, fields]
    rfl
  have step := (keptBy_iff_plain k.sizes.2.2.2).mp kept hs _ types
  rw [show valueTrees N X M (us ++ [p,d]) =
      valueTrees N X M us ++ [(coding N X M).tree p.2, (coding N X M).tree d.2] from List.map_append] at step
  obtain ⟨concludes, asks⟩ := k.instances len ((coding N X M).tree p.2) ((coding N X M).tree d.2)
  rw [concludes] at step
  refine step fun a there => ?_
  have mem := List.mem_map_of_mem (f := fun b : PremiseCode =>
    instanceOf [] (valueTrees N X M us ++ [(coding N X M).tree p.2, (coding N X M).tree d.2]) 0 b.judgment) there
  rw [asks] at mem
  rcases List.mem_append.mp mem with prev | extra
  · obtain ⟨b, bmem, same⟩ := List.mem_map.mp prev
    exact same ▸ old b bmem
  · rcases List.mem_cons.mp extra with same | extra
    · exact same.symm ▸ result
    · exact (List.mem_singleton.mp extra).symm ▸ gap

end

end Kind

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundEvidence
