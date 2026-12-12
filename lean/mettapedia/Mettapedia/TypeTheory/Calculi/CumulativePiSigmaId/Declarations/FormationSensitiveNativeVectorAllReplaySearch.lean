module

public import Mettapedia.Data.List.OrderedPrefilter
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstructorSystemDevelopment
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionSearchComparison
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAll
import all Init.Prelude

/-!
# Exact replay search for the native Vector result

The order and identities of the declared rules determine the returned
certificate. The constant spine excludes rules that cannot match. A retained
conversion validates the middle code using the original certified endpoints.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.ReplaySearch

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation Declaration TypedEquality.Normalization
open ConstructorSystem (spineHead)
open NativeNaturalVectorFamilies

private theorem spineHead_subst {Head : Type} {n m : Nat}
    {term : Tm Head n} (assignment : Sub Head n m) {key : DeclName × Nat}
    (headed : spineHead term = some key) :
    spineHead (Presentation.subst assignment term) = some key := by
  induction term generalizing m key with
  | const _ => exact headed
  | app function _ ih _ =>
      cases found : spineHead function with
      | none => simp [spineHead, found] at headed
      | some shape =>
          simpa only [Presentation.subst, spineHead, ih assignment found, Option.map_some, found]
            using headed
  | var _ | head _ | pi _ _ | sigma _ _ | id _ _ _ | lam _ | pair _ _ | fst _ | snd _ | refl _ =>
      simp [spineHead] at headed

abbrev Rule := Fin Checking.table.length

private def ruleKey (index : Rule) : DeclName × Nat :=
  if index.val < 2 then (natEliminateName, 4) else (vecEliminateName, 6)

private theorem rule_spineHead (index : Rule) :
    spineHead (Checking.table.get index).2.1 = some (ruleKey index) := by
  fin_cases index <;> rfl

private def rowResult {n : Nat} (term : Tower.Tm n) (index : Rule) :
    Option (SchemaTableConversionCode.Code Tower.Head n) :=
  (ExecutableSchemaMatching.reconstruct (Checking.table.get index).2.1 term).map
    (SchemaTableConversionCode.encode Checking.table index)

private theorem searchRows_eq_findSome {n : Nat} (term : Tower.Tm n) (indices : List Rule) :
    NativeVectorAll.searchRows term indices = indices.findSome? (rowResult term) := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      cases matched : ExecutableSchemaMatching.reconstruct (Checking.table.get index).2.1 term <;>
        simp only [NativeVectorAll.searchRows, List.findSome?_cons, rowResult, matched,
          Option.map_none, Option.map_some, ih]

private theorem rowResult_uses_spine {n : Nat} (term : Tower.Tm n) (index : Rule)
    {result : SchemaTableConversionCode.Code Tower.Head n}
    (matched : rowResult term index = some result) :
    spineHead term = some (ruleKey index) := by
  cases search : ExecutableSchemaMatching.reconstruct (Checking.table.get index).2.1 term with
  | none => simp only [rowResult, search, Option.map_none, reduceCtorEq] at matched
  | some assignment =>
      simpa only [ExecutableSchemaMatching.reconstruct_sound search] using
        spineHead_subst assignment (rule_spineHead index)

abbrev natZeroRule : Rule := ⟨0, by decide⟩
abbrev natSuccRule : Rule := ⟨1, by decide⟩
abbrev vecNilRule : Rule := ⟨2, by decide⟩
abbrev vecConsRule : Rule := ⟨3, by decide⟩

def candidates (key : Option (DeclName × Nat)) : List Rule :=
  if key = some (natEliminateName, 4) then [natZeroRule, natSuccRule]
  else if key = some (vecEliminateName, 6) then [vecNilRule, vecConsRule]
  else []

private theorem candidates_eq (key : Option (DeclName × Nat)) :
    candidates key = (List.finRange Checking.table.length).filter (fun index => key == some (ruleKey index)) := by
  have ordinals : List.finRange Checking.table.length =
      [natZeroRule, natSuccRule, vecNilRule, vecConsRule] := rfl
  rw [ordinals]
  by_cases nat : key = some (natEliminateName, 4)
  · rw [nat]
    rfl
  · by_cases vec : key = some (vecEliminateName, 6)
    · rw [vec]
      rfl
    · have noNat : (key == some (natEliminateName, 4)) = false :=
        Bool.eq_false_of_not_eq_true fun equal => nat (beq_iff_eq.mp equal)
      have noVec : (key == some (vecEliminateName, 6)) = false :=
        Bool.eq_false_of_not_eq_true fun equal => vec (beq_iff_eq.mp equal)
      have first : ruleKey natZeroRule = (natEliminateName, 4) := rfl
      have second : ruleKey natSuccRule = (natEliminateName, 4) := rfl
      have third : ruleKey vecNilRule = (vecEliminateName, 6) := rfl
      have fourth : ruleKey vecConsRule = (vecEliminateName, 6) := rfl
      simp only [candidates, ite_eq_right nat, ite_eq_right vec, List.filter,
        first, second, third, fourth, noNat, noVec]

/-- Select the original ordinal and assignment after excluding impossible spines. -/
def root {n : Nat} (term : Tower.Tm n) : Option (NativeVectorAll.decoder.Code n) :=
  (NativeVectorAll.searchRows term (candidates (spineHead term))).map .declared

theorem root_eq {n : Nat} (term : Tower.Tm n) : root term = NativeVectorAll.searchRoot term := by
  unfold root NativeVectorAll.searchRoot
  simp only [candidates_eq, searchRows_eq_findSome, ← List.head?_filterMap]
  rw [Mettapedia.Data.List.OrderedPrefilter.filter_filterMap_eq]
  intro index _ result matched
  exact beq_iff_eq.mpr (rowResult_uses_spine term index matched)

local instance : DecidableRel NativeVectorAll.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

def retainedCompare
    (search : {n : Nat} → Tower.Tm n → Option (NativeVectorAll.decoder.Code n))
    (fuel : Nat) {n : Nat} (left right : Tower.Tm n) :
    Option (StructuralConversionCode.Code Tower.Head NativeVectorAll.decoder.Code n) := do
  let first := StructuralConversionSearch.produce NativeVectorAll.decoder.decode search fuel left
  let second := StructuralConversionSearch.produce NativeVectorAll.decoder.decode search fuel right
  let middle ← StructuralConversionSearch.compareShape first.term second.term
  let recipe := StructuralConversionCode.Code.trans first.recipe (.trans middle (.symm second.recipe))
  if middle.check NativeVectorAll.rules.headEq NativeVectorAll.decoder.decode first.term second.term
    then some recipe else none

def choicesWith
    (search : {n : Nat} → Tower.Tm n → Option (NativeVectorAll.decoder.Code n)) :
    FormationSensitiveElaboration.Choices Tower.Head NativeVectorAll.decoder.Code :=
  { NativeVectorAll.choices with
    normalize := fun fuel term =>
      StructuralConversionSearch.termProjection NativeVectorAll.decoder.decode search fuel term
    conversion := fun fuel left right => retainedCompare search fuel left right }

/-- Search using the term observation for normalization and retaining the
complete certificate for conversion. -/
def choices : FormationSensitiveElaboration.Choices Tower.Head NativeVectorAll.decoder.Code :=
  choicesWith @root

theorem choices_eq : choices = NativeVectorAll.choices := by
  have sameRoot : @root = @NativeVectorAll.searchRoot :=
    funext fun _ => funext root_eq
  unfold choices
  rw [sameRoot]
  have normalized : (fun {n} fuel (term : Tower.Tm n) =>
      StructuralConversionSearch.termProjection NativeVectorAll.decoder.decode
        NativeVectorAll.searchRoot fuel term) = @NativeVectorAll.choices.normalize := by
    funext n fuel term
    change _ = (match StructuralConversionSearch.normalize NativeVectorAll.decoder NativeVectorAll.searchRoot
        (headEq := NativeVectorAll.rules.headEq) fuel term with
        | none => term | some candidate => candidate.term)
    rw [StructuralConversionSearch.normalize_eq_some_produce]
    exact (StructuralConversionSearch.produce_term NativeVectorAll.decoder.decode NativeVectorAll.searchRoot
      fuel term).symm
  have converted : (fun {n} fuel (left right : Tower.Tm n) =>
      retainedCompare NativeVectorAll.searchRoot fuel left right) = @NativeVectorAll.choices.conversion := by
    funext n fuel left right
    exact (StructuralConversionSearch.compare_eq_middle_check NativeVectorAll.rules.headEq
      NativeVectorAll.decoder NativeVectorAll.searchRoot fuel left right).symm
  unfold choicesWith
  rw [normalized, converted]

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.ReplaySearch
