module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.AlgebraTypedForms
public import Mettapedia.GSLT.LanguageDef.BagNormalFormEquivalence
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical

/-!
# Many-sorted parallel bags with binding arguments

The carrier is the sort of a bare bag. Arguments may have other sorts
and may bind variables. Read the algebra at closed, typed endpoints,
preserving binder metadata along its paths. To compute the normal form
sort components by their structural order. The numeric normal form is
used for the proof of completeness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef (defaultBasePremises)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.BagNormalForm
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical
  (sortLex sortLex_perm sortLex_eq_of_perm sortLex_singleton resortLex resortLex_bag resortLexList_eq_map
    resortLex_collection_general bagSplice_resortLex flatMap_perm_of_forall)

section Compute

variable (unit : String)

mutual

def normalize : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar n => .fvar n
  | .apply f xs => .apply f (normalizeList xs)
  | .lambda b p => .lambda b (normalize p)
  | .multiLambda n bs p => .multiLambda n bs (normalize p)
  | .subst p q => .subst (normalize p) (normalize q)
  | .collection k xs rest =>
    if k = .hashBag ∧ rest = none then
      collapse unit (sortLex (bagContents unit (normalizeList xs)))
    else .collection k (normalizeList xs) rest

def normalizeList : List Pattern → List Pattern
  | [] => []
  | x :: xs => normalize x :: normalizeList xs

end

theorem normalizeList_map : ∀ xs, normalizeList unit xs = xs.map (normalize unit)
  | [] => rfl
  | _ :: xs => by simp only [normalizeList,normalizeList_map xs,List.map_cons]

theorem reorder_unit (p : Pattern) : resortLex p = .apply unit [] ↔ p = .apply unit [] := by
  cases p with
  | collection kind xs rest =>
    by_cases bare : kind = .hashBag ∧ rest = none
    · obtain ⟨rfl,rfl⟩ := bare
      simp [resortLex_bag]
    · simp [resortLex_collection_general _ _ _ bare]
  | _ => simp [resortLex,resortLexList_eq_map]

theorem contents_reorder (xs : List Pattern) :
    (bagContents unit (xs.map resortLex)).Perm ((bagContents unit xs).map resortLex) := by
  have spliced : ((xs.map resortLex).flatMap splice).Perm ((xs.flatMap splice).map resortLex) := by
    rw [List.flatMap_map,List.map_flatMap]
    exact flatMap_perm_of_forall xs fun x _ => bagSplice_resortLex x
  have filtered := spliced.filter (fun t => decide (t ≠ .apply unit []))
  rw [List.filter_map] at filtered
  have same : ((fun t => decide (t ≠ Pattern.apply unit [])) ∘ resortLex) =
      fun t => decide (t ≠ .apply unit []) := by
    funext p
    simp [reorder_unit]
  rw [same] at filtered
  exact filtered

theorem reorder_collapse (xs : List Pattern) :
    resortLex (collapse unit xs) = collapse unit (sortLex (xs.map resortLex)) := by
  match xs with
  | [] =>
    have empty := List.perm_nil.mp (sortLex_perm [])
    simp [collapse,empty,resortLex,resortLexList_eq_map]
  | [_] => simp [collapse,sortLex_singleton]
  | a :: b :: rest =>
    have long : 2 ≤ (sortLex ((a :: b :: rest).map resortLex)).length := by
      rw [(sortLex_perm _).length_eq]
      simp
    rw [collapse_eq_bag_of_length _ _ long]
    exact resortLex_bag _

theorem normalize_eq (p : Pattern) :
    normalize unit p = resortLex (normalForm (some unit) p) := by
  induction p using Pattern.inductionOn with
  | hbvar _ | hfvar _ => rfl
  | happly f xs ih =>
    simp only [normalize,normalizeList_map,normalForm_apply,resortLex,resortLexList_eq_map,List.map_map]
    exact congrArg (Pattern.apply f) (List.map_congr_left ih)
  | hlambda _ _ ih => simp only [normalize,normalForm,resortLex,ih]
  | hmultiLambda _ _ _ ih => simp only [normalize,normalForm,resortLex,ih]
  | hsubst _ _ left right => simp only [normalize,normalForm,resortLex,left,right]
  | hcollection k xs rest ih =>
    have mapped : xs.map (normalize unit) = (xs.map (normalForm (some unit))).map resortLex := by
      rw [List.map_map]
      exact List.map_congr_left ih
    rw [normalize,normalForm,normalizeList_map,normalFormList_eq_map,mapped]
    by_cases bare : k = .hashBag ∧ rest = none
    · rw [ite_eq_left bare,ite_eq_left bare,normalizeBag,reorder_collapse,sortLex_eq_of_perm (contents_reorder ..),
        sortLex_eq_of_perm (((sortPatterns_perm _).symm).map resortLex)]
    · rw [ite_eq_right bare,ite_eq_right bare,resortLex_collection_general _ _ _ bare,resortLexList_eq_map]

theorem normal_reorder (p : Pattern) :
    normalForm (some unit) (resortLex p) = normalForm (some unit) p := by
  induction p using Pattern.inductionOn with
  | hbvar _ | hfvar _ => rfl
  | happly f xs ih =>
    simp only [resortLex,resortLexList_eq_map,normalForm_apply,List.map_map]
    exact congrArg (Pattern.apply f) (List.map_congr_left ih)
  | hlambda _ _ ih => simp only [resortLex,normalForm,ih]
  | hmultiLambda _ _ _ ih => simp only [resortLex,normalForm,ih]
  | hsubst _ _ left right => simp only [resortLex,normalForm,left,right]
  | hcollection k xs rest ih =>
    have mapped : (xs.map resortLex).map (normalForm (some unit)) = xs.map (normalForm (some unit)) := by
      rw [List.map_map]
      exact List.map_congr_left ih
    by_cases bare : k = .hashBag ∧ rest = none
    · obtain ⟨rfl,rfl⟩ := bare
      rw [resortLex_bag,normalForm_bag,normalForm_bag,← mapped]
      exact normalizeBag_perm _ ((sortLex_perm _).map _)
    · rw [resortLex_collection_general _ _ _ bare,resortLexList_eq_map]
      simp only [normalForm,bare,↓reduceIte,normalFormList_eq_map,mapped]

theorem normal_normalize (p : Pattern) :
    normalForm (some unit) (normalize unit p) = normalForm (some unit) p := by
  rw [normalize_eq,normal_reorder,AlgebraForms.normalForm_idempotent]

theorem normalize_iff {p q : Pattern} :
    normalize unit p = normalize unit q ↔ normalForm (some unit) p = normalForm (some unit) q := by
  constructor
  · intro same
    rw [← normal_normalize unit p,← normal_normalize unit q,same]
  · intro same
    rw [normalize_eq,normalize_eq,same]

theorem normalize_idempotent (p : Pattern) : normalize unit (normalize unit p) = normalize unit p :=
  (normalize_iff unit).mpr (normal_normalize unit p)

end Compute

variable {language : LanguageDef.Source} {bag : GrammarRule} {unit : String} {env : RelationEnv}

def uniqueSorts (language : LanguageDef.Source) : Bool :=
  language.terms.all fun r => language.terms.all fun t => r.label != t.label || r.category == t.category

structure Grammar (language : LanguageDef.Source) (bag : GrammarRule) (unit : String) : Prop where
  laws : BareBagTheory language bag (some unit)
  unique : uniqueSorts language

theorem grammar_of_check (laws : bagTheoryCheck language bag (some unit))
    (bare : bag.collectionRepresentation = .bare) (unique : uniqueSorts language) :
    Grammar language bag unit := ⟨(bagTheory_of_check laws).asBare bare,unique⟩

abbrev reading := AlgebraTyped.reading

def domain (language : LanguageDef.Source) (bag : GrammarRule) (unit : String) (p : Pattern) : Bool :=
  AlgebraForms.domain language bag p && AlgebraForms.domain language bag (normalize unit p)

def canon (language : LanguageDef.Source) (bag : GrammarRule) (unit : String) (p : Pattern) : Pattern :=
  if domain language bag unit p then normalize unit p else p

namespace Grammar

variable (g : Grammar language bag unit)

include g

theorem unique_sort {p : Pattern} {first second : String}
    (a : HasType language FreeTypeContext.empty [] p (.base first))
    (b : HasType language FreeTypeContext.empty [] p (.base second))
    (object : IsObject p) : first = second := by
  refine object_base_sort_unique ?_ ?_ a b object
  · intro r t hr ht eq
    have row := List.all_eq_true.mp (List.all_eq_true.mp g.unique _ hr) _ ht
    simpa [eq] using row
  · intro _ _ _ _ _ left right
    have h := (bag_typing g.laws.toBareBagPresentation left rfl).2.1
    have k := (bag_typing g.laws.toBareBagPresentation right rfl).2.1
    exact TypeExpr.base.inj (h.trans k.symm)

theorem metadata {p q : Pattern} (step : ObjectStep env language reading p q) :
    p.hasCanonicalBinderMetadata = true ↔ q.hasCanonicalBinderMetadata = true := by
  obtain ⟨_,_,_,_,_,_,edge⟩ := step
  have moved := AlgebraForms.equationContextStep_of_step g.laws.equationsEmpty defaultBasePremises
    (ReferenceStep.disciplinedStep_raw_iff.mp edge)
  cases moved with
  | inContext context generator =>
    rcases generator with authored | derived
    · exact absurd authored (no_equationInstance_of_equations_eq_nil g.laws.equationsEmpty _ _)
    · exact ⟨fun h => hasCanonicalBinderMetadata_fill_replace context h
          (derived_hasCanonicalBinderMetadata derived),
        fun h => hasCanonicalBinderMetadata_fill_replace context h derived.hasCanonicalBinderMetadata_iff.mpr⟩

theorem sorted {p q : Pattern} (eq : ObjectEquivalent env language reading p q) :
    AlgebraForms.domain language bag p = true ↔ AlgebraForms.domain language bag q = true := by
  refine eqvGen_predicate_iff (P := fun t => AlgebraForms.domain language bag t = true) ?_ eq
  intro a b step
  have metadata := g.metadata step
  obtain ⟨_,_,_,⟨actual,rfl⟩,left,right,_⟩ := step
  rw [AlgebraForms.domain_iff,AlgebraForms.domain_iff]
  constructor
  · intro ok
    obtain rfl := g.unique_sort left.typed ok.typed left.object
    exact ⟨right.typed,metadata.mp ok.canonical,right.object⟩
  · intro ok
    obtain rfl := g.unique_sort right.typed ok.typed right.object
    exact ⟨left.typed,metadata.mpr ok.canonical,left.object⟩

theorem equivalent_iff {p q : Pattern} (a : AlgebraForms.domain language bag p = true)
    (b : AlgebraForms.domain language bag q = true) :
    ObjectEquivalent env language reading p q ↔ normalize unit p = normalize unit q := by
  rw [normalize_iff]
  constructor
  · exact AlgebraTyped.normalForm_eq_of_objectEquivalent g.laws
  · intro same
    have path (u : Pattern) (ok : AlgebraForms.domain language bag u = true) :
        ObjectEquivalent env language reading u (normalForm (some unit) u) := by
      have typed := AlgebraForms.domain_iff.mp ok
      exact AlgebraTyped.objectEquivalent_of_path g.laws
        (path_normalForm g.laws defaultBasePremises u typed rfl) typed
    have first := path p a
    rw [same] at first
    exact ObjectEquivalent.equivalence.trans first (ObjectEquivalent.equivalence.symm (path q b))

theorem canonical :
    Canonical env language (canon language bag unit) (domain language bag unit) reading := by
  apply CanonicalDetermined.canonical
  constructor
  · intro t h
    exact (AlgebraForms.domain_iff.mp (Bool.and_eq_true_iff.mp h).1).object
  · intro p
    unfold canon
    split
    · rename_i ok
      have normal := (Bool.and_eq_true_iff.mp ok).2
      rw [ok]
      simp [domain,normalize_idempotent,normal]
    · rfl
  · intro p h
    rw [canon,ite_eq_left h]
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact (g.equivalent_iff a b).mpr (normalize_idempotent unit p).symm
  · intro p q good eq
    have same := (normalize_iff unit).mpr (AlgebraTyped.normalForm_eq_of_objectEquivalent g.laws eq)
    have other : domain language bag unit q = true := by
      rw [domain,← same,Bool.and_eq_true]
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp good
      exact ⟨(g.sorted eq).mp left,right⟩
    rw [canon,canon,ite_eq_left good,ite_eq_left other,same]
  · intro p h
    rw [canon,ite_eq_left h]
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    have before := (AlgebraForms.domain_iff.mp a).typed.isWellScopedAt
    have after := (AlgebraForms.domain_iff.mp b).typed.isWellScopedAt
    simp only [List.length_nil] at before after
    rw [before,after]

end Grammar
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags
