module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Coherence
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Reactions
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.TypedReadingDomain
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.LocalModalSearch

/-!
# Detecting the restriction-block theory in a parallel language

The bag declaration and the three laws are checked independently.
In particular the declaration of a unit alone never licenses removing
an unused name. A constructor may bind a name over any data sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open Mettapedia.GSLT.LanguageDef.BagNormalForm

/-- A parallel language without additional named multiset algebras. -/
def signature (bag : GrammarRule) (unit binder name : String) : Block :=
  ⟨unit,binder,bag.category,name,[],[]⟩

def parameter : TermParam → Bool
  | .simple _ (.base _) => true
  | .abstractionNamed _ _ (.arrow (.base _) (.base _)) => true
  | _ => false

def slot (b : Block) (r : GrammarRule) : Bool :=
  match r.params with
  | [.abstraction _ (.arrow (.base dom) (.base out))] =>
    dom == b.name && out == b.proc && r.category == b.proc
  | _ => false

def detect (language : LanguageDef.Source) (bag : GrammarRule) (unit binder name : String) : Bool :=
  let b := signature bag unit binder name
  language.equations == blockLaws b &&
    bagTheoryCheck { language with «equations» := [] } bag (some unit) &&
    bag.collectionRepresentation == .bare &&
    decide (language.terms.map GrammarRule.label).Nodup &&
    language.terms.any (fun r => r.label == binder) &&
    language.terms.all (fun r =>
      (r.label != binder || slot b r) &&
      (r.label != unit || r.category == b.proc) &&
      (r == bag || r.params.all parameter))

variable {language : LanguageDef.Source} {bag : GrammarRule} {unit binder name : String}

private theorem slot_shape {b : Block} {r : GrammarRule} (ok : slot b r) :
    r.category = b.proc ∧ ∃ x, r.params = [.abstraction x (.arrow (.base b.name) (.base b.proc))] := by
  unfold slot at ok
  split at ok
  · rename_i x dom out params
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,rfl⟩,category⟩ := ok
    exact ⟨category,x,params⟩
  · contradiction

private theorem parameter_shape {p : TermParam} (ok : parameter p) :
    (∃ sort, parameterType? p = some (.base sort)) ∨
    (∃ binder body dom out, p = .abstractionNamed binder body (.arrow (.base dom) (.base out))) := by
  unfold parameter at ok
  split at ok
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,_,_,_,rfl⟩
  · contradiction

theorem detected (h : detect language bag unit binder name) :
    BlockLanguage language (signature bag unit binder name) := by
  simp only [detect,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true,
    List.all_eq_true,Bool.or_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨eqs,parallel⟩,bare⟩,unique⟩,found⟩,rows⟩ := h
  let laws := bagTheory_of_check parallel
  have presentation : BareBagPresentation language bag (some unit) :=
    ⟨⟨laws.bagAuthored,laws.bagShape,laws.bagAlgebra,laws.otherParameters,laws.unitAuthored⟩,bare⟩
  have shape : UsesBareCollection bag := by
    obtain ⟨x,params⟩ := presentation.bagShape
    exact ⟨x,_,_,(GrammarRule.bareParams_cons_iff ..).mpr ⟨bare,params⟩⟩
  have checked (r : GrammarRule) (member : r ∈ language.terms) (notBag : ¬ UsesBareCollection r) :
      ∀ p ∈ r.params, parameter p = true := by
    rcases (rows _ member).2 with rfl | checked
    · exact absurd shape notBag
    · exact checked
  refine
    { equations := eqs
      bag := ⟨bag,ParallelBag.ofBare presentation,rfl⟩
      restrictAuthored := found
      restrictShape := fun r mem eq => slot_shape (((rows r mem).1.1).resolve_left (not_not.mpr eq))
      unitShape := fun r mem eq => ((rows r mem).1.2).resolve_left (not_not.mpr eq)
      multisetShape := fun _ _ absent => by cases absent
      emptyUnitShape := fun _ absent => by cases absent
      emptyUnitAuthored := fun _ absent => by cases absent
      labelsUnique := unique
      params := ?_
      arrowsAbstract := ?_ }
  · intro r mem other _ p entry
    rcases parameter_shape (checked r mem other p entry) with base | ⟨_,_,dom,out,rfl⟩
    · exact Or.inl base
    · exact Or.inr ⟨dom,out,rfl⟩
  · intro r mem other _ p entry dom out typed
    rcases parameter_shape (checked r mem other p entry) with ⟨_,base⟩ | ⟨_,_,_,_,rfl⟩
    · rw [base] at typed
      cases typed
    · simp [parameterType?] at typed
      obtain ⟨rfl,rfl⟩ := typed
      exact ⟨_,_,rfl⟩


open ReferenceStep (disciplinedStep_raw_iff)
open ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv)

variable {b : Block} {env : RelationEnv} {first second term : Pattern}

/-- The free atoms of a language of restrictions are names. -/
def reading (b : Block) : LanguageReading :=
  { equations := .typed .raw .empty .sorts (some b.name) }

abbrev names (b : Block) : FreeTypeContext := EquationReading.nameContext (some b.name)

def domain (language : LanguageDef.Source) (b : Block) (t : Pattern) : Bool :=
  checkHasType language (names b) [] t (.base b.proc) && isObjectPattern t

def normal (language : LanguageDef.Source) (b : Block) (t : Pattern) : Pattern :=
  if domain language b t then canon b t else t

theorem context (b : Block) : BaseContext (names b) [] :=
  ⟨fun _ _ h => ⟨b.name,by simpa [names,EquationReading.nameContext] using h.symm⟩,
   fun _ mem => by cases mem⟩

theorem admitted : domain language b term = true ↔
    HasType language (names b) [] term (.base b.proc) ∧ IsObject term := by
  rw [domain,Bool.and_eq_true]
  exact ⟨fun ⟨yes,obj⟩ => ⟨(checkHasType_eq_true_iff obj).mp yes,obj⟩,
    fun ⟨typed,obj⟩ => ⟨(checkHasType_eq_true_iff obj).mpr typed,obj⟩⟩

variable [laws : BlockLanguage language b]

include laws

theorem typedDomain : TypedReadingDomain language (some b.name) b.proc
    (fun p => domain language b p = true) where
  typed := fun {_} ok => (admitted.mp ok).1
  ofTyped := fun {_} typed obj => admitted.mpr ⟨typed,obj⟩
  sortUnique := fun {_ _ _} a c obj => object_base_sort_unique
    (fun _ _ left right eq => congrArg GrammarRule.category (laws.rule_eq_of_label left right eq))
    (fun _ _ _ _ _ left right => (laws.bag_members left).2.1.trans (laws.bag_members right).2.1.symm)
    a c obj

theorem equivalent_of_sorted (ok : IsObject first)
    (chain : SortedEquiv language (names b) [] (.base b.proc) first second) :
    ObjectEquivalent env language (reading b) first second := by
  have preserve : ∀ ⦃p q⦄, SortedStep language (names b) [] (.base b.proc) p q → (IsObject p ↔ IsObject q) := by
    intro p q edge
    unfold IsObject
    rw [equationEquiv_isObject (block := b) (.rel p q edge.step)]
  refine eqvGen_map_on_domain preserve ?_ chain ok
  intro p q edge obj
  exact objectStep_of_typed_base
    ⟨⟨obj,edge.firstTyped,by simp⟩,⟨(preserve edge).mp obj,edge.secondTyped,by simp⟩,
      disciplinedStep_raw_iff.mpr ((equationStep_iff (block := b) env _).mpr edge.step)⟩

theorem equivalent_iff (x : domain language b first = true) (y : domain language b second = true) :
    ObjectEquivalent env language (reading b) first second ↔ canon b first = canon b second := by
  obtain ⟨typed,obj⟩ := admitted.mp x
  constructor
  · intro equiv
    have chain : EquationEquiv (engineBasePremises RelationEnv.empty) language first second :=
      Relation.EqvGen.mono (fun _ _ h => (equationStep_iff (block := b) env _).mp h) _ _ equiv.equivalent
    exact canon_complete obj chain
  · exact fun eq => equivalent_of_sorted obj
      (sortedEquiv_of_canon_eq (context b) typed (admitted.mp y).1 eq)

theorem canonical : Canonical env language (normal language b) (domain language b) (reading b) where
  object h := (admitted.mp h).2
  admitted_canon {term} h := by
    obtain ⟨typed,obj⟩ := admitted.mp h
    obtain ⟨typed',chain⟩ := canon_sound (block := b) (context b) typed
    rw [normal,ite_eq_left h]
    exact admitted.mpr ⟨typed',by
      unfold IsObject
      rw [← equationEquiv_isObject (block := b) chain.toEquationEquiv]
      exact obj⟩
  invariant h equiv := (typedDomain.equivalent_iff equiv).mp h
  stepsAdmitted {redex w target} _ _ _ ok := by
    unfold normal at ok
    split at ok
    · assumption
    · exact ok
  equivalent h := by
    obtain ⟨typed,obj⟩ := admitted.mp h
    rw [normal,ite_eq_left h]
    exact equivalent_of_sorted obj (canon_sound (block := b) (context b) typed).2
  same h equiv := by
    have secondOk := (typedDomain.equivalent_iff equiv).mp h
    rw [normal,normal,ite_eq_left h,ite_eq_left secondOk]
    exact (equivalent_iff h secondOk).mp equiv
  closed h := by
    have typed := (admitted.mp h).1
    rw [normal,ite_eq_left h]
    have before := typed.isWellScopedAt
    have after := (canon_sound (block := b) (context b) typed).1.isWellScopedAt
    simp only [List.length_nil] at before after
    rw [before,after]

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
