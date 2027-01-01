module

public import Mettapedia.OSLF.MeTTaIL.ArgumentSpines

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalCaptureSetRules
public import Mettapedia.OSLF.MeTTaIL.BindingAgreement

/-!
# Freshness premises at canonical captures

A freshness premise `x # M` holds when the name `x` resolves, through the captures, to a name not free in `M` with the
captures substituted. Canonical forms write the members of collections in one order and once in a set, and keep the
names that occur (`canon_freeVars`), so canonical captures keep the free names of every subject without explicit
substitutions (`freeVars_applyBindings_canon`) and resolve every name alike. A freshness premise therefore holds at
canonical captures (`premiseCanon_freshness`), beside the queries and universally quantified premises of
`CanonicalCaptureSetRules`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.SetReadings

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars isFresh checkFreshness liftBVars liftBVars_zero)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon arrange arrange_mem to_canon BagStep canon_apply canon_collection)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-! ## Canonical forms keep the names that occur -/

theorem bagStep_freeVars_mem {left right : Pattern} (step : BagStep left right) (name : String) :
    name ∈ freeVars left ↔ name ∈ freeVars right := by
  induction step with
  | permute _ permutation =>
    simp only [freeVars, List.mem_flatMap]
    exact ⟨fun ⟨item, member, inside⟩ => ⟨item, permutation.subset member, inside⟩,
      fun ⟨item, member, inside⟩ => ⟨item, permutation.symm.subset member, inside⟩⟩
  | members same =>
    simp only [freeVars, List.mem_flatMap]
    exact ⟨fun ⟨item, member, inside⟩ => ⟨item, (same item).mp member, inside⟩,
      fun ⟨item, member, inside⟩ => ⟨item, (same item).mpr member, inside⟩⟩
  | apply _ ih => simp [freeVars, List.mem_flatMap, ih]
  | lambda _ ih => simp [freeVars, ih]
  | multiLambda _ ih => simp [freeVars, ih]
  | substBody _ ih => simp [freeVars, ih]
  | substReplacement _ ih => simp [freeVars, ih]
  | element _ ih => simp [freeVars, List.mem_flatMap, ih]

/-- **Canonical forms keep the names that occur.** -/
theorem canon_freeVars (pattern : Pattern) (name : String) : name ∈ freeVars (canon pattern) ↔ name ∈ freeVars pattern := by
  suffices keep : ∀ {a b : Pattern}, Relation.EqvGen BagStep a b → (name ∈ freeVars a ↔ name ∈ freeVars b) from
    (keep (to_canon pattern)).symm
  intro a b related
  induction related with
  | rel _ _ step => exact bagStep_freeVars_mem step name
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-! ## Canonical captures keep the free names of a subject -/

mutual
/-- **A pattern without explicit substitutions.** -/
def substFree : Pattern → Bool
  | .bvar _ | .fvar _ => true
  | .apply _ arguments => substFreeList arguments
  | .lambda _ body | .multiLambda _ _ body => substFree body
  | .subst _ _ => false
  | .collection _ elements _ => substFreeList elements

def substFreeList : List Pattern → Bool
  | [] => true
  | pattern :: patterns => substFree pattern && substFreeList patterns
end

theorem substFreeList_iff : ∀ {patterns : List Pattern}, substFreeList patterns = true ↔ ∀ pattern ∈ patterns,
    substFree pattern = true
  | [] => by simp [substFreeList]
  | _ :: _ => by simp [substFreeList, substFreeList_iff]

/-- **A spliced rest keeps its free names at canonical captures**: the canonical form of a bound collection lists the
canonical forms of its members. -/
theorem restResolution_canon (bindings : Bindings) (kind : CollType) (rest : Option String) (name : String) :
    name ∈ (restResolution (BagForms.canonBindings bindings) kind rest).1.flatMap freeVars ↔
      name ∈ (restResolution bindings kind rest).1.flatMap freeVars := by
  cases rest with
  | none => rfl
  | some spliced =>
    simp only [restResolution, BagForms.find?_canonBindings]
    cases bindings.find? (fun entry : String × Pattern => entry.1 == spliced) with
    | none => rfl
    | some entry =>
      obtain ⟨key, value⟩ := entry
      simp only [Option.map_some]
      cases value with
      | collection boundKind boundElements innerRest =>
        rw [canon_collection]
        cases innerRest with
        | some _ => rfl
        | none =>
          by_cases same : (boundKind == kind) = true
          · simp only [same, ite_true, List.mem_flatMap]
            constructor
            · rintro ⟨item, member, inside⟩
              obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp ((arrange_mem _).mp member)
              exact ⟨original, originalMember, (canon_freeVars original name).mp inside⟩
            · rintro ⟨item, member, inside⟩
              exact ⟨canon item, (arrange_mem _).mpr (List.mem_map_of_mem member),
                (canon_freeVars item name).mpr inside⟩
          · simp [same]
      | apply label arguments => rw [canon_apply]
      | _ => simp [canon]

/-- **Canonical captures keep the free names of a subject without explicit substitutions.** -/
theorem freeVars_applyBindings_canon (bindings : Bindings) (name : String) (subject : Pattern)
    (free : substFree subject = true) :
    name ∈ freeVars (applyBindings (BagForms.canonBindings bindings) subject) ↔
      name ∈ freeVars (applyBindings bindings subject) := by
  induction subject using Pattern.inductionOn with
  | hbvar index => simp [applyBindings]
  | hfvar captured =>
    rw [BagForms.applyBindings_var, BagForms.applyBindings_var, BagForms.lookup_canonBindings]
    cases Bindings.lookup bindings captured with
    | none => rfl
    | some value => exact canon_freeVars value name
  | happly label arguments recurse =>
    simp only [substFree, substFreeList_iff] at free
    simp only [applyBindings, freeVars, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨argument, member, rfl⟩, inside⟩
      exact ⟨_, ⟨argument, member, rfl⟩, (recurse argument member (free argument member)).mp inside⟩
    · rintro ⟨_, ⟨argument, member, rfl⟩, inside⟩
      exact ⟨_, ⟨argument, member, rfl⟩, (recurse argument member (free argument member)).mpr inside⟩
  | hlambda binder body recurse =>
    simp only [substFree] at free
    simpa [applyBindings, freeVars] using recurse free
  | hmultiLambda arity binders body recurse =>
    simp only [substFree] at free
    simpa [applyBindings, freeVars] using recurse free
  | hsubst body replacement _ _ => simp [substFree] at free
  | hcollection kind elements rest recurse =>
    simp only [substFree, substFreeList_iff] at free
    rw [applyBindings_collection, applyBindings_collection]
    simp only [freeVars, List.flatMap_append, List.mem_append]
    refine or_congr ?_ (restResolution_canon bindings kind rest name)
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨element, member, rfl⟩, inside⟩
      exact ⟨_, ⟨element, member, rfl⟩, (recurse element member (free element member)).mp inside⟩
    · rintro ⟨_, ⟨element, member, rfl⟩, inside⟩
      exact ⟨_, ⟨element, member, rfl⟩, (recurse element member (free element member)).mpr inside⟩

/-! ## Freshness at canonical captures -/

/-- How a freshness premise resolves its name through the captures. -/
def resolved (bindings : Bindings) (name : String) : Option String :=
  match bindings.lookup name with
  | some (.fvar other) => some other
  | some _ => none
  | none => some name

theorem resolved_canonBindings (bindings : Bindings) (name : String) :
    resolved (BagForms.canonBindings bindings) name = resolved bindings name := by
  unfold resolved
  rw [BagForms.lookup_canonBindings]
  cases Bindings.lookup bindings name with
  | none => rfl
  | some value =>
    cases value with
    | fvar other => simp [canon]
    | bvar => simp [canon]
    | apply => rw [Option.map_some, canon_apply]
    | lambda => simp [canon]
    | multiLambda => simp [canon]
    | subst => simp [canon]
    | collection => rw [Option.map_some, canon_collection]

/-- A freshness premise holds when its name resolves to a name fresh in the subject. -/
theorem mem_freshness {relEnv : RelationEnv} {language : LanguageDef.Source} {bindings : Bindings}
    {condition : FreshnessCondition} {name : String} (resolves : resolved bindings condition.varName = some name)
    (fresh : isFresh name (applyBindings bindings condition.term) = true) :
    bindings ∈ Mettapedia.OSLF.MeTTaIL.Engine.premiseStepWithEnv relEnv language bindings (.freshness condition) := by
  simp only [Mettapedia.OSLF.MeTTaIL.Engine.premiseStepWithEnv, Mettapedia.OSLF.MeTTaIL.Engine.runCall_input]
  change bindings ∈ (match resolved bindings condition.varName with
    | some x => if checkFreshness { varName := x, term := applyBindings bindings condition.term } then [bindings] else []
    | none => [])
  rw [resolves]
  simp [checkFreshness, fresh]

/-- **A freshness premise that holds at some captures holds at their canonical forms**, for a subject without
explicit substitutions; it passes the captures on unchanged. -/
theorem freshness_canon {relEnv : RelationEnv} {language : LanguageDef.Source} {condition : FreshnessCondition}
    (free : substFree condition.term = true) {bindings result : Bindings}
    (member : result ∈ Mettapedia.OSLF.MeTTaIL.Engine.premiseStepWithEnv relEnv language bindings (.freshness condition)) :
    result = bindings ∧ BagForms.canonBindings bindings ∈
      Mettapedia.OSLF.MeTTaIL.Engine.premiseStepWithEnv relEnv language (BagForms.canonBindings bindings)
        (.freshness condition) := by
  have same : result = bindings := Mettapedia.OSLF.MeTTaIL.Engine.premiseStepWithEnv_freshness_mem member
  refine ⟨same, ?_⟩
  rw [same] at member
  obtain ⟨name, resolves, fresh⟩ := Mettapedia.OSLF.MeTTaIL.Engine.premiseStepWithEnv_freshness_check member
  refine mem_freshness (name := name) ?_ ?_
  · rw [resolved_canonBindings]
    exact resolves
  · have absent : name ∉ freeVars (applyBindings bindings condition.term) := by simpa [isFresh] using fresh
    have kept : name ∉ freeVars (applyBindings (BagForms.canonBindings bindings) condition.term) := fun inside =>
      absent ((freeVars_applyBindings_canon bindings name condition.term free).mp inside)
    simpa [isFresh] using kept

/-- Test the assumption at its actual use, including a possible
quantified parameter. No subject is moved past the binder it uses. -/
def captureSpines (f : Frame) (d : Nat) (p : Pattern) : Bool :=
  (Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences (fun _ => 0) .left
    [] d p).all fun o =>
      ArgumentSpines.active f f.sites o.occurrence.name o.occurrence.path o.depth

def freshnessSpines (f : Frame) (condition : FreshnessCondition) : Bool :=
  let (n,g) := Guard.Support.prepare f condition.term
  captureSpines g (g.depth + n) (liftBVars 0 n condition.term)

open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon_idempotent)

theorem independent_same {a b x y : Pattern} (values : Same a b) (names : Same x y)
    (fresh : Guard.independent a x) : Guard.independent b y := by
  cases x with
  | fvar n =>
    have eq : y = .fvar n := by
      cases y <;> simp [Same,canon_apply,canon_collection,canon] at names ⊢
      exact names.symm
    subst y
    have unchanged : n ∈ freeVars a ↔ n ∈ freeVars b := by
      rw [← canon_freeVars a,← canon_freeVars b,show canon a = canon b from values]
    simpa [Guard.independent,checkFreshness,isFresh,unchanged] using fresh
  | bvar i =>
    have eq : y = .bvar i := by
      cases y <;> simp [Same,canon_apply,canon_collection,canon] at names ⊢
      exact names.symm
    subst y
    obtain ⟨_,lowered⟩ := Option.isSome_iff_exists.mp fresh
    obtain ⟨_,other,_⟩ := BagForms.lowerBVars?_same values i 1 lowered
    exact Option.isSome_iff_exists.mpr ⟨_,other⟩
  | _ => cases fresh

theorem same_name {f : Frame} {bs : Bindings} {n : String} {x : Pattern}
    (found : Guard.nameAt (some f) bs n = some x) :
    ∃ y, Guard.nameAt (some f) (BagForms.canonBindings bs) n = some y ∧ Same x y := by
  rw [Guard.nameAt] at found ⊢
  rw [BagForms.lookup_canonBindings]
  cases h : bs.lookup n with
  | none => rw [h] at found; cases found; exact ⟨_,rfl,rfl⟩
  | some v =>
    rw [h] at found
    exact BagForms.moveBVars_same ((canon_idempotent v).symm : Same v (canon v)) _ _ found

private theorem same_capture {f : Frame} {d : Nat} {bs : Bindings} {p a : Pattern}
    (checked : captureSpines f d p) (h : f.instantiate 0 bs [] d p = some a) :
    ∃ b, f.instantiate 0 (BagForms.canonBindings bs) [] d p = some b ∧ Same a b := by
  have observed (args : Bindings) : f.instantiate 0 args [] d p = applyBindingsMoved? f.sites args d p :=
    ArgumentSpines.instantiate args [] _ _ (List.all_eq_true.mp checked)
  simp only [observed] at h ⊢
  exact BagForms.applyBindingsMoved?_same f.sites (BagForms.bindingsSame_canon bs).symm _ _ h

/-- Open the support of the subject before comparing its captures.
Closing both results with the same telescope preserves the comparison. -/
theorem same_subject {f : Frame} {bs : Bindings} {condition : FreshnessCondition} {a : Pattern}
    (checked : freshnessSpines f condition) (h : Guard.subject (some f) bs condition.term = some a) :
    ∃ b, Guard.subject (some f) (BagForms.canonBindings bs) condition.term = some b ∧ Same a b := by
  unfold freshnessSpines at checked
  simp only [Guard.subject] at h ⊢
  generalize Guard.Support.prepare f condition.term = setup at checked h ⊢
  obtain ⟨n,g⟩ := setup
  cases n with
  | zero =>
    simp only [Nat.add_zero, liftBVars_zero] at checked
    exact same_capture checked h
  | succ n =>
    simp only [Guard.Support.read, Option.map_eq_some_iff] at h
    obtain ⟨v,read,rfl⟩ := h
    obtain ⟨b,ok,e⟩ := same_capture checked read
    exact ⟨_, by rw [Guard.Support.read,ok]; rfl,
      Mettapedia.OSLF.MeTTaIL.CanonicalBags.same_multiLambda_congr _ _ e⟩

/-- Freshness is stable under the presentation change. Both a free
name and a negative occurrence test on a local binder are covered. -/
theorem fresh_at_canon {f : Frame} {condition : FreshnessCondition} {bs result : Bindings}
    (checked : freshnessSpines f condition)
    (member : result ∈ Guard.fresh (some f) bs condition) :
    result = bs ∧ BagForms.canonBindings bs ∈ Guard.fresh (some f) (BagForms.canonBindings bs) condition := by
  rw [Guard.fresh] at member ⊢
  split at member <;> try contradiction
  rename_i a x atSubject atName
  split at member <;> try contradiction
  rename_i fresh
  obtain ⟨b,changed,values⟩ := same_subject checked atSubject
  obtain ⟨y,there,names⟩ := same_name atName
  rw [changed,there]
  exact ⟨List.mem_singleton.mp member,by simp [independent_same values names fresh]⟩

theorem premiseCanon_freshness {relEnv : RelationEnv} {language : LanguageDef.Source} {condition : FreshnessCondition}
    {f : Frame} (checked : freshnessSpines f condition) :
    PremiseCanon relEnv language f (.freshness condition) := by
  intro initial result witness valid
  cases valid with
  | base _ member =>
    rw [Inputs.scope,Guard.read_fresh] at member
    obtain ⟨same,canonical⟩ := fresh_at_canon checked member
    subst same
    exact ⟨rfl,.base _,.base rfl (by rw [Inputs.scope,Guard.read_fresh]; exact canonical),rfl⟩
  | step endpoints => cases endpoints

#print axioms premiseCanon_freshness

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.SetReadings
