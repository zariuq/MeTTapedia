module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationReading
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormationSites

/-! # Local constructor and sort choices for a conditional equation

A visit chooses a source ordinal and one formation of the entire law.
The choice is made in written order before either side is used as a
matcher. Both matchers use that one equation. Each has its own guard
frame because their initial captures can differ.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness

namespace ResolvedEquations

open Mettapedia.OSLF.MeTTaIL Syntax CoreReduction
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ScopedEquationExecution (Orientation orientedRule)
open EquationFormation (inOrder relative ordered_rule ordered_matcher)
open TypedOccurrenceReader (Reading Annotations written)
open LbnfDecode (Decode)
open CollectionViews (sortSide)
open ResolvedCollections (body structural Placement)

variable (notationLanguage : LanguageDef.Source) {l : LanguageDef.Source} (R : Reading l)

structure Offer where
  position : Fin l.equations.length
  annotations : Annotations notationLanguage
  arguments : EquationFormation.Types R

/-- In the executing grammar every selected constructor is already an
application. Residual collection nodes therefore have structural sort.
The local spelling was checked against the indexed original by `resolve`. -/
abbrev Formation (q : Equation) := EquationFormation.ReadingAt R ⟨q,q⟩ q

abbrev Result (source : Equation) := Σ q, Formation R (inOrder (sortSide source) q)

def check (o : Offer notationLanguage R) : Decode (Result R (l.equations.get o.position)) := do
  let source := l.equations.get o.position
  unless o.annotations.collections.all (CollectionViews.visible notationLanguage (R.lawScope o.position)) do
    throw "collection operation is outside the declaration's scope"
  let q ← resolve notationLanguage l source o.annotations.collections
  unless ResolvedCollections.paired notationLanguage (R.lawScope o.position)
      (R.scopes.map (·.marked) |>.getD []) source.left source.right q.left q.right do
    throw s!"incompatible collection operations in {q.name}"
  let active := inOrder (sortSide source) q
  let p ← written (orientedRule active .forward)
  let a := structural l p.val o.annotations.extra
  let issued ← EquationFormation.atSorts R ⟨active,active⟩ active a o.arguments
  return ⟨q,issued⟩

structure Visit where
  offer : Offer notationLanguage R
  result : Result R (l.equations.get offer.position)
  checked : check notationLanguage R offer = .ok result

def accept (o : Offer notationLanguage R) : Option (Visit notationLanguage R) :=
  match h : check notationLanguage R o with
  | .error _ => none
  | .ok result => some ⟨o,result,h⟩

theorem accept_iff (o : Offer notationLanguage R) (v : Visit notationLanguage R) :
    accept notationLanguage R o = some v ↔ v.offer = o := by
  constructor
  · intro ok
    unfold accept at ok
    split at ok
    · contradiction
    · cases ok; rfl
  · rintro rfl
    unfold accept
    split <;> rename_i eq <;> rw [v.checked] at eq
    · contradiction
    · cases eq; rfl

theorem decoded (data : List (Offer notationLanguage R)) (vs : List (Visit notationLanguage R)) :
    data.mapM (accept notationLanguage R) = some vs ↔ vs.map Visit.offer = data := by
  induction data generalizing vs with
  | nil => cases vs <;> simp
  | cons o tail ih =>
    rw [List.mapM_cons]
    cases vs with
    | nil => simp [Option.bind_eq_some_iff]
    | cons v rest => simp [Option.bind_eq_some_iff,accept_iff,ih]

namespace Visit

variable {notationLanguage R} (v : Visit notationLanguage R)

abbrev law := v.result.1
abbrev formation := v.result.2
abbrev source := l.equations.get v.offer.position
abbrev first := sortSide v.source
abbrev active := inOrder v.first v.law

theorem visible :
    v.offer.annotations.collections.all (CollectionViews.visible notationLanguage (R.lawScope v.offer.position)) := by
  have ok := v.checked
  simp only [check,bind,Except.bind] at ok
  split at ok
  · assumption
  · contradiction

theorem choices :
    resolve notationLanguage l v.source v.offer.annotations.collections = .ok v.law ∧
    ∃ p, written (orientedRule v.active .forward) = .ok p ∧
      EquationFormation.atSorts R ⟨v.active,v.active⟩ v.active
        (structural l p.val v.offer.annotations.extra) v.offer.arguments = .ok v.formation := by
  obtain ⟨o,result,ok⟩ := v
  unfold check at ok
  simp only [bind,Except.bind] at ok
  repeat' first | contradiction | split at ok
  cases ok
  refine ⟨?_,?_,?_,?_⟩ <;> assumption

theorem name : v.law.name = v.source.name := by
  obtain ⟨_,placed,read,_⟩ := resolved notationLanguage v.choices.1
  exact read.keeps.1.trans placed.name

/-- The selected formation and the signature start at the very
same source endpoint. Both instructions stay in written order. -/
theorem supplying_side :
    (∃ s, R.source.signature.rules[v.offer.position.val]? = some s ∧
      ParametricImports.ordinaryRule (ParametricDecode.heads R.source.families)
        (orientedRule v.source v.first) true = .ok s) ∧
    ∀ side, EquationFormation.atSide v.active (relative v.first side) =
      EquationFormation.atSide v.law side :=
  ⟨signature_at R v.offer.position,fun side => ordered_matcher _ side _⟩

private theorem accepted {q : Equation} {a ts} {use : EquationFormation.ReadingAt R ⟨q,q⟩ q}
    (ok : EquationFormation.atSorts R ⟨q,q⟩ q a ts = .ok use) :
    use.choice.annotations = a ∧ HEq use.choice.site.arguments ts ∧
      ∃ side tests, EquationFormation.tests (EquationFormation.atSide q side) = some tests := by
  unfold EquationFormation.atSorts at ok
  simp only [bind,Except.bind] at ok
  repeat' first | contradiction | split at ok
  rename_i enabled
  cases ok
  refine ⟨rfl,HEq.rfl,?_⟩
  cases front : EquationFormation.tests (EquationFormation.atSide q .forward) with
  | some tests => exact ⟨_,_,front⟩
  | none =>
    cases back : EquationFormation.tests (EquationFormation.atSide q .reverse) with
    | some tests => exact ⟨_,_,back⟩
    | none => simp [front,back] at enabled

/-- The inferred site contains the submitted sort vector. The reader
cannot manufacture a law for which both matchers were disabled. -/
theorem submitted :
    v.formation.choice.annotations.extra = v.offer.annotations.extra ∧
    HEq v.formation.choice.site.arguments v.offer.arguments ∧
    ∃ side tests, EquationFormation.tests (EquationFormation.atSide v.law side) = some tests := by
  obtain ⟨_,_,_,ok⟩ := v.choices
  obtain ⟨same,sorts,side,tests,enabled⟩ := accepted ok
  refine ⟨congrArg Annotations.extra same,sorts,relative v.first side,tests,?_⟩
  rw [← v.supplying_side.2,EquationFormation.relative_twice]
  exact enabled

def atMatcher : Orientation → MetavariableOccurrence → MetavariableOccurrence
  | .forward => id
  | .reverse => ScopedEquationExecution.exchangeOccurrence

private theorem recorded {q t : Equation} (side : Orientation)
    (uses : TypedOccurrenceReader.Occurrences (orientedRule t .forward))
    (kept : ∀ b, q.bindings = some b → t.bindings = some b)
    (o : MetavariableOccurrence) (member : o ∈ (body (orientedRule q side)).2) :
    ∃ u ∈ uses.sites, atMatcher side u.occurrence = o ∧
      RuleBinding.occurrenceDepthAtSite? (orientedRule t side) o.site o.path = some u.scope.length := by
  have original : ∃ row ∈ (body (orientedRule q .forward)).2, atMatcher side row = o := by
    cases side with
    | forward => exact ⟨_,member,rfl⟩
    | reverse =>
      rw [exchanged_occurrences] at member
      exact List.mem_map.mp member
  obtain ⟨row,present,rfl⟩ := original
  cases spec : q.bindings with
  | none => simp [body,orientedRule,spec] at present
  | some b =>
    have inside : row ∈ b.occurrences := by simpa [body,orientedRule,spec] using present
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp (uses.recorded b (kept b spec) row inside)
    refine ⟨u,h,rfl,?_⟩
    cases side with
    | forward => exact u.located
    | reverse => exact (ScopedEquationExecution.occurrenceDepthAtSite?_exchanged t _ _).trans u.located

/-- Each relocated occurrence is present in the typed formation. Both
matchers read the same telescope and actual argument list, with the
endpoint site exchanged when necessary. -/
theorem typed_occurrences :
    ∃ chosen : Equation,
      Placement notationLanguage l (orientedRule v.source .forward)
        (orientedRule chosen .forward) v.offer.annotations.collections ∧
      Presentation l v.first chosen v.law ∧
      ∀ side, List.Forall₂ (Linked (bareLabels notationLanguage) (orientedRule v.source side)
          (orientedRule chosen side)) (body (orientedRule v.source side)).2
            (body (orientedRule chosen side)).2 ∧
        ∀ o ∈ (body (orientedRule chosen side)).2, ∃ u ∈ v.formation.choice.occurrences.sites,
          atMatcher (relative v.first side) u.occurrence = o ∧
          RuleBinding.occurrenceDepthAtSite? (orientedRule v.law side) o.site o.path =
            some u.scope.length := by
  obtain ⟨chosen,placed,checked,links⟩ := resolved notationLanguage v.choices.1
  refine ⟨chosen,placed,checked,fun side => ⟨links side,?_⟩⟩
  rw [← ordered_rule v.first side chosen,← ordered_rule v.first side v.law]
  apply recorded (q := inOrder v.first chosen) (t := v.active) _ v.formation.choice.occurrences
  unfold active
  cases v.first with
  | forward => exact checked.keeps.2
  | reverse =>
    intro b given
    change chosen.bindings.map ScopedEquationExecution.exchangeBindings = some b at given
    obtain ⟨a,present,rfl⟩ := Option.map_eq_some_iff.mp given
    exact congrArg (Option.map ScopedEquationExecution.exchangeBindings) (checked.keeps.2 a present)

/-- With computed operands, the reversible placement reaches the
actual executable sites in either orientation. -/
theorem computed_placement {side : Orientation}
    (used : ReferenceStep.EquationClosure.needsAssignment .schematic (orientedRule v.law side)) :
    Placement notationLanguage l (orientedRule v.source .forward)
      (orientedRule v.law .forward) v.offer.annotations.collections ∧
    ∀ dir, List.Forall₂ (Linked (bareLabels notationLanguage) (orientedRule v.source dir)
        (orientedRule v.law dir)) (body (orientedRule v.source dir)).2
          (body (orientedRule v.law dir)).2 := by
  obtain ⟨q,placed,checked,links⟩ := resolved notationLanguage v.choices.1
  obtain rfl := checked.computed_eq used
  exact ⟨placed,links⟩

theorem formed :
    FamilyFormation.Formed (EquationFormation.declarations R v.formation.choice.schema)
      v.formation.choice.site.position v.formation.choice.site.arguments v.formation.choice.site.body :=
  EquationFormation.witnessed R v.formation

def direction (side : Orientation) : EquationFormation.Direction v.law side :=
  EquationFormation.ReadingAt.atMatcher (q := v.law) (first := v.first) v.formation side

def compiled := EquationFirings.declareWith .schematic v.law

theorem atSide (side : Orientation) :
    v.compiled.atSide side = EquationFirings.orient v.law side .schematic :=
  EquationFirings.atSide_declareWith _ _ _

theorem guards (side : Orientation) {tests}
    (used : EquationFormation.tests (v.compiled.atSide side) = some tests) :
    tests.length = v.law.premises.length ∧ List.Forall₂
      (fun t goal => EquationFormation.aligned [] t goal = true) tests (v.direction side).demands :=
  (v.direction side).covers used

end Visit

/-- Only complete sort assignments are enumerated. The validation
reconstructs both guard frames on the same assignment. -/
def atLevel (i : Fin l.equations.length) (n : Nat) : List (Visit notationLanguage R) :=
  let q := l.equations.get i
  (CollectionViews.choicesAt notationLanguage (R.lawScope i) (body (orientedRule q .forward))).flatMap fun cs =>
    match resolve notationLanguage l q cs with
    | .error _ => []
    | .ok chosen =>
      let active := inOrder (sortSide q) chosen
      let r := orientedRule active .forward
      match written r with
      | .error _ => []
      | .ok raw =>
        (FormationChoices.contexts (SortEnumeration.ordinary l.typeNames n)
          (TypedSourceContexts.missing (FormationChoices.schema r))).flatMap fun extra =>
          match EquationFormation.prepare R ⟨active,active⟩ active (structural l raw.val extra) with
          | .error _ => []
          | .ok s =>
            match SortInference.constraints R.source.signature s with
            | .error _ => []
            | .ok p =>
              (SortEnumeration.choices p (SortEnumeration.sorts R.source.families [] n)).filterMap
                fun args => accept notationLanguage R ⟨i,⟨extra,cs⟩,args⟩

theorem eventually (v : Visit notationLanguage R) :
    ∃ n, ∀ m ≥ n, v ∈ atLevel notationLanguage R v.offer.position m := by
  obtain ⟨choice,raw,wrote,issued⟩ := v.choices
  obtain ⟨_,s,p,_,prep,constraints,solved⟩ := EquationFormation.solved R issued
  obtain ⟨_,_,_,_,_,validated,_⟩ := EquationFormation.prepared R prep
  have ctx := (FormationChoices.specialized validated).1
  obtain ⟨j,appears⟩ := FormationChoices.contexts_eventually ctx
  obtain ⟨k,types⟩ := SortEnumeration.choices_eventually R.source.families [] solved
  obtain ⟨_,placed,_⟩ := resolved notationLanguage choice
  refine ⟨max j k,fun m le => ?_⟩
  unfold atLevel
  refine List.mem_flatMap.mpr ⟨_,CollectionViews.mem_choicesAt.mpr ⟨placed.offered,v.visible⟩,?_⟩
  change resolve notationLanguage l (l.equations.get v.offer.position) _ = _ at choice
  simp only [choice,wrote]
  refine List.mem_flatMap.mpr ⟨v.offer.annotations.extra,appears m ((Nat.le_max_left _ _).trans le),?_⟩
  simp only [prep,constraints]
  exact List.mem_filterMap.mpr ⟨_,types m ((Nat.le_max_right _ _).trans le),(accept_iff ..).mpr rfl⟩

theorem at_origin {i n} {v : Visit notationLanguage R}
    (listed : v ∈ atLevel notationLanguage R i n) : v.offer.position = i := by
  unfold atLevel at listed
  obtain ⟨_,_,found⟩ := List.mem_flatMap.mp listed
  split at found
  · contradiction
  · dsimp only at found
    split at found
    · contradiction
    · obtain ⟨_,_,typed⟩ := List.mem_flatMap.mp found
      split at typed
      · contradiction
      · split at typed
        · contradiction
        · obtain ⟨_,_,seen⟩ := List.mem_filterMap.mp typed
          exact congrArg Offer.position ((accept_iff ..).mp seen)

def table (n : Nat) : List (Visit notationLanguage R) :=
  (List.finRange l.equations.length).flatMap fun i => atLevel notationLanguage R i n

theorem ordered (n : Nat) :
    (table notationLanguage R n).map (fun v => v.offer.position) =
      (List.finRange l.equations.length).flatMap
        (fun i => List.replicate (atLevel notationLanguage R i n).length i) := by
  rw [table,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [← List.map_const']
  exact List.map_congr_left (fun _ m => at_origin notationLanguage R m)

theorem all_visits (vs : List (Visit notationLanguage R)) :
    ∃ n, ∀ m ≥ n, vs ⊆ table notationLanguage R m := by
  refine SortEnumeration.together (P := fun v m => v ∈ table notationLanguage R m) (xs := vs) ?_
  intro v _
  obtain ⟨n,later⟩ := eventually notationLanguage R v
  exact ⟨n,fun m le => List.mem_flatMap.mpr ⟨_,List.mem_finRange _,later m le⟩⟩

theorem replay_iff (o : Offer notationLanguage R) (v : Visit notationLanguage R) :
    accept notationLanguage R o = some v ↔
      ∃ n, ∀ m ≥ n, v ∈ table notationLanguage R m ∧ v.offer = o := by
  rw [accept_iff]
  constructor
  · intro same
    obtain ⟨n,all⟩ := all_visits notationLanguage R [v]
    exact ⟨n,fun m h => ⟨all m h List.mem_cons_self,same⟩⟩
  · rintro ⟨n,h⟩
    exact (h n le_rfl).2

end ResolvedEquations

namespace AuthoredCompilation.Family

open Mettapedia.GSLT.LanguageDef.ModuleSource

abbrev LawOffer (a : Family) := ResolvedEquations.Offer a.source.literals a.reading
abbrev LawVisit (a : Family) := ResolvedEquations.Visit a.source.literals a.reading

/-- Every constructor used implicitly in an equation was available at
its declaration. -/
theorem equation_operation (a : Family) (v : a.LawVisit)
    {i : Fin a.source.literals.terms.length} (used : some i ∈ v.offer.annotations.collections) :
    (a.source.literals.terms.get i).label ∈
      a.source.literalScopes.equations[v.offer.position.val]?.getD [] := by
  have allowed := List.all_eq_true.mp v.visible _ used
  simpa [CollectionViews.visible, TypedOccurrenceReader.Reading.lawScope, a.scope_eq] using allowed

/-- This is the ordinal of the written equation, prior to reading its
contextual applications. Distinct equal declarations keep their slots. -/
theorem law_origin (a : Family) (v : a.LawVisit) :
    ∃ q, a.source.spelling.equations[v.offer.position.val]? = some q ∧
      ContextualApplications.RepresentsLaw q v.source := by
  have laws := (a.source.readback a.checked).2
  have inside : v.offer.position.val < a.presentation.equations.length := v.offer.position.isLt
  have old := inside.trans_eq laws.length_eq.symm
  exact ⟨_,List.getElem?_eq_getElem old,(List.forall₂_iff_get.mp laws).2 _ old inside⟩

theorem law_name (a : Family) (v : a.LawVisit) :
    a.source.spelling.equations[v.offer.position.val]?.map OSLF.MeTTaIL.Syntax.Equation.name =
      some v.law.name := by
  obtain ⟨q,original,side,represented⟩ := a.law_origin v
  rw [original,Option.map_some,v.name]
  cases side <;> exact congrArg some (ContextualApplications.names represented)

end AuthoredCompilation.Family

#print axioms ResolvedEquations.Visit.supplying_side
#print axioms ResolvedEquations.Visit.typed_occurrences
#print axioms ResolvedEquations.Visit.computed_placement
#print axioms ResolvedEquations.Visit.guards
#print axioms ResolvedEquations.all_visits
#print axioms AuthoredCompilation.Family.equation_operation
#print axioms AuthoredCompilation.Family.law_origin

end Mettapedia.GSLT.Compilation.Correctness
