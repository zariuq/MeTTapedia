module

public import Mettapedia.GSLT.Core.IndModal
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
public import Mettapedia.GSLT.Compilation.Correctness.ScopedGrades

/-!
# Observations of the authored compiler

A map of primitive steps, a map of paths, a covering map and a map of
behavior classes have different information. All four use the same
emitted program, with the variance of their respective categories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom Represents)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open IndexedOperational IndexedOperational.OperationalColimits

/-- A direct step and its compiled witness are interchangeable even at
a state with arbitrarily many branches. -/
def Stage.cover (A : Stage) : (⟨A.source⟩ : CoveredTheory) ≅ ⟨A.execution⟩ :=
  OperationalTheory.coverIso A.comparison

def Stage.paths (A : Stage) : (⟨A.source⟩ : PathTheory) ≅ ⟨A.execution⟩ where
  hom :=
    { mapTerm := id
      mapEquiv := fun h => (A.converts _ _).mpr h
      mapStep := fun h => GSLT.closure_step_of_step ((A.fires_iff _ _).mpr h) }
  inv :=
    { mapTerm := id
      mapEquiv := fun h => (A.converts _ _).mp h
      mapStep := fun h => GSLT.closure_step_of_step ((A.fires_iff _ _).mp h) }
  hom_inv_id := PathTranslation.ext rfl
  inv_hom_id := PathTranslation.ext rfl

def Stage.behavior (A : Stage) : A.source ≅ A.execution where
  hom := A.cover.hom.toBehavioralMorphism
  inv := A.cover.inv.toBehavioralMorphism
  hom_inv_id := GSLT.Morphism.ext rfl
  inv_hom_id := GSLT.Morphism.ext rfl

theorem Stage.bisimilar_iff (A : Stage) (x y : Pattern) :
    A.execution.Bisimilar x y ↔ A.source.Bisimilar x y :=
  ⟨A.behavior.inv.preserves_bisim,A.behavior.hom.preserves_bisim⟩

noncomputable section

namespace Paths

abbrev source (A : Stage) : PathTheory := ⟨A.source⟩
abbrev target (A : Stage) : PathTheory := ⟨A.execution⟩
abbrev Language := InducedCategory PathTheory source
abbrev program := Comparison.target (S := source) (T := target) Stage.paths

def comparison : IndDiagram.lift (inducedFunctor source) ≅ IndDiagram.lift program :=
  Comparison.lift (S := source) (T := target) Stage.paths

def faithful : (IndDiagram.lift program).FullyFaithful :=
  Comparison.fullyFaithful (S := source) (T := target) Stage.paths

/-- Only closure is functorial for path interpretations. A represented
one-step transition may turn into any finite path modulo conversion. -/
abbrev system (X : IndDiagram Language) := X.F ⋙ program ⋙ PathTheory.closure
abbrev atStage (X : IndDiagram Language) (i : X.I) (x : Pattern) := inject (system X) i x

theorem carry {X Y : IndDiagram Language} {i j : X.I} {u v : Y.I}
    {f : X.value ⟶ Y.value} {l : X.F.obj i ⟶ Y.F.obj u} {r : X.F.obj j ⟶ Y.F.obj v}
    (a : Represents f i u l) (b : Represents f j v r) (x y : Pattern)
    (reachable : Reduction (system X) (atStage X i x) (atStage X j y)) :
    Reduction (system Y) (atStage Y u (l.hom.mapTerm x)) (atStage Y v (r.hom.mapTerm y)) := by
  have reached := (transport (program ⋙ PathTheory.closure) f).mapStep reachable
  unfold atStage system at reached
  erw [transport_inject _ a,transport_inject _ b] at reached
  exact reached

end Paths

namespace Covered

abbrev source (A : Stage) : CoveredTheory := ⟨A.source⟩
abbrev target (A : Stage) : CoveredTheory := ⟨A.execution⟩
abbrev Language := InducedCategory CoveredTheory source
abbrev program := Comparison.target (S := source) (T := target) Stage.cover

def comparison : IndDiagram.lift (inducedFunctor source) ≅ IndDiagram.lift program :=
  Comparison.lift (S := source) (T := target) Stage.cover

def faithful : (IndDiagram.lift program).FullyFaithful :=
  Comparison.fullyFaithful (S := source) (T := target) Stage.cover

abbrev system (X : IndDiagram Language) := (mapDiagram program X).F ⋙ forgetCoverage

variable {X Y : IndDiagram Language}

def action (f : X.value ⟶ Y.value) :
    CoveredTranslation (theory (system X)) (theory (system Y)) :=
  IndDiagram.descend (𝟭 _) (coveredRealization (mapDiagram program X))
    (coveredRealization (mapDiagram program Y)) (mapHom program f)

/-- Existential and universal observations use the same valuation,
pulled back through the map of realized terms. -/
theorem tests (f : X.value ⟶ Y.value) (P : EquationPredicate (theory (system Y)))
    (x : Term (system X)) :
    let S := theory (system X)
    let T := theory (system Y)
    let m := action f
    let Q := m.toOperational.equationMap.pullback P
    (semanticDiamond S Q x ↔ semanticDiamond T P (m.mapTerm x)) ∧
    (semanticReach S Q x ↔ semanticReach T P (m.mapTerm x)) ∧
    (allNext Q x ↔ allNext P (m.mapTerm x)) ∧
    (mustReach Q x ↔ mustReach P (m.mapTerm x)) :=
  ⟨(action f).semanticDiamond_iff P x,(action f).semanticReach_iff P x,
    (action f).allNext_iff P x,(action f).mustReach_iff P x⟩

/-- An entire infinite execution lifts together. -/
theorem infinite (f : X.value ⟶ Y.value) (x : Term (system X))
    (path : Nat → Term (system Y)) (start : (action f).mapTerm x = path 0)
    (next : ∀ n, Reduction (system Y) (path n) (path (n + 1))) :
    ∃ run : Nat → Term (system X), run 0 = x ∧
      (∀ n, Reduction (system X) (run n) (run (n + 1))) ∧
      ∀ n, (action f).mapTerm (run n) = path n :=
  (action f).lift_stream x path start next

end Covered

namespace Behavior

abbrev Language := InducedCategory GSLT Stage.source
abbrev program := Comparison.target (S := Stage.source) (T := Stage.execution) Stage.behavior

def comparison : IndDiagram.lift (inducedFunctor Stage.source) ≅ IndDiagram.lift program :=
  Comparison.lift (S := Stage.source) (T := Stage.execution) Stage.behavior

def faithful : (IndDiagram.lift program).FullyFaithful :=
  Comparison.fullyFaithful (S := Stage.source) (T := Stage.execution) Stage.behavior

abbrev outputs (X : IndDiagram Language) := mapDiagram program X

abbrev atStage (X : IndDiagram Language) (i : X.I) (x : Pattern) :=
  BehavioralSearch.atStage (outputs X).F i x

/-- A purely behavioral arrow acts on classes. The equality test is
eventual bisimilarity, with no assumption that this arrow maps paths. -/
theorem equal_iff (X : IndDiagram Language) (i j : X.I) (x y : Pattern) :
    atStage X i x = atStage X j y ↔
      ∃ (k : X.I) (u : i ⟶ k) (v : j ⟶ k), (Stage.source (X.F.obj k)).Bisimilar
        ((X.F.map u).hom.toFun x) ((X.F.map v).hom.toFun y) :=
  (BehavioralSearch.atStage_eq (outputs X).F (i := i) (j := j) x y).trans
    (exists_congr fun k => exists_congr fun _ =>
      exists_congr fun _ => Stage.bisimilar_iff (X.F.obj k) _ _)

end Behavior

end


section Charges

open Mettapedia.GSLT.Control (FramedAt exists_fresh_names)
open Mettapedia.GSLT.LanguageDef (GradedLanguageDef WeightedRuleDecl)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open EvaluationScopedValues (scope scope_injective)
open AuthoredCompilation (DeclaredImage)
open ScopedGrades (Missing)
open ReferenceStep (Witness StepValid)

/-- The same site must have been cited at every fresh opening of a
binder. The concrete substitutions at those openings may differ. -/
structure Visit where
  address : Address
  site : Nat

def Visit.observe (v : Visit) : ContextualReduction.Observation :=
  ⟨v.address,fun _ w _ => ∃ bs ps, w = Witness.rule v.site bs ps⟩

private theorem encountered {F : Mettapedia.GSLT.Control.FrameSet}
    {root : Pattern → Pattern → Prop} {x place y} (step : FramedAt F root x place y) :
    ∃ a b, root a b := by
  induction step with
  | root h => exact ⟨_,_,h⟩
  | argument _ _ _ ih | consume _ _ _ ih | keep _ _ _ ih => exact ih
  | group _ _ _ h | segment _ _ h => exact ⟨_,_,h⟩
  | @port _ _ _ _ n _ _ _ _ avoid _ _ _ _ ih =>
    obtain ⟨xs,len,distinct,fresh⟩ := exists_fresh_names n avoid
    exact ih xs len distinct fresh

theorem visit_site (A : Stage) (v : Visit) {x y : Pattern}
    (seen : ContextualReduction.segment A.reading A.select A.places A.result.program
      v.observe (scope x) (scope y)) :
    ∃ r, A.definition.rewrites[v.site]? = some r := by
  obtain ⟨_,⟨_,_,_,inside,_⟩,_⟩ := (ContextualReduction.segment_iff
    A.provider A.definition A.reading A.select A.places v.observe x (scope y)).mp seen
  obtain ⟨s,t,w,⟨bs,ps,rfl⟩,fire⟩ := encountered inside
  have declared {p} (h : StepValid A.provider A.definition s (.rule v.site bs ps) t p) :
      ∃ r, A.definition.rewrites[v.site]? = some r := by
    cases h with
    | rule site | equationalRule site | presentedRule site => exact ⟨_,site⟩
  exact declared fire

/-- A charge identifies the exact compiled instruction at its address. -/
structure Charge (V : Type) where
  visit : Visit
  code : ScopedPremiseCorrespondence.ToTransform.Code
  value : V

variable {V : Type} (weights : List (WeightedRuleDecl V)) (policy : Missing V)

def charge (t : DeclaredImage) (v : Visit) : Option (Charge V) :=
  if known : v.site < t.entry.language.rewrites.length then
    let i := (⟨v.site,known⟩ : Fin t.entry.language.rewrites.length)
    let G : GradedLanguageDef V := ⟨t.entry.language,weights⟩
    (ScopedGrades.evaluate policy (G.ruleGrade? (t.entry.language.rewrites.get i))).map
      (fun cost => ⟨v,t.program.image.rules.get i,cost⟩)
  else none

theorem charge_at (A : Stage) (v : Visit) (c : Charge V) (read : charge weights policy A.result v = some c) :
    c.visit = v ∧ ∃ i : Fin A.definition.rewrites.length, i.val = v.site ∧
      c.code = ScopedPremiseCorrespondence.RequestInputs.encode .schematic (A.definition.rewrites.get i) ∧
      ScopedGrades.lookup ⟨A.definition,weights⟩ policy i.val = some c.value := by
  unfold charge at read
  split at read
  · rename_i h
    obtain ⟨x,grade,rfl⟩ := Option.map_eq_some_iff.mp read
    let i : Fin A.definition.rewrites.length := ⟨v.site,h⟩
    refine ⟨rfl,i,rfl,A.sites.1 i,?_⟩
    unfold ScopedGrades.lookup
    dsimp only
    rw [List.getElem?_eq_getElem i.isLt]
    exact grade
  · contradiction

theorem values (A : Stage) (visits : List Visit) :
    (visits.mapM (charge weights policy A.result)).map (List.map Charge.value) =
      ScopedGrades.charges ⟨A.definition,weights⟩ policy (visits.map Visit.site) := by
  induction visits with
  | nil => rfl
  | cons v visits ih =>
    unfold ScopedGrades.charges at *
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,← ih]
    let G : GradedLanguageDef V := ⟨A.result.entry.language,weights⟩
    have single : (charge weights policy A.result v).map Charge.value =
        ScopedGrades.lookup G policy v.site := by
      unfold charge ScopedGrades.lookup G
      dsimp only
      split
      · rename_i h
        rw [List.getElem?_eq_getElem h]
        simp [Function.comp_def]
      · rename_i h
        simp [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    erw [← single]
    cases charge weights policy A.result v <;> cases visits.mapM (charge weights policy A.result) <;> rfl

/-- A single compiled reading at every sufficiently large height
realizes the requested prices and exact chronological sequence.
Multiplication need not commute. -/
theorem priced_iff [Monoid V] (A : Stage) (visits : List Visit) (x y : Pattern) (amount : V) :
    (∃ (t : DeclaredImage) (N : Nat) (bill : List (Charge V)),
      (∀ n ≥ N, A.Offered n t) ∧
      ContextualReduction.Trace
        (ContextualReduction.segment A.reading A.select A.places t.program)
        (visits.map Visit.observe) (scope x) (scope y) ∧
      visits.mapM (charge weights policy t) = some bill ∧ (bill.map Charge.value).prod = amount) ↔
    ContextualReduction.Trace
      (ContextualReduction.modulo A.provider A.definition A.reading A.places)
      (visits.map Visit.observe) x y ∧
      ScopedGrades.cost ⟨A.definition,weights⟩ policy (visits.map Visit.site) = some amount := by
  have trace := ContextualReduction.trace_iff A.provider A.definition A.reading A.select
    A.places (visits.map Visit.observe) x (scope y)
  unfold ScopedGrades.cost
  rw [← values weights policy A visits]
  constructor
  · rintro ⟨t,N,bill,offered,run,charged,rfl⟩
    obtain rfl := A.offered_eq (offered N le_rfl)
    obtain ⟨z,actual,same⟩ := trace.mp run
    obtain rfl := scope_injective same
    exact ⟨actual,by rw [charged];rfl⟩
  · rintro ⟨actual,price⟩
    obtain ⟨vals,m,rfl⟩ := Option.map_eq_some_iff.mp price
    obtain ⟨bill,charged,rfl⟩ := Option.map_eq_some_iff.mp m
    obtain ⟨N,h⟩ := AuthoredCompilation.cofinal _ _ _ _ _ A.issued
    refine ⟨A.result,N,bill,?_,trace.mpr ⟨_,actual,rfl⟩,charged,rfl⟩
    intro n ge
    obtain ⟨batch,known,used⟩ := h n ge
    exact ⟨batch,known,used,rfl,rfl⟩

end Charges

namespace Region

open Mettapedia.GSLT.Ultrainfinite (StepCover)

universe u

variable {S T : GSLT.{u}}

/-- Preserve literal endpoints for the empty path. A nonempty path can
absorb its final conversion in its last contraction. -/
theorem reach_iff (S : GSLT.{u}) (x y : S.Term) :
    S.MultiStep x y ↔ x = y ∨ ∃ m, S.Step x m ∧ S.closure.Step m y := by
  constructor
  · intro p
    cases p with
    | refl => exact Or.inl rfl
    | step h tail => exact Or.inr ⟨_,h,_,tail,S.equations.iseqv.refl _⟩
  · rintro (rfl | ⟨m,first,z,tail,last⟩)
    · exact .refl _
    · induction tail generalizing x with
      | refl => exact .step (S.rewrites_resp_right first last) (.refl _)
      | step next _ ih => exact .step first (ih _ next last)

/-- Observe the graph on the selected points. This preserves literal
identity of the listed points. No saturation by equations is assumed. -/
def graph (S : GSLT.{u}) (D : List S.Term) : GSLT.{u} :=
  equalityGSLT { x // x ∈ D } (fun x y => S.Step x.val y.val)

def Closed (S : GSLT.{u}) (D : List S.Term) : Prop :=
  ∀ x ∈ D, ∀ y, S.Step x y → y ∈ D

theorem included (D : List S.Term) (h : Closed S D) :
    StepCover (graph S D) S (fun x => x.val) where
  mapStep move := move
  liftStep {x y} move := ⟨⟨y,h x.val x.property y move⟩,move,rfl⟩

/-- Two inclusions of successor sets, plus closure of the source.
The map can identify points, so equality of lists would be too strong. -/
def check {A B : Type u} [DecidableEq A] [DecidableEq B]
    (D : List A) (f : A → B) (left : A → List A) (right : B → List B) : Bool :=
  D.all fun x =>
    let targets := right (f x)
    let images := (left x).map f
    (left x).all (fun y => decide (y ∈ D)) &&
      images.all (fun z => decide (z ∈ targets)) &&
      targets.all (fun z => decide (z ∈ images))

theorem check_iff [DecidableEq S.Term] [DecidableEq T.Term]
    (D : List S.Term) (f : S.Term → T.Term)
    (left : S.Term → List S.Term) (right : T.Term → List T.Term)
    (before : ∀ x ∈ D, ∀ y, y ∈ left x ↔ S.Step x y)
    (after : ∀ x ∈ D, ∀ z, z ∈ right (f x) ↔ T.Step (f x) z) :
    check D f left right = true ↔ Closed S D ∧
      Nonempty (StepCover (graph S D) T (fun x => f x.val)) := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro done
    have stays : Closed S D := fun x hx y p => (done x hx).1.1 y ((before x hx y).mpr p)
    refine ⟨stays,⟨?_⟩⟩
    constructor
    · intro x y p
      apply (after x.val x.property (f y.val)).mp
      exact (done x.val x.property).1.2 _ (List.mem_map.mpr
        ⟨y.val,(before _ x.property _).mpr p,rfl⟩)
    · intro x z move
      obtain ⟨y,mem,eq⟩ := List.mem_map.mp
        ((done x.val x.property).2 z ((after _ x.property z).mpr move))
      exact ⟨⟨y,(done _ x.property).1.1 _ mem⟩,(before _ x.property y).mp mem,eq⟩
  · rintro ⟨closed,⟨cover⟩⟩ x hx
    refine ⟨⟨fun y h => closed x hx y ((before x hx y).mp h),?_⟩,?_⟩
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      have move := (before x hx y).mp hy
      exact (after x hx _).mpr (cover.mapStep (sourceTerm := ⟨x,hx⟩)
        (sourceTarget := ⟨y,closed x hx y move⟩) move)
    · intro z hz
      obtain ⟨y,move,eq⟩ := cover.liftStep (sourceTerm := ⟨x,hx⟩) ((after x hx z).mp hz)
      exact List.mem_map.mpr ⟨y.val,(before x hx y.val).mpr move,eq⟩

/-- A request supplies a nonempty domain, with each point named once.
Different points may have the same image. -/
def accepts {A B : Type u} [DecidableEq A] [DecidableEq B]
    (D : List A) (f : A → B) (left : A → List A) (right : B → List B) : Bool :=
  decide (D ≠ [] ∧ D.Nodup) && check D f left right

/-- Complete answers are needed only at the given sources and their
images. The conditions concern actual compiled transitions, and do not
assume that all target states are represented. -/
theorem compiled_iff (A B : Stage) (D : List Pattern) (f : Pattern → Pattern)
    (left right : Pattern → List Pattern)
    (before : ∀ x ∈ D, ∀ y, y ∈ left x ↔ A.fires A.result x y)
    (after : ∀ x ∈ D, ∀ z, z ∈ right (f x) ↔ B.fires B.result (f x) z) :
    accepts D f left right = true ↔ (D ≠ [] ∧ D.Nodup) ∧ Closed A.source D ∧
      Nonempty (StepCover (graph A.source D) B.source (fun x => f x.val)) := by
  let _ : DecidableEq A.source.Term := inferInstanceAs (DecidableEq Pattern)
  let _ : DecidableEq B.source.Term := inferInstanceAs (DecidableEq Pattern)
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right (fun _ => ?_)
  exact check_iff (S := A.source) (T := B.source) D f left right
    (fun x hx y => (before x hx y).trans (A.fires_iff x y))
    (fun x hx z => (after x hx z).trans (B.fires_iff _ _))

/-- The selected region reflects behavioral equivalence, including
cyclic behavior. No analogous claim follows for a bare list of points. -/
theorem behavior {D : List S.Term} {f : S.Term → T.Term}
    (stays : Closed S D) (cover : StepCover (graph S D) T (fun x => f x.val))
    {x y : S.Term} (hx : x ∈ D) (hy : y ∈ D) :
    S.Bisimilar x y ↔ T.Bisimilar (f x) (f y) := by
  have into := included D stays
  exact ⟨fun h => cover.preservesBisimilar
      (into.reflectsBisimilar (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) h),
    fun h => into.preservesBisimilar
      (cover.reflectsBisimilar (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) h)⟩


/-- Reading the region as a graph gives a covered translation of its
literal points. No equality of the surrounding presentation is inferred
from the table. -/
def from_region {D : List S.Term} {f : S.Term → T.Term}
    (p : StepCover (graph S D) T (fun x => f x.val)) :
    CoveredTranslation (graph S D) T where
  mapTerm x := f x.val
  mapEquiv := by
    intro x y h
    obtain rfl : x = y := h
    exact T.equations.iseqv.refl _
  cover := p

/-- Only agreement of valuations on the listed domain is needed. A
closed forward region supports both universal and existential tests. -/
theorem success {D : List S.Term} {f : S.Term → T.Term}
    (stays : Closed S D) (cover : StepCover (graph S D) T (fun x => f x.val))
    (P : EquationPredicate S) (Q : EquationPredicate T)
    (agree : ∀ x ∈ D, P.val x ↔ Q.val (f x)) {x : S.Term} (hx : x ∈ D) :
    (semanticDiamond S P x ↔ semanticDiamond T Q (f x)) ∧
    (semanticReach S P x ↔ semanticReach T Q (f x)) ∧
    (allNext P x ↔ allNext Q (f x)) ∧
    (mustReach P x ↔ mustReach Q (f x)) := by
  let L := from_region (S := S) (T := S) (f := id) (included D stays)
  let R := from_region (S := S) (T := T) (f := f) cover
  let a : (graph S D).Term := ⟨x,hx⟩
  have same : L.toOperational.equationMap.pullback P = R.toOperational.equationMap.pullback Q := by
    apply Subtype.ext
    funext y
    exact propext (agree _ y.property)
  refine ⟨?_,?_,?_,?_⟩
  · exact (L.semanticDiamond_iff P a).symm.trans
      ((iff_of_eq (congrArg (fun p => semanticDiamond (graph S D) p a) same)).trans
        (R.semanticDiamond_iff Q a))
  · exact (L.semanticReach_iff P a).symm.trans
      ((iff_of_eq (congrArg (fun p => semanticReach (graph S D) p a) same)).trans
        (R.semanticReach_iff Q a))
  · exact (L.allNext_iff P a).symm.trans
      ((iff_of_eq (congrArg (fun p => allNext p a) same)).trans (R.allNext_iff Q a))
  · exact (L.mustReach_iff P a).symm.trans
      ((iff_of_eq (congrArg (fun p => mustReach p a) same)).trans (R.mustReach_iff Q a))

theorem lift_stream {D : List S.Term} {f : S.Term → T.Term}
    (cover : StepCover (graph S D) T (fun x => f x.val))
    {x : S.Term} (hx : x ∈ D) (path : Nat → T.Term) (start : f x = path 0)
    (go : ∀ n, T.Step (path n) (path (n+1))) :
    ∃ run : Nat → S.Term, run 0 = x ∧ (∀ n, run n ∈ D) ∧
      (∀ n, S.Step (run n) (run (n+1))) ∧ ∀ n, f (run n) = path n := by
  obtain ⟨p,h,step,exactly⟩ := (from_region (S := S) (f := f) cover).lift_stream ⟨x,hx⟩ path start go
  exact ⟨fun n => (p n).val,congrArg Subtype.val h,fun n => (p n).property,step,exactly⟩


end Region

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
