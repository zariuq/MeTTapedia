module

public import Mettapedia.GSLT.Compilation.Correctness.RedexSupport
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredObservations
public import Mettapedia.GSLT.Core.OperationalColimitStageFactorization

/-!
# Normal forms of authored programs under filtered growth

Opening a binder at fresh names cannot supply a missing constructor.
A collection cut can expose its operation's unit even when absent from
the input. The check therefore accounts for all permitted cut units.

A normal form at one stage need not stay normal. It suffices to find
another certified image after every outgoing route. For maps that
implement one step by a path, the observation is instead that every
reachable endpoint is equivalent to the starting point.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RedexSupport

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Control
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (partOf Take Address)

variable {allowed : String → Prop} {s t : Pattern}
  {l : LanguageDef.Source} {frames : FrameSet}

private theorem opening (name : String) (d : ℕ) (p : Pattern) (h : ConstructorsWithin allowed p) :
    ConstructorsWithin allowed (Substitution.openBVar d (.fvar name) p) := by
  induction p using Pattern.inductionOn generalizing d with
  | hbvar i =>
    rw [Substitution.openBVar]
    split <;> trivial
  | hfvar => rw [Substitution.openBVar]; exact h
  | happly c ps ih =>
    rw [Substitution.openBVar]
    exact ⟨h.1,h.2.map fun p hp => ih p hp _ (h.2.of_mem hp)⟩
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [Substitution.openBVar,ConstructorsWithin]
    exact ih _ h
  | hsubst _ _ left right =>
    rw [Substitution.openBVar]
    exact ⟨left _ h.1,right _ h.2⟩
  | hcollection _ ps _ ih =>
    rw [Substitution.openBVar,ConstructorsWithin,constructorListWithin_iff_forall]
    exact List.forall_mem_map.mpr fun p hp => ih p hp _ (h.of_mem hp)

private theorem open_body {b body : Pattern} {n : ℕ}
    (is : binderOf b = some (n,body)) (h : ConstructorsWithin allowed b)
    (xs : List String) : ConstructorsWithin allowed (NamedFreeContext.openNames 0 xs body) := by
  have within : ConstructorsWithin allowed body := by
    cases b <;> simp only [binderOf,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at is
    all_goals obtain ⟨_,rfl⟩ := is; exact h
  suffices ∀ d, ConstructorsWithin allowed (NamedFreeContext.openNames d xs body) from this _
  clear is h
  induction xs with
  | nil => exact fun _ => within
  | cons x xs ih => exact fun d => opening x d _ (ih _)

private theorem take_part (codes : List Take) {xs : List Pattern} (has : ConstructorListWithin allowed xs) :
    ConstructorListWithin allowed (partOf codes xs) := by
  induction codes generalizing xs with
  | nil => simp [partOf]
  | cons head more ih =>
    cases xs with
    | nil => simp [partOf]
    | cons x xs =>
      rw [partOf]
      split
      · exact ih has.2
      · exact ⟨has.1,ih has.2⟩

private theorem packed (k : CollType) {u : Option String} {xs : List Pattern}
    (unit : ∀ a, u = some a → allowed a) (ok : ConstructorListWithin allowed xs) :
    ConstructorsWithin allowed (packPart k u xs) := by
  cases xs with
  | nil =>
    cases u with
    | none => exact ok
    | some a => exact ⟨unit a rfl,by simp⟩
  | cons x xs =>
    cases xs with
    | nil => exact ok.1
    | cons => exact ok

def CoversUnits (frames : FrameSet) (allowed : String → Prop) : Prop :=
  ∀ k xs rest u, frames.group () k xs rest = some (some u,()) → allowed u

theorem compatible_units (ops : includesCarriers allowed l) :
    CoversUnits (ContextualReduction.compatible l) allowed := by
  intro k xs rest u seen
  simp only [ContextualReduction.compatible,Option.map_eq_some_iff,Prod.mk.injEq] at seen
  obtain ⟨law,found,unit,_⟩ := seen
  have mem := List.mem_of_find?_eq_some found
  obtain ⟨i,_,lawAt⟩ := List.mem_filterMap.mp mem
  split at lawAt
  · next r eq =>
    split at lawAt
    · next a declared =>
      split at lawAt
      · cases lawAt
        have member : r ∈ l.terms := (List.mem_filter.mp (eq ▸ List.mem_singleton_self r)).1
        exact (ops r member a declared).2 u unit
      · contradiction
    · contradiction
  · contradiction

theorem declared_units (ops : includesCarriers allowed l) : CoversUnits (FrameSet.declared l) allowed :=
  fun k xs rest u h => compatible_units ops k xs rest u
    ((ContextualReduction.declared_sub l).group _ _ _ _ _ h)

/-- The selected subject is supported at every actual address. A port
offers a fresh opening, and a cut exposes only members and its unit. -/
theorem selected {root : Pattern → Pattern → Prop} {p : Address}
    (units : CoversUnits frames allowed) (has : ConstructorsWithin allowed s)
    (step : FramedAt frames root s p t) :
    ∃ a b, ConstructorsWithin allowed a ∧ root a b := by
  induction step with
  | root h => exact ⟨_,_,has,h⟩
  | argument _ get _ ih => exact ih (has.2.of_mem (List.mem_of_getElem? get))
  | port avoid _ get binder _ ih =>
    obtain ⟨xs,len,unique,fresh⟩ := exists_fresh_names _ avoid
    exact ih xs len unique fresh (open_body binder (has.2.of_mem (List.mem_of_getElem? get)) xs)
  | consume _ get _ ih | keep _ get _ ih => exact ih (has.of_mem (List.mem_of_getElem? get))
  | group frame _ _ fire =>
    refine ⟨_,_,packed _ ?_ (take_part _ has),fire⟩
    exact fun u eq => units _ _ _ u (eq ▸ frame)
  | segment frame _ fire =>
    refine ⟨_,_,packed _ ?_ ?_,fire⟩
    · exact fun u eq => units _ _ _ u (eq ▸ frame)
    · exact (constructorListWithin_iff_forall _).mpr fun _ h =>
        has.of_mem (List.mem_of_mem_drop (List.mem_of_mem_take h))

#print axioms selected

variable {env : Engine.RelationEnv} {alphabet names : List String}

theorem contextual (mode : ScopedContexts.Reading)
    (units : CoversUnits frames (· ∈ alphabet))
    (empty : ∀ n ∈ names, EmptyRelation env l n) (ok : check l s alphabet names)
    (event : ContextualReduction.Observation) :
    ¬ ContextualReduction.modulo env l mode frames event s t := by
  rintro ⟨redex,contractum,before,atPlace,_⟩
  obtain ⟨start,ops,laws⟩ := covers_input ok
  have reached := (scoped_conversion ops laws before).mp start
  obtain ⟨a,b,has,w,_,root⟩ := selected units reached atPlace
  have quiet := compiled_normal mode empty (included ok has)
  have E := (ReferenceStep.equivalentSetoid env l).iseqv
  exact quiet ⟨b,a,b,E.refl _,⟨w,root⟩,E.refl _⟩

open AuthoredStages (Stage)
open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational IndexedOperational.OperationalColimits

/-- A stage chooses its own constructor alphabet and empty relations.
Empty answers are assertions about the provider at that stage. -/
def Certified (A : Stage) (x : Pattern) : Prop :=
  ∃ alphabet names, check A.definition x alphabet names ∧
    CoversUnits A.places (· ∈ alphabet) ∧ ∀ n ∈ names, EmptyRelation A.provider A.definition n

theorem declared {A : Stage} (places : A.places = FrameSet.declared A.definition)
    (empty : ∀ n ∈ names, EmptyRelation A.provider A.definition n)
    (ok : check A.definition s alphabet names) : Certified A s :=
  ⟨_,_,ok,by rw [places]; exact declared_units (covers_input ok).2.1,empty⟩

theorem certified_iff {A : AuthoredStages.Stage} {x : Pattern}
    (places : A.places = Control.FrameSet.declared A.definition) :
    Certified A x ↔ ∃ names, excludes A.definition x names ∧
      ∀ n ∈ names, EmptyRelation A.provider A.definition n := by
  constructor
  · rintro ⟨a,names,ok,_,absent⟩
    exact ⟨names,(Alphabet.minimal ok).2,absent⟩
  · rintro ⟨names,checked,absent⟩
    exact declared places absent checked

#print axioms certified_iff

theorem Certified.normal {A : Stage} (cert : Certified A s) : A.execution.IsNormalForm s := by
  obtain ⟨_,_,ok,units,empty⟩ := cert
  rintro ⟨t,move⟩
  obtain ⟨event,step⟩ := (A.fires_iff s t).mp move
  exact contextual A.reading units empty ok event step

/-- A larger syntax budget can expose another reading, but it does
not change the program for this reading. -/
theorem Certified.no_event {A : Stage} (cert : Certified A s)
    {height : Nat} {program : AuthoredCompilation.DeclaredImage}
    (fromFiles : A.Offered height program) : ¬ Nonempty (A.Edge program s t) := by
  obtain rfl := A.offered_eq fromFiles
  rintro ⟨event,h⟩
  exact cert.normal ⟨t,event,h.down⟩

#print axioms Certified.normal
#print axioms Certified.no_event

/-! ## Normality after growth -/

universe u

variable {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]

/-- Every finite step starting at the limit point already has a
source at one later stage. It therefore suffices to establish normality
cofinally in the category of arrows out of the given origin. -/
theorem normal_iff (D : J ⥤ OperationalTheory.{u}) {i : J} (x : (D.obj i).theory.Term) :
    (theory D).IsNormalForm (inject D i x) ↔
      ∀ j (f : i ⟶ j), ∃ k, ∃ g : j ⟶ k,
        (D.obj k).theory.IsNormalForm ((D.map (f ≫ g)).mapTerm x) := by
  constructor
  · intro normal j f
    refine ⟨j,𝟙 j,?_⟩
    rintro ⟨b,fire⟩
    exact normal ⟨_,(reduction_from_stage_iff D x _).mpr ⟨j,f ≫ 𝟙 _,b,fire,rfl⟩⟩
  · rintro later ⟨y,step⟩
    obtain ⟨j,f,b,fire,_⟩ := (reduction_from_stage_iff D x y).mp step
    obtain ⟨k,g,quiet⟩ := later j f
    rw [D.map_comp] at quiet
    exact quiet ⟨_,(D.map g).mapStep fire⟩

/-- A proof for each later image can choose its own stage and its
own finite certificate. The stages need not reflect individual steps. -/
theorem normal_in_diagram (X : IndDiagram AuthoredStages.Language) {i : X.I} (x : Pattern)
    (later : ∀ j (f : i ⟶ j), ∃ k, ∃ g : j ⟶ k, Certified (AuthoredStages.data (X.F.obj k))
      (((AuthoredStages.system X).map (f ≫ g)).mapTerm x)) :
    (theory (AuthoredStages.system X)).IsNormalForm (AuthoredStages.atStage X i x) := by
  apply (normal_iff (AuthoredStages.system X) (i := i) x).mpr
  intro j f
  obtain ⟨k,g,cert⟩ := later j f
  exact ⟨k,g,cert.normal⟩

private theorem quiet_path {G : GSLT.{u}} {x y : G.Term}
    (normal : G.IsNormalForm x) (path : G.closure.Step x y) : G.Equiv x y := by
  obtain ⟨u,steps,eq⟩ := path
  cases steps with
  | refl => exact eq
  | step one _ => exact (normal ⟨_,one⟩).elim

/-- Under path-valued maps, a step can become an empty path. A path
out of a cofinally certified class ends in that class. This is a
two-sided characterization because conversion needs zero steps. -/
theorem paths_iff (D : J ⥤ PathTheory.{u}) {i : J} (x : (D.obj i).theory.Term)
    (later : ∀ j (f : i ⟶ j), ∃ k, ∃ g : j ⟶ k,
      (D.obj k).theory.IsNormalForm ((D.map (f ≫ g)).mapTerm x))
    (y : Term (D ⋙ PathTheory.closure)) :
    let E := D ⋙ PathTheory.closure
    (theory E).Step (inject E i x) y ↔ (theory E).Equiv (inject E i x) y := by
  intro E
  constructor
  · intro step
    obtain ⟨j,f,b,path,rfl⟩ := (reduction_from_stage_iff E (site := i) x y).mp step
    obtain ⟨k,g,quiet⟩ := later j f
    rw [D.map_comp] at quiet
    have eq := quiet_path (G := (D.obj k).theory) quiet ((D.map g).mapPath path)
    rw [inject_along E f x,inject_along E g b,inject_along E g ((E.map f).mapTerm x)]
    exact (inclusion E k).mapEquiv eq
  · intro eq
    obtain ⟨j,a,b,same,rfl,h⟩ := (equivalent_iff_has_stage_equation E).mp eq
    exact (reduction_iff_has_stage_reduction E).mpr ⟨j,a,b,same,rfl,
      ⟨a,.refl _,h⟩⟩

theorem paths_in_diagram (X : IndDiagram AuthoredStages.Paths.Language) {i : X.I} (x : Pattern)
    (later : ∀ j (f : i ⟶ j), ∃ k, ∃ g : j ⟶ k, Certified (X.F.obj k)
      (((AuthoredStages.Paths.system X).map (f ≫ g)).mapTerm x))
    (y : Term (AuthoredStages.Paths.system X)) :
    let D := AuthoredStages.Paths.system X
    (theory D).Step (AuthoredStages.Paths.atStage X i x) y ↔
      (theory D).Equiv (AuthoredStages.Paths.atStage X i x) y := by
  apply paths_iff (X.F ⋙ AuthoredStages.Paths.program) (i := i) x _ y
  intro j f
  obtain ⟨k,g,cert⟩ := later j f
  exact ⟨k,g,cert.normal⟩

#print axioms normal_in_diagram
#print axioms paths_in_diagram

namespace Examples

open ReferenceStep

/-- Add the equations and rules of the delay language to its syntax.
The provider stays empty. Both expressions are initially normal, but
only one of them can still be certified after the extension. -/
def start : LanguageDef.Source := {deeper with equations := [], rewrites := []}

def stage (n : ℕ) := ScopedContexts.source .empty (if n = 0 then start else deeper) .presentation

theorem initial {x : Pattern} : (stage 0).IsNormalForm x := by
  rintro ⟨_,_,_,_,⟨w,valid⟩,_⟩
  change StepValid _ start _ w _ .presentation at valid
  cases valid with
  | rule found _ _ _ => simp [start] at found

def growth : ℕ ⥤ OperationalTheory where
  obj n := ⟨stage n⟩
  map {i j} f := {
    mapTerm := fun x => x
    mapEquiv := by
      intro x y same
      cases i with
      | zero =>
        change (equivalentSetoid .empty start).r x y at same
        rw [equivalentSetoid_structural .empty start rfl] at same
        obtain rfl := (equivalent_iff_eq_of_isEquationFree
          (relEnv := .empty) (language := start) rfl).mp same
        exact (stage j).equations.iseqv.refl _
      | succ i =>
        cases j with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (leOfHom f))
        | succ _ => exact same
    mapStep := by
      intro x y h
      cases i with
      | zero => exact False.elim (initial ⟨_,h⟩)
      | succ i =>
        cases j with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (leOfHom f))
        | succ _ => exact h }
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

theorem stays_normal : (theory growth).IsNormalForm (inject growth 0 zero) := by
  apply (normal_iff growth (i := 0) zero).mpr
  exact fun j _ => ⟨j + 1,homOfLE (Nat.le_succ j),no_ready .presentation⟩

theorem new_step :
    let x := Pattern.apply "Other" []
    (stage 0).IsNormalForm x ∧
      (theory growth).Step (inject growth 0 x) (inject growth 0 done) := by
  intro x
  refine ⟨initial,(reduction_from_stage_iff growth (site := 0) x _).mpr
    ⟨1,homOfLE (by decide),done,?_,(inject_along growth (homOfLE (by decide : 0 ≤ 1)) done).symm⟩⟩
  have E := (stage 1).equations.iseqv
  refine ⟨x,done,E.refl _,⟨.rule 2 [] [],?_⟩,E.refl _⟩
  exact (checkStep_eq_some_iff .empty deeper (.rule 2 [] [])).mp (by decide +kernel)

#print axioms stays_normal
#print axioms new_step

end Examples
/-! ## Observations with and without a proper step -/

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-- At a certified point, a direct step is impossible. In the system
of paths, the empty path always exists. Both systems satisfy `stays`.
They agree on reachability and inevitability. The next-step tests also
need to know whether any step exists. -/
theorem observations {G : GSLT.{u}} {x : G.Term}
    (stays : ∀ y, G.Step x y → G.Equiv x y) (P : EquationPredicate G) :
    (semanticDiamond G P x ↔ G.IsRedex x ∧ P x) ∧
    (allNext P x ↔ (G.IsRedex x → P x)) ∧
    (semanticReach G P x ↔ P x) ∧ (mustReach P x ↔ P x) := by
  have within {a b : G.Term} (e : G.Equiv x a) (h : G.Step a b) : G.Equiv x b := by
    obtain ⟨z,f,q⟩ := G.rewrites_resp_left (G.equations.iseqv.symm e) h
    exact G.equations.iseqv.trans (stays _ f) (G.equations.iseqv.symm q)
  have path {a b : G.Term} (h : G.MultiStep a b) : G.Equiv x a → G.Equiv x b := by
    induction h with
    | refl => exact id
    | step one _ more => exact fun e => more (within e one)
  have hit {a : G.Term} (h : InevitableObservation.Inevitable G.Step P.val a) :
      G.Equiv x a → P x := by
    induction h with
    | hit yes => exact fun e => (P.property e).mpr yes
    | progress enabled _ more =>
      obtain ⟨b,h⟩ := enabled
      exact fun e => more b h (within e h)
  have refl := G.equations.iseqv.refl x
  refine ⟨(gsltDiamond_spec G P.val x).trans ?_,?_,(semanticReach_spec G P x).trans ?_,
    ⟨fun h => hit h refl,fun h => .hit h⟩⟩
  · exact ⟨fun ⟨b,h,p⟩ => ⟨⟨b,h⟩,(P.property (stays b h)).mpr p⟩,
      fun ⟨⟨b,h⟩,p⟩ => ⟨b,h,(P.property (stays b h)).mp p⟩⟩
  · exact ⟨fun all ⟨b,h⟩ => (P.property (stays b h)).mpr (all b h),
      fun p b h => (P.property (stays b h)).mp (p ⟨b,h⟩)⟩
  · exact ⟨fun ⟨_,h,p⟩ => (P.property (path h refl)).mpr p,fun p => ⟨x,.refl _,p⟩⟩

#print axioms observations
end Mettapedia.GSLT.Compilation.Correctness.RedexSupport
