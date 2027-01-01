module

public import Mettapedia.GSLT.Compilation.Correctness.ConstructorBehavior

/-!
# Comparing generated families of higher-order programs

A stage can have infinitely many concrete terms. It suffices to have a
finite presentation of the behavior of its selected constructors. The
stage still takes the compiled steps on concrete terms. The finite
relation is used only for the observation.

A change of language includes the operation on the payloads. Its finite
test checks precisely the additional condition for transporting
behavior. Paths need their own evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BehavioralFamilies

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open ConstructorBehavior
open Hosting.Soup (SourceBisimulation)
open Control.ListedStageRoutes (StageArrow listed)
open OpenTypingSearch (Test)

structure Stage where
  lang : LanguageDef.Source
  env : Engine.RelationEnv
  policy : InternalBoundaryPolicy
  select : Nat → Bool
  keys : List Key
  coverage : certified lang keys = true
  laws : respects lang keys = true

namespace Stage

variable (s : Stage)

abbrev full := executed s.lang s.env s.policy s.select
abbrev projected := projection s.lang s.env s.policy s.select s.coverage
  (respects_stable s.lang s.env s.laws)

structure Point where
  term : Pattern
  key : Key
  inside : key ∈ s.keys
  observed : head term = some key

@[ext]
theorem Point.ext {a b : s.Point} (eq : a.term = b.term) : a = b := by
  obtain ⟨x,i,_,hx⟩ := a
  obtain ⟨y,j,_,hy⟩ := b
  change x = y at eq
  subst y
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  rfl

def system : GSLT := equalityGSLT s.Point fun x y => s.full.Step x.term y.term

/-- Restricting to the selected region keeps every outgoing move. -/
def inclusion : SourceBisimulation s.full s.system where
  rel x p := x = (p : s.Point).term
  functional a b := a.trans b.symm
  forth := by
    rintro a x y rfl move
    exact ⟨_,move,rfl⟩
  back := by
    rintro a b x rfl move
    let x' : s.Point := x
    obtain ⟨k,_,hk⟩ := s.projected.forth (a := x'.key) ⟨x'.inside,x'.observed⟩ move
    exact ⟨(⟨b,k,hk.1,hk.2⟩ : s.Point),move,rfl⟩

theorem at_source (x y : s.Point) :
    s.system.Bisimilar x y ↔
      (BehavioralSearch.Compiled.written s.policy s.env s.lang).Bisimilar x.term y.term :=
  (transport s.inclusion (x := x) (y := y) (a := x.term) (b := y.term) rfl rfl).trans
    (BehavioralSearch.Compiled.bisimilar_iff s.select s.policy s.env s.lang x.term y.term)

theorem decide_iff (x y : s.Point) :
    compare s.lang s.keys x.key y.key = true ↔ s.system.Bisimilar x y :=
  (compare_iff s.lang s.env s.policy s.coverage (respects_stable s.lang s.env s.laws)
    x.inside y.inside x.observed y.observed).trans (s.at_source x y).symm

def test (x y : s.Point) : Test (s.system.Bisimilar x y) where
  run _ := compare s.lang s.keys x.key y.key
  sound _ := (s.decide_iff x y).mp
  complete h := ⟨0,fun _ _ => (s.decide_iff x y).mpr h⟩

variable (t : Stage)

structure Interpretation extends Action where
  lands : ∀ a ∈ s.keys, key a ∈ t.keys

namespace Interpretation

variable {s t} (f : s.Interpretation t)

def apply (x : s.Point) : t.Point :=
  ⟨f.toAction.apply x.term,f.key x.key,f.lands _ x.inside,f.toAction.head_apply x.observed⟩

def check := preserves s.lang t.lang s.keys t.keys f.key

theorem check_iff :
    f.check = true ↔ ∀ a b, s.system.Bisimilar a b → t.system.Bisimilar (f.apply a) (f.apply b) := by
  have law := preserves_iff s.lang s.env s.policy t.env t.policy
    s.coverage (respects_stable _ _ s.laws) t.coverage (respects_stable _ _ t.laws) f.toAction f.lands
  constructor
  · intro ok a b same
    exact (t.at_source _ _).mpr ((law.mp ok) _ a.inside _ b.inside _ _ a.observed b.observed
      ((s.at_source _ _).mp same))
  · intro valid
    apply law.mpr
    intro i hi j hj x y hx hy same
    let a : s.Point := ⟨x,i,hi,hx⟩
    let b : s.Point := ⟨y,j,hj,hy⟩
    exact (t.at_source _ _).mp (valid a b ((s.at_source a b).mpr same))

def morphism (ok : f.check = true) : GSLT.Morphism s.system t.system where
  toFun := f.apply
  preserves_bisim := (f.check_iff.mp ok) _ _

end Interpretation
end Stage

#print axioms Stage.inclusion
#print axioms Stage.test
#print axioms Stage.Interpretation.check_iff

variable {J : Type} [SmallCategory J]

/-- Supply the maps on syntax, their composition, and an implementation
of each generator. There is no behavioral premise on composite maps. -/
structure Family (J : Type) [SmallCategory J] where
  stage : J → Stage
  move : ∀ {i j : J}, (i ⟶ j) → (stage i).Point → (stage j).Point
  identity : ∀ i x, move (𝟙 i) x = x
  compose : ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k) x, move (f ≫ g) x = move g (move f x)

namespace Family

variable (D : Family J)

def checked : MorphismProperty J :=
  fun i j f => ∃ op : (D.stage i).Interpretation (D.stage j), op.check = true ∧ op.apply = D.move f

theorem preserves {i j : J} {f : i ⟶ j} (gen : D.checked.multiplicativeClosure f)
    {x y : (D.stage i).Point} (h : (D.stage i).system.Bisimilar x y) :
    (D.stage j).system.Bisimilar (D.move f x) (D.move f y) := by
  induction gen with
  | of _ direct =>
    obtain ⟨op,ok,same⟩ := direct
    rw [← same]
    exact op.check_iff.mp ok x y h
  | id => simpa only [D.identity]
  | comp_of _ _ _ direct ih =>
    obtain ⟨op,ok,same⟩ := direct
    rw [D.compose,D.compose,← same]
    exact op.check_iff.mp ok _ _ (ih h)

variable {generators : Nat → Option (StageArrow J)}
    (generates : ∀ {i j : J} (f : i ⟶ j), (listed generators).multiplicativeClosure f)
    (accepted : listed generators ≤ D.checked)

include generates accepted in
theorem carried {i j : J} (f : i ⟶ j) : D.checked.multiplicativeClosure f := by
  induction generates f with
  | of g present => exact .of g (accepted g present)
  | id i => exact .id i
  | comp_of g h _ present previous => exact .comp_of g h previous (accepted h present)

def diagram : J ⥤ GSLT where
  obj i := (D.stage i).system
  map f := ⟨D.move f,fun h => D.preserves (D.carried generates accepted f) h⟩
  map_id i := GSLT.Morphism.ext (funext (D.identity i))
  map_comp f g := GSLT.Morphism.ext (funext (D.compose f g))

/-- Dovetail the generated routes and compare their images. Each local
test compares a finite graph even when the point types are infinite. -/
def compare [DecidableEq J] [IsFilteredOrEmpty J] {i j : J}
    (x : (D.stage i).Point) (y : (D.stage j).Point) :
    let F := D.diagram generates accepted
    Test (BehavioralSearch.atStage F i x = BehavioralSearch.atStage F j y) :=
  BehavioralSearch.generated (D.diagram generates accepted) generates
    (fun k a b => (D.stage k).test a b) x y

#print axioms diagram
#print axioms compare

end Family

namespace Examples

open ConstructorBehavior.Examples
open Control.ListedStageRoutes.Examples (successive)

def machine : Stage where
  lang := growing
  env := Engine.RelationEnv.empty
  policy := .presentation
  select _ := true
  keys := nodes
  coverage := verified
  laws := by decide +kernel

/-- Each arrow identifies the stopping choice with the loop,
and wraps the payload of the loop under one more binder. -/
def advance : machine.Interpretation machine where
  key a := (if a.1 = "Ready" then "Start" else a.1, a.2)
  arguments a xs :=
    ⟨xs.val.map (if a.1 = "Ready" ∨ a.1 = "Start" then box else id),
      by rw [List.length_map,xs.property]⟩
  lands := by
    intro a h
    change a ∈ nodes at h
    simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem accepted : advance.check = true := by decide +kernel

def stages : Family ℕ where
  stage _ := machine
  move {i j} _ := advance.apply^[j-i]
  identity i x := by simp
  compose := by
    intro i j k f g x
    have ij := leOfHom f
    have jk := leOfHom g
    rw [show k - i = (k - j) + (j - i) by omega,Function.iterate_add_apply]

theorem generated {a b : ℕ} (f : a ⟶ b) : (listed successive).multiplicativeClosure f := by
  have build (n : ℕ) (g : a ⟶ a+n) : (listed successive).multiplicativeClosure g := by
    induction n with
    | zero =>
      rw [Subsingleton.elim g (𝟙 a)]
      exact .id a
    | succ n ih =>
      let before := homOfLE (Nat.le_add_right a n)
      let last := homOfLE (Nat.le_succ (a+n))
      rw [Subsingleton.elim g (before ≫ last)]
      exact .comp_of before last (ih before) ⟨a+n,rfl⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  exact build n f

theorem links : listed successive ≤ stages.checked := by
  rintro i j f ⟨k,supplied⟩
  simp only [successive,Option.some.injEq] at supplied
  cases supplied
  refine ⟨advance,accepted,?_⟩
  change advance.apply = advance.apply^[i+1-i]
  simp

def firstPoint (h : String) (mem : (h,1) ∈ nodes) : machine.Point :=
  ⟨unary h seed,(h,1),mem,rfl⟩

def left := firstPoint "Start" (by decide)
def right := firstPoint "Ready" (by decide)

theorem distinct : ¬machine.system.Bisimilar left right := by
  rw [← machine.decide_iff]
  decide +kernel

def discover := stages.compare generated links (i := 0) (j := 0) left right

theorem later : ∃ n, ∀ b ≥ n, discover.run b = true := by
  apply discover.complete
  apply (BehavioralSearch.atStage_eq (stages.diagram generated links) _ _).mpr
  let f := homOfLE (by decide : 0 ≤ 1)
  refine ⟨1,f,f,?_⟩
  change machine.system.Bisimilar (advance.apply left) (advance.apply right)
  have same : advance.apply left = advance.apply right := by
    apply Stage.Point.ext
    rfl
  rw [same]
  exact machine.system.bisimilar_refl _

#print axioms distinct
#print axioms later

end Examples

end Mettapedia.GSLT.Compilation.Correctness.BehavioralFamilies
