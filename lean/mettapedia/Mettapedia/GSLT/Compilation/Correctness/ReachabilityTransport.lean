module

public import Mettapedia.GSLT.Compilation.Correctness.EffectivePaths

/-!
# When a change of language transports reachability

A term map carries all invariant reachability observations precisely
when it preserves equations and realizes each rewrite by a finite path
up to the target equations. Pulling back the predicate of one equation
class already tests both requirements.

Preservation of strong bisimilarity between pairs of terms is a
different observation. Even an injective map preserving it can erase
the only path between two distinct terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReachabilityTransport

open IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

universe u

variable {S T : GSLT.{u}}

/-- Observe a single class of target terms. -/
def atClass (T : GSLT.{u}) (y : T.Term) : EquationPredicate T where
  val x := T.Equiv x y
  property := by
    intro a b same
    exact ⟨T.equations.iseqv.trans (T.equations.iseqv.symm same),T.equations.iseqv.trans same⟩

/-- The pullback must be a property of the source equation classes. -/
def Carries (f : S.Term → T.Term) (p : EquationPredicate T) : Prop :=
  ∃ q : EquationPredicate S, (∀ x, q.val x ↔ p.val (f x)) ∧
    ∀ x, (semanticReach S q).val x → (semanticReach T p).val (f x)

theorem carries (e : PathTranslation S T) (p : EquationPredicate T) : Carries (S := S) (T := T) e.mapTerm p := by
  let f : EquationRespectingMap S T := ⟨e.mapTerm,e.mapEquiv⟩
  refine ⟨f.pullback p,fun _ => Iff.rfl,?_⟩
  rintro x ⟨z,run,ok⟩
  obtain ⟨t,path,eq⟩ := e.mapPath (a := x) (b := z) ⟨z,run,S.equations.iseqv.refl z⟩
  exact ⟨t,path,(p.property eq).mpr ok⟩

/-- Testing only classes in the image suffices for forward transport. -/
def fromClasses (f : S.Term → T.Term)
    (test : ∀ b, Carries (S := S) (T := T) f (atClass T (f b))) : PathTranslation S T where
  mapTerm := f
  mapEquiv := by
    intro a b eq
    obtain ⟨q,h,_⟩ := test b
    exact (h a).mp ((q.property eq).mpr ((h b).mpr (T.equations.iseqv.refl _)))
  mapStep := by
    intro a b edge
    obtain ⟨q,h,forward⟩ := test b
    exact forward a ⟨b,.step edge (.refl _),(h b).mpr (T.equations.iseqv.refl _)⟩

theorem transport_iff (f : S.Term → T.Term) :
    (∃ e : PathTranslation S T, e.mapTerm = f) ↔
      ∀ p : EquationPredicate T, Carries (S := S) (T := T) f p := by
  constructor
  · rintro ⟨e,rfl⟩
    exact carries e
  · intro test
    exact ⟨fromClasses f (fun b => test (atClass T (f b))),rfl⟩

/-- Reflection asks that every reachable target class is represented by
a reachable source term. The representatives need not coincide. -/
theorem reflects_iff (f : EquationRespectingMap S T) :
    (∀ p : EquationPredicate T, ∀ x, (semanticReach T p).val (f.toFun x) →
      (semanticReach S (f.pullback p)).val x) ↔
    ∀ x y, T.closure.Step (f.toFun x) y → ∃ z, S.MultiStep x z ∧ T.Equiv (f.toFun z) y := by
  constructor
  · intro reflect x y path
    exact reflect (atClass T y) x path
  · rintro lift p x ⟨y,path,seen⟩
    obtain ⟨z,run,same⟩ := lift x y ⟨y,path,T.equations.iseqv.refl _⟩
    exact ⟨z,run,(p.property same).mpr seen⟩

#print axioms transport_iff
#print axioms reflects_iff

open _root_.CategoryTheory
open Control.ListedStageRoutes (StageArrow listed routeProbes_cofinal_of_generates)
open OperationalColimits

variable {J : Type u} [SmallCategory J] (D : J ⥤ GSLT.{u})

def Transports : MorphismProperty J :=
  fun i j f => ∃ e : PathTranslation (D.obj i) (D.obj j), e.mapTerm = (D.map f).toFun

/-- It suffices to check a generating family. Compositions retain
the original term maps, including the equations between routes. -/
theorem along {arrows : MorphismProperty J} (ok : arrows ≤ Transports D)
    {i j : J} {f : i ⟶ j} (gen : arrows.multiplicativeClosure f) : Transports D f := by
  induction gen with
  | of f h => exact ok f h
  | id stage =>
    exact ⟨PathTranslation.id _,by rw [D.map_id]; rfl⟩
  | comp_of _ _ _ supplied previous =>
    obtain ⟨e,he⟩ := previous
    obtain ⟨g,hg⟩ := ok _ supplied
    refine ⟨e.comp g,?_⟩
    rw [D.map_comp]
    change g.mapTerm ∘ e.mapTerm = _
    rw [he,hg]
    rfl

variable {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {i j : J} (f : i ⟶ j), (listed arrows).multiplicativeClosure f)
    (test : ∀ {i j : J} (f : i ⟶ j), listed arrows f →
      ∀ p : EquationPredicate (D.obj j), Carries (S := D.obj i) (T := D.obj j) (D.map f).toFun p)

include generates test in
theorem carried {i j : J} (f : i ⟶ j) : Transports D f :=
  along D (arrows := listed arrows) (fun {_ _} g h => (transport_iff _).mpr (test g h)) (generates f)

def stages : J ⥤ PathTheory.{u} where
  obj i := ⟨D.obj i⟩
  map f := fromClasses (D.map f).toFun fun b =>
    (transport_iff _).mp (carried D generates test f) (atClass _ ((D.map f).toFun b))
  map_id i := PathTranslation.ext (by change (D.map (𝟙 i)).toFun = _; rw [D.map_id]; rfl)
  map_comp f g := PathTranslation.ext (by change (D.map (f ≫ g)).toFun = _; rw [D.map_comp]; rfl)

theorem stages_iff :
    (∃ F : ∀ {i j : J}, (i ⟶ j) → PathTranslation (D.obj i) (D.obj j),
      ∀ {i j} (f : i ⟶ j), (F f).mapTerm = (D.map f).toFun) ↔
      ∀ {i j} (f : i ⟶ j) (p : EquationPredicate (D.obj j)),
        Carries (S := D.obj i) (T := D.obj j) (D.map f).toFun p := by
  constructor
  · rintro ⟨F,h⟩ i j f
    exact (transport_iff _).mp ⟨F f,h f⟩
  · intro testEvery
    exact ⟨fun f => fromClasses _ (fun b => testEvery f (atClass _ _)),fun _ => rfl⟩

variable [IsFilteredOrEmpty J] [DecidableEq J]
  (search : ∀ k, EffectivePaths.Search (D.obj k).closure)

/-- Search a behavioral diagram once its generating maps have earned
the operational reading. This forms the colimit of the path diagram. -/
def between [compare : ∀ k, DecidableEq (D.obj k).Term] {i j : J} (x : (D.obj i).Term) (y : (D.obj j).Term) :
    let system := stages D generates test ⋙ PathTheory.closure
    OpenTypingSearch.Test ((theory system).MultiStep (inject system i x) (inject system j y)) :=
  by
    letI : ∀ k, DecidableEq (((stages D generates test ⋙ PathTheory.closure).obj k).theory.Term) := compare
    exact EffectivePaths.between (stages D generates test ⋙ PathTheory.closure) search
      (EffectivePaths.common_of_cofinal (routeProbes_cofinal_of_generates generates i j)) x y

def observe {i : J} (x : (D.obj i).Term)
    (p : EquationPredicate (theory (stages D generates test ⋙ PathTheory.closure)))
    (detect : ∀ k y, OpenTypingSearch.Test
      (p.val (inject (stages D generates test ⋙ PathTheory.closure) k y))) :
    OpenTypingSearch.Test ((semanticReach _ p).val (inject (stages D generates test ⋙ PathTheory.closure) i x)) :=
  EffectivePaths.observe (stages D generates test ⋙ PathTheory.closure) search
    (EffectivePaths.covers_of_common (EffectivePaths.common_of_cofinal
      (routeProbes_cofinal_of_generates generates i i))) p detect x

#print axioms stages
#print axioms between
#print axioms observe

namespace Examples

def switch := equalityGSLT Bool (fun a b => a = false ∧ b = true)
def quiet := equalityGSLT Bool (fun _ _ => False)

/-- Every pair in the target is bisimilar, including the images of
all the bisimilar source pairs. The term map even preserves equality. -/
def erase : GSLT.Morphism switch quiet where
  toFun x := x
  preserves_bisim := by
    intro a b _
    refine ⟨fun _ _ => True,⟨?_,?_⟩,trivial⟩
    · intro _ _ _ _ impossible
      exact False.elim impossible
    · intro _ _ _ _ impossible
      exact False.elim impossible

theorem loses_step :
    ¬ Carries (S := switch) (T := quiet) erase.toFun (atClass quiet true) := by
  rintro ⟨q,h,forward⟩
  have seen : q.val true := (h true).mpr rfl
  obtain ⟨last,path,finish⟩ := forward false ⟨true,.step ⟨rfl,rfl⟩ (.refl _),seen⟩
  cases path with
  | refl => exact Bool.false_ne_true finish
  | step edge _ => exact False.elim edge

theorem no_path_map : ¬ ∃ e : PathTranslation switch quiet, e.mapTerm = erase.toFun :=
  fun h => loses_step ((transport_iff _).mp h _)

def add : EquationRespectingMap quiet switch := ⟨fun x => x,fun h => h⟩

theorem quiet_eq {a b : quiet.Term} (path : quiet.MultiStep a b) : a = b := by
  cases path with
  | refl => rfl
  | step edge _ => exact False.elim edge

theorem extra_step :
    ¬ (∀ p : EquationPredicate switch, ∀ x, (semanticReach switch p).val (add.toFun x) →
      (semanticReach quiet (add.pullback p)).val x) := by
  intro reflect
  obtain ⟨z,path,eq⟩ := (reflects_iff add).mp reflect false true
    ⟨true,.step ⟨rfl,rfl⟩ (.refl _),rfl⟩
  exact Bool.false_ne_true ((quiet_eq path).trans eq)

def chain := equalityGSLT Nat (fun a b => b = a + 1)

def expand : PathTranslation switch chain where
  mapTerm x := (2 * Bool.toNat x : Nat)
  mapEquiv := by
    intro a b h
    change a = b at h
    subst b
    rfl
  mapStep := by
    rintro a b ⟨rfl,rfl⟩
    exact ⟨(2 : Nat),GSLT.MultiStep.step (S := chain) (u := (1 : Nat)) rfl
      (.step rfl (.refl _)),rfl⟩

theorem two_edges :
    (∀ p : EquationPredicate chain, Carries (S := switch) (T := chain) expand.mapTerm p) ∧
      ¬ chain.Step (expand.mapTerm false) (expand.mapTerm true) :=
  ⟨carries expand,fun eq => (by decide : (2 : Nat) ≠ 1) eq⟩

#print axioms no_path_map
#print axioms extra_step
#print axioms two_edges

end Examples

namespace Examples

open Control.FilteredEvaluationSearch (Probe Cofinal)

/-- A diagram in the behavioral category. The switch is present only
at the first index. Every later map is an identity on the two states. -/
def version : Nat → GSLT
  | 0 => switch
  | _+1 => quiet

def transition : ∀ {i j : Nat}, (i ⟶ j) → GSLT.Morphism (version i) (version j)
  | 0,0,_ => GSLT.Morphism.id _
  | 0,_+1,_ => erase
  | _+1,0,f => False.elim (Nat.not_succ_le_zero _ (leOfHom f))
  | _+1,_+1,_ => GSLT.Morphism.id _

def forgetting : ℕ ⥤ GSLT where
  obj := version
  map := transition
  map_id i := by cases i <;> rfl
  map_comp := by
    intro i j k f g
    have := leOfHom f
    have := leOfHom g
    cases i <;> cases j <;> cases k <;> first | rfl | omega

def visitAt (n : ℕ) : Probe (0 : ℕ) 0 :=
  ⟨n,homOfLE (Nat.zero_le n),homOfLE (Nat.zero_le n)⟩

def seen (p : Probe (0 : ℕ) 0) : Prop :=
  (forgetting.obj p.stage).closure.Step ((forgetting.map p.first).toFun false) ((forgetting.map p.second).toFun true)

theorem tail_cofinal (start : ℕ) : Cofinal (fun n => some (visitAt (start+n))) := by
  intro p
  refine ⟨p.stage,_,rfl,homOfLE (Nat.le_add_left _ _),?_,?_⟩ <;> exact Subsingleton.elim _ _

theorem occurs_only_at_zero (n : ℕ) : seen (visitAt n) ↔ n = 0 := by
  cases n with
  | zero => exact ⟨fun _ => rfl,fun _ => ⟨true,.step ⟨rfl,rfl⟩ (.refl _),rfl⟩⟩
  | succ n =>
    constructor
    · rintro ⟨z,path,eq⟩
      exact False.elim (Bool.false_ne_true ((quiet_eq path).trans eq))
    · intro h
      contradiction

/-- Two cofinal choices disagree about existence of a stage path.
No observation of the diagram can equal both answers. -/
theorem cofinal_disagreement :
    ¬ ∃ answer : Prop, ∀ probes : ℕ → Option (Probe (0 : ℕ) 0), Cofinal probes →
      (answer ↔ ∃ n p, probes n = some p ∧ seen p) := by
  rintro ⟨answer,correct⟩
  have yes : answer := (correct _ (tail_cofinal 0)).mpr
    ⟨0,visitAt 0,rfl,(occurs_only_at_zero 0).mpr rfl⟩
  obtain ⟨n,p,h,ok⟩ := (correct _ (tail_cofinal 1)).mp yes
  cases h
  have zero := (occurs_only_at_zero _).mp ok
  omega

#print axioms cofinal_disagreement

end Examples

end Mettapedia.GSLT.Compilation.Correctness.ReachabilityTransport
