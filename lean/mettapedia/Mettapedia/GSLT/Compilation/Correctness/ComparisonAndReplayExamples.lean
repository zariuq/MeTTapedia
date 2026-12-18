module

public import Mettapedia.GSLT.Compilation.Correctness.ComparisonAndReplay
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredSearchExamples
public meta import Mettapedia.GSLT.Compilation.Correctness.ComparisonAndReplay
public meta import Mettapedia.GSLT.Compilation.Correctness.AuthoredSearchExamples

/-!
# A derived interpretation that also identifies caller variables

The source has two distinct parameters x and y. The target interprets
both by z and twice(t) by step(step(t)). A swap becomes the identity
after this interpretation. The open sequent nat(x) ⊢ nat(y) also holds
only after transport. Both facts must be witnessed at the same cone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation.Examples

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory
open WalkingParallelPair
open Mettapedia.OSLF.Binding.ContextualFamily (generator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open TheoryMaps.Controls.Doubling
open AuthoredStages.Examples (parallel support full supported free joined)
open PresentedRoutes.Presentation (Pair)

abbrev two : Frame src := ⟨Bool,fun _ => ([],())⟩
abbrev A := ofTheory TheoryMaps.Controls.Doubling.source two
abbrev B := ofTheory target singleQ

def merge : A ⟶ B where
  forms := doubleJ
  proof i := IndCompilation.open_iff.mpr (IndCompilation.Doubling.realized i)
  assign _ := generator singleQ.arity ()

def swap : A ⟶ A where
  forms := TheoryMaps.JudgmentMap.ident A.arity
  proof := (Interpretation.ident A).proof
  assign i := generator two.arity (!i)

def reset : A ⟶ A where
  forms := TheoryMaps.JudgmentMap.ident A.arity
  proof := (Interpretation.ident A).proof
  assign _ := zeroP (F := two)

def param (i : Bool) : A.Fact := natP (F := two) (generator two.arity i)
def point : B.Fact := natQ (F := singleQ) (generator singleQ.arity ())

theorem distinct : swap ≠ 𝟙 A := by
  intro eq
  have wrong := congrArg (fun f : A ⟶ A => f.judgment (param false)) eq
  change param true = param false at wrong
  cases wrong

theorem identified : swap ≫ merge = merge := by
  refine Interpretation.ext (f := swap ≫ merge) (g := merge)
    merge.forms.ident_comp ?_
  intro i
  exact ((Interpretation.term_comp swap merge (generator two.arity i)).symm.trans
    (by rfl))

theorem twice (i : Bool) :
    merge.judgment (natP (F := two) (twiceP (generator two.arity i))) =
      natQ (F := singleQ) (stepQ (stepQ (generator singleQ.arity ()))) := by
  cases i <;> rfl

theorem no_open_answer : ¬ Open.Witness A [param false] (param true) := by
  intro h
  have proof := (Open.witness_iff A [param false] (param true)).mp h
  have excludes : ∀ y : A.stage.source.Judgment,
      A.stage.source.Derives (· ∈ Open.inputs A [param false]) y →
      y ≠ (param true,()) := by
    intro y holds
    cases holds with
    | hyp mem =>
      obtain rfl := List.mem_singleton.mp mem
      intro clash
      cases clash
    | infer enabled _ =>
      obtain ⟨r,_⟩ := enabled
      let hit : A.rules.Instance (Open.label A) y.1 y.2 := r
      intro eq
      subst y
      obtain ⟨site,_,_,given,_⟩ := hit
      cases site <;> cases given
  exact excludes _ proof rfl

def leftOps : SourceOp () ≃ Bool where
  toFun | .zero => false | .twice => true
  invFun | false => .zero | true => .twice
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

def rightOps : TargetOp () ≃ Bool where
  toFun | .nil => false | .step => true
  invFun | false => .nil | true => .step
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

def leftSites : SourceSite ≃ Bool where
  toFun | .zero => false | .twice => true
  invFun | false => .zero | true => .twice
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

def rightSites : TargetSite ≃ Bool where
  toFun | .nil => false | .step => true
  invFun | false => .nil | true => .step
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

def judge : Judge ≃ Unit where
  toFun _ := ()
  invFun _ := .nat
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

def finite : FiniteGenerators A :=
  ⟨inferInstanceAs (Fintype Unit),fun _ => Fintype.ofEquiv Bool leftOps.symm,
    Fintype.ofEquiv Unit judge.symm,inferInstanceAs (Fintype Bool)⟩

def left : DecidableNames A :=
  ⟨inferInstanceAs (DecidableEq Unit),fun _ => leftOps.injective.decidableEq,
    judge.injective.decidableEq,inferInstanceAs (DecidableEq Bool)⟩

def right : DecidableNames B :=
  ⟨inferInstanceAs (DecidableEq Unit),fun _ => rightOps.injective.decidableEq,
    judge.injective.decidableEq,inferInstanceAs (DecidableEq Unit)⟩

def first : Enumeration A :=
  letI : ∀ s, Encodable (A.binding.Op s) := fun _ => Encodable.ofEquiv Bool leftOps
  letI : Encodable A.rules.Site := Encodable.ofEquiv Bool leftSites
  letI := left.sorts
  letI := left.heads
  letI := left.names
  letI := left.operations
  letI : Encodable A.frame.Names := inferInstanceAs (Encodable Bool)
  Enumeration.canonical A fun i =>
    match i with
    | .zero => ⟨0,Equiv.equivOfIsEmpty (Fin 0) Empty⟩
    | .twice => ⟨1,finOneEquiv⟩

def second : Enumeration B :=
  letI : ∀ s, Encodable (B.binding.Op s) := fun _ => Encodable.ofEquiv Bool rightOps
  letI : Encodable B.rules.Site := Encodable.ofEquiv Bool rightSites
  letI := right.sorts
  letI := right.heads
  letI := right.names
  letI := right.operations
  letI : Encodable B.frame.Names := inferInstanceAs (Encodable Unit)
  Enumeration.canonical B fun i =>
    match i with
    | .nil => ⟨0,Equiv.equivOfIsEmpty (Fin 0) Empty⟩
    | .step => ⟨1,finOneEquiv⟩

abbrev F := parallelPair merge merge

def readable : ∀ i, Enumeration (F.obj i)
  | .zero => first
  | .one => second

def names : ∀ i, DecidableNames (F.obj i)
  | .zero => left
  | .one => right

def input (_ : Bool) : ↥support.toFinset := ⟨zero,full zero⟩
def questions : Fin 1 → List Bool := fun _ => [false]
def goals : Fin 1 → Bool := fun _ => true

def pair (g : A ⟶ A) : Pair F support.toFinset :=
  ⟨A,input false,input true,𝟙 A,g⟩

def trial (law : Bool) (g : A ⟶ A) :=
  joint (parallel law) F readable names support (by decide) [0,1] input
    param questions goals (fun _ : Fin 1 => pair g) (fun _ => finite)

theorem respects : (parallel true).Respects F := by
  intro i j f g _
  cases f <;> cases g <;> rfl

theorem limit_result :
    let Y := (parallel true).diagram (free true) joined F respects
    (pair swap).agrees (free true) joined respects ∧
      Provable Y (fun _ : Bool => (parallel true).project.obj zero) param [false] true := by
  intro Y
  have hit := (joint_colimit_iff (parallel true) (free true) joined F respects readable names
    support (by decide) [0,1] supported input param questions goals
      (fun _ : Fin 1 => pair swap) (fun _ => finite)).mp
  have all := hit (show ∃ n, trial true swap n = true from ⟨46,by decide +kernel⟩)
  exact ⟨all.1 0,all.2 0⟩

#guard Encodable.decode 1 == some ((0,[(0,[])]) : PresentationSearch.Code)
#guard second.check [point,point] point (0,[(0,[])])
#guard second.check [point,point] point (0,[(1,[])])
#guard !second.check [point] point (0,[(0,[0])])
#guard !first.check [param false] (param true) (0,[(0,[])])
#guard trial true swap 46
#guard !trial true reset 46
#guard !trial false swap 46
#guard !trial true swap 36

#print axioms identified
#print axioms no_open_answer
#print axioms limit_result

/-- No amount of further parallel-path search can turn the missing
declaration into an equation. -/
theorem law_required (n : Nat) : trial false swap n = false := by
  simp only [trial,joint,PresentedRoutes.Presentation.search,
    AuthoredStages.Examples.no_cone,Option.any_none]

theorem reset_wrong : merge ≠ reset ≫ merge := by
  intro eq
  have wrong := congrArg (fun f : A ⟶ B => f.judgment (param false)) eq
  change point = natQ (F := singleQ) nilQ at wrong
  cases wrong

theorem never_reset (n : Nat) : trial true reset n = false := by
  by_contra miss
  have hit : trial true reset n = true := Bool.eq_true_of_not_eq_false miss
  obtain ⟨k,w,r,_,pairs,_⟩ :=
    (joint_iff (parallel true) F readable names support (by decide)
      [0,1] supported input param questions goals
      (fun _ : Fin 1 => pair reset) (fun _ => finite)).mp ⟨n,hit⟩
  have tip : k = one := by
    have edge := r one (full one)
    cases edge
    rfl
  subst k
  have same := pairs 0
  change (𝟙 A) ≫ F.map (r zero (full zero)) = reset ≫ F.map (r zero (full zero)) at same
  have leg : F.map (r zero (full zero)) = merge := by
    cases (r zero (full zero)) <;> rfl
  rw [leg,Category.id_comp] at same
  exact reset_wrong same

/-- Two concrete proposals for the applications of step. All other
choices are still offered at later indices. -/
def next (x : B.TermAt [] ()) : PresentationSearch.Choice B.rules B.frame :=
  ⟨TargetSite.step,fun _ => x⟩

abbrev z : B.TermAt [] () := generator singleQ.arity ()

def twoUses : Enumeration B where
  read
    | 0 => some (next z)
    | 1 => some (next (stepQ (F := singleQ) z))
    | n+2 => second.read n
  covers := by
    intro r
    obtain ⟨n,t,read,site,same,cites⟩ := second.covers r
    exact ⟨n+2,t,read,site,same,cites⟩
  equality := second.equality

def doublePoint : B.Fact := merge.judgment (natP (F := two) (twiceP (generator two.arity false)))

def twiceCode : PresentationSearch.Code := (2,[(0,[]),(1,[0]),(2,[1])])

theorem double_run : Open.Witness B [point] doublePoint :=
  (twoUses.certificate_iff [point] doublePoint).mp ⟨twiceCode,by decide +kernel⟩

#guard twoUses.check [point] doublePoint twiceCode
#guard !twoUses.check [point] doublePoint (2,[(0,[]),(1,[0]),(2,[0])])
#guard !twoUses.check [point] doublePoint (2,[(0,[]),(2,[0]),(1,[1])])

#print axioms law_required
#print axioms never_reset
#print axioms double_run

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation.Examples
