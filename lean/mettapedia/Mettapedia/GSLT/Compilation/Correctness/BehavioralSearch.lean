module

public import Mettapedia.GSLT.Compilation.Correctness.ReachabilityTransport
public import Mettapedia.GSLT.Meredith.Bisimulation

/-!
# Comparing behavior along an arbitrary filtered diagram of GSLTs

Strong bisimilarity is preserved by every arrow in the behavioral
category. Two representatives give the same element in the filtered
colimit of behavior classes exactly when their images are bisimilar at
one common stage. No persistence of individual rewrites is needed.

This observes the colimit of the sets of behavior classes. Claiming
that it is the quotient of a colimit transition system would need an
additional construction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BehavioralSearch

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Meredith.Bisimulation
open Control.FilteredEvaluationSearch (Probe)
open OpenTypingSearch (Test)

universe u

def classes : GSLT.{u} ⥤ Type u where
  obj := BisimQuotient
  map f := TypeCat.ofHom (Quotient.map f.toFun fun _ _ h => f.preserves_bisim h)
  map_id s := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Quotient.inductionOn a ?_
    intro
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Quotient.inductionOn a ?_
    intro
    rfl

variable {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]
    (D : J ⥤ GSLT.{u}) {i j : J}

noncomputable def atStage (i : J) (x : (D.obj i).Term) : colimit (D ⋙ classes) :=
  colimit.ι (D ⋙ classes) i (toBisimClass _ x)

theorem atStage_eq (x : (D.obj i).Term) (y : (D.obj j).Term) :
    atStage D i x = atStage D j y ↔
      ∃ k, ∃ f : i ⟶ k, ∃ g : j ⟶ k, (D.obj k).Bisimilar ((D.map f).toFun x) ((D.map g).toFun y) := by
  refine (Types.FilteredColimit.colimit_eq_iff (D ⋙ classes) (i := i) (j := j)
    (xi := toBisimClass _ x) (xj := toBisimClass _ y)).trans ?_
  exact exists_congr fun k => exists_congr fun f => exists_congr fun g =>
    bisimClass_eq_iff (D.obj k) ((D.map f).toFun x) ((D.map g).toFun y)

def compare {probes : Nat → List (Probe i j)} (covers : EffectivePaths.Common probes)
    (test : ∀ k a b, Test ((D.obj k).Bisimilar a b))
    (x : (D.obj i).Term) (y : (D.obj j).Term) :
    Test (atStage D i x = atStage D j y) :=
  (EffectivePaths.diagonal probes fun p =>
    test p.stage ((D.map p.first).toFun x) ((D.map p.second).toFun y)).via (by
      rw [atStage_eq]
      constructor
      · rintro ⟨_,p,_,same⟩
        exact ⟨p.stage,p.first,p.second,same⟩
      · rintro ⟨k,f,g,same⟩
        obtain ⟨n,p,hit,u,hf,hg⟩ := covers ⟨k,f,g⟩
        change f ≫ u = p.first at hf
        change g ≫ u = p.second at hg
        refine ⟨n,p,hit,?_⟩
        rw [← hf,← hg,D.map_comp,D.map_comp]
        exact (D.map u).preserves_bisim same)

#print axioms atStage_eq
#print axioms compare

open Control.ListedStageRoutes (StageArrow listed routeProbes_cofinal_of_generates)

def generated [DecidableEq J] {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {a b : J} (f : a ⟶ b), (listed arrows).multiplicativeClosure f)
    (test : ∀ k a b, Test ((D.obj k).Bisimilar a b))
    (x : (D.obj i).Term) (y : (D.obj j).Term) :=
  compare D (EffectivePaths.common_of_cofinal
    (routeProbes_cofinal_of_generates generates i j)) test x y

namespace Example

open ReachabilityTransport.Examples (switch quiet forgetting)

/-- The same diagram on which cofinal choices disagree about paths
still has a well-defined answer for behavior. -/
theorem merged :
    ¬ switch.Bisimilar false true ∧ atStage forgetting 0 false = atStage forgetting 0 true := by
  constructor
  · rintro ⟨R,⟨forth,_⟩,pair⟩
    obtain ⟨_,edge,_⟩ := forth pair (t' := true) ⟨rfl,rfl⟩
    exact Bool.false_ne_true (Eq.symm edge.1)
  · apply (atStage_eq forgetting _ _).mpr
    refine ⟨1,homOfLE (by decide : 0 ≤ 1),homOfLE (by decide : 0 ≤ 1),?_⟩
    change quiet.Bisimilar false true
    refine ⟨fun _ _ => True,⟨?_,?_⟩,trivial⟩
    · intro _ _ _ _ impossible
      exact False.elim impossible
    · intro _ _ _ _ impossible
      exact False.elim impossible

#print axioms merged

end Example

namespace Finite

variable {S : GSLT.{u}}

/-- Complete adjacency at a point can be unknown. In particular a
partial list must never serve as evidence that all replies were found. -/
structure Moves (S : GSLT.{u}) where
  read : S.Term → Option (List S.Term)
  correct : ∀ x xs, read x = some xs → ∀ y, y ∈ xs ↔ S.Step x y

abbrev Pairs (S : GSLT.{u}) := List (S.Term × S.Term)

def Rel (pairs : Pairs S) (x y : S.Term) := x = y ∨ (x,y) ∈ pairs

variable [DecidableEq S.Term] (m : Moves S)

def related (pairs : Pairs S) (x y : S.Term) : Bool := decide (x = y ∨ (x,y) ∈ pairs)

def stable (pairs : Pairs S) (p : S.Term × S.Term) : Bool :=
  match m.read p.1, m.read p.2 with
  | some xs,some ys =>
    (xs.all fun a => ys.any fun b => related (S := S) pairs a b) &&
    (ys.all fun b => xs.any fun a => related (S := S) pairs a b)
  | _,_ => false

def check (pairs : Pairs S) (x y : S.Term) : Bool :=
  related (S := S) pairs x y && pairs.all (stable m pairs)

def Matches (R : S.Term → S.Term → Prop) (x y : S.Term) :=
  (∀ a, S.Step x a → ∃ b, S.Step y b ∧ R a b) ∧
  (∀ b, S.Step y b → ∃ a, S.Step x a ∧ R a b)

theorem stable_iff (pairs : Pairs S) (x y : S.Term) :
    stable m pairs (x,y) = true ↔
      (m.read x).isSome ∧ (m.read y).isSome ∧ Matches (S := S) (Rel (S := S) pairs) x y := by
  cases hx : m.read x with
  | none => simp [stable,hx]
  | some xs =>
    cases hy : m.read y with
    | none => simp [stable,hx,hy]
    | some ys =>
      simp [stable,hx,hy,Matches,related,Rel,List.all_eq_true,List.any_eq_true,
        m.correct x xs hx,m.correct y ys hy]

theorem sound {pairs : Pairs S} {x y : S.Term} (h : check m pairs x y = true) : S.Bisimilar x y := by
  obtain ⟨pair,all⟩ := Bool.and_eq_true_iff.mp h
  have replies : ∀ a b, Rel (S := S) pairs a b → Matches (S := S) (Rel (S := S) pairs) a b := by
    rintro a b (rfl|mem)
    · exact ⟨fun t edge => ⟨t,edge,.inl rfl⟩,fun t edge => ⟨t,edge,.inl rfl⟩⟩
    · exact ((stable_iff m pairs a b).mp (List.all_eq_true.mp all _ mem)).2.2
  exact ⟨Rel (S := S) pairs,⟨fun {a b} h {_} => (replies a b h).1 _,
    fun {a b} h {_} => (replies a b h).2 _⟩,by simpa [related,Rel] using pair⟩

#print axioms sound

/-- Repeatedly discard a pair if either state has a move without
a reply. Each strict pass discards at least one pair. -/
def prune : Nat → Pairs S → Pairs S
  | 0, pairs => pairs
  | n+1, pairs =>
    let next := pairs.filter (stable m pairs)
    if next.length = pairs.length then pairs else prune n next

def refinePairs (pairs : Pairs S) := prune m pairs.length pairs

theorem closed {pairs : Pairs S} {n : Nat} (enough : pairs.length ≤ n) :
    (prune m n pairs).all (stable m (prune m n pairs)) = true := by
  induction n generalizing pairs with
  | zero =>
    have : pairs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,prune]
  | succ n ih =>
    rw [prune]
    split
    · rename_i h
      exact List.all_eq_true.mpr (List.length_filter_eq_length_iff.mp h)
    · rename_i h
      have le := (List.filter_sublist (p := stable m pairs) (l := pairs)).length_le
      exact ih (by omega)

/-- Unknown moves can prevent a positive answer, but cannot create one. -/
theorem positive {pairs : Pairs S} {x y : S.Term}
    (seen : related (S := S) (refinePairs m pairs) x y = true) : S.Bisimilar x y :=
  sound m (pairs := refinePairs m pairs)
    (Bool.and_eq_true_iff.mpr ⟨seen,closed m le_rfl⟩)

/-- Explore pairs of successors simultaneously. Diagonal pairs
close immediately, even in an infinite system. -/
structure Explored (pairs : Pairs S) : Prop where
  read : ∀ a b, (a,b) ∈ pairs → (m.read a).isSome ∧ (m.read b).isSome
  next : ∀ a b, (a,b) ∈ pairs → ∀ u v, S.Step a u → S.Step b v → Rel (S := S) pairs u v

theorem retained {seen : Pairs S} (finite : Explored m seen) (n : Nat)
    {pairs : Pairs S}
    (keep : ∀ a b, (a,b) ∈ seen → S.Bisimilar a b → (a,b) ∈ pairs) :
    ∀ a b, (a,b) ∈ seen → S.Bisimilar a b → (a,b) ∈ prune m n pairs := by
  induction n generalizing pairs with
  | zero => exact keep
  | succ n ih =>
    rw [prune]
    split
    · exact keep
    · apply ih
      intro a b mem same
      refine List.mem_filter.mpr ⟨keep a b mem same,(stable_iff m pairs a b).mpr
        ⟨(finite.read a b mem).1,(finite.read a b mem).2,?_⟩⟩
      obtain ⟨R,bisim,r⟩ := same
      have child (u v : S.Term) (left : S.Step a u) (right : S.Step b v) (rel : R u v) :
          Rel (S := S) pairs u v :=
        (finite.next a b mem u v left right).imp_right fun h => keep u v h ⟨R,bisim,rel⟩
      constructor
      · intro u left
        obtain ⟨v,right,rel⟩ := bisim.1 r left
        exact ⟨v,right,child u v left right rel⟩
      · intro v right
        obtain ⟨u,left,rel⟩ := bisim.2 r right
        exact ⟨u,left,child u v left right rel⟩

theorem decision {pairs : Pairs S} (finite : Explored m pairs) {x y : S.Term}
    (start : Rel (S := S) pairs x y) :
    related (S := S) (refinePairs m pairs) x y = true ↔ S.Bisimilar x y := by
  refine ⟨positive m, fun h => decide_eq_true ?_⟩
  exact start.imp_right fun mem =>
    retained m finite pairs.length (pairs := pairs) (fun _ _ found _ => found) x y mem h

/-- Only the eventual coverage of a given pair is required. At smaller
budgets the search may omit arbitrary pairs or leave moves unread. -/
def test (x y : S.Term) (atDepth : Nat → Moves S) (choices : Nat → Pairs S)
    (enough : ∃ n, ∀ b ≥ n, Explored (atDepth b) (choices b) ∧ Rel (S := S) (choices b) x y) :
    Test (S.Bisimilar x y) where
  run n := related (S := S) (refinePairs (atDepth n) (choices n)) x y
  sound n := positive (atDepth n)
  complete h := by
    obtain ⟨n,done⟩ := enough
    exact ⟨n,fun b hb => (decision _ (done b hb).1 (done b hb).2).mpr h⟩

#print axioms positive
#print axioms decision
#print axioms test

/-- A concrete way to obtain coverage. The two sides can have
different finite closed neighborhoods. -/
def Region (xs : List S.Term) : Prop :=
  ∀ x ∈ xs, (m.read x).isSome ∧ ∀ y, S.Step x y → y ∈ xs

omit [DecidableEq S.Term] in
theorem product {xs ys : List S.Term} (left : Region m xs) (right : Region m ys) :
    Explored m (xs.product ys) where
  read a b mem := by
    obtain ⟨l,r⟩ := List.mem_product.mp mem
    exact ⟨(left a l).1,(right b r).1⟩
  next a b mem u v first second := by
    obtain ⟨l,r⟩ := List.mem_product.mp mem
    exact .inr (List.mem_product.mpr ⟨(left a l).2 u first,(right b r).2 v second⟩)

def localTest {xs ys : List S.Term} (left : Region m xs) (right : Region m ys)
    {x y : S.Term} (a : x ∈ xs) (b : y ∈ ys) : Test (S.Bisimilar x y) :=
  test x y (fun _ => m) (fun _ => xs.product ys) ⟨0,fun _ _ =>
    ⟨product m left right,.inr (List.mem_product.mpr ⟨a,b⟩)⟩⟩

/-- An explicitly finite stage with decidable one-step transitions. -/
def table (S : GSLT.{u}) (states : List S.Term) (full : ∀ a, a ∈ states) [DecidableRel S.Step] : Moves S where
  read x := some (states.filter fun y => decide (S.Step x y))
  correct x xs h y := by
    cases h
    simp [full]

def finiteTest (S : GSLT.{u}) (states : List S.Term) (full : ∀ a, a ∈ states)
    [DecidableEq S.Term] [DecidableRel S.Step]
    (x y : S.Term) : Test (S.Bisimilar x y) :=
  let all : Region (table S states full) states := fun _ _ => ⟨rfl,fun y _ => full y⟩
  localTest (table S states full) all all (full x) (full y)

#print axioms finiteTest

theorem finiteTest_iff (S : GSLT.{u}) (states : List S.Term) (full : ∀ a, a ∈ states)
    [DecidableEq S.Term] [DecidableRel S.Step] (x y : S.Term) :
    (finiteTest S states full x y).run 0 = true ↔ S.Bisimilar x y := by
  have region : Region (table S states full) states := fun _ _ => ⟨rfl,fun y _ => full y⟩
  exact decision _ (product _ region region) (.inr (List.mem_product.mpr ⟨full x, full y⟩))

/-- An arrow between explicitly finite presentations can be checked
on its source pairs. The term map may identify states and erase moves. -/
def preserves (S T : GSLT.{u}) (xs : List S.Term) (ys : List T.Term)
    (left : ∀ x, x ∈ xs) (right : ∀ y, y ∈ ys)
    [DecidableEq S.Term] [DecidableEq T.Term] [DecidableRel S.Step] [DecidableRel T.Step]
    (f : S.Term → T.Term) : Bool :=
  xs.all fun a => xs.all fun b =>
    !(finiteTest S xs left a b).run 0 || (finiteTest T ys right (f a) (f b)).run 0

theorem preserves_iff (S T : GSLT.{u}) (xs : List S.Term) (ys : List T.Term)
    (left : ∀ x, x ∈ xs) (right : ∀ y, y ∈ ys)
    [DecidableEq S.Term] [DecidableEq T.Term] [DecidableRel S.Step] [DecidableRel T.Step]
    (f : S.Term → T.Term) :
    preserves S T xs ys left right f = true ↔ ∃ e : GSLT.Morphism S T, e.toFun = f := by
  simp only [preserves,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    finiteTest_iff]
  constructor
  · intro test
    exact ⟨⟨f,fun {a b} h => (test a (left a) b (left b)).resolve_left (not_not.mpr h)⟩,rfl⟩
  · rintro ⟨e,rfl⟩ a _ b _
    exact or_iff_not_imp_left.mpr fun h => e.preserves_bisim (not_not.mp h)

#print axioms preserves_iff

end Finite

/-- For finite stages the forward search requires no oracle for
bisimilarity. Stage maps and their generators are the given diagram. -/
def finiteStages [DecidableEq J] {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {a b : J} (f : a ⟶ b), (listed arrows).multiplicativeClosure f)
    (states : ∀ k, List (D.obj k).Term) (full : ∀ k a, a ∈ states k) [∀ k, DecidableEq (D.obj k).Term]
    [∀ k, DecidableRel (D.obj k).Step] (x : (D.obj i).Term) (y : (D.obj j).Term) :
    Test (atStage D i x = atStage D j y) :=
  generated D generates (fun k => Finite.finiteTest (D.obj k) (states k) (full k)) x y

#print axioms finiteStages

namespace Example

open ReachabilityTransport.Examples (switch quiet)

/-- The two switch positions form a complete finite presentation.
Compare the two directions of the same identity on states. -/
def switches : List switch.Term := [false,true]
def resting : List quiet.Term := [false,true]

theorem all_switches : ∀ a, a ∈ switches := by
  change ∀ a : Bool, a ∈ [false,true]
  decide +kernel

theorem all_resting : ∀ a, a ∈ resting := by
  change ∀ a : Bool, a ∈ [false,true]
  decide +kernel

local instance : DecidableEq switch.Term := (inferInstance : DecidableEq Bool)
local instance : DecidableEq quiet.Term := (inferInstance : DecidableEq Bool)
local instance : DecidableRel switch.Step := (inferInstance : DecidableRel (fun a b : Bool => a = false ∧ b = true))
local instance : DecidableRel quiet.Step := fun _ _ => isFalse id

theorem drops_move :
    Finite.preserves switch quiet switches resting all_switches all_resting (fun a => a) = true := by
  decide +kernel

theorem splits_class :
    Finite.preserves quiet switch resting switches all_resting all_switches (fun a => a) = false := by
  decide +kernel

theorem no_reverse_map : ¬ ∃ e : GSLT.Morphism quiet switch, e.toFun = (fun a => a) := by
  intro e
  have accepted := (Finite.preserves_iff quiet switch resting switches all_resting all_switches _).mpr e
  rw [splits_class] at accepted
  contradiction

#print axioms drops_move
#print axioms splits_class
#print axioms no_reverse_map

end Example

/-- Reflexivizing the step destroys every strong unlabelled distinction.
The other side can always stay put. -/
theorem closure_indiscrete (S : GSLT.{u}) (x y : S.Term) : S.closure.Bisimilar x y := by
  refine ⟨fun _ _ => True,⟨?_,?_⟩,trivial⟩
  · intro _ b _ _ _
    exact ⟨b,GSLT.closure_step_refl (S := S) b,trivial⟩
  · intro a _ _ _ _
    exact ⟨a,GSLT.closure_step_refl (S := S) a,trivial⟩

/-! ## Observing a single contraction under a supplied boundary policy -/

namespace Compiled

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ScopedContexts
open ScopedPremiseCorrespondence.ToTransform (Image)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open ConditionalExecution (conversion)

variable (select : Nat → Bool) (policy : InternalBoundaryPolicy)
    (env : Engine.RelationEnv) (lang : LanguageDef.Source)

/-- The root uses the public schematic matching and emission instructions.
An internal call can use the spelling as given, a supplied list or a
specified equivalence. The outer equations always use the declared
recursive closure. -/
def contraction {n : ℕ} (image : Image n) : Pattern → Pattern → Prop :=
  match policy with
  | .presentation => fun x y =>
    ∃ w, Focused select (converted ⊥ image) (modulo ⊥ image) x w y
  | .presented choices => ListedExecution.edge choices image select
  | .equational T => fun x y =>
    ∃ w, Focused select (converted T image) (modulo T image) x w y

theorem contraction_iff (x y : Pattern) :
    contraction select policy (PresentedCalls.code env lang) x y ↔ StepWith policy env lang x y := by
  cases policy with
  | presentation => exact exists_congr fun w => fires_iff env lang .presentation select x w y
  | presented choices => exact exists_congr fun w => ListedExecution.focus_iff choices env lang select x y w
  | equational T => exact exists_congr fun w => modulo_iff_at env lang select .schematic T x y w

def graph {n : Nat} (lib : PathsModulo.Library n) :=
  equalityGSLT Pattern fun s t => ∃ a b, conversion lib s a ∧
    contraction select policy lib.image a b ∧ conversion lib b t

abbrev written := atPolicy env lang policy

theorem outgoing_iff (x y : Pattern) :
    (graph select policy (compile env lang)).Step x y ↔ (written policy env lang).Step x y := by
  change (∃ a b, conversion (compile env lang) x a ∧
      contraction select policy (PresentedCalls.code env lang) a b ∧ conversion (compile env lang) b y) ↔ _
  exact exists_congr fun a => exists_congr fun b =>
    and_congr (ConditionalExecution.conversion_iff env lang .schematic x a)
      (and_congr (contraction_iff select policy env lang a b)
        (ConditionalExecution.conversion_iff env lang .schematic b y))

theorem bisimilar_iff (x y : Pattern) :
    (graph select policy (compile env lang)).Bisimilar x y ↔
      (written policy env lang).Bisimilar x y := by
  let G := graph select policy (compile env lang)
  let W := written policy env lang
  exact ⟨GSLT.bisimilar_map_of_step_iff (source := G) (target := W) (Equiv.refl Pattern)
      (outgoing_iff select policy env lang),
    GSLT.bisimilar_map_of_step_iff (source := W) (target := G) (Equiv.refl Pattern)
      (fun a b => (outgoing_iff select policy env lang a b).symm)⟩

/-- Changing only which instructions execute by context descent
cannot change the result of a behavioral comparison. -/
theorem descent_independent (other : Nat → Bool) (x y : Pattern) :
    (graph select policy (compile env lang)).Bisimilar x y ↔
      (graph other policy (compile env lang)).Bisimilar x y :=
  (bisimilar_iff select policy env lang x y).trans (bisimilar_iff other policy env lang x y).symm

#print axioms closure_indiscrete
#print axioms outgoing_iff
#print axioms bisimilar_iff

/-- Local bisimulation evidence from a finite subgraph of the compiled
rules is a source comparison. No completeness assumption on the rest
of the language is needed. -/
theorem checked (moves : Finite.Moves (graph select policy (compile env lang)))
    (pairs : List (Pattern × Pattern)) (x y : Pattern)
    (accepted : @Finite.check _ (inferInstance : DecidableEq Pattern) moves pairs x y = true) :
    (written policy env lang).Bisimilar x y :=
  (bisimilar_iff select policy env lang x y).mp
    (@Finite.sound _ (inferInstance : DecidableEq Pattern) moves pairs x y accepted)

#print axioms checked

end Compiled

/-! ## Observing one genuine contraction

Behavior is compared before path closure. In particular a state with
no enabled rule must be able to differ from a looping state even when
both can reach themselves by a path of length zero.
-/
namespace Scoped

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open ScopedContexts (Reading compile source fires move)
open ConditionalExecution (conversion)

variable (select : Nat → Bool) (mode : Reading) (env : Engine.RelationEnv) (lang : LanguageDef.Source)

def graph {n : Nat} (lib : PathsModulo.Library n) :=
  equalityGSLT Pattern (fun s t => ∃ a b w, conversion lib s a ∧
    fires mode select lib a w b ∧ conversion lib b t)

theorem outgoing_iff (s t : Pattern) :
    (graph select mode (compile env lang)).Step s t ↔ (source env lang mode).Step s t :=
  ScopedContexts.step_iff env lang mode select s t

theorem bisimilar_iff (x y : Pattern) :
    (graph select mode (compile env lang)).Bisimilar x y ↔
      (source env lang mode).Bisimilar x y := by
  let G := graph select mode (compile env lang)
  let W := source env lang mode
  exact ⟨GSLT.bisimilar_map_of_step_iff (source := G) (target := W) (Equiv.refl Pattern)
      (outgoing_iff select mode env lang),
    GSLT.bisimilar_map_of_step_iff (source := W) (target := G) (Equiv.refl Pattern)
      (fun a b => (outgoing_iff select mode env lang a b).symm)⟩

theorem descent_independent (other : Nat → Bool) (x y : Pattern) :
    (graph select mode (compile env lang)).Bisimilar x y ↔
      (graph other mode (compile env lang)).Bisimilar x y :=
  (bisimilar_iff select mode env lang x y).trans (bisimilar_iff other mode env lang x y).symm

theorem checked (moves : Finite.Moves (graph select mode (compile env lang)))
    (pairs : List (Pattern × Pattern)) (x y : Pattern)
    (accepted : @Finite.check _ (inferInstance : DecidableEq Pattern) moves pairs x y = true) :
    (source env lang mode).Bisimilar x y :=
  (bisimilar_iff select mode env lang x y).mp
    (@Finite.sound _ (inferInstance : DecidableEq Pattern) moves pairs x y accepted)

#print axioms bisimilar_iff
#print axioms descent_independent
#print axioms checked

end Scoped

end Mettapedia.GSLT.Compilation.Correctness.BehavioralSearch
