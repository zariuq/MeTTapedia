module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedBlockDiagrams
public import Mettapedia.GSLT.Compilation.Correctness.DerivedScopedCopies
public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Separators

/-!
# Readouts of translated histories

Path existence forgets the number of committed firings. Length is
preserved exactly when each translated occurrence emits a singleton.
Readout squares for partial or multivalued transport are checked on
its graph, so two choices at one source must agree at the required
observation. At a filtered realization one representing leg per source
stage suffices under functional growth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived

open _root_.CategoryTheory
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open ContextualSeparation (ReadoutSquare)

variable {A B : Stage} {f : State A → State B}

def UnitCost (u : Action A B f) : Prop :=
  ∀ {x y : State A} (e : Firing A) (h : Edge A x y e) (b : Block B (f x) (f y)),
    u e h = some b → b.val.pathLength _ = 1

theorem unit_iff (u : Action A B f) :
    UnitCost u ↔ ∀ {x y : State A} (p : Trace A x y) (q : Trace B (f x) (f y)),
      Action.walk u p = some q → q.pathLength _ = p.pathLength _ := by
  constructor
  · intro unit x y p
    induction p with
    | nil =>
      intro q hit
      cases hit
      rfl
    | @cons x y z e h t ih =>
      intro q hit
      rw [Action.walk] at hit
      obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp rest
      rw [EventPath.pathLength_append,unit e h b hb,ih _ hv,EventPath.pathLength]
  · intro preserve x y e h b hit
    have sent : Action.walk u (EventPath.cons (site := e) h (.nil y)) = some b.val := by
      erw [Action.walk.eq_2]
      refine Option.bind_eq_some_iff.mpr ⟨b,hit,?_⟩
      simp [Action.walk]
    simpa [EventPath.pathLength] using preserve _ _ sent

theorem strict_unit {X Y : Interpretations.Object} (a : X ⟶ Y) :
    UnitCost (Action.strict a) := by
  intro x y e h b hit
  cases hit
  rfl

theorem sites_length {x y : State A} (p : Trace A x y) :
    (p.sites _).length = p.pathLength _ := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [EventPath.sites,List.length_cons,EventPath.pathLength,ih,Nat.add_comm]

theorem length_change {x y : State A} (u : Action A B f)
    (src : Block A x y) (out : Block B (f x) (f y))
    (hit : Action.walk u src.val = some out.val) (oneStep : src.val.pathLength _ = 1)
    (twoSteps : out.val.pathLength _ = 2) :
    ∃ (leg : Arrow ⟨A⟩ ⟨B⟩) (p : History A) (q : History B),
      leg.carries p q ∧ p.block.val.pathLength _ = 1 ∧ q.block.val.pathLength _ = 2 := by
  have sent : Action.carry u src = some out := by
    have h := Action.carry_val u src
    rw [hit] at h
    cases k : Action.carry u src with
    | none => rw [k] at h; contradiction
    | some q =>
      rw [k, Option.map_some] at h
      exact congrArg some (Subtype.ext (Option.some.inj h))
  refine ⟨one f u, ⟨_,_,src⟩, ⟨_,_,out⟩, ?_, oneStep, twoSteps⟩
  change imageOf u ⟨x,y,src⟩ = some _
  simp only [imageOf,sent]; rfl

/-- A real two-step image of a single source occurrence. The receiving
checker runs on the open body under two binders. -/
theorem scoped_length (a : A.provider = .empty) (b : B.provider = .empty)
    (s : A.definition = Scoped.source) (t : B.definition = Scoped.target) :
    ∃ (leg : Arrow ⟨A⟩ ⟨B⟩) (p : History A) (q : History B),
      leg.carries p q ∧ p.block.val.pathLength _ = 1 ∧ q.block.val.pathLength _ = 2 := by
  obtain ⟨ok,out,_,labels,walk,_⟩ := Scoped.carried A B a b s t
  have two : out.val.pathLength _ = 2 := by
    have len := congrArg List.length labels
    erw [List.length_map, sites_length] at len
    exact len
  exact length_change (A := A) (B := B) (x := Scoped.beginTerm) (y := Scoped.endTerm)
    (f := Scoped.image) (Action.selected (A := A) (B := B) (x := Scoped.beginTerm)
      (y := Scoped.endTerm) (f := Scoped.image) Scoped.original out) (single ⟨_,ok⟩ rfl) out walk rfl two

namespace Growth

variable {X Y Z : IndDiagram Language}
  (P : LaxRelFunctor.Presentation histories X) (Q : LaxRelFunctor.Presentation histories Y)
  (R : LaxRelFunctor.Presentation histories Z)
  {V W U : Type} (o : P.Evidence → V) (r : Q.Evidence → W) (s : R.Evidence → U)

def Compatible (a : X.value ⟶ Y.value) (h : V → W) :=
  ∀ x y, P.Act Q a x y → r y = h (o x)

theorem one_leg_per_stage (hx : Unique X) (hy : Unique Y) (a : X.value ⟶ Y.value)
    (h : V → W) (stage : X.I → Y.I)
    (leg : ∀ i, X.F.obj i ⟶ Y.F.obj (stage i))
    (presents : ∀ i, Represents a i (stage i) (leg i)) :
    Compatible P Q o r a h ↔
      ∀ i x y, (leg i).carries x y → r (Q.ι (stage i) y) = h (o (P.ι i x)) := by
  constructor
  · intro natural i x y ok
    exact natural _ _ ⟨_,_,_,_,_,presents i,rfl,rfl,ok⟩
  · intro localSq x y hit
    obtain ⟨i,p,rfl⟩ := P.exists_ι x
    obtain ⟨q,ok,rfl⟩ := (representative P Q hx hy (presents i) p y).mp hit
    exact localSq i p q ok

theorem then_read (hx : Unique X) (hy : Unique Y) {a : X.value ⟶ Y.value} {b : Y.value ⟶ Z.value}
    {h : V → W} {k : W → U} (first : Compatible P Q o r a h) (next : Compatible Q R r s b k) :
    Compatible P R o s (a ≫ b) (k ∘ h) := by
  intro p t sent
  obtain ⟨q,l,m⟩ := (factor P Q R hx hy a b p t).mp sent
  rw [next q t m, first p q l, Function.comp_apply]

/-- Any selection of proofs induces the ordinary readout square on the
part where it delivers. The proof makes no assumption of unique images. -/
theorem selected_square {a : X.value ⟶ Y.value} {h : V → W}
    (natural : Compatible P Q o r a h) (pick : P.Evidence → Q.Evidence) :
    ReadoutSquare pick o r h {x | P.Act Q a x (pick x)} :=
  fun x hit => natural x (pick x) hit

end Growth

#print axioms unit_iff
#print axioms scoped_length
#print axioms Growth.one_leg_per_stage
#print axioms Growth.then_read

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived
