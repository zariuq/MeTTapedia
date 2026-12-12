module

public import Mettapedia.GSLT.Compilation.Correctness.FilteredInvariants
public import Mettapedia.Logic.Relation.BoundedReachability

/-!
# Finding separating regions over generators

Follow one input by all local moves and by changes of stage. Follow the
other input only by changes of stage. If the two regions close and are
disjoint, no pair of routes can bring the inputs to a stage with a path
from the first to the second.

A missing observation is distinct from an empty list of moves. The
checker accepts any pair of finite regions meeting these conditions.
If such regions exist, saturation from the two individual points finds
a pair. The ambient type of observations may be infinite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SeparatingRegions

open Mettapedia.Logic.Relation (saturate saturate_subset_of_closed subset_saturate
  saturateStep_saturate_of_carrier mem_saturateStep)

universe u v

section Search

variable {A : Type u} [DecidableEq A]

abbrev Read (A : Type u) := A → Option (Finset A)

def next (read : Read A) (a : A) := (read a).getD ∅

def closed (read : Read A) (region : Finset A) : Bool :=
  decide (∀ a ∈ region, (read a).isSome = true ∧ next read a ⊆ region)

theorem closed_iff {read : Read A} {region : Finset A} :
    closed read region = true ↔ ∀ a ∈ region, ∃ moves, read a = some moves ∧ moves ⊆ region := by
  rw [closed,decide_eq_true_eq]
  constructor
  · intro ok a member
    obtain ⟨known,bound⟩ := ok a member
    obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp known
    exact ⟨out,h,by simpa only [next,h,Option.getD_some] using bound⟩
  · intro ok a member
    obtain ⟨out,h,bound⟩ := ok a member
    simp [next,h,bound]

def grow (read : Read A) (n : Nat) (a : A) := saturate (next read) n {a}

theorem least {read : Read A} {region : Finset A} {x : A}
    (ok : closed read region = true) (seed : x ∈ region) (n : Nat) :
    grow read n x ⊆ region :=
  saturate_subset_of_closed (fun a h => (of_decide_eq_true ok a h).2) n _ (Finset.singleton_subset_iff.mpr seed)

theorem enough {read : Read A} {region : Finset A} {x : A}
    (ok : closed read region = true) (seed : x ∈ region) {n : Nat} (large : region.card ≤ n) :
    closed read (grow read n x) = true := by
  have within : ∀ a ∈ region, next read a ⊆ region := fun a h => (of_decide_eq_true ok a h).2
  have fixed := saturateStep_saturate_of_carrier (next read) region within n {x}
    (Finset.singleton_subset_iff.mpr seed) (large.trans (Nat.le_add_right _ _))
  apply decide_eq_true
  intro a member
  refine ⟨(of_decide_eq_true ok a (least ok seed n member)).1,?_⟩
  intro b hit
  rw [grow,← fixed]
  exact mem_saturateStep.mpr (.inr ⟨a,member,hit⟩)

structure Graph (A : Type u) where
  moves : Read A
  arrows : Read A

namespace Graph

variable (g : Graph A)

def follow (a : A) : Option (Finset A) := do
  let localMoves ← g.moves a
  let images ← g.arrows a
  return localMoves ∪ images

def check (x y : A) (p q : Finset A) :=
  decide (x ∈ p ∧ y ∈ q ∧ Disjoint p q) && closed g.follow p && closed g.arrows q

def propose (x y : A) (n : Nat) : Option (Finset A × Finset A) :=
  let p := grow g.follow n x
  let q := grow g.arrows n y
  if g.check x y p q then some (p,q) else none

theorem replay {x y : A} {p q : Finset A} {n : Nat}
    (found : g.propose x y n = some (p,q)) : g.check x y p q = true := by
  simp only [propose] at found
  split at found
  · cases found
    assumption
  · contradiction

/-- Completeness is relative to finite certificates in the observation
language. No common bound on the concrete terms or the routes is used. -/
theorem eventual (x y : A) :
    (∃ p q, g.check x y p q = true) ↔
      ∃ n, ∀ b ≥ n, (g.propose x y b).isSome = true := by
  constructor
  · rintro ⟨p,q,h⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨i,j,apart⟩,hp⟩,hq⟩ := h
    refine ⟨max p.card q.card,fun b large => ?_⟩
    have ok : g.check x y (grow g.follow b x) (grow g.arrows b y) = true := by
      have separate := Disjoint.mono (least hp i b) (least hq j b) apart
      have left : x ∈ grow g.follow b x := subset_saturate _ _ (Finset.mem_singleton_self x)
      have right : y ∈ grow g.arrows b y := subset_saturate _ _ (Finset.mem_singleton_self y)
      simp [check,left,right,separate,enough hp i (n := b) (by omega),enough hq j (n := b) (by omega)]
    simp [propose,ok]
  · rintro ⟨n,h⟩
    obtain ⟨⟨p,q⟩,ok⟩ := Option.isSome_iff_exists.mp (h n le_rfl)
    exact ⟨p,q,g.replay ok⟩

#print axioms eventual

end Graph
end Search

open _root_.CategoryTheory IndexedOperational IndexedOperational.OperationalColimits
open _root_.Relation (ReflTransGen)

section Soundness

variable {A : Type u} [DecidableEq A]

/-- At an unknown point or a missing observation there is no restriction
on the concrete transition. No such origin can occur in a checked set. -/
def May (read : Read A) (a b : Option A) : Prop :=
  ∀ i out, a = some i → read i = some out → ∃ j ∈ out, b = some j

def Contains (p : Finset A) (a : Option A) := ∃ i ∈ p, a = some i

theorem stays {read : Read A} {p : Finset A} (valid : closed read p = true)
    {a b : Option A} (path : ReflTransGen (May read) a b) :
    Contains p a → Contains p b := by
  induction path with
  | refl => exact id
  | tail _ edge ih =>
    intro h
    obtain ⟨i,mem,atI⟩ := ih h
    obtain ⟨out,seen,sub⟩ := closed_iff.mp valid i mem
    obtain ⟨j,move,atJ⟩ := edge i out atI seen
    exact ⟨j,sub move,atJ⟩

namespace Graph

variable {g : Graph A} {x y : A} {p q : Finset A}

theorem split (ok : g.check x y p q = true) :
    x ∈ p ∧ y ∈ q ∧ Disjoint p q ∧ closed g.moves p = true ∧
      closed g.arrows p = true ∧ closed g.arrows q = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨start,goal,apart⟩,hp⟩,hq⟩ := ok
  have two (a : A) (mem : a ∈ p) :
      (∃ s, g.moves a = some s ∧ s ⊆ p) ∧ (∃ t, g.arrows a = some t ∧ t ⊆ p) := by
    obtain ⟨out,h,sub⟩ := closed_iff.mp hp a mem
    obtain ⟨m,hm,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,done⟩ := Option.bind_eq_some_iff.mp rest
    change some (m ∪ d) = some out at done
    cases done
    exact ⟨⟨m,hm,Finset.subset_union_left.trans sub⟩,⟨d,hd,Finset.subset_union_right.trans sub⟩⟩
  exact ⟨start,goal,apart,closed_iff.mpr fun a h => (two a h).1,
    closed_iff.mpr fun a h => (two a h).2,hq⟩

end Graph

variable {J : Type v} [SmallCategory J] {D : J ⥤ OperationalTheory.{v}}
  {g : Graph A} {gens : MorphismProperty J}

/-- An observation of a family of languages. Several stage objects
can share an observation. Neither the system nor the maps need be finite. -/
structure Observation (D : J ⥤ OperationalTheory.{v}) (gens : MorphismProperty J) (g : Graph A) where
  view : ∀ k, (D.obj k).theory.Term → Option A
  moves : ∀ k a b, (D.obj k).theory.Step a b → ReflTransGen (May g.moves) (view k a) (view k b)
  arrows : ∀ {i j} (f : i ⟶ j), gens f → ∀ x,
    ReflTransGen (May g.arrows) (view i x) (view j ((D.map f).mapTerm x))

namespace Observation

variable (o : Observation D gens g) {i j : J}
  {a : (D.obj i).theory.Term} {b : (D.obj j).theory.Term} {x y : A} {p q : Finset A}

def region (p : Finset A) : FilteredInvariants.Region D :=
  fun k z => Contains p (o.view k z)

theorem carries (valid : closed g.arrows p = true) :
    gens ≤ FilteredInvariants.Preserved D (o.region p) :=
  fun {_ _} f gen z => stays valid (o.arrows f gen z)

theorem localSteps (valid : closed g.moves p = true) :
    FilteredInvariants.Closed D (o.region p) :=
  fun k u v step => stays valid (o.moves k u v step)

omit [DecidableEq A] in
theorem apart (disjoint : Disjoint p q) (k : J) (z : (D.obj k).theory.Term) :
    o.region p k z → o.region q k z → False := by
  rintro ⟨i,first,h⟩ ⟨j,last,e⟩
  obtain rfl := Option.some.inj (h.symm.trans e)
  exact Finset.disjoint_left.mp disjoint first last

/-- All finite composites, even when the index category is not filtered. -/
theorem excludes_routes (left : o.view i a = some x) (right : o.view j b = some y)
    (ok : g.check x y p q = true) {k : J} {f : i ⟶ k} {h : j ⟶ k}
    (first : gens.multiplicativeClosure f) (second : gens.multiplicativeClosure h) :
    ¬ (D.obj k).theory.MultiStep ((D.map f).mapTerm a) ((D.map h).mapTerm b) := by
  obtain ⟨start,goal,disjoint,moves,fp,fq⟩ := Graph.split ok
  intro path
  have l := FilteredInvariants.along D (o.carries fp) first a ⟨_,start,left⟩
  have r := FilteredInvariants.along D (o.carries fq) second b ⟨_,goal,right⟩
  exact o.apart disjoint k _ (FilteredInvariants.run D (o.localSteps moves) path l) r

theorem excludes [IsFilteredOrEmpty J]
    (generates : ∀ {k l} (f : k ⟶ l), gens.multiplicativeClosure f)
    (left : o.view i a = some x) (right : o.view j b = some y)
    (ok : g.check x y p q = true) :
    ¬ (theory D).MultiStep (inject D i a) (inject D j b) := by
  rw [Control.FilteredEvaluationSearch.between]
  rintro ⟨k,f,h,path⟩
  exact o.excludes_routes left right ok (generates f) (generates h) path

#print axioms excludes_routes
#print axioms excludes

end Observation
end Soundness

end Mettapedia.GSLT.Compilation.Correctness.SeparatingRegions
