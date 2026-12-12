module

public import Mettapedia.GSLT.Compilation.Correctness.ConstructorInvariants

/-!
# Negative observations in a filtered language

A local separation can disappear when the language grows. To prove
separation in the limit it suffices to give disjoint regions containing
the two endpoints, preserved by the generating maps, with the first
region closed under local moves. These regions need only be carried
forward. They need not be reflected along maps.

This criterion is also necessary. The canonical first region consists
of the states locally reachable from any transported copy of the input.
It need not have an effective finite description.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FilteredInvariants

open _root_.CategoryTheory IndexedOperational IndexedOperational.OperationalColimits
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate semanticReach)

universe u

variable {J : Type u} [SmallCategory J] (D : J ⥤ OperationalTheory.{u})

abbrev Region := ∀ j, (D.obj j).theory.Term → Prop

def Preserved (P : Region D) : MorphismProperty J :=
  fun i j f => ∀ x, P i x → P j ((D.map f).mapTerm x)

def Closed (P : Region D) : Prop :=
  ∀ i x y, (D.obj i).theory.Step x y → P i x → P i y

theorem along {P : Region D} {arrows : MorphismProperty J}
    (carries : arrows ≤ Preserved D P) {i j : J} {f : i ⟶ j}
    (gen : arrows.multiplicativeClosure f) : Preserved D P f := by
  induction gen with
  | of g h => exact carries g h
  | id => intro x start; rw [D.map_id]; exact start
  | comp_of g h _ last earlier =>
    intro x start
    rw [D.map_comp]
    exact carries h last _ (earlier x start)

theorem run {P : Region D} (ok : Closed D P) {i : J} {x y : (D.obj i).theory.Term}
    (path : (D.obj i).theory.MultiStep x y) : P i x → P i y := by
  induction path with
  | refl => exact id
  | step edge _ ih => exact fun h => ih (ok i _ _ edge h)

variable {i j : J} (x : (D.obj i).theory.Term)

def images : Region D := fun k y => ∃ f : i ⟶ k, (D.map f).mapTerm x = y
def future : Region D := fun k y => ∃ f : i ⟶ k, (D.obj k).theory.MultiStep ((D.map f).mapTerm x) y

theorem images_at : images D x i x := ⟨𝟙 i,by rw [D.map_id]; rfl⟩
theorem future_at : future D x i x := ⟨𝟙 i,by rw [D.map_id]; exact .refl _⟩

theorem carries_images {k l : J} (f : k ⟶ l) : Preserved D (images D x) f := by
  rintro _ ⟨g,rfl⟩
  exact ⟨g ≫ f,by rw [D.map_comp]; rfl⟩

theorem carries_future {k l : J} (f : k ⟶ l) : Preserved D (future D x) f := by
  rintro y ⟨g,path⟩
  exact ⟨g ≫ f,by rw [D.map_comp]; exact carryPath (D.map f) path⟩

theorem future_closed : Closed D (future D x) := by
  rintro k a b edge ⟨f,path⟩
  exact ⟨f,PathsModulo.snoc path edge⟩

variable [IsFilteredOrEmpty J] {arrows : MorphismProperty J}
    (generates : ∀ {a b : J} (f : a ⟶ b), arrows.multiplicativeClosure f)

include generates in
theorem separate_iff (y : (D.obj j).theory.Term) :
    ¬ (theory D).MultiStep (inject D i x) (inject D j y) ↔
      ∃ P Q : Region D, P i x ∧ Q j y ∧ Closed D P ∧ arrows ≤ Preserved D P ∧
        arrows ≤ Preserved D Q ∧ ∀ k z, P k z → Q k z → False := by
  rw [Control.FilteredEvaluationSearch.between]
  constructor
  · intro no
    refine ⟨future D x, images D y, future_at D x, images_at D y, future_closed D x,
      fun {_ _} f _ => carries_future D x f, fun {_ _} f _ => carries_images D y f,?_⟩
    rintro k z ⟨f,path⟩ ⟨g,rfl⟩
    exact no ⟨k,f,g,path⟩
  · rintro ⟨P,Q,px,qy,ok,hp,hq,apart⟩ ⟨k,f,g,path⟩
    exact apart k _ (run D ok path (along D hp (generates f) x px))
      (along D hq (generates g) y qy)

include generates in
theorem avoids_iff (p : EquationPredicate (theory D)) :
    ¬ (semanticReach (theory D) p).val (inject D i x) ↔
      ∃ P : Region D, P i x ∧ Closed D P ∧ arrows ≤ Preserved D P ∧
        ∀ k z, P k z → ¬ p.val (inject D k z) := by
  constructor
  · intro no
    refine ⟨future D x,future_at D x,future_closed D x,fun {_ _} f _ => carries_future D x f,?_⟩
    rintro k z ⟨f,path⟩ seen
    exact no ⟨_,(multiStep_from_stage_iff D x _).mpr ⟨k,f,z,path,rfl⟩,seen⟩
  · rintro ⟨P,px,ok,hp,apart⟩ ⟨z,path,seen⟩
    obtain ⟨k,f,t,run',rfl⟩ := (multiStep_from_stage_iff D x z).mp path
    exact apart k t (run D ok run' (along D hp (generates f) x px)) seen

#print axioms separate_iff
#print axioms avoids_iff

section Constructors

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ConstructorBehavior (Key head respects respects_stable)
open ConstructorInvariants (inside invariant transfer)
open ScopedPremiseCorrespondence.Controls (atom)

variable {K : Type} [SmallCategory K] (F : FilteredExecution.Diagram K)

def family (keys : K → List Key) : Region F.system :=
  fun i x => inside (keys i) x

theorem family_closed (keys : K → List Key)
    (rules : ∀ i, ConstructorInvariants.closed (F.stage i).language (keys i) = true)
    (laws : ∀ i, respects (F.stage i).language (keys i) = true) :
    Closed F.system (family F keys) := by
  intro i x y edge hx
  obtain ⟨mid,path,eq⟩ := edge
  have stable := respects_stable _ (F.stage i).provider (laws i)
  exact transfer _ _ stable eq (invariant _ _ (F.stage i).policy (rules i) stable hx path)

theorem disjoint {xs ys : List Key} (apart : List.Disjoint xs ys) {x : Pattern}
    (a : inside xs x) (b : inside ys x) : False := by
  obtain ⟨k,i,hk⟩ := a
  obtain ⟨q,j,hq⟩ := b
  obtain rfl := Option.some.inj (hk.symm.trans hq)
  exact apart i j

variable [IsFilteredOrEmpty K] {generators : MorphismProperty K}

theorem exclude (built : ∀ {i j : K} (f : i ⟶ j), generators.multiplicativeClosure f)
    (xs ys : K → List Key)
    (rules : ∀ i, ConstructorInvariants.closed (F.stage i).language (xs i) = true)
    (laws : ∀ i, respects (F.stage i).language (xs i) = true)
    (left : generators ≤ Preserved F.system (family F xs))
    (right : generators ≤ Preserved F.system (family F ys))
    (apart : ∀ i, List.Disjoint (xs i) (ys i))
    {i j : K} {x y : Pattern} (first : inside (xs i) x) (last : inside (ys j) y) :
    ¬ (theory F.system).MultiStep (F.atStage i x) (F.atStage j y) :=
  (separate_iff F.system (i := i) x built (j := j) y).mpr
    ⟨family F xs,family F ys,first,last,family_closed F xs rules laws,left,right,
      fun k _ => disjoint (apart k)⟩

#print axioms exclude

namespace Examples

open FilteredExecution.Examples (growing early late later_answer)
open ConstructorInvariants (closed)
open ConstructorBehavior (respects)

def stops (_ : ℕ) : List Key := [("Done",0)]
def requests (_ : ℕ) : List Key := [("Ask",0)]

theorem grow_changes_local :
    closed early.language (requests 0) = true ∧
      closed late.language (requests 1) = false ∧
      (theory growing.system).MultiStep (growing.atStage 0 (atom "Ask")) (growing.atStage 0 (atom "Done")) := by
  exact ⟨by decide +kernel,by decide +kernel,(later_answer (fun _ _ => true)).2⟩

theorem no_return :
    ¬ (theory growing.system).MultiStep (growing.atStage 1 (atom "Done")) (growing.atStage 0 (atom "Ask")) := by
  refine exclude growing (generators := ⊤) (fun f => .of f trivial) stops requests
    ?_ ?_ ?_ ?_ ?_ (i := 1) (j := 0) ?_ ?_
  · intro i
    cases i with
    | zero => exact (by decide +kernel : closed early.language [("Done",0)] = true)
    | succ i => exact (by decide +kernel : closed late.language [("Done",0)] = true)
  · intro i
    cases i with
    | zero => exact (by decide +kernel : respects early.language [("Done",0)] = true)
    | succ i => exact (by decide +kernel : respects late.language [("Done",0)] = true)
  · intro i j f _ x h
    exact h
  · intro i j f _ x h
    exact h
  · intro i
    simp [stops,requests]
  · exact ⟨("Done",0),by simp [stops],rfl⟩
  · exact ⟨("Ask",0),by simp [requests],rfl⟩

#print axioms grow_changes_local
#print axioms no_return

end Examples
end Constructors

end Mettapedia.GSLT.Compilation.Correctness.FilteredInvariants
