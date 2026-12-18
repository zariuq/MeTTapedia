module

public import Mettapedia.GSLT.Compilation.Correctness.DependentChannelMaps
public import Mettapedia.GSLT.Compilation.Correctness.DependentRelative
public import Mettapedia.GSLT.Compilation.Correctness.DependentRun
public import Mettapedia.GSLT.Compilation.Correctness.MixedTransport

/-!
# A common stage for dependent proofs and observations

The finite request can compare interpretation templates, ask for a
conclusion relative to whole sequents and check finite paths. Every
entry has a concrete checker. Sequents and states share one map on the
names, channels and argument templates of each sending stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open IndexedOperational.OperationalColimits (Test)
open Mixed (origin holds localAt moveFact moveState)
open ChannelMap (Support)

variable {n : Nat} {S T : Type*}

abbrev Probe (F : S → View n) := Mixed.Query F (facts n) (original n)

namespace Probe

variable {F : S → View n} {G : T → View n} {A : View n}

/-- Only comparisons need finite tables for constant names. -/
def Tables : Probe F → Type
  | .compare _ _ _ a b => Support a × Support b
  | .prove .. | .observe .. => Unit

def Code (r : ∀ i, F i ⟶ A) : Probe F → Type
  | .compare .. => Unit
  | .prove hs _ => Witness A.L ((hs.map (moveFact (D := facts n) r)).map Subtype.val)
  | .observe t .. => A.Submission t

def check (r : ∀ i, F i ⟶ A) (maps : ∀ i, Support (r i)) :
    (q : Probe F) → Tables q → Code r q → Bool
  | .compare _ i j _ _,pair,_ => ChannelMap.same
      (pair.1.comp (maps i)) (pair.2.comp (maps j))
  | .prove hs x,_,w => relativeCheck A.L ((hs.map (moveFact (D := facts n) r)).map Subtype.val)
      (moveFact r x).val w
  | .observe t x y,_,w => A.inspect t (moveState r x).val (moveState r y).val w

theorem inspect (t : Test) (a b : A.State) :
    (∃ w, A.inspect t a.val b.val w) ↔ t.holds ((original n).obj A).theory a b := by
  rw [A.inspect_iff]
  constructor
  · rintro ⟨x,y,l,r,yes⟩
    exact (show x = a from Subtype.ext l) ▸ (show y = b from Subtype.ext r) ▸ yes
  · exact fun yes => ⟨a,b,rfl,rfl,yes⟩

theorem check_iff (r : ∀ i, F i ⟶ A) (maps : ∀ i, Support (r i))
    (q : Probe F) (tables : Tables q) :
    (∃ w, check r maps q tables w) ↔ localAt r q := by
  cases q with
  | compare Z i j a b =>
    simp [check,localAt,ChannelMap.same_iff,Code]
  | prove hs x =>
    exact relative_iff A.base (hs.map (moveFact (D := facts n) r)) (moveFact r x)
  | observe t x y => exact inspect t (moveState r x) (moveState r y)

def imageTables (dst : S → T) (a : ∀ i, F i ⟶ G (dst i)) (names : ∀ i, Support (a i)) :
    (q : Probe F) → Tables q → Tables (Mixed.image dst a q)
  | .compare _ i j _ _,p => (p.1.comp (names i),p.2.comp (names j))
  | .prove ..,_ | .observe ..,_ => ()

variable (X : IndDiagram (View n)) (s : S → X.I)

abbrev FiniteNames : Type := ∀ {i j : X.I} (f : i ⟶ j), Support (X.F.map f)

def arrival (k : X.I) (legs : ∀ i, s i ⟶ k) (i : S) : origin X s i ⟶ X.F.obj k :=
  X.F.map (legs i)

def certified (names : FiniteNames X) (k : X.I) (legs : ∀ i, s i ⟶ k)
    (q : Probe (origin X s)) (tables : Tables q) :=
  ∃ w, check (arrival X s k legs) (fun i => names (legs i)) q tables w

theorem observation (t : Test) (x y : Mixed.State (origin X s) (original n)) :
    holds X s (Mixed.Query.observe (D := facts n) t x y) ↔
      t.holds (Realization.inferred X)
        (Realization.fromStage X (s x.1) x.2) (Realization.fromStage X (s y.1) y.2) :=
  ⟨t.carry ((dynamics n).comparison X).inv,t.carry ((dynamics n).comparison X).hom⟩

theorem joint [Fintype S] (names : FiniteNames X)
    {E : Type*} [Finite E] (qs : E → Probe (origin X s)) (tables : ∀ e, Tables (qs e))
    (edges : List (Σ i j : S, s i ⟶ s j)) :
    (∀ e, holds X s (qs e)) ↔ ∃ k, ∃ legs : ∀ i, s i ⟶ k,
      (∀ a ∈ edges, a.2.2 ≫ legs a.2.1 = legs a.1) ∧
      ∀ e, certified X s names k legs (qs e) (tables e) := by
  rw [Mixed.simultaneous X s qs edges]
  refine exists_congr fun k => exists_congr fun legs => and_congr_right (fun _ =>
    forall_congr' fun e => ?_)
  exact (check_iff (arrival X s k legs) (fun i => names (legs i)) (qs e) (tables e)).symm

variable {X} {Y : IndDiagram (View n)} (t : T → Y.I) [Fintype T]
  (dst : S → T) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (dst i)))
  (names : ∀ i, Support (a i)) (target : FiniteNames Y)
  {E : Type*} [Finite E] (qs : E → Probe (origin X s)) (tables : ∀ e, Tables (qs e))
  (edges : List (Σ i j : S, s i ⟶ s j)) (links : List (Σ i j : T, t i ⟶ t j))

def received :=
  ∃ k, ∃ r : ∀ i, t i ⟶ k,
    (∀ h ∈ links, h.2.2 ≫ r h.2.1 = r h.1) ∧
    (∀ h ∈ edges, X.F.map h.2.2 ≫ a h.2.1 ≫ Y.F.map (r (dst h.2.1)) =
      a h.1 ≫ Y.F.map (r (dst h.1))) ∧
    ∀ e, certified Y t target k r (Mixed.image dst a (qs e))
      (imageTables (G := origin Y t) dst a names (qs e) (tables e))

theorem receive (f : X.value ⟶ Y.value)
    (rep : ∀ i, Represents f (s i) (t (dst i)) (a i)) (all : ∀ e, holds X s (qs e)) :
    received s t dst a names target qs tables edges links := by
  obtain ⟨k,u,left,right,evidence⟩ := Mixed.receive s t dst a f rep qs all edges links
  exact ⟨k,u,left,right,fun e => (check_iff (arrival Y t k u) (fun i => target (u i))
    _ (imageTables (G := origin Y t) dst a names _ (tables e))).mpr (evidence e)⟩

theorem receive_iff (iso : X.value ≅ Y.value)
    (rep : ∀ i, Represents iso.hom (s i) (t (dst i)) (a i)) :
    (∀ e, holds X s (qs e)) ↔ received s t dst a names target qs tables edges links := by
  refine ⟨receive s t dst a names target qs tables edges links iso.hom rep,?_⟩
  rintro ⟨k,u,_,_,proof⟩ e
  apply (Mixed.iso_iff s t dst a iso rep (qs e)).mpr
  exact (Mixed.holds_iff Y t _).mpr ⟨k,u,(check_iff (arrival Y t k u) (fun i => target (u i))
    _ (imageTables (G := origin Y t) dst a names _ (tables e))).mp (proof e)⟩

#print axioms joint
#print axioms receive_iff

end Probe
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public
