module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedBlockGrowth
public import Mettapedia.CategoryTheory.IndRelationActions

/-!
# Transport through partial and branching changes of language

An individual record is a nonempty history of the compiled event
program. A set of records represents the uncommitted alternatives.
A change of language applies an allowed action to each whole history.
The resulting sets admit exact composition for arbitrary filtered
diagrams. This includes changes that drop or split a proof.

The component of one proof admits a more economical representation
when every alternative is recoverable after further transport.
For composition of components only the middle language needs this
condition, and only the destination needs total growth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Growth

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation (Components)

/-- A compound arrow factors its accepted histories. Identity
acceptance compares the complete history, including its proof fields. -/
theorem strict : histories.Strict where
  normal _ p _ h := Option.some.inj ((image_id p).symm.trans h)
  factor := Derived.exact

variable {X Y Z : IndDiagram Language}

/-- All alternatives of a checked history. -/
def alternatives {A B : Language} (a : A ⟶ B) (p : History A.stage) :
    Set (History B.stage) := histories.direct a {p}

theorem alternative_iff {A B : Language} (a : A ⟶ B) (p : History A.stage)
    (q : History B.stage) : q ∈ alternatives a p ↔ a.carries p q :=
  histories.mem_direct_singleton a p q

abbrev Options (X : IndDiagram Language) := strict.Outcomes X
abbrev ProofClass (X : IndDiagram Language) := Components histories X

noncomputable section

/-- This map can return the empty family. It never has to assign
a substitute derivation to the lost source proof. -/
def move (f : X.value ⟶ Y.value) := strict.send f

theorem on_history {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a)
    (p : History (X.F.obj i).stage) :
    move f (strict.pack X i {p}) = strict.pack Y j (alternatives a p) :=
  strict.send_pack ha _

theorem move_id (p : Options X) : move (𝟙 X.value) p = p :=
  strict.send_id p

theorem move_comp (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) (p : Options X) :
    move (f ≫ g) p = move g (move f p) := strict.send_comp f g p

/-- A finite family of comparisons of *possibly infinite* sets.
All equalities can be read on one leg and remain exact beyond it. -/
theorem together {I : Type} [Finite I] (i : X.I)
    (s t : I → Set (History (X.F.obj i).stage)) :
    ∃ k, ∃ u : i ⟶ k, ∀ e, ∀ l, ∀ v : k ⟶ l,
      strict.pack X i (s e) = strict.pack X i (t e) ↔
        histories.direct (X.F.map (u ≫ v)) (s e) = histories.direct (X.F.map (u ≫ v)) (t e) :=
  IndDiagram.detects_at (fun _ : I => X.F ⋙ strict.sets) i s t

/-- A precise criterion for discarding sibling histories. It is
stronger than the existence of one common descendant. -/
theorem retain_iff {i j : X.I} (u : i ⟶ j) {p : History (X.F.obj i).stage}
    {q : History (X.F.obj j).stage} (hit : (X.F.map u).carries p q) :
    strict.pack X i {p} = strict.pack X j {q} ↔
      ∃ (k : X.I) (v : j ⟶ k), ∀ r, (X.F.map (u ≫ v)).carries p r → (X.F.map v).carries q r :=
  strict.chosen_iff u hit

theorem class_iff (X : IndDiagram Language) :
    histories.Absorbs X ↔ ∃ load : ProofClass X → Options X,
      ∀ i p, load (histories.component X i p) = strict.pack X i {p} :=
  strict.single_iff X

end

theorem unique_serial (h : Unique X) : histories.Serial X := fun u p => (h u p).exists

theorem unique_absorbs (h : Unique X) : histories.Absorbs X :=
  LaxRelFunctor.Strict.univalent_absorbs (fun u p _ _ => (h u p).unique)

/-- All alternatives are compared before any observation of endpoints. -/
theorem read_one (h : histories.Absorbs X) (s : histories.Serial Y)
    {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}
    (ha : Represents f i j a) (p : History (X.F.obj i).stage) (q : ProofClass Y) :
    histories.Tracks f (histories.component X i p) q ↔
      ∃ r, a.carries p r ∧ histories.component Y j r = q :=
  strict.tracks_at h s ha p q

theorem class_id (s : histories.Serial X) (p q : ProofClass X) :
    histories.Tracks (𝟙 X.value) p q ↔ p = q :=
  strict.tracks_id s p q

theorem class_comp (h : histories.Absorbs Y) (s : histories.Serial Z)
    (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) (p : ProofClass X) (r : ProofClass Z) :
    histories.Tracks (f ≫ g) p r ↔
      ∃ q, histories.Tracks f p q ∧ histories.Tracks g q r :=
  strict.tracks_comp h s f g p r

/-- With total, absorbing growth, the quotient identifies two histories
exactly when a single common checked history can be exhibited. -/
theorem meet_iff (h : histories.Absorbs X) (s : histories.Serial X)
    {i j : X.I} (p : History (X.F.obj i).stage) (q : History (X.F.obj j).stage) :
    histories.component X i p = histories.component X j q ↔
      ∃ (k : X.I) (a : i ⟶ k) (b : j ⟶ k) (r : History (X.F.obj k).stage),
        (X.F.map a).carries p r ∧ (X.F.map b).carries q r := by
  constructor
  · intro eq
    have same : strict.pack X i {p} = strict.pack X j {q} := congrArg (strict.single h) eq
    obtain ⟨k,a,b,rows⟩ := (strict.pack_eq (X := X) (i := i) (j := j) {p} {q}).mp same
    obtain ⟨r,left⟩ := s a p
    have mem := (histories.mem_direct_singleton _ p r).mpr left
    erw [rows] at mem
    exact ⟨k,a,b,r,left,(histories.mem_direct_singleton _ _ _).mp mem⟩
  · rintro ⟨_,a,b,_,l,r⟩
    exact (histories.component_step a l).trans (histories.component_step b r).symm

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Growth
