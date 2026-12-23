module

public import Mettapedia.TypeTheory.IndexedPolynomialRepresentation
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedWTypes
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedSubtypes
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.LabelledDependentProducts

/-!
# Indexed inductive families in the material hyperset model

Tag each shape by its output index, take an ordinary W-type, then
separate out the trees whose root and every recursive position have
the requested indices. This stays at the same graph bound as the
presented indices, shapes and positions. The decoder uses structural
recursion on a known tree, not choice from an existence statement.

The polynomial and its input presentations are semantic data. Formation
of these inputs from a source declaration is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType.IndexedW

open Mettapedia.TypeTheory.IndexedPolynomial
open Mettapedia.TypeTheory.FamilyEnclosingUniverse

universe u v w z

variable {Base : Type v} {I : Base → Type u}
variable (P : IndexedPolynomial.{v,u,u,u} Base I)

abbrev Tag (b : Base) := Σ i, P.Shape b i
abbrev Slots {b : Base} (t : Tag P b) := P.Position t.2
abbrev Tree (b : Base) := WTree (Tag P b) (Slots P)

variable {b : Base} {i : I b}

/-- In the common W-type every constructor remembers its index. -/
noncomputable def tag {b : Base} : ∀ {i : I b}, P.Fix b i → Tree P b :=
  @Fix.rec Base I P b (fun _ _ => Tree P b) fun {i} s _ rows =>
    .sup ⟨i,s⟩ rows

/-- A typing condition on the whole tree, including every child. -/
def Sorted : Tree P b → I b → Prop
  | .sup a rows, j => a.1 = j ∧ ∀ p, Sorted (rows p) (P.next a.2 p)

theorem tag_sorted (x : P.Fix b i) : Sorted P (tag P x) i := by
  induction x with
  | roll s children ih =>
    change Sorted P (.sup ⟨_,s⟩ (fun p => tag P (children p))) _
    rw [Sorted]
    exact ⟨rfl, ih⟩

/-- Recover the indexed object by recursion. No index comparison algorithm
or axiom selecting representatives is needed. -/
noncomputable def recover (t : Tree P b) : ∀ j, Sorted P t j → P.Fix b j := by
  induction t with
  | sup a rows ih =>
    intro j h
    rw [Sorted] at h
    exact h.1 ▸ Fix.roll a.2 (fun p => ih p _ (h.2 p))

theorem recover_tag (x : P.Fix b i) :
    recover P (tag P x) i (tag_sorted P x) = x := by
  induction x with
  | roll s children ih =>
    change Fix.roll s (fun p => recover P (tag P (children p)) _ (tag_sorted P _)) = _
    exact congrArg (Fix.roll s) (funext ih)

theorem tag_recover (t : Tree P b) (h : Sorted P t i) :
    tag P (recover P t i h) = t := by
  induction t generalizing i with
  | sup a rows ih =>
    obtain ⟨rfl, hs⟩ := (show a.1 = i ∧ ∀ p, Sorted P (rows p) (P.next a.2 p) from
      by rwa [← Sorted])
    change WTree.sup a (fun p => tag P (recover P (rows p) _ (hs p))) = _
    exact congrArg (WTree.sup a) (funext fun p => ih p (hs p))

noncomputable def trees (b : Base) (i : I b) :
    P.Fix b i ≃ {t : Tree P b // Sorted P t i} where
  toFun x := ⟨tag P x, tag_sorted P x⟩
  invFun t := recover P t.val i t.property
  left_inv := recover_tag P
  right_inv t := Subtype.ext (tag_recover P _ t.property)

theorem tag_injective : Function.Injective (tag P (b := b) (i := i)) :=
  fun _ _ e => (trees P b i).injective (Subtype.ext e)

theorem unique_index {j : I b} (t : Tree P b) (hi : Sorted P t i) (hj : Sorted P t j) :
    i = j := by
  cases t with
  | sup a rows =>
    rw [Sorted] at hi hj
    exact hi.1.symm.trans hj.1

/-- Only the nonrecursive constituents need presentations. -/
structure Inputs where
  indices : ∀ b, PresentedType (I b)
  shapes : ∀ b i, PresentedType (P.Shape b i)
  positions : ∀ b i (s : P.Shape b i), PresentedType (P.Position s)

variable {P} (D : Inputs P)

def tags (b : Base) : PresentedType (Tag P b) :=
  PresentedType.sum (D.indices b) (D.shapes b)

def slots (b : Base) (a : Tag P b) : PresentedType (Slots P a) :=
  D.positions b a.1 a.2

def ambient (b : Base) : PresentedType (Tree P b) :=
  W.model (tags D b) (slots D b)

/-- A subobject of the ordinary W carrier, not an unrestricted inductive
hypothesis over every member of the ambient hyperset universe. -/
noncomputable def model (b : Base) (i : I b) : PresentedType (P.Fix b i) :=
  ((ambient D b).restrict (fun t => Sorted P t i)).relabel (trees P b i).symm

theorem model_value (x : P.Fix b i) :
    (model D b i).value x = (ambient D b).value (tag P x) := rfl

theorem mem_carrier {z : HSet.{u}} :
    z ∈ (model D b i).carrier ↔ ∃ t, Sorted P t i ∧ (ambient D b).value t = z :=
  mem_restrict_carrier (ambient D b) (fun t => Sorted P t i) z

theorem tree_mem_iff (t : Tree P b) :
    (ambient D b).value t ∈ (model D b i).carrier ↔ Sorted P t i := by
  rw [mem_carrier]
  constructor
  · rintro ⟨s, hs, e⟩
    exact (ambient D b).value_injective e ▸ hs
  · exact fun h => ⟨t, h, rfl⟩

/-- In particular, even if the constructor layouts are identical, an
encoded value cannot be inserted into a distinct index fibre. -/
theorem value_mem_iff (x : P.Fix b i) (j : I b) :
    (model D b i).value x ∈ (model D b j).carrier ↔ i = j := by
  rw [model_value, tree_mem_iff]
  exact ⟨unique_index P _ (tag_sorted P x), fun e => e ▸ tag_sorted P x⟩

/-- Read the shape and the individual child rows in the material value. -/
theorem mem_roll_iff (s : P.Shape b i) (children : ∀ p, P.Fix b (P.next s p)) (z : HSet.{u}) :
    z ∈ (model D b i).value (.roll s children) ↔
      z = HSet.kpair (W.shapeTag (tags D b) ⟨i,s⟩) ∅ ∨
        ∃ p, z = HSet.kpair (W.positionTag (tags D b) (slots D b) ⟨i,s⟩ p)
          ((model D b (P.next s p)).value (children p)) :=
  W.mem_encode_sup_iff (tags D b) (slots D b) ⟨i,s⟩ (fun p => tag P (children p)) z

abbrev Members (b : Base) (i : I b) := {z : HSet.{u} // z ∈ (model D b i).carrier}

noncomputable def algebra : Algebra P (Members D) where
  act b i layer := (model D b i).decode.symm
    (.roll layer.1 (fun p => (model D b _).decode (layer.2 p)))

/-- The diagram commutes for every constructor, not just for closed trees. -/
noncomputable def representation : Algebra.Representation P (algebra D) where
  toEquiv b i := (model D b i).decode.symm
  commutes := by
    rintro b i ⟨s,c⟩
    change (model D b i).decode.symm (.roll s c) = (model D b i).decode.symm
      (.roll s (fun p => (model D b _).decode ((model D b _).decode.symm (c p))))
    simp only [Equiv.apply_symm_apply]

/-- Every material dependent method has one and only one realization
satisfying the constructor equations. -/
theorem unique_elimination {E : ∀ b i, Members D b i → Sort w}
    (methods : Algebra.Displayed (algebra D) E) :
    ∃! f : ∀ b i x, E b i x, ∀ b i (s : P.Shape b i)
      (c : ∀ p, Members D b (P.next s p)),
      f b i ((algebra D).act b i ⟨s,c⟩) =
        methods.act b i s c (fun p => f b _ (c p)) := by
  let sectionValue := (representation D).induction methods
  refine ⟨sectionValue.toFun, sectionValue.commutes, fun g hg => ?_⟩
  exact funext fun a => funext fun j => funext fun x =>
    (representation D).induction_unique methods ⟨g,hg⟩ a j x

variable {NewBase : Type z} (σ : NewBase → Base)

def Inputs.reindex : Inputs (P.reindex σ) where
  indices a := D.indices (σ a)
  shapes a := D.shapes (σ a)
  positions a := D.positions (σ a)

variable {a : NewBase} {j : I (σ a)}

/-- Substitution changes the base but leaves every encoded index,
shape and position intact. -/
theorem tag_reindex (x : (P.reindex σ).Fix a j) :
    tag P (Fix.reindexTo P σ x) = tag (P.reindex σ) x := by
  exact @Fix.rec NewBase (fun a => I (σ a)) (P.reindex σ) a
    (fun _ x => tag P (Fix.reindexTo P σ x) = tag (P.reindex σ) x)
    (fun {k} s _ ih => congrArg (WTree.sup (Position := Slots P) ⟨k,s⟩) (funext ih))
    j x

theorem value_reindex (x : (P.reindex σ).Fix a j) :
    (model D (σ a) j).value (Fix.reindexTo P σ x) = (model (D.reindex σ) a j).value x :=
  congrArg (ambient D (σ a)).value (tag_reindex σ x)

theorem carrier_reindex (a : NewBase) (j : I (σ a)) :
    (model D (σ a) j).carrier = (model (D.reindex σ) a j).carrier := by
  apply HSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, e⟩ := (Fix.reindexEquiv P σ a j).surjective ((model D _ _).decode ⟨z, hz⟩)
    have same : (model (D.reindex σ) a j).value x = z :=
      (value_reindex D σ x).symm.trans
        ((congrArg (model D _ _).value e).trans ((model D _ _).value_decode ⟨z,hz⟩))
    exact same ▸ (model (D.reindex σ) a j).value_mem x
  · intro hz
    let x := (model (D.reindex σ) a j).decode ⟨z, hz⟩
    have same : (model D _ _).value (Fix.reindexTo P σ x) = z :=
      (value_reindex D σ x).trans ((model (D.reindex σ) a j).value_decode ⟨z,hz⟩)
    exact same ▸ (model D (σ a) j).value_mem (Fix.reindexTo P σ x)

end Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType.IndexedW
