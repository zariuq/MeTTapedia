module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPolynomial
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedIndexedW
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedTags

/-!
# Material formation along positive field descriptions

Given interpretations of the ordinary fields and the domains under
binders, construct presentations of all payloads and recursive addresses.
The output-index constraint is separation on the dependent sum of the
constructor numbers and these payloads. The indexed W construction then
provides material representations of every fibre, at the same graph bound.

The meaning of the index language and the interpretation of ordinary
data remain inputs. Recursive children are never inputs to the formation
of a field's address set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths.Field

open Mettapedia.TypeTheory.MaterialSets.Hypersets
open PresentedType.IndexedW

universe u v w

variable {I : Type u}

/-- Data fields need a model. A binder needs a model of its domain
and data for the body at each argument. The child marker has no data. -/
def Atoms : {p : Shape} → {D : Type u} → Description I p D → Type (u+1)
  | _, _, .data A => PresentedType A
  | _, _, .child _ => PUnit
  | _, _, .each (A := A) f => PresentedType A × (∀ a, Atoms (f a))
  | _, _, .split l r => Atoms l × (∀ a, Atoms (r a))

def payload : {p : Shape} → {D : Type u} → (c : Description I p D) →
    Atoms c → PresentedType D
  | _, _, .data _, h => h
  | _, _, .child _, _ => PresentedType.onePosition
  | _, _, .each f, h => h.1.product (fun a => payload (f a) (h.2 a))
  | _, _, .split l r, h => (payload l h.1).sum (fun a => payload (r a) (h.2 a))

noncomputable def addresses : {p : Shape} → {D : Type u} → (c : Description I p D) →
    Atoms c → (d : D) → PresentedType (layout c d).Pos
  | _, _, .data _, _, _ => PresentedType.noPosition
  | _, _, .child _, _, _ => PresentedType.onePosition
  | _, _, .each f, h, d => h.1.sum (fun a => addresses (f a) (h.2 a) (d a))
  | _, _, .split l r, h, d => PresentedType.coproduct
      (addresses l h.1 d.1) (addresses (r d.1) (h.2 d.1) d.2)

namespace Family

variable {Base : Type v} {Index : Base → Type u} {Tag : Type} {plan : Tag → Shape}
variable (d : Family Index Tag plan)

/-- The first coordinate is a constructor tag, not a choice of one
representative of a possibly nontrivial payload fibre. -/
abbrev Offered (b : Base) := Σ t : ULift.{u} Tag, d.Data b t.down

def reaches (b : Base) (i : Index b) (p : d.Offered b) : Prop :=
  d.result b p.1.down p.2 = i

def nodeEquiv (b : Base) (i : Index b) : {p // d.reaches b i p} ≃ d.Node b i where
  toFun p := ⟨p.val.1.down, p.val.2, p.property⟩
  invFun s := ⟨⟨⟨s.tag⟩,s.data⟩,s.target⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A family may be meaningful at more contexts than are presented.
Require only the input data for the requested substitution. -/
structure Material {Env : Type w} (σ : Env → Base) where
  indices : ∀ b, PresentedType (Index (σ b))
  tags : PresentedType (ULift.{u} Tag)
  atoms : ∀ b t, Atoms (d.fields (σ b) t)

variable {d} {Env : Type w} {σ : Env → Base} (M : d.Material σ)

def Material.offers (b : Env) : PresentedType (d.Offered (σ b)) :=
  M.tags.sum (fun t => payload (d.fields (σ b) t.down) (M.atoms b t.down))

def Material.nodes (b : Env) (i : Index (σ b)) : PresentedType (d.Node (σ b) i) :=
  ((M.offers b).restrict (d.reaches (σ b) i)).relabel (d.nodeEquiv (σ b) i)

theorem Material.node_mem_iff (b : Env) (i : Index (σ b)) (p : d.Offered (σ b)) :
    (M.offers b).value p ∈ (M.nodes b i).carrier ↔ d.result (σ b) p.1.down p.2 = i := by
  change (M.offers b).value p ∈ ((M.offers b).restrict (d.reaches (σ b) i)).carrier ↔ _
  rw [PresentedType.mem_restrict_carrier]
  constructor
  · rintro ⟨q, h, e⟩
    exact (M.offers b).value_injective e ▸ h
  · exact fun h => ⟨p, h, rfl⟩

/-- The actual field descriptions supply the addresses, including the
dependent argument and index changes under each binder. -/
noncomputable def Material.inputs : Inputs (d.polynomial.reindex σ) where
  indices := M.indices
  shapes := M.nodes
  positions b _ s := addresses (d.fields (σ b) s.tag) (M.atoms b s.tag) s.data

open Mettapedia.TypeTheory.IndexedPolynomial

noncomputable def Material.fixed (b : Env) (i : Index (σ b)) :
    PresentedType (d.polynomial.Fix (σ b) i) :=
  (model M.inputs b i).relabel (Fix.reindexEquiv d.polynomial σ b i)

variable {b : Env} {i : Index (σ b)}

theorem Material.index_iff (t : d.polynomial.Fix (σ b) i) (j : Index (σ b)) :
    (M.fixed b i).value t ∈ (M.fixed b j).carrier ↔ i = j :=
  value_mem_iff M.inputs (Fix.reindexFrom d.polynomial σ (base := b) t) j

/-- Read one recursive address inside the encoded constructor. The
returned child has the address-specific index determined by the field. -/
theorem Material.child_iff (s : d.Node (σ b) i) (a : d.Parts s)
    (p : (layout (d.fields (σ b) s.tag) s.data).Pos) (z : HSet.{u}) :
    HSet.kpair (PresentedType.W.positionTag
      (PresentedType.IndexedW.tags M.inputs b) (slots M.inputs b) ⟨i,s⟩ p) z ∈
        (M.fixed b i).value (d.construct s a) ↔
      z = (M.fixed b (next (d.fields (σ b) s.tag) s.data p)).value (d.order s a p) :=
  PresentedType.W.positionObservation_sup_iff (PresentedType.IndexedW.tags M.inputs b) (slots M.inputs b)
    ⟨i,s⟩ (fun q => tag (d.polynomial.reindex σ)
      (Fix.reindexFrom d.polynomial σ (base := b) (d.order s a q))) p z

end Family
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths.Field
