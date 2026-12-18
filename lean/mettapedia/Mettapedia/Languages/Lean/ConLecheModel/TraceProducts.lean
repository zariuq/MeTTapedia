module

public import Mettapedia.Languages.Lean.ConLecheModel.CoreSoundness
public import Mathlib.Logic.Equiv.Basic

/-!
# Tagged graphs and Aczel traces

The Egal library uses a trace of a set-valued function, containing a pair
for every member of each output. Application takes the fibre. Its product
is a separation in the power set of the sum of the unions of the fibres.

We realize these operations with the ordered pairs of ConLeche.SetTheory.
Only their injectivity matters. The equivalence below allows distinct
representatives for each input and output and different set universes.
It compares the mathematical operations. Reading the Egal source is a
separate obligation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Trace

open ConLeche ConLeche.SetTheory ConLeche.SetModel

universe u v
variable {V : Type u} [SetTheory V] {W : Type v} [SetTheory W]

abbrev Members (A : V) := {x : V // x ∈ˢ A}

noncomputable def fibre (f x : V) := sep (sUnion (sUnion f)) (fun y => kpair x y ∈ˢ f)

theorem mem_fibre {f x y : V} : y ∈ˢ fibre f x ↔ kpair x y ∈ˢ f := by
  rw [fibre,mem_sep]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact mem_sUnion.mpr ⟨upair x y,mem_sUnion.mpr ⟨kpair x y,h,mem_upair_right _ _⟩,
    mem_upair_right _ _⟩

theorem beta {A x : V} {F : V → V} (hx : x ∈ˢ A) :
    fibre (sigmaPairs A F) x = F x := by
  apply SetTheory.ext
  intro y
  rw [mem_fibre,mem_sigmaPairs]
  refine ⟨?_,fun h => ⟨x,hx,y,h,rfl⟩⟩
  rintro ⟨x',_,y',hy,eq⟩
  obtain ⟨rfl,rfl⟩ := kpair_inj eq
  exact hy

noncomputable def product (A : V) (B : V → V) :=
  sep (power (sigmaPairs A (fun x => sUnion (B x)))) fun f =>
    ∀ x, x ∈ˢ A → fibre f x ∈ˢ B x

theorem intro_product {A : V} {F B : V → V} (typed : ∀ x, x ∈ˢ A → F x ∈ˢ B x) :
    sigmaPairs A F ∈ˢ product A B := by
  refine mem_sep.mpr ⟨mem_power.mpr ?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,eq⟩ := mem_sigmaPairs.mp hp
    exact mem_sigmaPairs.mpr ⟨x,hx,y,mem_sUnion.mpr ⟨F x,typed x hx,hy⟩,eq⟩
  · intro x hx
    rw [beta hx]
    exact typed x hx

theorem eta {A f : V} {B : V → V} (hf : f ∈ˢ product A B) :
    sigmaPairs A (fibre f) = f := by
  apply SetTheory.ext
  intro p
  rw [mem_sigmaPairs]
  constructor
  · rintro ⟨x,_,y,hy,rfl⟩
    exact mem_fibre.mp hy
  · intro hp
    obtain ⟨x,hx,y,_,rfl⟩ := mem_sigmaPairs.mp (mem_power.mp (mem_sep.mp hf).1 p hp)
    exact ⟨x,hx,y,mem_fibre.mpr hp,rfl⟩

/-- Extend only to state raw set expressions. The graph and trace use
the function exclusively on its domain. -/
noncomputable def sectionValue {A : V} {B : V → V}
    (f : ∀ x : Members A, Members (B x.val)) (x : V) : V := by
  classical
  exact if h : x ∈ˢ A then (f ⟨x,h⟩).val else empty

theorem section_at {A : V} {B : V → V} (f : ∀ x : Members A, Members (B x.val))
    (x : Members A) : sectionValue f x.val = (f x).val := by
  simp [sectionValue,x.property]

theorem section_mem {A : V} {B : V → V} (f : ∀ x : Members A, Members (B x.val)) :
    ∀ x, x ∈ˢ A → sectionValue f x ∈ˢ B x := by
  intro x hx
  rw [section_at f ⟨x,hx⟩]
  exact (f ⟨x,hx⟩).property

noncomputable def traces (A : V) (B : V → V) :
    Members (product A B) ≃ ((x : Members A) → Members (B x.val)) where
  toFun f x := ⟨fibre f.val x.val,(mem_sep.mp f.property).2 _ x.property⟩
  invFun g := ⟨_,intro_product (section_mem g)⟩
  left_inv f := by
    apply Subtype.ext
    refine Eq.trans (sigmaPairs_congr ?_) (eta f.property)
    exact fun x hx => section_at _ ⟨x,hx⟩
  right_inv g := by
    funext x
    apply Subtype.ext
    exact (beta x.property).trans (section_at g x)

noncomputable def graphs (A : V) (B : V → V) (types : ∀ x, x ∈ˢ A → IsTy (B x)) :
    Members (piV A B) ≃ ((x : Members A) → Members (B x.val)) where
  toFun f x := ⟨app f.val x.val,app_mem_piV f.property x.property⟩
  invFun g := ⟨_,lamV_mem (section_mem g) types⟩
  left_inv f := by
    apply Subtype.ext
    refine Eq.trans (lamV_congr ?_) (lamV_eta f.property types)
    exact fun x hx => section_at _ ⟨x,hx⟩
  right_inv g := by
    funext x
    apply Subtype.ext
    exact (app_lamV x.property).trans (section_at g x)

variable {A : V} {C : W} {B : V → V} {D : W → W}
    (types : ∀ x, x ∈ˢ A → IsTy (B x)) (domain : Members A ≃ Members C)
    (codomain : ∀ x : Members A, Members (B x.val) ≃ Members (D (domain x).val))

/-- Transport a typed dependent function by conjugating its action. -/
noncomputable def transport : Members (piV A B) ≃ Members (product C D) :=
  (graphs A B types).trans ((Equiv.piCongr (Z := fun y : Members C => Members (D y.val))
    domain codomain).trans (traces C D).symm)

theorem application (f : Members (piV A B)) (x : Members A) :
    fibre (transport types domain codomain f).val (domain x).val =
      (codomain x ⟨app f.val x.val,app_mem_piV f.property x.property⟩).val := by
  change ((traces C D (transport types domain codomain f)) (domain x)).val = _
  unfold transport
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.piCongr_apply_apply]
  rfl

theorem equality (f g : Members (piV A B)) :
    (transport types domain codomain f).val = (transport types domain codomain g).val ↔
      f.val = g.val := by
  rw [← Subtype.ext_iff,← Subtype.ext_iff,Equiv.apply_eq_iff_eq]

noncomputable def proposition (p : Prop) : W := sep (sing empty) fun _ => p

theorem prop_mem (p : Prop) : (proposition p : W) ∈ˢ power (sing empty) :=
  mem_power.mpr fun _ h => (mem_sep.mp h).1

/-- The unique proof is tagged on the graph side and empty on the trace side. -/
noncomputable def proofs (p : Prop) :
    Members (truthVal p : V) ≃ Members (proposition p : W) where
  toFun x := ⟨empty,mem_sep.mpr ⟨mem_sing.mpr rfl,of_mem_truthVal x.property⟩⟩
  invFun y := ⟨pt,pt_mem_truthVal (mem_sep.mp y.property).2⟩
  left_inv x := Subtype.ext (eq_pt_of_mem_truthVal x.property).symm
  right_inv y := Subtype.ext (mem_sing.mp (mem_sep.mp y.property).1).symm

theorem false_empty : IsEmpty (Members (proposition False : W)) :=
  ⟨fun x => (mem_sep.mp x.property).2⟩

theorem proof_values_differ (x : Members (truthVal True : V)) :
    x.val ≠ (proofs (W := V) True x).val := by
  change x.val ≠ empty
  rw [eq_pt_of_mem_truthVal x.property]
  exact pt_ne_empty

/-- Abstraction commutes with transport, including proof-valued functions. -/
theorem abstraction (g : ∀ x : Members A, Members (B x.val)) :
    (transport types domain codomain
      ⟨lamV A (sectionValue g),lamV_mem (section_mem g) types⟩).val =
      sigmaPairs C (sectionValue ((Equiv.piCongr (Z := fun y : Members C => Members (D y.val))
        domain codomain) g)) := by
  change (transport types domain codomain ((graphs A B types).symm g)).val = _
  unfold transport
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

/-- All of Prop, including the empty truth value. -/
noncomputable def propositions :
    Members (univZero : V) ≃ Members (power (sing (empty : W))) where
  toFun p := ⟨proposition (pt ∈ˢ p.val),prop_mem _⟩
  invFun q := ⟨truthVal (empty ∈ˢ q.val),truthVal_mem_univZero _⟩
  left_inv p := by
    apply Subtype.ext
    apply univZero_ext (truthVal_mem_univZero _) p.property
    · exact fun h => (mem_sep.mp (of_mem_truthVal h)).2
    · exact fun h => pt_mem_truthVal (mem_sep.mpr ⟨mem_sing.mpr rfl,h⟩)
  right_inv q := by
    apply Subtype.ext
    apply SetTheory.ext
    intro z
    constructor
    · intro hz
      obtain ⟨hs,hp⟩ := mem_sep.mp hz
      rw [mem_sing.mp hs]
      exact of_mem_truthVal hp
    · intro hz
      have hs := mem_power.mp q.property z hz
      refine mem_sep.mpr ⟨hs,pt_mem_truthVal ?_⟩
      rwa [mem_sing.mp hs] at hz

#print axioms propositions
#print axioms abstraction
#print axioms transport
#print axioms application
#print axioms equality
#print axioms proofs

end Mettapedia.Languages.Lean.ConLecheModel.Trace
