module

public import Mettapedia.Logic.Relation.GuardedConversion

/-!
# Fibred conversion: conversion at a sort, on a formation-indexed carrier

A typed language's conversion is equality at a formed sort, `Γ ⊢ a ≡ b : A`.
`Mettapedia.Logic.Relation.Guarded` states it extrinsically: a partial equivalence on raw terms,
generated under typing-guarded frames, whose diagonal is formation. This module states it
intrinsically. The carrier is indexed by formation: an index `i` is a formed sort in its context,
and `T i` holds the terms formed at it. Each face of the extrinsic form changes.

* **Guard.** A typed frame declares the sort of its hole and of its result, and it plugs only a
  term formed at the hole's sort (`TypedFrames`). The guard of the extrinsic form becomes its
  typing, and an ill-formed plugging cannot be written.
* **Partiality.** Every formed term is converted to itself at its sort (`refl`). Formation is the
  carrier, not a diagonal to be generated.
* **Dependency.** A position whose result sort reads its filler (the sort of `f a` is `B[a]`), and
  transport of a term along a conversion of sorts (`Transport`), relate terms at a sort that other
  conversions compute. Both are laws that read the relation at other sorts, monotonically.

The conversion at a sort is the least equivalence at each sort that contains the laws and that
every typed frame preserves (`Conversion`, `least`, `fixed`).

* **Plain GSLTs are the constant fibration.** One sort, with every frame from it to itself, gives
  the declared conditional conversion, and with laws that read nothing, the declared conversion
  (`constant_iff`, `constant_const_iff`).
* **The bridge.** When a guarded declaration on raw terms is the erasure of a fibred declaration
  (`Erasure`), the guarded conversion of two erased formed terms of one sort is their conversion at
  that sort (`Erasure.bridge`). Extrinsic formation is exactly the erased carrier
  (`Erasure.formed_iff`), and the guarded conversion never relates terms of two sorts
  (`Erasure.same_sort`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Logic.Relation.Fibred

open Mettapedia.Logic.Relation.DeclaredConversion
  (Frames ConditionalConversion conversion_congruent conversion_least conditionalConversion_const
    conditionalConversion_equivalence conditionalConversion_congruent
    conditionalConversion_contains conditionalConversion_least)

universe u v w r q

/-- **A relation at each sort**: it relates two terms formed at one sort. -/
abbrev SortedRel {I : Type u} (T : I → Type v) : Type (max u v) :=
  (i : I) → T i → T i → Prop

variable {I : Type u} {T : I → Type v}

/-- **Typed frames**: one-hole contexts with a declared sort for the hole and for the result.
A frame plugs only a term formed at its hole's sort. -/
structure TypedFrames (T : I → Type v) where
  Frame : I → I → Type w
  plug : {i j : I} → Frame i j → T i → T j

/-- **A fibred declaration**: typed frames, and laws at each sort that may read the conversion
at every sort, monotonically. -/
structure Declaration (T : I → Type v) where
  frames : TypedFrames.{u, v, w} T
  laws : SortedRel T →o SortedRel T

/-- **One generation**: the least equivalence at each sort that contains `laws` and that every
typed frame preserves. -/
inductive Generated (F : TypedFrames.{u, v, w} T) (laws : SortedRel T) :
    (i : I) → T i → T i → Prop
  | law {i : I} {a b : T i} : laws i a b → Generated F laws i a b
  | frame {i j : I} (f : F.Frame i j) {a b : T i} : Generated F laws i a b →
      Generated F laws j (F.plug f a) (F.plug f b)
  | refl {i : I} (a : T i) : Generated F laws i a a
  | symm {i : I} {a b : T i} : Generated F laws i a b → Generated F laws i b a
  | trans {i : I} {a b c : T i} : Generated F laws i a b → Generated F laws i b c →
      Generated F laws i a c

theorem Generated.mono {F : TypedFrames.{u, v, w} T} {laws laws' : SortedRel T}
    (more : laws ≤ laws') {i : I} {a b : T i} (derived : Generated F laws i a b) :
    Generated F laws' i a b := by
  induction derived with
  | law holds => exact .law (more _ _ _ holds)
  | frame f _ ih => exact .frame f ih
  | refl a => exact .refl a
  | symm _ ih => exact .symm ih
  | trans _ _ first second => exact .trans first second

/-- One round: the generation of the laws a relation licenses. -/
def generation (D : Declaration.{u, v, w} T) : SortedRel T →o SortedRel T where
  toFun R := Generated D.frames (D.laws R)
  monotone' := fun _ _ le _ _ _ derived => Generated.mono (D.laws.monotone le) derived

/-- **The conversion at a sort** of a fibred declaration: the least fixed point of its rounds. -/
noncomputable def Conversion (D : Declaration.{u, v, w} T) : SortedRel T :=
  OrderHom.lfp (generation D)

/-- The conversion is the generation of its own laws. -/
theorem fixed (D : Declaration.{u, v, w} T) : generation D (Conversion D) = Conversion D :=
  OrderHom.map_lfp (generation D)

theorem fixed_iff (D : Declaration.{u, v, w} T) (i : I) (a b : T i) :
    Generated D.frames (D.laws (Conversion D)) i a b ↔ Conversion D i a b :=
  Iff.of_eq (congrFun (congrFun (congrFun (fixed D) i) a) b)

variable {D : Declaration.{u, v, w} T}

/-- **No partiality**: every formed term is converted to itself at its sort. -/
theorem refl {i : I} (a : T i) : Conversion D i a a :=
  (fixed_iff D i a a).mp (.refl a)

theorem symm {i : I} {a b : T i} (related : Conversion D i a b) : Conversion D i b a :=
  (fixed_iff D i b a).mp (.symm ((fixed_iff D i a b).mpr related))

theorem trans {i : I} {a b c : T i} (first : Conversion D i a b) (second : Conversion D i b c) :
    Conversion D i a c :=
  (fixed_iff D i a c).mp (.trans ((fixed_iff D i a b).mpr first) ((fixed_iff D i b c).mpr second))

/-- The conversion at each sort is an equivalence. -/
theorem equivalence (D : Declaration.{u, v, w} T) (i : I) : Equivalence (Conversion D i) :=
  ⟨refl, symm, trans⟩

/-- The conversion contains the laws it licenses. -/
theorem contains {i : I} {a b : T i} (holds : D.laws (Conversion D) i a b) : Conversion D i a b :=
  (fixed_iff D i a b).mp (.law holds)

/-- **Typed congruence**: every typed frame preserves the conversion, with no guard. -/
theorem frame {i j : I} (f : D.frames.Frame i j) {a b : T i} (related : Conversion D i a b) :
    Conversion D j (D.frames.plug f a) (D.frames.plug f b) :=
  (fixed_iff D _ _ _).mp (.frame f ((fixed_iff D i a b).mpr related))

/-- **The conversion is least**: every equivalence at each sort that contains the laws it
licenses, and that every typed frame preserves, contains it. -/
theorem least {R : SortedRel T}
    (reflR : ∀ {i : I} (a : T i), R i a a)
    (symmR : ∀ {i : I} {a b : T i}, R i a b → R i b a)
    (transR : ∀ {i : I} {a b c : T i}, R i a b → R i b c → R i a c)
    (lawsR : ∀ {i : I} {a b : T i}, D.laws R i a b → R i a b)
    (framesR : ∀ {i j : I} (f : D.frames.Frame i j) {a b : T i}, R i a b →
      R j (D.frames.plug f a) (D.frames.plug f b))
    {i : I} {a b : T i} (related : Conversion D i a b) : R i a b := by
  have closed : generation D R ≤ R := by
    intro i' x y derived
    change Generated D.frames (D.laws R) i' x y at derived
    induction derived with
    | law holds => exact lawsR holds
    | frame f _ ih => exact framesR f ih
    | refl a => exact reflR a
    | symm _ ih => exact symmR ih
    | trans _ _ first second => exact transR first second
  exact OrderHom.lfp_le (generation D) closed i a b related

/-- **The conversion grows with the laws**, for the same frames. -/
theorem conversion_mono {laws' : SortedRel T →o SortedRel T} (more : D.laws ≤ laws')
    {i : I} {a b : T i} (related : Conversion D i a b) :
    Conversion ⟨D.frames, laws'⟩ i a b :=
  least (D := D) (R := Conversion ⟨D.frames, laws'⟩) refl symm trans
    (fun holds => contains (D := ⟨D.frames, laws'⟩) (more _ _ _ _ holds))
    (fun f _ _ r => frame (D := ⟨D.frames, laws'⟩) f r) related

/-! ## Transport along conversion of sorts

When sorts are formed terms in their own right, two sorts may be convertible, and a term formed
at one is formed at the other. Transport re-sorts it; the transport law carries conversion along.
-/

/-- **Transport**: terms move between the fibres over convertible sorts. `Convertible` is the
conversion of sorts that formation uses, and `move` re-sorts a formed term along it. -/
structure Transport (T : I → Type v) where
  Convertible : I → I → Prop
  move : {i j : I} → Convertible i j → T i → T j

/-- **The transport law**: two terms converted at a sort, moved to a convertible sort, are
converted there. It reads the relation at the source sort. -/
def Transport.law (P : Transport T) : SortedRel T →o SortedRel T where
  toFun R j a b := ∃ (i : I) (h : P.Convertible i j) (x y : T i),
    R i x y ∧ P.move h x = a ∧ P.move h y = b
  monotone' := fun _ _ le _ _ _ ⟨i, h, x, y, related, ha, hb⟩ =>
    ⟨i, h, x, y, le i x y related, ha, hb⟩

/-- A conversion whose laws contain transport, read at the conversion itself, carries conversion
along convertible sorts. -/
theorem moved (P : Transport T) (transports : P.law (Conversion D) ≤ D.laws (Conversion D))
    {i j : I} (h : P.Convertible i j) {a b : T i} (related : Conversion D i a b) :
    Conversion D j (P.move h a) (P.move h b) :=
  contains (transports _ _ _ ⟨i, h, a, b, related, rfl, rfl⟩)

/-! ## Plain GSLTs: the constant fibration -/

section Constant

variable {α : Type v} (F : Frames.{v, w} α)

/-- **The constant fibration** of a frame system: one sort, and every frame goes from it to
itself. -/
def constant (laws : (α → α → Prop) →o (α → α → Prop)) :
    Declaration.{0, v, w} (fun _ : PUnit.{1} => α) where
  frames := { Frame := fun _ _ => F.Frame, plug := fun f a => F.plug f a }
  laws :=
    { toFun := fun R _ => laws (R PUnit.unit)
      monotone' := fun _ _ le _ => laws.monotone (le PUnit.unit) }

/-- **On the constant fibration, the conversion at the one sort is the declared conditional
conversion.** -/
theorem constant_iff (laws : (α → α → Prop) →o (α → α → Prop)) (a b : α) :
    Conversion (constant F laws) PUnit.unit a b ↔ ConditionalConversion F laws a b := by
  constructor
  · intro related
    exact least (D := constant F laws) (R := fun _ x y => ConditionalConversion F laws x y)
      (fun x => (conditionalConversion_equivalence laws).refl x)
      (fun r => (conditionalConversion_equivalence laws).symm r)
      (fun r s => (conditionalConversion_equivalence laws).trans r s)
      (fun holds => conditionalConversion_contains laws holds)
      (fun f _ _ r => conditionalConversion_congruent laws f r) related
  · intro related
    exact conditionalConversion_least laws
      (R := fun x y => Conversion (constant F laws) PUnit.unit x y)
      ⟨fun x => refl (D := constant F laws) (i := PUnit.unit) x, fun r => symm r,
        fun r s => trans r s⟩
      (fun f _ _ r => frame (D := constant F laws) (i := PUnit.unit) (j := PUnit.unit) f r)
      (fun _ _ holds => contains (D := constant F laws) holds) related

/-- **With laws that read nothing, it is the declared conversion.** -/
theorem constant_const_iff (laws : α → α → Prop) (a b : α) :
    Conversion (constant F (OrderHom.const _ laws)) PUnit.unit a b ↔
      DeclaredConversion.Conversion F laws a b :=
  (constant_iff F _ a b).trans (conditionalConversion_const laws)

end Constant

/-! ## The bridge: extrinsic and intrinsic conversion agree on formed terms -/

section Bridge

open Mettapedia.Logic.Relation.Guarded (GuardedConversion Formed)

variable {α : Type r} {F : Frames.{r, q} α}

/-- The relation on raw terms that a relation at each sort erases to. -/
def image (erase : (i : I) → T i → α) (R : SortedRel T) (a b : α) : Prop :=
  ∃ (i : I) (x y : T i), erase i x = a ∧ erase i y = b ∧ R i x y

/-- The relation at each sort that a relation on raw terms restricts to. -/
def restrict (erase : (i : I) → T i → α) (S : α → α → Prop) : SortedRel T :=
  fun i a b => S (erase i a) (erase i b)

/-- Erasing and restricting form a Galois connection. -/
theorem image_le_iff (erase : (i : I) → T i → α) {R : SortedRel T} {S : α → α → Prop} :
    image erase R ≤ S ↔ R ≤ restrict erase S := by
  constructor
  · intro le i a b related
    exact le _ _ ⟨i, a, b, rfl, rfl, related⟩
  · rintro le _ _ ⟨i, a, b, rfl, rfl, related⟩
    exact le i a b related

/-- **An erasure** of a fibred declaration `E` into a guarded declaration `D` on raw terms.
Formed terms erase injectively, and erased terms are formed in `D`. Laws and frames correspond in
both directions. From raw to intrinsic, the correspondence is asked only of relations whose image
lies inside the guarded conversion, so that the premises of a raw law are already formed. A raw
law instance may also be a formation instance, relating a formed term to itself: the extrinsic
form generates its diagonal, which the intrinsic form has by reflexivity. -/
structure Erasure (D : Guarded.Declaration F) (E : Declaration.{u, v, w} T) where
  erase : (i : I) → T i → α
  injective : Function.Injective (fun p : (i : I) × T i => erase p.1 p.2)
  formed : ∀ (i : I) (a : T i), Formed D (erase i a)
  lawLift : ∀ {i : I} {a b : T i}, E.laws (restrict erase (GuardedConversion D)) i a b →
    D.laws (GuardedConversion D) (erase i a) (erase i b)
  frameLift : ∀ {i j : I} (f : E.frames.Frame i j), ∃ g : F.Frame, ∀ a : T i,
    D.fits (GuardedConversion D) g (erase i a) ∧ F.plug g (erase i a) = erase j (E.frames.plug f a)
  lawErase : ∀ (R : SortedRel T), image erase R ≤ GuardedConversion D → ∀ {a b : α},
    D.laws (image erase R) a b →
      ∃ (i : I) (x y : T i), erase i x = a ∧ erase i y = b ∧ (E.laws R i x y ∨ x = y)
  frameErase : ∀ (R : SortedRel T), image erase R ≤ GuardedConversion D → ∀ (g : F.Frame)
    {i : I} {a b : T i}, D.fits (image erase R) g (erase i a) →
      D.fits (image erase R) g (erase i b) → R i a b →
      ∃ (j : I) (f : E.frames.Frame i j), F.plug g (erase i a) = erase j (E.frames.plug f a) ∧
        F.plug g (erase i b) = erase j (E.frames.plug f b)

namespace Erasure

variable {D : Guarded.Declaration F} {E : Declaration.{u, v, w} T} (H : Erasure D E)
include H

theorem erase_inj {i j : I} {a : T i} {b : T j} (same : H.erase i a = H.erase j b) :
    i = j ∧ HEq a b :=
  Sigma.mk.inj_iff.mp (H.injective (a₁ := ⟨i, a⟩) (a₂ := ⟨j, b⟩) same)

/-- **Soundness**: conversion at a sort erases into the guarded conversion. -/
theorem sound {i : I} {a b : T i} (related : Conversion E i a b) :
    GuardedConversion D (H.erase i a) (H.erase i b) := by
  refine least (D := E) (R := restrict H.erase (GuardedConversion D)) ?_ ?_ ?_ ?_ ?_ related
  · intro i a
    exact H.formed i a
  · intro i a b r
    exact Guarded.symm r
  · intro i a b c r s
    exact Guarded.trans r s
  · intro i a b holds
    exact Guarded.contains (H.lawLift holds)
  · intro i j f a b r
    obtain ⟨g, hg⟩ := H.frameLift f
    obtain ⟨fitsA, plugA⟩ := hg a
    obtain ⟨fitsB, plugB⟩ := hg b
    have moved := Guarded.frame g fitsA fitsB r
    rwa [plugA, plugB] at moved

theorem image_le : image H.erase (Conversion E) ≤ GuardedConversion D := by
  rintro _ _ ⟨i, a, b, rfl, rfl, related⟩
  exact H.sound related

/-- **Completeness**: the guarded conversion relates only erased formed terms of one sort,
converted at that sort. -/
theorem complete {a b : α} (related : GuardedConversion D a b) :
    image H.erase (Conversion E) a b := by
  refine Guarded.least (D := D) (R := image H.erase (Conversion E)) ?_ ?_ ?_ ?_ related
  · rintro _ _ ⟨i, x, y, rfl, rfl, r⟩
    exact ⟨i, y, x, rfl, rfl, symm r⟩
  · rintro _ _ _ ⟨i, x, y, rfl, rfl, r⟩ ⟨j, y', z, same, rfl, s⟩
    obtain ⟨rfl, hy⟩ := H.erase_inj same
    cases eq_of_heq hy
    exact ⟨j, x, z, rfl, rfl, trans r s⟩
  · intro a b holds
    obtain ⟨i, x, y, rfl, rfl, l⟩ := H.lawErase _ H.image_le holds
    rcases l with l | rfl
    · exact ⟨i, x, y, rfl, rfl, contains l⟩
    · exact ⟨i, x, x, rfl, rfl, refl x⟩
  · intro g a b fitsA fitsB related
    obtain ⟨i, x, y, rfl, rfl, r⟩ := related
    obtain ⟨j, f, plugA, plugB⟩ := H.frameErase _ H.image_le g fitsA fitsB r
    exact ⟨j, _, _, plugA.symm, plugB.symm, frame f r⟩

/-- **The bridge**: the guarded conversion of two erased formed terms of one sort is their
conversion at that sort. -/
theorem bridge {i : I} {a b : T i} :
    GuardedConversion D (H.erase i a) (H.erase i b) ↔ Conversion E i a b := by
  constructor
  · intro related
    obtain ⟨j, x, y, hx, hy, r⟩ := H.complete related
    obtain ⟨rfl, hxa⟩ := H.erase_inj hx
    obtain ⟨-, hyb⟩ := H.erase_inj hy
    cases eq_of_heq hxa
    cases eq_of_heq hyb
    exact r
  · exact H.sound

/-- The guarded conversion restricted to each sort is the conversion at that sort. -/
theorem restrict_eq : restrict H.erase (GuardedConversion D) = Conversion E :=
  funext fun _ => funext fun _ => funext fun _ => propext H.bridge

/-- **Formation is the carrier**: a raw term is formed in the guarded declaration exactly when
it is an erased formed term. -/
theorem formed_iff {a : α} : Formed D a ↔ ∃ (i : I) (x : T i), H.erase i x = a := by
  constructor
  · intro formed
    obtain ⟨i, x, _, hx, _, _⟩ := H.complete formed
    exact ⟨i, x, hx⟩
  · rintro ⟨i, x, rfl⟩
    exact H.formed i x

/-- **The guarded conversion never changes sort.** -/
theorem same_sort {i j : I} {a : T i} {b : T j}
    (related : GuardedConversion D (H.erase i a) (H.erase j b)) : i = j := by
  obtain ⟨k, x, y, hx, hy, _⟩ := H.complete related
  exact (H.erase_inj hx).1.symm.trans (H.erase_inj hy).1

/-- **A step carries its fibre**: the erasure of any relation at each sort relates only terms
formed in the guarded declaration, so a consumer of erased steps rechecks nothing. -/
theorem image_formed (R : SortedRel T) {a b : α} (related : image H.erase R a b) :
    Formed D a ∧ Formed D b := by
  obtain ⟨i, x, y, rfl, rfl, _⟩ := related
  exact ⟨H.formed i x, H.formed i y⟩

/-- **A run stays in its fibre**: along a run of a sorted step relation whose steps are
conversions, every erased term is formed and guarded-converted to the start. A consumer of the
run rechecks neither. -/
theorem run_converted (Step : SortedRel T) (steps : Step ≤ Conversion E) {i : I} {a b : T i}
    (run : _root_.Relation.ReflTransGen (Step i) a b) :
    GuardedConversion D (H.erase i a) (H.erase i b) := by
  induction run with
  | refl => exact H.formed i a
  | tail _ step ih => exact Guarded.trans ih (H.sound (steps _ _ _ step))

end Erasure

theorem image_mono (erase : (i : I) → T i → α) {R R' : SortedRel T} (le : R ≤ R') :
    image erase R ≤ image erase R' := by
  rintro _ _ ⟨i, x, y, rfl, rfl, related⟩
  exact ⟨i, x, y, rfl, rfl, le i x y related⟩

theorem image_restrict_le (erase : (i : I) → T i → α) (S : α → α → Prop) :
    image erase (restrict erase S) ≤ S := by
  rintro _ _ ⟨i, x, y, rfl, rfl, related⟩
  exact related

end Bridge

/-! ## The fibred declaration a frameless guarded declaration induces

A guarded declaration with no frames, whose conversion keeps a declared sort, already lives on
its formed carrier. Lean's typed definitional equality has this shape: every congruence of its
judgment is a law, and conversion stays at one context and one type. -/

section Induced

open Mettapedia.Logic.Relation.Guarded (GuardedConversion Formed)

variable {α : Type r} {F : Frames.{r, q} α} (D : Guarded.Declaration F) (sortOf : α → I)

/-- The raw terms of a sort that are formed in the guarded declaration. -/
def FormedAt (i : I) : Type r := {a : α // sortOf a = i ∧ Formed D a}

/-- Forget that a raw term is formed. -/
def forget (i : I) (x : FormedAt D sortOf i) : α := x.1

/-- **The induced fibred declaration**: no frames, and the raw laws read through erasure. -/
def induced : Declaration.{u, r, 0} (FormedAt D sortOf) where
  frames := { Frame := fun _ _ => PEmpty, plug := fun f _ => f.elim }
  laws :=
    { toFun := fun R _ x y => D.laws (image (forget D sortOf) R) x.1 y.1
      monotone' := fun _ _ le _ x y holds =>
        D.laws.monotone (image_mono (forget D sortOf) le) x.1 y.1 holds }

/-- **A frameless guarded declaration that keeps sorts is the erasure of the fibred declaration
it induces.** -/
def inducedErasure (noFrames : IsEmpty F.Frame)
    (keeps : ∀ {a b : α}, GuardedConversion D a b → sortOf a = sortOf b) :
    Erasure D (induced D sortOf) where
  erase := forget D sortOf
  injective := by
    rintro ⟨i, x, hx, _⟩ ⟨j, y, hy, _⟩ same
    change x = y at same
    subst same
    subst hx
    subst hy
    rfl
  formed _ x := x.2.2
  lawLift holds := D.laws.monotone (image_restrict_le (forget D sortOf) _) _ _ holds
  frameLift f := f.elim
  lawErase R le a b holds := by
    have related : GuardedConversion D a b :=
      Guarded.contains (D.laws.monotone le a b holds)
    exact ⟨sortOf a, ⟨a, rfl, Guarded.formed_left related⟩,
      ⟨b, (keeps related).symm, Guarded.formed_right related⟩, rfl, rfl, .inl holds⟩
  frameErase _ _ g := (noFrames.false g).elim

/-- **On its formed carrier, a frameless guarded conversion that keeps sorts is a total
equivalence at each sort**: the conversion of the induced fibred declaration. -/
theorem induced_bridge (noFrames : IsEmpty F.Frame)
    (keeps : ∀ {a b : α}, GuardedConversion D a b → sortOf a = sortOf b)
    {i : I} {x y : FormedAt D sortOf i} :
    GuardedConversion D x.1 y.1 ↔ Conversion (induced D sortOf) i x y :=
  (inducedErasure D sortOf noFrames keeps).bridge (i := i) (a := x) (b := y)

end Induced

/-! ## Axiom audit -/

#print axioms least
#print axioms conversion_mono
#print axioms moved
#print axioms constant_iff
#print axioms constant_const_iff
#print axioms Erasure.sound
#print axioms Erasure.complete
#print axioms Erasure.bridge
#print axioms Erasure.formed_iff
#print axioms Erasure.same_sort
#print axioms Erasure.run_converted
#print axioms induced_bridge

end Mettapedia.Logic.Relation.Fibred
