module

public import Mettapedia.Logic.Relation.DeclaredConversion

/-!
# Guarded conversion: conversion fibred over formation

A typed language's conversion is equality at a formed type, `Γ ⊢ a ≡ b : A`. It lives in the
fibre over formation, a dependent pair of a formation and a conversion over it, not a product of
the two. The formation-blind conversion of `DeclaredConversion` closes laws under every syntactic
frame, so a law that holds only at a formed type escapes its fibre. The fibration has three
faces, each forced by a witness:

* **Guard.** Congruence passes only through formed contexts: a frame applies where it fits
  (`frame`). Witness: the formation-blind collapse. Lean's two proofs of one proposition are
  definitionally equal, and any formation-blind congruence that contains beta and Lean's typed
  equalities then proves `Prop ≡ Type` (`Mettapedia.Languages.Lean.TypedConversion`).
* **Partiality.** The conversion is a partial equivalence whose diagonal is formation: a term is
  formed exactly when it is related to itself (`Formed`, `formed_left`, `formed_right`). Witness:
  Lean's typing is the diagonal of its definitional equality.
* **Dependency.** Laws and guards read the relation, monotonically. Dependent congruence is such a
  law: the type of `f a` depends on `a`, so `f a ≡ f a' : B[a]` moves the type index and reads the
  relation instead of being a frame. Through the conversion rule (a term of type `A` has every type
  convertible to `A`), formation and conversion are one fixed point. Witness: Lean's judgment needs
  no frames at all; each of its congruences is such a law.

The conversion is the least partial equivalence that contains its laws and that every fitting
frame preserves, taken as a least fixed point because laws and guards read it
(`GuardedConversion`, `least`, `fixed`). With every frame fitting and every term formed, it is the
declared conversion (`unguarded_eq`).

This is the extrinsic form: formation is a predicate on a formation-blind carrier. The intended
final form is intrinsic: a formation-indexed carrier, that is, dependent sorts in GSLT signatures
(seeded by `Mettapedia.GSLT.LanguageDef.DependentSignatures`), where the collapse cannot be
stated. The bridge theorem, that the extrinsic and intrinsic conversions agree on formed terms, is
`Mettapedia.Logic.Relation.FibredConversion` (`Fibred.Erasure.bridge`, `formed_iff`, `same_sort`,
`induced_bridge`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Logic.Relation.Guarded

open Mettapedia.Logic.Relation.DeclaredConversion
  (Frames Conversion ConditionalConversion conversion_congruent conversion_least)

universe u v

variable {α : Type u} (F : Frames.{u, v} α)

/-- **One generation**: the least partial equivalence that contains `laws` and that every frame
preserves where it fits. There is no reflexivity rule: a term is related to itself only when a
law or a closure derives it. -/
inductive Generated (laws : α → α → Prop) (fits : F.Frame → α → Prop) : α → α → Prop
  | law {a b : α} : laws a b → Generated laws fits a b
  | frame (f : F.Frame) {a b : α} : fits f a → fits f b → Generated laws fits a b →
      Generated laws fits (F.plug f a) (F.plug f b)
  | symm {a b : α} : Generated laws fits a b → Generated laws fits b a
  | trans {a b c : α} : Generated laws fits a b → Generated laws fits b c →
      Generated laws fits a c

variable {F}

theorem Generated.mono {laws laws' : α → α → Prop} {fits fits' : F.Frame → α → Prop}
    (moreLaws : ∀ a b, laws a b → laws' a b) (moreFits : ∀ f a, fits f a → fits' f a)
    {a b : α} (derived : Generated F laws fits a b) : Generated F laws' fits' a b := by
  induction derived with
  | law holds => exact .law (moreLaws _ _ holds)
  | frame f fitsA fitsB _ ih => exact .frame f (moreFits _ _ fitsA) (moreFits _ _ fitsB) ih
  | symm _ ih => exact .symm ih
  | trans _ _ first second => exact .trans first second

/-- **A declaration**: laws and frame guards that may read the relation, monotonically. -/
structure Declaration (F : Frames.{u, v} α) where
  laws : (α → α → Prop) →o (α → α → Prop)
  fits : (α → α → Prop) →o (F.Frame → α → Prop)

/-- One round: the generation of the laws and guards a relation licenses. -/
def generation (D : Declaration F) : (α → α → Prop) →o (α → α → Prop) where
  toFun R := Generated F (D.laws R) (D.fits R)
  monotone' := fun _ _ le _ _ derived =>
    Generated.mono (fun x y holds => D.laws.monotone le x y holds)
      (fun f x fits => D.fits.monotone le f x fits) derived

/-- **The guarded conversion of a declaration**: the least fixed point of its rounds. -/
noncomputable def GuardedConversion (D : Declaration F) : α → α → Prop :=
  OrderHom.lfp (generation D)

/-- **Formation is the diagonal**: a term is formed when it is related to itself. -/
def Formed (D : Declaration F) (a : α) : Prop :=
  GuardedConversion D a a

/-- The guarded conversion is the generation of its own laws and guards. -/
theorem fixed (D : Declaration F) :
    Generated F (D.laws (GuardedConversion D)) (D.fits (GuardedConversion D)) =
      GuardedConversion D :=
  OrderHom.map_lfp (generation D)

theorem fixed_iff (D : Declaration F) (a b : α) :
    Generated F (D.laws (GuardedConversion D)) (D.fits (GuardedConversion D)) a b ↔
      GuardedConversion D a b :=
  Iff.of_eq (congrFun (congrFun (fixed D) a) b)

theorem symm {D : Declaration F} {a b : α} (related : GuardedConversion D a b) :
    GuardedConversion D b a :=
  (fixed_iff D b a).mp (.symm ((fixed_iff D a b).mpr related))

theorem trans {D : Declaration F} {a b c : α} (first : GuardedConversion D a b)
    (second : GuardedConversion D b c) : GuardedConversion D a c :=
  (fixed_iff D a c).mp (.trans ((fixed_iff D a b).mpr first) ((fixed_iff D b c).mpr second))

/-- The guarded conversion contains the laws it licenses. -/
theorem contains {D : Declaration F} {a b : α} (holds : D.laws (GuardedConversion D) a b) :
    GuardedConversion D a b :=
  (fixed_iff D a b).mp (.law holds)

/-- **Guarded congruence**: a frame preserves the conversion wherever it fits both sides. -/
theorem frame {D : Declaration F} (f : F.Frame) {a b : α}
    (fitsA : D.fits (GuardedConversion D) f a) (fitsB : D.fits (GuardedConversion D) f b)
    (related : GuardedConversion D a b) : GuardedConversion D (F.plug f a) (F.plug f b) :=
  (fixed_iff D _ _).mp (.frame f fitsA fitsB ((fixed_iff D a b).mpr related))

/-- **The guarded conversion is least**: every partial equivalence that contains the laws it
licenses, and that the frames it lets fit preserve, contains it. -/
theorem least {D : Declaration F} {R : α → α → Prop}
    (symmR : ∀ {a b : α}, R a b → R b a) (transR : ∀ {a b c : α}, R a b → R b c → R a c)
    (lawsR : ∀ {a b : α}, D.laws R a b → R a b)
    (framesR : ∀ (f : F.Frame) {a b : α}, D.fits R f a → D.fits R f b → R a b →
      R (F.plug f a) (F.plug f b))
    {a b : α} (related : GuardedConversion D a b) : R a b := by
  have closed : generation D R ≤ R := by
    intro x y derived
    change Generated F (D.laws R) (D.fits R) x y at derived
    induction derived with
    | law holds => exact lawsR holds
    | frame f fitsA fitsB _ ih => exact framesR f fitsA fitsB ih
    | symm _ ih => exact symmR ih
    | trans _ _ first second => exact transR first second
  exact OrderHom.lfp_le (generation D) closed a b related

/-- Related terms are formed. -/
theorem formed_left {D : Declaration F} {a b : α} (related : GuardedConversion D a b) :
    Formed D a :=
  trans related (symm related)

theorem formed_right {D : Declaration F} {a b : α} (related : GuardedConversion D a b) :
    Formed D b :=
  trans (symm related) related

/-! ## The untyped special case -/

/-- **The declaration of an untyped conversion**: every frame fits and every term is related to
itself. -/
def unguarded (laws : (α → α → Prop) →o (α → α → Prop)) : Declaration F where
  laws :=
    { toFun := fun R a b => laws R a b ∨ a = b
      monotone' := fun _ _ le a b holds => holds.imp (fun law => laws.monotone le a b law) id }
  fits := OrderHom.const _ (fun _ _ => True)

theorem generation_unguarded_iff (laws : (α → α → Prop) →o (α → α → Prop))
    (R : α → α → Prop) (a b : α) :
    generation (unguarded (F := F) laws) R a b ↔ Conversion F (laws R) a b := by
  constructor
  · intro derived
    change Generated F (fun a b => laws R a b ∨ a = b) (fun _ _ => True) a b at derived
    induction derived with
    | law holds =>
        rcases holds with law | rfl
        · exact .rel _ _ (.law law)
        · exact .refl _
    | frame f _ _ _ ih => exact conversion_congruent _ f ih
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ first second => exact .trans _ _ _ first second
  · intro converts
    change Generated F (fun a b => laws R a b ∨ a = b) (fun _ _ => True) a b
    exact conversion_least
      (R := Generated F (fun a b => laws R a b ∨ a = b) (fun _ _ => True))
      ⟨fun x => .law (Or.inr rfl), fun derived => .symm derived,
        fun first second => .trans first second⟩
      (fun f _ _ derived => .frame f trivial trivial derived)
      (fun _ _ law => .law (Or.inl law)) converts

/-- **With every frame fitting and every term reflexive, the guarded conversion is the declared
conditional conversion.** -/
theorem unguarded_eq (laws : (α → α → Prop) →o (α → α → Prop)) :
    GuardedConversion (unguarded (F := F) laws) = ConditionalConversion F laws := by
  have rounds : generation (unguarded (F := F) laws) =
      Mettapedia.Logic.Relation.DeclaredConversion.round (F := F) laws :=
    OrderHom.ext _ _ (funext fun R => funext fun a => funext fun b =>
      propext (generation_unguarded_iff laws R a b))
  unfold GuardedConversion ConditionalConversion
  rw [rounds]

/-! ## Licensing a decision procedure

A typed conversion need not be decidable: Lean's is not, and its kernel is knowingly incomplete.
A procedure that decides it is then licensed one-sidedly: every yes is a conversion, and every
conversion inside a declared fragment gets a yes. When the fragment is everything, this is the
two-sided adequacy of a decidable conversion. -/

/-- Every yes of `decides` is a conversion. -/
def Sound (decides C : α → α → Prop) : Prop :=
  ∀ {a b : α}, decides a b → C a b

/-- Every conversion inside `fragment` gets a yes. -/
def CompleteOn (fragment decides C : α → α → Prop) : Prop :=
  ∀ {a b : α}, fragment a b → C a b → decides a b

/-- **A licensed decision procedure**: sound everywhere, complete on a declared fragment. -/
structure Licensed (fragment decides C : α → α → Prop) : Prop where
  sound : Sound decides C
  complete : CompleteOn fragment decides C

/-- On its fragment a licensed procedure decides the conversion exactly. -/
theorem Licensed.iff {fragment decides C : α → α → Prop} (license : Licensed fragment decides C)
    {a b : α} (inside : fragment a b) : decides a b ↔ C a b :=
  ⟨license.sound, license.complete inside⟩

/-- A procedure licensed on every pair decides the conversion: two-sided adequacy. -/
theorem Licensed.eq_of_total {decides C : α → α → Prop}
    (license : Licensed (fun _ _ => True) decides C) : decides = C :=
  funext fun _ => funext fun _ => propext (license.iff trivial)

/-- A sound procedure stays licensed on a smaller fragment. -/
theorem Licensed.restrict {fragment fragment' decides C : α → α → Prop}
    (license : Licensed fragment decides C) (smaller : ∀ {a b : α}, fragment' a b → fragment a b) :
    Licensed fragment' decides C :=
  ⟨license.sound, fun inside converts => license.complete (smaller inside) converts⟩

/-- **Sound by construction**: a procedure whose every yes is derived by the laws and the fitting
frames of a declaration is sound for its guarded conversion. -/
theorem sound_of_derived {D : Declaration F} {decides : α → α → Prop}
    (derived : ∀ {a b : α}, decides a b →
      Generated F (D.laws (GuardedConversion D)) (D.fits (GuardedConversion D)) a b) :
    Sound decides (GuardedConversion D) :=
  fun yes => (fixed_iff D _ _).mp (derived yes)

/-! ## Axiom audit -/

#print axioms least
#print axioms frame
#print axioms formed_left
#print axioms unguarded_eq
#print axioms Licensed.eq_of_total
#print axioms sound_of_derived

end Mettapedia.Logic.Relation.Guarded
