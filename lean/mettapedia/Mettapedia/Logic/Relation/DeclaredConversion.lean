module

public import Mettapedia.Logic.Relation.StrategyNeed
public import Mathlib.Order.FixedPoints

/-!
# The conversion a program declares

A program declares laws: rewrites at the root, equations, and laws whose side conditions read the
current space, as the unfolding of a defined name reads its definition. Its **declared step** is a
law inside any stack of frames (`Contextual`). Its **conversion** is the equivalence that step
generates (`Conversion`). No construct beyond the step and the closure of a call is needed to
state it:

* **It is the least closure of five rules** (`ConversionRules`, `conversionRules_iff`):
  reflexivity, symmetry, transitivity, a law, and a conversion inside a frame. A program states it
  as a call.
* **It is the least congruent equivalence containing the laws** (`conversion_least`,
  `conversion_congruent`, `conversion_equivalence`).
* **It grows with the laws** (`conversion_mono`). Laws that read the space grow with the space,
  and so does the conversion.
* **Laws may depend on the conversion itself**, monotonically: non-linear rules that compare two
  arguments, or laws conditioned on judgments that use conversion. Their conversion is a least
  fixed point (`ConditionalConversion`). It is the least congruent equivalence closed under its own
  laws (`conditionalConversion_least`, `conditionalConversion_fixed`).
* **With no laws it is equality** (`conversion_bot`).
* **Deciding it is a separate matter.** On a confluent declared step, a complete strategy decides
  it by comparing normal forms (`conversion_iff_eq_of_strategy`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Logic.Relation.DeclaredConversion

open _root_.Relation
open Mettapedia.Logic.Relation (Confluent IsNormalFormOf)
open Mettapedia.Logic.Relation.StrategyNeed (IsStrategy Complete conv_iff_eq_of_strategy)

universe u v

/-- The one-hole frames of a term syntax, and how a term fills one. -/
structure Frames (α : Type u) where
  Frame : Type v
  plug : Frame → α → α

variable {α : Type u} (F : Frames.{u, v} α)

/-- **The declared step**: a law at the hole of a stack of frames. -/
inductive Contextual (laws : α → α → Prop) : α → α → Prop
  | law {a b : α} : laws a b → Contextual laws a b
  | frame (f : F.Frame) {a b : α} : Contextual laws a b → Contextual laws (F.plug f a) (F.plug f b)

/-- **The conversion a program declares**: the equivalence its declared step generates. -/
abbrev Conversion (laws : α → α → Prop) : α → α → Prop :=
  EqvGen (Contextual F laws)

/-- A relation that every frame preserves. -/
def Congruent (R : α → α → Prop) : Prop :=
  ∀ (f : F.Frame) {a b : α}, R a b → R (F.plug f a) (F.plug f b)

/-- **The five rules** of a conversion, as a program states them. -/
inductive ConversionRules (laws : α → α → Prop) : α → α → Prop
  | refl (a : α) : ConversionRules laws a a
  | symm {a b : α} : ConversionRules laws a b → ConversionRules laws b a
  | trans {a b c : α} : ConversionRules laws a b → ConversionRules laws b c → ConversionRules laws a c
  | law {a b : α} : laws a b → ConversionRules laws a b
  | frame (f : F.Frame) {a b : α} : ConversionRules laws a b →
      ConversionRules laws (F.plug f a) (F.plug f b)

variable {F}

theorem conversion_equivalence (laws : α → α → Prop) : Equivalence (Conversion F laws) :=
  EqvGen.is_equivalence _

/-- The conversion is preserved by every frame. -/
theorem conversion_congruent (laws : α → α → Prop) : Congruent F (Conversion F laws) := by
  intro f a b converts
  induction converts with
  | rel _ _ moves => exact .rel _ _ (.frame f moves)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

/-- **The conversion is the least congruent equivalence containing the laws.** -/
theorem conversion_least {laws R : α → α → Prop} (equivalence : Equivalence R) (congruent : Congruent F R)
    (contains : ∀ a b, laws a b → R a b) {a b : α} (converts : Conversion F laws a b) : R a b := by
  induction converts with
  | rel _ _ moves =>
      induction moves with
      | law holds => exact contains _ _ holds
      | frame f _ ih => exact congruent f ih
  | refl x => exact equivalence.refl x
  | symm _ _ _ ih => exact equivalence.symm ih
  | trans _ _ _ _ _ first second => exact equivalence.trans first second

/-- **The five rules derive exactly the conversion.** -/
theorem conversionRules_iff {laws : α → α → Prop} {a b : α} :
    ConversionRules F laws a b ↔ Conversion F laws a b := by
  constructor
  · intro derived
    induction derived with
    | refl x => exact .refl x
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ first second => exact .trans _ _ _ first second
    | law holds => exact .rel _ _ (.law holds)
    | frame f _ ih => exact conversion_congruent laws f ih
  · exact conversion_least ⟨.refl, .symm, .trans⟩ (fun f _ _ derived => .frame f derived)
      (fun _ _ holds => .law holds)

/-- **The conversion grows with the laws**, and so with a space the laws read. -/
theorem conversion_mono {laws laws' : α → α → Prop} (sub : ∀ a b, laws a b → laws' a b) {a b : α}
    (converts : Conversion F laws a b) : Conversion F laws' a b :=
  conversion_least (conversion_equivalence laws') (conversion_congruent laws')
    (fun _ _ holds => .rel _ _ (.law (sub _ _ holds))) converts

/-- With no laws, the declared step never moves. -/
theorem contextual_bot_eq {a b : α} (moves : Contextual F (fun _ _ => False) a b) : a = b := by
  induction moves with
  | law impossible => exact impossible.elim
  | frame f _ ih => rw [ih]

/-- **With no laws the conversion is equality.** -/
theorem conversion_bot {a b : α} : Conversion F (fun _ _ => False) a b ↔ a = b := by
  constructor
  · intro converts
    induction converts with
    | rel _ _ moves => exact contextual_bot_eq moves
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  · rintro rfl
    exact .refl _

/-! ## Laws that depend on the conversion -/

/-- One round: the conversion of the laws a relation licenses. -/
def round (laws : (α → α → Prop) →o (α → α → Prop)) : (α → α → Prop) →o (α → α → Prop) where
  toFun R := Conversion F (laws R)
  monotone' := fun _ _ le _ _ converts =>
    conversion_mono (fun x y holds => laws.monotone le x y holds) converts

variable (F) in
/-- **The conversion of laws that depend on it**: the least fixed point of a round. -/
noncomputable def ConditionalConversion (laws : (α → α → Prop) →o (α → α → Prop)) : α → α → Prop :=
  OrderHom.lfp (round (F := F) laws)

/-- The conditional conversion is the conversion of its own laws. -/
theorem conditionalConversion_fixed (laws : (α → α → Prop) →o (α → α → Prop)) :
    Conversion F (laws (ConditionalConversion F laws)) = ConditionalConversion F laws :=
  OrderHom.map_lfp (round (F := F) laws)

theorem conditionalConversion_equivalence (laws : (α → α → Prop) →o (α → α → Prop)) :
    Equivalence (ConditionalConversion F laws) := by
  rw [← conditionalConversion_fixed laws]
  exact conversion_equivalence _

theorem conditionalConversion_congruent (laws : (α → α → Prop) →o (α → α → Prop)) :
    Congruent F (ConditionalConversion F laws) := by
  rw [← conditionalConversion_fixed laws]
  exact conversion_congruent _

/-- The conditional conversion contains the laws it licenses. -/
theorem conditionalConversion_contains (laws : (α → α → Prop) →o (α → α → Prop)) {a b : α}
    (holds : laws (ConditionalConversion F laws) a b) : ConditionalConversion F laws a b := by
  rw [← conditionalConversion_fixed laws]
  exact .rel _ _ (.law holds)

/-- **The conditional conversion is the least congruent equivalence closed under its own laws.** -/
theorem conditionalConversion_least (laws : (α → α → Prop) →o (α → α → Prop)) {R : α → α → Prop}
    (equivalence : Equivalence R) (congruent : Congruent F R) (closed : ∀ a b, laws R a b → R a b) {a b : α}
    (converts : ConditionalConversion F laws a b) : R a b :=
  OrderHom.lfp_le (round (F := F) laws)
    (fun _ _ derived => conversion_least equivalence congruent closed derived) a b converts

/-- Laws that do not read the conversion give the plain conversion. -/
theorem conditionalConversion_const (laws : α → α → Prop) {a b : α} :
    ConditionalConversion F (OrderHom.const _ laws) a b ↔ Conversion F laws a b := by
  constructor
  · exact conditionalConversion_least (OrderHom.const _ laws) (conversion_equivalence laws)
      (conversion_congruent laws) (fun _ _ holds => .rel _ _ (.law holds))
  · intro converts
    rw [← conditionalConversion_fixed]
    exact converts

/-! ## Deciding it -/

/-- **A complete strategy decides the conversion**: on a confluent declared step, two terms are
convertible exactly when normal forms the strategy reaches from them are equal. -/
theorem conversion_iff_eq_of_strategy {laws strategy : α → α → Prop}
    (sub : IsStrategy strategy (Contextual F laws)) (complete : Complete strategy (Contextual F laws))
    (confluent : Confluent (Contextual F laws)) {a b n m : α}
    (normalA : IsNormalFormOf strategy a n) (normalB : IsNormalFormOf strategy b m) :
    Conversion F laws a b ↔ n = m :=
  conv_iff_eq_of_strategy sub complete confluent normalA normalB

/-! ## Axiom audit -/

#print axioms conversion_least
#print axioms conversionRules_iff
#print axioms conversion_mono
#print axioms conversion_bot
#print axioms conditionalConversion_fixed
#print axioms conditionalConversion_least
#print axioms conditionalConversion_const
#print axioms conversion_iff_eq_of_strategy

end Mettapedia.Logic.Relation.DeclaredConversion
