module

public import Mettapedia.GSLT.Dynamics.JointInterpretation
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# An instrument archive and two interpretations

The first source is a cyclic graph, with repeated ports. The other
is a pair of unrelated tables: two-channel readings and position
annotations. One observer identifies each reading with the graph node
named by the first channel, another uses the second. Both lose data.
Their common receiver can represent the complete sources and still
make genuine cross-source identifications.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.SharedInstrument

open _root_.CategoryTheory
open Mettapedia.GraphTheory.Representation SourceAmalgamation PortIncidence
open Mettapedia.GSLT.Dynamics.JointInterpretation
open Mettapedia.TypeTheory.UniversalDependentFamilyDescent

inductive Table where
  | measurement | index

def SchemaOf : Bool → Type
  | false => Schema
  | true => Discrete Table

instance schemaCategory : ∀ i, SmallCategory (SchemaOf i)
  | false => inferInstanceAs (SmallCategory Schema)
  | true => inferInstanceAs (SmallCategory (Discrete Table))

def vocabulary : ∀ i, SchemaOf i ⥤ Schema
  | false => 𝟭 Schema
  | true => Discrete.functor fun t : Table => match t with
      | .measurement => SortName.node
      | .index => SortName.mark

def inputs : ∀ i, SchemaOf i ⥤ Type
  | false => table Controls.shared
  | true => Discrete.functor fun t : Table => match t with
      | .measurement => Bool × Bool
      | .index => ℕ

def choose (right : Bool) (x : Bool × Bool) := if right then x.2 else x.1

def reader (right : Bool) : ∀ i, inputs i ⟶ vocabulary i ⋙ table Controls.shared
  | false => Controls.compare false
  | true => Discrete.natTrans (fun t => match t with
      | ⟨.measurement⟩ => ↾(choose right)
      | ⟨.index⟩ => ↾(fun k : ℕ => (k,false,1)))

abbrev views (w : Bool) := kernel (reader w)
abbrev measurement : SchemaOf true := Discrete.mk Table.measurement

theorem lossy (w : Bool) : ¬ Separated (views w) := by
  intro sep
  have inj := (kernel_separated_iff (reader w)).mp sep true measurement
  cases w
  · have eq : (false,false) = (false,true) := inj rfl
    exact Bool.false_ne_true (congrArg Prod.snd eq)
  · have eq : (false,false) = (true,false) := inj rfl
    exact Bool.false_ne_true (congrArg Prod.fst eq)

theorem compare_at {b : Schema} (p q : Ref vocabulary inputs b) :
    position (common views) p = position (common views) q ↔
      ∀ w, read (reader w) p = read (reader w) q := by
  rw [profile]
  exact ⟨fun h w => congrArg ((realize (reader w)).app b) (h w),
    fun h w => realize_injective (reader w) b (h w)⟩

theorem faithful : Separated (common views) := by
  apply (faithful_iff _).mp
  intro i a x y eq
  have every (w : Bool) : (reader w i).app a x = (reader w i).app a y := by
    have e := (compare_at (origin vocabulary inputs i a x) (origin vocabulary inputs i a y)).mp eq w
    exact e
  cases i with
  | false => exact every false
  | true =>
    change Discrete Table at a
    rcases a with ⟨_ | _⟩
    · exact Prod.ext (every false) (every true)
    · exact congrArg Prod.fst (every false)

/-- All families over the original answers, not just fixed output
types, can be carried by the joint compatible image. -/
theorem carries_families :
    ∀ i a, AllFamiliesDescend.{0,0,0} (localViews views i a).compatibleReadout :=
  (dependent_iff views).mpr faithful

def reading (x y : Bool) := origin vocabulary inputs true measurement (x,y)
def instrument (b : Bool) := origin vocabulary inputs false SortName.node b

theorem share_iff (x y b : Bool) :
    position (common views) (reading x y) = position (common views) (instrument b) ↔
      x = b ∧ y = b := by
  refine (compare_at (reading x y) (instrument b)).trans ?_
  constructor
  · intro h; exact ⟨h false,h true⟩
  · rintro ⟨rfl,rfl⟩ (_ | _) <;> rfl

theorem must_keep_disagreement :
    position (views false) (reading false true) = position (views false) (instrument false) ∧
    position (views true) (reading false true) = position (views true) (instrument true) ∧
    ∀ b, position (common views) (reading false true) ≠ position (common views) (instrument b) := by
  refine ⟨realize_injective (reader false) _ ?_,realize_injective (reader true) _ ?_,?_⟩
  · rfl
  · rfl
  · intro b h
    obtain ⟨left,right⟩ := (share_iff ..).mp h
    exact Bool.false_ne_true (left.trans right.symm)

end Mettapedia.Languages.MeTTa.PrimeComparisons.SharedInstrument
