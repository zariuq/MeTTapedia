module

public import Mettapedia.OSLF.Syntax.SchemeMatching
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.RecordedInstances
public import Mettapedia.GSLT.Compilation.Correctness.StructuralEquality

/-!
# Judgments can be compared

Two judgments are equal exactly when their trees are, and trees are data. So it is decidable whether two judgments are
equal, if this is so for the names in them: the declarations, the further operations of the frame, and the atomic sorts.

The sort arguments of an operation are a function. Two such functions can be equal without being the same expression,
and then nothing that moves data along this equation can be evaluated in the kernel. So an operation is compared by a
key that contains no function (`headKey`), and the comparison of two judgments can be evaluated there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Head)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open ParametricSource (ParameterTerms)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}

/-- Sorts are compared by their expressions. The comparison that Lean derives for the structure `Ty` moves data along an
equation of expressions, and for composite sorts the kernel does not get to the end of it. -/
@[instance_reducible]
def sortEquality [DecidableEq V] : DecidableEq (Ty H V) := fun a b =>
  decidable_of_iff (a.expr = b.expr) ⟨fun same => by cases a; cases b; cases same; rfl, congrArg Ty.expr⟩

attribute [local instance] sortEquality

instance {F : Type → Type} {ds : Schemes H F} [DecidableEq ds.Site] [DecidableEq V] : DecidableEq (Occurrence ds V) :=
  PremiseValues.key_injective.decidableEq

variable {B : Frame (Constructor.signature cs V)}

/-- An operation of the terms over a frame as data: the declaration or the name that is used, the sorts, the kind of a
collection, and a number. -/
def headKey : Head (ParameterTerms cs B) → Option cs.Site × Option B.Names × List (Ty H V) × Option CollType × Nat
  | ⟨_, .inl ⟨.declared o, _⟩⟩ => (some (PremiseValues.key o).1, none, (PremiseValues.key o).2, none, 0)
  | ⟨_, .inl ⟨.lambda a b, _⟩⟩ => (none, none, [a, b], none, 0)
  | ⟨_, .inl ⟨.substitute a b, _⟩⟩ => (none, none, [a, b], none, 1)
  | ⟨_, .inl ⟨.multiLambda a b n, _⟩⟩ => (none, none, [a, b], none, n + 2)
  | ⟨_, .inl ⟨.collection k a n, _⟩⟩ => (none, none, [a], some k, n)
  | ⟨_, .inr o⟩ => (none, some o.key, [], none, 0)

theorem headKey_injective : Function.Injective (headKey (B := B)) := by
  rintro ⟨_, ⟨a, rfl⟩ | a⟩ ⟨_, ⟨b, rfl⟩ | b⟩ same
  · have operators : a = b := by
      cases a <;> cases b
      case declared.declared o o' =>
        simp only [headKey, Prod.mk.injEq, Option.some.injEq, and_true, true_and] at same
        exact congrArg _ (PremiseValues.key_injective (Prod.ext same.1 same.2))
      all_goals simp_all [headKey]
    subst operators
    rfl
  · cases a <;> cases congrArg (·.2.1) same
  · cases b <;> cases congrArg (·.2.1) same
  · obtain ⟨n⟩ := a
    obtain ⟨n'⟩ := b
    obtain rfl : n = n' := Option.some.inj (congrArg (·.2.1) same)
    rfl

-- the equality of keys is an instance with more parts than the usual bound allows
set_option synthInstance.maxSize 256 in
instance [DecidableEq cs.Site] [DecidableEq V] [DecidableEq B.Names] : DecidableEq (Head (ParameterTerms cs B)) :=
  headKey_injective.decidableEq

instance [DecidableEq cs.Site] [DecidableEq rs.Site] [DecidableEq V] [DecidableEq B.Names] :
    DecidableEq (RecordedProofs.Tree rs B) := instDecidableEqProd

instance [DecidableEq cs.Site] [DecidableEq rs.Site] [DecidableEq V] [DecidableEq B.Names] {Γ : List (Ty H V)} :
    DecidableEq (JudgmentAt (arities cs rs V) B Γ) :=
  RecordedProofs.tree_injective.decidableEq

instance : DecidableEq CollectionSplices.Splice
  | ⟨k, n⟩, ⟨k', n'⟩ => decidable_of_iff (k = k' ∧ n = n') (by simp)

instance [DecidableEq cs.Site] : DecidableEq (CollectionSplices.extend cs).Site :=
  inferInstanceAs (DecidableEq (cs.Site ⊕ CollectionSplices.Splice))

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
