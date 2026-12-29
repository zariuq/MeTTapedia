module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DependentOrders
public import Mettapedia.GSLT.Dynamics.EffectTraceInterleaving

/-!
# Interleavings of two independent articles

The declaration order inside each article may carry dependencies.
All order-preserving interleavings work exactly when the two
articles work on the initial theory and have disjoint public names.
Every interleaving then has the same theory, records and laws as
the two serial orders.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open LeanDeclarations.Revised (Admits)
open IndependentFamilies (Sequence)

namespace IndependentArticles

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open IndependentFamilies (names)
open Revision.Core (result)
open LeanDeclarations.Revised (collect)
open FamilySchedules (Holds Fact)
open PublicationPermutation (Same)
open _root_.Lean (DefinitionSafety)

variable {a : Event} {t : Theory} {p : AxiomPolicy} {xs ys zs ws : List Event}

theorem step_across (valid : t.Valid) (step : Admits p t a) (other : Sequence p t ys)
    (apart : List.Disjoint (names t (a::xs)) (names t ys)) :
    Sequence p (a.commit t) ys ∧ List.Disjoint (names (a.commit t) xs) (names (a.commit t) ys) := by
  rw [IndependentFamilies.cons] at apart
  have more := (step.step.preserves valid).1
  rw [IndependentFamilies.kept more,IndependentFamilies.kept more]
  refine ⟨?_,fun _ m => apart (List.mem_append_right _ m)⟩
  have both := join valid (.next step .empty) other (by
    rw [IndependentFamilies.cons]
    intro n here
    rcases List.mem_append.mp here with hit | miss
    · exact apart (List.mem_append_left _ hit)
    cases miss)
  cases both with
  | next _ rest => exact rest

theorem shuffle (valid : t.Valid) (first : Sequence p t xs) (second : Sequence p t ys)
    (apart : List.Disjoint (names t xs) (names t ys)) (order : Shuffle xs ys zs) :
    Sequence p t zs := by
  induction order generalizing t with
  | nil => exact .empty
  | left _ ih =>
    cases first with
    | next step rest =>
      obtain ⟨other,separate⟩ := step_across valid step second apart
      exact .next step (ih (step.step.preserves valid).2 rest other separate)
  | right _ ih =>
    cases second with
    | next step rest =>
      obtain ⟨other,separate⟩ := step_across valid step first apart.symm
      exact .next step (ih (step.step.preserves valid).2 other rest separate.symm)

theorem all_shuffles (valid : t.Valid) :
    (∀ zs, Shuffle xs ys zs → Sequence p t zs) ↔
      Sequence p t xs ∧ Sequence p t ys ∧ List.Disjoint (names t xs) (names t ys) := by
  constructor
  · intro every
    have left := every _ (.append xs ys)
    have right := every _ (.append_commuted xs ys)
    have distinct := (left.distinct valid).1
    rw [emissions,List.nodup_append] at distinct
    exact ⟨(Sequence.split.mp left).1,(Sequence.split.mp right).1,
      fun n l r => distinct.2.2 n l n r rfl⟩
  · rintro ⟨first,second,apart⟩ _
    exact shuffle valid first second apart

variable (valid : t.Valid) (first : Sequence p t xs) (second : Sequence p t ys)
    (apart : List.Disjoint (names t xs) (names t ys)) (order : Shuffle xs ys zs)
include valid first second apart order

theorem interleaving_facts (a : Fact) :
    Holds (result t zs) a ↔ Holds (result t xs) a ∨ Holds (result t ys) a := by
  have both := join valid first second apart
  have actual := shuffle valid first second apart order
  obtain ⟨more,next⟩ := first.grows valid
  rw [(PublicationPermutation.reorder valid actual both order.perm_append).1,concat]
  exact together valid next more second (Sequence.split.mp both).2 a

theorem outcomes (other : Shuffle xs ys ws) :
    result t zs = result t ws ∧ ∀ l, Same (collect t l zs) (collect t l ws) :=
  PublicationPermutation.reorder valid (shuffle valid first second apart order)
    (shuffle valid first second apart other) (order.perm_append.trans other.perm_append.symm)

theorem conversions (other : Shuffle xs ys ws) {U : Nat} {s : DefinitionSafety}
    {Γ : List LocalDecl} {x y T : Expr} :
    Revision.Derives (result t zs) U s Γ x y T ↔ Revision.Derives (result t ws) U s Γ x y T := by
  rw [(outcomes valid first second apart order other).1]

end IndependentArticles
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
