module

public import Mettapedia.Languages.MeTTa.SpaceKindTheories
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachedTypedCalls
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Strategies.SpaceOperationalViewCanary

/-!
# What can be recovered from a space?

First choose a theory of storage, then a matcher, then an activation
policy. The three have different invariance properties.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.TransformSpaces

open SpaceKinds SpaceKindRefinement SpaceKindTheories
open Mettapedia.GSLT.Core.NonFactorization

section Observers

variable {α κ : Type*} [DecidableEq α]

/-- Summing all natural-valued prices of answers still sees individual
multiplicities. A single price, such as a flat per-answer cost, need not. -/
theorem prices_iff (s t : Multiset α) :
    (∀ price : α → Nat, (s.map price).sum = (t.map price).sum) ↔ s = t := by
  constructor
  · intro eq
    apply Multiset.ext.mpr
    intro x
    let price (y : α) : Nat := if y = x then 1 else 0
    have single (ys : Multiset α) : (ys.map price).sum = ys.count x := by
      induction ys using Multiset.induction_on with
      | empty => simp
      | cons a rest ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, add_comm]
        simp only [price, eq_comm]
    rw [← single, ← single]
    exact eq price
  · rintro rfl _
    rfl

def SamePrices (B C : Behaviour α) (history : List (Command α)) : Prop :=
  ∀ pre, pre <+: history → ∀ (answers : α → List α) (price : α → Nat),
    ((matchView answers (view B pre)).map price).sum =
    ((matchView answers (view C pre)).map price).sum

theorem samePrices_iff {B C : Behaviour α} {history : List (Command α)} :
    SamePrices B C history ↔ ∀ pre, pre <+: history → view B pre = view C pre := by
  simp only [SamePrices, prices_iff, matchView_eq_iff]

theorem map_prices_iff {key : α → κ} {ρ : Resolution key} {B C : Behaviour α}
    (map : (mapTheory key ρ).Holds B) (bag : bagTheory.Holds C)
    (history : List (Command α)) :
    SamePrices B C history ↔ FreshAlong key 0 history :=
  samePrices_iff.trans (map_bag_agree_iff map bag history)

theorem set_prices_iff {B C : Behaviour α}
    (set : setTheory.Holds B) (bag : bagTheory.Holds C)
    (history : List (Command α)) :
    SamePrices B C history ↔ FreshAlong id 0 history :=
  samePrices_iff.trans (set_bag_agree_iff set bag history)

end Observers

/-- Even all additive match observers leave first-answer commitment
underdetermined. The two engines here realize the same bag laws. -/
theorem prices_forget_first :
    let a := (logMachine (α := Nat) .front).behaviour
    let b := (swapBagMachine (α := Nat)).behaviour
    let h := [Command.add 1, .add 2, .add 3, .remove 1]
    SamePrices a b h ∧ (a h).head? ≠ (b h).head? := by
  obtain ⟨log, swap, l, r⟩ := SpaceKindTheories.Controls.bag_order_free
  refine ⟨samePrices_iff.mpr (fun pre _ => congrFun (bag_determines_view log swap) pre), ?_⟩
  rw [l, r]
  decide

section Activation

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep Mettapedia.OSLF.Framework
open PrimeCandidates.DeclarationBased.SpaceOperationalViewBoundary
open ReductionViewIndexedModalities

/-- With the activation policy fixed, eliminate the receipt and recover
the exact ordered successor list, not just the possibility of a rewrite. -/
theorem triggered_iff (L : LanguageDef.Source) (r : ReductionView L) (env : RelationEnv)
    (depth : Nat) (store : List Pattern) (x : Pattern) (out : List Pattern) :
    (∃ receipt, (rewriteTriggeredView L r env depth).step store x out receipt) ↔
      store = [x] ∧ out = rewriteAt (engineBasePremises env) L depth x ∧ out ≠ [] := by
  constructor
  · rintro ⟨⟨source, successors, exact⟩, single, rfl, rfl, ne⟩
    exact ⟨single, exact, ne⟩
  · rintro ⟨single, eq, ne⟩
    exact ⟨⟨x, out, eq⟩, single, rfl, rfl, ne⟩

open PrimeCandidates.SpaceOperationalViewCanary
open PrimeCandidates.DeclarationBased.ReductionChoiceNormalFormBoundary

def profile (active : Bool) := if active then triggered else inert

theorem no_activation_from_structure :
    ¬ Factors (fun b => ((profile b).observe, (profile b).resident, (profile b).reduction))
      (fun b => (profile b).CanFire initialStore choiceDemo) := by
  refine NonTrivialFiber.not_factors ⟨false, true, rfl, ?_⟩
  intro eq
  exact inert_choice_cannot_fire (Eq.mpr eq triggered_choice_can_fire)

end Activation

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.Controls (quoteRow numberRow)
open SpaceTheory SpaceTheory.ReachedTypedCalls
open OSLFCore (Atom)

/-- The same edit is monotone for every old assignment derivation but
withdraws the joint hold decision at a fresh call. -/
theorem type_extension_withdraws_hold (base sub : Atom → Atom → Prop) :
    let before := [quoteRow].map (PettaSourceTypeRows.declaration "h")
    let after := [quoteRow, numberRow].map (PettaSourceTypeRows.declaration "h")
    (∀ a t, Assignments.HasType base sub before a t → Assignments.HasType base sub after a t) ∧
      jointlyHeld (saturatedArrows "h" 1 before) 0 = true ∧
      jointlyHeld (saturatedArrows "h" 1 after) 0 = false := by
  refine ⟨fun _ _ => Assignments.type_mono ?_, ?_⟩
  · intro a h; simp at h; simp [h]
  · decide +kernel

/-- Key declarations by their actual subject. Non-declarations keep
their own key. This is a choice of algebra, not an indexing scheme. -/
def subjectKey (a : Atom) : Atom :=
  match Atoms.content a with
  | .assignment subject _ => subject
  | _ => a

/-- Adding an unrelated name preserves the overload word on both map
policies. On a collision, refusal changes the joint hold decision;
replacement keeps that decision but silently loses a standing arrow. -/
theorem name_map_is_not_an_overload_index :
    let first := Command.add (PettaSourceTypeRows.declaration "h" quoteRow)
    let other := Command.add (PettaSourceTypeRows.declaration "g" numberRow)
    let second := Command.add (PettaSourceTypeRows.declaration "h" numberRow)
    let read := fun (b : Behaviour Atom) h => saturatedArrows "h" 1 (b h)
    let both := read (logMachine .front).behaviour
    let refuse := read (mapMachine subjectKey (.refuse _)).behaviour
    let replace := read (mapMachine subjectKey (.replace _)).behaviour
    let edits := [first, other, second]
    refuse [first, other] = both [first, other] ∧
      replace [first, other] = both [first, other] ∧
      both edits = [quoteRow, numberRow] ∧
      refuse edits = [quoteRow] ∧ replace edits = [numberRow] ∧
      jointlyHeld (both edits) 0 = false ∧ jointlyHeld (refuse edits) 0 = true ∧
      jointlyHeld (replace edits) 0 = false := by
  decide +kernel

end Mettapedia.Languages.MeTTa.PrimeComparisons.TransformSpaces
