module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentFamilies

/-!
# Order independence includes origins and permission tables
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource


namespace FamilySchedules

open Mettapedia.Languages.Lean.Spec
open Revision
open Core (Event result)
open LeanDeclarations.Revised
open IndependentFamilies (IndependentAt Sequence)
open _root_.Lean (Name)

variable {p : AxiomPolicy} {t u : Theory} {e : Event}
    {xs ys : List Event} {lib : Library} {c : ConstInfo}

/-- Observe an entire theory. Registered laws retain their origins,
including laws which are not enabled in the current revision. -/
inductive Fact
  | record (n : Name) (c : ConstInfo)
  | quotient
  | features (n : Name) (f : Features)
  | equation (o : Origin) (df : Equation)

def Holds (t : Theory) : Fact → Prop
  | .record n ci => t.env.lookup n = some ci
  | .quotient => t.env.quotInit = true
  | .features n f => t.index n = some f
  | .equation o df => t.registered o df

theorem keep (more : Grows t u) : ∀ a, Holds t a → Holds u a
  | .record .. => more.names.lookup
  | .quotient => more.names.quotInit
  | .features .. => fun h => more.features h
  | .equation .. => fun h => more.equations h

theorem determined (same : ∀ a, Holds t a ↔ Holds u a)
    (version : t.revision = u.revision) (projection : t.earlierGuard = u.earlierGuard) : t = u := by
  have eq {A : Type} {x y : Option A} (h : ∀ a, x = some a ↔ y = some a) : x = y := by
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some a => cases (h a).mpr rfl
    | some a => exact ((h a).mp rfl).symm
  have names : t.env.lookup = u.env.lookup := funext fun n => eq fun c => same (.record n c)
  have initialized : t.env.quotInit = u.env.quotInit := Bool.eq_iff_iff.mpr (same .quotient)
  have features : t.index = u.index := funext fun n => eq fun f => same (.features n f)
  have incoming : t.registered = u.registered :=
    funext fun o => funext fun df => propext (same (.equation o df))
  have env : t.env = u.env := congrArg₂ Env.mk names initialized
  cases t
  cases u
  congr

/-- An event checked at the common base contributes no new fact when
rechecked at a later cut beyond what it already contributed alone.
This includes the index used to filter recursor equations. -/
theorem restrict (more : Grows t u) (yes : Admits p t e) (now : Admits p u e) (a : Fact)
    (seen : Holds (e.commit u) a) : Holds u a ∨ Holds (e.commit t) a := by
  cases a with
  | record n c =>
    rcases now.lookup_iff.mp seen with here | old
    · rw [PublicationOrder.same_records more] at here
      exact .inr (yes.lookup_iff.mpr (.inl here))
    · exact .inl old
  | quotient =>
    rcases (IndependentFamilies.flag _ _).mp seen with here | old
    · exact .inr ((IndependentFamilies.flag _ _).mpr (.inl here))
    · exact .inl old
  | features n f =>
    cases e with
    | constant | simultaneous | quotient => exact .inl seen
    | family r =>
      change r.extend u.index n = some f at seen
      change u.index n = some f ∨ r.extend t.index n = some f
      unfold Layout.Request.extend at seen ⊢
      cases hit : r.lookup n with
      | some => rw [hit] at seen; exact .inr seen
      | none => rw [hit] at seen; exact .inl seen
  | equation o df =>
    cases e with
    | constant | simultaneous => exact .inl seen
    | quotient => exact seen.imp id Or.inr
    | family r =>
      rcases seen with old | next
      · exact .inl old
      · right
        apply Or.inr
        unfold incoming at next
        rw [DeclarationGrowth.unchanged more (family_iff.mp yes).1] at next
        exact next

theorem join (more : Grows t u) (yes : Admits p t e) (now : Admits p u e) (ok : u.Valid) (a : Fact) :
    Holds (e.commit u) a ↔ Holds u a ∨ Holds (e.commit t) a :=
  ⟨restrict more yes now a,fun h => h.elim (keep (now.step.preserves ok).1 a)
    (keep (PublicationOrder.commit more yes) a)⟩

theorem accumulated (more : Grows t u) (valid : u.Valid)
    (ready : ∀ e ∈ xs, Admits p t e) (run : Sequence p u xs) (a : Fact) :
    Holds (result u xs) a ↔ Holds u a ∨ ∃ e ∈ xs, Holds (e.commit t) a := by
  induction run with
  | empty => simp [result]
  | @next u e es now _ ih =>
    obtain ⟨advance,ok⟩ := now.step.preserves valid
    have start := ready e List.mem_cons_self
    have later := ih (more.trans advance) ok (fun e h => ready e (List.mem_cons_of_mem _ h))
    rw [show result u (e::es) = result (e.commit u) es by rw [result,List.foldl_cons,Event.next_eq]; rfl,
      later,join more start now valid,List.exists_mem_cons_iff,or_assoc]

/-- Every permutation yields exactly the same reference theory.
Receipts or lists recording the order of publication may distinguish
the schedules. -/
theorem all_orders (ok : t.Valid) (ready : IndependentAt p t xs) (perm : xs.Perm ys) :
    result t xs = result t ys := by
  have other := ready.permute perm
  have l := IndependentFamilies.serial ok ready
  have r := IndependentFamilies.serial ok other
  have left := (l.grows ok).1
  have right := (r.grows ok).1
  refine determined ?_ (left.revision.symm.trans right.revision)
    (left.projection.symm.trans right.projection)
  intro a
  rw [accumulated (.refl _) ok ready.2 l,accumulated (.refl _) ok other.2 r]
  simp only [perm.mem_iff]

end FamilySchedules
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
