module

public import Mettapedia.OSLF.Syntax.RhoScopedComputedSteps
public import Mettapedia.OSLF.Syntax.RhoScopedPayloadObservations
public import Mettapedia.GSLT.Logic.HigherOrderModalEvaluation

/-!
# Joint payload answers computed at every scope of the rho source

A communication reply contains the sent process, the continuation under
its name binder, and the result in the surrounding parallel context.
The policy selects which source rules and which atoms are observable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open RhoScopedPayloadObservations
open Mettapedia.GSLT.HigherOrderBisimulation
open Mettapedia.GSLT.HigherOrderModal

def messageReply (x extra : Process Γ) (channel : Name Γ)
    (p : Process Γ) (c : Process (Srt.nm :: Γ)) :
    Reply Process (message extra channel) :=
  reply (X := Process) (message extra channel) (fun
    | false => p
    | true => c) (result x (.communication channel p c))

def reflectionReply (x extra p : Process Γ) : Reply Process (reflectionAt extra) :=
  reply (X := Process) (reflectionAt extra) (fun _ => p) (result x (.reflection p))

def answer : {Γ Δ : Ctx sig} → (k : Shape Γ Δ) → Process Γ → Reading Γ →
    Option (Reply (V := vocabulary) (i := Γ) (j := Δ) Process k)
  | _, _, .communication extra channel, x, .communication n p c =>
      if equationClassTest n channel then some (messageReply x extra channel p c) else none
  | _, _, .reflection extra, x, .reflection p => some (reflectionReply x extra p)
  | _, _, _, _, _ => none

def channel : {Γ Δ : Ctx sig} → Shape Γ Δ → Option (Name Γ)
  | _, _, .communication _ n => some n
  | _, _, .reflection _ => none

def reportChannel (p : Report vocabulary Process Γ) : Option (Name Γ) :=
  channel p.2.1.skeleton

theorem message_record (x extra : Process Γ) (n : Name Γ)
    (p : Process Γ) (c : Process (Srt.nm :: Γ))
    (least : required x (.communication n p c) = extra) :
    record (message extra n) (messageReply x extra n p c) =
      report x (.communication n p c) := by
  rw [report, ← required_eq, least, ← result_eq]
  rfl

theorem reflection_record (x extra p : Process Γ)
    (least : required x (.reflection p) = extra) :
    record (reflectionAt extra) (reflectionReply x extra p) = report x (.reflection p) := by
  rw [report, ← required_eq, least, ← result_eq]
  rfl

theorem answer_iff (k : vocabulary.Skeleton Γ Δ) (x : Process Γ) (r : Reading Γ)
    (least : required x r = partner k) (a : Reply Process k) :
    answer k x r = some a ↔ report x r = record k a := by
  change Shape Γ Δ at k
  cases k with
  | communication extra n =>
    cases r with
    | communication m p c =>
      by_cases eq : m = n
      · subst m
        rw [← message_record x extra n p c least]
        exact ((show answer (Shape.communication extra n) x (.communication n p c) =
            some a ↔ messageReply x extra n p c = a by
          simp only [answer, equationClassTest_true_iff, ↓reduceIte, Option.some.injEq])).trans
            (record_injective _).eq_iff.symm
      · have bad : answer (Shape.communication extra n) x (.communication m p c) = none := by
          simp [answer, equationClassTest_true_iff, eq]
        rw [bad]
        exact iff_of_false (by intro h; cases h)
          (fun h => eq (Option.some.inj (congrArg reportChannel h)))
    | reflection p =>
      exact iff_of_false (by simp [answer]) (fun h => by
        have impossible : (none : Option (Name Γ)) = some n := congrArg reportChannel h
        cases impossible)
  | reflection extra =>
    cases r with
    | communication m p c =>
      exact iff_of_false (by simp [answer]) (fun h => by
        have impossible : some m = none := congrArg reportChannel h
        cases impossible)
    | reflection p =>
      rw [← reflection_record x extra p least]
      exact Option.some.injEq _ _ |>.to_iff |>.trans (record_injective _).eq_iff.symm

variable (permit : SourceRule → Bool)

def replies (k : vocabulary.Skeleton Γ Δ) (x : Process Γ) : List (Reply Process k) :=
  (enabled permit x (partner k)).filterMap (answer k x)

theorem replies_iff (policy : Observations)
    (k : vocabulary.Skeleton Γ Δ) (x : Process Γ) (a : Reply Process k) :
    a ∈ replies permit k x ↔ responds (system (allows permit) policy) k x a := by
  refine Iff.trans ?_ (report_iff (allows permit) x (record k a)).symm
  rw [replies, List.mem_filterMap]
  apply exists_congr
  intro r
  change (_ ∧ _) ↔ r ∈ RhoScopedFiniteSuccessors.enabledReadings _ x (partner k) ∧ _
  rw [← enabled_iff]
  exact and_congr_right fun h => answer_iff _ _ _ ((enabled_exact _ _ _ _).mp h).2 _

/-- Only atoms need a supplied decision procedure. The modalities and
dependent reply fields are generated from the source rules. -/
def reader (policy : Observations)
    (test : ∀ {Γ}, policy.Atom Γ → Process Γ → Bool) :
    Reader vocabulary Process policy.Atom where
  atom := test
  list := replies permit

theorem correct (policy : Observations)
    {test : ∀ {Γ}, policy.Atom Γ → Process Γ → Bool}
    (atoms : ∀ {Γ} (z : policy.Atom Γ) x, test z x = true ↔ policy.sees z x) :
    Correct (system (allows permit) policy) (reader permit policy test) where
  atomic := atoms
  listed := replies_iff permit policy

theorem evaluate (policy : Observations)
    {test : ∀ {Γ}, policy.Atom Γ → Process Γ → Bool}
    (atoms : ∀ {Γ} (z : policy.Atom Γ) x, test z x = true ↔ policy.sees z x)
    (f : Formula vocabulary policy.Atom Γ) (x : Process Γ) :
    (reader permit policy test).eval f x = true ↔
      Holds (system (allows permit) policy) f x :=
  (correct permit policy atoms).eval_iff f x

end Mettapedia.OSLF.Binding.RhoScopedSearch

