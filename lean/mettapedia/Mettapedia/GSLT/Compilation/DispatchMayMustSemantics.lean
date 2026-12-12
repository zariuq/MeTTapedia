module

public import Mettapedia.GSLT.Compilation.DispatchReplyGraph
public import Mathlib.Data.Set.Functor

/-! # A compositional semantics of possibly unanswered dispatches

A successful event contains an answer. One additional event records that
some maximal execution can fail to publish, whether through deadlock or an
infinite wait. These observations form the ordinary option transformer on
the powerset monad. This interpretation uses the guest step relation
directly and applies to infinite state spaces and infinite answer sets.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchMayMustSemantics
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open DeterministicSegments (firstReply)
open FiniteServiceReplies (EveryReply)
open DispatchSourceResolution (Source Result Resolves MustResolve)
open InevitableObservation (Inevitable)
variable {A B : Type}

def events (m : OptionT SetM A) : Set (Option A) := m.run.run

def promises (m : OptionT SetM A) (p : A → Prop) : Prop :=
  none ∉ events m ∧ ∀ a, some a ∈ events m → p a

private def continueWith (k : A → OptionT SetM B) : Option A → Set (Option B)
  | none => {none}
  | some a => events (k a)

private theorem events_bind (m : OptionT SetM A) (k : A → OptionT SetM B) :
    events (m >>= k) = ⋃ v ∈ events m, continueWith k v := by
  change (⋃ v ∈ events m, _) = _
  apply Set.iUnion_congr
  intro v
  cases v <;> rfl

theorem bind_some (m : OptionT SetM A) (k : A → OptionT SetM B) (b : B) :
    some b ∈ events (m >>= k) ↔ ∃ a, some a ∈ events m ∧ some b ∈ events (k a) := by
  rw [events_bind]
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨v,h,hit⟩
    cases v with
    | none => cases hit
    | some a => exact ⟨a,h,hit⟩
  · rintro ⟨a,h,hit⟩; exact ⟨some a,h,hit⟩

theorem bind_none (m : OptionT SetM A) (k : A → OptionT SetM B) :
    none ∈ events (m >>= k) ↔ none ∈ events m ∨ ∃ a, some a ∈ events m ∧ none ∈ events (k a) := by
  rw [events_bind]
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨v,h,hit⟩
    cases v with
    | none => exact Or.inl h
    | some a => exact Or.inr ⟨a,h,hit⟩
  · rintro (h | ⟨a,h,hit⟩)
    · exact ⟨none,h,rfl⟩
    · exact ⟨some a,h,hit⟩

theorem bind_promises (m : OptionT SetM A) (k : A → OptionT SetM B) (p : B → Prop) :
    promises (m >>= k) p ↔ promises m (fun a => promises (k a) p) := by
  simp only [promises,bind_none,bind_some]
  constructor
  · rintro ⟨total,all⟩
    refine ⟨fun h => total (.inl h),fun a mem => ⟨fun h => total (.inr ⟨a,mem,h⟩),?_⟩⟩
    exact fun b h => all b ⟨a,mem,h⟩
  · rintro ⟨total,more⟩
    refine ⟨?_,fun b ⟨a,mem,h⟩ => (more a mem).2 b h⟩
    rintro (h | ⟨x,h,fail⟩)
    · exact total h
    · exact (more x h).1 fail

theorem eq_iff (m n : OptionT SetM A) :
    m = n ↔ (∀ a, some a ∈ events m ↔ some a ∈ events n) ∧ (∀ p, promises m p ↔ promises n p) := by
  classical
  constructor
  · rintro rfl; exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  · rintro ⟨may,must⟩
    change events m = events n
    apply Set.ext
    intro o
    cases o with
    | some a => exact may a
    | none =>
      have quiet : (none ∉ events m) ↔ (none ∉ events n) := by simpa [promises] using must (fun _ => True)
      exact not_iff_not.mp quiet

def service (s : Source) (read : Pattern → Option A) (x : Pattern) : OptionT SetM A :=
  OptionT.mk (Set.ofPred (fun
    | none => ¬ Inevitable (fun u v => read u = none ∧ Step s.env s.language u v) (fun u => (read u).isSome = true) x
    | some a => firstReply (Step s.env s.language) read x a) : Set (Option A))

theorem service_promises (s : Source) (read : Pattern → Option A) (x : Pattern) (p : A → Prop) :
    promises (service s read x) p ↔ EveryReply (Step s.env s.language) read x p := by
  rw [ServiceReplyGraph.every_iff]
  exact and_congr_left' Classical.not_not

def denote (s : Source) : List String → Pattern → OptionT SetM Result
  | [],w => pure (.exhausted,w)
  | arm::rest,w => do
    match ← service s s.guardReply (s.guardTerm arm w) with
    | .pending => pure (.pending arm,w)
    | .no => denote s rest w
    | .yes =>
      match ← service s s.trialReply (s.trialTerm arm w) with
      | (none,v) => denote s rest (s.mode.isolation.afterFailure w v)
      | (some a,v) => pure (.commit arm a,s.mode.afterSuccess w v)

private theorem pure_event (a : A) (o : Option A) : o ∈ events (pure a) ↔ o = some a := Iff.rfl

private theorem pure_promises (a : A) (p : A → Prop) : promises (pure a) p ↔ p a := by
  simp [promises,pure_event]

theorem possible (s : Source) (names : List String) (w : Pattern) (r : Result) :
    some r ∈ events (denote s names w) ↔ Resolves s names w r := by
  induction names generalizing w with
  | nil => simp [denote,pure_event,Resolves]
  | cons arm rest ih =>
    rw [denote,bind_some,Resolves]
    apply exists_congr
    intro v
    apply and_congr_right
    intro _
    cases v with
    | pending => simp [pure_event]
    | no => exact ih w
    | yes =>
      rw [bind_some]
      apply exists_congr
      rintro ⟨a,u⟩
      apply and_congr_right
      intro _
      cases a with
      | none => exact ih _
      | some a => simp [pure_event]

theorem universal (s : Source) (names : List String) (w : Pattern) (p : Result → Prop) :
    promises (denote s names w) p ↔ MustResolve s names w p := by
  induction names generalizing w with
  | nil => exact pure_promises _ _
  | cons arm rest ih =>
    rw [denote,bind_promises,service_promises,MustResolve]
    apply iff_of_eq
    congr 1
    funext v
    apply propext
    cases v with
    | pending => exact pure_promises _ _
    | no => exact ih w
    | yes =>
      rw [bind_promises,service_promises]
      apply iff_of_eq
      congr 1
      funext value
      obtain ⟨a,u⟩ := value
      apply propext
      cases a with
      | none => exact ih _
      | some a => exact pure_promises _ _

theorem observation_basis (s : Source) (names : List String) (w : Pattern) (p : Result → Prop) :
    MustResolve s names w p ↔ MustResolve s names w (fun _ => True) ∧ ∀ r, Resolves s names w r → p r := by
  simp only [← universal,← possible,promises,implies_true,and_true]

theorem full_abstraction (s t : Source) (ns nt : List String) (u v : Pattern) :
    denote s ns u = denote t nt v ↔ (∀ r, Resolves s ns u r ↔ Resolves t nt v r) ∧
      ∀ p, MustResolve s ns u p ↔ MustResolve t nt v p := by simp only [eq_iff,possible,universal]

/-- The source observations determine every typed continuation test. A
    continuation may branch again or fail to publish. The identity
    continuation recovers the original distinguishing tests. -/
theorem continuation_contexts_iff (s t : Source) (ns nt : List String) (u v : Pattern) :
    ((∀ r, Resolves s ns u r ↔ Resolves t nt v r) ∧ ∀ p, MustResolve s ns u p ↔ MustResolve t nt v p) ↔
      ∀ (B : Type) (k : Result → OptionT SetM B),
        (∀ b, some b ∈ events (denote s ns u >>= k) ↔ some b ∈ events (denote t nt v >>= k)) ∧
        ∀ p, promises (denote s ns u >>= k) p ↔ promises (denote t nt v >>= k) p := by
  rw [← full_abstraction]
  constructor
  · intro same B k
    rw [same]
    exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  · intro indistinguishable
    have same := (eq_iff ..).mpr (indistinguishable Result pure)
    simpa only [bind_pure] using same

def interpretSummary [DecidableEq A] (q : ServiceReplyGraph.Summary A) : OptionT SetM A :=
  OptionT.mk (Set.ofPred (fun
    | none => q.total ≠ true
    | some a => a ∈ q.replies) : Set (Option A))

/-- A completed graph analysis computes the same monadic denotation even
when a legal execution can wait forever. -/
theorem computed (s : Source) (b : DispatchRunRefinement.Budget) (names : List String) (w : Pattern)
    {q : ServiceReplyGraph.Summary Result} (ok : DispatchReplyGraph.resolve s b names w = some q) :
    interpretSummary q = denote s names w := by
  have law := DispatchReplyGraph.resolve_exact _ _ _ _ ok
  apply (eq_iff ..).mpr
  constructor
  · intro r; exact (law.possible r).trans (possible ..).symm
  · intro p
    have view : promises (interpretSummary q) p ↔ q.accepts p := by
      change (¬ (¬ (q.total = true))) ∧ _ ↔ q.total = true ∧ _
      exact and_congr_left' Classical.not_not
    exact view.trans ((law.universal p).trans (universal ..).symm)
end Mettapedia.GSLT.Compilation.DispatchMayMustSemantics
