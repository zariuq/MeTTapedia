module

public import Mettapedia.Languages.MeTTa.Relay.RetainedAnswers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualAnswerRefinement

/-!
# Resuming a request page under new contextual equations

The body of a hole is a typed reply: both its object context and its sort
depend on the requested identity. The solver may allocate private helpers
as it goes. Reading the residual through the original assignment connects
that changing frame to a suspended request at the original interface.

The two ways of learning are distinct. A packet restricts the possible
worlds; a reply can wake a blocked computation. The full multiset law
only protects already consumed replies, not the entire old cache.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ScopedFrontier

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open ContextualResidual ContextualFrameWorklist ContextualAnswerRefinement
open Handler AllResults RetainedAnswers

variable {Q A : Type} {R : Q → Type} {old more final : Known R}

/-- A change to an unread reply is harmless even when a whole-cache
inclusion test would reject the edit. -/
theorem extend_preserves (p : Program Q R A) (safe : Preserves old more p)
    (growth : Refines more final) : Preserves old final p := by
  induction p with
  | ret | fail => trivial
  | choose p q ip iq => exact ⟨ip safe.1, iq safe.2⟩
  | ask q k ih =>
    intro reply read
    obtain ⟨same, later⟩ := safe reply read
    exact ⟨growth q reply same, ih reply later⟩

theorem complete_preserves (p : Program Q R A) (safe : Preserves old more p)
    (w : ∀ q, R q) (on : Extends more w) :
    complete w (RetainedAnswers.run old p) = play (fun _ => w) p [] := by
  have full : Refines more (fun q => some (w q)) :=
    fun q r eq => congrArg some (on q r eq)
  rw [← complete_eq_play w on p]
  unfold complete
  rw [RetainedAnswers.resume p (extend_preserves p safe full),
      RetainedAnswers.resume p (full.preserves p)]

variable {S : Signature} {V W : Type} {source : V → MetaArity S} {next : W → MetaArity S}
  {past : Problem source}

abbrev Reply (source : V → MetaArity S) (next : W → MetaArity S) (q : V) :=
  Term (signature S next) (source q).1 (source q).2

/-- A page has a multiset in each world, not a set of independent
possibilities for each column. -/
def Page (solver : Result past) (known : Known (Reply source next))
    (rows : Multiset (Branch V (Reply source next) A)) (answers : Multiset A) : Prop :=
  ∃ w : Assignment source next, Recovered solver w ∧ Extends known w ∧ complete w rows = answers

variable [DecidableEq S.Srt] [∀ sort, DecidableEq (S.Op sort)]
  {before after : Known (Reply source next)}

theorem tell_and_resume (saved : Result past) (fuel : Nat) (extra : Problem source)
    (p : Program V (Reply source next) A) (safe : Preserves before after p)
    (answers : Multiset A) :
    Page (saved.resume fuel extra) after (RetainedAnswers.run before p) answers ↔
      ∃ w : Assignment source next, Models w past ∧ Models w extra ∧
        Extends after w ∧ play (fun _ => w) p [] = answers := by
  unfold Page
  apply exists_congr
  intro w
  rw [recovered_iff, models_append, and_assoc, and_congr_right_iff]
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro on
  rw [complete_preserves p safe w on]

/-- No separate satisfiability premise. An empty set of lawful worlds
does not license a by-need success, even for an immediate return. -/
theorem occurrence_iff [DecidableEq V] (saved : Result past) (fuel : Nat)
    (extra : Problem source) (p : Program V (Reply source next) A)
    (safe : Preserves before after p) (a : A) :
    (∃ answers, Page (saved.resume fuel extra) after (RetainedAnswers.run before p) answers ∧
      a ∈ answers) ↔
    let laws := {w : Assignment source next | Models w (past ++ extra)}
    Possible laws after ∧ ∃ learned, ByNeed laws p after a learned := by
  let laws := {w : Assignment source next | Models w (past ++ extra)}
  have hit (w : Assignment source next) :
      a ∈ play (fun _ => w) p [] ↔ Verdict.ok a ∈ Handler.observe (fixed w) p := by
    rw [← play_fixed w p []]
    simp
  constructor
  · rintro ⟨answers, page, occurs⟩
    obtain ⟨w, valid, told, on, rfl⟩ := (tell_and_resume saved fuel extra p safe answers).mp page
    have lawful : w ∈ laws := (models_append w past extra).mpr ⟨valid, told⟩
    have feasible : Possible laws after := ⟨w, lawful, on⟩
    exact ⟨feasible, (byNeed_iff feasible).mpr ⟨w, lawful, on, (hit w).mp occurs⟩⟩
  · rintro ⟨feasible, need⟩
    obtain ⟨w, lawful, on, occurs⟩ := (byNeed_iff feasible).mp need
    obtain ⟨valid, told⟩ := (models_append w past extra).mp lawful
    exact ⟨_, (tell_and_resume saved fuel extra p safe _).mpr ⟨w, valid, told, on, rfl⟩,
      (hit w).mpr occurs⟩

/-- Two occurrences of the same request never give two independently
chosen replies. This applies also to nonzero binder arities. -/
theorem diagonal (saved : Result past) (fuel : Nat) (extra : Problem source)
    (known : Known (Reply source next)) (q : V)
    (answers : Multiset (Reply source next q)) :
    Page (saved.resume fuel extra) known
      (RetainedAnswers.run known (.choose (.ask q .ret) (.ask q .ret))) answers ↔
    ∃ w : Assignment source next, Models w (past ++ extra) ∧ Extends known w ∧
      answers = {w q} + {w q} := by
  have idRef : Refines known known := fun _ _ h => h
  rw [tell_and_resume saved fuel extra _ (idRef.preserves _)]
  apply exists_congr
  intro w
  simp only [models_append, play, and_assoc, eq_comm (a := answers)]

end Mettapedia.Languages.MeTTa.Relay.ScopedFrontier
