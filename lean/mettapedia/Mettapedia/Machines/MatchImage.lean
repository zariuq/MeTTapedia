module

public import Mettapedia.Machines.MatchHandoff
public import Mettapedia.Machines.TIsa.Questions.Handoff

/-!
# Ordered match in a loop with two physical placements

The host snapshot supplies the original equations for answer formation.
An index, a partial row comparison and an activation policy may differ
between the two images. No premise about the final answers of any image
is needed. The ordinary fallback may use a newer snapshot if it agrees
on just the match observations along the adaptive path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

open TIsa.Questions ReadOnlyQuery

variable {Row A B Q S Z : Type}

def replies (requests : Q → Request Row A B) (q : Q) :=
  (requests q).meaning

/-- On the queried observations, a successful earlier read entails
the same reply now. Different occurrences and different numbers of
rows can still give the same projection. -/
def Preserves (before after : Q → Request Row A B) (keys : List Q) :=
  ∀ q ∈ keys,
    observe (before q).want (before q).body (before q).bindings =
      observe (after q).want (after q).body (after q).bindings

theorem same_reads (before after : Q → Request Row A B)
    (p : Program Q (Result B) Z) :
    Preserves before after ((run (replies before) p).reads.map Prod.fst) ↔
      Agrees (replies after) (run (replies before) p).reads := by
  have prior := run_agrees (replies before) p
  simp only [Preserves, Agrees, List.mem_map, replies, Request.meaning_eq] at prior ⊢
  constructor
  · intro equal event took
    exact (equal _ ⟨event, took, rfl⟩).symm.trans (prior _ took)
  · rintro equal q ⟨event, took, rfl⟩
    exact (prior _ took).trans (equal _ took).symm

variable {E D P F E' D' P' F' : Type}
  {source : S → Turn S Q (Result B) Z}
  {integer : Interface S E D Q (Result B) Z} {term : Interface S E' D' Q (Result B) Z}

/-- A completed result is exactly the fresh ordered source result.
If evaluation has not completed at the cut, its lack of an answer is
preserved as well. Cancellation is a separate outcome. -/
theorem dispatch_match
    (p : Placement integer P F) (q : Placement term P' F')
    (one : integer.Partial source) (two : term.Partial source)
    (before after : Q → Request Row A B)
    (first second : (i : Q) → Option (Plan (before i)))
    (n : ℕ) (s : S)
    (unchanged : Preserves before after
      ((run (replies before) (cut source n s)).reads.map Prod.fst)) :
    let a := p.image one (correct_service first)
    let b := q.image two (correct_service second)
    let result := Image.route a b (replies after) n s
    (result = .interrupted ↔ a.tryAt n s = .interrupted ∨
      (a.tryAt n s = .declined ∧ b.tryAt n s = .interrupted)) ∧
    (result ≠ .interrupted →
      result = .observed (run (replies after) (cut source n s)).answer) ∧
    Image.attempts a b n s ≤ 4*n ∧
    (a.tryAt n s ≠ .declined → Image.attempts a b n s ≤ 2*n) := by
  intro a b result
  have stable := (same_reads before after (cut source n s)).mp unchanged
  have outcome := Image.dispatch a b (replies after) n s stable
  exact ⟨outcome.1, outcome.2, Image.attempt_cost a b n s⟩

end Mettapedia.Machines.PreparedQuery
