module

public import Mettapedia.Languages.MeTTa.Relay.ClauseTransport

/-! # Partial transport of a checked derivation

A revision supplies a partial occurrence map, not a row equality search.
A missing port invalidates its descendants, but unrelated steps are
transported even when their absolute addresses change. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ClauseArticle.Revision

open Mettapedia.Logic.LP ClauseModels Addressed

abbrev Link := ℕ → Option ℕ

def Agrees {α : Type*} (xs ys : List α) (f : Link) : Prop :=
  ∀ i j, f i = some j → ∃ x, xs[i]? = some x ∧ ys[j]? = some x

def put (f : Link) (i : ℕ) (j : Option ℕ) : Link := fun k => if k = i then j else f k

variable {α : Type*} {xs ys : List α} {f : Link}

theorem Agrees.skip (ok : Agrees xs ys f) (x : α) :
    Agrees (xs ++ [x]) ys (put f xs.length none) := by
  intro i j h
  simp only [put] at h
  split at h
  · contradiction
  obtain ⟨z,l,r⟩ := ok i j h
  exact ⟨z, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp l).choose).trans l, r⟩

theorem Agrees.keep (ok : Agrees xs ys f) (x : α) :
    Agrees (xs ++ [x]) (ys ++ [x]) (put f xs.length (some ys.length)) := by
  intro i j h
  simp only [put] at h
  split at h
  · next hi => subst i; cases h; exact ⟨x, by simp, by simp⟩
  obtain ⟨z,l,r⟩ := ok i j h
  exact ⟨z, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp l).choose).trans l,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp r).choose).trans r⟩

def ready (f : Link) (c : Instruction) := (ports c).all fun i => (f i).isSome
def reroute (f : Link) (c : Instruction) := move (fun i => (f i).getD 0) c

def carry (old fresh : ℕ) (f : Link) : List Instruction → List Instruction
  | [] => []
  | c :: tail =>
    if ready f c then
      reroute f c :: carry (old+1) (fresh+1) (put f old (some fresh)) tail
    else carry (old+1) fresh (put f old none) tail

variable {d : Alphabet}

/-- The address plan is executable without evaluating any clauses. When
applied to a checked article it always describes a replayable derivation
over the new roots. No permission is inferred from coincident spelling. -/
theorem carry_replays {before after out : Problem (sig d)} {cs : List Instruction}
    (ok : Agrees before after f) (valid : replayRows d before cs = some out) :
    ∃ ys, replayRows d after (carry before.length after.length f cs) = some ys ∧
      ys ⊆ out := by
  induction cs generalizing f before after out with
  | nil => exact ⟨[], rfl, List.nil_subset _⟩
  | cons c cs ih =>
    cases h₁ : replayNode d before c with
    | none => simp [replayRows,h₁] at valid
    | some row =>
      cases h₂ : replayRows d (before ++ [row]) cs with
      | none => simp [replayRows,h₁,h₂] at valid
      | some rest =>
        simp [replayRows,h₁,h₂] at valid
        subst out
        rw [carry]
        split
        · next h =>
          have same : replayNode d after (reroute f c) = some row := by
            refine (replayNode_move before after _ c ?_).trans h₁
            intro i hi
            have avail := List.all_eq_true.mp h i hi
            cases e : f i with
            | none => simp [e] at avail
            | some j =>
              obtain ⟨z,l,r⟩ := ok i j e
              simp [l,r]
          obtain ⟨ys,hy,sub⟩ := ih (ok.keep row) h₂
          simp only [List.length_append, List.length_singleton] at hy
          exact ⟨row :: ys, by simp [replayRows, same, hy], List.cons_subset_cons _ sub⟩
        · obtain ⟨ys,hy,sub⟩ := ih (ok.skip row) h₂
          simp only [List.length_append, List.length_singleton] at hy
          exact ⟨ys, hy, List.subset_cons_of_subset _ sub⟩

theorem carry_sound {before after out : Problem (sig d)} {cs : List Instruction}
    {M : Type*} [(FirstOrderBridge.language (sig d)).Structure M]
    (ok : Agrees before after f) (valid : replayRows d before cs = some out)
    (model : Models after M) :
    ∃ ys, replayRows d after (carry before.length after.length f cs) = some ys ∧
        Models (after ++ ys) M := by
  obtain ⟨ys,replay,_⟩ := carry_replays ok valid
  exact ⟨ys, replay, replayRows_sound replay model⟩

#print axioms carry_replays
#print axioms carry_sound

end Mettapedia.Languages.MeTTa.Relay.ClauseArticle.Revision
