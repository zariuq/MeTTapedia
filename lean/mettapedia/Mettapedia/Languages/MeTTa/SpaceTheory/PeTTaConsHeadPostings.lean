module

public import Mettapedia.Languages.MeTTa.PeTTa.BetaInlining
public import Mettapedia.Util.StableCandidatePostings

/-!
# A constructor key for a PeTTa cons head

A stored cons pattern can demand a literal first element while leaving the
sequence length open. Its key is safe to use before matching the suffix.
The indexed stream still runs the original matcher in occurrence order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaConsHeadPostings

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (matchValue Literal)
open Mettapedia.Util.StableCandidatePostings

def requiredFirst : Atom → Option String
  | .expression [.symbol "cons", .symbol key, _] => some key
  | _ => none

def reachedFirst : Atom → Option String
  | .expression (.symbol key :: _) => some key
  | _ => none

theorem cons_match_first (binds : Subst) (key : String) (tail value : Atom) {out : Subst}
    (matched : matchValue binds (.expression [.symbol "cons", .symbol key, tail]) value =
      some out) :
    reachedFirst value = some key := by
  by_cases seq : ∃ first rest, value = .expression (first :: rest)
  · obtain ⟨first, rest, rfl⟩ := seq
    rw [BetaInlining.matchValue_cons_cons] at matched
    obtain ⟨bound, firstMatch, _⟩ := Option.bind_eq_some_iff.mp matched
    rw [SpaceSemantics.matchValue_literal (Literal.symbol key)] at firstMatch
    split at firstMatch
    · rename_i same
      subst first
      rfl
    · cases firstMatch
  · rw [BetaInlining.matchValue_cons_other binds _ _ value (by simpa using seq)] at matched
    cases matched

theorem matching_first {pattern value : Atom} {binds out : Subst} {key : String}
    (read : requiredFirst pattern = some key)
    (matched : matchValue binds pattern value = some out) : reachedFirst value = some key := by
  unfold requiredFirst at read
  split at read
  · cases read
    exact cons_match_first binds _ _ _ matched
  · cases read

def hit (binds : Subst) (value : Atom) (occurrence : Nat × Atom) :
    Option (Nat × Subst) :=
  (matchValue binds occurrence.2 value).map (occurrence.1, ·)

/-- Every key collision is settled by matching. In particular, even equal
matching payloads keep all their distinct occurrence identities. -/
theorem indexed_matches {n : Nat} (encode : String → Fin n) (binds : Subst)
    (occurrences : List (Nat × Atom))
    (ordered : occurrences.Pairwise (fun left right => left.1 < right.1)) (value : Atom) :
    (probe Prod.fst (prepare (fun occurrence => (requiredFirst occurrence.2).map encode)
      occurrences) ((reachedFirst value).map encode)).filterMap (hit binds value) =
      occurrences.filterMap (hit binds value) := by
  rw [probe_exact _ _ _ ordered]
  clear ordered
  induction occurrences with
  | nil => rfl
  | cons occurrence rest ih =>
    cases matched : matchValue binds occurrence.2 value with
    | none =>
      cases kept : keep ((requiredFirst occurrence.2).map encode)
          ((reachedFirst value).map encode) <;> simp [hit, matched, kept, ih]
    | some binds' =>
      have kept : keep ((requiredFirst occurrence.2).map encode)
          ((reachedFirst value).map encode) = true := by
        cases key : requiredFirst occurrence.2 with
        | none => cases reachedFirst value <;> simp [keep]
        | some symbol => simp [keep, matching_first key matched]
      simp [hit, matched, kept, ih]

private def cons (tag : String) (tail : Atom) : Atom :=
  .expression [.symbol "cons", .symbol tag, tail]

example : reachedFirst (.expression [.symbol "K", .symbol "A", .symbol "B"]) = some "K" := rfl

example : matchValue [] (cons "K" (.var "xs"))
    (.expression [.symbol "Other", .symbol "A"]) = none := by
  rw [cons, BetaInlining.matchValue_cons_cons,
    SpaceSemantics.matchValue_literal (Literal.symbol "K")]
  simp

example : (probe Prod.fst (prepare (fun occ : Nat × Atom =>
    (requiredFirst occ.2).map (fun h => if h = "K" then (0 : Fin 2) else 1))
    [(1, cons "K" (.var "xs")), (2, .var "p"), (3, cons "K" (.var "xs")),
     (4, cons "Other" (.var "xs"))]) (some (0 : Fin 2))).map Prod.fst = [1, 2, 3] := by
  rw [probe_exact _ _ _ (by decide)]
  rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaConsHeadPostings
