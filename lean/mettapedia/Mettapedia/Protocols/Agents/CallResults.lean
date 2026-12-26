module

public import Mathlib.Data.List.SplitLengths
public import Mathlib.Data.List.Infix

/-!
# Calls, what was said beside them, and what came of each

A model answers with words and with calls. A call asks for some commands, one or several or none,
and they are carried out in order, the commands of all calls one after the other. Then each call is
shown what came of it.

Whoever keeps less than that cannot get it back. This file says what is lost, and what is enough.

* `no_reading_of_the_text`: if the words and the calls are joined into one text, nobody can tell
  afterwards which commands were called: a command that is only mentioned in the words looks like
  one that was asked for.
* `no_grouping_from_the_list`: if only the list of the results is kept, and the calls, nobody can
  tell which result belongs to which call, as soon as there are two calls and three results.
* `counts_suffice`: how many commands each call held is enough. Dealing the results out by these
  numbers gives every call exactly its own.
* `cut_short`: this remains so where the commands were stopped early, after any number of them: every
  call is then shown the first of its own results, as many as there are, and never one of another
  call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Protocols.Agents.CallResults

universe u

variable {α : Type u}

/-! ## What cannot be recovered -/

/-- An answer: the lines of its words, and the commands it called. -/
structure Answer (α : Type u) where
  words : List α
  called : List α

/-- The answer as one text. -/
def Answer.text (a : Answer α) : List α := a.words ++ a.called

/-- **From the text alone nobody can tell what was called.** -/
theorem no_reading_of_the_text [Nonempty α] (read : List α → List α) :
    ∃ a : Answer α, read a.text ≠ a.called := by
  obtain ⟨c⟩ := ‹Nonempty α›
  by_contra h
  push Not at h
  have mentioned := h ⟨[c], []⟩
  have called := h ⟨[], [c]⟩
  simp only [Answer.text, List.append_nil, List.nil_append] at mentioned called
  exact List.cons_ne_nil _ _ (called.symm.trans mentioned)

/-- **From the list of results and the number of calls nobody can tell whose each result is**, even
where every call held at least one command. -/
theorem no_grouping_from_the_list [Nonempty α] (deal : ℕ → List α → List (List α)) :
    ∃ results : List (List α), (∀ r ∈ results, r ≠ []) ∧
      deal results.length results.flatten ≠ results := by
  obtain ⟨c⟩ := ‹Nonempty α›
  by_contra h
  push Not at h
  have first := h [[c, c], [c]] (by simp)
  have second := h [[c], [c, c]] (by simp)
  simp only [List.length_cons, List.length_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.cons_append, List.nil_append] at first second
  have := first.symm.trans second
  simp at this

/-! ## What is enough -/

/-- **How many commands each call held is enough**: dealt out by these numbers, the results are again
with the calls they belong to. -/
theorem counts_suffice (results : List (List α)) :
    (results.map List.length).splitLengths results.flatten = results := by
  induction results with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- **The same holds where the commands were stopped after `n` of them**: every call is shown the
first of its own results. -/
theorem cut_short (results : List (List α)) (n : ℕ) :
    List.Forall₂ (fun shown own => shown <+: own)
      ((results.map List.length).splitLengths (results.flatten.take n)) results := by
  induction results generalizing n with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.splitLengths_cons, List.flatten_cons]
    refine List.Forall₂.cons ?_ ?_
    · rw [List.take_take, List.take_append_of_le_length (Nat.min_le_left _ _)]
      exact List.take_prefix _ _
    · have : ((r ++ rs.flatten).take n).drop r.length = rs.flatten.take (n - r.length) := by
        rw [List.drop_take, List.drop_append_of_le_length le_rfl, List.drop_length,
          List.nil_append]
      rw [this]
      exact ih _

end Mettapedia.Protocols.Agents.CallResults
