module

public import Mettapedia.GSLT.Parsing.NamedKeywordScope

/-!
# Removing a keyword without changing the other terminals

An incoming grammar can replace a token table as well as extend it.
Drop the terminal payload at a requested word. Its children remain,
and a missing edge is never inserted. Terminal payloads may themselves
be ordered groups of alternatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.KeywordRevisions

open PlainBnfGraphNameTrie
open TrieLiteralSelection (prefixQuery prefixes prefixQuery_eq_buckets mem_prefixes)

variable {σ α : Type} [DecidableEq σ]

abbrev Edges (α σ : Type) := List (σ × Trie α σ)

def change (c : σ) (f : Trie α σ → Trie α σ) : Edges α σ → Edges α σ
  | [] => []
  | (x,t) :: rest => if c = x then (x, f t) :: rest else (x,t) :: change c f rest

theorem same_edges (c : σ) (f : Trie α σ → Trie α σ) (es : Edges α σ) :
    (change c f es).map Prod.fst = es.map Prod.fst := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,t⟩ := e
    by_cases h : c = x <;> simp [change, h, ih]

theorem selected (c q : σ) (f : Trie α σ → Trie α σ) (empty : f .empty = .empty)
    (es : Edges α σ) :
    childFor q (change c f es) = if q = c then f (childFor q es) else childFor q es := by
  induction es with
  | nil => simp [change, childFor, empty]
  | cons e es ih =>
    obtain ⟨x,t⟩ := e
    by_cases h : c = x
    · subst x
      by_cases k : q = c <;> simp [change, childFor, k]
    · by_cases k : q = x
      · subst q
        simp [change, childFor, h, Ne.symm h]
      · simp [change, childFor, h, k, ih]

def clear : List σ → Trie α σ → Trie α σ
  | [], .node _ es => .node none es
  | c :: rest, .node x es => .node x (change c (clear rest) es)
  | _, .empty => .empty

@[simp] theorem clear_empty (w : List σ) : clear w (.empty : Trie α σ) = .empty := by
  cases w <;> rfl

theorem lookup_clear (w q : List σ) (t : Trie α σ) :
    lookup q (clear w t) = if q = w then none else lookup q t := by
  induction w generalizing q t with
  | nil => cases t <;> cases q <;> simp [lookup, clear, valueAt, edgesOf]
  | cons c rest ih =>
    cases t with
    | empty => simp
    | node x es =>
      cases q with
      | nil => simp [clear, lookup, valueAt]
      | cons h tail =>
        simp only [clear, lookup, edgesOf, selected c h _ (clear_empty rest)]
        by_cases k : h = c <;> simp [k, ih]

theorem unaffected (w input : List σ) (t : Trie (List α) σ)
    (away : ¬ w <+: input) :
    prefixQuery (clear w t) input = prefixQuery t input := by
  rw [prefixQuery_eq_buckets, prefixQuery_eq_buckets]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q h
  have ne : q ≠ w := fun eq => away (eq ▸ (mem_prefixes _ _).mp h)
  simp [lookup_clear, ne]

/-- Supply a spelling only once even if it is mentioned by several rules. -/
abbrev Dictionary (σ : Type) := Trie (List (List σ)) σ

def addAll (t : Dictionary σ) (ws : List (List σ)) :=
  ws.foldl (fun u w => put w [w] u) t

def dropAll (t : Dictionary σ) (ws : List (List σ)) :=
  ws.foldl (fun u w => clear w u) t

theorem added (q : List σ) (ws : List (List σ)) (t : Dictionary σ) :
    lookup q (addAll t ws) = if q ∈ ws then some [q] else lookup q t := by
  induction ws generalizing t with
  | nil => simp [addAll]
  | cons w ws ih =>
    change lookup q (addAll (put w [w] t) ws) = _
    rw [ih, lookup_put]
    by_cases eq : q = w <;> simp [eq]

theorem dropped (q : List σ) (ws : List (List σ)) (t : Dictionary σ) :
    lookup q (dropAll t ws) = if q ∈ ws then none else lookup q t := by
  induction ws generalizing t with
  | nil => simp [dropAll]
  | cons w ws ih =>
    change lookup q (dropAll (clear w t) ws) = _
    rw [ih, lookup_clear]
    by_cases eq : q = w <;> simp [eq]

open NamedKeywords.Scope (missing mem_missing)

/-- Count common spellings during additions. Inspect the old table
for deletions only if that count dropped. -/
def retained (base live : List (List σ)) :=
  live.filter (fun w => decide (w ∈ base))

def removals (base live : List (List σ)) :=
  if (retained base live).length < base.length then missing live base else []

theorem removals_exact (base live : List (List σ)) (unique : live.Nodup) :
    removals base live = missing live base := by
  unfold removals
  split
  · rfl
  · rename_i h
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨old, gone⟩ := mem_missing.mp hw
    have nd : (w :: retained base live).Nodup := by
      simp only [List.nodup_cons]
      exact ⟨fun present => gone (List.mem_filter.mp present).1, unique.filter _⟩
    have sub : w :: retained base live ⊆ base := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | inBoth
      · exact old
      · exact of_decide_eq_true (List.mem_filter.mp inBoth).2
    exact h (nd.length_le_of_subset sub)

def revise (t : Dictionary σ) (base live : List (List σ)) :=
  dropAll (addAll t (missing base live)) (removals base live)

theorem exact_result (base live : List (List σ)) (unique : live.Nodup) (q : List σ) :
    lookup q (revise (addAll .empty base) base live) =
      lookup q (addAll .empty live) := by
  rw [revise, removals_exact _ _ unique, dropped, added, added, added]
  by_cases b : q ∈ base <;> by_cases l : q ∈ live <;> simp [mem_missing, b, l]

theorem queries (base live : List (List σ)) (unique : live.Nodup) (input : List σ) :
    prefixQuery (revise (addAll .empty base) base live) input =
      prefixQuery (addAll .empty live) input := by
  rw [prefixQuery_eq_buckets, prefixQuery_eq_buckets]
  simp only [exact_result _ _ unique]

/-- A terminal write can set or clear only its own spelling. -/
def write (t : Dictionary σ) (op : List σ × Bool) :=
  if op.2 then put op.1 [op.1] t else clear op.1 t

theorem untouched (q : List σ) (t : Dictionary σ) (ops : List (List σ × Bool))
    (absent : q ∉ ops.map Prod.fst) :
    lookup q (ops.foldl write t) = lookup q t := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    rw [List.foldl_cons, ih _ absent.2]
    cases h : op.2 <;> simp [write, h, lookup_put, lookup_clear, absent.1]

/-- Minimal number of terminal writes. Repeated insertions and
nonterminal path operations cannot lower this bound. -/
theorem least (base live : List (List σ)) (unique : live.Nodup)
    (ops : List (List σ × Bool))
    (correct : ∀ q, lookup q (ops.foldl write (addAll .empty base)) =
      lookup q (addAll .empty live)) :
    (missing base live).length + (removals base live).length ≤ ops.length := by
  rw [removals_exact _ _ unique, ← List.length_append]
  have nd : (missing base live ++ missing live base).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_dedup _, List.nodup_dedup _, ?_⟩
    intro w h v g eq
    subst v
    exact (mem_missing.mp h).2 (mem_missing.mp g).1
  have sub : missing base live ++ missing live base ⊆ ops.map Prod.fst := by
    intro q h
    by_contra absent
    have same := (untouched q _ ops absent).symm.trans (correct q)
    rcases List.mem_append.mp h with h | h <;>
      obtain ⟨before, after⟩ := mem_missing.mp h <;>
      simp [added, before, after] at same
  simpa only [List.length_map] using nd.length_le_of_subset sub

namespace Controls

/-- Drop the middle spelling of a chain and keep both its shorter
prefix and a longer extension. -/
theorem nested :
    let t := addAll .empty ([[1],[1,1],[1,1,1]] : List (List Nat))
    prefixQuery (clear [1,1] t) [1,1,1] = [(1,[1]), (3,[1,1,1])] ∧
    prefixQuery (clear [1,1] t) [1,1] = [(1,[1])] ∧
    prefixQuery (put [1,1] [[1,1]] (clear [1,1] t)) [1,1,1] =
      prefixQuery t [1,1,1] := by
  decide +kernel

/-- Counting without uniqueness could suppress a necessary removal.
The table of spellings cannot be replaced by a list of productions. -/
theorem multiplicity :
    let base : List (List Nat) := [[0],[1]]
    let repeated := [[0],[0]]
    removals base repeated = [] ∧
      lookup [1] (revise (addAll .empty base) base repeated) ≠
        lookup [1] (addAll .empty repeated) := by
  decide +kernel

end Controls

end Mettapedia.GSLT.Parsing.KeywordRevisions
