module

public import Mettapedia.GSLT.Parsing.KeywordRevisions

/-!
# Comparing live lexical tries by input path

A spelling can return a different string. Distinct spellings may even
return the same one. Compare terminal payloads by path and skip shared
subtrees. Only one record is produced for each changed terminal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.TrieRevisions

open PlainBnfGraphNameTrie

variable {α σ : Type} [DecidableEq σ]

abbrev T (α σ : Type) := Trie α σ

def keys (t : T α σ) := (edgesOf t).map Prod.fst

def child (c : σ) (t : T α σ) := childFor c (edgesOf t)

private theorem child_mem (c : σ) (es : List (σ × T α σ))
    (h : c ∈ es.map Prod.fst) : (c, childFor c es) ∈ es := by
  induction es with
  | nil => contradiction
  | cons p es ih =>
    obtain ⟨k, t⟩ := p
    by_cases same : c = k
    · subst k
      simp [childFor]
    simp only [List.map_cons, List.mem_cons, same, false_or] at h
    exact List.mem_cons_of_mem _ (by simpa [childFor, same] using ih h)

theorem absent (c : σ) (t : T α σ) (h : c ∉ keys t) : child c t = .empty := by
  unfold keys at h
  unfold child
  generalize edgesOf t = es at *
  induction es with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨k, u⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [childFor, h.1, ih h.2]

theorem smaller [SizeOf α] (c : σ) (t : T α σ) (h : c ∈ keys t) :
    sizeOf (child c t) < sizeOf t := by
  cases t with
  | empty => contradiction
  | node v es =>
    have lt := List.sizeOf_lt_of_mem (child_mem c es h)
    simp only [Prod.mk.sizeOf_spec] at lt
    simp only [child, edgesOf, Trie.node.sizeOf_spec]
    omega

theorem short [SizeOf α] {q : List σ} {t : T α σ} (h : lookup q t ≠ none) :
    q.length < sizeOf t := by
  induction q generalizing t with
  | nil => cases t <;> simp
  | cons c rest ih =>
    change lookup rest (child c t) ≠ none at h
    have mem : c ∈ keys t := by
      by_contra miss
      simp [absent c t miss] at h
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (ih h)) (smaller c t mem)

variable [DecidableEq α]

/-- A positive answer of the sharing test is evidence for skipping
both subtrees. Returning false on two equal copies only costs work. -/
structure Sharing (α σ : Type) where
  hit : T α σ → T α σ → Bool
  sound : ∀ a b, hit a b = true → a = b

def branches (a b : T α σ) := (keys a ++ keys b).dedup

def changed (s : Sharing α σ) : Nat → T α σ → T α σ → List (List σ)
  | 0, _, _ => []
  | n+1, a, b =>
    if s.hit a b then [] else
    (if valueAt a = valueAt b then [] else [[]]) ++
      (branches a b).flatMap fun c =>
        (changed s n (child c a) (child c b)).map (c :: ·)

variable (s : Sharing α σ)

theorem member (a b : T α σ) (q : List σ) (n : Nat) :
    q ∈ changed s n a b ↔ q.length < n ∧ lookup q a ≠ lookup q b := by
  induction n generalizing a b q with
  | zero => simp [changed]
  | succ n ih =>
    by_cases share : s.hit a b = true
    · have eq := s.sound _ _ share
      subst b
      simp [changed, share]
    rw [changed, ite_eq_right share]
    cases q with
    | nil =>
      by_cases eq : valueAt a = valueAt b <;>
        simp [eq, lookup, List.mem_flatMap]
    | cons c rest =>
      have no : c :: rest ∉ (if valueAt a = valueAt b then [] else [[]]) := by
        split <;> simp
      simp only [List.mem_append, no, false_or, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ_lt_succ_iff]
      constructor
      · rintro ⟨_, _, _, h, rfl, rfl⟩
        exact (ih _ _ _).mp h
      · rintro ⟨lt, diff⟩
        change lookup rest (child c a) ≠ lookup rest (child c b) at diff
        have present : c ∈ branches a b := by
          by_contra miss
          simp [branches] at miss
          exact diff (by rw [absent c a miss.1, absent c b miss.2])
        exact ⟨c, present, rest, (ih _ _ _).mpr ⟨lt, diff⟩, rfl, rfl⟩

theorem distinct (a b : T α σ) (n : Nat) : (changed s n a b).Nodup := by
  induction n generalizing a b with
  | zero => simp [changed]
  | succ n ih =>
    rw [changed]
    split
    · exact List.nodup_nil
    refine List.nodup_append.mpr ⟨by split <;> simp, List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
    · exact fun _ _ => (ih _ _).map (fun _ _ h => (List.cons.inj h).2)
    · apply (List.nodup_dedup (keys a ++ keys b)).imp
      intro c d ne q h k
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, _, eq⟩ := List.mem_map.mp k
      exact ne (List.cons.inj eq).1.symm
    · intro q h r k eq
      subst r
      split at h <;> simp_all only [List.mem_nil_iff, List.mem_singleton, List.mem_flatMap,
        List.mem_map, List.cons_ne_nil, and_false, exists_false]

theorem mem_delta [SizeOf α] (a b : T α σ) (q : List σ) :
    q ∈ changed s (max (sizeOf a) (sizeOf b)) a b ↔ lookup q a ≠ lookup q b := by
  rw [member]
  refine and_iff_right_of_imp ?_
  intro ne
  by_cases h : lookup q a = none
  · exact lt_of_lt_of_le (short (ne.symm.trans_eq h)) (le_max_right _ _)
  · exact lt_of_lt_of_le (short h) (le_max_left _ _)

/-- Replace a terminal with the requested payload. The empty branch
also removes keys whose path remains in use by longer tokens. -/
def applyAt (desired : T α σ) (t : T α σ) (q : List σ) : T α σ :=
  match lookup q desired with
  | none => KeywordRevisions.clear q t
  | some value => put q value t

omit [DecidableEq α] in
theorem then_lookup (desired t : T α σ) (q : List σ) (patch : List (List σ)) :
    lookup q (patch.foldl (applyAt desired) t) =
      if q ∈ patch then lookup q desired else lookup q t := by
  induction patch generalizing t with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    cases h : lookup p desired <;> by_cases eq : q = p <;>
      simp [applyAt, h, KeywordRevisions.lookup_clear, lookup_put, eq]

theorem exact_result [SizeOf α] (a b : T α σ) (q : List σ) :
    lookup q ((changed s (max (sizeOf a) (sizeOf b)) a b).foldl (applyAt b) a) =
      lookup q b := by
  rw [then_lookup]
  split
  · rfl
  · rename_i h
    exact not_not.mp (mt (mem_delta s a b q).mpr h)

theorem fewest [SizeOf α] (a b : T α σ) (patch : List (List σ))
    (ok : ∀ q, lookup q (patch.foldl (applyAt b) a) = lookup q b) :
    (changed s (max (sizeOf a) (sizeOf b)) a b).length ≤ patch.length := by
  refine (distinct s _ _ _).length_le_of_subset ?_
  intro q h
  by_contra miss
  exact (mem_delta s _ _ _ |>.mp h) (by simpa [then_lookup, miss] using ok q)

/-- Same prefix stream, including aliases with repeated values. -/
theorem prefix_stream {β : Type} [DecidableEq β] (test : Sharing (List β) σ)
    (a b : T (List β) σ) (input : List σ) :
    TrieLiteralSelection.prefixQuery
        ((changed test (max (sizeOf a) (sizeOf b)) a b).foldl (applyAt b) a) input =
      TrieLiteralSelection.prefixQuery b input := by
  rw [TrieLiteralSelection.prefixQuery_eq_buckets, TrieLiteralSelection.prefixQuery_eq_buckets]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q _
  rw [exact_result test a b q]

namespace Controls

/-- A conservative sharing test for the examples. Nonempty subtrees
are compared by their contents. -/
def leaves : Sharing Nat Nat where
  hit
    | .empty, .empty => true
    | .node x [], .node y [] => decide (x = y)
    | _, _ => false
  sound := by
    intro a b h
    cases a with
    | empty => cases b <;> first | rfl | contradiction
    | node x es =>
      cases b with
      | empty => cases es <;> contradiction
      | node y fs =>
        cases es <;> cases fs <;> first | contradiction | simp_all

def base : T Nat Nat := put [1] 8 (put [2] 9 (put [1,1] 7 .empty))
def aliasB : T Nat Nat := put [2] 8 base

theorem alias_needs_one_write :
    changed leaves 4 base aliasB = [[2]] ∧
    lookup [1] aliasB = lookup [2] aliasB ∧
    lookup [1,1] aliasB = some 7 := by
  decide +kernel

/-- The same multiset of terminal payloads can denote different tokens. -/
theorem permutation_is_visible :
    let a := put [1] 8 (put [2] 9 (.empty : T Nat Nat))
    let b := put [1] 9 (put [2] 8 (.empty : T Nat Nat))
    (changed leaves 3 a b).length = 2 ∧ lookup [1] a ≠ lookup [1] b := by
  decide +kernel

end Controls

end Mettapedia.GSLT.Parsing.TrieRevisions
