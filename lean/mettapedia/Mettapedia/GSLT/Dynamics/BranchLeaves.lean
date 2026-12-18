module

public import Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
public import Mathlib.Data.List.Infix

/-!
# Which choices can occur together in an isolated run?

Choice traces are newest first. An ancestor is therefore a suffix.
Every finite isolated execution gives the leaves of a full binary
branching, independently of the payloads and intervening effects.
Conversely an incomparable finite collection of names can be included
in the leaves; it need not already be a complete leaf list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.BranchLeaves

open ContextualEffectHandlers

inductive Leaves : BranchTrace → List BranchTrace → Prop where
  | stop (b) : Leaves b [b]
  | fork {b l r} : Leaves (false :: b) l → Leaves (true :: b) r → Leaves b (l ++ r)

def apart (x y : BranchTrace) := ¬ x <:+ y ∧ ¬ y <:+ x

variable {b c x y : BranchTrace} {leaves : List BranchTrace}

theorem execution {S A E : Type*} (p : Program S A E) (s : S) (root : BranchTrace) :
    Leaves root ((runWorldsAt p s root).map (·.branch)) := by
  induction p generalizing s root with
  | pure _ => exact .stop root
  | choose p q ip iq =>
    rw [runWorldsAt,List.map_append]
    exact .fork (ip s _) (iq s _)
  | read _ ih => exact ih s s root
  | write _ _ ih => exact ih _ _
  | intent _ _ ih =>
    rw [runWorldsAt,List.map_map]
    exact ih s root

theorem Leaves.root_suffix (h : Leaves b leaves) (member : x ∈ leaves) : b <:+ x := by
  induction h with
  | stop r =>
    rw [List.mem_singleton] at member
    exact ⟨[],by simp [member]⟩
  | fork _ _ il ir =>
    rcases List.mem_append.mp member with l|r
    · exact (List.suffix_cons _ _).trans (il l)
    exact (List.suffix_cons _ _).trans (ir r)

private theorem separate {w : BranchTrace}
    (l : false :: b <:+ w) (r : true :: b <:+ w) : False := by
  rcases List.suffix_or_suffix_of_suffix l r with h|h
  · cases h.eq_of_length rfl
  cases h.eq_of_length rfl

theorem Leaves.incomparable (h : Leaves b leaves) : leaves.Pairwise apart := by
  induction h with
  | stop => simp
  | fork l r il ir =>
    apply List.pairwise_append.mpr
    refine ⟨il,ir,?_⟩
    intro x hx y hy
    exact ⟨fun below => separate ((l.root_suffix hx).trans below) (r.root_suffix hy),
      fun below => separate (l.root_suffix hx) ((r.root_suffix hy).trans below)⟩

theorem Leaves.unique (h : Leaves b leaves) : leaves.Nodup :=
  h.incomparable.imp fun d eq => d.1 ⟨[],by simp [eq]⟩

private theorem fork_or_equal (hx : b <:+ x) :
    x = b ∨ false :: b <:+ x ∨ true :: b <:+ x := by
  obtain ⟨stem,rfl⟩ := hx
  rcases List.eq_nil_or_concat stem with e | ⟨xs,c,e⟩
  · simp [e]
  rw [e,List.concat_eq_append,List.append_assoc]
  cases c
  · exact .inr (.inl ⟨xs,rfl⟩)
  exact .inr (.inr ⟨xs,rfl⟩)

/-- Complete a bounded collection to a full finite choice. The leaves
    that were not requested fill the unused sibling positions. -/
theorem complete (want : BranchTrace → Prop)
    (compatible : ∀ i j, want i → want j → i <:+ j → i = j)
    (n : ℕ) (root : BranchTrace)
    (bound : ∀ i, want i → i.length ≤ root.length + n) :
    ∃ xs, Leaves root xs ∧ ∀ i, want i → root <:+ i → i ∈ xs := by
  induction n generalizing root with
  | zero =>
    exact ⟨_,.stop _, fun i wi sub =>
      List.mem_singleton.mpr (sub.eq_of_length_le (bound i wi)).symm⟩
  | succ n ih =>
    by_cases keep : want root
    · exact ⟨_,.stop _,fun i wi sub =>
        List.mem_singleton.mpr (compatible _ _ keep wi sub).symm⟩
    have step (c : Bool) (i) (wi : want i) : i.length ≤ (c :: root).length + n := by
      have := bound i wi
      simp only [List.length_cons]
      omega
    obtain ⟨l,hl,left⟩ := ih _ (step false)
    obtain ⟨r,hr,right⟩ := ih _ (step true)
    refine ⟨_,.fork hl hr,fun i wi sub => List.mem_append.mpr ?_⟩
    rcases fork_or_equal sub with eq|a|a
    · exact (keep (eq ▸ wi)).elim
    · exact .inl (left _ wi a)
    exact .inr (right _ wi a)

theorem Leaves.antichain (h : Leaves b leaves) (hx : x ∈ leaves) (hy : y ∈ leaves)
    (e : x <:+ y) : x = y := by
  let R (i j : BranchTrace) := i <:+ j → i = j
  have yes : leaves.Pairwise R := h.incomparable.imp fun a z => (a.1 z).elim
  have rev : leaves.Pairwise (flip R) := h.incomparable.imp fun a z => (a.2 z).elim
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) yes rev hx hy e

theorem two (d : apart x y) : ∃ xs, Leaves [] xs ∧ x ∈ xs ∧ y ∈ xs := by
  obtain ⟨xs,h,cover⟩ := complete (fun i => i = x ∨ i = y)
    (by rintro i j (rfl|rfl) (rfl|rfl) le <;> first | rfl | exact (d.1 le).elim | exact (d.2 le).elim)
    (x.length + y.length) [] (by rintro i (rfl|rfl) <;> simp)
  exact ⟨xs,h,cover x (.inl rfl) ⟨x,by simp⟩,cover y (.inr rfl) ⟨y,by simp⟩⟩

/-- Every shape is realized by a pure finite choice, without
    making assumptions about a handler's ability to forge paths. -/
theorem Leaves.program {S A E : Type*} (h : Leaves b leaves) (answer : BranchTrace → A) :
    ∃ p : Program S A E, ∀ s,
      runWorldsAt p s b = leaves.map (fun x => ⟨x,answer x,s,[]⟩) := by
  induction h with
  | stop r => exact ⟨.pure (answer r),fun _ => rfl⟩
  | fork _ _ il ir =>
    obtain ⟨p,hp⟩ := il
    obtain ⟨q,hq⟩ := ir
    exact ⟨.choose p q,fun s => by rw [runWorldsAt,hp,hq,List.map_append]⟩

theorem simultaneous (want : BranchTrace → Prop) (n : ℕ)
    (bound : ∀ i, want i → i.length ≤ n) :
    (∃ p : Program Bool BranchTrace ℕ, ∀ i, want i →
      i ∈ (runWorlds p false).map (·.branch)) ↔
    ∀ i j, want i → want j → i <:+ j → i = j := by
  constructor
  · rintro ⟨p,cover⟩ i j wi wj le
    exact (execution p false []).antichain (cover i wi) (cover j wj) le
  intro ok
  obtain ⟨xs,h,included⟩ := complete want ok n [] (by simpa using bound)
  obtain ⟨p,result⟩ := h.program (S := Bool) (E := ℕ) id
  refine ⟨p,?_⟩
  intro i wi
  rw [runWorlds,result]
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr
    ⟨i,included i wi ⟨i,by simp⟩,rfl⟩,rfl⟩

theorem siblings (r : BranchTrace) : apart (false :: r) (true :: r) :=
  by constructor <;> intro h <;> cases h.eq_of_length rfl

theorem not_together (h : Leaves b leaves) (hx : x ∈ leaves) (c : Bool) :
    c :: x ∉ leaves := by
  intro hy
  have e := congrArg List.length (h.antichain hx hy (List.suffix_cons c x))
  simp at e

end Mettapedia.GSLT.Dynamics.BranchLeaves
