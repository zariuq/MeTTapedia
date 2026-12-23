module

public import Std

/-!
# Replay by multiplicity within a joint answer class

A question can return the same value along different solutions, and a
single solution can occur more than once. Give each reply a key (for
example, the class of its value and instantiated call under simultaneous
renaming) and a zero-based rank among earlier replies with this key.
Assign ranks before checking the result pattern or the rest of the rule.

On replay, look up only that rank in that class. On a fixed list this
recovers even observations finer than the key. After an edit it keeps a
precise prefix of each current class, in the order of the old requests.
The caller chooses which distinctions belong in the key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.RankedReplies

universe u v

variable {A : Type u} {K : Type v} [DecidableEq K]

/-- The order on a fiber is inherited from this invocation of the producer. -/
def fiber (key : A → K) (answers : List A) (k : K) : List A :=
  answers.filter fun a => decide (key a = k)

/-- A receipt consists of an observable class and a rank within it. -/
abbrev Ticket (K : Type v) := K × Nat

def bump (used : K → Nat) (k : K) : K → Nat :=
  fun l => if k = l then used l + 1 else used l

def issueFrom (key : A → K) (used : K → Nat) : List A → List (Ticket K)
  | [] => []
  | a :: xs => (key a, used (key a)) :: issueFrom key (bump used (key a)) xs

def issue (key : A → K) := issueFrom key (fun _ => 0)

def fetch (key : A → K) (now : List A) (t : Ticket K) : Option A :=
  (fiber key now t.1)[t.2]?

/-- Reclassify the source under the receiving keys before assigning
ordinals. If keys merge, each incoming request must still be counted. -/
def transfer {B : Type _} (ask : B → K) (key : A → K) (old : List B) (now : List A) : List A :=
  (issue ask old).filterMap (fetch key now)

/-- A common current menu for a batch. For live menus use `fetch` at
each cut separately. -/
def replay (key : A → K) (old now : List A) : List A :=
  (issue key old).filterMap (fetch key now)

theorem issued_length (key : A → K) (used : K → Nat) (xs : List A) :
    (issueFrom key used xs).length = xs.length := by
  induction xs generalizing used with
  | nil => rfl
  | cons a xs ih => simp [issueFrom, ih]

theorem fetch_none (key : A → K) (now : List A) (t : Ticket K) :
    fetch key now t = none ↔ (fiber key now t.1).length ≤ t.2 :=
  List.getElem?_eq_none_iff

theorem fetch_sound {key : A → K} {now : List A} {t : Ticket K} {a : A}
    (h : fetch key now t = some a) : a ∈ now ∧ key a = t.1 := by
  have hm : a ∈ fiber key now t.1 := List.mem_of_getElem? h
  simpa only [fiber, List.mem_filter, decide_eq_true_eq] using hm

theorem ticket_iff (key : A → K) (used : K → Nat) (xs : List A) (t : Ticket K) :
    t ∈ issueFrom key used xs ↔
      used t.1 ≤ t.2 ∧ t.2 < used t.1 + (fiber key xs t.1).length := by
  obtain ⟨k,i⟩ := t
  induction xs generalizing used with
  | nil => simp [issueFrom, fiber]
  | cons a xs ih =>
    rw [issueFrom, List.mem_cons, ih]
    by_cases h : key a = k
    · simp [fiber, h, bump]
      omega
    · simp [fiber, h, Ne.symm h, bump]

theorem distinct (key : A → K) (used : K → Nat) (xs : List A) :
    (issueFrom key used xs).Nodup := by
  induction xs generalizing used with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [issueFrom, List.nodup_cons, ticket_iff]
    exact ⟨by simp [bump]; omega, ih _⟩

theorem survives (key : A → K) (old now : List A) (t : Ticket K) :
    t ∈ issue key old ∧ (fetch key now t).isSome ↔
      t.2 < min (fiber key old t.1).length (fiber key now t.1).length := by
  simp [issue, ticket_iff, fetch, Nat.lt_min]

def counts (key : A → K) (xs : List A) : K → Nat :=
  fun k => (fiber key xs k).length

theorem counted_snoc (key : A → K) (xs : List A) (a : A) :
    counts key (xs ++ [a]) = bump (counts key xs) (key a) := by
  funext k
  by_cases h : key a = k <;> simp [counts, fiber, bump, h]

/-- A fixed producer gives back the actual element, even if `key`
forgets its derivation. -/
theorem fetch_suffix (key : A → K) (pre xs : List A) :
    (issueFrom key (counts key pre) xs).map (fetch key (pre ++ xs)) =
    xs.map some := by
  induction xs generalizing pre with
  | nil => rfl
  | cons a xs ih =>
    rw [issueFrom, List.map_cons, List.map_cons, ← counted_snoc]
    rw [List.cons.injEq]
    refine ⟨?_, by simpa using ih (pre ++ [a])⟩
    simp only [fetch, counts, fiber, List.filter_append]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp

theorem unchanged (key : A → K) (xs : List A) :
    (issue key xs).map (fetch key xs) = xs.map some := by
  have h : counts key [] = fun _ => 0 := by funext k; rfl
  simpa only [issue, h, List.nil_append] using fetch_suffix key [] xs

theorem unchanged_replay (key : A → K) (xs : List A) :
    replay key xs xs = xs := by
  have h := congrArg (List.filterMap id) (unchanged key xs)
  simpa [replay, List.filterMap_map, Function.comp_def] using h


theorem transfer_fiber_from {B : Type _} (ask : B → K) (key : A → K) (old : List B)
    (now : List A) (used : K → Nat) (k : K) :
    fiber key ((issueFrom ask used old).filterMap (fetch key now)) k =
      ((fiber key now k).drop (used k)).take (fiber ask old k).length := by
  induction old generalizing used with
  | nil => simp [issueFrom, fiber]
  | cons a xs ih =>
    rw [issueFrom, List.filterMap_cons]
    by_cases h : ask a = k
    · have h1 : fiber ask (a :: xs) k = a :: fiber ask xs k := by simp [fiber, h]
      rw [h, h1, List.length_cons]
      by_cases exists_here : used k < (fiber key now k).length
      · have ht : fetch key now (k,used k) = some (fiber key now k)[used k] :=
          List.getElem?_eq_getElem exists_here
        have hk := (fetch_sound ht).2
        rw [ht, List.drop_eq_getElem_cons exists_here, List.take_succ_cons]
        change fiber key (_ :: _) k = _
        rw [show ∀ l, fiber key ((fiber key now k)[used k] :: l) k =
            (fiber key now k)[used k] :: fiber key l k by
              intro l
              exact List.filter_cons_of_pos (decide_eq_true hk), ih]
        simp [bump]
      · have hn := Nat.le_of_not_gt exists_here
        have ht : fetch key now (k,used k) = none := (fetch_none _ _ _).mpr hn
        rw [ht, List.drop_eq_nil_of_le hn]
        change fiber key (List.filterMap _ _) k = _
        rw [ih]
        have hle : (fiber key now k).length ≤ bump used k k := by simp [bump]; omega
        simp [List.drop_eq_nil_of_le hle]
    · have h1 : fiber ask (a :: xs) k = fiber ask xs k := by simp [fiber, h]
      rw [h1]
      cases he : fetch key now (ask a, used (ask a)) with
      | none =>
        change fiber key (List.filterMap _ _) k = _
        rw [ih]
        simp [bump, h]
      | some b =>
        have hb : key b ≠ k := fun e => h ((fetch_sound he).2.symm.trans e)
        change fiber key (b :: _) k = _
        rw [show ∀ l, fiber key (b :: l) k = fiber key l k by intro l; simp [fiber, hb], ih]
        simp [bump, h]

/-- Every surviving answer belongs to the current invocation. Within each
class replay gives exactly a prefix, up to the number of old requests.
In particular deleting or moving other keys does not move this prefix. -/
theorem exact_prefix (key : A → K) (old now : List A) (k : K) :
    fiber key (replay key old now) k =
      (fiber key now k).take (fiber key old k).length := by
  simpa [replay, issue] using transfer_fiber_from key key old now (fun _ => 0) k

theorem multiplicity (key : A → K) (old now : List A) (k : K) :
    counts key (replay key old now) k =
      min (counts key old k) (counts key now k) := by
  unfold counts
  rw [exact_prefix, List.length_take]

theorem present {key : A → K} {old now : List A} {a : A}
    (h : a ∈ replay key old now) : a ∈ now := by
  obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp h
  exact (fetch_sound eq).1

theorem stable_among_others {key : A → K} {old₁ old₂ now₁ now₂ : List A} {k : K}
    (demand : counts key old₁ k = counts key old₂ k)
    (live : fiber key now₁ k = fiber key now₂ k) :
    fiber key (replay key old₁ now₁) k = fiber key (replay key old₂ now₂) k := by
  unfold counts at demand
  rw [exact_prefix, exact_prefix, demand, live]


theorem ticket_survival_iff {key : A → K} {as bs : List A} :
    (∀ t ∈ issue key as, (fetch key bs t).isSome) ↔
      ∀ k, counts key as k ≤ counts key bs k := by
  constructor
  · intro survive k
    apply Nat.le_of_not_gt
    intro insufficient
    let t := (k, counts key bs k)
    have h : t ∈ issue key as := by
      simp only [t, issue, ticket_iff, counts, Nat.zero_le, Nat.zero_add, true_and]
      exact insufficient
    have e : fetch key bs t = none := (fetch_none _ _ _).mpr (Nat.le_refl _)
    simpa [e] using survive t h
  · intro capacity t ht
    apply ((survives key as bs t).mpr _).2
    have h : t.2 < counts key as t.1 := by
      simpa only [issue, ticket_iff, Nat.zero_le, Nat.zero_add, true_and, counts] using ht
    exact Nat.lt_min.mpr ⟨h, Nat.lt_of_lt_of_le h (capacity _)⟩

theorem no_intermediate_loss (key : A → K) (source via target : List A) (k : K) :
    fiber key (replay key (replay key source via) target) k =
      fiber key (replay key source target) k ↔
      min (counts key source k) (counts key target k) ≤ counts key via k := by
  constructor
  · intro h
    have e : counts key (replay key (replay key source via) target) k =
        counts key (replay key source target) k := congrArg List.length h
    rw [multiplicity, multiplicity, multiplicity] at e
    omega
  · intro h
    rw [exact_prefix, exact_prefix key source target]
    change (fiber key target k).take (counts key (replay key source via) k) =
        (fiber key target k).take (counts key source k)
    rw [multiplicity]
    by_cases large : counts key source k ≤ counts key via k
    · rw [Nat.min_eq_left large]
    · have h₁ : (fiber key target k).length ≤ min (counts key source k) (counts key via k) := by
        change counts key target k ≤ _
        omega
      rw [List.take_of_length_le h₁, List.take_of_length_le (Nat.le_trans h₁ (Nat.min_le_left _ _))]


/-- Re-issuing the successful answers gives the original tickets restricted
to those with a live copy. No ordinal gets compressed past a gap. -/
theorem transfer_tickets {B : Type _} (ask : B → K) (key : A → K) (old : List B) (now : List A) :
    issue key (transfer ask key old now) =
      (issue ask old).filter (fun t => (fetch key now t).isSome) := by
  let clip (u : K → Nat) := fun k => min (u k) (counts key now k)
  have aux (used : K → Nat) (xs : List B) :
      issueFrom key (clip used) ((issueFrom ask used xs).filterMap (fetch key now)) =
      (issueFrom ask used xs).filter (fun t => (fetch key now t).isSome) := by
    induction xs generalizing used with
    | nil => rfl
    | cons a xs ih =>
      rw [issueFrom, List.filterMap_cons, List.filter_cons]
      cases he : fetch key now (ask a, used (ask a)) with
      | none =>
        have full : counts key now (ask a) ≤ used (ask a) :=
          (fetch_none _ _ _).mp he
        have skip : clip used = clip (bump used (ask a)) := by
          funext k
          by_cases h : ask a = k
          · subst k
            simp only [clip, bump, ite_true]
            omega
          · simp [clip, bump, h]
        simpa [skip] using ih (bump used (ask a))
      | some b =>
        have room : used (ask a) < counts key now (ask a) :=
          ((List.getElem?_eq_some_iff.mp he).choose)
        have eq : key b = ask a := (fetch_sound he).2
        have take : bump (clip used) (ask a) = clip (bump used (ask a)) := by
          funext k
          by_cases h : ask a = k
          · subst k
            simp only [clip, bump, ite_true]
            omega
          · simp [clip, bump, h]
        have same : clip used (ask a) = used (ask a) := Nat.min_eq_left (Nat.le_of_lt room)
        simp only [Option.isSome_some, ite_true, issueFrom, eq, take, same, ih]
  have zero : clip (fun _ => 0) = fun _ => 0 := by funext k; simp [clip]
  simpa only [zero, issue, transfer] using aux (fun _ => 0) old

theorem reissue (key : A → K) (old now : List A) :
    issue key (replay key old now) =
      (issue key old).filter (fun t => (fetch key now t).isSome) :=
  transfer_tickets key key old now

/-- Exact obstruction for a path through one intermediate menu, including
the order between different classes. It suffices to retain the source
copies that the target still has. -/
theorem route_iff (key : A → K) (source via target : List A) :
    replay key (replay key source via) target = replay key source target ↔
      ∀ k, min (counts key source k) (counts key target k) ≤ counts key via k := by
  constructor
  · intro h k
    exact (no_intermediate_loss key source via target k).mp (congrArg (fiber key · k) h)
  · intro room
    have same : (issue key source).map (fun t =>
        if (fetch key via t).isSome then fetch key target t else none) =
        (issue key source).map (fetch key target) := by
      apply List.map_congr_left
      intro t ht
      cases he : fetch key target t with
      | none => simp
      | some a =>
        have h := (survives key source target t).mp ⟨ht, by simp [he]⟩
        have live : (fetch key via t).isSome := by
          have ok : t.2 < counts key via t.1 := Nat.lt_of_lt_of_le h (room _)
          unfold counts at ok
          simp [fetch, ok]
        simp [live]
    have filtered := congrArg (List.filterMap id) same
    rw [replay, reissue, List.filterMap_filter]
    simpa [replay, List.filterMap_map, Function.comp_def] using filtered

theorem stable_route (key : A → K) (source via target : List A)
    (room : ∀ k, counts key source k ≤ counts key via k) :
    replay key (replay key source via) target = replay key source target :=
  (route_iff key source via target).mpr fun k => Nat.le_trans (Nat.min_le_left _ _) (room k)


/-- Follow the requests successively. Every menu is complete at its own
cut. Different stages can have different internal reply orders. -/
def through (key : A → K) (source : List A) (cuts : List (List A)) : List A :=
  cuts.foldl (replay key) source

theorem through_cons (key : A → K) (source now : List A) (cuts : List (List A)) :
    through key source (now :: cuts) = through key (replay key source now) cuts := rfl

theorem through_cap (key : A → K) (source : List A) (cuts : List (List A))
    (k : K) (n : Nat) :
    n ≤ counts key (through key source cuts) k ↔
      n ≤ counts key source k ∧ ∀ via ∈ cuts, n ≤ counts key via k := by
  induction cuts generalizing source with
  | nil => simp [through]
  | cons via cuts ih =>
    rw [through_cons, ih, multiplicity]
    simp [Nat.le_min, and_assoc]

/-- A direct route and a path with the same final menu carry exactly
the same replies in order iff every intermediate cut has capacity for
the copies demanded at both endpoints. -/
theorem through_iff (key : A → K) (source target : List A) (cuts : List (List A)) :
    replay key (through key source cuts) target = replay key source target ↔
      ∀ via ∈ cuts, ∀ k, min (counts key source k) (counts key target k) ≤ counts key via k := by
  constructor
  · intro h via hv k
    have e := congrArg (fun ys => counts key ys k) h
    change counts key (replay key (through key source cuts) target) k =
      counts key (replay key source target) k at e
    rw [multiplicity, multiplicity] at e
    exact ((through_cap key source cuts k _).mp
      (e ▸ Nat.min_le_left (counts key (through key source cuts) k) (counts key target k) :
        min (counts key source k) (counts key target k) ≤
          counts key (through key source cuts) k)).2 via hv
  · induction cuts generalizing source with
    | nil => exact fun _ => rfl
    | cons via cuts ih =>
      intro all
      rw [through_cons, ih, (route_iff key source via target).mpr (all via List.mem_cons_self)]
      intro m hm k
      have h := all m (List.mem_cons_of_mem _ hm) k
      rw [multiplicity]
      omega

/-- Two intermediate cuts commute as restrictions on the tickets, even
if both lose some copies. The last menu supplies the returned objects. -/
theorem cuts_commute (key : A → K) (source u v target : List A) :
    replay key (through key source [u,v]) target =
    replay key (through key source [v,u]) target := by
  change (issue key (replay key (replay key source u) v)).filterMap _ =
    (issue key (replay key (replay key source v) u)).filterMap _
  simp only [reissue, List.filter_filter, Bool.and_comm]

end Mettapedia.Machines.Cursor.RankedReplies
