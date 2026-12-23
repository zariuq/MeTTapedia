module

public import Mettapedia.Machines.Cursor.RankedReplies
import Mathlib.Data.List.Nodup

/-!
# Replay across changing observations

A receiving stage names the classes it can distinguish. A transition
may merge keys. Reassigning ranks on the stream in the new key space
before lookup avoids promising a single reply to two requests.

Two streams with the same final menu return the same records in the
same order exactly when the available counts and the relative order of
surviving tickets agree. Counts alone suffice for a fixed key along
a path. A merge after a loss can change the order even when all final
counts agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.RankedReplies

universe u v w z

variable {A : Type u} {B : Type v} {C : Type w} {K : Type z} [DecidableEq K]

theorem transfer_prefix (ask : A → K) (key : B → K) (source : List A) (target : List B)
    (k : K) :
    fiber key (transfer ask key source target) k =
      (fiber key target k).take (counts ask source k) := by
  simpa [transfer, issue, counts] using transfer_fiber_from ask key source target (fun _ => 0) k

theorem transfer_count (ask : A → K) (key : B → K) (source : List A) (target : List B)
    (k : K) :
    counts key (transfer ask key source target) k =
      min (counts ask source k) (counts key target k) := by
  rw [counts,transfer_prefix,List.length_take]
  rfl

/-- Only the surviving tickets and the current menu are needed to
reconstruct all the new rows. -/
theorem reread (ask : A → K) (key : B → K) (source : List A) (target : List B) :
    replay key (transfer ask key source target) target = transfer ask key source target := by
  rw [replay,transfer_tickets,List.filterMap_filter]
  unfold transfer
  apply congrArg (fun f => (issue ask source).filterMap f)
  funext t
  cases fetch key target t <;> rfl

def live (ask : A → K) (key : B → K) (source : List A) (target : List B) :=
  (issue ask source).filter (fun t => (fetch key target t).isSome)

theorem live_iff (ask : A → K) (key : B → K) (source : List A) (target : List B) (t : Ticket K) :
    t ∈ live ask key source target ↔
      t.2 < min (counts ask source t.1) (counts key target t.1) := by
  simp [live,issue,ticket_iff,fetch,Nat.lt_min,counts]

theorem live_nodup (ask : A → K) (key : B → K) (source : List A) (target : List B) :
    (live ask key source target).Nodup := (distinct ask _ source).filter _

theorem transfer_eq_iff_live (left : A → K) (right : C → K) (key : B → K)
    (s : List A) (t : List C) (target : List B) :
    transfer left key s target = transfer right key t target ↔
    live left key s target = live right key t target := by
  unfold live
  rw [← transfer_tickets,← transfer_tickets]
  constructor
  · exact congrArg _
  · intro h
    have same := congrArg (List.filterMap (fetch key target)) h
    exact (reread left key s target).symm.trans (same.trans (reread right key t target))

def first (t u : K) (xs : List K) := xs.find? fun k => decide (k = t ∨ k = u)

/-- Relative order of two distinct surviving tickets. -/
def SameOrder (xs ys : List K) :=
  ∀ t ∈ xs, ∀ u ∈ xs, t ≠ u → first t u xs = first t u ys

private theorem eq_of_order {xs ys : List K} (dx : xs.Nodup) (dy : ys.Nodup)
    (members : ∀ t, t ∈ xs ↔ t ∈ ys) (order : SameOrder xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => exact False.elim (List.not_mem_nil ((members b).mpr List.mem_cons_self))
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil ((members a).mp List.mem_cons_self))
    | cons b ys =>
      have same : a = b := by
        by_cases ne : a = b
        · exact ne
        have h := order a List.mem_cons_self b ((members b).mpr List.mem_cons_self) ne
        simp [first] at h
        exact h
      subst b
      obtain ⟨ax,hx⟩ := List.nodup_cons.mp dx
      obtain ⟨ay,hy⟩ := List.nodup_cons.mp dy
      congr 1
      refine ih hx hy (fun k => ?_) ?_
      · by_cases eq : k = a
        · subst k
          exact iff_of_false ax ay
        · simpa [eq] using members k
      · intro t ht u hu ne
        have a₁ : a ≠ t := fun h => ax (h.symm ▸ ht)
        have a₂ : a ≠ u := fun h => ax (h.symm ▸ hu)
        simpa [first,a₁,a₂] using order t (List.mem_cons_of_mem _ ht)
          u (List.mem_cons_of_mem _ hu) ne

theorem compare_iff (left : A → K) (right : C → K) (key : B → K)
    (s : List A) (t : List C) (target : List B) :
    transfer left key s target = transfer right key t target ↔
      (∀ k, min (counts left s k) (counts key target k) =
        min (counts right t k) (counts key target k)) ∧
      SameOrder (live left key s target) (live right key t target) := by
  constructor
  · intro same
    constructor
    · intro k
      rw [← transfer_count, ← transfer_count, same]
    · rw [(transfer_eq_iff_live _ _ _ _ _ _).mp same]
      exact fun _ _ _ _ _ => rfl
  · rintro ⟨cap,order⟩
    rw [transfer_eq_iff_live]
    exact eq_of_order (live_nodup ..) (live_nodup ..) (fun k => by rw [live_iff,live_iff,cap]) order


/-- Renaming a reply operation is immaterial when its key is computed
on the renamed reply. -/
theorem issue_map (f : A → B) (key : B → K) (xs : List A) :
    issue key (xs.map f) = issue (key ∘ f) xs := by
  unfold issue
  generalize (fun _ : K => 0) = used
  induction xs generalizing used with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons,issueFrom,Function.comp_apply,ih]

theorem counts_map (f : A → B) (key : B → K) (xs : List A) (k : K) :
    counts key (xs.map f) k = counts (key ∘ f) xs k := by
  unfold counts fiber
  rw [List.filter_map,List.length_map]
  rfl

theorem fetch_map (f : A → B) (key : B → K) (xs : List A) (t : Ticket K) :
    fetch key (xs.map f) t = (fetch (key ∘ f) xs t).map f := by
  unfold fetch fiber
  rw [List.filter_map,List.getElem?_map]
  rfl

/-- After an injective change, ticket ranks agree. Reflection on the
particular source menu and key is enough for one lookup. -/
theorem reflect_fetch {L : Type _} [DecidableEq L] (g : K → L) (key : A → K)
    (xs : List A) (t : Ticket K)
    (h : ∀ a ∈ xs, g (key a) = g t.1 → key a = t.1) :
    fetch (g ∘ key) xs (g t.1,t.2) = fetch key xs t := by
  unfold fetch
  suffices same : fiber (g ∘ key) xs (g t.1) = fiber key xs t.1 from congrArg (·[t.2]?) same
  unfold fiber
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : g (key x) = g t.1 ↔ key x = t.1 := ⟨h x List.mem_cons_self,congrArg g⟩
    rw [List.filter_cons,List.filter_cons,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    simp only [Function.comp_apply,eq]

theorem issue_change {L : Type _} [DecidableEq L] (g : K → L) (key : A → K)
    (xs : List A) (distinctKeys : ∀ a ∈ xs, ∀ b ∈ xs, g (key a) = g (key b) → key a = key b) :
    issue (g ∘ key) xs = (issue key xs).map fun t => (g t.1,t.2) := by
  have aux (used : K → Nat) (next : L → Nat)
      (agree : ∀ x ∈ xs, next (g (key x)) = used (key x)) :
      issueFrom (g ∘ key) next xs =
        (issueFrom key used xs).map fun t => (g t.1,t.2) := by
    induction xs generalizing used next with
    | nil => rfl
    | cons x xs ih =>
      have inj : ∀ a ∈ xs, ∀ b ∈ xs, g (key a) = g (key b) → key a = key b :=
        fun a ha b hb => distinctKeys a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      have fit : ∀ a ∈ xs, bump next (g (key x)) (g (key a)) = bump used (key x) (key a) := by
        intro a ha
        have eq : g (key x) = g (key a) ↔ key x = key a :=
          ⟨distinctKeys _ List.mem_cons_self _ (List.mem_cons_of_mem _ ha),congrArg g⟩
        simp [bump,eq,agree a (List.mem_cons_of_mem _ ha)]
      rw [issueFrom,issueFrom,List.map_cons]
      simp only [Function.comp_apply,agree x List.mem_cons_self,ih inj _ _ fit]
  exact aux _ _ (by intros; rfl)

/-- For a fixed sound change of classification, a failure to reflect
keys visible in the menu is detected by indistinguishable rank-zero tickets. -/
theorem issue_change_iff {L : Type _} [DecidableEq L] (g : K → L) (key : A → K)
    (xs : List A) :
    issue (g ∘ key) xs = (issue key xs).map (fun t => (g t.1,t.2)) ↔
      ∀ a ∈ xs, ∀ b ∈ xs, g (key a) = g (key b) → key a = key b := by
  refine ⟨?_,issue_change g key xs⟩
  intro law a ha b hb same
  have atZero (x : A) (hx : x ∈ xs) : (key x,0) ∈ issue key xs := by
    have mem : x ∈ fiber key xs (key x) := List.mem_filter.mpr ⟨hx,by simp⟩
    have lt := List.length_pos_of_mem mem
    simpa [issue,ticket_iff] using lt
  have dis : (issue (g ∘ key) xs).Nodup := distinct _ _ _
  rw [law] at dis
  have eq := List.inj_on_of_nodup_map dis (atZero a ha) (atZero b hb)
    (Prod.ext same rfl)
  exact congrArg Prod.fst eq

/-- The receiving order coincides with the source order when the
keys reflect both requests and matches. -/
theorem commutes {L : Type _} [DecidableEq L] (g : K → L) (ask : A → K)
    (key : B → K) (xs : List A) (ys : List B)
    (requests : ∀ a ∈ xs, ∀ b ∈ xs, g (ask a) = g (ask b) → ask a = ask b)
    (answers : ∀ a ∈ xs, ∀ b ∈ ys, g (key b) = g (ask a) → key b = ask a) :
    transfer (g ∘ ask) (g ∘ key) xs ys = transfer ask key xs ys := by
  unfold transfer
  rw [issue_change _ _ _ requests,List.filterMap_map]
  have same : ((issue ask xs).map (fun t => fetch (g ∘ key) ys (g t.1,t.2))) =
      (issue ask xs).map (fetch key ys) := by
    apply List.map_congr_left
    intro t ht
    have someKey : (fiber ask xs t.1).length > 0 := by
      have m := (ticket_iff ask (fun _ => 0) xs t).mp ht
      omega
    obtain ⟨a,ma⟩ := List.exists_mem_of_length_pos someKey
    obtain ⟨ha,e⟩ := List.mem_filter.mp ma
    have eq := of_decide_eq_true e
    exact reflect_fetch g key ys t (eq ▸ answers a ha)
  simpa [List.filterMap_map,Function.comp_def] using congrArg (List.filterMap id) same


theorem transfer_map (f : A → B) (g : C → B) (key : B → K) (xs : List A) (ys : List C) :
    replay key (xs.map f) (ys.map g) = (transfer (key ∘ f) (key ∘ g) xs ys).map g := by
  unfold replay transfer
  rw [issue_map,List.map_filterMap]
  have eq : fetch key (ys.map g) = fun t => (fetch (key ∘ g) ys t).map g :=
    funext (fetch_map g key ys)
  rw [eq]

/-! The order test is independent of the capacity test. The requested
keys numbered 0 and 2 have the same image. Only the first is lost.
There is just one receiving slot for the pair. -/
namespace Examples

def merge (n : Nat) := n % 2

def requests := [0,1,2]
def remaining := replay id requests [1,2]
def offers := [(0,"p"), (1,"q")]

theorem intermediate : remaining = [1,2] := by decide

theorem sufficient_counts (k : Nat) :
    min (counts merge remaining k) (counts Prod.fst offers k) =
      min (counts merge requests k) (counts Prod.fst offers k) := by
  by_cases zero : k = 0
  · subst k
    decide
  have ne : merge 0 ≠ k := Ne.symm zero
  rw [intermediate]
  simp [counts,fiber,requests,ne]

theorem reordered :
    transfer merge Prod.fst remaining offers = [(1,"q"), (0,"p")] ∧
    transfer merge Prod.fst requests offers = [(0,"p"), (1,"q")] := by decide

theorem ordered_observer :
    ¬ SameOrder (live merge Prod.fst remaining offers)
      (live merge Prod.fst requests offers) := by
  intro o
  have eq := (compare_iff merge merge Prod.fst remaining requests offers).mpr
    ⟨sufficient_counts,o⟩
  rw [reordered.1,reordered.2] at eq
  contradiction

theorem rank_collision :
    issue merge requests = [(0,0),(1,0),(0,1)] ∧
    (issue id requests).map (fun t => (merge t.1,t.2)) = [(0,0),(1,0),(0,0)] := by decide

end Examples

end Mettapedia.Machines.Cursor.RankedReplies
