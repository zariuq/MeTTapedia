module

public import Mettapedia.GSLT.Causality.CollectedRequests
public import Mettapedia.Languages.MeTTa.Relay.RequestFrontier
public import Mettapedia.GSLT.Dynamics.FiniteLearning
public import Mathlib.Data.Multiset.Bind

/-!
# Collected Relay programs

Each selected occurrence runs its own body against a fixed reply world.
A recipient sees its label and entire frontier, including reads on failures,
waiting continuations and the two children of a choice. Only publication
order is forgotten. The store can change between collection and delivery.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestFrontier

open Handler AllResults RetainedAnswers Mettapedia.GSLT.Causality.ResourceInteraction

variable {Q A X K : Type} {R : Q → Type}

theorem Runs.unique {w : Known R} {p : Program Q R A} {r : Reads R} {f g : Tree Q R A}
    (h : Runs w r p f) (j : Runs w r p g) : f = g := by
  induction h generalizing g with
  | done => cases j; rfl
  | failed => cases j; rfl
  | fork _ _ l h =>
    cases j with
    | fork a b => rw [l a,h b]
  | stop e =>
    cases j with
    | stop => rfl
    | reply e' _ => simp [e] at e'
  | reply e _ ih =>
    cases j with
    | stop e' => simp [e] at e'
    | reply e' j =>
      obtain rfl := Option.some.inj (e.symm.trans e')
      exact ih j

namespace Column

variable (w : Known R) (label : X → K) (body : X → Program Q R A)

noncomputable def reading (x : X) : K × Tree Q R A :=
  (label x, Classical.choose (realizes w [] (body x)))

def row : Request X → X
  | .look x | .spend x => x

def posts (q : Request X) (v : K × Tree Q R A) : Prop :=
  label (row q) = v.1 ∧ Runs w [] (body (row q)) v.2

theorem posts_iff (q : Request X) (v : K × Tree Q R A) :
    posts w label body q v ↔ reading w label body (row q) = v := by
  have h := Classical.choose_spec (realizes w [] (body (row q)))
  constructor
  · rintro ⟨eq,j⟩
    exact Prod.ext eq (h.unique j)
  · rintro rfl
    exact ⟨rfl,h⟩

theorem reading_visible (x : X) :
    visible (reading w label body x).2 = run w (body x) :=
  (Classical.choose_spec (realizes w [] (body x))).visible_eq

variable {pending s t : Multiset X} {out : Multiset (K × Tree Q R A)}

private theorem result (mode : X → Request X) (h : ∀ x, row (mode x) = x) :
    Multiset.Rel (posts w label body) (pending.map mode) out ↔
    pending.map (reading w label body) = out := by
  rw [Multiset.rel_map_left, ← Multiset.rel_eq, Multiset.rel_map_left]
  have e : (fun x v => posts w label body (mode x) v) =
      fun x v => reading w label body x = v := by
    funext x v
    exact propext (by rw [posts_iff,h])
  rw [e]

/-- Every captured occurrence publishes exactly one frontier. Repeated
reads can use a single remaining live copy. -/
theorem read_all_iff :
    (∀ qs : List (Request X), ↑qs = pending.map Request.look →
      Request.Deliver (posts w label body) qs s out t) ↔
    pending.map (reading w label body) = out ∧ s = t ∧ pending ⊆ t := by
  have e := Request.every_order_iff (body := posts w label body) (s := s) (ys := out)
    (t := t) pending 0
  simpa only [Request.batch,Multiset.map_zero,add_zero,zero_add,
    result w label body Request.look (fun _ => rfl)] using e

/-- A consuming run requires all the copies. Its residual store
retains every occurrence outside the selected bag. -/
theorem take_all_iff :
    (∀ qs : List (Request X), ↑qs = pending.map Request.spend →
      Request.Deliver (posts w label body) qs s out t) ↔
    pending.map (reading w label body) = out ∧ s = pending + t := by
  have e := Request.every_order_iff (body := posts w label body) (s := s) (ys := out)
    (t := t) 0 pending
  simpa [Request.batch, result w label body Request.spend (fun _ => rfl)] using e

/-- Removing one of two equal copies leaves both frozen reads possible,
but prevents the second consumption. This also separates the old read
from a new collection, which would contain just one item. -/
theorem one_survivor (x : X) :
    let two : Multiset X := {x,x}
    let saved := two.map (reading w label body)
    (∀ qs : List (Request X), ↑qs = two.map Request.look →
      Request.Deliver (posts w label body) qs {x} saved {x}) ∧
    ¬ (∃ (t : Multiset X) (qs : List (Request X)), ↑qs = two.map Request.spend ∧
      Request.Deliver (posts w label body) qs {x} saved t) ∧
    saved ≠ ({x} : Multiset X).map (reading w label body) := by
  intro two saved
  refine ⟨(read_all_iff w label body).mpr ⟨rfl,rfl,?_⟩,?_,?_⟩
  · intro y hy
    simpa [two] using hy
  · rintro ⟨t,qs,order,h⟩
    have eq : (↑qs : Multiset _) = Request.batch 0 two := by simpa [Request.batch] using order
    have step := (Request.some_order_iff (body := posts w label body)
      (s := {x}) (ys := saved) (t := t) 0 two).mp ⟨qs,eq,h⟩
    have e := congrArg Multiset.card step.2.1
    simp [two] at e
  · intro h
    have e := congrArg Multiset.card h
    simp [saved,two] at e

section Joined

variable {L B : Type} [DecidableEq K]

/-- Every pair of occurrences with a common key, retaining both source rows. -/
def joined (xs : Multiset (K × L)) (ys : Multiset (K × B)) :=
  (xs ×ˢ ys).filter fun z => z.1.1 = z.2.1

theorem mem_joined {xs : Multiset (K × L)} {ys : Multiset (K × B)}
    {u : K × L} {v : K × B} :
    (u, v) ∈ joined xs ys ↔ u ∈ xs ∧ v ∈ ys ∧ u.1 = v.1 := by
  simp [joined, and_assoc]

/-- A read may use the same occurrence twice in a self-join. -/
theorem count_joined [DecidableEq L] [DecidableEq B]
    (xs : Multiset (K × L)) (ys : Multiset (K × B)) (k : K) (l : L) (b : B) :
    (joined xs ys).count ((k, l), (k, b)) = xs.count (k, l) * ys.count (k, b) := by
  unfold joined
  rw [Multiset.count_filter_of_pos (a := ((k, l), (k, b)))
    (p := fun z : (K × L) × (K × B) => z.1.1 = z.2.1) rfl]
  induction xs using Multiset.induction with
  | empty => simp
  | cons x xs ih =>
    rw [Multiset.cons_product, Multiset.count_add, ih, Multiset.count_cons]
    by_cases h : x = (k, l)
    · subst x
      rw [Multiset.count_map_eq_count' (Prod.mk (k, l)) ys (fun _ _ e => congrArg Prod.snd e)]
      simp [Nat.add_mul, Nat.add_comm]
    · simp [h, Ne.symm h]

variable (f : (K × L) × (K × B) → Program Q R A)
  (xs xs' : Multiset (K × L)) (ys ys' : Multiset (K × B))

/-- In a fixed reply world, publishing the saved bag in every order
requires only the rows that actually participated. A live occurrence
can license several posts, even when other equal copies disappeared. -/
theorem joined_reads_iff :
    (∀ qs : List (Request ((K × L) × (K × B))), ↑qs = (joined xs ys).map Request.look →
      Request.Deliver (posts w (fun z => z.1.1) f) qs (joined xs' ys') out (joined xs' ys')) ↔
    (joined xs ys).map (reading w (fun z => z.1.1) f) = out ∧
      ∀ k l b, (k, l) ∈ xs → (k, b) ∈ ys → (k, l) ∈ xs' ∧ (k, b) ∈ ys' := by
  simp only [read_all_iff, eq_self, true_and]
  apply and_congr_right
  intro _
  constructor
  · intro survive k l b left right
    have h := mem_joined.mp (survive (mem_joined.mpr ⟨left, right, rfl⟩))
    exact ⟨h.1, h.2.1⟩
  · rintro keep ⟨⟨k, l⟩, j, b⟩ h
    obtain ⟨left, right, eq⟩ := mem_joined.mp h
    change k = j at eq
    subst j
    obtain ⟨left', right'⟩ := keep k l b left right
    exact mem_joined.mpr ⟨left', right', rfl⟩

/-- Insertion preserves the pending jobs. Running the query again
gives the old bag exactly when the inserted row has no partner.
Even an extra copy with an identical result is observable. -/
theorem insert_left (k : K) (l : L) :
    let old := joined xs ys
    let live := joined ((k, l) ::ₘ xs) ys
    let observe := reading w (fun z => z.1.1) f
    (∀ qs : List (Request ((K × L) × (K × B))), ↑qs = old.map Request.look →
      Request.Deliver (posts w (fun z => z.1.1) f) qs live (old.map observe) live) ∧
      (live.map observe = old.map observe ↔ ∀ b, (k, b) ∉ ys) := by
  intro old live observe
  constructor
  · rw [joined_reads_iff]
    exact ⟨rfl, fun _ _ _ ha hb => ⟨Multiset.mem_cons_of_mem ha, hb⟩⟩
  · simp only [live, old, joined, Multiset.cons_product, Multiset.filter_add,
      Multiset.map_add, add_eq_right, Multiset.map_eq_zero, Multiset.filter_eq_nil]
    constructor
    · intro miss b hb
      exact miss _ (Multiset.mem_map_of_mem _ hb) rfl
    · rintro none _ hp
      obtain ⟨⟨j, b⟩, h, rfl⟩ := Multiset.mem_map.mp hp
      change k ≠ j
      rintro rfl
      exact none b h

end Joined

namespace LiveStudy

open Mettapedia.GSLT.Dynamics.FiniteLearning.Study

variable {H E S : Type}

/- A trial asks its station for a column of judgments. Its questions
can include the current definitions of helpers. A negative lookup is
a reply (for example an empty posting), not an unanswered question. -/
variable (station : E → Program Q R A) (old now : Known R)

noncomputable def column (e : E) := (reading old id station e).2

theorem computed (e : E) : Runs old [] (station e) (column station old e) :=
  Classical.choose_spec (realizes old [] (station e))

/-- For a closed column even failed alternatives must retain their reads.
This test is exact for reusing the derivation. A projected vote may be
unchanged when the derivation has changed. -/
theorem keep_iff (e : E)
    (closed : RetainedAnswers.pending (visible (column station old e)) = 0) :
    Current now (column station old e).consumed ↔
      column station old e = column station now e := by
  rw [(computed station old e).closed_iff closed]
  constructor
  · exact fun h => h.2.unique (computed station now e)
  · intro h
    rw [h]
    exact ⟨by simp [Current], computed station now e⟩

/-- Only use a finished column if every consumed reply is current.
The choice of replacement below specifies a fresh run on a miss. -/
noncomputable def refresh (e : E) : Tree Q R A := by
  classical
  let f := column station old e
  exact if RetainedAnswers.pending (visible f) = 0 ∧ Current now f.consumed
        then f else column station now e

theorem refresh_exact (e : E) :
    refresh station old now e = column station now e := by
  classical
  unfold refresh
  dsimp only
  split
  · rename_i h
    exact (keep_iff station old now e h.1).mp h.2
  · rfl

variable (vote : H → Multiset (Branch Q R A) → Option Bool)

/-- Operational repair, a derivation for each retained column, and
selection in the new version space agree at every withdrawal of
evidence. The result also permits new trials and repeated candidates. -/
theorem selection_iff (ts : List (Trial S E)) (live : Set S) (h : H) (rivals : List H) :
    let judge := fun m e => vote m (visible (refresh station old now e))
    let summary := fun m => ts.foldl (record judge m) ⟨[], []⟩
    ((summary h).clear live ∧ ∀ g ∈ rivals, Active live (summary g).against) ↔
      Selected (fun m e => vote m (run now (station e))) ts live h rivals := by
  have observed (e : E) : visible (refresh station old now e) = run now (station e) := by
    rw [refresh_exact]
    exact (computed station now e).visible_eq
  dsimp only
  simp only [observed]
  simpa using selection_after (fun m e => vote m (run now (station e))) ts [] live h rivals

#print axioms keep_iff
#print axioms refresh_exact
#print axioms selection_iff

end LiveStudy
end Column
end Mettapedia.Languages.MeTTa.Relay.RequestFrontier
