module

public import Mettapedia.Machines.Cursor.ScheduledChanges

/-!
# Updating the choices of a positive multiset program

A choice is a rule instance with its actual operands. These are ground
values. Occurrence counts, and therefore whether the instance is enabled,
can change after each step. Multiple reads can use the same copy, but
they must keep one apart from all takes.

An agenda is allowed to hold disabled entries. A deletion can make
an entry stale. It cannot be the reason an instance of a positive rule
has become enabled. After any change we need only insert instances that
touch a value whose multiplicity increased. A lazy priority queue can
discard stale entries at the front. Neither test relies on the syntax
of an atom, the shape of an index, or the order in which hits arrive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.PositivePartners

open Mettapedia.Machines.Step
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetLexDelta

variable {α : Type} [LinearOrder α]

/-- An instance can use a value repeatedly. Reads are idempotent and
the takes use up their individual occurrences. -/
def need (f : Firing α) (a : α) : Nat :=
  f.takes.count a + if a ∈ f.reads then 1 else 0

def Positive (f : Firing α) : Prop := ∀ a, ¬ f.absent a

theorem need_pos (f : Firing α) (a : α) :
    0 < need f a ↔ a ∈ f.takes ∨ a ∈ f.reads := by
  by_cases r : a ∈ f.reads <;> simp [need,r,Multiset.count_pos]

theorem enabled_iff {f : Firing α} (pos : Positive f) (s : Multiset α) :
    f.Enabled s ↔ ∀ a, need f a ≤ s.count a := by
  rw [Firing.enabled_iff_count]
  constructor
  · rintro ⟨takes,reads,_⟩ a
    unfold need
    split
    · exact reads a (by assumption)
    · simpa using takes a
  · intro h
    refine ⟨fun a => ?_, fun a r => ?_,fun a _ => pos a⟩
    · exact le_trans (Nat.le_add_right _ _) (h a)
    · simpa [need,r] using h a

/-- Only crossings of a demand threshold matter, including 1 to 2. -/
theorem crossing {f : Firing α} (pos : Positive f) {s t : Multiset α}
    (after : f.Enabled t) : ¬ f.Enabled s ↔
      ∃ a, s.count a < need f a ∧ need f a ≤ t.count a := by
  rw [enabled_iff pos]
  constructor
  · intro missing
    obtain ⟨a,h⟩ := not_forall.mp missing
    exact ⟨a,lt_of_not_ge h,(enabled_iff pos t).mp after a⟩
  · rintro ⟨a,h,_⟩ before
    exact not_lt.mpr (before a) h

/-- Comparing the output and take multiplicities finds all positive
changes, even if a single step both consumes and produces a value. -/
theorem grows {s : Multiset α} {g : Firing α} (ok : g.Enabled s) (a : α) :
    s.count a < (g.fire s).count a ↔ g.takes.count a < g.outputs.count a := by
  have := Multiset.le_iff_count.mp ok.1 a
  rw [Firing.count_fire]
  omega

variable {κ : Type} (rule : κ → Firing α)

/-- The domain of keys is the set of possible ground instances.
An index may offer more keys than currently enabled. -/
def Covers (s : Multiset α) (queue : Set κ) : Prop :=
  ∀ k, (rule k).Enabled s → k ∈ queue

def incoming (s t : Multiset α) : Set κ :=
  {k | (rule k).Enabled t ∧
       ∃ a, s.count a < t.count a ∧ (a ∈ (rule k).takes ∨ a ∈ (rule k).reads)}

/-- Stale entries can be dropped, in particular during a priority lookup. -/
theorem discard {queue : Set κ} {s : Multiset α} (complete : Covers rule s queue)
    {k : κ} (stale : ¬(rule k).Enabled s) : Covers rule s (queue \ {k}) := by
  intro i en
  exact ⟨complete i en, fun same => stale (by rwa [← show i = k from same])⟩

/-- Keeping the old matches and seeding one leg at every increased
multiplicity is sufficient, for any sequence of insertions and deletions. -/
theorem update (positive : ∀ k, Positive (rule k)) {queue : Set κ}
    {s : Multiset α} (complete : Covers rule s queue) (t : Multiset α) :
    Covers rule t (queue ∪ incoming rule s t) := by
  intro k en
  by_cases old : (rule k).Enabled s
  · exact Or.inl (complete k old)
  obtain ⟨a,lt,le⟩ := (crossing (positive k) en).mp old
  exact Or.inr ⟨en, a,lt_of_lt_of_le lt le,(need_pos ..).mp (by omega)⟩

theorem enabled_after (positive : ∀ k, Positive (rule k)) {queue : Set κ}
    {s : Multiset α} (complete : Covers rule s queue) {g : Firing α}
    (en : g.Enabled s) (k : κ) :
    (rule k).Enabled (g.fire s) ↔
      (k ∈ queue ∧ (rule k).Enabled (g.fire s)) ∨
      (k ∈ incoming rule s (g.fire s) ∧
       ∃ a ∈ g.outputs, g.takes.count a < g.outputs.count a ∧ 0 < need (rule k) a) := by
  constructor
  · intro hit
    rcases update rule positive complete _ k hit with carry | arrived
    · exact Or.inl ⟨carry,hit⟩
    obtain ⟨a,h,r⟩ := arrived.2
    have grow := (grows en a).mp h
    exact Or.inr ⟨arrived, a,Multiset.count_pos.mp (by omega),grow,(need_pos ..).mpr r⟩
  · rintro (⟨_,hit⟩ | ⟨hit,_⟩)
    · exact hit
    · exact hit.1

/-- A newly viable instance occurs at an exact pivot. In source order,
choose the first of its operands that became more numerous. -/
theorem first_port {ports : List α} {f : Firing α} (pos : Positive f)
    (support : ∀ a, a ∈ ports ↔ a ∈ f.takes ∨ a ∈ f.reads)
    {s t : Multiset α} (old : ¬f.Enabled s) (new : f.Enabled t) :
    ∃ before a after, ports = before ++ a :: after ∧ s.count a < t.count a ∧
      ∀ b ∈ before, t.count b ≤ s.count b := by
  obtain ⟨a,h,ha⟩ := (crossing pos new).mp old
  have some : ∃ a ∈ ports, s.count a < t.count a :=
    ⟨a,(support a).mpr ((need_pos ..).mp (by omega)),by omega⟩
  clear support h ha
  induction ports with
  | nil => simp at some
  | cons b bs ih =>
    by_cases start : s.count b < t.count b
    · exact ⟨[],b,bs,rfl,start,by simp⟩
    obtain ⟨c,hc,gt⟩ := some
    obtain ⟨xs,d,ys,eq,grew,left⟩ := ih ⟨c,(List.mem_cons.mp hc).resolve_left
      (by rintro rfl; exact start gt),gt⟩
    refine ⟨b::xs,d,ys,by simp [eq],grew,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | rest
    · omega
    · exact left w rest

/-- Live tests can be computed without looking at absent keys. -/
def ready (s : Multiset α) (k : κ) : Bool :=
  let f := rule k
  decide (f.takes ≤ s) && decide (f.reads.toFinset ⊆ (s - f.takes).toFinset)

theorem ready_iff {k : κ} (pos : Positive (rule k)) (s : Multiset α) :
    ready rule s k ↔ (rule k).Enabled s := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,Firing.Enabled]
  have clear : ∀ a ∈ s, ¬ (rule k).absent a := fun a _ => pos a
  constructor
  · rintro ⟨le,subset⟩
    exact ⟨le, fun a h => Multiset.mem_toFinset.mp (subset (Multiset.mem_toFinset.mpr h)), clear⟩
  · rintro ⟨le,reads,_⟩
    exact ⟨le, fun _ h => Multiset.mem_toFinset.mpr (reads _ (Multiset.mem_toFinset.mp h))⟩

/-- A bucket has a common net size change and an order that does not
depend on the current store. The first still-live entry is its minimum. -/
def Ordered (ks : List κ) : Prop :=
  ks.Pairwise fun i j => ScheduledChanges.InOrder (rule i) (rule j)

def output (s : Multiset α) (k : κ) : List α := toSortedList ((rule k).fire s)

theorem front (pos : ∀ k, Positive (rule k)) {s : Multiset α}
    {ks : List κ} (ordered : Ordered rule ks) {k : κ} (mem : k ∈ ks)
    (live : (rule k).Enabled s) :
    ∃ r, ks.find? (ready rule s) = some r ∧ output rule s r ≤ output rule s k := by
  unfold Ordered at ordered
  induction ks with
  | nil => simp at mem
  | cons j js ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ordered
    rw [List.find?_cons]
    by_cases ok : ready rule s j = true
    · rw [ok]
      refine ⟨j,rfl,?_⟩
      rcases List.mem_cons.mp mem with rfl | rest
      · exact le_rfl
      obtain ⟨size,minimal⟩ := le k rest
      apply le_of_not_gt
      intro earlier
      have jLive := (ready_iff rule (pos j) s).mp ok
      exact minimal ((ScheduledChanges.compare_delta live jLive size.symm).mp earlier)
    · rw [Bool.eq_false_iff.mpr ok]
      exact ih tail ((List.mem_cons.mp mem).resolve_left fun e =>
        ok ((ready_iff rule (pos j) s).mpr (e ▸ live)))

/-- Compare only bucket heads in the current state. A tie keeps the
earlier bucket. When comparing a pair of different sizes use the full
prefix criterion of MultisetLexDelta.delta_lexLt_iff. -/
def best (s : Multiset α) : List κ → Option κ
  | [] => none
  | k :: ks => match best s ks with
    | none => some k
    | some j => if output rule s j < output rule s k then some j else some k

theorem best_none (s : Multiset α) (ks : List κ) :
    best rule s ks = none ↔ ks = [] := by
  cases ks with
  | nil => simp [best]
  | cons k ks =>
    rw [best]
    split <;> simp
    split <;> simp

theorem best_some (s : Multiset α) (ks : List κ) {j : κ}
    (h : best rule s ks = some j) :
    j ∈ ks ∧ ∀ k ∈ ks, output rule s j ≤ output rule s k := by
  induction ks generalizing j with
  | nil => simp [best] at h
  | cons x xs ih =>
    rw [best] at h
    cases e : best rule s xs with
    | none =>
      simp only [e, Option.some.injEq] at h
      subst j
      rw [(best_none ..).mp e]
      simp
    | some t =>
      obtain ⟨held,minimal⟩ := ih e
      simp only [e] at h
      split_ifs at h with lt
      · obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_of_mem _ held,fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | rest
        · exact le_of_lt lt
        · exact minimal k rest
      · obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self,fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | rest
        · exact le_rfl
        · exact le_trans (le_of_not_gt lt) (minimal k rest)

/-- Only the surviving heads of the groups compete for the next step. -/
def heads (s : Multiset α) (buckets : List (List κ)) : List κ :=
  buckets.filterMap (fun ks => ks.find? (ready rule s))

def schedule (s : Multiset α) (buckets : List (List κ)) : Option κ :=
  best rule s (heads rule s buckets)

theorem halt_iff (pos : ∀ k, Positive (rule k)) {s : Multiset α}
    {buckets : List (List κ)} (complete : Covers rule s {k | k ∈ buckets.flatten}) :
    schedule rule s buckets = none ↔ ∀ k, ¬(rule k).Enabled s := by
  rw [schedule,best_none]
  constructor
  · intro empty k en
    obtain ⟨ks,hb,hk⟩ := List.mem_flatten.mp (complete k en)
    cases h : ks.find? (ready rule s) with
    | none => exact List.find?_eq_none.mp h k hk ((ready_iff rule (pos k) s).mpr en)
    | some x =>
      have mem : x ∈ heads rule s buckets := List.mem_filterMap.mpr ⟨ks,hb,h⟩
      simp [empty] at mem
  · intro halted
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k mem
    obtain ⟨_,_,found⟩ := List.mem_filterMap.mp mem
    exact halted k ((ready_iff rule (pos k) s).mp (List.find?_some found))

/-- The selected instance produces a canonical successor over the entire
program. Held but disabled instances may occur arbitrarily in the queues. -/
theorem least (pos : ∀ k, Positive (rule k)) {s : Multiset α}
    {buckets : List (List κ)} (complete : Covers rule s {k | k ∈ buckets.flatten})
    (order : ∀ ks ∈ buckets, Ordered rule ks)
    {j : κ} (selected : schedule rule s buckets = some j) :
    (rule j).Enabled s ∧ ∀ k, (rule k).Enabled s → output rule s j ≤ output rule s k := by
  obtain ⟨present,minimal⟩ := best_some rule s _ selected
  obtain ⟨_,_,found⟩ := List.mem_filterMap.mp present
  refine ⟨(ready_iff rule (pos j) s).mp (List.find?_some found),fun k ok => ?_⟩
  obtain ⟨ks,hb,hk⟩ := List.mem_flatten.mp (complete k ok)
  obtain ⟨r,chosen,le⟩ := front rule pos (order ks hb) hk ok
  exact le_trans (minimal r (List.mem_filterMap.mpr ⟨ks,hb,chosen⟩)) le

/-- Even across buckets, if the changes disagree in both directions
then the side with fewer copies of the pivot cannot end at that pivot.
A comparison of the two small changes therefore suffices in this case. -/
theorem crossing_changes {s : Multiset α} {f g : Firing α}
    (a : f.Enabled s) (b : g.Enabled s) {x : α}
    (earlier : ∀ z < x, f.outputs.count z + g.takes.count z =
                          g.outputs.count z + f.takes.count z)
    (more : g.outputs.count x + f.takes.count x < f.outputs.count x + g.takes.count x)
    (other : ∃ y, f.outputs.count y + g.takes.count y <
                    g.outputs.count y + f.takes.count y) :
    LexLt (toSortedList (f.fire s)) (toSortedList (g.fire s)) := by
  obtain ⟨y,reverse⟩ := other
  have above : x < y := by
    rcases lt_trichotomy x y with ok | rfl | before
    · exact ok
    · exact False.elim ((not_lt_of_ge more.le) reverse)
    · exact False.elim (ne_of_lt reverse (earlier _ before))
  have before : ∀ z < x, (f.fire s).count z = (g.fire s).count z :=
    fun z hz => (step_count_eq_iff a.1 b.1 z).mpr (earlier _ hz)
  have excess : (g.fire s).count x < (f.fire s).count x :=
    (step_count_lt_iff b.1 a.1 x).mpr more
  have later : (f.fire s).count y < (g.fire s).count y :=
    (step_count_lt_iff a.1 b.1 y).mpr reverse
  exact (lexLt_iff_of_min_diff_gt before excess).mpr
    ⟨y,Multiset.count_pos.mp (Nat.zero_lt_of_lt later),above⟩

/-- After taking all stale elements from the head, the remaining
ordered entries still cover every live alternative. -/
theorem drop_stale (pos : ∀ k, Positive (rule k)) {s : Multiset α}
    {queue : List κ} (complete : Covers rule s {k | k ∈ queue}) :
    Covers rule s {k | k ∈ queue.dropWhile (fun i => !ready rule s i)} := by
  intro k valid
  have mem : k ∈ queue := complete k valid
  have yes := (ready_iff rule (pos k) s).mpr valid
  clear complete
  change k ∈ List.dropWhile _ _
  induction queue with
  | nil => simp at mem
  | cons j js ih =>
    by_cases ok : ready rule s j = true
    · simpa [List.dropWhile,ok] using mem
    rw [List.dropWhile_cons_of_pos (by simp [ok])]
    exact ih ((List.mem_cons.mp mem).resolve_left (by rintro rfl; contradiction))

section Controls

private def two : Firing Nat := ⟨∅, {7,7}, fun _ => False, {8}⟩
private def touch : Firing Nat := ⟨{7,7}, {7}, fun _ => False, {7}⟩

example : ¬two.Enabled {7} ∧ two.Enabled {7,7} := by
  constructor
  · intro en
    have := Multiset.le_iff_count.mp en.1 7
    simp [two] at this
  · exact ⟨le_rfl,by simp [two],by simp [two]⟩

example : need touch 7 = 2 := by decide

/-- Absence makes a deletion into a new match with no added operand. -/
example :
    let f : Firing Nat := ⟨∅,∅,(· = 3),{9}⟩
    ¬f.Enabled {3} ∧ f.Enabled ∅ ∧ (incoming (fun _ : Unit => f) {3} ∅) = ∅ := by
  simp [Firing.Enabled,incoming]

end Controls

end Mettapedia.Machines.Cursor.PositivePartners
