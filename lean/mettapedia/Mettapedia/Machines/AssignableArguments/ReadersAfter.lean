module

public import Mettapedia.Machines.AssignableArguments.NewestStore

/-!
# The readers after an operation

Each reader of a machine with layers can get at some of the variables (`Layered.InReach`), and it
finds a content in each of them. This says what becomes of both in one operation of a program,
whatever the program stores for good, and in what a collector does.

* `Layered.SameReaders.reach`: after a save, a retry or a cut each reader is one that was there
  before (`Layered.InOrder.control`). It can get at no more than before, and it finds the same. So it
  is when registers are forgotten, and when the frontier goes up.
* `Layered.Allocated.reach_free`: after any other operation a reader can get at new variables, and at
  what it or a newer reader could get at before. It finds there what it found, but for the variable
  that is written (`Contents.Fits.finds_free`).
* `Layered.Collected.reach`: after a collection a reader can get at the places of what it could get
  at, and it finds there what it found, moved.
* `Late.Run.allocated`: so all that a reader can get at is allocated, all through a run. Following
  variables need not end for this.

What a reader finds is said for contents of any kind (`Contents.finds`). Something may stand beside
each reference, as a mark, and goes along with it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F C : Type u}

/-! ## What a reader finds -/

/-- **What the reader number `j` finds in a variable**: what comes back to it, or else what the
variable holds now. -/
def Contents.finds (K : Contents F C) (j v : ℕ) : Option C :=
  (givenBack (K.layers.take j) v).getD (K.store v)

/-- **Contents that go with the machine**: the alternatives have the same numbers, and each gives back
only what lies below its bound. -/
structure Contents.Fits (K : Contents F C) (l : Layered F) : Prop where
  own : K.layers.map Layer.own = l.layers.map Layer.own
  low : ∀ e ∈ K.layers, ∀ v, e.back v ≠ none → v < max e.own l.bar

/-- **The numbers of the machine are in order**: none is higher than the frontier, and no alternative
has a higher one than a newer alternative. And each gives back only what lies below its bound. -/
structure Layered.InOrder (l : Layered F) : Prop where
  own : (l.next :: l.layers.map Layer.own).Pairwise fun a b => b ≤ a
  bar : l.bar ≤ l.next
  low : ∀ e ∈ l.layers, ∀ v, e.back v ≠ none → v < max e.own l.bar

section Finds

variable {K : Contents F C} {l l' : Layered F} {op : Op F} {i j v : ℕ}

theorem givenBack_append (ls : List (Layer F C)) (e : Layer F C) (v : ℕ) :
    givenBack (ls ++ [e]) v = (e.back v).or (givenBack ls v) := by
  induction ls with
  | nil => exact (Option.none_or ..).trans (Option.or_none ..).symm
  | cons q ls ih => exact (congrArg (Option.or · (q.back v)) ih).trans (Option.or_assoc ..)

/-- The next older reader finds what its alternative gives back. -/
theorem Contents.finds_succ {e : Layer F C} (at_j : K.layers[j]? = some e) (v : ℕ) :
    K.finds (j + 1) v = (e.back v).getD (K.finds j v) := by
  rw [Contents.finds, List.take_add_one, at_j, Option.toList_some, givenBack_append]
  unfold Contents.finds
  cases e.back v <;> rfl

theorem Layered.finds_eq (l : Layered F) (j v : ℕ) : l.contents.finds j v = (l.reader j).store v :=
  (View.reader_found ..).symm

theorem Contents.Fits.length (fits : K.Fits l) : K.layers.length = l.layers.length := by
  rw [← List.length_map (f := Layer.own), fits.own, List.length_map]

theorem Layered.InOrder.fits (ordered : l.InOrder) : l.contents.Fits l := ⟨rfl, ordered.low⟩

/-- The frontiers of the readers. -/
theorem Layered.frontiers (l : Layered F) (inside : j ≤ l.layers.length) :
    (l.next :: l.layers.map fun e => max e.own l.bar)[j]? = some (l.reader j).next := by
  cases j with
  | zero => rw [Layered.reader, View.reader_zero]; rfl
  | succ j =>
    have at_j := List.getElem?_eq_getElem (l := l.layers) inside
    rw [Layered.reader, View.reader_succ at_j]
    exact List.getElem?_map.trans (congrArg (Option.map _) at_j)

theorem Layered.InOrder.bounds (ordered : l.InOrder) :
    (l.next :: l.layers.map fun e => max e.own l.bar).Pairwise fun a b => b ≤ a :=
  have ⟨first, rest⟩ := List.pairwise_cons.1 ordered.own
  List.pairwise_cons.2 ⟨List.forall_mem_map.2 fun _ mem =>
      max_le (first _ (List.mem_map_of_mem mem)) ordered.bar,
    List.pairwise_map.2 ((List.pairwise_map.1 rest).imp fun le => max_le_max_right _ le)⟩

/-- No reader has its frontier higher than a newer one. -/
theorem Layered.InOrder.next_le (ordered : l.InOrder) (le : i ≤ j) (inside : j ≤ l.layers.length) :
    (l.reader j).next ≤ (l.reader i).next :=
  le_of_descending ordered.bounds le (l.frontiers (le.trans inside)) (l.frontiers inside)

/-- **What a reader can get at, an older one can get at as well**, as far as its bound goes. -/
theorem Layered.InOrder.older (ordered : l.InOrder) (got : l.InReach i v) (le : i ≤ j)
    (inside : j ≤ l.layers.length) (lt : v < (l.reader j).next) : l.InReach j v := by
  induction j, le using Nat.le_induction with
  | base => exact got
  | succ j le ih =>
    have at_j := List.getElem?_eq_getElem (l := l.layers) inside
    refine .linked (ih (Nat.le_of_succ_le inside)
      (lt.trans_le (ordered.next_le (Nat.le_succ j) inside))) at_j ?_ .here
    rwa [Layered.reader, View.reader_succ at_j] at lt

theorem Gets.inside {bar : ℕ} {c : View F} {ls : List (Layer F)} (got : Gets bar c ls j v) :
    j ≤ ls.length := by
  cases got with
  | reads le => exact le
  | linked _ at_j => exact (List.getElem?_eq_some_iff.1 at_j).1

end Finds

/-! ## The same readers, or some of them -/

/-- **Each reader of `l'` is one of `l`**: the number `j` is the one that had the number `was j`. It
finds the same below its bound. Its registers may be fewer, and its bound may be higher. -/
structure Layered.SameReaders (l l' : Layered F) (was : ℕ → ℕ) : Prop where
  inside : ∀ j ≤ l'.layers.length, was j ≤ l.layers.length
  next : ∀ j ≤ l'.layers.length, (l.reader (was j)).next ≤ (l'.reader j).next
  older : ∀ j < l'.layers.length, was j ≤ was (j + 1) ∧
    (l'.reader (j + 1)).next = (l.reader (was (j + 1))).next
  regs : ∀ j ≤ l'.layers.length, ∀ r ∈ (l'.reader j).regs,
    r ∈ (l.reader (was j)).regs ∨ r.fixed = true
  kept : l'.kept = l.kept
  store : ∀ j ≤ l'.layers.length, ∀ v < (l.reader (was j)).next,
    (l'.reader j).store v = (l.reader (was j)).store v

section Same

variable {K : Contents F C} {l l' : Layered F} {op : Op F} {was : ℕ → ℕ} {j v : ℕ}

/-- **So it can get at no more than before.** -/
theorem Layered.SameReaders.reach (same : l.SameReaders l' was) (ordered : l.InOrder)
    (allocated : l.Allocated) (got : l'.InReach j v) : l.InReach (was j) v := by
  refine (Covers.gets (reached := fun j v => j ≤ l'.layers.length ∧ l.InReach (was j) v)
    ⟨fun j le => ?_, fun j e at_j v ⟨_, got⟩ lt => ?_⟩
    (fun j v ⟨le, got⟩ => (allocated _ v got).trans_le (same.next j le)) got).2
  · have closed := (Gets.covers l.bar l.toView l.layers).closed (was j) (same.inside j le)
    have all {r : Ref F} (within : r.Within (l.InReach (was j)) (l.InReach (was j))) :
        r.Within (fun v => j ≤ l'.layers.length ∧ l.InReach (was j) v)
          fun v => j ≤ l'.layers.length ∧ l.InReach (was j) v :=
      within.mono (fun _ got => ⟨le, got⟩) fun _ got _ => ⟨le, got⟩
    refine ⟨fun r mem => (same.regs j le r mem).elim (fun mem => all (closed.regs r mem))
      (Ref.fixed_within _ _ r), fun k r found => all (closed.kept k r ?_), fun v r ⟨_, got⟩ _ found =>
        all (got.within ((same.store j le v (allocated _ v got)).symm.trans found))⟩
    rw [View.reader_kept, same.kept] at found
    rwa [View.reader_kept]
  · have lt' : j < l'.layers.length := (List.getElem?_eq_some_iff.1 at_j).1
    refine ⟨lt', ordered.older got (same.older j lt').1 (same.inside _ lt') ?_⟩
    rwa [← (same.older j lt').2, Layered.reader, View.reader_succ at_j]

theorem Layered.SameReaders.allocated (same : l.SameReaders l' was) (ordered : l.InOrder)
    (allocated : l.Allocated) : l'.Allocated := fun j v got =>
  (allocated _ v (same.reach ordered allocated got)).trans_le (same.next j got.inside)

/-- When each finds quite the same. -/
theorem Layered.SameReaders.of_eq (inside : ∀ j ≤ l'.layers.length, was j ≤ l.layers.length)
    (older : ∀ j < l'.layers.length, was j ≤ was (j + 1)) (kept : l'.kept = l.kept)
    (eq : ∀ j ≤ l'.layers.length, l'.reader j = l.reader (was j)) : l.SameReaders l' was where
  inside := inside
  next j le := Nat.le_of_eq (congrArg View.next (eq j le).symm)
  older j lt := ⟨older j lt, congrArg View.next (eq (j + 1) lt)⟩
  regs j le _ mem := .inl (eq j le ▸ mem)
  kept := kept
  store j le v _ := congrArg (fun c : View F => c.store v) (eq j le)

/-- The number that an alternative had before some newer ones were cut. -/
def shifted (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => j + n + 1

/-- When the computation is the same, but for its registers and its frontier, and each alternative is
one that was there. -/
theorem Layered.SameReaders.of_layers {n : ℕ}
    (length : ∀ j < l'.layers.length, j + n < l.layers.length) (bar : l'.bar = l.bar)
    (next : l.next ≤ l'.next) (regs : ∀ r ∈ l'.regs, r ∈ l.regs ∨ r.fixed = true)
    (kept : l'.kept = l.kept) (store : l'.store = l.store)
    (layers : ∀ j e e', l.layers[j + n]? = some e → l'.layers[j]? = some e' → e'.own = e.own ∧
      (∀ r ∈ e'.regs, r ∈ e.regs ∨ r.fixed = true) ∧
      ∀ v < max e.own l.bar, givenBack (l'.layers.take (j + 1)) v =
        givenBack (l.layers.take (j + n + 1)) v) : l.SameReaders l' (shifted n) := by
  have both {j : ℕ} (lt : j < l'.layers.length) : ∃ e e', l.layers[j + n]? = some e ∧
      l'.layers[j]? = some e' ∧ (l.reader (j + n + 1)) = (l.reader (j + n)).returned e
        (max e.own l.bar) ∧ l'.reader (j + 1) = (l'.reader j).returned e' (max e'.own l'.bar) := by
    have at_j := List.getElem?_eq_getElem (l := l.layers) (length j lt)
    have at_j' := List.getElem?_eq_getElem (l := l'.layers) lt
    exact ⟨_, _, at_j, at_j', View.reader_succ at_j, View.reader_succ at_j'⟩
  have bound {j : ℕ} (lt : j < l'.layers.length) :
      (l'.reader (j + 1)).next = (l.reader (j + n + 1)).next := by
    obtain ⟨e, e', at_j, at_j', eq, eq'⟩ := both lt
    rw [eq, eq']
    exact congrArg₂ max (layers j e e' at_j at_j').1 bar
  refine ⟨fun j le => ?_, fun j le => ?_, fun j lt => ⟨?_, bound lt⟩, fun j le => ?_, kept,
    fun j le => ?_⟩
  · cases j with
    | zero => exact Nat.zero_le _
    | succ j => exact length j le
  · cases j with
    | zero => simpa only [shifted, Layered.reader, View.reader_zero] using next
    | succ j => exact Nat.le_of_eq (bound le).symm
  · cases j with
    | zero => exact Nat.zero_le _
    | succ j => show j + n + 1 ≤ j + 1 + n + 1; omega
  · cases j with
    | zero => simpa only [shifted, Layered.reader, View.reader_zero] using regs
    | succ j =>
      obtain ⟨e, e', at_j, at_j', eq, eq'⟩ := both le
      show ∀ r ∈ (l'.reader (j + 1)).regs, r ∈ (l.reader (j + n + 1)).regs ∨ _
      rw [eq, eq']
      exact (layers j e e' at_j at_j').2.1
  · cases j with
    | zero => exact fun v _ => by simp only [shifted, Layered.reader, View.reader_zero, store]
    | succ j =>
      obtain ⟨e, e', at_j, at_j', eq, _⟩ := both le
      intro v lt
      have lt : v < (l.reader (j + n + 1)).next := lt
      rw [eq] at lt
      show (l'.reader (j + 1)).store v = (l.reader (j + n + 1)).store v
      rw [Layered.reader, View.reader_found, Layered.reader, View.reader_found, store,
        (layers j e e' at_j at_j').2.2 v lt]

/-- Each layer after some cuts is one that was there. The alternative gives back what it gave back
together with those that were cut, as far as its bound goes. -/
theorem cuts_at {tidy : Bool} {bar n : ℕ} {ls : List (Layer F C)} {e e' : Layer F C}
    (sorted : (ls.map Layer.own).Pairwise fun a b => b ≤ a) (at_j : ls[j + n]? = some e)
    (at_j' : ((cutNewest tidy bar)^[n] ls)[j]? = some e') : e'.own = e.own ∧ e'.regs = e.regs ∧
      ∀ v < max e.own bar, givenBack (((cutNewest tidy bar)^[n] ls).take (j + 1)) v =
        givenBack (ls.take (j + n + 1)) v := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 at_j
  have split : ls.take (j + n) ++ ls[j + n] :: ls.drop (j + n + 1) = ls :=
    (congrArg _ (List.drop_eq_getElem_cons lt)).symm.trans (List.take_append_drop _ _)
  have length := length_cuts tidy bar n ls
  obtain ⟨newer, e, eq, own, regs, same⟩ := cuts_found (tidy := tidy) (bar := bar)
    (newer := ls.take (j + n)) (e := ls[j + n]) (older := ls.drop (j + n + 1)) n (fun q mem => by
      rw [← split, List.map_append] at sorted
      exact (List.pairwise_append.1 sorted).2.2 _ (List.mem_map_of_mem mem) _ (.head _))
    (by rw [split, length, List.length_drop]; omega)
  rw [split] at eq
  have count := congrArg List.length eq
  rw [length, List.length_append, List.length_cons, List.length_drop] at count
  obtain rfl : newer.length = j := by omega
  rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at_j'
  obtain rfl := Option.some.inj at_j'
  refine ⟨own, regs, fun v below => ?_⟩
  rw [eq, List.take_append, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left,
    List.take_succ_eq_append_getElem lt]
  exact same v below

theorem Contents.Fits.exists_layer (fits : K.Fits l) (lt : j < l.layers.length) :
    ∃ e, K.layers[j]? = some e ∧ (l.reader (j + 1)).next = max e.own l.bar := by
  have at_j := List.getElem?_eq_getElem (l := l.layers) lt
  have at_j' := List.getElem?_eq_getElem (l := K.layers) (fits.length.symm ▸ lt)
  have own := congrArg (·[j]?) fits.own
  simp only [List.getElem?_map, at_j, at_j', Option.map_some, Option.some.injEq] at own
  refine ⟨_, at_j', ?_⟩
  rw [Layered.reader, View.reader_succ at_j, own]
  rfl

/-- **After a save, a retry or a cut each reader is one that was there before**, with its frontier and
its registers, and it finds the same, whatever the contents are. Its number is that of what goes along
with it (`Op.along`). -/
theorem Layered.InOrder.control (ordered : l.InOrder) (controls : op.Controls) :
    ∃ was, l.SameReaders (l.step op) was ∧
      (∀ j ≤ (l.step op).layers.length, ((l.step op).reader j).next = (l.reader (was j)).next ∧
        ((l.step op).reader j).regs = (l.reader (was j)).regs) ∧
      (∀ (α : Type) (table : α × List α), table.2.length = l.layers.length →
        ∀ j, ofReader (op.along table) j = ofReader table (was j)) ∧
      ∀ (C : Type u) (K : Contents F C), K.Fits l →
        ∀ after, ∀ j ≤ (l.step op).layers.length, ∀ v < (l.reader (was j)).next,
          (K.step l op after).finds j v = K.finds (was j) v := by
  cases op with
  | save =>
    have same : l.toView.returned ⟨l.regs, l.next, fun _ => none⟩ (max l.next l.bar) = l.toView := by
      rw [Nat.max_eq_left ordered.bar]
      rfl
    have eq : ∀ j, (l.step .save).reader j = l.reader (j - 1)
      | 0 => (View.reader_zero ..).symm
      | j + 1 => congrArg (View.reader l.bar · l.layers j) same
    refine ⟨(· - 1), .of_eq (fun j le => Nat.sub_le_of_le_add le) (fun j _ => Nat.sub_le j 1) rfl
      fun j _ => eq j, fun j _ => ⟨congrArg View.next (eq j), congrArg View.regs (eq j)⟩,
      fun _ _ _ j => by cases j <;> rfl, fun C K _ after j _ v _ => ?_⟩
    cases j with
    | zero => rfl
    | succ j =>
      show ((givenBack (K.layers.take j) v).or none).getD (K.store v) = _
      rw [Option.or_none]
      rfl
  | retry =>
    obtain ⟨c, ls, bar, rule, tidy⟩ := l
    cases ls with
    | nil =>
      refine ⟨id, .of_eq (fun _ => id) (fun _ _ => Nat.le_succ _) rfl fun _ _ => rfl,
        fun _ _ => ⟨rfl, rfl⟩, fun _ ⟨_, later⟩ length _ => ?_, fun C K fits after j _ v _ => ?_⟩
      · obtain rfl := List.length_eq_zero_iff.1 length
        rfl
      · have none : K.layers = [] := List.map_eq_nil_iff.1 fits.own
        simp only [Contents.step, none]
        rfl
    | cons e older =>
      refine ⟨(· + 1), .of_eq (fun _ => Nat.succ_le_succ) (fun _ _ => Nat.le_succ _) rfl
        fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ ⟨_, later⟩ length _ => ?_,
        fun C K fits after j _ v _ => ?_⟩
      · cases later with
        | nil => cases length
        | cons => rfl
      obtain ⟨store, layers⟩ := K
      cases layers with
      | nil => cases fits.own
      | cons e' older' =>
        show (givenBack (older'.take j) v).getD ((e'.back v).getD (store v)) =
          ((givenBack (older'.take j) v).or (e'.back v)).getD (store v)
        cases givenBack (older'.take j) v <;> rfl
  | cut n =>
    have length := length_cuts l.tidy l.bar n l.layers
    have sorted := (List.pairwise_cons.1 ordered.own).2
    have inside : ∀ j < (l.step (.cut n)).layers.length, j + n < l.layers.length := fun j lt => by
      have lt : j < ((cutNewest l.tidy l.bar)^[n] l.layers).length := lt
      omega
    refine ⟨shifted n, .of_layers inside rfl (Nat.le_refl _) (fun _ => .inl) rfl rfl
      fun j e e' at_j at_j' => ?_, fun j le => ?_, fun _ table _ j => ?_,
      fun C K fits after j le v lt => ?_⟩
    · obtain ⟨own, regs, same⟩ := cuts_at sorted at_j at_j'
      exact ⟨own, fun _ mem => .inl (regs ▸ mem), same⟩
    · cases j with
      | zero => simp only [shifted, Layered.reader, View.reader_zero]; exact ⟨rfl, rfl⟩
      | succ j =>
        have at_j := List.getElem?_eq_getElem (inside j le)
        have at_j' : (l.step (.cut n)).layers[j]? = some _ := List.getElem?_eq_getElem le
        obtain ⟨own, regs, _⟩ := cuts_at sorted at_j at_j'
        show ((l.step (.cut n)).reader (j + 1)).next = (l.reader (j + n + 1)).next ∧
          _ = (l.reader (j + n + 1)).regs
        rw [Layered.reader, View.reader_succ at_j', Layered.reader, View.reader_succ at_j]
        exact ⟨congrArg (max · l.bar) own, regs⟩
    · cases j with
      | zero => rfl
      | succ j => exact List.getElem?_drop.trans (congrArg (table.2[·]?) (Nat.add_comm n j))
    · cases j with
      | zero => rfl
      | succ j =>
        obtain ⟨e, at_j, bound⟩ := fits.exists_layer (inside j le)
        have at_j' := List.getElem?_eq_getElem
          (l := (cutNewest l.tidy l.bar)^[n] K.layers) (i := j) (by
            rw [length_cuts, fits.length, ← length]
            exact le)
        exact congrArg (Option.getD · _)
          ((cuts_at (fits.own.symm ▸ sorted) at_j at_j').2.2 v (lt.trans_eq bound))
  | _ => exact controls.elim

theorem shifted_zero : ∀ j, shifted 0 j = j
  | 0 | _ + 1 => rfl

theorem Forgot.mem {gone : ℕ → Prop} {regs regs' : List (Ref F)} (forgot : Forgot gone regs regs')
    {r : Ref F} (mem : r ∈ regs') : r ∈ regs ∨ r.fixed = true := by
  obtain ⟨x, at_x⟩ := List.mem_iff_getElem?.1 mem
  exact (forgot.2 x).imp (fun same => List.mem_of_getElem? (same.symm.trans at_x)) fun h => h.2 r at_x

theorem LayersForgot.length {later : List (ℕ → Prop)} {ls ls' : List (Layer F C)}
    (forgot : LayersForgot later ls ls') : ls'.length = ls.length := by
  induction forgot with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem LayersForgot.length_gone {later : List (ℕ → Prop)} {ls ls' : List (Layer F C)}
    (forgot : LayersForgot later ls ls') : later.length = ls'.length := by
  induction forgot with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- There is one set of registers for each reader. -/
theorem Layered.Forgotten.length {gone : Gone} (forgotten : l.Forgotten gone l') :
    gone.2.length = l'.layers.length := by
  cases forgotten with | intro _ layers => exact layers.length_gone

theorem Layered.Forgotten.inside {gone : Gone} {now : ℕ → Prop} (forgotten : l.Forgotten gone l')
    (at_j : ofReader gone j = some now) : j ≤ l'.layers.length :=
  Nat.le_of_lt_succ ((List.getElem?_eq_some_iff.1 at_j).1.trans_eq (congrArg _ forgotten.length))

/-- What the alternatives give back stays when they forget registers. -/
theorem LayersForgot.givenBack {later : List (ℕ → Prop)} {ls ls' : List (Layer F C)}
    (forgot : LayersForgot later ls ls') (j v : ℕ) :
    givenBack (ls'.take j) v = givenBack (ls.take j) v := by
  induction forgot generalizing j with
  | nil => rfl
  | @cons _ _ e _ _ _ _ _ ih => cases j with
    | zero => rfl
    | succ j => exact congrArg (Option.or · (e.back v)) (ih j)

theorem LayersForgot.layer {later : List (ℕ → Prop)} {ls ls' : List (Layer F C)} {e e' : Layer F C}
    (forgot : LayersForgot later ls ls') (at_j : ls[j]? = some e) (at_j' : ls'[j]? = some e') :
    e'.own = e.own ∧ ∀ r ∈ e'.regs, r ∈ e.regs ∨ r.fixed = true := by
  induction forgot generalizing j with
  | nil => cases at_j
  | cons regs _ ih => cases j with
    | zero => cases at_j; cases at_j'; exact ⟨rfl, fun _ => regs.mem⟩
    | succ j => exact ih at_j at_j'

/-- **When registers are forgotten** the readers are the same. -/
theorem Layered.Forgotten.sameReaders {gone : Gone} (forgotten : l.Forgotten gone l') :
    l.SameReaders l' (shifted 0) := by
  cases forgotten with | @intro _ layers' regs layers =>
  exact .of_layers (fun j lt => layers.length ▸ lt) rfl (Nat.le_refl _) (fun _ => regs.mem) rfl rfl
    fun j e e' at_j at_j' => have ⟨own, regs⟩ := layers.layer at_j at_j'
      ⟨own, regs, fun v _ => layers.givenBack (j + 1) v⟩

/-- **When the frontier goes up** the readers are the same. -/
theorem Layered.sameReaders_higher (l : Layered F) {next : ℕ} (le : l.next ≤ next) :
    l.SameReaders {l with next := next} (shifted 0) :=
  .of_layers (fun _ => id) rfl le (fun _ => .inl) rfl rfl fun j e e' at_j at_j' => by
    cases at_j.symm.trans at_j'
    exact ⟨rfl, fun _ => .inl, fun _ _ => rfl⟩

end Same

/-! ## After any other operation -/

section Free

variable {K : Contents F C} {l : Layered F} {op : Op F} {j v : ℕ}

/-- The state of the computation speaks only of what the computation can get at. -/
theorem Layered.Allocated.speaks (allocated : l.Allocated) :
    l.state.Speaks (l.InReach 0) fun _ => True := by
  have closed := (Gets.covers l.bar l.toView l.layers).closed 0 (Nat.zero_le _)
  have below := allocated 0
  rw [View.reader_zero] at closed
  rw [Layered.reader, View.reader_zero] at below
  have weaken {r : Ref F} (within : r.Within (l.InReach 0) (l.InReach 0)) :
      r.Within (l.InReach 0) fun _ => True := within.mono (fun _ => id) fun _ _ _ => trivial
  exact ⟨below, fun v r got found => weaken (closed.store v r got (below v got) found),
    fun r mem => weaken (closed.regs r mem), fun k r found => weaken (closed.kept k r found)⟩

/-- A record changes neither the numbers of the alternatives nor their registers. -/
theorem Layered.recorded_layers (l : Layered F) (wrote : Option (ℕ × Bool)) :
    (l.recorded wrote).map (fun e => (e.own, e.regs)) = l.layers.map fun e => (e.own, e.regs) := by
  rcases wrote with _ | ⟨w, _ | _⟩
  · rfl
  · rfl
  · unfold Layered.recorded
    cases l.layers <;> rfl

/-- The older readers after such an operation: only the bar may have gone up. -/
theorem Layered.reader_free (l : Layered F) (free : ¬ op.Controls) (lt : j < l.layers.length) :
    ∃ e, l.layers[j]? = some e ∧ (l.reader (j + 1)).next = max e.own l.bar ∧
      ((l.step op).reader (j + 1)).next =
        max e.own (if l.rule.raises l.state op then l.next else l.bar) ∧
      ((l.step op).reader (j + 1)).regs = (l.reader (j + 1)).regs := by
  have step := (l.step_of_free free).2
  have layers := congrArg (·[j]?) (l.recorded_layers (written l.state op))
  have at_j := List.getElem?_eq_getElem lt
  simp only [List.getElem?_map, at_j, Option.map_some, Option.map_eq_some_iff] at layers
  obtain ⟨e', at_j', eq⟩ := layers
  obtain ⟨own, regs⟩ := Prod.mk.inj eq
  have at_j' : (l.step op).layers[j]? = some e' :=
    (congrArg (fun l : Layered F => l.layers[j]?) step).trans at_j'
  have bar : (l.step op).bar = if l.rule.raises l.state op then l.next else l.bar :=
    congrArg Layered.bar step
  refine ⟨_, at_j, ?_, ?_, ?_⟩
  · rw [Layered.reader, View.reader_succ at_j]
    rfl
  · rw [Layered.reader, View.reader_succ at_j', ← own, ← bar]
    rfl
  · rw [Layered.reader, View.reader_succ at_j', Layered.reader, View.reader_succ at_j]
    exact regs

/-- So no alternative has a new variable below its frontier. -/
theorem Layered.InOrder.next_free (ordered : l.InOrder) (free : ¬ op.Controls)
    (lt : j < l.layers.length) : ((l.step op).reader (j + 1)).next ≤ l.next := by
  obtain ⟨e, at_j, _, next, _⟩ := l.reader_free free lt
  rw [next]
  refine max_le ((List.pairwise_cons.1 ordered.own).1 _
    (List.mem_map_of_mem (List.mem_of_getElem? at_j))) ?_
  split
  · exact Nat.le_refl _
  · exact ordered.bar

/-- **What a reader finds in a variable after such an operation** is what it found, unless the
operation writes the variable. A write that a retry undoes is seen by the computation alone, as far
as the bounds of the alternatives go. -/
theorem Contents.Fits.finds_free (fits : K.Fits l) (ordered : l.InOrder) (free : ¬ op.Controls)
    {after : ℕ → Option C} (inside : j ≤ l.layers.length)
    (same : (∀ undone, written l.state op ≠ some (v, undone)) → after v = K.store v) :
    (K.step l op after).finds j v = K.finds j v ∨ ∃ undone, written l.state op = some (v, undone) ∧
      (K.step l op after).finds j v = after v ∧
        (j = 0 ∨ undone = false ∨ ((l.step op).reader j).next ≤ v) := by
  rw [K.step_of_free l free after]
  rcases wrote : written l.state op with _ | ⟨w, undone⟩
  · exact .inl (congrArg _ (same fun _ => by rw [wrote]; nofun))
  by_cases here : v = w
  swap
  · have after_eq := same fun _ => by rw [wrote]; exact fun eq => here (by cases eq; rfl)
    refine .inl ?_
    cases undone with
    | false => exact congrArg _ after_eq
    | true =>
      obtain ⟨store, layers⟩ := K
      match j, layers with
      | 0, _ | _ + 1, [] => exact after_eq
      | j + 1, e :: older =>
        show ((givenBack (older.take j) v).or ((e.back v).or
          (if v = w ∧ w < max e.own l.bar then some (store w) else none))).getD (after v) =
            ((givenBack (older.take j) v).or (e.back v)).getD (store v)
        rw [ite_eq_right fun h => here h.1, Option.or_none, after_eq]
  subst here
  cases undone with
  | false =>
    cases back : givenBack (K.layers.take j) v with
    | none => exact .inr ⟨false, rfl, congrArg (Option.getD · _) back, .inr (.inl rfl)⟩
    | some c =>
      refine .inl ?_
      show (givenBack (K.layers.take j) v).getD (after v) =
        (givenBack (K.layers.take j) v).getD (K.store v)
      rw [back]
      rfl
  | true =>
    cases j with
    | zero => exact .inr ⟨true, rfl, rfl, .inl rfl⟩
    | succ j =>
      obtain ⟨e, at_first, bound⟩ := fits.exists_layer (Nat.zero_lt_of_lt inside)
      obtain ⟨store, layers⟩ := K
      cases layers with
      | nil => cases at_first
      | cons e' older =>
        cases at_first
        show ((givenBack (older.take j) v).or ((e.back v).or
          (if v = v ∧ v < max e.own l.bar then some (store v) else none))).getD (after v) =
            ((givenBack (older.take j) v).or (e.back v)).getD (store v) ∨ ∃ undone, _ ∧
              ((givenBack (older.take j) v).or ((e.back v).or
                (if v = v ∧ v < max e.own l.bar then some (store v) else none))).getD (after v) =
                  after v ∧ _
        rw [← Option.or_assoc]
        cases (givenBack (older.take j) v).or (e.back v) with
        | some c => exact .inl rfl
        | none =>
          by_cases low : v < max e.own l.bar
          · rw [ite_eq_left ⟨rfl, low⟩]
            exact .inl rfl
          · rw [ite_eq_right fun h => low h.2]
            refine .inr ⟨true, rfl, rfl, .inr (.inr ?_)⟩
            have quiet : l.rule.raises l.state op = false := Bool.eq_false_iff.2 fun raises =>
              have ⟨_, stores⟩ := Rule.stores_of_raises raises
              written_of_stores stores wrote
            obtain ⟨_, _, next, next', _⟩ := l.reader_free free inside
            rw [next', quiet, ite_eq_right Bool.false_ne_true, ← next]
            exact (ordered.next_le (Nat.succ_le_succ (Nat.zero_le j)) inside).trans
              (bound.trans_le (Nat.not_lt.1 low))

/-- Such an operation opens no alternative and closes none. -/
theorem Layered.length_free (l : Layered F) (free : ¬ op.Controls) :
    (l.step op).layers.length = l.layers.length := by
  have layers := congrArg List.length (l.recorded_layers (written l.state op))
  rw [List.length_map, List.length_map] at layers
  exact (congrArg (fun l : Layered F => l.layers.length) (l.step_of_free free).2).trans layers

/-- What has a name afterwards had it before, or the operation gave it the name. -/
theorem Layered.kept_free (l : Layered F) (free : ¬ op.Controls) {k : ℕ} {r : Ref F}
    (found : (l.step op).kept k = some r) :
    l.kept k = some r ∨ op.stored l.state = some r ∧ written l.state op = none := by
  have now : (AssignableArguments.step l.state op).1.kept k = some r :=
    (congrArg (fun l : Layered F => l.kept k) (l.step_of_free free).2).symm.trans found
  clear found
  have effect := step_effect l.state op
  generalize (AssignableArguments.step l.state op).1 = d at effect now
  cases effect with
  | grown _ grown => exact .inl ((congrFun grown.kept k).symm.trans now)
  | @put k' x s is value =>
    have now : Function.update l.kept k' (some s) k = some r := now
    by_cases here : k = k'
    · rw [here, Function.update_self] at now
      subst is
      refine .inr ⟨?_, rfl⟩
      simp only [Op.stored, AssignableArguments.step, value, Op.stores, Option.bind_some, now]
    · rw [Function.update_of_ne here] at now
      exact .inl now
  | _ => exact .inl now

/-- **What an alternative finds afterwards below its bound** it found before, or the operation stored
it there for good. -/
theorem Layered.InOrder.store_free (ordered : l.InOrder) (free : ¬ op.Controls)
    (inside : j < l.layers.length) (lt : v < ((l.step op).reader (j + 1)).next) {r : Ref F}
    (found : ((l.step op).reader (j + 1)).store v = some r) :
    (l.reader (j + 1)).store v = some r ∨
      op.stored l.state = some r ∧ written l.state op = some (v, false) := by
  have finds := ordered.fits.finds_free ordered free inside
    (after := (AssignableArguments.step l.state op).1.heap.store) fun unwritten =>
      store_of_unwritten free (lt.trans_le (ordered.next_free free inside)) unwritten
  rw [← l.contents_step, Layered.finds_eq, Layered.finds_eq, found] at finds
  refine finds.imp Eq.symm fun ⟨undone, wrote, eq, last⟩ => ?_
  obtain rfl := (last.resolve_left (Nat.succ_ne_zero j)).resolve_right (Nat.not_le.2 lt)
  have effect := step_effect l.state op
  generalize (AssignableArguments.step l.state op).1 = d at effect eq
  cases effect with
  | grown unwritten => rw [unwritten] at wrote; cases wrote
  | write wrote' => rw [wrote'] at wrote; cases wrote
  | save same | retry same | cut same | put same => rw [same] at wrote; cases wrote
  | @overwrite _ content wrote' value =>
    rw [wrote'] at wrote
    cases wrote
    have eq : Function.update l.store v content v = some r := eq.symm
    rw [Function.update_self] at eq
    exact ⟨by rw [Op.stored, (assign_of_written wrote').2]; exact value r eq, wrote'⟩

/-- **After such an operation a reader can get at new variables, and at what it or a newer reader
could get at before.** The program may store for good what the computation can get at, and then the
older readers get at it too. -/
theorem Layered.Allocated.reach_free (allocated : l.Allocated) (ordered : l.InOrder)
    (free : ¬ op.Controls) (got : (l.step op).InReach j v) :
    v < ((l.step op).reader j).next ∧ ((∃ i ≤ j, l.InReach i v) ∨ l.next ≤ v) := by
  have speaks := allocated.speaks
  have goes := speaks.of_step (op := op) fun same => free (same ▸ trivial)
  have view : (l.step op).toView = (AssignableArguments.step l.state op).1.view :=
    congrArg Layered.toView (l.step_of_free free).2
  have length := l.length_free free
  have covers := Gets.covers l.bar l.toView l.layers
  let reached : ℕ → ℕ → Prop := fun j v => v < ((l.step op).reader j).next ∧
    ((∃ i ≤ j, l.InReach i v) ∨ l.next ≤ v)
  refine Covers.gets (reached := reached) ⟨fun j le => ?_, fun j e at_j v ⟨_, got⟩ lt => ⟨?_,
    got.imp_left fun ⟨i, le, got⟩ => ⟨i, Nat.le_succ_of_le le, got⟩⟩⟩ (fun _ _ => And.left) got
  · cases j with
    | zero =>
      have next : ((l.step op).reader 0).next = (AssignableArguments.step l.state op).1.next := by
        rw [Layered.reader, View.reader_zero, view]
        rfl
      have all {r : Ref F} (within : r.Within (fun v => l.InReach 0 v ∨ l.next ≤ v ∧
            v < (AssignableArguments.step l.state op).1.next) fun v => True ∨ l.next ≤ v ∧
              (AssignableArguments.step l.state op).1.location v = true) :
          r.Within (reached 0) (reached 0) :=
        have each v h : reached 0 v := ⟨(goes.speaks.allocated v h).trans_eq next.symm,
          h.imp (fun got => ⟨0, Nat.le_refl 0, got⟩) And.left⟩
        within.mono each fun v h _ => each v h
      rw [View.reader_zero, view]
      exact ⟨fun r mem => all (goes.speaks.regs r mem),
        fun k r found => all (goes.speaks.kept k r found),
        fun v r ⟨_, h⟩ lt found => all (goes.speaks.store v r (h.imp
          (fun ⟨i, le, got⟩ => Nat.le_zero.1 le ▸ got) fun le => ⟨le, lt⟩) found)⟩
    | succ j =>
      have inside : j + 1 ≤ l.layers.length := length ▸ le
      obtain ⟨e, at_j, next, next', regs⟩ := l.reader_free free inside
      have closed := covers.closed (j + 1) inside
      -- What was known lies below the frontier, if the bar goes up. If not, something has to be said.
      have all {r : Ref F} (known : r.Within (fun v => ∃ i ≤ j + 1, l.InReach i v) fun _ => True)
          (low : l.rule.raises l.state op = false →
            r.Within (· < (l.reader (j + 1)).next) fun _ => True) :
          r.Within (reached (j + 1)) (reached (j + 1)) := by
        have below : r.Within (· < ((l.step op).reader (j + 1)).next) fun _ => True := by
          cases raises : l.rule.raises l.state op with
          | true =>
            refine known.mono (fun v ⟨i, le, got⟩ => ?_) fun _ _ => id
            rw [next', raises, ite_eq_left rfl]
            have lt := (allocated i v got).trans_le (ordered.next_le (Nat.zero_le i) (le.trans inside))
            rw [Layered.reader, View.reader_zero] at lt
            exact lt.trans_le (Nat.le_max_right ..)
          | false =>
            rw [next', raises, ite_eq_right Bool.false_ne_true, ← next]
            exact low raises
        exact (below.and known).mono (fun _ h => ⟨h.1, .inl h.2⟩) fun _ h _ => ⟨h.1, .inl h.2⟩
      have old {r : Ref F} (within : r.Within (l.InReach (j + 1)) (l.InReach (j + 1))) :
          r.Within (reached (j + 1)) (reached (j + 1)) :=
        all (within.mono (fun _ got => ⟨j + 1, Nat.le_refl _, got⟩) fun _ _ _ => trivial)
          fun _ => within.mono (allocated (j + 1)) fun _ _ _ => trivial
      have stored {r : Ref F} (value : op.stored l.state = some r)
          (low : l.rule.raises l.state op = false → ∀ u w, r = .var u →
            written l.state op = some (w, false) → u ≤ w → u < (l.reader (j + 1)).next) :
          r.Within (reached (j + 1)) (reached (j + 1)) := by
        obtain ⟨x, _, at_x⟩ := stores_of_stored value
        refine all ((speaks.value at_x).mono (fun v got => ⟨0, Nat.zero_le _, got⟩) fun _ _ => id)
          fun quiet => ?_
        rcases Rule.low quiet value with fixed | ⟨u, w, rfl, wrote, le⟩
        · exact Ref.fixed_within _ _ r fixed
        · exact .var (low quiet u w rfl wrote le)
      refine ⟨fun r mem => old (closed.regs r (regs ▸ mem)), fun k r found => ?_,
        fun v r ⟨_, h⟩ lt found => ?_⟩
      · rw [View.reader_kept] at found
        rcases l.kept_free free found with same | ⟨value, unwritten⟩
        · exact old (closed.kept k r (by rw [View.reader_kept]; exact same))
        · exact stored value fun _ _ _ _ wrote => nomatch unwritten.symm.trans wrote
      · obtain ⟨i, newer, got⟩ :=
          h.resolve_right (Nat.not_le.2 (lt.trans_le (ordered.next_free free inside)))
        rcases ordered.store_free free inside lt found with eq | ⟨value, wrote⟩
        · obtain ⟨k, le', got', same⟩ :=
            got.found (List.pairwise_cons.1 ordered.bounds).2 ordered.low newer inside
          refine all ((got'.within (same.symm.trans eq)).mono (fun _ got => ⟨k, le', got⟩)
            fun _ _ _ => trivial) fun quiet => ?_
          rw [next', quiet, ite_eq_right Bool.false_ne_true, ← next] at lt
          exact ((ordered.older got newer inside lt).within eq).mono
            (allocated (j + 1)) fun _ _ _ => trivial
        · refine stored value fun quiet u w _ wrote' le => ?_
          cases wrote.symm.trans wrote'
          rw [next', quiet, ite_eq_right Bool.false_ne_true, ← next] at lt
          exact Nat.lt_of_le_of_lt le lt
  · have lt' : j < (l.step op).layers.length := (List.getElem?_eq_some_iff.1 at_j).1
    rwa [Layered.reader, View.reader_succ at_j]

end Free

/-! ## After a collection -/

section Collected

variable {l l' : Layered F} {stays reached : ℕ → Prop} {place : ℕ → ℕ}

/-- What a term is made of moves with it. -/
theorem Ref.Within.move {reads assigns reads' assigns' : ℕ → Prop} {r : Ref F}
    (within : r.Within reads assigns) (read : ∀ v, reads v → reads' (place v))
    (assign : ∀ v, reads v → assigns v → assigns' (place v)) :
    (r.move place).Within reads' assigns' := by
  induction within with
  | var h => exact .var (read _ h)
  | shared _ ih =>
    rw [Ref.move, moveAll_eq_map]
    exact .shared (List.forall_mem_map.2 ih)
  | located h => exact .located (List.forall_mem_map.2 fun w mem =>
      ⟨read w (h w mem).1, assign w (h w mem).1 (h w mem).2⟩)

/-- **What the readers can get at is the least that covers them**, when all of it is allocated. -/
theorem Covers.least {bar j v : ℕ} {c : View F} {ls : List (Layer F)} {all : ℕ → ℕ → Prop}
    (covers : Covers bar c ls all)
    (allocated : ∀ j v, Gets bar c ls j v → v < (c.reader bar ls j).next)
    (got : Gets bar c ls j v) : all j v :=
  have gets := Gets.covers bar c ls
  (Covers.gets (reached := fun j v => all j v ∧ Gets bar c ls j v) ⟨fun j le =>
      ⟨fun r mem => ((covers.closed j le).regs r mem).and ((gets.closed j le).regs r mem),
        fun k r found => ((covers.closed j le).kept k r found).and ((gets.closed j le).kept k r found),
        fun v r h lt found => ((covers.closed j le).store v r h.1 lt found).and (h.2.within found)⟩,
      fun j e at_j v h lt => ⟨covers.newer j e at_j v h.1 lt, gets.newer j e at_j v h.2 lt⟩⟩
    (fun j v h => allocated j v h.2) got).1

/-- What is asked of a collection, reader by reader. -/
theorem CollectedLayers.readers {bar bar' : ℕ} {c c' : View F} {ls ls' : List (Layer F)}
    (collected : CollectedLayers stays place bar bar' reached c c' ls ls') :
    ∃ all : ℕ → ℕ → Prop, (∀ v, reached v → all 0 v) ∧ Covers bar c ls all ∧
      ls'.length = ls.length ∧ (∀ j ≤ ls.length, (∀ v, all j v → stays v) ∧
        View.Moved (all j) place (c.reader bar ls j) (c'.reader bar' ls' j)) ∧
      ∀ j < ls.length, ∀ v, stays v →
        (v < (c.reader bar ls (j + 1)).next ↔ place v < (c'.reader bar' ls' (j + 1)).next) := by
  induction collected with
  | @last reached _ _ staying closed moved =>
    exact ⟨fun _ => reached, fun _ => id, ⟨fun _ _ => closed, nofun⟩, rfl,
      fun _ _ => ⟨staying, moved⟩, nofun⟩
  | @more reached _ c c' e e' older older' staying closed moved up _ layer _ ih =>
    obtain ⟨all, first, covers, length, readers, levels⟩ := ih
    refine ⟨fun | 0 => reached | j + 1 => all j, fun _ => id, ⟨fun
        | 0, _ => closed
        | j + 1, le => covers.closed j (Nat.le_of_succ_le_succ le), fun
        | 0, _, rfl, v, h, lt => first v (up v h lt)
        | j + 1, e, at_j, v, h, lt => covers.newer j e at_j v h lt⟩, congrArg Nat.succ length, fun
        | 0, _ => ⟨staying, moved⟩
        | j + 1, le => readers j (Nat.le_of_succ_le_succ le), fun
        | 0, _, v, stay => ?_
        | j + 1, lt, v, stay => levels j (Nat.lt_of_succ_lt_succ lt) v stay⟩
    show v < ((c.returned e (max e.own bar)).reader bar older 0).next ↔
      place v < ((c'.returned e' (max e'.own bar')).reader bar' older' 0).next
    rw [View.reader_zero, View.reader_zero]
    exact layer.level v stay

/-- **After a collection a reader can get at no more than the places of what it could get at.** There
it finds what it found before, moved. -/
theorem Layered.Collected.reach (collected : l.Collected l' stays reached place)
    (allocated : l.Allocated) : l'.layers.length = l.layers.length ∧
      (∀ j v, l.InReach j v → stays v ∧ place v < (l'.reader j).next ∧
        (l'.reader j).store (place v) = ((l.reader j).store v).map (Ref.move place)) ∧
      ∀ j p, l'.InReach j p → ∃ v, l.InReach j v ∧ place v = p := by
  obtain ⟨all, _, covers, length, readers, levels⟩ := collected.readers.readers
  have gets := Gets.covers l.bar l.toView l.layers
  have known {j v : ℕ} (got : l.InReach j v) : all j v := covers.least allocated got
  have there {j v : ℕ} (got : l.InReach j v) : place v < (l'.reader j).next := by
    have stay := (readers j got.inside).1 v (known got)
    have lt := allocated j v got
    cases j with
    | zero =>
      rw [Layered.reader, View.reader_zero] at lt ⊢
      exact collected.room v stay lt
    | succ j => exact (levels j got.inside v stay).1 lt
  refine ⟨length, fun j v got => ⟨(readers j got.inside).1 v (known got), there got,
    (readers j got.inside).2.store v (known got) (allocated j v got)⟩, fun j p got => ?_⟩
  refine Covers.gets (reached := fun j p => ∃ v, l.InReach j v ∧ place v = p)
    ⟨fun j le => ?_, fun j e at_j p => ?_⟩ (fun j p => ?_) got
  · have le : j ≤ l.layers.length := length ▸ le
    have moved := (readers j le).2
    have image {r : Ref F} (within : r.Within (l.InReach j) (l.InReach j)) :
        (r.move place).Within (fun p => ∃ v, l.InReach j v ∧ place v = p)
          fun p => ∃ v, l.InReach j v ∧ place v = p :=
      within.move (fun v got => ⟨v, got, rfl⟩) fun v got _ => ⟨v, got, rfl⟩
    refine ⟨fun r mem => ?_, fun k r found => ?_, ?_⟩
    · rw [moved.regs] at mem
      obtain ⟨s, held, rfl⟩ := List.mem_map.1 mem
      exact image ((gets.closed j le).regs s held)
    · rw [moved.kept] at found
      obtain ⟨s, held, rfl⟩ := Option.map_eq_some_iff.1 found
      exact image ((gets.closed j le).kept k s held)
    · rintro _ r ⟨v, got, rfl⟩ _ found
      rw [moved.store v (known got) (allocated j v got)] at found
      obtain ⟨s, held, rfl⟩ := Option.map_eq_some_iff.1 found
      exact image (got.within held)
  · rintro ⟨v, got, rfl⟩ lt
    have inside : j < l.layers.length := length ▸ (List.getElem?_eq_some_iff.1 at_j).1
    have level := (levels j inside v ((readers j got.inside).1 v (known got))).2 (by
      rw [View.reader_succ at_j]
      exact lt)
    have at_j := List.getElem?_eq_getElem inside
    refine ⟨v, gets.newer j _ at_j v got ?_, rfl⟩
    rwa [View.reader_succ at_j] at level
  · rintro ⟨v, got, rfl⟩
    exact there got

theorem Layered.Collected.allocated (collected : l.Collected l' stays reached place)
    (allocated : l.Allocated) : l'.Allocated := fun j p got' =>
  have ⟨_, moved, only⟩ := collected.reach allocated
  have ⟨v, got, eq⟩ := only j p got'
  eq ▸ (moved j v got).2.1

end Collected

/-! ## All through a run -/

section Run

variable {m : Late F} {op : Op F}

theorem Late.Noted.inOrder (noted : m.Noted) : m.layered.InOrder :=
  ⟨(congrArg (fun owns => (m.next :: owns).Pairwise fun a b => b ≤ a)
      (own_layersOf noted.length)).mpr noted.own, noted.bar, low_layersOf noted.takenBack_low⟩

/-- **All that a reader can get at is allocated after an operation, if it was before**, whatever the
operation stores for good. -/
theorem Late.Noted.allocated_step (noted : m.Noted) (allocated : m.layered.Allocated) (op : Op F) :
    (m.step op).layered.Allocated := by
  rw [← (Late.layered_step noted op).2]
  by_cases controls : op.Controls
  · obtain ⟨_, same, _⟩ := noted.inOrder.control controls
    exact same.allocated noted.inOrder allocated
  · exact fun _ _ got => (allocated.reach_free noted.inOrder controls got).1

/-- **So it is all through a run with collections.** Following variables need not end. -/
theorem Late.Run.allocated {m n : Late F} {ops rest : List (Op F)} {out : List (Out F)}
    (run : m.Run ops out n rest) (noted : m.Noted) (allocated : m.layered.Allocated) :
    n.layered.Allocated := by
  induction run with
  | done => exact allocated
  | step _ ih => exact ih (noted.step _) (noted.allocated_step allocated _)
  | forget _ forgotten _ ih =>
    exact ih (noted.forgotten forgotten)
      ((noted.layered_forgotten forgotten).sameReaders.allocated noted.inOrder allocated)
  | collect collected noted' _ ih => exact ih noted' (collected.allocated allocated)
  | higher le _ ih =>
    exact ih (noted.higher le) ((Layered.sameReaders_higher _ le).allocated noted.inOrder allocated)

/-- In every state that a program comes to from the start. -/
theorem Late.allocated_after (rule : Rule F) (ops : List (Op F)) :
    (Late.after {rule := rule} ops).layered.Allocated :=
  (Late.Run.of_run _ ops []).allocated .empty (Late.allocated_empty rule)

end Run

end Mettapedia.Machines.AssignableArguments
