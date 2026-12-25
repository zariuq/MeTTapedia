module

public import Mettapedia.Machines.AssignableArguments.JointMove
public import Mettapedia.Machines.AssignableArguments.ReadersAfter

/-!
# Which changes a retry takes back, said of the program

The machine that decides at the retry goes by marks, numbers and notes (`takenBack`). These are what
it keeps of its past. Here the same is said of the past itself. An operation is named by its place in
the program, counted from 0, and only those stores for good count that raise the bar.

The retry at the place `T` takes back the change that the operation at `t` made to the variable `v`
(`Late.TakesBack`) when three things hold.
* The change was made since the save of the retried alternative, and it is one that a retry may undo.
* It still stands: no alternative that was open at `t` has been retried since (`Stands`).
* `v` was known to the retried alternative, that is, it was there at the save. Or it was there at a
  store for good before `t`. Or it was known to another alternative that was open at `t` and still is
  at a store for good after `t`.

What follows from this:
* `Late.retry_sets_back`: **such a variable gets back what it held before the first of these changes,
  and any other one keeps what it holds** (`Late.SetsBack`).
* `Late.undone_writes`: so what was there at the save holds again what it held then, if nothing has
  assigned it for good since.
* `Late.holds_at_retry`: and a term that was linked for good since the save keeps what its variables
  held at the store, if nothing has assigned them for good since, and no retry since the store takes
  back a change that was made before it.
* `Late.Run.moved`: whatever was collected on the way, all that the computation can still read is the
  image of what it would read without a collection, under one renaming in the old order.
* `Late.Run.after_retry`: both together. This is what an alternative finds after its retry, in a run
  with collections.

The second and the third are cases of one law on two moments of a run, with any number of retries in
between (`Late.holds_again`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u v

variable {F : Type u}

/-! ## The past of a machine -/

/-- The machine before the operation at the place `t`. -/
def Late.before (m : Late F) (ops : List (Op F)) (t : ℕ) : Late F := m.after (ops.take t)

/-- **When the alternatives were saved** that are open before the operation at `t`, newest first. -/
def openSince (ops : List (Op F)) : ℕ → List ℕ
  | 0 => []
  | t + 1 => match ops[t]? with
    | some .save => t :: openSince ops t
    | some .retry => (openSince ops t).tail
    | some (.cut n) => (openSince ops t).drop n
    | _ => openSince ops t

/-- The operation at `u` stores a value for good that raises the bar. -/
def Late.RaisesAt (m : Late F) (ops : List (Op F)) (u : ℕ) : Prop :=
  ∃ op, ops[u]? = some op ∧ (m.before ops u).raises op = true

/-- **What was done at `t` still stands before the operation at `x`**: every alternative that was
retried in between was saved after it. -/
def Stands (ops : List (Op F)) (t x : ℕ) : Prop :=
  ∀ r < x, t < r → ops[r]? = some .retry → ∀ s ∈ (openSince ops r).head?, t < s

/-- **The retry at `T`, of the alternative that was saved at `s`, takes back the change of `v` that
was made at `t`.** -/
structure Late.TakesBack (m : Late F) (ops : List (Op F)) (T s v t : ℕ) : Prop where
  /-- It was made since the save. -/
  since : s < t ∧ t < T
  /-- A retry may undo it. -/
  change : ∃ op, ops[t]? = some op ∧ written (m.before ops t).toState op = some (v, true)
  /-- It still stands. -/
  stands : Stands ops t T
  /-- The retried alternative knew the variable. Or it was there at a store for good before the
  change (`Late.lt_bar_iff`). Or another alternative knew it that was open at the change, and still is
  at a store for good after it. -/
  known : v < (m.before ops s).next ∨ v < (m.before ops t).bar ∨
    ∃ u < T, t < u ∧ m.RaisesAt ops u ∧ ∃ s' ∈ openSince ops u, s' < t ∧ v < (m.before ops s').next

/-- **The retry at `T` sets `v` back to `t`**: to the first change that it takes back, or if there is
none to `T` itself. -/
def Late.SetsBack (m : Late F) (ops : List (Op F)) (T s v t : ℕ) : Prop :=
  IsLeast {t | m.TakesBack ops T s v t ∨ t = T} t

section Past

variable {m : Late F} {ops : List (Op F)} {op : Op F} {s s' t u v T : ℕ}

theorem Late.before_succ (at_t : ops[t]? = some op) :
    m.before ops (t + 1) = (m.before ops t).step op := by
  show (ops.take (t + 1)).foldl _ m = _
  rw [List.take_add_one, at_t, List.foldl_append]
  rfl

theorem openSince_sorted (ops : List (Op F)) :
    ∀ t, (t :: openSince ops t).Pairwise fun a b => b < a
  | 0 => List.pairwise_singleton ..
  | t + 1 => by
    have before := openSince_sorted ops t
    obtain ⟨below, sorted⟩ := List.pairwise_cons.1 before
    have later : ∀ s ∈ openSince ops t, s < t + 1 := fun s mem => Nat.lt_succ_of_lt (below s mem)
    rw [openSince]
    split
    · exact List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨Nat.lt_succ_self t, later⟩, before⟩
    · exact List.pairwise_cons.2 ⟨fun s mem => later s (List.mem_of_mem_tail mem), sorted.tail⟩
    · exact List.pairwise_cons.2 ⟨fun s mem => later s (List.mem_of_mem_drop mem), sorted.drop⟩
    · exact List.pairwise_cons.2 ⟨later, sorted⟩

theorem openSince_succ (mem : s ∈ openSince ops (t + 1)) :
    s = t ∧ ops[t]? = some .save ∨ s ∈ openSince ops t := by
  rw [openSince] at mem
  split at mem
  · next at_t => exact (List.mem_cons.1 mem).imp_left fun eq => ⟨eq, at_t⟩
  · exact .inr (List.mem_of_mem_tail mem)
  · exact .inr (List.mem_of_mem_drop mem)
  · exact .inr mem

/-- An alternative that is open was open ever since its save. -/
theorem openSince_since (mem : s ∈ openSince ops T) (lt : s < u) (le : u ≤ T) :
    s ∈ openSince ops u := by
  induction T, le using Nat.le_induction with
  | base => exact mem
  | succ T le ih =>
    exact ih ((openSince_succ mem).resolve_left fun ⟨eq, _⟩ => Nat.not_le.2 lt (eq ▸ le))

theorem openSince_save (mem : s ∈ openSince ops T) : ops[s]? = some .save := by
  induction T with
  | zero => cases mem
  | succ T ih => exact (openSince_succ mem).elim (fun ⟨eq, at_T⟩ => eq ▸ at_T) ih

/-- A save writes nothing. -/
theorem openSince_ne {c : State F} {wrote : ℕ × Bool} (mem : s ∈ openSince ops T)
    (at_t : ops[t]? = some op) (writes : written c op = some wrote) : s ≠ t := by
  rintro rfl
  obtain rfl := Option.some.inj ((openSince_save mem).symm.trans at_t)
  cases writes

/-- The next retry takes the newest alternative. -/
theorem openSince_newest (mem : s ∈ openSince ops t) (head : s' ∈ (openSince ops t).head?) :
    s ≤ s' := by
  have sorted := (List.pairwise_cons.1 (openSince_sorted ops t)).2
  obtain ⟨rest, saves⟩ := List.head?_eq_some_iff.1 head
  rw [saves] at mem sorted
  exact (List.mem_cons.1 mem).elim (·.le) fun mem => ((List.pairwise_cons.1 sorted).1 s mem).le

theorem stands_succ (lt : t < T) : Stands ops t (T + 1) ↔
    Stands ops t T ∧ (ops[T]? = some .retry → ∀ s ∈ (openSince ops T).head?, t < s) := by
  refine ⟨fun stands => ⟨fun r at_r => stands r (Nat.lt_succ_of_lt at_r),
    stands T (Nat.lt_succ_self T) lt⟩, fun ⟨stands, last⟩ r at_r after retry => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 at_r with at_r | rfl
  · exact stands r at_r after retry
  · exact last retry

/-- The numbers of the open alternatives are the frontiers at their saves. -/
theorem Late.own_before (own : m.own = []) : ∀ {t : ℕ}, t ≤ ops.length →
    (m.before ops t).own = (openSince ops t).map fun s => (m.before ops s).next
  | 0, _ => own
  | t + 1, inside => by
    have before := Late.own_before own (Nat.le_of_succ_le inside)
    have at_t := List.getElem?_eq_getElem (Nat.lt_of_succ_le inside)
    generalize ops[t] = op at at_t
    rw [Late.before_succ at_t, openSince, at_t]
    cases op with
    | save => exact congrArg (_ :: ·) before
    | retry => exact (congrArg List.tail before).trans List.map_tail.symm
    | cut n => exact (congrArg (List.drop n) before).trans List.map_drop.symm
    | _ => exact before

/-- The frontier goes no lower than it was at the save of an open alternative. -/
theorem Late.Noted.next_le (noted : m.Noted) (own : m.own = []) (inside : T ≤ ops.length)
    (mem : s ∈ openSince ops T) (le : s ≤ t) (le' : t ≤ T) :
    (m.before ops s).next ≤ (m.before ops t).next := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact Nat.le_refl _
  · refine (noted.after (ops.take t)).own_le ?_
    show _ ∈ (m.before ops t).own
    rw [Late.own_before own (le'.trans inside)]
    exact List.mem_map_of_mem (openSince_since mem lt le')

/-! ### What lies below the bar -/

theorem Late.Noted.bar_mono (noted : m.Noted) (le : t ≤ u) (inside : u ≤ ops.length) :
    (m.before ops t).bar ≤ (m.before ops u).bar := by
  induction u, le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ u _ ih =>
    rw [Late.before_succ (List.getElem?_eq_getElem (Nat.lt_of_succ_le inside))]
    exact (ih (Nat.le_of_succ_le inside)).trans ((noted.after _).toNested.bar_le _)

theorem Late.RaisesAt.next_le (raises : m.RaisesAt ops t) (noted : m.Noted) (lt : t < u)
    (inside : u ≤ ops.length) : (m.before ops t).next ≤ (m.before ops u).bar := by
  obtain ⟨op, at_t, raises⟩ := raises
  have bar : (m.before ops (t + 1)).bar = (m.before ops t).next := by
    rw [Late.before_succ at_t]
    exact Machine.bar_raised raises
  exact bar ▸ noted.bar_mono lt inside

theorem Late.lt_bar (le : t ≤ u) (inside : u ≤ ops.length) (lt : v < (m.before ops u).bar) :
    v < (m.before ops t).bar ∨
      ∃ x, t ≤ x ∧ x < u ∧ m.RaisesAt ops x ∧ v < (m.before ops x).next := by
  induction u, le using Nat.le_induction with
  | base => exact .inl lt
  | succ u le ih =>
    have at_u := List.getElem?_eq_getElem (Nat.lt_of_succ_le inside)
    rw [Late.before_succ at_u] at lt
    cases raises : (m.before ops u).raises ops[u] with
    | true =>
      exact .inr ⟨u, le, Nat.lt_succ_self u, ⟨_, at_u, raises⟩, Machine.bar_raised raises ▸ lt⟩
    | false =>
      exact (ih (Nat.le_of_succ_le inside) (Machine.bar_stays raises ▸ lt)).imp_right
        fun ⟨x, le, lt, rest⟩ => ⟨x, le, Nat.lt_succ_of_lt lt, rest⟩

/-- **What lies below the bar was there at a store for good**, one of this program or one before. -/
theorem Late.lt_bar_iff (noted : m.Noted) (inside : t ≤ ops.length) : v < (m.before ops t).bar ↔
    v < m.bar ∨ ∃ x < t, m.RaisesAt ops x ∧ v < (m.before ops x).next := by
  constructor
  · exact fun lt => (Late.lt_bar (Nat.zero_le t) inside lt).imp_right
      fun ⟨x, _, rest⟩ => ⟨x, rest⟩
  · rintro (lt | ⟨x, before, raises, lt⟩)
    · exact lt.trans_le (noted.bar_mono (t := 0) (Nat.zero_le t) inside)
    · exact lt.trans_le (raises.next_le noted before inside)

end Past

/-! ## What the layers give back -/

/-- **What `f` gives at the first number in `S`**, if there is one. -/
inductive AtFirst {α : Type v} (f : ℕ → α) (S : Set ℕ) : Option α → Prop
  | none : (∀ t, t ∉ S) → AtFirst f S none
  | some {t : ℕ} : IsLeast S t → AtFirst f S (some (f t))

section AtFirst

variable {α : Type v} {f : ℕ → α} {S S' : Set ℕ} {x y : Option α} {a : ℕ}

theorem AtFirst.congr (first : AtFirst f S x) (same : ∀ t, t ∈ S ↔ t ∈ S') : AtFirst f S' x :=
  Set.ext same ▸ first

/-- The first number is the first one below `a`, or if there is none the first one from `a` on. -/
theorem AtFirst.or (below : AtFirst f {t | t < a ∧ t ∈ S} x)
    (above : AtFirst f {t | a ≤ t ∧ t ∈ S} y) : AtFirst f S (x.or y) := by
  cases below with
  | some least =>
    exact .some ⟨least.1.2, fun t mem => (Nat.lt_or_ge t a).elim (fun lt => least.2 ⟨lt, mem⟩)
      least.1.1.le.trans⟩
  | none none => cases above with
    | some least =>
      exact .some ⟨least.1.2, fun t mem => least.2 ⟨Nat.not_lt.1 fun lt => none t ⟨lt, mem⟩, mem⟩⟩
    | none none' =>
      exact .none fun t mem => (Nat.lt_or_ge t a).elim (fun lt => none t ⟨lt, mem⟩)
        fun ge => none' t ⟨ge, mem⟩

end AtFirst

/-- The layer `e` belongs to the alternative that was saved at `s`. Of the changes made before `top`
it gives back what stood before the first one that a retry of this alternative at `T` takes back. -/
structure Late.Gives (m : Late F) (ops : List (Op F)) (T top s : ℕ) (e : Layer F) : Prop where
  regs : e.regs = (m.before ops s).regs
  own : e.own = (m.before ops s).next
  back : ∀ v, AtFirst (fun t => (m.before ops t).heap.store v)
    {t | t < top ∧ m.TakesBack ops T s v t} (e.back v)

/-- The same of each open alternative. The changes that belong to one end where the next newer one
was saved. -/
inductive Late.GiveBack (m : Late F) (ops : List (Op F)) (T : ℕ) :
    ℕ → List ℕ → List (Layer F) → Prop
  | nil {top : ℕ} : GiveBack m ops T top [] []
  | cons {top s : ℕ} {e : Layer F} {saves : List ℕ} {ls : List (Layer F)} :
      m.Gives ops T top s e → GiveBack m ops T s saves ls → GiveBack m ops T top (s :: saves) (e :: ls)

section Layers

variable {m : Late F} {ops : List (Op F)} {s t v w T T' top top' : ℕ} {saves : List ℕ}
  {e : Layer F} {ls : List (Layer F)}

theorem Late.Gives.congr (gives : m.Gives ops T top s e) (same : ∀ v t,
    (t < top ∧ m.TakesBack ops T s v t) ↔ (t < top' ∧ m.TakesBack ops T' s v t)) :
    m.Gives ops T' top' s e :=
  ⟨gives.regs, gives.own, fun v => (gives.back v).congr (same v)⟩

/-- After one more operation the same changes are taken back, if `s` is the newest open alternative
that was saved before the change, and none that was open then is retried now. -/
theorem Late.takesBack_succ (noted : m.Noted) (own : m.own = []) (inside : T < ops.length)
    (lt : t < T) (retried : ops[T]? = some .retry → ∀ s' ∈ (openSince ops T).head?, t < s')
    (mem : s ∈ openSince ops T) (newest : ∀ s' ∈ openSince ops T, s' < t → s' ≤ s) :
    m.TakesBack ops T s v t ↔ m.TakesBack ops (T + 1) s v t := by
  constructor
  · exact fun ⟨since, change, stands, known⟩ => ⟨⟨since.1, Nat.lt_succ_of_lt lt⟩, change,
      (stands_succ lt).2 ⟨stands, retried⟩,
      known.imp_right (.imp_right fun ⟨u, at_u, rest⟩ => ⟨u, Nat.lt_succ_of_lt at_u, rest⟩)⟩
  · rintro ⟨since, change, stands, known⟩
    refine ⟨⟨since.1, lt⟩, change, ((stands_succ lt).1 stands).1, ?_⟩
    rcases known with known | known | ⟨u, at_u, after, raises, s', mem', before, known⟩
    · exact .inl known
    · exact .inr (.inl known)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 at_u with at_u | rfl
      · exact .inr (.inr ⟨u, at_u, after, raises, s', mem', before, known⟩)
      · exact .inl (known.trans_le (noted.next_le own inside.le mem' (newest s' mem' before)
          (since.1.le.trans lt.le)))

theorem Late.GiveBack.later (gives : m.GiveBack ops T top saves ls) (noted : m.Noted)
    (own : m.own = []) (inside : T < ops.length) (le : top ≤ T)
    (retried : ops[T]? = some .retry → ∀ s' ∈ (openSince ops T).head?, top ≤ s')
    (sorted : (top :: saves).Pairwise fun a b => b < a)
    (all : ∀ s ∈ openSince ops T, s < top → s ∈ saves) (sub : ∀ s ∈ saves, s ∈ openSince ops T) :
    m.GiveBack ops (T + 1) top saves ls := by
  induction gives with
  | nil => exact .nil
  | @cons top s e saves ls here _ ih =>
    obtain ⟨below, sorted⟩ := List.pairwise_cons.1 sorted
    have first := (List.pairwise_cons.1 sorted).1
    have lt := below s (.head _)
    refine .cons (here.congr fun v t => and_congr_right fun at_t =>
      Late.takesBack_succ noted own inside (at_t.trans_le le)
        (fun retry s' head => at_t.trans_le (retried retry s' head)) (sub s (.head _))
        fun s' mem before => ?_)
      (ih (lt.le.trans le) (fun retry s' head => lt.le.trans (retried retry s' head)) sorted
        (fun s' mem before => ?_) fun s' mem => sub s' (.tail _ mem))
    · exact (List.mem_cons.1 (all s' mem (before.trans at_t))).elim (·.le) fun mem => (first s' mem).le
    · exact (List.mem_cons.1 (all s' mem (before.trans lt))).resolve_left before.ne

/-- The changes of the newest alternative may as well end later, when nothing more is taken back. -/
theorem Late.GiveBack.widen (gives : m.GiveBack ops T top saves ls) (le : top ≤ top')
    (none : ∀ s ∈ saves.head?, ∀ v t, m.TakesBack ops T s v t → t < top) :
    m.GiveBack ops T top' saves ls := by
  cases gives with
  | nil => exact .nil
  | cons here rest =>
    exact .cons (here.congr fun v t =>
      ⟨fun h => ⟨h.1.trans_le le, h.2⟩, fun h => ⟨none _ rfl v t h.2, h.2⟩⟩) rest

/-- **An undoable write to `w`** is a change that the newest alternative takes back, if `w` lies
below its bound. -/
theorem Late.GiveBack.record (gives : m.GiveBack ops (T + 1) T saves ls)
    (sorted : (T :: saves).Pairwise fun a b => b < a)
    (wrote : ∃ op, ops[T]? = some op ∧ written (m.before ops T).toState op = some (w, true)) :
    m.GiveBack ops (T + 1) (T + 1) saves
      (record (m.before ops T).bar w ((m.before ops T).heap.store w) ls) := by
  cases gives with
  | nil => exact .nil
  | @cons _ s e _ _ here rest =>
    refine .cons ⟨here.regs, here.own, fun v => AtFirst.or (a := T)
      ((here.back v).congr fun t => ⟨fun h => ⟨h.1, Nat.lt_succ_of_lt h.1, h.2⟩,
        fun h => ⟨h.1, h.2.2⟩⟩) ?_⟩ rest
    have last : m.TakesBack ops (T + 1) s v T ↔ v = w ∧ w < max e.own (m.before ops T).bar := by
      rw [here.own, lt_max_iff]
      obtain ⟨op, at_T, wrote⟩ := wrote
      constructor
      · rintro ⟨_, ⟨op', at_T', wrote'⟩, _, known⟩
        obtain rfl := Option.some.inj (at_T.symm.trans at_T')
        obtain rfl : w = v := congrArg Prod.fst (Option.some.inj (wrote.symm.trans wrote'))
        exact ⟨rfl, known.imp_right (·.resolve_right fun ⟨u, at_u, after, _⟩ =>
          Nat.not_lt.2 (Nat.le_of_lt_succ at_u) after)⟩
      · rintro ⟨rfl, known⟩
        exact ⟨⟨(List.pairwise_cons.1 sorted).1 s (.head _), Nat.lt_succ_self T⟩, ⟨op, at_T, wrote⟩,
          fun r at_r after => absurd after (Nat.not_lt.2 (Nat.le_of_lt_succ at_r)),
          known.imp_right .inl⟩
    have only {t : ℕ} (mem : T ≤ t ∧ t < T + 1 ∧ m.TakesBack ops (T + 1) s v t) :
        t = T ∧ v = w ∧ w < max e.own (m.before ops T).bar := by
      obtain rfl : t = T := Nat.le_antisymm (Nat.le_of_lt_succ mem.2.1) mem.1
      exact ⟨rfl, last.1 mem.2.2⟩
    split
    · next h =>
      obtain rfl := h.1
      exact .some ⟨⟨Nat.le_refl T, Nat.lt_succ_self T, last.2 h⟩, fun t mem => mem.1⟩
    · next h => exact .none fun t mem => h (only mem).2

/-- **A cut** leaves the changes of the newest alternative to the next one, which takes back those
whose variable lies below its bound. -/
theorem Late.GiveBack.cut (gives : m.GiveBack ops (T + 1) (T + 1) saves ls) (noted : m.Noted)
    (own : m.own = []) (inside : T < ops.length) (sorted : saves.Pairwise fun a b => b < a)
    (sub : ∀ s ∈ saves, s ∈ openSince ops T) : m.GiveBack ops (T + 1) (T + 1) saves.tail
      (cutNewest true (m.before ops (T + 1)).bar ls) := by
  cases gives with
  | nil => exact .nil
  | @cons _ s e _ _ here rest => cases rest with
    | nil => exact .nil
    | @cons _ s₁ e₁ saves ls below rest =>
      refine .cons ⟨below.regs, below.own, fun v => ?_⟩ rest
      have older : s₁ < s := (List.pairwise_cons.1 sorted).1 s₁ (.head _)
      have mem := sub s (.head _)
      have mem₁ := sub s₁ (.tail _ (.head _))
      have before := (List.pairwise_cons.1 (openSince_sorted ops T)).1 s mem
      -- All that the next one takes back lies below its bound.
      have bound {t : ℕ} (taken : m.TakesBack ops (T + 1) s₁ v t) :
          v < max e₁.own (m.before ops (T + 1)).bar := by
        rw [below.own, lt_max_iff]
        refine taken.known.imp_right fun known => ?_
        rcases known with known | ⟨u, at_u, _, raises, s', mem', _, known⟩
        · exact known.trans_le (noted.bar_mono taken.since.2.le inside)
        · exact known.trans_le ((noted.next_le own ((Nat.le_of_lt_succ at_u).trans inside.le) mem'
            ((List.pairwise_cons.1 (openSince_sorted ops u)).1 s' mem').le (Nat.le_refl u)).trans
              (raises.next_le noted at_u inside))
      -- Of the changes since the save of the newest one it takes back the same ones below this bound.
      have newer {t : ℕ} (since : s < t) : m.TakesBack ops (T + 1) s₁ v t ↔
          m.TakesBack ops (T + 1) s v t ∧ v < max e₁.own (m.before ops (T + 1)).bar := by
        constructor
        · exact fun taken => ⟨⟨⟨since, taken.since.2⟩, taken.change, taken.stands,
            taken.known.imp_left (·.trans_le (noted.next_le own inside.le mem₁ older.le before.le))⟩,
            bound taken⟩
        · rintro ⟨⟨⟨_, at_t⟩, change, stands, known⟩, lt⟩
          refine ⟨⟨older.trans since, at_t⟩, change, stands, ?_⟩
          rcases known with known | known
          · rw [below.own, lt_max_iff] at lt
            refine lt.imp_right fun lt => ?_
            refine (Late.lt_bar at_t.le inside lt).imp_right fun ⟨x, le, at_x, raises, _⟩ => ?_
            rcases Nat.eq_or_lt_of_le le with rfl | after
            · obtain ⟨op, at_t, wrote⟩ := change
              obtain ⟨op', at_t', raises⟩ := raises
              obtain rfl := Option.some.inj (at_t.symm.trans at_t')
              obtain ⟨_, stores⟩ := Rule.stores_of_raises raises
              exact (written_of_stores stores wrote).elim
            · exact ⟨x, at_x, after, raises, s,
                openSince_since mem (since.trans after) (Nat.le_of_lt_succ at_x), since, known⟩
          · exact .inr known
      show AtFirst _ _ (if true = true ∧ max e₁.own (m.before ops (T + 1)).bar ≤ v then none
        else (e₁.back v).or (e.back v))
      split
      · next high =>
        exact .none fun t mem => Nat.not_lt.2 high.2 (bound mem.2)
      · next low =>
        have low := Nat.not_le.1 fun high => low ⟨rfl, high⟩
        refine AtFirst.or (a := s)
          ((below.back v).congr fun t => ⟨fun h => ⟨h.1, h.1.trans (Nat.lt_succ_of_lt before), h.2⟩,
            fun h => ⟨h.1, h.2.2⟩⟩)
          ((here.back v).congr fun t => ⟨fun h => ⟨h.2.since.1.le, h.1, (newer h.2.since.1).2
            ⟨h.2, low⟩⟩, fun h => ⟨h.2.1, ((newer ?_).1 h.2.2).1⟩⟩)
        obtain ⟨op, at_t, wrote⟩ := h.2.2.change
        exact Nat.lt_of_le_of_ne h.1 (openSince_ne mem at_t wrote)

theorem Late.GiveBack.cuts (noted : m.Noted) (own : m.own = []) (inside : T < ops.length) (n : ℕ)
    {saves : List ℕ} {ls : List (Layer F)} (gives : m.GiveBack ops (T + 1) (T + 1) saves ls)
    (sorted : saves.Pairwise fun a b => b < a) (sub : ∀ s ∈ saves, s ∈ openSince ops T) :
    m.GiveBack ops (T + 1) (T + 1) (saves.drop n)
      ((cutNewest true (m.before ops (T + 1)).bar)^[n] ls) := by
  induction n generalizing saves ls with
  | zero => exact gives
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← List.drop_tail]
    exact ih (gives.cut noted own inside sorted sub) sorted.tail
      fun s mem => sub s (List.mem_of_mem_tail mem)

/-- **Each open alternative gives back what stood before the first of the changes that its retry
would take back**, if it came now. -/
theorem Late.gives_back (noted : m.Noted) (live : m.live = []) : ∀ {T : ℕ}, T ≤ ops.length →
    m.GiveBack ops T T (openSince ops T) (m.before ops T).layered.layers
  | 0, _ => by
    rw [show (m.before ops 0).layered.layers = [] from Late.layered_layers live]
    exact .nil
  | T + 1, inside => by
    have own : m.own = [] :=
      List.length_eq_zero_iff.1 (noted.length.trans (congrArg List.length live))
    have lt := Nat.lt_of_succ_le inside
    have before := Late.gives_back noted live lt.le
    have sorted := openSince_sorted ops T
    have at_T := List.getElem?_eq_getElem lt
    generalize ops[T] = op at at_T
    -- Only an undoable write adds a change.
    have still (none : ∀ w, written (m.before ops T).toState op ≠ some (w, true)) {s v t : ℕ}
        (taken : m.TakesBack ops (T + 1) s v t) : t < T := by
      refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ taken.since.2) ?_
      rintro rfl
      obtain ⟨op', at_t, wrote⟩ := taken.change
      obtain rfl := Option.some.inj (at_T.symm.trans at_t)
      exact none v wrote
    have later (other : op ≠ .retry) :
        m.GiveBack ops (T + 1) T (openSince ops T) (m.before ops T).layered.layers :=
      before.later noted own lt (Nat.le_refl T)
        (fun retry => (other (Option.some.inj (at_T.symm.trans retry))).elim) sorted
        (fun _ mem _ => mem) fun _ => id
    have step : (m.before ops (T + 1)).layered = (m.before ops T).layered.step op :=
      (congrArg Late.layered (Late.before_succ at_T)).trans
        (Late.layered_step (noted.after _) op).2.symm
    rw [step]
    by_cases controls : op.Controls
    · cases op with
      | save =>
        rw [openSince, at_T]
        exact .cons ⟨rfl, rfl, fun v => .none fun t mem =>
          Nat.not_lt.2 (Nat.le_of_lt_succ mem.1) mem.2.since.1⟩ (later nofun)
      | cut n =>
        have bar : (m.before ops (T + 1)).bar = (m.before ops T).bar := by
          rw [Late.before_succ at_T]
          exact Machine.bar_stays (op := .cut n) (Rule.raises_of_none rfl)
        have cuts := ((later nofun).widen (Nat.le_succ T) fun s _ v t => still nofun).cuts noted own
          lt n (List.pairwise_cons.1 sorted).2 fun _ => id
        rw [bar] at cuts
        rw [openSince, at_T]
        exact cuts
      | retry =>
        rcases saves : openSince ops T with _ | ⟨s, older⟩ <;> rw [saves] at before sorted <;>
          generalize layers : (m.before ops T).layered.layers = ls at before <;>
          rw [openSince, at_T, saves]
        · cases before
          have none : ((m.before ops T).layered.step .retry).layers = [] := by
            simp only [Layered.step, layers]
          rw [none]
          exact .nil
        · cases before with | @cons _ _ e _ ls here rest =>
          have head : s ∈ (openSince ops T).head? := saves ▸ rfl
          rw [Layered.step_retry layers]
          refine (rest.later noted own lt ((List.pairwise_cons.1 sorted).1 s (.head _)).le
            (fun _ s' mem => ?_) (List.pairwise_cons.1 sorted).2 (fun s' mem before => ?_)
            fun s' mem => saves ▸ .tail _ mem).widen
              ((List.pairwise_cons.1 sorted).1 s (.head _)).le.step
              fun s₁ _ v t taken => taken.stands T (Nat.lt_succ_self T) (still nofun taken) at_T s head
          · exact (Option.some.inj ((Option.mem_def.1 head).symm.trans mem)).le
          · exact (List.mem_cons.1 (saves ▸ mem)).resolve_left before.ne
      | _ => exact controls.elim
    · have other : op ≠ .retry := fun same => controls (same ▸ trivial)
      have same : openSince ops (T + 1) = openSince ops T := by
        rw [openSince, at_T]
        cases op with
        | save | retry | cut => exact (controls trivial).elim
        | _ => rfl
      have recorded : ((m.before ops T).layered.step op).layers =
          (m.before ops T).layered.recorded (written (m.before ops T).toState op) := by
        rw [((m.before ops T).layered.step_of_free controls).2]
        exact congrArg (m.before ops T).layered.recorded
          (written_unseen (m.before ops T).toState [] [] (fun _ => false) op)
      rw [same, recorded]
      rcases wrote : written (m.before ops T).toState op with _ | ⟨w, _ | _⟩
      · exact (later other).widen (Nat.le_succ T) fun s _ v t =>
          still fun w eq => nomatch wrote.symm.trans eq
      · exact (later other).widen (Nat.le_succ T) fun s _ v t =>
          still fun w eq => nomatch wrote.symm.trans eq
      · exact (later other).record sorted ⟨op, at_T, wrote⟩

end Layers

/-! ## What the retry gives back -/

section Retry

variable {m : Late F} {ops : List (Op F)} {op : Op F} {s t u v x T : ℕ} {older : List ℕ}

/-- The retried alternative has a layer. This is what it finds. -/
theorem Late.before_retry (noted : m.Noted) (live : m.live = []) (retry : ops[T]? = some .retry)
    (opened : openSince ops T = s :: older) : ∃ e ls, (m.before ops T).layered.layers = e :: ls ∧
      m.Gives ops T T s e ∧ (m.before ops (T + 1)).toState.view =
        (m.before ops T).layered.returned e (max e.own (m.before ops T).bar) := by
  have gives := Late.gives_back noted live (List.getElem?_eq_some_iff.1 retry).1.le
  rw [opened] at gives
  generalize layers : (m.before ops T).layered.layers = ls at gives
  cases gives with | @cons _ _ e _ ls here _ =>
  refine ⟨e, ls, rfl, here, ?_⟩
  have step := (Late.layered_step (noted.after (ops.take T)) .retry).2
  rw [Late.before_succ retry]
  exact (congrArg (fun l : Layered F => l.toView) step).symm.trans
    (congrArg (fun l : Layered F => l.toView) (Layered.step_retry layers))

/-- The first change that it takes back has none before it. -/
theorem Late.setsBack_iff : m.SetsBack ops T s v t ↔
    (m.TakesBack ops T s v t ∨ t = T) ∧ ∀ t' < t, ¬ m.TakesBack ops T s v t' := by
  refine and_congr_right fun now => ⟨fun least t' lt taken => Nat.not_lt.2 (least (.inl taken)) lt,
    fun none t' mem => ?_⟩
  rcases mem with taken | rfl
  · exact Nat.not_lt.1 fun lt => none t' lt taken
  · exact now.elim (·.since.2.le) (·.le)

open Classical in
theorem Late.exists_setsBack (m : Late F) (ops : List (Op F)) (T s v : ℕ) :
    ∃ t, m.SetsBack ops T s v t :=
  have some : ∃ t, m.TakesBack ops T s v t ∨ t = T := ⟨T, .inr rfl⟩
  ⟨Nat.find some, Nat.find_spec some, fun _ => Nat.find_min' some⟩

/-- **What a variable holds after the retry**: what it held before the first of the changes that the
retry takes back. If there is none, it keeps what it holds. The registers are those of the save, and
the kept values stay. -/
theorem Late.retry_sets_back (noted : m.Noted) (live : m.live = []) (retry : ops[T]? = some .retry)
    (opened : openSince ops T = s :: older) :
    (∀ v t, m.SetsBack ops T s v t →
      (m.before ops (T + 1)).heap.store v = (m.before ops t).heap.store v) ∧
    (m.before ops (T + 1)).regs = (m.before ops s).regs ∧
    (m.before ops (T + 1)).kept = (m.before ops T).kept := by
  obtain ⟨e, _, _, gives, view⟩ := Late.before_retry noted live retry opened
  refine ⟨fun v t back => ?_, (congrArg View.regs view).trans gives.regs, congrArg View.kept view⟩
  refine (congrArg (fun c : View F => c.store v) view).trans ?_
  show (e.back v).getD ((m.before ops T).heap.store v) = _
  generalize content : e.back v = b
  cases content ▸ gives.back v with
  | none none =>
    rcases back.1 with taken | rfl
    · exact (none t ⟨taken.since.2, taken⟩).elim
    · rfl
  | @some t' first =>
    obtain rfl : t' = t := Nat.le_antisymm
      (back.1.elim (fun taken => first.2 ⟨taken.since.2, taken⟩) fun eq => eq ▸ first.1.1.le)
      (back.2 (.inl first.1.2))
    rfl

/-! ### What holds again -/

/-- An operation that is no retry leaves alone what is there and what it does not write. -/
theorem Late.store_step (other : op ≠ .retry) (there : v < m.next)
    (unwritten : ∀ undone, written m.toState op ≠ some (v, undone)) :
    v < (m.step op).next ∧ (m.step op).heap.store v = m.heap.store v := by
  have next := (step_effect m.toState op).next_le
  rw [Late.step_heap other]
  cases op with
  | retry => exact (other rfl).elim
  | save | cut => exact ⟨there, rfl⟩
  | _ => exact ⟨there.trans_le next, store_of_unwritten id there unwritten⟩

/-- **What a variable holds again.** Let `v` be there at `u`, and let `x` be later. It is there at `x`
too and holds the same, if this is so for the operations from `u` on and before `x`.
* Each change of `v` is one that a retry may undo, and it does not stand any more.
* Each alternative that is retried knew `v`, or `v` lay below the bar at `u` already. And its retry
  takes back no change that was made before `u`. -/
theorem Late.holds_again (noted : m.Noted) (live : m.live = [])
    (there : v < (m.before ops u).next) (le : u ≤ x) (inside : x ≤ ops.length)
    (undone : ∀ t < x, u ≤ t → ∀ op, ops[t]? = some op → ∀ b,
      written (m.before ops t).toState op = some (v, b) → b = true ∧ ¬ Stands ops t x)
    (retried : ∀ r < x, u ≤ r → ops[r]? = some .retry → ∀ s ∈ (openSince ops r).head?,
      (v < (m.before ops s).next ∨ v < (m.before ops u).bar) ∧ ∀ t < u, ¬ m.TakesBack ops r s v t) :
    v < (m.before ops x).next ∧
      (m.before ops x).heap.store v = (m.before ops u).heap.store v := by
  induction x using Nat.strong_induction_on with | _ x ih =>
  rcases Nat.eq_or_lt_of_le le with rfl | after
  · exact ⟨there, rfl⟩
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt after)
  have le := Nat.le_of_lt_succ after
  have inside' := Nat.le_of_succ_le inside
  have at_y := List.getElem?_eq_getElem (Nat.lt_of_succ_le inside)
  -- If the last operation retries nothing, no change stands before it.
  have before (quiet : ops[y]? = some .retry → openSince ops y = []) :
      v < (m.before ops y).next ∧ (m.before ops y).heap.store v = (m.before ops u).heap.store v :=
    ih y (Nat.lt_succ_self y) le inside' (fun t lt from_u op at_t b wrote =>
      (undone t (Nat.lt_succ_of_lt lt) from_u op at_t b wrote).imp_right fun over stands =>
        over ((stands_succ lt).2 ⟨stands, fun retry s head => nomatch quiet retry ▸ head⟩))
      fun r lt => retried r (Nat.lt_succ_of_lt lt)
  by_cases retry : ops[y]? = some .retry
  · rcases opened : openSince ops y with _ | ⟨s, older⟩
    · obtain ⟨here, same⟩ := before fun _ => opened
      have none : (m.before ops y).own = [] := by
        rw [Late.own_before (List.length_eq_zero_iff.1 (noted.length.trans (congrArg _ live)))
          inside', opened]
        rfl
      have live' : (m.before ops y).live = [] := List.length_eq_zero_iff.1
        ((noted.after (ops.take y)).length.symm.trans (congrArg List.length none))
      rw [Late.before_succ retry]
      generalize m.before ops y = d at here same none live'
      obtain ⟨⟨⟨_, _, _, _, _, _⟩, _, _, _⟩, _⟩ := d
      cases none
      cases live'
      exact ⟨here, same⟩
    · obtain ⟨known, none⟩ := retried y (Nat.lt_succ_self y) le retry s (opened ▸ rfl)
      obtain ⟨_, _, _, gives, view⟩ := Late.before_retry noted live retry opened
      refine ⟨(lt_max_iff.2 (known.imp (·.trans_eq gives.own.symm)
        (·.trans_le (noted.bar_mono le inside')))).trans_eq (congrArg View.next view).symm, ?_⟩
      -- The variable is set back to `t₀`. Of the changes since `u` none stands there.
      obtain ⟨t₀, sets⟩ := Late.exists_setsBack m ops y s v
      rw [(Late.retry_sets_back noted live retry opened).1 v t₀ sets]
      have le₀ : t₀ ≤ y := sets.1.elim (·.since.2.le) (·.le)
      have lt₀ := Nat.lt_succ_of_le le₀
      refine (ih t₀ lt₀
        (sets.1.elim (fun taken => Nat.not_lt.1 fun lt => none t₀ lt taken) (· ▸ le))
        (le₀.trans inside') (fun t lt from_u op at_t b wrote => ?_)
        fun r lt => retried r (lt.trans lt₀)).2
      obtain ⟨rfl, over⟩ := undone t (lt.trans lt₀) from_u op at_t b wrote
      refine ⟨rfl, fun stands => over ?_⟩
      have lt' := lt.trans_le le₀
      have stands : Stands ops t y := fun r at_r later retry' s' head => by
        rcases Nat.lt_or_ge r t₀ with before | ge
        · exact stands r before later retry' s' head
        rcases sets.1 with taken | rfl
        · rcases Nat.eq_or_lt_of_le ge with rfl | gt
          · obtain ⟨_, at_r', wrote'⟩ := taken.change
            obtain rfl := Option.some.inj (retry'.symm.trans at_r')
            cases wrote'
          · exact lt.trans (taken.stands r at_r gt retry' s' head)
        · exact absurd at_r (Nat.not_lt.2 ge)
      refine (stands_succ lt').2 ⟨stands, fun _ s' head => Nat.lt_of_not_ge fun low => ?_⟩
      obtain rfl : s = s' := by
        rw [opened] at head
        exact Option.some.inj head
      have mem : s ∈ openSince ops y := opened ▸ .head _
      have old := Nat.lt_of_le_of_ne low (openSince_ne mem at_t wrote)
      refine Nat.not_lt.2 (sets.2 (.inl ⟨⟨old, lt'⟩, ⟨op, at_t, wrote⟩, stands, ?_⟩)) lt
      exact known.imp_right fun low => .inl
        (low.trans_le (noted.bar_mono from_u (lt'.le.trans inside')))
  · obtain ⟨here, same⟩ := before fun h => (retry h).elim
    have stays := Late.store_step (fun eq => retry (at_y.trans (congrArg some eq))) here
      fun b wrote => (undone y (Nat.lt_succ_self y) le _ at_y b wrote).2
        fun r at_r later => absurd later (Nat.not_lt.2 (Nat.le_of_lt_succ at_r))
    rw [Late.before_succ at_y]
    exact ⟨stays.1, stays.2.trans same⟩

/-- **What a variable holds after the retry** is what it held at any time `u` since the save, if
nothing has assigned it for good from then on, and if no retry from then on takes back a change that
was made before `u`. The alternative knew the variable, or it lay below the bar at `u`. So the
variables of a term do that was linked for good before `u`. -/
theorem Late.holds_at_retry (noted : m.Noted) (live : m.live = []) (retry : ops[T]? = some .retry)
    (opened : openSince ops T = s :: older) (since : s ≤ u) (le : u ≤ T)
    (known : v < (m.before ops s).next ∨ v < (m.before ops u).bar)
    (unassigned : ∀ t < T, u ≤ t → ∀ op, ops[t]? = some op →
      written (m.before ops t).toState op ≠ some (v, false))
    (none : ∀ r ≤ T, u ≤ r → ops[r]? = some .retry → ∀ s' ∈ (openSince ops r).head?,
      ∀ t < u, ¬ m.TakesBack ops r s' v t) :
    (m.before ops (T + 1)).heap.store v = (m.before ops u).heap.store v := by
  have inside := (List.getElem?_eq_some_iff.1 retry).1
  have own : m.own = [] :=
    List.length_eq_zero_iff.1 (noted.length.trans (congrArg List.length live))
  have mem : s ∈ openSince ops T := opened ▸ .head _
  refine (Late.holds_again noted live ?_ (Nat.le_succ_of_le le) inside
    (fun t lt from_u op at_t b wrote => ?_) fun r lt from_u retry' s' head => ⟨?_,
      none r (Nat.le_of_lt_succ lt) from_u retry' s' head⟩).2
  · exact known.elim (·.trans_le (noted.next_le own inside.le mem since le))
      (·.trans_le (noted.after (ops.take u)).bar)
  · have old := Nat.lt_of_le_of_ne (since.trans from_u) (openSince_ne mem at_t wrote)
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    · exact ⟨Bool.eq_true_of_not_eq_false fun last => unassigned t lt from_u op at_t (last ▸ wrote),
        fun stands => Nat.lt_asymm old
          (stands T (Nat.lt_succ_self T) lt retry s (opened ▸ rfl))⟩
    · obtain rfl := Option.some.inj (retry.symm.trans at_t)
      cases wrote
  · have le := Nat.le_of_lt_succ lt
    have ne : s ≠ r := by
      rintro rfl
      cases (openSince_save mem).symm.trans retry'
    have mem' := openSince_since mem (Nat.lt_of_le_of_ne (since.trans from_u) ne) le
    exact known.imp_left (·.trans_le (noted.next_le own (le.trans inside.le) mem'
      (openSince_newest mem' head)
      ((List.pairwise_cons.1 (openSince_sorted ops r)).1 s' (List.mem_of_mem_head? head)).le))

/-- **What a retry undoes**, as `undone_writes` says it of the model. A variable that was there at the
save, and that nothing has assigned for good since, holds what it held at the save. -/
theorem Late.undone_writes (noted : m.Noted) (live : m.live = []) (retry : ops[T]? = some .retry)
    (opened : openSince ops T = s :: older) (there : v < (m.before ops s).next)
    (unassigned : ∀ t < T, s ≤ t → ∀ op, ops[t]? = some op →
      written (m.before ops t).toState op ≠ some (v, false)) :
    (m.before ops (T + 1)).heap.store v = (m.before ops s).heap.store v := by
  have mem : s ∈ openSince ops T := opened ▸ .head _
  refine Late.holds_at_retry noted live retry opened (Nat.le_refl s)
    ((List.pairwise_cons.1 (openSince_sorted ops T)).1 s mem).le (.inl there) unassigned
      fun r le from_s retry' s' head t lt taken => ?_
  -- All that is retried from the save on was saved then or later.
  have ne : s ≠ r := by
    rintro rfl
    cases (openSince_save mem).symm.trans retry'
  exact Nat.lt_asymm taken.since.1 (lt.trans_le
    (openSince_newest (openSince_since mem (Nat.lt_of_le_of_ne from_s ne) le) head))

/-! ### With collections on the way -/

/-- **What an alternative finds after its retry, whatever was collected before.** It has the registers
of its save, but for those that the rest of the program never mentions, and the kept values. All that
these lead to stands there under one renaming in the old order, and each variable holds what it held
at the time to which the retry sets it back. -/
theorem Late.Run.after_retry {n : Late F} {out : List (Out F)}
    (run : m.Run ops out n (ops.drop (T + 1))) (noted : m.Noted) (live : m.live = [])
    (allocated : m.layered.Allocated) (ends : m.layered.Follows ops)
    (retry : ops[T]? = some .retry) (opened : openSince ops T = s :: older) :
    ∃ gone regs place, Spares gone (ops.drop (T + 1)) ∧ Forgot gone.1 (m.before ops s).regs regs ∧
      let found := View.state {(m.before ops (T + 1)).toState.view with regs := regs}
      JointMove found n.toState.view.state place ∧
        (∀ k, n.kept k = ((m.before ops T).kept k).map (Ref.move place)) ∧
        ∀ v t, Reads found (.var v) → m.SetsBack ops T s v t →
          n.heap.store (place v) = ((m.before ops t).heap.store v).map (Ref.move place) := by
  obtain ⟨back, same_regs, same_kept⟩ := Late.retry_sets_back noted live retry opened
  obtain ⟨first, gone, regs, place, split, spares, forgot, move⟩ := run.moved noted allocated ends
  obtain rfl : first = ops.take (T + 1) :=
    List.append_cancel_right (split.symm.trans (List.take_append_drop _ _).symm)
  refine ⟨gone, regs, place, spares, same_regs ▸ forgot, move,
    fun k => (move.moved.kept k).trans (congrArg (Option.map _) (congrFun same_kept k)),
    fun v t read sets => ?_⟩
  have all := (Late.Run.of_run m (ops.take (T + 1)) []).allocated noted allocated
  exact (move.moved.store v read (all.reads (Forgot.reads
    (c := (m.before ops (T + 1)).toState.view.state) forgot read))).trans
      (congrArg _ (back v t sets))

end Retry

end Mettapedia.Machines.AssignableArguments
