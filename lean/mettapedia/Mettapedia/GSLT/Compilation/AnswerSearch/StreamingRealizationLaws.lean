module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Equations

/-!
# Answer search under a saved caller

A PeTTa `let` installs a caller. The producer's next root answer runs
that caller before its remaining alternatives. These laws let us prove a
program correct with any stack of such callers. The existence condition
on unexamined branches always holds for compiled code, since stopping
before the first instruction is a valid unfinished observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

universe u v
variable {Q : Type u} {V : Type v}

namespace Laws

open Search

def Live (p : Search V) : Prop := ∃ r, p r

def ret (v : V) : Search V := exactList [v]

def waitForMore : Search V := fun r => r = .more []

def join : Report V → Report V → Report V
  | .more xs, _ => .more xs
  | .done xs, r => r.prepend xs

theorem join_assoc (x y z : Report V) : join (join x y) z = join x (join y z) := by
  cases x <;> cases y <;> cases z <;> simp [join, Report.prepend]

theorem append_intro {p q : Search V} {a b : Report V} (left : p a) (right : q b) :
    append p q (join a b) := by
  cases a with
  | more => exact .inl left
  | done =>
    cases b with
    | more => exact .inr ⟨_, _, left, right, rfl⟩
    | done => exact ⟨_, _, left, right, rfl⟩

theorem append_iff {p q : Search V} (live : Live q) (r : Report V) :
    append p q r ↔ ∃ a b, p a ∧ q b ∧ r = join a b := by
  constructor
  · cases r with
    | more xs =>
      rintro (first | ⟨ys, zs, left, right, rfl⟩)
      · obtain ⟨b, right⟩ := live
        exact ⟨_, _, first, right, rfl⟩
      · exact ⟨_, _, left, right, rfl⟩
    | done xs =>
      rintro ⟨ys, zs, left, right, rfl⟩
      exact ⟨_, _, left, right, rfl⟩
  · rintro ⟨a, b, left, right, rfl⟩
    exact append_intro left right

theorem Live.append {p q : Search V} (left : Live p) (right : Live q) :
    Live (Search.append p q) := by
  obtain ⟨_, h⟩ := left
  obtain ⟨_, k⟩ := right
  exact ⟨_, append_intro h k⟩

theorem Live.feed {k : V → Search V} (live : ∀ x, Live (k x)) (r : Report V) :
    Live (Search.feed k r) := by
  have series_live (t : Search V) (ht : Live t) (xs : List V) : Live (series k t xs) := by
    induction xs with
    | nil => exact ht
    | cons x _ ih => exact (live x).append ih
  cases r with
  | more xs => exact series_live waitForMore ⟨.more [], rfl⟩ xs
  | done xs => exact series_live (exactList []) ⟨.done [], rfl⟩ xs

theorem Live.bind {p : Search V} {k : V → Search V}
    (first : Live p) (next : ∀ x, Live (k x)) : Live (Search.bind p k) := by
  obtain ⟨_, seen⟩ := first
  obtain ⟨_, out⟩ := Live.feed next _
  exact ⟨_, _, seen, out⟩

theorem append_assoc (p : Search V) {q t : Search V} (lq : Live q) (lt : Live t) :
    append (append p q) t = append p (append q t) := by
  funext r
  apply propext
  rw [append_iff lt, append_iff (lq.append lt)]
  constructor
  · rintro ⟨_, c, seen, tc, rfl⟩
    obtain ⟨a, b, pa, qb, rfl⟩ := (append_iff lq _).mp seen
    exact ⟨_, _, pa, append_intro qb tc, join_assoc ..⟩
  · rintro ⟨a, _, pa, seen, rfl⟩
    obtain ⟨b, c, qb, tc, rfl⟩ := (append_iff lt _).mp seen
    exact ⟨_, _, append_intro pa qb, tc, (join_assoc ..).symm⟩

theorem append_nil (p : Search V) : append p (exactList []) = p := by
  funext r
  cases r <;> simp [append, exactList]

theorem append_ret (x : V) (p : Search V) (r : Report V) :
    append (ret x) p r ↔ ∃ t, p t ∧ r = t.prepend [x] := by
  constructor
  · cases r with
    | more xs =>
      rintro (h | ⟨_, ys, h, out, rfl⟩)
      · cases h
      · cases h
        exact ⟨_, out, rfl⟩
    | done xs =>
      rintro ⟨_, ys, h, out, rfl⟩
      cases h
      exact ⟨_, out, rfl⟩
  · rintro ⟨t, seen, rfl⟩
    exact append_intro (a := .done [x]) rfl seen

theorem feed_id (r t : Report V) : feed ret r t ↔ t = r := by
  have series_id (xs : List V) (tail : Report V) (out : Report V) :
      series ret (fun r => r = tail) xs out ↔ out = tail.prepend xs := by
    induction xs generalizing out with
    | nil => simp [series]
    | cons x xs ih =>
      rw [series, append_ret]
      simp only [ih, exists_eq_left, Report.prepend_prepend, List.singleton_append]
  cases r with
  | more xs => simpa [feed, Report.prepend] using series_id xs (.more []) t
  | done xs =>
    have h := series_id xs (.done []) t
    simp only [Report.prepend, List.append_nil] at h
    exact h

@[simp] theorem bind_id (p : Search V) : bind p ret = p := by
  funext r
  simp [Search.bind, feed_id]

theorem feed_ret (k : V → Search V) (x : V) : feed k (.done [x]) = k x :=
  append_nil _

theorem feed_join (k : V → Search V) (live : ∀ x, Live (k x)) (a b : Report V) :
    feed k (join a b) = append (feed k a) (feed k b) := by
  have concat (xs : List V) : feed k (b.prepend xs) = append (series k (exactList []) xs) (feed k b) := by
    induction xs with
    | nil =>
      funext t
      cases t <;> simp [append, series, exactList]
    | cons x xs ih =>
      have start : feed k (b.prepend (x :: xs)) = append (k x) (feed k (b.prepend xs)) := by
        cases b <;> rfl
      rw [start, ih, series, append_assoc _ _ (Live.feed live b)]
      exact Live.feed live (.done xs)
  cases a with
  | done xs => exact concat xs
  | more xs =>
    funext t
    apply propext
    have impossible := series_no_end k xs
    cases t <;> simp [join, feed, append, impossible]

theorem bind_append (p : Search V) {q : Search V} (lq : Live q)
    (k : V → Search V) (live : ∀ x, Live (k x)) :
    bind (append p q) k = append (bind p k) (bind q k) := by
  funext r
  apply propext
  rw [append_iff (lq.bind live)]
  constructor
  · rintro ⟨z, seen, out⟩
    obtain ⟨a, b, left, right, rfl⟩ := (append_iff lq _).mp seen
    rw [feed_join k live, append_iff (Live.feed live _)] at out
    obtain ⟨s, t, l, r, rfl⟩ := out
    exact ⟨_, _, ⟨_, left, l⟩, ⟨_, right, r⟩, rfl⟩
  · rintro ⟨_, _, ⟨a, left, l⟩, ⟨b, right, r⟩, rfl⟩
    exact ⟨_, append_intro left right, by rw [feed_join k live]; exact append_intro l r⟩

theorem feed_bind (f k : V → Search V) (lf : ∀ x, Live (f x)) (lk : ∀ x, Live (k x))
    (r : Report V) :
    bind (feed f r) k = feed (fun x => bind (f x) k) r := by
  have aux (t : Report V) (xs : List V) : bind (feed f (t.prepend xs)) k =
      series (fun x => bind (f x) k) (bind (feed f t) k) xs := by
    induction xs with
    | nil => simp [series]
    | cons x xs ih =>
      have start : feed f (t.prepend (x :: xs)) = append (f x) (feed f (t.prepend xs)) := by
        cases t <;> rfl
      rw [start, bind_append _ (Live.feed lf _) k lk, ih]
      rfl
  have stop : bind (feed f (.more [])) k = waitForMore := by
    funext t
    simp [Search.bind, feed, series, waitForMore]
  have finish : bind (feed f (.done [])) k = exactList [] := by
    funext t
    simp [Search.bind, feed, series, exactList]
  cases r with
  | more xs =>
    have h := aux (.more []) xs
    rw [stop] at h
    simp only [Report.prepend, List.append_nil] at h
    exact h
  | done xs =>
    have h := aux (.done []) xs
    rw [finish] at h
    simpa [Report.prepend, feed] using h

theorem bind_assoc (p : Search V) (f k : V → Search V)
    (lf : ∀ x, Live (f x)) (lk : ∀ x, Live (k x)) :
    bind (bind p f) k = bind p (fun x => bind (f x) k) := by
  funext t
  apply propext
  constructor
  · rintro ⟨_, ⟨r, hr, mid⟩, out⟩
    exact ⟨r, hr, (congrFun (feed_bind f k lf lk r) t).mp ⟨_, mid, out⟩⟩
  · rintro ⟨r, hr, seen⟩
    obtain ⟨u, mid, out⟩ := (congrFun (feed_bind f k lf lk r) t).mpr seen
    exact ⟨_, ⟨_, hr, mid⟩, out⟩

theorem bind_gather (p : Search V) (f : Multiset V → Search V) (k : V → Search V) :
    bind (gather p f) k = gather p (fun b => bind (f b) k) := by
  funext t
  apply propext
  constructor
  · rintro ⟨r, (⟨xs, seen, ready⟩ | ⟨waiting, rfl⟩), out⟩
    · exact .inl ⟨xs, seen, _, ready, out⟩
    · exact .inr ⟨waiting, out⟩
  · rintro (⟨xs, seen, r, ready, out⟩ | ⟨waiting, rfl⟩)
    · exact ⟨r, .inl ⟨xs, seen, ready⟩, out⟩
    · exact ⟨.more [], .inr ⟨waiting, rfl⟩, rfl⟩

end Laws

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
