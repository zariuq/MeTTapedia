module

public import Std

/-!
# When the price of an alternative affects the first reply

Consider a fixed queue of independent deterministic calls. A call has
a finite number of silent turns, then a turn in which it gives its
answer. A silent turn moves it to the back. A client may see just a
projection of the answer and may or may not see the page boundary.

This concerns the prices charged to the queue. An implementation may
compute the answer earlier. No assumption on processor time is needed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.FirstReply

variable {X V : Type}

/-- A visit either receives the first reply or runs out of turns. -/
def visit : Nat → List (X × Nat) → Option X
  | 0, _ | _, [] => none
  | _ + 1, (x,0) :: _ => some x
  | n + 1, (x,k+1) :: rest => visit n (rest ++ [(x,k)])

def jobs (price : X → Nat) (xs : List X) := xs.map fun x => (x,price x)

private def later (job : X × Nat) := (job.1,job.2 + 1)

private theorem rotate (front rest : List (X × Nat)) (n : Nat) :
    visit n (front.map later ++ rest) = visit (n - front.length) (rest ++ front) := by
  induction front generalizing n rest with
  | nil => simp
  | cons head tail ih =>
    cases n with
    | zero => simp [visit]
    | succ n => simp [later, visit, ih, List.append_assoc]

private theorem delay (p : X → Nat) (xs : List X) (pos : ∀ a ∈ xs, 0 < p a) :
    jobs p xs = (jobs (fun x => p x - 1) xs).map later := by
  unfold jobs
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  simp [later, Nat.sub_add_cancel (pos a ha)]

/-- Earlier entries must be strictly slower. A tie with a later entry
goes to the current occurrence. -/
def Wins (p : X → Nat) (xs : List X) (x : X) :=
  ∃ left right, xs = left ++ x :: right ∧
    (∀ y ∈ left, p x < p y) ∧ (∀ y ∈ right, p x ≤ p y)

theorem Wins.cheapest {p : X → Nat} {xs : List X} {x : X} (w : Wins p xs x) :
    ∀ y ∈ xs, p x ≤ p y := by
  obtain ⟨l,r,rfl,hl,hr⟩ := w
  intro y h
  rcases List.mem_append.mp h with a | b
  · exact Nat.le_of_lt (hl y a)
  · rcases List.mem_cons.mp b with rfl | m
    · exact Nat.le_refl _
    · exact hr y m

theorem winner (p : X → Nat) (xs : List X) (h : xs ≠ []) : ∃ x, Wins p xs x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨x,[],[],rfl,by simp⟩
    obtain ⟨y,win⟩ := ih empty
    by_cases first : p x ≤ p y
    · exact ⟨x,[],xs,rfl,by simp,fun z hz => Nat.le_trans first (win.cheapest z hz)⟩
    obtain ⟨l,r,rfl,hl,hr⟩ := win
    refine ⟨y,x::l,r,rfl,?_,hr⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact Nat.lt_of_not_ge first
    · exact hl z m

/-- After k full rotations the winner needs just its position plus
one more turn. The formula includes all smaller allowances. -/
theorem cut (left right : List X) (x : X) (k : Nat) (p : X → Nat)
    (atX : p x = k) (hl : ∀ y ∈ left, k < p y) (hr : ∀ y ∈ right, k ≤ p y) (n : Nat) :
    visit n (jobs p (left ++ x :: right)) =
      if k * (left ++ x :: right).length + left.length < n then some x else none := by
  induction k generalizing p n with
  | zero =>
    rw [show jobs p (left ++ x :: right) = jobs p left ++ (x,0) :: jobs p right by
          simp [jobs,atX], delay p left hl, rotate]
    simp only [jobs, List.length_map, Nat.zero_mul, Nat.zero_add]
    cases e : n - left.length with
    | zero => rw [ite_eq_right (by omega)]; rfl
    | succ m => rw [ite_eq_left (by omega)]; rfl
  | succ k ih =>
    let q := fun a => p a - 1
    have pos : ∀ y ∈ left ++ x :: right, 0 < p y := by
      intro y h
      rcases List.mem_append.mp h with a | b
      · have := hl y a; omega
      · rcases List.mem_cons.mp b with rfl | m
        · omega
        · have := hr y m; omega
    have hq : q x = k := by simp [q,atX]
    have lq : ∀ y ∈ left, k < q y := by intro y h; have := hl y h; unfold q; omega
    have rq : ∀ y ∈ right, k ≤ q y := by intro y h; have := hr y h; unfold q; omega
    have round := rotate (jobs q (left ++ x :: right)) [] n
    rw [List.append_nil, List.nil_append] at round
    rw [delay p _ pos, round, ih q hq lq rq, Nat.succ_mul]
    simp only [jobs, List.length_map]
    split <;> split <;> first | rfl | omega

/-- Ignore the time and observe only what eventually wins. -/
def First (read : X → V) (p : X → Nat) (xs : List X) (v : V) :=
  ∃ n, (visit n (jobs p xs)).map read = some v

theorem Wins.first {p : X → Nat} {xs : List X} {x : X} (w : Wins p xs x)
    (read : X → V) (v : V) : First read p xs v ↔ read x = v := by
  obtain ⟨l,r,rfl,hl,hr⟩ := w
  constructor
  · rintro ⟨n,h⟩
    rw [cut l r x _ p rfl hl hr] at h
    split at h
    · simpa using h
    · contradiction
  · intro h
    refine ⟨p x * (l ++ x :: r).length + l.length + 1, ?_⟩
    rw [cut l r x _ p rfl hl hr, ite_eq_left (Nat.lt_succ_self _)]
    simp [h]

private theorem positions {l r u v : List X} {x y : X}
    (h : l ++ x :: r = u ++ y :: v) : x = y ∨ x ∈ u ∨ y ∈ l := by
  induction l generalizing u with
  | nil =>
    cases u with
    | nil => exact .inl (List.cons.inj h).1
    | cons b bs => exact .inr (.inl (List.mem_cons.mpr (.inl (List.cons.inj h).1)))
  | cons a as ih =>
    cases u with
    | nil => exact .inr (.inr (List.mem_cons.mpr (.inl (List.cons.inj h).1.symm)))
    | cons b bs =>
      rcases ih (List.cons.inj h).2 with e | e | e
      · exact .inl e
      · exact .inr (.inl (List.mem_cons_of_mem _ e))
      · exact .inr (.inr (List.mem_cons_of_mem _ e))

/-- A pair of distinguishable replies suffices to refute a change
in their order or to expose a new tie. -/
theorem first_iff (read : X → V) (p q : X → Nat) :
    (∀ xs v, First read p xs v ↔ First read q xs v) ↔
      ∀ x y, read x ≠ read y → (p x ≤ p y ↔ q x ≤ q y) := by
  constructor
  · have necessary (a b : X → Nat)
        (eq : ∀ xs v, First read a xs v ↔ First read b xs v)
        (x y : X) (ne : read x ≠ read y) (le : a x ≤ a y) : b x ≤ b y := by
      by_cases behind : b x ≤ b y
      · exact behind
      exfalso
      have wx : Wins a [x,y] x := ⟨[],[y],rfl,by simp [le]⟩
      have wy : Wins b [x,y] y := ⟨[x],[],rfl,by simp [Nat.lt_of_not_ge behind]⟩
      exact ne ((wx.first read _).mp ((eq _ _).mpr ((wy.first read _).mpr rfl)))
    intro eq x y ne
    exact ⟨necessary p q eq x y ne, necessary q p (fun xs v => (eq xs v).symm) x y ne⟩
  · intro preserve xs v
    by_cases empty : xs = []
    · subst xs
      have no (s : X → Nat) : ¬ First read s [] v := by
        rintro ⟨n,h⟩
        cases n <;> simp [jobs,visit] at h
      exact iff_of_false (no p) (no q)
    obtain ⟨x,wx⟩ := winner p xs empty
    obtain ⟨y,wy⟩ := winner q xs empty
    rw [wx.first,wy.first]
    suffices matchRead : read x = read y by rw [matchRead]
    apply Classical.byContradiction
    intro ne
    have lowX := wx.cheapest
    have lowY := wy.cheapest
    obtain ⟨l,r,h,hl,_⟩ := wx
    obtain ⟨u,t,g,hu,_⟩ := wy
    rcases positions (h.symm.trans g) with e | e | e
    · exact ne (congrArg read e)
    · exact (Nat.not_le_of_lt (hu x e)) ((preserve x y ne).mp (lowX y (by simp [g])))
    · exact (Nat.not_le_of_lt (hl y e)) ((preserve y x (Ne.symm ne)).mpr (lowY x (by simp [h])))

/-- A reader of all page boundaries can recover the price of each
call even when all delivered values agree. -/
theorem cuts_iff (read : X → V) (p q : X → Nat) :
    (∀ xs n, (visit n (jobs p xs)).map read = (visit n (jobs q xs)).map read) ↔ p = q := by
  constructor
  · intro same
    funext x
    have single (s : X → Nat) (n : Nat) :
        visit n (jobs s [x]) = if s x < n then some x else none := by
      simpa using cut [] [] x (s x) s rfl (by simp) (by simp) n
    have one := same [x] (p x + 1)
    have two := same [x] (q x + 1)
    simp only [single] at one two
    by_cases h : p x < q x
    · simp [Nat.not_lt.mpr h] at one
    by_cases h' : q x < p x
    · simp [Nat.not_lt.mpr h'] at two
    omega
  · rintro rfl xs n
    rfl

theorem Wins.mem {p : X → Nat} {xs : List X} {x : X} (w : Wins p xs x) : x ∈ xs := by
  obtain ⟨l,r,rfl,_,_⟩ := w
  simp

/-- Each cheapest occurrence can win under some enumeration. -/
theorem realizable (p : X → Nat) (xs : List X) (x : X) :
    (∃ ys, xs.Perm ys ∧ Wins p ys x) ↔ x ∈ xs ∧ ∀ z ∈ xs, p x ≤ p z := by
  constructor
  · rintro ⟨ys,order,w⟩
    exact ⟨order.symm.subset w.mem, fun z hz => w.cheapest z (order.subset hz)⟩
  · rintro ⟨hit,low⟩
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hit
    refine ⟨x :: (l ++ r), List.perm_middle, [], l ++ r, rfl, by simp, ?_⟩
    intro z h
    apply low
    simp only [List.mem_append,List.mem_cons] at h ⊢
    exact h.imp_right Or.inr

/-- A backend may enumerate the bag freely for this first-reply
client exactly when the client cannot distinguish any two minima. -/
theorem reorder_iff (read : X → V) (p : X → Nat) (xs : List X) :
    (∀ ys, xs.Perm ys → ∀ v, First read p xs v ↔ First read p ys v) ↔
      ∀ x ∈ xs, ∀ y ∈ xs, (∀ z ∈ xs, p x ≤ p z) → p x = p y → read x = read y := by
  constructor
  · intro order x hx y hy low eq
    obtain ⟨xs',px,wx⟩ := (realizable p xs x).mpr ⟨hx,low⟩
    obtain ⟨ys',py,wy⟩ := (realizable p xs y).mpr ⟨hy,by rw [← eq]; exact low⟩
    exact (wx.first read _).mp ((order _ px _).mp
      ((order _ py _).mpr ((wy.first read _).mpr rfl)))
  · intro agree ys order v
    by_cases empty : xs = []
    · have h : ys = [] := by simpa [empty] using order
      rw [h,empty]
    have nonempty : ys ≠ [] := by
      intro h
      exact empty (by simpa [h] using order)
    obtain ⟨x,wx⟩ := winner p xs empty
    obtain ⟨y,wy⟩ := winner p ys nonempty
    have same := agree x wx.mem y (order.symm.subset wy.mem) wx.cheapest
      (Nat.le_antisymm (wx.cheapest y (order.symm.subset wy.mem))
        (wy.cheapest x (order.subset wx.mem)))
    rw [wx.first,wy.first,same]

/-- A uniform surcharge is invisible at eventual delivery. A finite
page reveals it even on a single call. -/
theorem surcharge (read : X → V) (p : X → Nat) (x : X) :
    (∀ xs v, First read p xs v ↔ First read (fun a => p a + 1) xs v) ∧
    (visit (p x + 1) (jobs p [x])).map read = some (read x) ∧
    visit (p x + 1) (jobs (fun a => p a + 1) [x]) = none := by
  refine ⟨(first_iff _ _ _).mpr (by simp), ?_, ?_⟩
  · have step := cut [] [] x _ p rfl (by simp) (by simp) (p x + 1)
    simp at step
    simp [step]
  · simpa using cut [] [] x _ (fun a => p a + 1) rfl (by simp) (by simp) (p x + 1)

end Mettapedia.Languages.MeTTa.Relay.FirstReply
