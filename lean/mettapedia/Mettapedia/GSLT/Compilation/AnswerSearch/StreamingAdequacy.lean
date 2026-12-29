module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Streaming
public import Mettapedia.GSLT.Compilation.AnswerSearch.Linking

/-!
# Adequacy at finite observation depth

A requested finite prefix appears at all sufficiently large depths.
Thus a completed observation of the written-order program has an
executable witness. Exhausting a bound does not give a negative answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stream

open Producer

universe u v w
variable {Q : Type u} {V : Type v} {W : Type w}

def Eventually (p : Nat → Prop) : Prop := ∃ i, ∀ n ≥ i, p n

namespace Eventually

variable {p q : Nat → Prop}

theorem always (h : ∀ n, p n) : Eventually p := ⟨0,fun n _ => h n⟩

theorem mono (h : Eventually p) (e : ∀ n, p n → q n) : Eventually q := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun n hn => e n (hi n hn)⟩

theorem both (h : Eventually p) (g : Eventually q) : Eventually fun n => p n ∧ q n := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨max i j,fun n hn =>
    ⟨hi n (le_trans (Nat.le_max_left _ _) hn),hj n (le_trans (Nat.le_max_right _ _) hn)⟩⟩

end Eventually

def Covers (p : Search V) (f : Nat → Producer V) :=
  ∀ r, p r → Eventually fun n => Sees r (f n)

theorem append_covers {p q : Search V} {f g : Nat → Producer V}
    (l : Covers p f) (r : Covers q g) :
    Covers (Search.append p q) fun n => Producer.append (f n) fun _ => g n := by
  rintro (xs | xs)
  · rintro (h | ⟨ys,zs,h,k,rfl⟩)
    · exact (l _ h).mono fun _ before => before.append_more _
    · exact ((l _ h).both (r _ k)).mono fun n ⟨a,b⟩ =>
        a.append_done (tail := fun _ => g n) (r := .more zs) b
  · rintro ⟨ys,zs,h,k,rfl⟩
    exact ((l _ h).both (r _ k)).mono fun n ⟨a,b⟩ =>
      a.append_done (tail := fun _ => g n) (r := .done zs) b

/-- Uniform in the unexamined tail of the producer. This is the fact
needed when the first success of a consumer cuts off the remaining work. -/
def Fed (k : V → Search W) (f : Nat → V → Producer W) (r : Report V) :=
  ∀ t, Search.feed k r t → Eventually fun n =>
    ∀ s, Sees r s → Sees t (flatMap (f n) s)

variable {k : V → Search W} {f : Nat → V → Producer W}

theorem fed_cons (each : ∀ x, Covers (k x) fun n => f n x) (x : V)
    {r : Report V} (tail : Fed k f r) : Fed k f (push x r) := by
  intro t h
  rw [feed_push] at h
  cases t with
  | more xs =>
    rcases h with a | ⟨l,m,a,b,rfl⟩
    · refine (each x _ a).mono ?_
      intro n first s hs
      obtain ⟨g,rfl,_⟩ := hs.push_inv
      exact first.append_more _
    · refine ((each x _ a).both (tail _ b)).mono ?_
      rintro n ⟨first,rest⟩ s hs
      obtain ⟨g,rfl,seen⟩ := hs.push_inv
      exact first.append_done (tail := fun _ => flatMap (f n) (g ())) (r := .more m) (rest _ seen)
  | done xs =>
    obtain ⟨l,m,a,b,rfl⟩ := h
    refine ((each x _ a).both (tail _ b)).mono ?_
    rintro n ⟨first,rest⟩ s hs
    obtain ⟨g,rfl,seen⟩ := hs.push_inv
    exact first.append_done (tail := fun _ => flatMap (f n) (g ())) (r := .done m) (rest _ seen)

theorem feeding (each : ∀ x, Covers (k x) fun n => f n x) (r : Report V) :
    Fed k f r := by
  cases r with
  | more xs =>
    induction xs with
    | nil =>
      intro t ht
      obtain rfl : t = .more [] := ht
      exact .always fun _ _ _ => .stop _
    | cons x _ ih => exact fed_cons each x ih
  | done xs =>
    induction xs with
    | nil =>
      intro t ht
      obtain rfl : t = .done [] := ht
      refine .always fun n s h => ?_
      have e := h.complete
      cases s with
      | stop => cases e
      | nil => exact .nil
      | offer _ g =>
        rw [report] at e
        cases eq : (g ()).report <;> simp [eq,push] at e
    | cons x _ ih => exact fed_cons each x ih

theorem execute_covers {ρ : Replies Q V} {serve : Nat → Q → Producer V}
    (ok : ∀ q, Covers (ρ q) fun n => serve n q) (e : Code Q V) :
    Covers (e.eval .written ρ) fun n => execute (serve n) e := by
  induction e with
  | empty =>
    rintro r (rfl | h)
    · exact .always fun _ => .stop _
    · obtain rfl : r = .done [] := h
      exact .always fun _ => .nil
  | quote x =>
    rintro r (rfl | h)
    · exact .always fun _ => .stop _
    · obtain rfl : r = .done [x] := h
      exact .always fun _ => .offer (r := .done []) (t := fun _ => .nil) .nil
  | call q =>
    rintro r (rfl | h)
    · exact .always fun _ => .stop _
    · exact ok q _ h
  | superpose a b l r =>
    rintro t (h | ⟨e,_⟩)
    · exact append_covers l r t h
    · cases e
  | once _ ih =>
    rintro _ ⟨r,h,rfl⟩
    exact (ih _ h).mono fun _ seen => seen.first
  | collapse a b ih each =>
    rintro t (⟨xs,h,k⟩ | ⟨_,rfl⟩)
    · refine ((ih _ h).both (each _ _ k)).mono ?_
      rintro n ⟨s,r⟩
      change Sees t (execute (serve n) (.collapse a b))
      rw [execute,gather,s.complete]
      exact r
    · exact .always fun _ => .stop _
  | letE a b ih each =>
    rintro t ⟨r,h,k⟩
    refine ((ih _ h).both (feeding (f := fun n x => execute (serve n) (b x)) each r t k)).mono ?_
    exact fun _ ⟨seen,more⟩ => more _ seen

theorem run_covers (P : Equations Q V) (q : Q) :
    Covers (P.runs .written q) fun n => run P n q := by
  let C : Replies Q V := fun x r => Eventually fun n => Sees r (run P n x)
  suffices all : P.runs .written ≤ C from all q
  refine Reported.least (fun _ => .always fun _ => .stop _) ?_
  intro ρ le x r h
  have each : ∀ j, Covers (ρ j) (fun n => run P n j) := le
  obtain ⟨i,hi⟩ := execute_covers (serve := run P) each (P x) r h
  refine ⟨i+1,?_⟩
  rintro (_|n) hn
  · exact (Nat.not_succ_le_zero _ hn).elim
  · exact hi n (Nat.le_of_succ_le_succ hn)

/-- Two-sided executable semantics. The end marker is essential here. -/
theorem end_iff (P : Equations Q V) (q : Q) (xs : List V) :
    P.runs .written q (.done xs) ↔ ∃ n, (run P n q).report = .done xs := by
  constructor
  · intro h
    obtain ⟨n,deep⟩ := run_covers P q _ h
    exact ⟨n,(deep n le_rfl).complete⟩
  · rintro ⟨n,h⟩
    rw [← h]
    exact run_sound P n q

theorem unique_end (P : Equations Q V) (q : Q) {xs ys : List V}
    (a : P.runs .written q (.done xs)) (b : P.runs .written q (.done ys)) : xs = ys := by
  obtain ⟨i,both⟩ := (run_covers P q _ a).both (run_covers P q _ b)
  obtain ⟨x,y⟩ := both i le_rfl
  exact Report.done.inj (x.complete.symm.trans y.complete)

theorem compiled_iff (D : Definition Q V) (q : Q) (b : Multiset V) :
    D.Ends .written q b ↔
      ∃ (xs : List V) (n : Nat), (run (compile D) n q).report = .done xs ∧ (xs : Multiset V) = b := by
  rw [← compile_iff,Equations.Returns,Search.ends]
  simp only [end_iff,exists_and_right]

/-- Any two ways of inlining have the same finite ending, possibly
at different depths. The first-success premise may be nested. -/
theorem unfolded_iff (P : Equations Q V) (which : Q → Q → Bool) (q : Q) (xs : List V) :
    (∃ n, (run (P.inlineProgram which) n q).report = .done xs) ↔
      ∃ n, (run P n q).report = .done xs := by
  rw [← end_iff, ← end_iff, Equations.inline_correct]

end Mettapedia.GSLT.Compilation.AnswerSearch.Stream
