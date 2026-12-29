module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ResolutionAdequacy

/-!
# When the derivation family needs no choices

For a positive definition every resolution is exactly the original
derivation relation. For a search with coherent observations every
resolution is the derivation relation using those observations.
These are instances of the same proof by induction on a resolution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v
variable {Q : Type u} {V : Type v}
variable {D : Definition Q V} {o : Order}

structure Coherent (obs : Replies Q V) : Prop where
  bag : ∀ q {b c}, Search.ends (obs q) b → Search.ends (obs q) c → b = c
  winner : ∀ q {xs ys}, Search.once (obs q) (.done xs) → Search.once (obs q) (.done ys) → xs = ys

namespace Resolution

private def Fixed (D : Definition Q V) (o : Order) (obs : Replies Q V) (c : Clause Q V) :=
  (Positive c ∧ ∀ q, Positive (D q)) ∨ (obs = Reported (D.step o) ∧ Coherent obs)

variable {obs : Replies Q V} {a b : Clause Q V}

private theorem Fixed.descend (h : Fixed D o obs a) (step : Positive a → Positive b) :
    Fixed D o obs b := h.imp_left fun p => ⟨step p.1,p.2⟩

private theorem Fixed.call (h : Fixed D o obs a) (q : Q) : Fixed D o obs (D q) :=
  h.imp_left fun p => ⟨p.2 q,p.2⟩

private theorem Fixed.observation (h : Fixed D o obs a) (neg : ¬Positive a) :
    obs = Reported (D.step o) ∧ Coherent obs :=
  h.resolve_left fun p => neg p.1

private theorem family_eq {c : Clause Q V} {A : Family V} (h : Resolution D o c A)
    (fixed : Fixed D o obs c) : ∀ x t, A x t ↔ DerivesUsing D obs c x t := by
  induction h with
  | fail => exact fun _ _ => iff_of_false id (by intro h; cases h)
  | give a =>
    intro x t
    constructor
    · rintro ⟨rfl,rfl⟩
      exact .give
    · intro d
      cases d
      exact ⟨rfl,rfl⟩
  | alt _ _ l r =>
    have left := l (fixed.descend (by intro p; cases p; assumption))
    have right := r (fixed.descend (by intro p; cases p; assumption))
    intro x t
    constructor
    · rintro (⟨_,g,rfl⟩ | ⟨_,g,rfl⟩)
      · exact .left ((left ..).mp g)
      · exact .right ((right ..).mp g)
    · intro d
      cases d with
      | left g => exact Or.inl ⟨_,(left ..).mpr g,rfl⟩
      | right g => exact Or.inr ⟨_,(right ..).mpr g,rfl⟩
  | @use q k A B _ _ child next =>
    have below := child (fixed.call q)
    have more := fun x c (hx : A x c) =>
      next x c hx (fixed.descend (by intro p; cases p with | use h => exact h x))
    intro x t
    constructor
    · rintro ⟨y,e,f,g,j,rfl⟩
      exact .via ((below ..).mp g) ((more y e g ..).mp j)
    · intro d
      cases d with
      | via l r =>
        have g := (below ..).mpr l
        exact ⟨_,_,_,g,(more _ _ g ..).mpr r,rfl⟩
  | absent empty _ later =>
    obtain ⟨rfl,ok⟩ := fixed.observation (by intro p; cases p)
    have child := later (Or.inr ⟨rfl,ok⟩)
    obtain ⟨xs,g,e⟩ := empty
    obtain rfl : xs = [] := by simpa using e
    intro x t
    constructor
    · exact fun h => .absent g ((child ..).mp h)
    · intro h
      cases h with
      | absent _ d => exact (child ..).mpr d
  | present endRun ne =>
    obtain ⟨rfl,ok⟩ := fixed.observation (by intro p; cases p)
    intro x t
    apply iff_of_false id
    intro h
    cases h with
    | absent empty _ => exact ne (ok.bag _ endRun ⟨[],empty,rfl⟩)
  | noWinner empty =>
    obtain ⟨rfl,ok⟩ := fixed.observation (by intro p; cases p)
    obtain ⟨xs,g,e⟩ := empty
    obtain rfl : xs = [] := by simpa using e
    intro x t
    apply iff_of_false id
    intro h
    cases h with
    | one first _ => cases ok.winner _ ((Search.once_empty _).mpr g) first
  | winner first _ later =>
    obtain ⟨rfl,ok⟩ := fixed.observation (by intro p; cases p)
    have child := later (Or.inr ⟨rfl,ok⟩)
    intro x t
    constructor
    · exact fun h => .one first ((child ..).mp h)
    · intro h
      cases h with
      | one other d =>
        cases (List.cons.inj (ok.winner _ first other)).1
        exact (child ..).mpr d
  | collect endRun _ later =>
    obtain ⟨rfl,ok⟩ := fixed.observation (by intro p; cases p)
    have child := later (Or.inr ⟨rfl,ok⟩)
    intro x t
    constructor
    · exact fun h => .collect endRun ((child ..).mp h)
    · intro h
      cases h with
      | collect other d =>
        cases ok.bag _ endRun other
        exact (child ..).mpr d

theorem positive_iff (positive : ∀ q, Positive (D q)) {q : Q} {A : Family V}
    (h : Resolution D o (D q) A) (v : V) (t : Tree V) :
    A v t ↔ Derives D (D q) v t :=
  h.family_eq (Or.inl ⟨positive q,positive⟩) v t

theorem coherent_iff (ok : Coherent (Reported (D.step o))) {c : Clause Q V} {A : Family V}
    (h : Resolution D o c A) (v : V) (t : Tree V) :
    A v t ↔ DerivesUsing D (Reported (D.step o)) c v t :=
  h.family_eq (Or.inr ⟨rfl,ok⟩) v t

end Resolution

theorem Coherent.enumerate (ok : Coherent (Reported (D.step o))) {q : Q} {xs : List V}
    (run : Reported (D.step o) q (.done xs)) :
    Lists (DerivesUsing D (Reported (D.step o)) (D q)) xs := by
  obtain ⟨A,h,listed⟩ := Resolution.resolve run
  exact listed.change (h.coherent_iff ok)

theorem enumerates (positive : ∀ q, Positive (D q)) (q : Q) (xs : List V)
    (run : Reported (D.step o) q (.done xs)) : Lists (Derives D (D q)) xs := by
  obtain ⟨A,h,listed⟩ := Resolution.resolve run
  exact listed.change (h.positive_iff positive)

theorem answers_iff (positive : ∀ q, Positive (D q)) {q : Q} {b : Multiset V}
    (endRun : Equations.Returns (compile D) o q b) (v : V) :
    v ∈ b ↔ ∃ t, Derives D (D q) v t := by
  obtain ⟨xs,run,rfl⟩ := (compile_iff D o q b).mp endRun
  simpa only [Multiset.mem_coe] using (enumerates positive q xs run).support v

theorem unique_bag (positive : ∀ q, Positive (D q)) {p : Order} {q : Q} {b c : Multiset V}
    (first : Equations.Returns (compile D) o q b)
    (second : Equations.Returns (compile D) p q c) : b = c := by
  obtain ⟨xs,r,rfl⟩ := (compile_iff ..).mp first
  obtain ⟨ys,s,rfl⟩ := (compile_iff ..).mp second
  exact Quot.sound ((enumerates positive q xs r).perm (enumerates positive q ys s))

/-- The exact multiplicity of each returned value. Both the number of
copies and the finiteness of the set being counted are conclusions. -/
theorem count_derivations [DecidableEq V] (positive : ∀ q, Positive (D q))
    {q : Q} {b : Multiset V} (endRun : Equations.Returns (compile D) o q b) (v : V) :
    Finite { t // Derives D (D q) v t } ∧
      b.count v = Nat.card { t // Derives D (D q) v t } := by
  obtain ⟨xs,r,rfl⟩ := (compile_iff ..).mp endRun
  rw [Multiset.coe_count]
  exact (enumerates positive q xs r).fibre v

end Mettapedia.GSLT.Compilation.AnswerSearch
