module

public import Mettapedia.GSLT.Compilation.Correctness.PlacesOfScopedRules

/-!
# Observing steps of collections

A quotient of the members need not be a quotient of sets. If two
different members look the same and one changes its visible state, the
other still stands for the old state. A single set element cannot do
both. This obstruction characterizes exactness on the entire powerset.

Bags keep the missing multiplicity. A rule can move several occurrences
in one firing and test the selected, produced and remaining bags jointly.
The test must descend; it need not factor into separate tests per member.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.AlikePlaces.MemberObservations

variable {α β : Type*} {p : α → β} {R : α → α → Prop} {S : β → β → Prop}

/-- Exact one-step observation from every representative. -/
def Exact (p : α → β) (R : α → α → Prop) (S : β → β → Prop) : Prop :=
  ∀ x v, S (p x) v ↔ ∃ y, R x y ∧ v = p y

theorem Exact.runs (h : Exact p R S) {n : ℕ} {x : α} {v : β} :
    Runs S n (p x) v ↔ ∃ y, Runs R n x y ∧ v = p y := by
  constructor
  · intro run
    generalize he : p x = u at run
    induction run generalizing x with
    | refl => exact ⟨x, .refl _, he.symm⟩
    | head first _ ih =>
      subst he
      obtain ⟨y, step, eq⟩ := (h x _).mp first
      obtain ⟨z, rest, hz⟩ := ih eq.symm
      exact ⟨z, .head step rest, hz⟩
  · rintro ⟨y, run, rfl⟩
    induction run with
    | refl => exact .refl _
    | @head _ x y _ step _ ih => exact .head ((h x _).mpr ⟨y, step, rfl⟩) ih

/-- Replace a whole member. Equal results coalesce. -/
def SetMove (R : α → α → Prop) (s t : Set α) : Prop :=
  ∃ x ∈ s, ∃ y, R x y ∧ t = insert y (s \ {x})

def Separated (p : α → β) (R : α → α → Prop) : Prop :=
  ∀ ⦃x y z⦄, R x y → p x ≠ p y → p z = p x → z = x

private theorem image_move (sep : Separated p R) (s : Set α) {x y : α} (go : R x y) :
    p '' (insert y (s \ {x})) = insert (p y) (p '' s \ {p x}) := by
  ext b
  simp only [Set.image_insert_eq, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro (rfl | ⟨z, ⟨hz, ne⟩, rfl⟩)
    · exact Or.inl rfl
    by_cases same : p z = p y
    · exact Or.inl same
    exact Or.inr ⟨⟨z, hz, rfl⟩, fun e => ne (sep go (fun a => same (e.trans a)) e)⟩
  · rintro (rfl | ⟨⟨z, hz, rfl⟩, ne⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨z, ⟨hz, fun e => ne (congrArg p e)⟩, rfl⟩

/-- The extra condition for sets is necessary even if one only asks
for forward preservation. Two elements witness every failure. -/
theorem set_exact_iff (h : Exact p R S) :
    Exact (Set.image p) (SetMove R) (SetMove S) ↔ Separated p R := by
  constructor
  · intro exactSet x y z step diff same
    by_contra ne
    have move : SetMove R {x, z} (insert y ({x, z} \ {x})) :=
      ⟨x, by simp, y, step, rfl⟩
    have projected := (exactSet _ _).mpr ⟨_, move, rfl⟩
    have src : p '' ({x, z} : Set α) = {p x} := by simp [same]
    rw [src] at projected
    obtain ⟨b, hb, c, _, out⟩ := projected
    have : b = p x := hb
    subst b
    have only : p '' (insert y ({x, z} \ {x})) = {c} := by rw [out]; simp
    have left : p x ∈ ({c} : Set β) := by
      rw [← only]
      exact ⟨z, by simp [ne], same⟩
    have right : p y ∈ ({c} : Set β) := by
      rw [← only]
      exact ⟨y, by simp, rfl⟩
    exact diff ((Set.mem_singleton_iff.mp left).trans (Set.mem_singleton_iff.mp right).symm)
  · intro sep s v
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, b, step, rfl⟩
      obtain ⟨y, go, rfl⟩ := (h x b).mp step
      exact ⟨_, ⟨x, hx, y, go, rfl⟩, (image_move sep s go).symm⟩
    · rintro ⟨_, ⟨x, hx, y, go, rfl⟩, rfl⟩
      exact ⟨p x, ⟨x, hx, rfl⟩, p y, (h x _).mpr ⟨y, go, rfl⟩, image_move sep s go⟩


/-- Moving a bag of distinct occurrences is possible exactly when
each of its (possibly repeated) labels can move. -/
theorem Exact.batch (h : Exact p R S) :
    Exact (Multiset.map p) (Multiset.Rel R) (Multiset.Rel S) := by
  intro xs
  induction xs using Multiset.induction_on with
  | empty => intro ys; simp
  | cons x xs ih =>
    intro ys
    rw [Multiset.map_cons, Multiset.rel_cons_left]
    constructor
    · rintro ⟨b, bs, first, rest, rfl⟩
      obtain ⟨y, go, rfl⟩ := (h x b).mp first
      obtain ⟨zs, steps, rfl⟩ := (ih bs).mp rest
      exact ⟨y ::ₘ zs, .cons go steps, by simp⟩
    · rintro ⟨zs, steps, rfl⟩
      obtain ⟨y, ys, go, rest, rfl⟩ := Multiset.rel_cons_left.mp steps
      exact ⟨p y, ys.map p, (h x _).mpr ⟨y, go, rfl⟩, (ih _).mpr ⟨ys, rest, rfl⟩, by simp⟩

private theorem split_map (p : α → β) (xs : Multiset α) (take leave : Multiset β)
    (eq : xs.map p = take + leave) :
    ∃ a b, xs = a + b ∧ a.map p = take ∧ b.map p = leave := by
  induction take using Multiset.induction_on generalizing xs with
  | empty => exact ⟨0, xs, by simp, by simp, by simpa using eq⟩
  | cons y ys ih =>
    rw [Multiset.cons_add] at eq
    have mem : y ∈ xs.map p := eq ▸ Multiset.mem_cons_self _ _
    obtain ⟨x, hit, rfl⟩ := Multiset.mem_map.mp mem
    obtain ⟨zs, rfl⟩ := Multiset.exists_cons_of_mem hit
    rw [Multiset.map_cons, Multiset.cons_inj_right] at eq
    obtain ⟨a, b, rfl, head, tail⟩ := ih zs eq
    exact ⟨x ::ₘ a, b, by simp, by simp [head], tail⟩

/-- Fire a rule on any selected subbag. It may change the number
of members. The residual is preserved and can be tested by the guard. -/
def Fire (rule : Multiset α → Multiset α → Prop) (guard : Multiset α → Multiset α → Multiset α → Prop)
    (s t : Multiset α) : Prop :=
  ∃ a b rest, s = a + rest ∧ t = b + rest ∧ rule a b ∧ guard a b rest

theorem Exact.fire {rule : Multiset α → Multiset α → Prop} {view : Multiset β → Multiset β → Prop}
    (h : Exact (Multiset.map p) rule view) {g : Multiset α → Multiset α → Multiset α → Prop}
    {k : Multiset β → Multiset β → Multiset β → Prop}
    (test : ∀ a b rest, g a b rest ↔ k (a.map p) (b.map p) (rest.map p)) :
    Exact (Multiset.map p) (Fire rule g) (Fire view k) := by
  intro xs v
  constructor
  · rintro ⟨take, give, leave, eq, rfl, moves, allowed⟩
    obtain ⟨a, rest, rfl, rfl, rfl⟩ := split_map p xs take leave eq
    obtain ⟨b, localMoves, rfl⟩ := (h _ _).mp moves
    exact ⟨b + rest, ⟨a, b, rest, rfl, rfl, localMoves, (test _ _ _).mpr allowed⟩, by simp⟩
  · rintro ⟨_, ⟨a, b, rest, rfl, rfl, moves, allowed⟩, rfl⟩
    exact ⟨_, _, _, Multiset.map_add _ _ _, Multiset.map_add _ _ _,
      (h _ _).mpr ⟨b, moves, rfl⟩, (test _ _ _).mp allowed⟩

/-- The selected occurrences each move once; the guard can inspect
the participants, results and residual together. -/
abbrev BagMove (R : α → α → Prop) := Fire (Multiset.Rel R)

theorem Exact.bag (h : Exact p R S) {g : Multiset α → Multiset α → Multiset α → Prop}
    {k : Multiset β → Multiset β → Multiset β → Prop}
    (test : ∀ a b rest, g a b rest ↔ k (a.map p) (b.map p) (rest.map p)) :
    Exact (Multiset.map p) (BagMove R g) (BagMove S k) :=
  h.batch.fire test


open ScopedRules
open Mettapedia.OSLF.Binding (Signature Ctx)

variable {L : Signature} {rules : Rules L} {G : Groups L} {seen : G.K → Prop}
    {Γ : Ctx L} {s : L.Srt}

/-- The member observer computed from scoped rules, with the original
binder context and sort. No choice of concrete representatives is needed. -/
theorem scoped_exact (reads : Reads rules G seen)
    {Q : Program G.ar fun c => Option (G.Lab c)} (goes : reads.reading.Goes Q) :
    Exact (fun t : Scoped L Γ s => reads.reading.view (G.tree t))
      (Step rules) (reads.reading.Step Q) := by
  intro t v
  rw [Program.Reading.step_view_iff goes]
  constructor
  · rintro ⟨u, move, rfl⟩
    obtain ⟨z, step, rfl⟩ := (reads.step_tree_iff t).mp move
    exact ⟨z, step, rfl⟩
  · rintro ⟨z, step, rfl⟩
    exact ⟨G.tree z, (reads.step_tree_iff t).mpr ⟨z, step, rfl⟩, rfl⟩

/-- A rule synchronizes exactly k participants. The others cannot
supply any of the k steps; repetitions really are separate occurrences. -/
theorem scoped_quorum (reads : Reads rules G seen)
    {Q : Program G.ar fun c => Option (G.Lab c)} (goes : reads.reading.Goes Q)
    (k n : ℕ) (start : Multiset (Scoped L Γ s)) :
    let view := fun t : Scoped L Γ s => reads.reading.view (G.tree t)
    ∀ goal, Runs (BagMove (reads.reading.Step Q) (fun a _ _ => a.card = k)) n (start.map view) goal ↔
      ∃ last, Runs (BagMove (Step rules) (fun a _ _ => a.card = k)) n start last ∧ goal = last.map view := by
  intro view goal
  have one := scoped_exact (Γ := Γ) (s := s) reads goes
  exact (one.bag (g := fun a _ _ => a.card = k) (k := fun a _ _ => a.card = k)
    (fun _ _ _ => by simp)).runs



/-- For *sets* of scoped terms the very same observer works precisely
when each visibly changing source term is alone in its fibre. -/
theorem scoped_set_iff (reads : Reads rules G seen)
    {Q : Program G.ar fun c => Option (G.Lab c)} (goes : reads.reading.Goes Q) :
    let view := fun t : Scoped L Γ s => reads.reading.view (G.tree t)
    Exact (Set.image view) (SetMove (Step rules)) (SetMove (reads.reading.Step Q)) ↔
      Separated view (Step rules) :=
  set_exact_iff (scoped_exact reads goes)

/-! ## Controls: two hidden identities with one visible bit -/

namespace Controls

/-- Only the visible bit is changed; identities are retained. -/
def Finish (x y : Bool × Bool) : Prop := x.1 = false ∧ y = (true, x.2)
def Light (u v : Bool) : Prop := u = false ∧ v = true

theorem finish_exact : Exact Prod.fst Finish Light := by
  intro x v
  constructor
  · rintro ⟨off, rfl⟩
    exact ⟨(true, x.2), ⟨off, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨off, rfl⟩, rfl⟩
    exact ⟨off, rfl⟩

theorem pair_in_a_bag :
    Exact (Multiset.map Prod.fst)
      (BagMove Finish (fun a _ _ => a.card = 2))
      (BagMove Light (fun a _ _ => a.card = 2)) :=
  finish_exact.bag (fun _ _ _ => by simp)

theorem lost_in_a_set : ¬ Exact (Set.image Prod.fst) (SetMove Finish) (SetMove Light) := by
  intro exactSet
  have sep := (set_exact_iff finish_exact).mp exactSet
  have bad := sep (x := (false, true)) (z := (false, false)) (y := (true, true))
    ⟨rfl, rfl⟩ (by decide) rfl
  contradiction


/-- The two finished states may be identified. The only source of a
visible change is the unique unfinished state. -/
theorem merge_finished :
    Exact (Set.image (Option.isSome : Option Bool → Bool))
      (SetMove (fun x y => x = none ∧ y.isSome = true)) (SetMove Light) := by
  have one : Exact (Option.isSome : Option Bool → Bool)
      (fun x y => x = none ∧ y.isSome = true) Light := by
    intro x v
    constructor
    · rintro ⟨off, rfl⟩
      exact ⟨some true, ⟨by cases x <;> simp_all, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨rfl, hy⟩, rfl⟩
      exact ⟨rfl, hy⟩
  apply (set_exact_iff one).mpr
  rintro _ _ z ⟨rfl, _⟩ _ same
  cases z <;> simp_all

/-- A guard testing hidden identity cannot be read from multiplicities. -/
theorem hidden_guard :
    ¬ ∃ test : Multiset Bool → Prop, ∀ xs : Multiset (Bool × Bool),
      ((false, true) ∈ xs ↔ test (xs.map Prod.fst)) := by
  rintro ⟨test, correct⟩
  have yes := (correct {(false, true)}).mp (by simp)
  have no := (correct {(false, false)}).mpr (by simpa using yes)
  simp at no

end Controls

end Mettapedia.GSLT.AlikePlaces.MemberObservations
