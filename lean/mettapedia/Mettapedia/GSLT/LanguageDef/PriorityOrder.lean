module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Dedup
public import Mathlib.Order.Defs.Unbundled

/-!
# The order of the operators of a notation

A notation says how tightly its operators bind by lines such as

    right Pow > left Mul, Div > left Add, Sub

The operators of one group stand at one level, and a group may name the side from which they
repeat. The tightest group comes first. A declaration is a list of lines and is read as a whole:

* groups which share an operator are one level, in however many lines they stand (`Level`);
* an operator is tighter than another if some line puts it in an earlier group, or if this follows
  in several steps (`Tighter`).

The order is partial. What the lines do not relate stays unrelated: nothing is guessed from the
place of a declaration. `Tighter` is the least relation with these properties (`tighter_least`).

A declaration is `Consistent` if no operator is tighter than itself and no level repeats from both
sides. `fault?` computes the closure and finds the first fault. It finds none exactly for the
consistent declarations (`fault?_eq_none_iff`). A longer declaration has a larger order
(`Tighter.mono`), so a consistent declaration has only consistent parts (`Consistent.anti`).

`taker` says which of two neighbouring operators takes the operand between them. A later line can
settle an open case and never changes a settled one (`taker_mono`).

Danielsson and Norell also leave operators unrelated. Their relation is an acyclic graph and is not
closed under transitivity. Here it is closed, so two lines can relate operators which stand in no
line together.

## References

* A. Aasa, Precedences in specifications and implementations of programming languages, 1995.
* N. A. Danielsson and U. Norell, Parsing mixfix operators, 2011.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.PriorityOrder

/-- The side from which the operators of a level repeat: `a - b - c` is `(a - b) - c` from the
left. -/
inductive Side where
  | left | right
  deriving DecidableEq, Repr

/-- Operators of one level, and the side from which they repeat, if the group names one. -/
structure Group (α : Type*) where
  side : Option Side
  members : List α
  deriving DecidableEq, Repr

/-- The groups of one line, the tightest first. -/
abbrev Line (α : Type*) := List (Group α)

/-- All lines of a notation. Their order carries no meaning. -/
abbrev Declaration (α : Type*) := List (Line α)

def Group.map {α β : Type*} (f : α → β) (g : Group α) : Group β := ⟨g.side, g.members.map f⟩

/-- Rename the operators of a line. -/
def Line.map {α β : Type*} (f : α → β) (l : Line α) : Line β := List.map (Group.map f) l

variable {α β : Type*}

/-! ## What a declaration says -/

section Meaning

variable (d : Declaration α)

/-- Two operators written in one group. -/
def Together (x y : α) : Prop := ∃ l ∈ d, ∃ g ∈ l, x ∈ g.members ∧ y ∈ g.members

/-- Two operators of one level: groups which share an operator are one level. -/
def Level : α → α → Prop := Relation.ReflTransGen (Together d)

/-- Some line puts the first operator in an earlier group than the second. -/
def Before (x y : α) : Prop :=
  ∃ l ∈ d, ∃ g h : Group α, [g, h].Sublist l ∧ x ∈ g.members ∧ y ∈ h.members

/-- A line relates the two levels. -/
def Step (x y : α) : Prop := ∃ a b, Level d x a ∧ Before d a b ∧ Level d b y

/-- The first operator binds tighter than the second. -/
def Tighter : α → α → Prop := Relation.TransGen (Step d)

/-- The level of an operator repeats from a side. -/
def Repeats (s : Side) (x : α) : Prop :=
  ∃ y, Level d x y ∧ ∃ l ∈ d, ∃ g ∈ l, g.side = some s ∧ y ∈ g.members

/-- No operator is tighter than itself, and no level repeats from both sides. -/
structure Consistent : Prop where
  irrefl : ∀ x, ¬ Tighter d x x
  oneSide : ∀ x, ¬ (Repeats d .left x ∧ Repeats d .right x)

end Meaning

section Laws

variable {d e : Declaration α} {x y z : α}

theorem Together.symm (h : Together d x y) : Together d y x := by
  obtain ⟨l, hl, g, hg, hx, hy⟩ := h
  exact ⟨l, hl, g, hg, hy, hx⟩

theorem Level.refl (x : α) : Level d x x := Relation.ReflTransGen.refl

theorem Level.symm (h : Level d x y) : Level d y x := by
  induction h with
  | refl => exact .refl x
  | tail _ last ih => exact .head last.symm ih

theorem Level.trans (h : Level d x y) (k : Level d y z) : Level d x z :=
  Relation.ReflTransGen.trans h k

/-- To stand on one level is an equivalence. -/
theorem level_equivalence (d : Declaration α) : Equivalence (Level d) :=
  ⟨Level.refl, Level.symm, Level.trans⟩

theorem Before.step (h : Before d x y) : Step d x y := ⟨x, y, .refl x, h, .refl y⟩

theorem Before.tighter (h : Before d x y) : Tighter d x y := .single h.step

theorem Tighter.trans (h : Tighter d x y) (k : Tighter d y z) : Tighter d x z :=
  Relation.TransGen.trans h k

theorem Level.step (h : Level d x y) (k : Step d y z) : Step d x z := by
  obtain ⟨a, b, up, line, down⟩ := k
  exact ⟨a, b, h.trans up, line, down⟩

theorem Step.level (h : Step d x y) (k : Level d y z) : Step d x z := by
  obtain ⟨a, b, up, line, down⟩ := h
  exact ⟨a, b, up, line, down.trans k⟩

/-- The order relates levels: it does not see which operator of a level is meant. -/
theorem Level.tighter (h : Level d x y) (k : Tighter d y z) : Tighter d x z := by
  obtain ⟨_, first, rest⟩ := Relation.TransGen.head'_iff.mp k
  exact Relation.TransGen.head' (h.step first) rest

theorem Tighter.level (h : Tighter d x y) (k : Level d y z) : Tighter d x z := by
  cases h with
  | single s => exact .single (s.level k)
  | tail t s => exact .tail t (s.level k)

theorem Repeats.level {s : Side} (h : Repeats d s x) (same : Level d x y) : Repeats d s y := by
  obtain ⟨z, other, rest⟩ := h
  exact ⟨z, same.symm.trans other, rest⟩

/-- **The order of a declaration is the least one**: it is contained in every transitive relation
which orders the groups of each line and does not separate the operators of one group. -/
theorem tighter_least {R : α → α → Prop} (trans : ∀ {a b c}, R a b → R b c → R a c)
    (line : ∀ {a b}, Before d a b → R a b)
    (left : ∀ {a b c}, Together d a b → R b c → R a c)
    (right : ∀ {a b c}, R a b → Together d b c → R a c)
    (h : Tighter d x y) : R x y := by
  have up : ∀ {a b c}, Level d a b → R b c → R a c := by
    intro a b c h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head first _ ih => exact fun r => left first (ih r)
  have down : ∀ {a b c}, R a b → Level d b c → R a c := by
    intro a b c r h
    induction h with
    | refl => exact r
    | tail _ last ih => exact right ih last
  have one : ∀ {a b}, Step d a b → R a b := fun ⟨_, _, u, l, v⟩ => down (up u (line l)) v
  induction h with
  | single s => exact one s
  | tail _ s ih => exact trans ih (one s)

/-! ### More lines -/

theorem Together.mono (sub : d ⊆ e) (h : Together d x y) : Together e x y := by
  obtain ⟨l, hl, rest⟩ := h
  exact ⟨l, sub hl, rest⟩

theorem Level.mono (sub : d ⊆ e) (h : Level d x y) : Level e x y :=
  Relation.ReflTransGen.mono (fun _ _ => Together.mono sub) _ _ h

theorem Before.mono (sub : d ⊆ e) (h : Before d x y) : Before e x y := by
  obtain ⟨l, hl, rest⟩ := h
  exact ⟨l, sub hl, rest⟩

theorem Step.mono (sub : d ⊆ e) (h : Step d x y) : Step e x y := by
  obtain ⟨a, b, up, line, down⟩ := h
  exact ⟨a, b, up.mono sub, line.mono sub, down.mono sub⟩

/-- **More lines only add to the order.** -/
theorem Tighter.mono (sub : d ⊆ e) (h : Tighter d x y) : Tighter e x y :=
  Relation.TransGen.mono (fun _ _ => Step.mono sub) _ _ h

theorem Repeats.mono {s : Side} (sub : d ⊆ e) (h : Repeats d s x) : Repeats e s x := by
  obtain ⟨y, same, l, hl, rest⟩ := h
  exact ⟨y, same.mono sub, l, sub hl, rest⟩

/-- A part of a consistent declaration is consistent. -/
theorem Consistent.anti (sub : d ⊆ e) (h : Consistent e) : Consistent d :=
  ⟨fun x cycle => h.irrefl x (cycle.mono sub),
    fun x both => h.oneSide x ⟨both.1.mono sub, both.2.mono sub⟩⟩

/-- Neither the order of the lines nor their repetition matters. -/
theorem consistent_congr (same : ∀ l, l ∈ d ↔ l ∈ e) : Consistent d ↔ Consistent e :=
  ⟨Consistent.anti fun l h => (same l).mpr h, Consistent.anti fun l h => (same l).mp h⟩

/-! ### Consistent declarations -/

theorem Consistent.asymm (ok : Consistent d) (h : Tighter d x y) : ¬ Tighter d y x :=
  fun k => ok.irrefl x (h.trans k)

theorem Consistent.not_level (ok : Consistent d) (h : Tighter d x y) : ¬ Level d x y :=
  fun same => ok.irrefl x (h.level same.symm)

/-- The operators of a consistent declaration are strictly ordered. -/
theorem Consistent.strictOrder (ok : Consistent d) : IsStrictOrder α (Tighter d) where
  irrefl := ok.irrefl
  trans _ _ _ := Tighter.trans

theorem consistent_nil : Consistent ([] : Declaration α) := by
  have noStep : ∀ {x y : α}, ¬ Step [] x y := fun ⟨_, _, _, ⟨_, line, _⟩, _⟩ => List.not_mem_nil line
  refine ⟨fun x cycle => ?_, fun x ⟨⟨_, _, _, line, _⟩, _⟩ => List.not_mem_nil line⟩
  cases cycle with
  | single s => exact noStep s
  | tail _ s => exact noStep s

/-! ### Renaming -/

theorem Before.map (f : α → β) (h : Before d x y) : Before (d.map (Line.map f)) (f x) (f y) := by
  obtain ⟨l, hl, g, k, sub, hx, hy⟩ := h
  exact ⟨_, List.mem_map_of_mem hl, _, _, sub.map (Group.map f),
    List.mem_map_of_mem hx, List.mem_map_of_mem hy⟩

theorem Together.map (f : α → β) (h : Together d x y) : Together (d.map (Line.map f)) (f x) (f y) := by
  obtain ⟨l, hl, g, hg, hx, hy⟩ := h
  exact ⟨_, List.mem_map_of_mem hl, _, List.mem_map_of_mem hg,
    List.mem_map_of_mem hx, List.mem_map_of_mem hy⟩

/-- Renaming the operators keeps every relation between them. -/
theorem Tighter.map (f : α → β) (h : Tighter d x y) : Tighter (d.map (Line.map f)) (f x) (f y) := by
  have level : ∀ {a b}, Level d a b → Level (d.map (Line.map f)) (f a) (f b) :=
    fun h => Relation.ReflTransGen.lift f (fun _ _ => Together.map f) _ _ h
  exact Relation.TransGen.lift f
    (fun _ _ ⟨a, b, up, line, down⟩ => ⟨f a, f b, level up, line.map f, level down⟩) _ _ h

end Laws

/-! ## Computing the closure -/

section Closure

variable [DecidableEq α]

/-- Add the pairs which two listed pairs give through `k`. -/
def through (pairs : List (α × α)) (k : α) : List (α × α) :=
  (pairs ++ (pairs.filter (·.2 = k)).flatMap fun a =>
    (pairs.filter (·.1 = k)).map fun b => (a.1, b.2)).dedup

theorem mem_through {pairs : List (α × α)} {k x y : α} :
    (x, y) ∈ through pairs k ↔ (x, y) ∈ pairs ∨ ((x, k) ∈ pairs ∧ (k, y) ∈ pairs) := by
  simp only [through, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_map, decide_eq_true_eq, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (h | ⟨a, b, ⟨ha, rfl⟩, c, e, ⟨hb, rfl⟩, rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨ha, hb⟩
  · rintro (h | ⟨ha, hb⟩)
    · exact .inl h
    · exact .inr ⟨x, k, ⟨ha, rfl⟩, k, y, ⟨hb, rfl⟩, rfl, rfl⟩

/-- The transitive closure of finitely many pairs, one intermediate element after the other. -/
def closure (pairs : List (α × α)) : List (α × α) :=
  (pairs.map Prod.fst).dedup.foldl through pairs

/-- What two pairs give through `k` is listed. -/
private def Closed (pairs : List (α × α)) (k : α) : Prop :=
  ∀ x y, (x, k) ∈ pairs → (k, y) ∈ pairs → (x, y) ∈ pairs

private theorem closed_self (pairs : List (α × α)) (k : α) : Closed (through pairs k) k := by
  intro x y hx hy
  have left : (x, k) ∈ pairs := (mem_through.mp hx).elim id And.left
  have right : (k, y) ∈ pairs := (mem_through.mp hy).elim id And.right
  exact mem_through.mpr (.inr ⟨left, right⟩)

private theorem closed_through {pairs : List (α × α)} {k : α} (closed : Closed pairs k) (m : α) :
    Closed (through pairs m) k := by
  intro x y hx hy
  rcases mem_through.mp hx with hx | ⟨xm, mk⟩ <;> rcases mem_through.mp hy with hy | ⟨km, my⟩
  · exact mem_through.mpr (.inl (closed x y hx hy))
  · exact mem_through.mpr (.inr ⟨closed x m hx km, my⟩)
  · exact mem_through.mpr (.inr ⟨xm, closed m y mk hy⟩)
  · exact mem_through.mpr (.inr ⟨xm, my⟩)

private theorem fold_closed (keys : List α) (pairs : List (α × α)) :
    (∀ p ∈ pairs, p ∈ keys.foldl through pairs) ∧
      (∀ k, Closed pairs k → Closed (keys.foldl through pairs) k) ∧
      ∀ k ∈ keys, Closed (keys.foldl through pairs) k := by
  induction keys generalizing pairs with
  | nil => exact ⟨fun _ => id, fun _ => id, fun _ h => absurd h List.not_mem_nil⟩
  | cons m rest ih =>
    obtain ⟨keeps, stays, new⟩ := ih (through pairs m)
    refine ⟨fun p hp => keeps p (mem_through.mpr (.inl hp)),
      fun k closed => stays k (closed_through closed m), fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact stays k (closed_self pairs k)
    · exact new k hk

private theorem fold_sound {R : α → α → Prop} (keys : List α) (pairs : List (α × α))
    (sound : ∀ x y, (x, y) ∈ pairs → Relation.TransGen R x y) (x y : α)
    (h : (x, y) ∈ keys.foldl through pairs) : Relation.TransGen R x y := by
  induction keys generalizing pairs with
  | nil => exact sound x y h
  | cons m rest ih =>
    refine ih (through pairs m) (fun a b hab => ?_) h
    rcases mem_through.mp hab with hab | ⟨am, mb⟩
    · exact sound a b hab
    · exact (sound a m am).trans (sound m b mb)

/-- **The computed closure is the transitive closure.** -/
theorem mem_closure {pairs : List (α × α)} {x y : α} :
    (x, y) ∈ closure pairs ↔ Relation.TransGen (fun a b => (a, b) ∈ pairs) x y := by
  constructor
  · exact fold_sound _ _ (fun _ _ h => .single h) x y
  · intro h
    obtain ⟨keeps, -, closed⟩ := fold_closed (pairs.map Prod.fst).dedup pairs
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact keeps _ h
    | @head a b first later ih =>
      have source : b ∈ (pairs.map Prod.fst).dedup := by
        obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp later
        exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(b, c), hc, rfl⟩)
      exact closed b source a y (keeps _ first) ih

end Closure

/-! ## Deciding a declaration -/

section Decision

/-- All pairs of operators written in one group. -/
def together (d : Declaration α) : List (α × α) :=
  d.flatMap fun l => l.flatMap fun g => g.members.flatMap fun x => g.members.map fun y => (x, y)

theorem mem_together {d : Declaration α} {x y : α} : (x, y) ∈ together d ↔ Together d x y := by
  simp only [together, Together, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨l, hl, g, hg, a, ha, b, hb, rfl, rfl⟩
    exact ⟨l, hl, g, hg, ha, hb⟩
  · rintro ⟨l, hl, g, hg, ha, hb⟩
    exact ⟨l, hl, g, hg, x, ha, y, hb, rfl, rfl⟩

/-- The pairs of operators of an earlier and of a later group of one line. -/
def lineBefore : Line α → List (α × α)
  | [] => []
  | g :: rest => (g.members.flatMap fun x => (List.flatMap Group.members rest).map fun y => (x, y)) ++
      lineBefore rest

theorem mem_lineBefore {l : Line α} {x y : α} :
    (x, y) ∈ lineBefore l ↔ ∃ g h : Group α, [g, h].Sublist l ∧ x ∈ g.members ∧ y ∈ h.members := by
  induction l with
  | nil => simp [lineBefore]
  | cons first rest ih =>
    simp only [lineBefore, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq, ih,
      List.cons_sublist_cons', List.singleton_sublist]
    constructor
    · rintro (⟨a, ha, b, ⟨h, hh, hb⟩, rfl, rfl⟩ | ⟨g, h, sub, hx, hy⟩)
      · exact ⟨first, h, .inr ⟨rfl, hh⟩, ha, hb⟩
      · exact ⟨g, h, .inl sub, hx, hy⟩
    · rintro ⟨g, h, sub | ⟨rfl, hh⟩, hx, hy⟩
      · exact .inr ⟨g, h, sub, hx, hy⟩
      · exact .inl ⟨x, hx, y, ⟨h, hh, hy⟩, rfl, rfl⟩

theorem mem_before {d : Declaration α} {x y : α} :
    (x, y) ∈ List.flatMap lineBefore d ↔ Before d x y := by
  simp only [List.mem_flatMap, mem_lineBefore, Before]

/-- An operator which some group lists. -/
def Mentioned (d : Declaration α) (x : α) : Prop := Together d x x

theorem Together.mentioned {d : Declaration α} {x y : α} (h : Together d x y) :
    Mentioned d x ∧ Mentioned d y := by
  obtain ⟨l, hl, g, hg, hx, hy⟩ := h
  exact ⟨⟨l, hl, g, hg, hx, hx⟩, ⟨l, hl, g, hg, hy, hy⟩⟩

theorem Before.mentioned {d : Declaration α} {x y : α} (h : Before d x y) :
    Mentioned d x ∧ Mentioned d y := by
  obtain ⟨l, hl, g, k, sub, hx, hy⟩ := h
  exact ⟨⟨l, hl, g, sub.subset (by simp), hx, hx⟩, ⟨l, hl, k, sub.subset (by simp), hy, hy⟩⟩

variable [DecidableEq α]

/-- The pairs of operators of one level, among those which some group lists. -/
def levels (d : Declaration α) : List (α × α) := closure (together d)

theorem mem_levels_right {d : Declaration α} {x y : α} (known : Mentioned d y) :
    (x, y) ∈ levels d ↔ Level d x y := by
  rw [levels, mem_closure]
  simp only [mem_together]
  refine ⟨Relation.TransGen.to_reflTransGen, fun h => ?_⟩
  rcases Relation.ReflTransGen.cases_tail h with same | ⟨z, before, last⟩
  · exact same ▸ .single known
  · exact Relation.TransGen.tail' before last

theorem mem_levels_left {d : Declaration α} {x y : α} (known : Mentioned d x) :
    (x, y) ∈ levels d ↔ Level d x y := by
  rw [levels, mem_closure]
  simp only [mem_together]
  refine ⟨Relation.TransGen.to_reflTransGen, fun h => ?_⟩
  rcases Relation.ReflTransGen.cases_head h with same | ⟨z, first, later⟩
  · exact same ▸ .single known
  · exact Relation.TransGen.head' first later

/-- The pairs of levels which a line relates. -/
def steps (d : Declaration α) : List (α × α) :=
  let same := levels d
  ((List.flatMap lineBefore d).flatMap fun p =>
    (same.filter (·.2 = p.1)).flatMap fun a =>
      (same.filter (·.1 = p.2)).map fun b => (a.1, b.2)).dedup

theorem mem_steps {d : Declaration α} {x y : α} : (x, y) ∈ steps d ↔ Step d x y := by
  simp only [steps, List.mem_dedup, List.mem_flatMap, List.mem_filter, List.mem_map,
    decide_eq_true_eq, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨l, hl, line⟩, u, v, ⟨hu, rfl⟩, w, z, ⟨hz, rfl⟩, rfl, rfl⟩
    have before : Before d v w := mem_before.mp (List.mem_flatMap.mpr ⟨l, hl, line⟩)
    exact ⟨v, w, (mem_levels_right before.mentioned.1).mp hu, before,
      (mem_levels_left before.mentioned.2).mp hz⟩
  · rintro ⟨a, b, up, before, down⟩
    obtain ⟨l, hl, line⟩ := List.mem_flatMap.mp (mem_before.mpr before)
    exact ⟨a, b, ⟨l, hl, line⟩, x, a, ⟨(mem_levels_right before.mentioned.1).mpr up, rfl⟩,
      b, y, ⟨(mem_levels_left before.mentioned.2).mpr down, rfl⟩, rfl, rfl⟩

/-- The pairs of which the first operator is tighter. -/
def tighter (d : Declaration α) : List (α × α) := closure (steps d)

theorem mem_tighter {d : Declaration α} {x y : α} : (x, y) ∈ tighter d ↔ Tighter d x y := by
  rw [tighter, mem_closure]
  simp only [mem_steps]
  exact Iff.rfl

/-- The operators whose level repeats from a side. -/
def repeating (d : Declaration α) (s : Side) : List α :=
  let named := d.flatMap fun l => (l.filter (·.side = some s)).flatMap Group.members
  ((levels d).filter (·.2 ∈ named)).map Prod.fst

theorem mem_repeating {d : Declaration α} {s : Side} {x : α} : x ∈ repeating d s ↔ Repeats d s x := by
  simp only [repeating, List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq,
    Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨y, same, l, hl, g, ⟨hg, side⟩, hy⟩
    exact ⟨y, (mem_levels_right ⟨l, hl, g, hg, hy, hy⟩).mp same, l, hl, g, hg, side, hy⟩
  · rintro ⟨y, same, l, hl, g, hg, side, hy⟩
    exact ⟨y, (mem_levels_right ⟨l, hl, g, hg, hy, hy⟩).mpr same, l, hl, g, ⟨hg, side⟩, hy⟩

/-- Why a declaration gives no order. -/
inductive Fault (α : Type*) where
  /-- These operators are tighter than themselves. -/
  | cycle (operators : List α)
  /-- The levels of these operators repeat from the left and from the right. -/
  | twoSides (operators : List α)
  deriving DecidableEq, Repr

/-- Rename the operators of a fault. -/
def Fault.map {β : Type*} (f : α → β) : Fault α → Fault β
  | .cycle operators => .cycle (operators.map f)
  | .twoSides operators => .twoSides (operators.map f)

/-- Compute the closure of a declaration and look for a fault. -/
def fault? (d : Declaration α) : Option (Fault α) :=
  match ((tighter d).filter fun p => p.1 = p.2).map Prod.fst,
      (repeating d .left).filter (· ∈ repeating d .right) with
  | [], [] => none
  | [], both => some (.twoSides both.dedup)
  | cycle, _ => some (.cycle cycle.dedup)

/-- **A declaration has no fault exactly when its closure is irreflexive and the sides agree.** -/
theorem fault?_eq_none_iff {d : Declaration α} : fault? d = none ↔ Consistent d := by
  have cycle : ((tighter d).filter fun p => p.1 = p.2).map Prod.fst = [] ↔ ∀ x, ¬ Tighter d x x := by
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq, Prod.forall]
    exact ⟨fun h x k => h x x (mem_tighter.mpr k) rfl,
      fun h x y k same => h x (mem_tighter.mp (same ▸ k))⟩
  have both : (repeating d .left).filter (· ∈ repeating d .right) = [] ↔
      ∀ x, ¬ (Repeats d .left x ∧ Repeats d .right x) := by
    simp only [List.filter_eq_nil_iff, decide_eq_true_eq, mem_repeating, not_and]
  unfold fault?
  constructor
  · intro found
    split at found
    · rename_i noCycle noBoth
      exact ⟨cycle.mp noCycle, both.mp noBoth⟩
    all_goals contradiction
  · intro ok
    rw [cycle.mpr ok.irrefl, both.mpr ok.oneSide]

/-- The operators a fault names are those which are at fault. -/
theorem fault?_eq_cycle {d : Declaration α} {xs : List α} (h : fault? d = some (.cycle xs)) (x : α) :
    x ∈ xs ↔ Tighter d x x := by
  unfold fault? at h
  split at h <;> cases h
  simp only [List.mem_dedup, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨y, k, same⟩ => mem_tighter.mp (same ▸ k), fun k => ⟨x, mem_tighter.mpr k, rfl⟩⟩

theorem fault?_eq_twoSides {d : Declaration α} {xs : List α} (h : fault? d = some (.twoSides xs)) (x : α) :
    x ∈ xs ↔ Repeats d .left x ∧ Repeats d .right x := by
  unfold fault? at h
  split at h <;> cases h
  simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq, mem_repeating]

instance (d : Declaration α) : Decidable (Consistent d) :=
  decidable_of_iff _ fault?_eq_none_iff

instance (d : Declaration α) : DecidableRel (Tighter d) := fun _ _ =>
  decidable_of_iff _ mem_tighter

instance (d : Declaration α) (s : Side) : DecidablePred (Repeats d s) := fun _ =>
  decidable_of_iff _ mem_repeating

instance (d : Declaration α) : DecidableRel (Level d) := fun x y =>
  decidable_of_iff (x = y ∨ (x, y) ∈ levels d) <| by
    constructor
    · rintro (rfl | h)
      · exact .refl x
      · exact Relation.ReflTransGen.mono (fun _ _ => mem_together.mp) _ _ (mem_closure.mp h).to_reflTransGen
    · intro h
      rcases Relation.ReflTransGen.cases_head h with same | ⟨z, first, -⟩
      · exact .inl same
      · exact .inr ((mem_levels_left first.mentioned.1).mpr h)

/-! ## The operand between two operators -/

/-- Which of two neighbouring operators takes the operand between them. -/
inductive Taker where
  | first | second
  deriving DecidableEq, Repr

/-- The tighter operator takes the operand. On one level the side decides from which it repeats.
Otherwise the declaration leaves it open. -/
def taker (d : Declaration α) (p q : α) : Option Taker :=
  if Tighter d p q then some .first
  else if Tighter d q p then some .second
  else if Level d p q then
    if Repeats d .left p then some .first
    else if Repeats d .right p then some .second else none
  else none

variable {d e : Declaration α} {p q : α}

theorem taker_first_iff (ok : Consistent d) :
    taker d p q = some .first ↔ Tighter d p q ∨ (Level d p q ∧ Repeats d .left p) := by
  unfold taker
  split_ifs with a b c l r <;> simp_all
  exact fun same => absurd same (ok.not_level b ·.symm)

theorem taker_second_iff (ok : Consistent d) :
    taker d p q = some .second ↔ Tighter d q p ∨ (Level d p q ∧ Repeats d .right p) := by
  unfold taker
  split_ifs with a b c l r <;> simp_all
  · exact ⟨ok.asymm a, fun same => absurd same (ok.not_level a)⟩
  · exact fun right => ok.oneSide p ⟨l, right⟩

/-- The declaration leaves an operand open when it relates the operators in no way, or when they
stand on one level which does not repeat. -/
theorem taker_none_iff (ok : Consistent d) :
    taker d p q = none ↔ ¬ Tighter d p q ∧ ¬ Tighter d q p ∧
      (Level d p q → ¬ Repeats d .left p ∧ ¬ Repeats d .right p) := by
  have first := taker_first_iff (p := p) (q := q) ok
  have second := taker_second_iff (p := p) (q := q) ok
  rcases h : taker d p q with _ | (_ | _) <;> simp_all <;> tauto

/-- **More lines never change a settled case.** They can only settle an open one. -/
theorem taker_mono (sub : d ⊆ e) (ok : Consistent e) {t : Taker} (h : taker d p q = some t) :
    taker e p q = some t := by
  cases t with
  | first =>
    rw [taker_first_iff ok]
    exact ((taker_first_iff (ok.anti sub)).mp h).imp (.mono sub) (.imp (.mono sub) (.mono sub))
  | second =>
    rw [taker_second_iff ok]
    exact ((taker_second_iff (ok.anti sub)).mp h).imp (.mono sub) (.imp (.mono sub) (.mono sub))

/-- Seen from the other side, the looser of two operators gives the operand away. -/
theorem taker_swap (ok : Consistent d) (h : Tighter d p q) :
    taker d p q = some .first ∧ taker d q p = some .second :=
  ⟨(taker_first_iff ok).mpr (.inl h), (taker_second_iff ok).mpr (.inl h)⟩

end Decision

/-! ## Examples -/

namespace Examples

inductive Op where
  | pow | mul | div | add | sub | neg | eq
  deriving DecidableEq, Repr

open Op

/-- `right pow > left mul, div > left add, sub` and `add > eq`. -/
def arithmetic : Declaration Op :=
  [[⟨some .right, [pow]⟩, ⟨some .left, [mul, div]⟩, ⟨some .left, [add, sub]⟩], [⟨none, [add]⟩, ⟨none, [eq]⟩]]

example : Consistent arithmetic := by decide

/-- Two lines give one order: `pow` stands before `eq` in no line. -/
example : Tighter arithmetic pow eq ∧ ¬ Before arithmetic pow eq := by
  refine ⟨by decide, fun h => ?_⟩
  have := mem_before.mpr h
  revert this
  decide

example : taker arithmetic mul add = some .first := by decide
example : taker arithmetic sub mul = some .second := by decide
/-- `a - b - c` is `(a - b) - c`, and `a ^ b ^ c` is `a ^ (b ^ c)`. -/
example : taker arithmetic sub sub = some .first ∧ taker arithmetic pow pow = some .second := by decide

/-- No line mentions `neg`, so it is related to nothing, and `eq` does not repeat. -/
example : taker arithmetic neg mul = none ∧ taker arithmetic mul neg = none ∧
    taker arithmetic eq eq = none := by decide

/-- Two lines which each are consistent can contradict each other. -/
example : Consistent [[⟨none, [mul]⟩, ⟨none, [add]⟩]] ∧ Consistent [[⟨none, [add]⟩, ⟨none, [mul]⟩]] ∧
    fault? [[⟨none, [mul]⟩, ⟨none, [add]⟩], [⟨none, [add]⟩, ⟨none, [mul]⟩]] = some (.cycle [mul, add]) := by
  decide

/-- A level is what groups share, so these two lines make `sub` repeat from both sides. -/
example : fault? [[⟨some .left, [add, sub]⟩], [⟨some .right, [sub]⟩]] = some (.twoSides [add, sub]) := by
  decide

/-- The side of a level holds for all its operators, whichever line names it. -/
example : taker [[⟨some .left, [add]⟩], [⟨none, [add, sub]⟩]] sub add = some .first := by decide

end Examples

end Mettapedia.GSLT.LanguageDef.PriorityOrder
