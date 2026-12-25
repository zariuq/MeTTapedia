module

public import Mettapedia.GSLT.LanguageDef.PriorityOrder.Levels
public import Mathlib.Data.Finset.Card

/-!
# Numbers for the levels of a declaration

Many languages do not order their operators by lines such as `Pow > left Mul, Div > left Add`, but
give each operator a number, and each number a side (`Table`). A table `Refines` a declaration if the
numbers fall along every line, the operators of a group have the same number, and the number of a
group has the side that the group names.

* A declaration is consistent exactly if there are such numbers (`consistent_iff_table`). Natural
  numbers suffice.
* What a declaration leaves open, more lines can still settle either way (`taker_none_iff_extends`).
* So a declaration says exactly what all its tables have in common: it gives an operand to an
  operator exactly if every table does (`taker_iff_tables`). It reads a text exactly if all tables
  read it alike (`read_iff_tables`), and refuses the text of an expression exactly if two of them read
  it differently (`read_none_iff_tables`).
* The numbers of finitely many operators can be written as lines. These lines settle all cases between
  them as the numbers do (`taker_lines`), so every text with these operators is read alike
  (`read_lines`).

Numbers relate any two operators, whether this is meant or not. If two languages are joined, their
numbers relate the operators of one to those of the other, while their lines do not (`Examples`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.PriorityOrder

variable {α β L : Type*} {d e : Declaration α} {p q x y z : α}

namespace Table

/-- The numbers say what the lines say. -/
structure Refines [LT L] (t : Table α L) (d : Declaration α) : Prop where
  before : ∀ {x y}, Before d x y → t.level y < t.level x
  together : ∀ {x y}, Together d x y → t.level x = t.level y
  side : ∀ {s x}, (∃ l ∈ d, ∃ g ∈ l, g.side = some s ∧ x ∈ g.members) → t.side (t.level x) = s

theorem Refines.anti [LT L] {t : Table α L} (sub : d ⊆ e) (h : t.Refines e) : t.Refines d where
  before k := h.before (k.mono sub)
  together k := h.together (k.mono sub)
  side := fun ⟨l, hl, rest⟩ => h.side ⟨l, sub hl, rest⟩

theorem Refines.level [LT L] {t : Table α L} (h : t.Refines d) (same : Level d x y) :
    t.level x = t.level y := by
  induction same with
  | refl => rfl
  | tail _ last ih => exact ih.trans (h.together last)

theorem Refines.repeats [LT L] {t : Table α L} (h : t.Refines d) {s : Side} (k : Repeats d s x) :
    t.side (t.level x) = s := by
  obtain ⟨y, same, group⟩ := k
  rw [h.level same]
  exact h.side group

variable [LinearOrder L] {t : Table α L}

theorem Refines.tighter (h : t.Refines d) (k : Tighter d x y) : t.level y < t.level x :=
  tighter_least (R := fun x y => t.level y < t.level x) (fun a b => b.trans a) h.before
    (fun same less => (h.together same).symm ▸ less) (fun less same => h.together same ▸ less) k

/-- Lines that agree with some numbers do not contradict each other. -/
theorem Refines.consistent (h : t.Refines d) : Consistent d where
  irrefl _ cycle := lt_irrefl _ (h.tighter cycle)
  oneSide _ both := by
    have := (h.repeats both.1).symm.trans (h.repeats both.2)
    cases this

/-- What the lines settle, the numbers settle alike. -/
theorem Refines.decision [DecidableEq α] (h : t.Refines d) {u : Taker} (settled : taker d p q = some u) :
    t.decision p q = some u := by
  cases u with
  | first =>
    rcases (taker_first_iff h.consistent).mp settled with k | ⟨same, left⟩
    · simp [Table.decision, h.tighter k]
    · simp [Table.decision, ← h.level same, h.repeats left]
  | second =>
    rcases (taker_second_iff h.consistent).mp settled with k | ⟨same, right⟩
    · simp [Table.decision, h.tighter k, (h.tighter k).not_gt]
    · simp [Table.decision, ← h.level same, h.repeats right]

end Table

/-! ## Every consistent declaration has numbers -/

section Exists

/-- The operators that some group lists. -/
private def listed (d : Declaration α) : List α := d.flatMap fun l => l.flatMap Group.members

private theorem mem_listed : x ∈ listed d ↔ Mentioned d x := by
  simp only [listed, List.mem_flatMap, Mentioned, Together, and_self]

private theorem Level.mentioned (h : Level d x y) (known : Mentioned d x) : Mentioned d y := by
  rcases Relation.ReflTransGen.cases_tail h with same | ⟨_, _, last⟩
  · exact same ▸ known
  · exact last.mentioned.2

private theorem Tighter.mentioned (h : Tighter d x y) : Mentioned d y := by
  have step : ∀ {a b}, Step d a b → Mentioned d b := fun ⟨_, _, _, line, down⟩ =>
    down.mentioned line.mentioned.2
  cases h with
  | single s => exact step s
  | tail _ s => exact step s

private theorem Repeats.mentioned {s : Side} (h : Repeats d s x) : Mentioned d x := by
  obtain ⟨y, same, l, hl, g, hg, _, hy⟩ := h
  exact same.symm.mentioned ⟨l, hl, g, hg, hy, hy⟩

open Classical in
private noncomputable def below (d : Declaration α) (x : α) : Finset α :=
  (listed d).toFinset.filter (Tighter d x)

open Classical in
/-- The place of the first operator of the same level. -/
private noncomputable def place (d : Declaration α) (x : α) : ℕ :=
  (listed d).findIdx fun y => decide (Level d x y)

/-- The number of the looser operators decides first. The place keeps unrelated levels apart. -/
private noncomputable def number (d : Declaration α) (x : α) : ℕ :=
  (below d x).card * ((listed d).length + 1) + place d x

private theorem number_level (h : Level d x y) : number d x = number d y := by
  have one : below d x = below d y := by
    ext z
    simp only [below, Finset.mem_filter]
    exact and_congr_right fun _ => ⟨h.symm.tighter, h.tighter⟩
  have two : place d x = place d y := by
    unfold place
    congr 1
    funext z
    exact decide_eq_decide.mpr ⟨h.symm.trans, h.trans⟩
  rw [number, number, one, two]

private theorem number_tighter (ok : Consistent d) (h : Tighter d x y) : number d y < number d x := by
  classical
  have more : (below d y).card + 1 ≤ (below d x).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).mpr ⟨y, ?_, ?_⟩)
    · obtain ⟨known, less⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨known, h.trans less⟩
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_listed.mpr h.mentioned), h⟩
    · exact fun loop => ok.irrefl y (Finset.mem_filter.mp loop).2
  have small : place d y ≤ (listed d).length := List.findIdx_le_length
  calc number d y < ((below d y).card + 1) * ((listed d).length + 1) := by
        rw [number, Nat.add_one_mul]; omega
    _ ≤ (below d x).card * ((listed d).length + 1) := Nat.mul_le_mul_right _ more
    _ ≤ number d x := Nat.le_add_right ..

open Classical in
private theorem level_at_place (inside : place d x < (listed d).length) :
    ∃ z, (listed d)[place d x]? = some z ∧ Level d x z :=
  ⟨_, List.getElem?_eq_getElem inside, of_decide_eq_true (List.findIdx_getElem (w := inside))⟩

/-- Two levels with operators in the lines have different numbers. -/
private theorem level_of_number (known : Mentioned d x) (same : number d x = number d y) : Level d x y := by
  classical
  have small (z : α) : place d z < (listed d).length + 1 := Nat.lt_succ_of_le List.findIdx_le_length
  have places : place d x = place d y := by
    have := congrArg (· % ((listed d).length + 1)) same
    simpa only [number, Nat.mul_add_mod_of_lt (small _)] using this
  have inside : place d x < (listed d).length := List.findIdx_lt_length.mpr
    ⟨x, mem_listed.mpr known, decide_eq_true (Level.refl x)⟩
  obtain ⟨z, found, up⟩ := level_at_place inside
  obtain ⟨z', found', up'⟩ := level_at_place (d := d) (x := y) (places ▸ inside)
  rw [places, found'] at found
  exact up.trans (Option.some.inj found ▸ up').symm

open Classical in
/-- **Consistent lines can be given numbers.** -/
theorem Consistent.exists_table (ok : Consistent d) : ∃ t : Table α ℕ, t.Refines d := by
  refine ⟨⟨number d, fun l => if ∃ x, number d x = l ∧ Repeats d .right x then .right else .left⟩,
    fun h => number_tighter ok h.tighter, fun h => number_level (.single h), ?_⟩
  rintro s x ⟨l, hl, g, hg, side, hx⟩
  have own : Repeats d s x := ⟨x, .refl x, l, hl, g, hg, side, hx⟩
  cases s with
  | right => exact ite_eq_left ⟨x, rfl, own⟩
  | left =>
    refine ite_eq_right ?_
    rintro ⟨y, same, right⟩
    exact ok.oneSide x ⟨own, right.level (level_of_number right.mentioned same)⟩

/-- **Lines are consistent exactly if there are numbers that say what they say.** -/
theorem consistent_iff_table : Consistent d ↔ ∃ t : Table α ℕ, t.Refines d :=
  ⟨Consistent.exists_table, fun ⟨_, h⟩ => h.consistent⟩

end Exists

/-! ## What is open can be settled either way -/

section Extend

/-- The first operator is at least as tight as the second one. -/
private def AtLeast (d : Declaration α) (x y : α) : Prop := Tighter d x y ∨ Level d x y

private theorem Tighter.atLeast (h : Tighter d x y) (k : AtLeast d y z) : Tighter d x z :=
  k.elim h.trans h.level

private theorem AtLeast.tighter (h : AtLeast d x y) (k : Tighter d y z) : Tighter d x z :=
  h.elim (·.trans k) (·.tighter k)

private theorem AtLeast.trans (h : AtLeast d x y) (k : AtLeast d y z) : AtLeast d x z :=
  k.elim (fun k => .inl (h.tighter k)) fun k => h.imp (·.level k) (·.trans k)

private theorem level_append {l : Line α} (own : ∀ {x y}, Together [l] x y → x = y) :
    Level (d ++ [l]) x y ↔ Level d x y := by
  refine ⟨fun h => ?_, .mono (List.subset_append_left _ _)⟩
  induction h with
  | refl => exact .refl _
  | tail _ last ih =>
    obtain ⟨k, hk, rest⟩ := last
    rcases List.mem_append.mp hk with hk | hk
    · exact ih.tail ⟨k, hk, rest⟩
    · exact own ⟨k, hk, rest⟩ ▸ ih

/-- A line for two levels that are not related: `p` becomes tighter than `q`. -/
theorem Consistent.above (ok : Consistent d) (notBelow : ¬ Tighter d q p) (apart : ¬ Level d p q) :
    Consistent (d ++ [[⟨none, [p]⟩, ⟨none, [q]⟩]]) := by
  have own : ∀ {x y}, Together [[⟨none, [p]⟩, ⟨none, [q]⟩]] x y → x = y := by
    rintro x y ⟨l, hl, g, hg, hx, hy⟩
    simp only [List.mem_singleton] at hl
    subst hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp_all
  have same : ∀ {x y}, Together (d ++ [[⟨none, [p]⟩, ⟨none, [q]⟩]]) x y → Level d x y := fun h =>
    (level_append own).mp (.single h)
  have away : ¬ AtLeast d q p := fun h => h.elim notBelow fun k => apart k.symm
  have order : ∀ {x y}, Tighter (d ++ [[⟨none, [p]⟩, ⟨none, [q]⟩]]) x y →
      Tighter d x y ∨ (AtLeast d x p ∧ AtLeast d q y) := by
    intro x y h
    refine tighter_least (R := fun x y => Tighter d x y ∨ (AtLeast d x p ∧ AtLeast d q y))
      ?_ ?_ ?_ ?_ h
    · rintro a b c (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
      · exact .inl (h.trans k)
      · exact .inr ⟨.inl (h.atLeast k), k'⟩
      · exact .inr ⟨h, .inl (h'.tighter k)⟩
      · exact absurd (h'.trans k) away
    · rintro a b ⟨l, hl, g, k, sub, ha, hb⟩
      rcases List.mem_append.mp hl with hl | hl
      · exact .inl (Before.tighter ⟨l, hl, g, k, sub, ha, hb⟩)
      · obtain rfl := List.mem_singleton.mp hl
        have pair : [g, k] = [⟨none, [p]⟩, ⟨none, [q]⟩] := sub.eq_of_length rfl
        cases pair
        obtain rfl := List.mem_singleton.mp ha
        obtain rfl := List.mem_singleton.mp hb
        exact .inr ⟨.inr (.refl _), .inr (.refl _)⟩
    · rintro a b c h (k | ⟨k, k'⟩)
      · exact .inl ((same h).tighter k)
      · exact .inr ⟨AtLeast.trans (.inr (same h)) k, k'⟩
    · rintro a b c (h | ⟨h, h'⟩) k
      · exact .inl (h.level (same k))
      · exact .inr ⟨h, h'.trans (.inr (same k))⟩
  have sides : ∀ {s x}, Repeats (d ++ [[⟨none, [p]⟩, ⟨none, [q]⟩]]) s x → Repeats d s x := by
    rintro s x ⟨y, up, l, hl, g, hg, side, hy⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact ⟨y, (level_append own).mp up, l, hl, g, hg, side, hy⟩
    · obtain rfl := List.mem_singleton.mp hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> cases side
  exact ⟨fun x cycle => (order cycle).elim (ok.irrefl x) fun ⟨up, down⟩ => away (down.trans up),
    fun x both => ok.oneSide x ⟨sides both.1, sides both.2⟩⟩

private def opposite : Side → Side
  | .left => .right
  | .right => .left

/-- A line for a level that does not repeat from the other side. -/
private theorem Consistent.sided {s : Side} (ok : Consistent d) (free : ¬ Repeats d (opposite s) p) :
    Consistent (d ++ [[⟨some s, [p]⟩]]) := by
  have own : ∀ {x y}, Together [[⟨some s, [p]⟩]] x y → x = y := by
    rintro x y ⟨l, hl, g, hg, hx, hy⟩
    simp_all
  have order : ∀ {x y}, Tighter (d ++ [[⟨some s, [p]⟩]]) x y → Tighter d x y := by
    intro x y h
    refine tighter_least Tighter.trans ?_
      (fun h k => ((level_append own).mp (.single h)).tighter k)
      (fun h k => h.level ((level_append own).mp (.single k))) h
    rintro a b ⟨l, hl, g, k, sub, ha, hb⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact Before.tighter ⟨l, hl, g, k, sub, ha, hb⟩
    · obtain rfl := List.mem_singleton.mp hl
      exact absurd sub.length_le (by simp)
  have sides : ∀ {u x}, Repeats (d ++ [[⟨some s, [p]⟩]]) u x → Repeats d u x ∨ (u = s ∧ Level d x p) := by
    rintro u x ⟨y, up, l, hl, g, hg, side, hy⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact .inl ⟨y, (level_append own).mp up, l, hl, g, hg, side, hy⟩
    · obtain rfl := List.mem_singleton.mp hl
      obtain rfl := List.mem_singleton.mp hg
      obtain rfl := List.mem_singleton.mp hy
      exact .inr ⟨(Option.some.inj side).symm, (level_append own).mp up⟩
  refine ⟨fun x cycle => ok.irrefl x (order cycle), fun x both => ?_⟩
  rcases sides both.1 with left | ⟨side, same⟩ <;> rcases sides both.2 with right | ⟨side', same'⟩
  · exact ok.oneSide x ⟨left, right⟩
  · cases side'
    exact free (left.level same')
  · cases side
    exact free (right.level same)
  · cases side.trans side'.symm

variable [DecidableEq α]

/-- **A declaration leaves an operand open exactly if more lines can still give it to either
operator.** -/
theorem taker_none_iff_extends (ok : Consistent d) :
    taker d p q = none ↔ ∃ e f : Declaration α, d ⊆ e ∧ d ⊆ f ∧ Consistent e ∧ Consistent f ∧
      taker e p q = some .first ∧ taker f p q = some .second := by
  constructor
  · intro free
    obtain ⟨notAbove, notBelow, sideless⟩ := (taker_none_iff ok).mp free
    by_cases same : Level d p q
    · obtain ⟨noLeft, noRight⟩ := sideless same
      refine ⟨_, _, List.subset_append_left _ _, List.subset_append_left _ _,
        ok.sided (s := .left) noRight, ok.sided (s := .right) noLeft, ?_, ?_⟩
      · exact (taker_first_iff (ok.sided (s := .left) noRight)).mpr
          (.inr ⟨same.mono (List.subset_append_left _ _), p, .refl p, _,
            List.mem_append_right _ (List.mem_singleton_self _), _, List.mem_singleton_self _, rfl,
            List.mem_singleton_self _⟩)
      · exact (taker_second_iff (ok.sided (s := .right) noLeft)).mpr
          (.inr ⟨same.mono (List.subset_append_left _ _), p, .refl p, _,
            List.mem_append_right _ (List.mem_singleton_self _), _, List.mem_singleton_self _, rfl,
            List.mem_singleton_self _⟩)
    · have line (a b : α) : Tighter (d ++ [[⟨none, [a]⟩, ⟨none, [b]⟩]]) a b :=
        Before.tighter ⟨_, List.mem_append_right _ (List.mem_singleton_self _), _, _, .refl _,
          List.mem_singleton_self _, List.mem_singleton_self _⟩
      exact ⟨_, _, List.subset_append_left _ _, List.subset_append_left _ _,
        ok.above notBelow same, ok.above notAbove fun h => same h.symm,
        (taker_first_iff (ok.above notBelow same)).mpr (.inl (line p q)),
        (taker_second_iff (ok.above notAbove fun h => same h.symm)).mpr (.inl (line q p))⟩
  · rintro ⟨e, f, left, right, he, hf, first, second⟩
    cases settled : taker d p q with
    | none => rfl
    | some t =>
      have one := (taker_mono left he settled).symm.trans first
      have two := (taker_mono right hf settled).symm.trans second
      cases one.symm.trans two

/-- **A declaration gives an operand to an operator exactly if all its tables do.** -/
theorem taker_iff_tables (ok : Consistent d) {u : Taker} :
    taker d p q = some u ↔ ∀ t : Table α ℕ, t.Refines d → t.decision p q = some u := by
  refine ⟨fun settled t h => h.decision settled, fun all => ?_⟩
  cases settled : taker d p q with
  | some v =>
    obtain ⟨t, h⟩ := ok.exists_table
    exact (h.decision settled).symm.trans (all t h)
  | none =>
    obtain ⟨e, f, left, right, he, hf, first, second⟩ := (taker_none_iff_extends ok).mp settled
    obtain ⟨t, ht⟩ := he.exists_table
    obtain ⟨t', ht'⟩ := hf.exists_table
    have one := (ht.decision first).symm.trans (all t (ht.anti left))
    have two := (ht'.decision second).symm.trans (all t' (ht'.anti right))
    cases one.trans two.symm

/-- **A declaration reads a text exactly if all its tables read it alike.** -/
theorem read_iff_tables (ok : Consistent d) {ts : List (Token α β)} {v : Expr α β} :
    read (taker d) ts = some v ↔ ∀ t : Table α ℕ, t.Refines d → read t.decision ts = some v := by
  refine ⟨fun h t refines => read_mono (fun _ _ _ => refines.decision) h, fun all => ?_⟩
  obtain ⟨t, refines⟩ := ok.exists_table
  refine read_eq_some_iff.mpr ⟨(read_eq_some_iff.mp (all t refines)).1, fun s hs => ?_⟩
  exact (taker_iff_tables ok).mpr fun t refines => (read_eq_some_iff.mp (all t refines)).2 s hs

/-- **The text of an expression is refused exactly if two tables of the declaration read it
differently.** -/
theorem read_none_iff_tables (ok : Consistent d) {v : Expr α β} :
    read (taker d) v.text = none ↔ ∃ t t' : Table α ℕ, t.Refines d ∧ t'.Refines d ∧
      read t.decision v.text ≠ read t'.decision v.text := by
  constructor
  · intro refused
    by_contra alike
    obtain ⟨t, refines⟩ := ok.exists_table
    obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp (Table.read_isSome (t := t) v)
    have all : ∀ t' : Table α ℕ, t'.Refines d → read t'.decision v.text = some w := fun t' refines' => by
      by_contra other
      exact alike ⟨t', t, refines', refines, fun same => other (same.trans found)⟩
    rw [(read_iff_tables ok).mpr all] at refused
    cases refused
  · rintro ⟨t, t', refines, refines', different⟩
    cases found : read (taker d) v.text with
    | none => rfl
    | some w =>
      exact absurd (((read_iff_tables ok).mp found t refines).trans
        ((read_iff_tables ok).mp found t' refines').symm) different

end Extend

/-! ## Numbers as lines -/

section Operators

/-- The operator that a token stands for. -/
def Token.operator? : Token α β → Option α
  | .pre p | .post p | .bin p => some p
  | .atom _ | .opening | .closing => none

private def written (e : Expr α β) : List α := e.text.filterMap Token.operator?

private theorem written_paren {e : Expr α β} : written (.paren e) = written e :=
  List.filterMap_append.trans (List.append_nil _)

private theorem written_pre {e : Expr α β} : written (.pre p e) = p :: written e := rfl

private theorem written_post {e : Expr α β} : written (.post e p) = written e ++ [p] := List.filterMap_append

private theorem written_bin {l r : Expr α β} : written (.bin l p r) = written l ++ p :: written r :=
  List.filterMap_append

private theorem atStart_written : ∀ e : Expr α β, e.atStart ⊆ written e
  | .atom _ | .paren _ | .pre _ _ => List.nil_subset _
  | .post e p => by
    rw [written_post]
    exact List.cons_subset.mpr ⟨List.mem_append_right _ (List.mem_singleton_self _),
      List.subset_append_of_subset_left _ (atStart_written e)⟩
  | .bin l p r => by
    rw [written_bin]
    exact List.cons_subset.mpr ⟨List.mem_append_right _ List.mem_cons_self,
      List.subset_append_of_subset_left _ (atStart_written l)⟩

private theorem atEnd_written : ∀ e : Expr α β, e.atEnd ⊆ written e
  | .atom _ | .paren _ | .post _ _ => List.nil_subset _
  | .pre p e => List.cons_subset_cons p (atEnd_written e)
  | .bin l p r => by
    rw [written_bin]
    exact List.subset_append_of_subset_right _ (List.cons_subset_cons p (atEnd_written r))

private theorem places_written : ∀ (e : Expr α β), ∀ s ∈ e.places, s.left ∈ written e ∧ s.right ∈ written e
  | .atom _, _, h => nomatch h
  | .paren e, s, h => by
    rw [written_paren]
    exact places_written e s h
  | .pre p e, s, h => by
    rw [written_pre]
    rcases List.mem_append.mp h with h | h
    · exact (places_written e s h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (atStart_written e hq)⟩
  | .post e q, s, h => by
    rw [written_post]
    rcases List.mem_append.mp h with h | h
    · exact (places_written e s h).imp (List.mem_append_left _) (List.mem_append_left _)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_append_left _ (atEnd_written e hp),
        List.mem_append_right _ (List.mem_singleton_self _)⟩
  | .bin l q r, s, h => by
    rw [written_bin]
    rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp h with h | h
    · exact (places_written l s h).imp (List.mem_append_left _) (List.mem_append_left _)
    · exact (places_written r s h).imp (fun k => List.mem_append_right _ (List.mem_cons_of_mem _ k))
        fun k => List.mem_append_right _ (List.mem_cons_of_mem _ k)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_append_left _ (atEnd_written l hp), List.mem_append_right _ List.mem_cons_self⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_append_right _ List.mem_cons_self,
        List.mem_append_right _ (List.mem_cons_of_mem _ (atStart_written r hp))⟩

/-- Only the cases between the operators of a text matter for its reading. -/
theorem read_congr {dec dec' : Decision α} {ts : List (Token α β)}
    (same : ∀ p ∈ ts.filterMap Token.operator?, ∀ q ∈ ts.filterMap Token.operator?,
      dec p q = dec' p q) : read dec ts = read dec' ts := by
  refine Option.ext fun e => ?_
  rw [read_eq_some_iff, read_eq_some_iff]
  refine and_congr_right fun text => forall₂_congr fun t ht => ?_
  obtain ⟨left, right⟩ := places_written e t ht
  rw [same _ (text ▸ left) _ (text ▸ right)]

end Operators

namespace Table

variable [LinearOrder L]

/-- What the numbers say about these operators, in lines: one for each pair with different numbers,
and one group for each pair with the same number. -/
def lines (t : Table α L) (ops : List α) : Declaration α :=
  ops.flatMap fun x => ops.flatMap fun y =>
    if t.level y < t.level x then [[⟨none, [x]⟩, ⟨none, [y]⟩]]
    else if t.level x = t.level y then [[⟨some (t.side (t.level x)), [x, y]⟩]] else []

variable {t : Table α L} {ops : List α}

theorem mem_lines {l : Line α} : l ∈ t.lines ops ↔ ∃ x ∈ ops, ∃ y ∈ ops,
    (t.level y < t.level x ∧ l = [⟨none, [x]⟩, ⟨none, [y]⟩]) ∨
      (t.level x = t.level y ∧ l = [⟨some (t.side (t.level x)), [x, y]⟩]) := by
  simp only [lines, List.mem_flatMap]
  refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => ?_
  split_ifs with less same
  · simp [less, less.ne']
  · simp [same]
  · simp [less, same]

theorem refines_lines : t.Refines (t.lines ops) where
  before := by
    rintro x y ⟨l, hl, g, h, sub, hx, hy⟩
    obtain ⟨a, _, b, _, ⟨less, rfl⟩ | ⟨_, rfl⟩⟩ := mem_lines.mp hl
    · have pair : [g, h] = [⟨none, [a]⟩, ⟨none, [b]⟩] := sub.eq_of_length rfl
      cases pair
      obtain rfl := List.mem_singleton.mp hx
      obtain rfl := List.mem_singleton.mp hy
      exact less
    · exact absurd sub.length_le (by simp)
  together := by
    rintro x y ⟨l, hl, g, hg, hx, hy⟩
    obtain ⟨a, _, b, _, ⟨_, rfl⟩ | ⟨same, rfl⟩⟩ := mem_lines.mp hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp_all
    · obtain rfl := List.mem_singleton.mp hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  side := by
    rintro s x ⟨l, hl, g, hg, side, hx⟩
    obtain ⟨a, _, b, _, ⟨_, rfl⟩ | ⟨same, rfl⟩⟩ := mem_lines.mp hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> cases side
    · obtain rfl := List.mem_singleton.mp hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Option.some.inj side
      · exact same ▸ Option.some.inj side

/-- **The lines settle every case between the operators as the numbers do.** -/
theorem taker_lines [DecidableEq α] (hp : p ∈ ops) (hq : q ∈ ops) :
    taker (t.lines ops) p q = t.decision p q := by
  have ok := (refines_lines (t := t) (ops := ops)).consistent
  have above {x y : α} (hx : x ∈ ops) (hy : y ∈ ops) (less : t.level y < t.level x) :
      Tighter (t.lines ops) x y :=
    Before.tighter ⟨_, mem_lines.mpr ⟨x, hx, y, hy, .inl ⟨less, rfl⟩⟩, _, _, .refl _,
      List.mem_singleton_self _, List.mem_singleton_self _⟩
  have settled : ∃ u, taker (t.lines ops) p q = some u := by
    rcases lt_trichotomy (t.level p) (t.level q) with less | same | more
    · exact ⟨_, (taker_second_iff ok).mpr (.inl (above hq hp less))⟩
    · have line := mem_lines.mpr ⟨p, hp, q, hq, .inr ⟨same, rfl⟩⟩
      have level : Level (t.lines ops) p q :=
        .single ⟨_, line, _, List.mem_singleton_self _, by simp, by simp⟩
      have repeats : Repeats (t.lines ops) (t.side (t.level p)) p :=
        ⟨p, .refl p, _, line, _, List.mem_singleton_self _, rfl, by simp⟩
      cases side : t.side (t.level p) with
      | left => exact ⟨_, (taker_first_iff ok).mpr (.inr ⟨level, side ▸ repeats⟩)⟩
      | right => exact ⟨_, (taker_second_iff ok).mpr (.inr ⟨level, side ▸ repeats⟩)⟩
    · exact ⟨_, (taker_first_iff ok).mpr (.inl (above hp hq more))⟩
  obtain ⟨u, found⟩ := settled
  rw [found, refines_lines.decision found]

/-- **Every text with these operators is read by the lines as it is read by the numbers.** -/
theorem read_lines [DecidableEq α] {ts : List (Token α β)}
    (known : ∀ p ∈ ts.filterMap Token.operator?, p ∈ ops) :
    read (taker (t.lines ops)) ts = read t.decision ts :=
  read_congr fun p hp q hq => taker_lines (known p hp) (known q hq)

end Table

/-! ## Examples -/

namespace Examples

open Op

/-- The numbers of `Levels` say what the lines of `arithmetic` say, and in addition where the sign
stands. -/
example : taker arithmetic mul add = some .first ∧ numbers.decision mul add = some .first ∧
    taker arithmetic neg mul = none ∧ numbers.decision neg mul = some .second := by decide

/-- Two languages each have one operator, without a side. No line relates `a and b` to `x + y`, so the
joined declaration refuses `1 + 2 and 3`. Numbers always relate the two operators, and nobody who
wrote them had to think of it. -/
example :
    let joined : Declaration Op := [[⟨none, [add]⟩]] ++ [[⟨none, [eq]⟩]]
    taker joined add eq = none ∧ ∀ t : Table Op ℕ, t.decision add eq ≠ none :=
  ⟨by decide, fun _ => Table.decision_ne_none _ _⟩

end Examples

end Mettapedia.GSLT.LanguageDef.PriorityOrder
