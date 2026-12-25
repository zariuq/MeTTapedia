module

public import Mettapedia.GSLT.LanguageDef.PriorityOrder.Reading
public import Mathlib.Order.UpperLower.Basic

/-!
# Grammars with a nonterminal for each level

A grammar of operators often has one nonterminal for each level, as in

    E0 ::= E1 | E0 "+" E1        E1 ::= E2 | E1 "*" E2

A phrase has the level of its outermost operator, and an operator says which levels its operands may
have (`Levels`). The reader of `PriorityOrder.Reading` only decides which of two neighbouring
operators takes the operand between them. Suppose that a phrase may stand wherever a looser one may,
and that no operand is looser than its operator (`Graded`). Then:

* The reader returns every expression that the grammar derives (`Derives.read`). If each operator of
  a text stands between its operands, the grammar also derives what the reader returns
  (`derives_iff_read`). In general the reader accepts more: no operand stands between the operators
  of `a * - b`, but the grammar refuses this text if `-` is looser than `*` (`Examples`).
* The grammar is unambiguous exactly if no operand can go to both of its neighbours
  (`unambiguous_iff`).

A `Table` is the usual case. It gives each operator a number, and each number a side from which its
operators repeat. Its grammar is unambiguous, and every expression has a reading. If one of two
operators with the same number repeats from the left and the other one from the right, the grammar is
ambiguous (`Examples`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.PriorityOrder

variable {α β L : Type*}

/-- A grammar of operators in which each phrase has a level. An operator builds a phrase of its own
level. It admits a set of levels for the operand before it, and one for the operand behind it. -/
structure Levels (α β L : Type*) where
  level : α → L
  atom : β → L
  first : α → Set L
  last : α → Set L

namespace Levels

/-- The phrases whose level belongs to a set. An expression in brackets may stand everywhere. -/
inductive Derives (g : Levels α β L) : Set L → Expr α β → Prop
  | atom {s : Set L} {b : β} (h : g.atom b ∈ s) : Derives g s (.atom b)
  | paren {s : Set L} {e : Expr α β} (inner : Derives g Set.univ e) : Derives g s (.paren e)
  | pre {s : Set L} {p : α} {e : Expr α β} (h : g.level p ∈ s) (operand : Derives g (g.last p) e) :
    Derives g s (.pre p e)
  | post {s : Set L} {e : Expr α β} {q : α} (h : g.level q ∈ s) (operand : Derives g (g.first q) e) :
    Derives g s (.post e q)
  | bin {s : Set L} {l r : Expr α β} {p : α} (h : g.level p ∈ s) (left : Derives g (g.first p) l)
    (right : Derives g (g.last p) r) : Derives g s (.bin l p r)

/-- The operand between `p` and `q` can go to this one of them: the phrase that it then builds may
stand beside the other one. -/
def Takes (g : Levels α β L) (p q : α) : Taker → Prop
  | .first => g.level p ∈ g.first q
  | .second => g.level q ∈ g.last p

/-- No operand can go to both of its neighbours. -/
def Separated (g : Levels α β L) : Prop := ∀ p q, ¬ (g.Takes p q .first ∧ g.Takes p q .second)

/-- The decision gives an operand to an operator exactly if the grammar can. -/
def Decides (g : Levels α β L) (dec : Decision α) : Prop := ∀ p q t, dec p q = some t ↔ g.Takes p q t

/-- A phrase may stand wherever a looser one may, and no operand is looser than its operator. -/
structure Graded [Preorder L] (g : Levels α β L) : Prop where
  first_upper : ∀ q, IsUpperSet (g.first q)
  last_upper : ∀ p, IsUpperSet (g.last p)
  first_le : ∀ q, ∀ l ∈ g.first q, g.level q ≤ l
  last_le : ∀ p, ∀ l ∈ g.last p, g.level p ≤ l

variable {g : Levels α β L} {dec : Decision α} {s t : Set L} {e f : Expr α β}

/-- A phrase may stand in every place that admits more levels. -/
theorem Derives.mono (sub : s ⊆ t) (h : g.Derives s e) : g.Derives t e := by
  cases h with
  | atom h => exact .atom (sub h)
  | paren inner => exact .paren inner
  | pre h operand => exact .pre (sub h) operand
  | post h operand => exact .post (sub h) operand
  | bin h left right => exact .bin (sub h) left right

/-- A grammar has a decision exactly if no operand can go to both of its neighbours. -/
theorem exists_decides_iff : (∃ dec, g.Decides dec) ↔ g.Separated := by
  classical
  constructor
  · rintro ⟨dec, agree⟩ p q ⟨first, second⟩
    have both := ((agree p q _).mpr first).symm.trans ((agree p q _).mpr second)
    cases both
  · intro sep
    refine ⟨fun p q => if g.Takes p q .first then some .first
      else if g.Takes p q .second then some .second else none, fun p q t => ?_⟩
    have := sep p q
    cases t <;> dsimp only <;> split_ifs <;> simp_all

section Graded

variable [Preorder L]

/-- Every operator at the end of a phrase is at least as tight as the phrase has to be. -/
theorem Derives.atEnd (ok : g.Graded) (h : g.Derives s e) (up : IsUpperSet s) :
    ∀ p ∈ e.atEnd, g.level p ∈ s := by
  induction h with
  | atom | paren | post => exact fun _ h => absurd h List.not_mem_nil
  | @pre s p e own _ ih | @bin s l e p own _ _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact own
    · exact up (ok.last_le p _ (ih (ok.last_upper p) q hq)) own

/-- Every operator at the start of a phrase is at least as tight as the phrase has to be. -/
theorem Derives.atStart (ok : g.Graded) (h : g.Derives s e) (up : IsUpperSet s) :
    ∀ p ∈ e.atStart, g.level p ∈ s := by
  induction h with
  | atom | paren | pre => exact fun _ h => absurd h List.not_mem_nil
  | @post s e p own _ ih | @bin s e r p own _ _ ih _ =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact own
    · exact up (ok.first_le p _ (ih (ok.first_upper p) q hq)) own

/-- In a derived expression each operand between two operators went to one that can take it. -/
theorem Derives.takes (ok : g.Graded) (h : g.Derives s e) :
    ∀ t ∈ e.places, g.Takes t.left t.right t.taker := by
  induction h with
  | atom => exact fun _ h => absurd h List.not_mem_nil
  | paren _ ih => exact ih
  | pre _ operand ih =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih t ht
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      exact operand.atStart ok (ok.last_upper _) q hq
  | post _ operand ih =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih t ht
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      exact operand.atEnd ok (ok.first_upper _) q hq
  | bin _ left right ihl ihr =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact (List.mem_append.mp ht).elim (ihl t) (ihr t)
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
        exact left.atEnd ok (ok.first_upper _) q hq
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
        exact right.atStart ok (ok.last_upper _) q hq

/-- **The reader returns every expression that the grammar derives.** The decision may also settle
cases that the grammar refuses. -/
theorem Derives.read (ok : g.Graded) (agree : ∀ p q t, g.Takes p q t → dec p q = some t)
    (h : g.Derives s e) : PriorityOrder.read dec e.text = some e :=
  read_eq_some_iff.mpr ⟨rfl, fun t ht => agree _ _ _ (h.takes ok t ht)⟩

/-- At most one expression with a given text is derived. -/
theorem Derives.unique (ok : g.Graded) (sep : g.Separated) (he : g.Derives s e) (hf : g.Derives t f)
    (same : e.text = f.text) : e = f := by
  obtain ⟨dec, agree⟩ := exists_decides_iff.mpr sep
  have left := he.read ok fun p q t => (agree p q t).mpr
  rw [same, hf.read ok fun p q t => (agree p q t).mpr] at left
  exact (Option.some.inj left).symm

/-- **A grammar with levels is unambiguous exactly if no operand can go to both of its neighbours.** -/
theorem unambiguous_iff [Nonempty β] (ok : g.Graded) :
    (∀ e f : Expr α β, g.Derives Set.univ e → g.Derives Set.univ f → e.text = f.text → e = f) ↔
      g.Separated := by
  refine ⟨fun unique p q ⟨first, second⟩ => ?_, fun sep e f he hf => he.unique ok sep hf⟩
  obtain ⟨b⟩ := ‹Nonempty β›
  have operand {s : Set L} : g.Derives s (.paren (.atom b)) := .paren (.atom trivial)
  have both := unique (.bin (.bin (.paren (.atom b)) p (.paren (.atom b))) q (.paren (.atom b)))
    (.bin (.paren (.atom b)) p (.bin (.paren (.atom b)) q (.paren (.atom b))))
    (.bin trivial (.bin first operand operand) operand)
    (.bin trivial operand (.bin second operand operand)) (by simp [Expr.text])
  cases both

end Graded

/-! ### Texts in which every operator stands between its operands -/

/-- No operator of the text stands before its first operand or behind its last one. -/
def Between (ts : List (Token α β)) : Prop := ∀ p, .pre p ∉ ts ∧ .post p ∉ ts

/-- The level of the phrase belongs to the set. -/
private def Within (g : Levels α β L) (s : Set L) : Expr α β → Prop
  | .atom b => g.atom b ∈ s
  | .paren _ => True
  | .pre p _ | .post _ p | .bin _ p _ => g.level p ∈ s

private theorem derives_within (atoms : ∀ b p, g.atom b ∈ g.first p ∧ g.atom b ∈ g.last p)
    (only : Between e.text) (takes : ∀ t ∈ e.places, g.Takes t.left t.right t.taker) :
    ∀ s, Within g s e → g.Derives s e := by
  induction e with
  | atom b => exact fun s h => .atom h
  | paren e ih =>
    refine fun s _ => .paren (ih (fun p => ?_) takes _ ?_)
    · have := only p
      simp only [Expr.text, List.mem_cons, List.mem_append, not_or] at this
      exact ⟨this.1.2.1, this.2.2.1⟩
    · cases e <;> exact trivial
  | pre p e => exact absurd List.mem_cons_self (only p).1
  | post e p => exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) (only p).2
  | bin l p r left right =>
    have outside : ∀ q, ((.pre q ∉ l.text ∧ .pre q ∉ r.text) ∧ .post q ∉ l.text ∧ .post q ∉ r.text) := by
      intro q
      have := only q
      simp only [Expr.text, List.mem_cons, List.mem_append, not_or] at this
      exact ⟨⟨this.1.1, this.1.2.2⟩, this.2.1, this.2.2.2⟩
    refine fun s h => .bin h (left (fun q => ⟨(outside q).1.1, (outside q).2.1⟩)
      (fun t ht => takes t (List.mem_append_left _ (List.mem_append_left _ ht))) _ ?_)
      (right (fun q => ⟨(outside q).1.2, (outside q).2.2⟩)
      (fun t ht => takes t (List.mem_append_left _ (List.mem_append_right _ ht))) _ ?_)
    · cases l with
      | atom b => exact (atoms b p).1
      | paren => exact trivial
      | pre q => exact absurd List.mem_cons_self (outside q).1.1
      | post _ q => exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) (outside q).2.1
      | bin _ q _ => exact takes ⟨q, p, .first⟩ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self)))
    · cases r with
      | atom b => exact (atoms b p).2
      | paren => exact trivial
      | pre q => exact absurd List.mem_cons_self (outside q).1.2
      | post _ q => exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) (outside q).2.2
      | bin _ q _ => exact takes ⟨p, q, .second⟩ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_map_of_mem List.mem_cons_self)))

/-- **If each operator of a text stands between its operands, the reader returns exactly what the
grammar derives.** Every operator has to admit the atoms as operands. -/
theorem derives_iff_read [Preorder L] (ok : g.Graded) (agree : g.Decides dec)
    (atoms : ∀ b p, g.atom b ∈ g.first p ∧ g.atom b ∈ g.last p) {ts : List (Token α β)}
    (only : Between ts) : g.Derives Set.univ e ∧ e.text = ts ↔ PriorityOrder.read dec ts = some e := by
  constructor
  · rintro ⟨h, rfl⟩
    exact h.read ok fun p q t => (agree p q t).mpr
  · intro h
    obtain ⟨rfl, fits⟩ := read_eq_some_iff.mp h
    refine ⟨derives_within atoms only (fun t ht => (agree _ _ _).mp (fits t ht)) _ ?_, rfl⟩
    cases e <;> exact trivial

end Levels

/-! ## Numbers -/

/-- A number for each operator, and for each number the side from which its operators repeat. -/
structure Table (α L : Type*) where
  level : α → L
  side : L → Side

namespace Table

variable [LinearOrder L] (t : Table α L)

/-- The operator with the larger number takes the operand. If the numbers are equal, the side of the
number decides. -/
def decision : Decision α := fun p q =>
  if t.level q < t.level p then some .first
  else if t.level p < t.level q then some .second
  else match t.side (t.level p) with
    | .left => some .first
    | .right => some .second

/-- The grammar of a table. An operand is tighter than its operator. On the side from which a number
repeats the operand may have the same number. -/
def grammar (atom : β → L) : Levels α β L where
  level := t.level
  atom := atom
  first q := {l | t.level q < l ∨ (l = t.level q ∧ t.side l = .left)}
  last p := {l | t.level p < l ∨ (l = t.level p ∧ t.side l = .right)}

variable {t} {atom : β → L}

theorem graded : (t.grammar atom).Graded where
  first_upper q := by
    rintro a b le (h | ⟨rfl, side⟩)
    · exact .inl (h.trans_le le)
    · exact le.lt_or_eq.imp id fun same => by subst same; exact ⟨rfl, side⟩
  last_upper p := by
    rintro a b le (h | ⟨rfl, side⟩)
    · exact .inl (h.trans_le le)
    · exact le.lt_or_eq.imp id fun same => by subst same; exact ⟨rfl, side⟩
  first_le _ _ h := h.elim le_of_lt fun same => same.1.ge
  last_le _ _ h := h.elim le_of_lt fun same => same.1.ge

/-- The grammar and the decision of a table agree. -/
theorem decides : (t.grammar atom).Decides t.decision := by
  intro p q u
  rcases lt_trichotomy (t.level p) (t.level q) with less | same | more
  · cases u <;> simp [decision, Levels.Takes, grammar, less, less.not_gt, less.ne, less.ne']
  · cases side : t.side (t.level p) <;> cases u <;>
      simp_all [decision, Levels.Takes, grammar]
  · cases u <;> simp [decision, Levels.Takes, grammar, more, more.not_gt, more.ne, more.ne']

/-- Numbers with one side each make the grammar unambiguous. -/
theorem separated : (t.grammar atom).Separated :=
  Levels.exists_decides_iff.mp ⟨_, decides⟩

theorem decision_ne_none (p q : α) : t.decision p q ≠ none := by
  unfold decision
  split_ifs
  · simp
  · simp
  · cases t.side (t.level p) <;> simp

/-- With numbers for all operators, the text of every expression has a reading. -/
theorem read_isSome (e : Expr α β) : (read t.decision e.text).isSome := by
  obtain ⟨v, same, ok⟩ := exists_respects (dec := t.decision) decision_ne_none e
  rw [read_eq_some_iff.mpr ⟨same, ok⟩]
  rfl

end Table

/-! ## Examples -/

namespace Examples

open Op

/-- `^` has the number 75 and repeats from the right, `*` and `/` have 70, `+` and `-` have 65, the
sign has 68 and `=` has 50. -/
def numbers : Table Op ℕ where
  level
    | pow => 75 | mul | div => 70 | neg => 68 | add | sub => 65 | eq => 50
  side l := if l = 75 ∨ l = 68 then .right else .left

/-- `1 + 2 * 3` is derived as `1 + (2 * 3)`. -/
example : (numbers.grammar fun _ : ℕ => 100).Derives Set.univ
    (.bin (.atom 1) add (.bin (.atom 2) mul (.atom 3))) := by
  refine .bin trivial (.atom ?_) (.bin ?_ (.atom ?_) (.atom ?_)) <;> simp [Table.grammar, numbers]

/-- The sign is looser than `*`. The grammar refuses `1 * - 2`, although no operand stands between the
two operators, and the reader returns `1 * (- 2)`. -/
example :
    read numbers.decision [.atom 1, .bin mul, .pre neg, .atom 2] =
      some (.bin (.atom 1) mul (.pre neg (.atom 2))) ∧
    ¬ ∃ s, (numbers.grammar fun _ : ℕ => 100).Derives s (.bin (.atom 1) mul (.pre neg (.atom 2))) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨s, h⟩
  cases h with
  | bin _ _ right =>
    cases right with
    | pre h _ => simp [Table.grammar, numbers] at h

/-- Two operators with one number, one repeating from the left and one from the right. -/
def twoSides : Levels Bool Unit ℕ where
  level _ := 1
  atom _ := 2
  first repeatsLeft := {l | if repeatsLeft then 1 ≤ l else 1 < l}
  last repeatsLeft := {l | if repeatsLeft then 1 < l else 1 ≤ l}

example : twoSides.Graded where
  first_upper q := by intro a b le h; cases q <;> simp_all [twoSides] <;> omega
  last_upper q := by intro a b le h; cases q <;> simp_all [twoSides] <;> omega
  first_le q l h := by cases q <;> simp_all [twoSides]; omega
  last_le q l h := by cases q <;> simp_all [twoSides]; omega

/-- The operand between them can go to both, so this grammar is ambiguous. -/
example : ¬ twoSides.Separated := fun sep => sep false true ⟨by simp [Levels.Takes, twoSides],
  by simp [Levels.Takes, twoSides]⟩

end Examples

end Mettapedia.GSLT.LanguageDef.PriorityOrder
