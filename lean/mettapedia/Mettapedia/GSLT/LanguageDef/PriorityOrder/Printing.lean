module

public import Mettapedia.GSLT.LanguageDef.PriorityOrder.Reading

/-!
# Printing with an order of operators

An expression writes a tree of operators, with brackets at any places. `Expr.tree` forgets the
brackets. Text and tree together determine the expression (`Expr.eq_of_text_of_tree`), so the only
question is where brackets must stand.

* An expression is read as its own tree exactly if it respects the decision (`read_tree_iff`): every
  operand that would go to the wrong operator stands in brackets.
* `print` puts an operand in brackets exactly if one of the operators at its end, or at its start,
  would not leave it as it is. The result is read as the tree (`read_print`), and it has no bracket
  that can be left out (`print_minimal`).

There can be several such expressions. If `*` is tighter than `+`, and the body of `λ` reaches as far as
it can, then `(a * λ x. b) + c` and `a * (λ x. b) + c` write the same tree, and neither has a
superfluous bracket. `print` chooses the first one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.PriorityOrder

variable {α β : Type*} {dec : Decision α}

/-- A tree of operators, without brackets. -/
inductive Tree (α β : Type*) where
  | atom (b : β)
  | pre (p : α) (t : Tree α β)
  | post (t : Tree α β) (p : α)
  | bin (l : Tree α β) (p : α) (r : Tree α β)
  deriving DecidableEq, Repr

/-- The tree that an expression writes. -/
def Expr.tree : Expr α β → Tree α β
  | .atom b => .atom b
  | .paren e => e.tree
  | .pre p e => .pre p e.tree
  | .post e p => .post e.tree p
  | .bin l p r => .bin l.tree p r.tree

/-! ## Text and tree determine the brackets -/

private def isOpening : Token α β → Bool
  | .opening => true
  | _ => false

private def isClosing : Token α β → Bool
  | .closing => true
  | _ => false

private def isMark (t : Token α β) : Bool := !isOpening t && !isClosing t

private def Tree.size : Tree α β → ℕ
  | .atom _ => 1
  | .pre _ t => t.size + 1
  | .post t _ => t.size + 1
  | .bin l _ r => l.size + r.size + 1

private theorem marks_text (e : Expr α β) : e.text.countP isMark = e.tree.size := by
  induction e <;>
    simp [Expr.text, Expr.tree, Tree.size, isMark, isOpening, isClosing, Nat.add_assoc, *]

private theorem balanced (e : Expr α β) : e.text.countP isOpening = e.text.countP isClosing := by
  induction e <;> simp [Expr.text, List.countP_cons, isOpening, isClosing, *]

private theorem split_mark {a a' b b' : List (Token α β)} {x x' : Token α β} (hx : isMark x)
    (hx' : isMark x') (same : a ++ x :: b = a' ++ x' :: b') (count : a.countP isMark = a'.countP isMark) :
    a = a' ∧ x = x' ∧ b = b' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simpa using same
    | cons c a' =>
      obtain ⟨rfl, _⟩ := List.cons.inj same
      simp [hx] at count
  | cons c a ih =>
    cases a' with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj same
      simp [hx'] at count
    | cons c' a' =>
      obtain ⟨rfl, rest⟩ := List.cons.inj same
      obtain ⟨rfl, rfl, rfl⟩ := ih rest (by simpa [List.countP_cons] using count)
      exact ⟨rfl, rfl, rfl⟩

/-- An expression in `k` pairs of brackets. -/
private def wrap : ℕ → Expr α β → Expr α β
  | 0, e => e
  | k + 1, e => .paren (wrap k e)

private theorem text_wrap (k : ℕ) (e : Expr α β) :
    (wrap k e).text = List.replicate k .opening ++ (e.text ++ List.replicate k .closing) := by
  induction k with
  | zero => simp [wrap]
  | succ k ih =>
    rw [wrap, Expr.text, ih, List.replicate_succ, List.replicate_succ']
    simp

private theorem tree_wrap (k : ℕ) (e : Expr α β) : (wrap k e).tree = e.tree := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem unwrap (e : Expr α β) : ∃ k d, e = wrap k d ∧ ∀ c, d ≠ .paren c := by
  induction e with
  | paren e ih =>
    obtain ⟨k, d, rfl, bare⟩ := ih
    exact ⟨k + 1, d, rfl, bare⟩
  | _ => exact ⟨0, _, rfl, fun _ => nofun⟩

private theorem bare_atom {d : Expr α β} {b : β} (bare : ∀ c, d ≠ .paren c)
    (h : d.tree = .atom b) : d = .atom b := by
  cases d with
  | paren c => exact absurd rfl (bare c)
  | atom c => cases h; rfl
  | _ => cases h

private theorem bare_pre {d : Expr α β} {p : α} {t : Tree α β} (bare : ∀ c, d ≠ .paren c)
    (h : d.tree = .pre p t) : ∃ e, d = .pre p e ∧ e.tree = t := by
  cases d with
  | paren c => exact absurd rfl (bare c)
  | pre q e => cases h; exact ⟨e, rfl, rfl⟩
  | _ => cases h

private theorem bare_post {d : Expr α β} {p : α} {t : Tree α β} (bare : ∀ c, d ≠ .paren c)
    (h : d.tree = .post t p) : ∃ e, d = .post e p ∧ e.tree = t := by
  cases d with
  | paren c => exact absurd rfl (bare c)
  | post e q => cases h; exact ⟨e, rfl, rfl⟩
  | _ => cases h

private theorem bare_bin {d : Expr α β} {p : α} {l r : Tree α β} (bare : ∀ c, d ≠ .paren c)
    (h : d.tree = .bin l p r) : ∃ e f, d = .bin e p f ∧ e.tree = l ∧ f.tree = r := by
  cases d with
  | paren c => exact absurd rfl (bare c)
  | bin e q f => cases h; exact ⟨e, f, rfl, rfl, rfl⟩
  | _ => cases h

private def opens (α β : Type*) (k : ℕ) : List (Token α β) := List.replicate k .opening

private theorem marks_opens (k : ℕ) (x : List (Token α β)) :
    (opens α β k ++ x).countP isMark = x.countP isMark := by
  simp [opens, List.countP_replicate, isMark, isOpening]

private theorem opens_length {k m : ℕ} (h : opens α β k = opens α β m) : k = m := by
  simpa [opens] using congrArg List.length h

/-- The brackets in front of a complete expression can be counted: inside it they are balanced. -/
private theorem opens_text {k m : ℕ} {c d : Expr α β}
    (same : opens α β k ++ c.text = opens α β m ++ d.text) : k = m ∧ c.text = d.text := by
  have left := congrArg (List.countP isOpening) same
  have right := congrArg (List.countP isClosing) same
  simp only [opens, List.countP_append, List.countP_replicate, isOpening, isClosing, balanced,
    ite_true, Bool.false_eq_true, ite_false, Nat.zero_add] at left right
  obtain rfl : k = m := by omega
  exact ⟨rfl, List.append_cancel_left same⟩

/-- **Two expressions with the same text and the same tree are equal.** -/
theorem Expr.eq_of_text_of_tree {e f : Expr α β} (text : e.text = f.text) (tree : e.tree = f.tree) :
    e = f := by
  obtain ⟨t, he, hf⟩ : ∃ t, e.tree = t ∧ f.tree = t := ⟨_, tree, rfl⟩
  clear tree
  induction t generalizing e f with
  | atom b =>
    obtain ⟨k, d, rfl, bare⟩ := unwrap e
    obtain ⟨m, d', rfl, bare'⟩ := unwrap f
    obtain rfl := bare_atom bare (tree_wrap k d ▸ he)
    obtain rfl := bare_atom bare' (tree_wrap m d' ▸ hf)
    rw [text_wrap, text_wrap] at text
    obtain ⟨same, -, -⟩ := split_mark (a := opens α β k) (a' := opens α β m) rfl rfl text
      (by simpa using (marks_opens k []).trans (marks_opens m []).symm)
    rw [opens_length same]
  | pre p t ih =>
    obtain ⟨k, d, rfl, bare⟩ := unwrap e
    obtain ⟨m, d', rfl, bare'⟩ := unwrap f
    obtain ⟨a, rfl, ha⟩ := bare_pre bare (tree_wrap k d ▸ he)
    obtain ⟨a', rfl, ha'⟩ := bare_pre bare' (tree_wrap m d' ▸ hf)
    rw [text_wrap, text_wrap] at text
    obtain ⟨same, -, behind⟩ := split_mark (a := opens α β k) (a' := opens α β m) rfl rfl text
      (by simpa using (marks_opens k []).trans (marks_opens m []).symm)
    obtain rfl := opens_length same
    rw [ih (List.append_cancel_right behind) ha ha']
  | post t p ih =>
    obtain ⟨k, d, rfl, bare⟩ := unwrap e
    obtain ⟨m, d', rfl, bare'⟩ := unwrap f
    obtain ⟨a, rfl, ha⟩ := bare_post bare (tree_wrap k d ▸ he)
    obtain ⟨a', rfl, ha'⟩ := bare_post bare' (tree_wrap m d' ▸ hf)
    rw [text_wrap, text_wrap] at text
    simp only [Expr.text, List.append_assoc, List.cons_append, List.nil_append] at text
    rw [← List.append_assoc, ← List.append_assoc (List.replicate m _)] at text
    obtain ⟨before, -, -⟩ := split_mark (a := opens α β k ++ a.text) (a' := opens α β m ++ a'.text)
      rfl rfl text (by rw [marks_opens, marks_opens, marks_text, marks_text, ha, ha'])
    obtain ⟨rfl, same⟩ := opens_text before
    rw [ih same ha ha']
  | bin l p r left right =>
    obtain ⟨k, d, rfl, bare⟩ := unwrap e
    obtain ⟨m, d', rfl, bare'⟩ := unwrap f
    obtain ⟨a, b, rfl, ha, hb⟩ := bare_bin bare (tree_wrap k d ▸ he)
    obtain ⟨a', b', rfl, ha', hb'⟩ := bare_bin bare' (tree_wrap m d' ▸ hf)
    rw [text_wrap, text_wrap] at text
    simp only [Expr.text, List.append_assoc, List.cons_append] at text
    rw [← List.append_assoc, ← List.append_assoc (List.replicate m _)] at text
    obtain ⟨before, -, behind⟩ := split_mark (a := opens α β k ++ a.text)
      (a' := opens α β m ++ a'.text) rfl rfl text
      (by rw [marks_opens, marks_opens, marks_text, marks_text, ha, ha'])
    obtain ⟨rfl, same⟩ := opens_text before
    rw [left same ha ha', right (List.append_cancel_right behind) hb hb']

/-! ## Where brackets must stand -/

/-- **An expression is read as its own tree exactly if it respects the decision.** -/
theorem read_tree_iff {e : Expr α β} :
    (read dec e.text).map Expr.tree = some e.tree ↔ Respects dec e := by
  constructor
  · intro h
    obtain ⟨d, found, tree⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨text, ok⟩ := read_eq_some_iff.mp found
    exact Expr.eq_of_text_of_tree text tree ▸ ok
  · intro ok
    rw [read_eq_some_iff.mpr ⟨rfl, ok⟩]
    rfl

theorem respects_paren {e : Expr α β} : Respects dec (.paren e) ↔ Respects dec e := Iff.rfl

theorem respects_pre {p : α} {e : Expr α β} :
    Respects dec (.pre p e) ↔ Respects dec e ∧ ∀ q ∈ e.atStart, dec p q = some .second := by
  simp only [Respects, Expr.places, List.forall_mem_append, List.forall_mem_map]

theorem respects_post {q : α} {e : Expr α β} :
    Respects dec (.post e q) ↔ Respects dec e ∧ ∀ p ∈ e.atEnd, dec p q = some .first := by
  simp only [Respects, Expr.places, List.forall_mem_append, List.forall_mem_map]

theorem respects_bin {l r : Expr α β} {q : α} :
    Respects dec (.bin l q r) ↔ (Respects dec l ∧ Respects dec r) ∧
      (∀ p ∈ l.atEnd, dec p q = some .first) ∧ ∀ p ∈ r.atStart, dec q p = some .second := by
  simp only [Respects, Expr.places, List.forall_mem_append, List.forall_mem_map]

/-! ## The printer -/

variable (dec)

/-- An operand on the left of `q`, in brackets if an operator at its end would go on over `q`. -/
def leftOperand (q : α) (e : Expr α β) : Expr α β :=
  if ∀ p ∈ e.atEnd, dec p q = some .first then e else .paren e

/-- An operand on the right of `p`, in brackets if an operator at its start would lose its first
operand to `p`. -/
def rightOperand (p : α) (e : Expr α β) : Expr α β :=
  if ∀ q ∈ e.atStart, dec p q = some .second then e else .paren e

def print : Tree α β → Expr α β
  | .atom b => .atom b
  | .pre p t => .pre p (rightOperand dec p (print t))
  | .post t q => .post (leftOperand dec q (print t)) q
  | .bin l q r => .bin (leftOperand dec q (print l)) q (rightOperand dec q (print r))

variable {dec}

theorem tree_leftOperand (q : α) (e : Expr α β) : (leftOperand dec q e).tree = e.tree := by
  unfold leftOperand
  split <;> rfl

theorem tree_rightOperand (p : α) (e : Expr α β) : (rightOperand dec p e).tree = e.tree := by
  unfold rightOperand
  split <;> rfl

/-- The printer only adds brackets. -/
theorem tree_print (t : Tree α β) : (print dec t).tree = t := by
  induction t <;> simp only [print, Expr.tree, tree_leftOperand, tree_rightOperand, *]

theorem respects_leftOperand {q : α} {e : Expr α β} (ok : Respects dec e) :
    Respects dec (leftOperand dec q e) ∧ ∀ p ∈ (leftOperand dec q e).atEnd, dec p q = some .first := by
  unfold leftOperand
  split
  · exact ⟨ok, ‹_›⟩
  · exact ⟨ok, fun _ h => absurd h List.not_mem_nil⟩

theorem respects_rightOperand {p : α} {e : Expr α β} (ok : Respects dec e) :
    Respects dec (rightOperand dec p e) ∧
      ∀ q ∈ (rightOperand dec p e).atStart, dec p q = some .second := by
  unfold rightOperand
  split
  · exact ⟨ok, ‹_›⟩
  · exact ⟨ok, fun _ h => absurd h List.not_mem_nil⟩

theorem respects_print (t : Tree α β) : Respects dec (print dec t) := by
  induction t with
  | atom b => exact fun _ h => absurd h List.not_mem_nil
  | pre p t ih => exact respects_pre.mpr (respects_rightOperand ih)
  | post t q ih => exact respects_post.mpr (respects_leftOperand ih)
  | bin l q r left right =>
    have one := respects_leftOperand (q := q) left
    have two := respects_rightOperand (p := q) right
    exact respects_bin.mpr ⟨⟨one.1, two.1⟩, one.2, two.2⟩

/-- **The printed text of a tree reads as the tree**, whatever the decision leaves open. -/
theorem read_print (t : Tree α β) :
    (read dec (print dec t).text).map Expr.tree = some t := by
  rw [read_tree_iff.mpr (respects_print t), tree_print]

/-- The first expression is the second one with some of its brackets left out. -/
inductive Omits : Expr α β → Expr α β → Prop where
  | atom (b : β) : Omits (.atom b) (.atom b)
  | keep {d e : Expr α β} : Omits d e → Omits (.paren d) (.paren e)
  | drop {d e : Expr α β} : Omits d e → Omits d (.paren e)
  | pre (p : α) {d e : Expr α β} : Omits d e → Omits (.pre p d) (.pre p e)
  | post (p : α) {d e : Expr α β} : Omits d e → Omits (.post d p) (.post e p)
  | bin (p : α) {l l' r r' : Expr α β} : Omits l l' → Omits r r' → Omits (.bin l p r) (.bin l' p r')

theorem Omits.tree {d e : Expr α β} (h : Omits d e) : d.tree = e.tree := by
  induction h <;> simp only [Expr.tree, *]

private theorem only_left {q : α} {d e : Expr α β} (ih : ∀ {d}, Omits d e → Respects dec d → d = e)
    (h : Omits d (leftOperand dec q e)) (ok : Respects dec d)
    (own : ∀ p ∈ d.atEnd, dec p q = some .first) : d = leftOperand dec q e := by
  unfold leftOperand at h ⊢
  split at h
  · rw [ite_eq_left ‹_›]
    exact ih h ok
  · rename_i needed
    rw [ite_eq_right needed]
    cases h with
    | keep h => rw [ih h ok]
    | drop h => exact absurd (ih h ok ▸ own) needed

private theorem only_right {p : α} {d e : Expr α β} (ih : ∀ {d}, Omits d e → Respects dec d → d = e)
    (h : Omits d (rightOperand dec p e)) (ok : Respects dec d)
    (own : ∀ q ∈ d.atStart, dec p q = some .second) : d = rightOperand dec p e := by
  unfold rightOperand at h ⊢
  split at h
  · rw [ite_eq_left ‹_›]
    exact ih h ok
  · rename_i needed
    rw [ite_eq_right needed]
    cases h with
    | keep h => rw [ih h ok]
    | drop h => exact absurd (ih h ok ▸ own) needed

/-- **No bracket of the printed expression can be left out**: with fewer brackets the text does not
read as the tree. -/
theorem print_minimal {t : Tree α β} {e : Expr α β} (fewer : Omits e (print dec t))
    (reads : (read dec e.text).map Expr.tree = some t) : e = print dec t := by
  have ok : Respects dec e := read_tree_iff.mp (by rw [reads, fewer.tree, tree_print])
  clear reads
  induction t generalizing e with
  | atom b => cases fewer; rfl
  | pre p t ih =>
    cases fewer with
    | pre _ h =>
      obtain ⟨inner, own⟩ := respects_pre.mp ok
      rw [print, ← only_right ih h inner own]
  | post t q ih =>
    cases fewer with
    | post _ h =>
      obtain ⟨inner, own⟩ := respects_post.mp ok
      rw [print, ← only_left ih h inner own]
  | bin l q r left right =>
    cases fewer with
    | bin _ h k =>
      obtain ⟨⟨one, two⟩, own, own'⟩ := respects_bin.mp ok
      rw [print, ← only_left left h one own, ← only_right right k two own']

/-! ## Examples -/

namespace Examples

open Op

/-- `(1 + 2) * 3` needs its brackets, and `1 + 2 * 3` needs none. -/
example : print (taker arithmetic) (.bin (.bin (.atom 1) add (.atom 2)) mul (.atom 3)) =
      .bin (.paren (.bin (.atom 1) add (.atom 2))) mul (.atom 3) ∧
    print (taker arithmetic) (.bin (.atom 1) add (.bin (.atom 2) mul (.atom 3))) =
      .bin (.atom 1) add (.bin (.atom 2) mul (.atom 3)) := by decide

/-- Subtraction repeats from the left: `1 - 2 - 3`, but `1 - (2 - 3)`. -/
example : print (taker arithmetic) (.bin (.bin (.atom 1) sub (.atom 2)) sub (.atom 3)) =
      .bin (.bin (.atom 1) sub (.atom 2)) sub (.atom 3) ∧
    print (taker arithmetic) (.bin (.atom 1) sub (.bin (.atom 2) sub (.atom 3))) =
      .bin (.atom 1) sub (.paren (.bin (.atom 2) sub (.atom 3))) := by decide

/-- Operators that no line relates get brackets on either side. -/
example : print (taker arithmetic) (.bin (.pre neg (.atom 1)) mul (.atom 2)) =
      .bin (.paren (.pre neg (.atom 1))) mul (.atom 2) ∧
    print (taker arithmetic) (.pre neg (.bin (.atom 1) mul (.atom 2))) =
      .pre neg (.paren (.bin (.atom 1) mul (.atom 2))) := by decide

/-- Brackets that are not needed do no harm, and without the needed ones the text is another tree. -/
example :
    let tree : Tree Op ℕ := .bin (.bin (.atom 1) add (.atom 2)) mul (.atom 3)
    (read (taker arithmetic) (Expr.text (.bin (.paren (.paren (.bin (.atom 1) add (.atom 2)))) mul
        (.paren (.atom 3))))).map Expr.tree = some tree ∧
      (read (taker arithmetic) (Expr.text (.bin (.bin (.atom 1) add (.atom 2)) mul (.atom 3)))).map
        Expr.tree = some (.bin (.atom 1) add (.bin (.atom 2) mul (.atom 3))) := by decide

/-- There can be several expressions without a superfluous bracket. Here `neg` takes all that follows,
as a binder does: `(1 * neg 2) + 3` and `1 * (neg 2) + 3` write one tree. -/
example :
    let dec := reaching (· = neg) (taker arithmetic)
    let one : Expr Op ℕ := .bin (.paren (.bin (.atom 1) mul (.pre neg (.atom 2)))) add (.atom 3)
    let two : Expr Op ℕ := .bin (.bin (.atom 1) mul (.paren (.pre neg (.atom 2)))) add (.atom 3)
    Respects dec one ∧ Respects dec two ∧ one.tree = two.tree ∧ print dec one.tree = one := by decide

end Examples

end Mettapedia.GSLT.LanguageDef.PriorityOrder
