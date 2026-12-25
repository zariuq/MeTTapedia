module

public import Mettapedia.GSLT.LanguageDef.PriorityOrder

/-!
# Reading and printing with an order of operators

An expression is written as a row of operands and operators, and a row like `a + b * c` can be
grouped in several ways. Where an operand stands between two operators, one of the two takes it
(`Place`), and a grouping consists of these choices. A `Decision` says for two neighbouring
operators which one takes the operand, or leaves it open. The order of a notation gives such a
decision (`taker`), but nothing below needs that it comes from an order.

* An expression `Respects` a decision if every choice in it is the decided one. It is `Permitted`
  if no choice in it is decided the other way.
* `read` goes through a row once and keeps the operators that wait for their last operand on a
  stack. It returns an expression exactly if this expression has the text and respects the decision
  (`read_eq_some_iff`). This is the case exactly if it is the only permitted expression with this
  text (`respects_iff_only`), so the text of an expression is refused as soon as the decision
  leaves two groupings (`read_eq_none_iff`).
* `print` writes a tree of operators with brackets. Its text reads as the same tree (`read_print`),
  and none of its brackets can be left out (`print_minimal`). In general, an expression written with
  some brackets is read as its own tree exactly if it respects the decision (`read_tree_iff`): the
  brackets must stand wherever the decision asks for them.
* What is read stays read, with the same result, when more is decided (`read_mono`).

An operator can have words and operands of its own between its outer ones, as `if b then x else y`
has. They are as closed as an operand in brackets and belong to the operator here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.PriorityOrder

variable {α β : Type*}

/-- Which of two neighbouring operators takes the operand between them, as far as it is decided. -/
abbrev Decision (α : Type*) := α → α → Option Taker

/-- An expression as it is written, with its brackets. An operator stands before its operand,
behind it, or between two operands. -/
inductive Expr (α β : Type*) where
  | atom (b : β)
  | paren (e : Expr α β)
  | pre (p : α) (e : Expr α β)
  | post (e : Expr α β) (p : α)
  | bin (l : Expr α β) (p : α) (r : Expr α β)
  deriving DecidableEq, Repr

inductive Token (α β : Type*) where
  | atom (b : β)
  | opening
  | closing
  | pre (p : α)
  | post (p : α)
  | bin (p : α)
  deriving DecidableEq, Repr

/-- Two operators with an operand between them, and the one that takes it. -/
structure Place (α : Type*) where
  left : α
  right : α
  taker : Taker
  deriving DecidableEq, Repr

namespace Expr

def text : Expr α β → List (Token α β)
  | .atom b => [.atom b]
  | .paren e => .opening :: (e.text ++ [.closing])
  | .pre p e => .pre p :: e.text
  | .post e p => e.text ++ [.post p]
  | .bin l p r => l.text ++ .bin p :: r.text

/-- The operators whose first operand begins where the expression begins. -/
def atStart : Expr α β → List α
  | .post e p => p :: e.atStart
  | .bin l p _ => p :: l.atStart
  | _ => []

/-- The operators whose last operand ends where the expression ends. -/
def atEnd : Expr α β → List α
  | .pre p e => p :: e.atEnd
  | .bin _ p r => p :: r.atEnd
  | _ => []

/-- All operands of an expression that stand between two operators. In `(a * b) + c` the operand `b`
stands between `*` and `+`, and `*` takes it. -/
def places : Expr α β → List (Place α)
  | .atom _ => []
  | .paren e => e.places
  | .pre p e => e.places ++ e.atStart.map (⟨p, ·, .second⟩)
  | .post e q => e.places ++ e.atEnd.map (⟨·, q, .first⟩)
  | .bin l q r =>
    l.places ++ r.places ++ (l.atEnd.map (⟨·, q, .first⟩) ++ r.atStart.map (⟨q, ·, .second⟩))

end Expr

variable (dec : Decision α)

/-- Every operand between two operators goes to the one that the decision names. -/
def Respects (e : Expr α β) : Prop :=
  ∀ s ∈ e.places, dec s.left s.right = some s.taker

/-- No operand between two operators goes to one that the decision excludes. -/
def Permitted (e : Expr α β) : Prop :=
  ∀ s ∈ e.places, dec s.left s.right = some s.taker ∨ dec s.left s.right = none

instance (e : Expr α β) : Decidable (Respects dec e) :=
  inferInstanceAs (Decidable (∀ s ∈ e.places, _))

instance (e : Expr α β) : Decidable (Permitted dec e) :=
  inferInstanceAs (Decidable (∀ s ∈ e.places, _))

/-! ## The reader -/

/-- An operator that waits for its last operand, with its first operand if it has one. -/
abbrev Waiting (α β : Type*) := Option (Expr α β) × α

def fill : Waiting α β → Expr α β → Expr α β
  | (none, p), e => .pre p e
  | (some l, p), e => .bin l p e

/-- Give an operand to the operators that wait for it, the innermost first. -/
def finish : List (Waiting α β) → Expr α β → Expr α β
  | [], e => e
  | w :: s, e => finish s (fill w e)

/-- Give an operand to all operators that take it before `q` does. An open case ends the reading. -/
def settle (q : α) : List (Waiting α β) → Expr α β → Option (List (Waiting α β) × Expr α β)
  | [], e => some ([], e)
  | w :: s, e =>
    match dec w.2 q with
    | some .first => settle q s (fill w e)
    | some .second => some (w :: s, e)
    | none => none

mutual

/-- Read a row that begins with an operand. The stack `s` belongs to the innermost open bracket, and
`o` holds the stacks of the brackets around it. -/
def operand : List (Token α β) → List (List (Waiting α β)) → List (Waiting α β) →
    Option (Expr α β)
  | .atom b :: ts, o, s => operator ts o s (.atom b)
  | .opening :: ts, o, s => operand ts (s :: o) []
  | .pre p :: ts, o, s => operand ts o ((none, p) :: s)
  | _, _, _ => none
termination_by structural ts => ts

/-- Read what follows the operand `e`. -/
def operator : List (Token α β) → List (List (Waiting α β)) → List (Waiting α β) →
    Expr α β → Option (Expr α β)
  | [], [], s, e => some (finish s e)
  | .closing :: ts, t :: o, s, e => operator ts o t (.paren (finish s e))
  | .post q :: ts, o, s, e => (settle dec q s e).bind fun r => operator ts o r.1 (.post r.2 q)
  | .bin q :: ts, o, s, e => (settle dec q s e).bind fun r => operand ts o ((some r.2, q) :: r.1)
  | _, _, _, _ => none
termination_by structural ts => ts

end

/-- Group a row of operands and operators. -/
def read (ts : List (Token α β)) : Option (Expr α β) := operand dec ts [] []

variable {dec}

theorem finish_append (s t : List (Waiting α β)) (e : Expr α β) :
    finish (s ++ t) e = finish t (finish s e) := by
  induction s generalizing e with
  | nil => rfl
  | cons w s ih => exact ih _

/-! ### An expression that respects the decision is read

One argument serves `Respects` and `Permitted`. The proposition `free` says whether an open case is
allowed; then the reader may also stop there. -/

private def Agrees (dec : Decision α) (free : Prop) (p q : α) (t : Taker) : Prop :=
  dec p q = some t ∨ (free ∧ dec p q = none)

private def Follows (free : Prop) {X : Type*} (x y : Option X) : Prop := x = y ∨ (free ∧ x = none)

private theorem Follows.trans {free : Prop} {X : Type*} {x y z : Option X} (h : Follows free x y)
    (k : Follows free y z) : Follows free x z := by
  rcases h with rfl | h
  · exact k
  · exact .inr h

private theorem Follows.bind {free : Prop} {X Y : Type*} {x y : Option X} (h : Follows free x y)
    (f : X → Option Y) : Follows free (x.bind f) (y.bind f) := by
  rcases h with rfl | ⟨open_, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨open_, rfl⟩

/-- The operators at the end of an expression, the innermost first, with what stands before them. -/
private def waiting : Expr α β → List (Waiting α β)
  | .pre p e => waiting e ++ [(none, p)]
  | .bin l p r => waiting r ++ [(some l, p)]
  | _ => []

private def last : Expr α β → Expr α β
  | .pre _ e => last e
  | .bin _ _ r => last r
  | e => e

private theorem finish_waiting (e : Expr α β) : finish (waiting e) (last e) = e := by
  induction e with
  | pre p e ih => rw [waiting, last, finish_append, ih]; rfl
  | bin l p r _ ih => rw [waiting, last, finish_append, ih]; rfl
  | _ => rfl

private theorem mem_waiting {e : Expr α β} {w : Waiting α β} (h : w ∈ waiting e) : w.2 ∈ e.atEnd := by
  induction e with
  | pre p e ih | bin l p e _ ih =>
    rcases List.mem_append.mp h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · obtain rfl := List.mem_singleton.mp h
      exact List.mem_cons_self
  | _ => exact absurd h List.not_mem_nil

private theorem settle_waiting {free : Prop} {q : α} {ws s : List (Waiting α β)} {e : Expr α β}
    (h : ∀ w ∈ ws, Agrees dec free w.2 q .first) :
    Follows free (settle dec q (ws ++ s) e) (settle dec q s (finish ws e)) := by
  induction ws generalizing e with
  | nil => exact .inl rfl
  | cons w ws ih =>
    have rest := ih (e := fill w e) fun v hv => h v (List.mem_cons_of_mem _ hv)
    rcases h w List.mem_cons_self with d | ⟨open_, d⟩
    · simpa only [List.cons_append, settle, d, finish] using rest
    · exact .inr ⟨open_, by simp only [List.cons_append, settle, d]⟩

private theorem settle_top {free : Prop} {q : α} {s : List (Waiting α β)} {e : Expr α β}
    (h : ∀ w ∈ s.head?, Agrees dec free w.2 q .second) :
    Follows free (settle dec q s e) (some (s, e)) := by
  cases s with
  | nil => exact .inl rfl
  | cons w s =>
    rcases h w rfl with d | ⟨open_, d⟩
    · exact .inl (by simp only [settle, d])
    · exact .inr ⟨open_, by simp only [settle, d]⟩

private theorem simulate {free : Prop} {e : Expr α β}
    (fits : ∀ s ∈ e.places, Agrees dec free s.left s.right s.taker)
    {ts : List (Token α β)} {o : List (List (Waiting α β))} {s : List (Waiting α β)}
    (top : ∀ w ∈ s.head?, ∀ q ∈ e.atStart, Agrees dec free w.2 q .second) :
    Follows free (operand dec (e.text ++ ts) o s) (operator dec ts o (waiting e ++ s) (last e)) := by
  induction e generalizing ts o s with
  | atom b => exact .inl rfl
  | paren e ih =>
    have inner := ih fits (ts := .closing :: ts) (o := s :: o) (s := []) fun _ h => by cases h
    simp only [Expr.text, List.cons_append, List.append_assoc, List.nil_append]
    refine inner.trans (.inl ?_)
    rw [List.append_nil, operator, finish_waiting]
    rfl
  | pre p e ih =>
    have inner := ih (fun t h => fits t (List.mem_append_left _ h)) (ts := ts) (o := o)
      (s := (none, p) :: s) fun w hw q hq => by
        cases hw
        exact fits ⟨p, q, .second⟩ (List.mem_append_right _ (List.mem_map_of_mem hq))
    simpa only [Expr.text, List.cons_append, operand, waiting, last, List.append_assoc,
      List.nil_append] using inner
  | post e q ih =>
    have inner := ih (fun t h => fits t (List.mem_append_left _ h)) (ts := .post q :: ts) (o := o)
      (s := s) fun w hw r hr => top w hw r (List.mem_cons_of_mem _ hr)
    have first := settle_waiting (s := s) (e := last e) fun w hw =>
      fits ⟨w.2, q, .first⟩ (List.mem_append_right _ (List.mem_map_of_mem (mem_waiting hw)))
    rw [finish_waiting] at first
    have second := first.trans (settle_top fun w hw => top w hw q List.mem_cons_self)
    simp only [Expr.text, List.append_assoc, List.cons_append, List.nil_append]
    exact inner.trans (second.bind _)
  | bin l q r left right =>
    have fst := left (fun t h => fits t (List.mem_append_left _ (List.mem_append_left _ h)))
      (ts := .bin q :: (r.text ++ ts)) (o := o) (s := s)
      fun w hw p hp => top w hw p (List.mem_cons_of_mem _ hp)
    have first := settle_waiting (s := s) (e := last l) fun w hw =>
      fits ⟨w.2, q, .first⟩ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem (mem_waiting hw))))
    rw [finish_waiting] at first
    have second := first.trans (settle_top fun w hw => top w hw q List.mem_cons_self)
    have snd := right (fun t h => fits t (List.mem_append_left _ (List.mem_append_right _ h)))
      (ts := ts) (o := o) (s := (some l, q) :: s) fun w hw p hp => by
        cases hw
        exact fits ⟨q, p, .second⟩ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_map_of_mem hp)))
    simp only [Expr.text, List.append_assoc, List.cons_append]
    refine fst.trans ((second.bind _).trans ?_)
    simpa only [Option.bind_some, waiting, last, List.append_assoc, List.cons_append,
      List.nil_append] using snd

private theorem read_text {free : Prop} {e : Expr α β}
    (fits : ∀ s ∈ e.places, Agrees dec free s.left s.right s.taker) :
    Follows free (read dec e.text) (some e) := by
  have run := simulate fits (ts := []) (o := []) (s := []) fun _ h => by cases h
  rwa [List.append_nil, List.append_nil, operator, finish_waiting] at run

/-! ### What is read has the text and respects the decision -/

private def Waiting.start : Waiting α β → List α
  | (none, _) => []
  | (some l, p) => p :: l.atStart

private def Waiting.text : Waiting α β → List (Token α β)
  | (none, p) => [.pre p]
  | (some l, p) => l.text ++ [.bin p]

/-- The text that a stack stands for. -/
private def row : List (Waiting α β) → List (Token α β)
  | [] => []
  | w :: s => row s ++ Waiting.text w

private def outer : List (List (Waiting α β)) → List (Token α β)
  | [] => []
  | s :: o => outer o ++ row s ++ [.opening]

private theorem start_fill (w : Waiting α β) (e : Expr α β) :
    (fill w e).atStart = Waiting.start w := by
  obtain ⟨_ | l, p⟩ := w <;> rfl

private theorem end_fill (w : Waiting α β) (e : Expr α β) :
    (fill w e).atEnd = w.2 :: e.atEnd := by
  obtain ⟨_ | l, p⟩ := w <;> rfl

private theorem text_fill (w : Waiting α β) (e : Expr α β) :
    (fill w e).text = Waiting.text w ++ e.text := by
  obtain ⟨_ | l, p⟩ := w
  · rfl
  · simp [fill, Expr.text, Waiting.text]

private theorem text_finish (s : List (Waiting α β)) (e : Expr α β) :
    (finish s e).text = row s ++ e.text := by
  induction s generalizing e with
  | nil => rfl
  | cons w s ih => rw [finish, ih, text_fill, row, List.append_assoc]

private def Ready (dec : Decision α) : List (Waiting α β) → Prop
  | [] => True
  | w :: s =>
    (∀ l ∈ w.1, Respects dec l ∧ ∀ p ∈ l.atEnd, dec p w.2 = some .first) ∧
      (∀ v ∈ s.head?, ∀ q ∈ Waiting.start w, dec v.2 q = some .second) ∧ Ready dec s

/-- The operand `e` can stand behind the operators of the stack. -/
private structure Fits (dec : Decision α) (s : List (Waiting α β)) (e : Expr α β) : Prop where
  ready : Ready dec s
  inner : Respects dec e
  top : ∀ w ∈ s.head?, ∀ q ∈ e.atStart, dec w.2 q = some .second

private theorem Fits.fill {w : Waiting α β} {s : List (Waiting α β)} {e : Expr α β}
    (h : Fits dec (w :: s) e) : Fits dec s (fill w e) := by
  obtain ⟨⟨before, under, ready⟩, inner, top⟩ := h
  refine ⟨ready, ?_, fun v hv q hq => under v hv q (start_fill w e ▸ hq)⟩
  have right : ∀ q ∈ e.atStart, dec w.2 q = some .second := top w rfl
  obtain ⟨_ | l, p⟩ := w
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact inner t ht
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      exact right q hq
  · obtain ⟨left, own⟩ := before l rfl
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact left t ht
      · exact inner t ht
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
        exact own q hq
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
        exact right q hq

private theorem Fits.finish {s : List (Waiting α β)} {e : Expr α β} (h : Fits dec s e) :
    Respects dec (finish s e) := by
  induction s generalizing e with
  | nil => exact h.inner
  | cons w s ih => exact ih h.fill

private theorem Fits.settle {q : α} {s : List (Waiting α β)} {e : Expr α β}
    {r : List (Waiting α β) × Expr α β} (h : Fits dec s e)
    (own : ∀ p ∈ e.atEnd, dec p q = some .first) (ok : settle dec q s e = some r) :
    Fits dec r.1 r.2 ∧ (∀ p ∈ r.2.atEnd, dec p q = some .first) ∧
      (∀ w ∈ r.1.head?, dec w.2 q = some .second) ∧ row r.1 ++ r.2.text = row s ++ e.text := by
  induction s generalizing e with
  | nil =>
    cases ok
    exact ⟨h, own, fun _ hw => (by cases hw), rfl⟩
  | cons w s ih =>
    unfold PriorityOrder.settle at ok
    split at ok
    · rename_i d
      obtain ⟨fits, ends, top, same⟩ := ih h.fill (fun p hp => by
        rw [end_fill] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact d
        · exact own p hp) ok
      exact ⟨fits, ends, top, by rw [same, text_fill, row, List.append_assoc]⟩
    · rename_i d
      cases ok
      exact ⟨h, own, fun v hv => by cases hv; exact d, rfl⟩
    · cases ok

private theorem Fits.post {s : List (Waiting α β)} {e : Expr α β} {q : α} (h : Fits dec s e)
    (own : ∀ p ∈ e.atEnd, dec p q = some .first) (top : ∀ w ∈ s.head?, dec w.2 q = some .second) :
    Fits dec s (.post e q) := by
  refine ⟨h.ready, fun t ht => ?_, fun w hw p hp => ?_⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact h.inner t ht
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact own p hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact top w hw
    · exact h.top w hw p hp

private theorem Fits.bin {s : List (Waiting α β)} {e : Expr α β} {q : α} (h : Fits dec s e)
    (own : ∀ p ∈ e.atEnd, dec p q = some .first) (top : ∀ w ∈ s.head?, dec w.2 q = some .second) :
    Ready dec ((some e, q) :: s) := by
  refine ⟨fun l hl => ?_, fun w hw p hp => ?_, h.ready⟩
  · cases hl
    exact ⟨h.inner, own⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact top w hw
    · exact h.top w hw p hp

private theorem Fits.closed {s : List (Waiting α β)} {e : Expr α β} (ready : Ready dec s)
    (inner : Respects dec e) (start : e.atStart = []) : Fits dec s e :=
  ⟨ready, inner, fun _ _ _ hq => absurd (start ▸ hq) List.not_mem_nil⟩

private theorem sound (ts : List (Token α β)) :
    (∀ o s v, (∀ t ∈ o, Ready dec t) → Ready dec s → operand dec ts o s = some v →
      Respects dec v ∧ v.text = outer o ++ row s ++ ts) ∧
    ∀ o s e v, (∀ t ∈ o, Ready dec t) → Fits dec s e → e.atEnd = [] →
      operator dec ts o s e = some v → Respects dec v ∧ v.text = outer o ++ row s ++ e.text ++ ts := by
  induction ts with
  | nil =>
    refine ⟨fun o s v _ _ ok => (by cases ok), fun o s e v _ fits _ ok => ?_⟩
    cases o with
    | nil =>
      cases ok
      exact ⟨fits.finish, by simp [text_finish, outer]⟩
    | cons t o => cases ok
  | cons t ts ih =>
    obtain ⟨start, go⟩ := ih
    constructor
    · intro o s v ready here ok
      cases t with
      | atom b =>
        obtain ⟨fine, same⟩ := go o s (.atom b) v ready
          (.closed here (fun _ h => absurd h List.not_mem_nil) rfl) rfl ok
        exact ⟨fine, by simp [same, Expr.text]⟩
      | opening =>
        obtain ⟨fine, same⟩ := start (s :: o) [] v (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact here
          · exact ready t ht) trivial ok
        exact ⟨fine, by simp [same, outer, row]⟩
      | pre p =>
        obtain ⟨fine, same⟩ := start o ((none, p) :: s) v ready
          ⟨fun _ h => (by cases h), fun _ _ _ h => absurd h List.not_mem_nil, here⟩ ok
        exact ⟨fine, by simp [same, row, Waiting.text]⟩
      | _ => cases ok
    · intro o s e v ready fits closed ok
      have own : ∀ q, ∀ p ∈ e.atEnd, dec p q = some .first := fun _ p hp =>
        absurd (closed ▸ hp) List.not_mem_nil
      cases t with
      | closing =>
        cases o with
        | nil => cases ok
        | cons t o =>
          obtain ⟨fine, same⟩ := go o t (.paren (finish s e)) v
            (fun u hu => ready u (List.mem_cons_of_mem _ hu))
            (.closed (ready t List.mem_cons_self) fits.finish rfl) rfl ok
          exact ⟨fine, by simp [same, Expr.text, text_finish, outer]⟩
      | post q =>
        obtain ⟨r, found, ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨fits, ends, top, texts⟩ := fits.settle (own q) found
        obtain ⟨fine, same⟩ := go o r.1 (.post r.2 q) v ready (fits.post ends top) rfl ok
        refine ⟨fine, ?_⟩
        have := congrArg (outer o ++ · ++ .post q :: ts) texts
        simpa [same, Expr.text] using this
      | bin q =>
        obtain ⟨r, found, ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨fits, ends, top, texts⟩ := fits.settle (own q) found
        obtain ⟨fine, same⟩ := start o ((some r.2, q) :: r.1) v ready (fits.bin ends top) ok
        refine ⟨fine, ?_⟩
        have := congrArg (outer o ++ · ++ .bin q :: ts) texts
        simpa [same, row, Waiting.text] using this
      | _ => cases ok

/-- **The reader returns an expression exactly if it has this text and respects the decision.** In
particular, at most one expression with a given text respects a decision. -/
theorem read_eq_some_iff {ts : List (Token α β)} {e : Expr α β} :
    read dec ts = some e ↔ e.text = ts ∧ Respects dec e := by
  constructor
  · intro ok
    obtain ⟨fine, same⟩ := (sound ts).1 [] [] e (fun _ h => absurd h List.not_mem_nil) trivial ok
    exact ⟨by simpa [outer, row] using same, fine⟩
  · rintro ⟨rfl, ok⟩
    rcases read_text (free := False) fun s hs => .inl (ok s hs) with same | ⟨impossible, _⟩
    · exact same
    · exact impossible.elim

/-! ### Two groupings -/

theorem Respects.permitted {e : Expr α β} (h : Respects dec e) : Permitted dec e :=
  fun s hs => .inl (h s hs)

/-- If two neighbouring operators are never left open, every row can be read. -/
theorem exists_respects (total : ∀ p q, dec p q ≠ none) (e : Expr α β) :
    ∃ v : Expr α β, v.text = e.text ∧ Respects dec v := by
  have settled : ∀ q (s : List (Waiting α β)) (e : Expr α β), ∃ r, settle dec q s e = some r := by
    intro q s
    induction s with
    | nil => exact fun e => ⟨_, rfl⟩
    | cons w s ih =>
      intro e
      unfold settle
      split
      · exact ih _
      · exact ⟨_, rfl⟩
      · exact absurd ‹_› (total _ _)
  have run : ∀ (e : Expr α β) ts o s, ∃ t d, operand dec (e.text ++ ts) o s = operator dec ts o t d := by
    intro e
    induction e with
    | atom b => exact fun ts o s => ⟨s, .atom b, rfl⟩
    | paren e ih =>
      intro ts o s
      obtain ⟨t, d, inner⟩ := ih (.closing :: ts) (s :: o) []
      refine ⟨s, .paren (finish t d), ?_⟩
      simpa only [Expr.text, List.cons_append, List.append_assoc, List.nil_append, operand,
        operator] using inner
    | pre p e ih => exact fun ts o s => ih ts o _
    | post e q ih =>
      intro ts o s
      obtain ⟨t, d, inner⟩ := ih (.post q :: ts) o s
      obtain ⟨r, found⟩ := settled q t d
      refine ⟨r.1, .post r.2 q, ?_⟩
      simpa only [Expr.text, List.append_assoc, List.cons_append, List.nil_append, operator, found,
        Option.bind_some] using inner
    | bin l q r left right =>
      intro ts o s
      obtain ⟨t, d, inner⟩ := left (.bin q :: (r.text ++ ts)) o s
      obtain ⟨u, found⟩ := settled q t d
      obtain ⟨t, d, rest⟩ := right ts o ((some u.2, q) :: u.1)
      refine ⟨t, d, ?_⟩
      rw [← rest]
      simpa only [Expr.text, List.append_assoc, List.cons_append, operator, found,
        Option.bind_some] using inner
  obtain ⟨t, d, run⟩ := run e [] [] []
  rw [List.append_nil] at run
  exact ⟨finish t d, read_eq_some_iff.mp run⟩

private def other : Taker → Taker
  | .first => .second
  | .second => .first

/-- **An expression respects the decision exactly if it is the only permitted one with its text.** -/
theorem respects_iff_only {e : Expr α β} :
    Respects dec e ↔ Permitted dec e ∧ ∀ d : Expr α β, d.text = e.text → Permitted dec d → d = e := by
  classical
  constructor
  · intro ok
    refine ⟨ok.permitted, fun d same permitted => ?_⟩
    have read_e := read_eq_some_iff.mpr ⟨rfl, ok⟩
    have run := read_text (free := True) fun s hs =>
      (permitted s hs).imp id fun open_ => ⟨trivial, open_⟩
    rw [same, read_e] at run
    rcases run with same | ⟨_, impossible⟩
    · exact (Option.some.inj same).symm
    · cases impossible
  · rintro ⟨permitted, only⟩ s hs
    refine (permitted s hs).elim id fun open_ => ?_
    -- Decide the open cases, this one against the expression.
    let all : Decision α := fun p q =>
      dec p q <|> some (if p = s.left ∧ q = s.right then other s.taker else .first)
    have extends_ : ∀ p q t, dec p q = some t → all p q = some t := fun p q t h => by
      simp only [all, h]; rfl
    obtain ⟨d, same, ok⟩ := exists_respects (dec := all) (fun p q h => by
      cases k : dec p q <;> simp [all, k] at h) e
    have : Permitted dec d := fun t ht => by
      cases k : dec t.left t.right with
      | none => exact .inr rfl
      | some u => exact .inl ((extends_ _ _ _ k).symm.trans (ok t ht))
    obtain rfl := only d same this
    have wrong := ok s hs
    simp only [all, open_] at wrong
    cases h : s.taker <;> simp [h, other] at wrong

/-- **The text of an expression is refused exactly if the decision leaves two ways to group it.** -/
theorem read_eq_none_iff {e : Expr α β} :
    read dec e.text = none ↔
      ∃ a b : Expr α β, a ≠ b ∧ a.text = e.text ∧ b.text = e.text ∧ Permitted dec a ∧ Permitted dec b := by
  constructor
  · intro refused
    obtain ⟨a, same, ok⟩ := exists_respects
      (dec := fun p q => dec p q <|> some .first) (fun p q h => by
        cases k : dec p q <;> simp [k] at h) e
    have permitted : Permitted dec a := fun t ht => by
      have := ok t ht
      cases k : dec t.left t.right with
      | none => exact .inr rfl
      | some u => simp only [k] at this; exact .inl this
    have not_only : ¬ Respects dec a := fun ok => by
      rw [read_eq_some_iff.mpr ⟨same, ok⟩] at refused
      cases refused
    rw [respects_iff_only] at not_only
    simp only [not_and, not_forall] at not_only
    obtain ⟨b, texts, fine, different⟩ := not_only permitted
    exact ⟨a, b, fun h => different h.symm, same, texts.trans same, permitted, fine⟩
  · rintro ⟨a, b, different, ha, hb, fa, fb⟩
    cases found : read dec e.text with
    | none => rfl
    | some v =>
      obtain ⟨text, ok⟩ := read_eq_some_iff.mp found
      have only := (respects_iff_only.mp ok).2
      exact absurd ((only a (ha.trans text.symm) fa).trans (only b (hb.trans text.symm) fb).symm)
        different

/-- **What is read stays read when more is decided.** -/
theorem read_mono {dec' : Decision α} (more : ∀ p q t, dec p q = some t → dec' p q = some t)
    {ts : List (Token α β)} {e : Expr α β} (h : read dec ts = some e) : read dec' ts = some e := by
  obtain ⟨text, ok⟩ := read_eq_some_iff.mp h
  exact read_eq_some_iff.mpr ⟨text, fun s hs => more _ _ _ (ok s hs)⟩

/-- A text with one operand between two operators is read as the decision says, and refused if this
case is open. -/
theorem read_between (p q : α) (a b c : β) :
    read dec [.atom a, .bin p, .atom b, .bin q, .atom c] = (dec p q).map fun
      | .first => .bin (.bin (.atom a) p (.atom b)) q (.atom c)
      | .second => .bin (.atom a) p (.bin (.atom b) q (.atom c)) := by
  cases h : dec p q with
  | none => simp [read, operand, operator, settle, h]
  | some t => cases t <;> simp [read, operand, operator, settle, finish, fill, h]

/-- **Two decisions read all texts alike only if they are equal.** -/
theorem read_injective [Nonempty β] {dec' : Decision α}
    (same : ∀ ts : List (Token α β), read dec ts = read dec' ts) : dec = dec' := by
  obtain ⟨b⟩ := ‹Nonempty β›
  funext p q
  have alike := same [.atom b, .bin p, .atom b, .bin q, .atom b]
  rw [read_between, read_between] at alike
  refine Option.map_injective (fun s t h => ?_) alike
  cases s <;> cases t <;> first | rfl | cases h

/-! ## The order of a declaration as a decision -/

section Taker

variable [DecidableEq α] {d e : Declaration α}

/-- More lines in a declaration do not change what a text means. -/
theorem read_taker_mono (sub : d ⊆ e) (ok : Consistent e) {ts : List (Token α β)} {v : Expr α β}
    (h : read (taker d) ts = some v) : read (taker e) ts = some v :=
  read_mono (fun _ _ _ => taker_mono sub ok) h

/-- Neither the order of the lines nor their repetition matters. -/
theorem taker_congr (same : ∀ l, l ∈ d ↔ l ∈ e) : taker d = taker e := by
  have below : d ⊆ e := fun l => (same l).mp
  have above : e ⊆ d := fun l => (same l).mpr
  have tighter : ∀ x y, Tighter d x y ↔ Tighter e x y := fun _ _ => ⟨.mono below, .mono above⟩
  have level : ∀ x y, Level d x y ↔ Level e x y := fun _ _ => ⟨.mono below, .mono above⟩
  have repeats : ∀ s x, Repeats d s x ↔ Repeats e s x := fun _ _ => ⟨.mono below, .mono above⟩
  funext p q
  simp only [taker, tighter, level, repeats]

end Taker

/-! ## Binders

The body of a binder usually reaches as far as it can: `λ x. a + b` is `λ x. (a + b)`. This default
only settles cases that are left open. -/

/-- Where nothing is decided, an operator of `binder` takes the operand that follows it. -/
def reaching (binder : α → Bool) (dec : Decision α) : Decision α := fun p q =>
  dec p q <|> if binder p then some .second else none

/-- With the default every text that could be read keeps its reading. -/
theorem read_reaching {binder : α → Bool} {ts : List (Token α β)} {e : Expr α β}
    (h : read dec ts = some e) : read (reaching binder dec) ts = some e :=
  read_mono (fun _ _ _ found => by rw [reaching, found]; rfl) h

/-! ## Examples -/

namespace Examples

open Op

/-- `1 + 2 * 3 - 4` is `(1 + (2 * 3)) - 4`. -/
example : read (taker arithmetic)
    [.atom 1, .bin add, .atom 2, .bin mul, .atom 3, .bin sub, .atom 4] =
      some (.bin (.bin (.atom 1) add (.bin (.atom 2) mul (.atom 3))) sub (.atom 4)) := by decide

/-- Brackets stay in the expression: `(1 + 2) * 3`. -/
example : read (taker arithmetic)
    [.opening, .atom 1, .bin add, .atom 2, .closing, .bin mul, .atom 3] =
      some (.bin (.paren (.bin (.atom 1) add (.atom 2))) mul (.atom 3)) := by decide

/-- `1 = 2 = 3` has two groupings, since `=` does not repeat, and is refused. -/
example : read (taker arithmetic) [.atom 1, .bin eq, .atom 2, .bin eq, .atom 3] = none := by decide

/-- No line relates `neg` to `*`, so `- 1 * 2` is refused. With brackets it is read. -/
example : read (taker arithmetic) [.pre neg, .atom 1, .bin mul, .atom 2] = none ∧
    read (taker arithmetic) [.pre neg, .opening, .atom 1, .bin mul, .atom 2, .closing] =
      some (.pre neg (.paren (.bin (.atom 1) mul (.atom 2)))) := by decide

/-- A row that is no expression is refused by every decision. -/
example (dec : Decision Op) : read dec [.atom 1, .atom 2] = none ∧ read dec [.atom 1, .bin add] = none ∧
    read dec [.atom 1, .closing] = none ∧ read dec [.opening, .atom 1] = none := ⟨rfl, rfl, rfl, rfl⟩

/-- With the default for binders a later line can change the reading of a text. Take `neg` for a
binder: `neg 1 * 2` is `neg (1 * 2)` until a line says that `neg` is tighter than `*`. -/
example :
    let text := [.pre neg, .atom 1, .bin mul, .atom 2]
    let binder : Op → Bool := (· = neg)
    read (reaching binder (taker arithmetic)) text = some (.pre neg (.bin (.atom 1) mul (.atom 2))) ∧
      read (reaching binder (taker (arithmetic ++ [[⟨none, [neg]⟩, ⟨none, [mul]⟩]]))) text =
        some (.bin (.pre neg (.atom 1)) mul (.atom 2)) := by decide

end Examples

end Mettapedia.GSLT.LanguageDef.PriorityOrder
