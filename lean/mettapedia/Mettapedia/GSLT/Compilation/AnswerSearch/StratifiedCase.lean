module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedRuns

/-!
# An empty branch can be locally stratified

Consider the fragment of `value` with values, failure, binary choice
and `case e ((Empty fallback) ($x $x))`. The two case inferences are
the ordinary value arm and the absence arm of MatchBranches. The
first returns every occurrence of the producer and the second opens
the fallback exactly on exhaustive failure.

Both the predicate and its negative dependency are called `value`.
A predicate rank fails. Ranking the actual arguments by their syntax
depth succeeds and agrees with a separate structural evaluator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.CaseEmpty

open Hosting.Premises.CallReturn (Answers)

universe u
variable {V : Type u}

inductive Expr (V : Type u) where
  | literal (v : V)
  | empty
  | either (left right : Expr V)
  | onEmpty (producer fallback : Expr V)

def ask (q : Expr V) : Clause (Expr V) V := .use q .give

def value : Definition (Expr V) V
  | .literal v => .give v
  | .empty => .fail
  | .either a b => .alt (ask a) (ask b)
  | .onEmpty a b => .alt (ask a) (.absent a (ask b))

def depth : Expr V → Nat
  | .literal _ | .empty => 0
  | .either a b | .onEmpty a b => max (depth a) (depth b) + 1

def answers : Expr V → List V
  | .literal v => [v]
  | .empty => []
  | .either a b => answers a ++ answers b
  | .onEmpty a b => if (answers a).isEmpty then answers b else answers a

theorem no_predicate_rank (k : Nat) :
    ¬ Ranked (value (V := V)) (fun _ => k) := by
  intro valid
  have branch := valid (.onEmpty .empty .empty)
  rw [value] at branch
  cases branch with
  | alt _ negative =>
    cases negative with
    | absent smaller _ => exact Nat.lt_irrefl k smaller

theorem locally_ranked : Ranked (value (V := V)) depth := by
  intro e
  cases e with
  | literal => exact .give
  | empty => exact .fail
  | either a b =>
    rw [value,depth]
    exact .alt (.use (by omega) fun _ => .give) (.use (by omega) fun _ => .give)
  | onEmpty a b =>
    rw [value,depth]
    exact .alt (.use (by omega) fun _ => .give)
      (.absent (by omega) (.use (by omega) fun _ => .give))

private theorem ask_done {ρ : Replies (Expr V) V} {q : Expr V} {xs : List V}
    (given : ρ q (.done xs)) : (ask q).read .written ρ (.done xs) := by
  refine Search.bind_done.mpr ⟨xs,Or.inr given,?_⟩
  clear given
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ⟨[x],xs,Or.inr rfl,ih,rfl⟩

/-- The order here is the written order. Duplicates are retained. -/
theorem complete (e : Expr V) :
    Reported (value.step .written) e (.done (answers e)) := by
  induction e with
  | literal v =>
    rw [Definition.unfold_at,value]
    exact Or.inr rfl
  | empty =>
    rw [Definition.unfold_at,value]
    exact Or.inr rfl
  | either a b left right =>
    rw [Definition.unfold_at,value]
    exact Or.inl ⟨_,_,ask_done left,ask_done right,rfl⟩
  | onEmpty a b left right =>
    rw [Definition.unfold_at,value,answers]
    cases h : answers a with
    | nil =>
      rw [h] at left
      exact Or.inl ⟨[],_,ask_done left,Or.inl ⟨Or.inr left,ask_done right⟩,rfl⟩
    | cons x xs =>
      rw [h] at left
      exact Or.inl ⟨x::xs,[],ask_done left,Or.inr (Or.inl ⟨_,_,Or.inr left,rfl⟩),
        (List.append_nil _).symm⟩

theorem model_answers (e : Expr V) (x : V) :
    model value depth e x ↔ x ∈ answers e :=
  (locally_ranked.completed (complete e) x).symm

theorem exact_bag (e : Expr V) (b : Multiset V) :
    (compile value).Returns .written e b ↔ (answers e : Multiset V) = b := by
  have closed : (compile value).runs .written e (.done (answers e)) := by
    rw [compile_reports]
    exact complete e
  constructor
  · rintro ⟨xs,h,rfl⟩
    exact congrArg (fun ys : List V => (ys : Multiset V)) (Stream.unique_end _ _ closed h)
  · rintro rfl
    exact ⟨_,closed,rfl⟩

theorem duplicate_and_fallback :
    (compile value).Returns .written
      (.onEmpty (.either (.literal true) (.literal true)) (.literal false)) {true,true} ∧
    (compile value).Returns .written
      (.onEmpty .empty (.literal false)) {false} :=
  ⟨(exact_bag ..).mpr rfl,(exact_bag ..).mpr rfl⟩

/-! ## Removing descent, and removing completion -/

/-- A definition that asks for its own absence has no stable model. -/
def liar : Definition Unit Unit := fun _ => .absent () (.give ())

theorem liar_not_stable (M : Answers Unit Unit) : ¬Stable liar M := by
  intro stable
  have h := stable.fires_iff () ()
  have denied : ¬M () () := fun yes => (h.mp yes).1 ⟨(),yes⟩
  exact denied (h.mpr ⟨fun ⟨_,yes⟩ => denied yes,rfl⟩)

/-- Here a lower, positive recursive question has no proof. A higher
absence test is true in the stable model, but it never gets an end marker. -/
def waiting : Definition Bool Unit
  | true => .use true .give
  | false => .absent true (.give ())

def layer : Bool → Nat
  | true => 0
  | false => 1

theorem waits_ranked : Ranked waiting layer := by
  rintro (_|_)
  · exact .absent (by decide : layer true < layer false) .give
  · exact .use le_rfl fun _ => .give

theorem true_in_model : model waiting layer false () := by
  let onlyDefault : Answers Bool Unit := fun q _ => q = false
  have noLoop : reduct waiting (model waiting layer) ≤ onlyDefault := by
    apply reduct_le
    rintro (_|_) _ proof
    · rfl
    · obtain ⟨_,impossible,_⟩ := proof
      cases impossible
  apply (waits_ranked.stable.fires_iff ..).mpr
  refine ⟨?_,rfl⟩
  rintro ⟨x,h⟩
  rw [show model waiting layer = reduct waiting (model waiting layer) from waits_ranked.stable] at h
  exact Bool.noConfusion (show true = false from noLoop _ _ h)

theorem no_completion (b : Multiset Unit) : ¬ (compile waiting).Returns .written false b := by
  have stopped (n : Nat) : Stream.run (compile waiting) n true = .stop := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change Stream.Producer.flatMap _ (Stream.run (compile waiting) n true) = _
      rw [ih]
      rfl
  rintro ⟨xs,h,_⟩
  obtain ⟨n,e⟩ := (Stream.end_iff ..).mp h
  cases n with
  | zero => cases e
  | succ n =>
    change (Stream.execute (Stream.run (compile waiting) n)
      (.collapse (.call true) fun b => if b.card = 0 then .quote () else .empty)).report = _ at e
    rw [Stream.execute,Stream.execute,stopped] at e
    cases e

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.CaseEmpty
