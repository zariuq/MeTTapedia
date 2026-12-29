module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Equations

/-!
# Lazy execution in the written order

A suspended tail is a function. Concatenation does not force the next
alternative until the first is empty. A finite depth bounds recursive
calls, leaving an explicit interruption at its boundary. The first
answer operator discards the pending tail without evaluating it; only
a collection needs the entire result.

This is an executable interpreter of the equation language. Its bounds
count call depth, not instructions or host fuel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stream

universe u v w
variable {Q : Type u} {V : Type v} {W : Type w}

inductive Producer (V : Type v) where
  | stop
  | nil
  | offer (value : V) (tail : Unit → Producer V)

namespace Producer

def single (x : V) : Producer V := .offer x fun _ => .nil

def append : Producer V → (Unit → Producer V) → Producer V
  | stop, _ => stop
  | nil, later => later ()
  | offer x tail, later => offer x fun _ => append (tail ()) later

def flatMap (k : V → Producer W) : Producer V → Producer W
  | stop => stop
  | nil => nil
  | offer x tail => append (k x) fun _ => flatMap k (tail ())

def first : Producer V → Producer V
  | stop => stop
  | nil => nil
  | offer x _ => single x

def push (x : V) : Report V → Report V
  | .more xs => .more (x :: xs)
  | .done xs => .done (x :: xs)

def report : Producer V → Report V
  | stop => .more []
  | nil => .done []
  | offer a tail => push a (report (tail ()))

def gather (k : Multiset V → Producer W) (s : Producer V) : Producer W :=
  match report s with
  | .more _ => stop
  | .done xs => k (xs : Multiset V)

theorem first_skips_tail (x : V) (tail next : Unit → Producer V) :
    first (append (offer x tail) next) = single x := rfl

theorem report_first (s : Producer V) :
    s.first.report = Search.first s.report := by
  cases s with
  | nil | stop => rfl
  | offer x tail =>
    rw [report]
    cases (tail ()).report <;> rfl

theorem report_append (s : Producer V) (tail : Unit → Producer V) :
    (append s tail).report = match s.report with
      | .more xs => .more xs
      | .done xs => (tail ()).report.prepend xs := by
  induction s with
  | nil => simp [append,report]
  | stop => rfl
  | offer a rest ih =>
    rw [append,report,ih,report]
    cases (rest ()).report <;> cases (tail ()).report <;> rfl

theorem appended {s : Producer V} {tail : Unit → Producer V}
    {p q : Search V} (first : p s.report) (later : q (tail ()).report) :
    Search.append p q (append s tail).report := by
  rw [report_append]
  cases e : s.report with
  | more => exact Or.inl (e ▸ first)
  | done xs =>
    rw [e] at first
    cases t : (tail ()).report with
    | more ys => exact Or.inr ⟨_,_,first,t ▸ later,rfl⟩
    | done ys => exact ⟨_,_,first,t ▸ later,rfl⟩

theorem feed_push (f : V → Search W) (a : V) (r : Report V) :
    Search.feed f (push a r) = Search.append (f a) (Search.feed f r) := by
  cases r <;> rfl

theorem mapped (s : Producer V) (k : V → Producer W) {f : V → Search W}
    (law : ∀ x, f x (k x).report) :
    Search.feed f s.report (flatMap k s).report := by
  induction s with
  | stop | nil => rfl
  | offer a rest ih =>
    rw [report,feed_push,flatMap]
    exact appended (tail := fun _ => flatMap k (rest ())) (law a) (ih ())

/-- A prefix can be cut at any point, while an end marker demands
the actual end of the producer. -/
inductive Sees : Report V → Producer V → Prop where
  | stop (s) : Sees (.more []) s
  | nil : Sees (.done []) nil
  | offer {x : V} {t : Unit → Producer V} {r : Report V} :
      Sees r (t ()) → Sees (push x r) (Producer.offer x t)

theorem Sees.complete {s : Producer V} {xs : List V} (h : Sees (.done xs) s) :
    s.report = .done xs := by
  generalize e : Report.done xs = r at h
  induction h generalizing xs with
  | stop => cases e
  | nil => cases e; rfl
  | @offer x t r _ ih =>
    cases r with
    | more => cases e
    | done ys =>
      cases e
      rw [report,ih rfl]

theorem Sees.first {r : Report V} {s : Producer V} (h : Sees r s) :
    Sees (Search.first r) s.first := by
  cases h with
  | stop => exact .stop _
  | nil => exact .nil
  | @offer x t r h =>
    cases r <;> exact .offer (t := fun _ => .nil) (r := .done []) .nil

theorem Sees.append_more {xs : List V} {s : Producer V} (h : Sees (.more xs) s)
    (tail : Unit → Producer V) : Sees (.more xs) (append s tail) := by
  generalize e : Report.more xs = r at h
  induction h generalizing xs with
  | stop => cases e; exact .stop _
  | nil => cases e
  | @offer x t r _ ih =>
    cases r with
    | done => cases e
    | more ys =>
      cases e
      exact .offer (r := .more ys) (t := fun _ => append (t ()) tail) (ih rfl)

theorem Sees.append_done {xs : List V} {s : Producer V} {tail : Unit → Producer V}
    {r : Report V} (h : Sees (.done xs) s) (later : Sees r (tail ())) :
    Sees (r.prepend xs) (append s tail) := by
  generalize e : Report.done xs = u at h
  induction h generalizing xs with
  | stop => cases e
  | nil => cases e; rw [Report.prepend_nil]; exact later
  | @offer x t u _ ih =>
    cases u with
    | more => cases e
    | done ys =>
      cases e
      have step := Sees.offer (x := x) (t := fun _ => append (t ()) tail) (ih rfl)
      cases r <;> exact step

theorem Sees.push_inv {x : V} {r : Report V} {s : Producer V} (h : Sees (push x r) s) :
    ∃ t, s = Producer.offer x t ∧ Sees r (t ()) := by
  generalize e : push x r = a at h
  cases h with
  | stop | nil => cases r <;> cases e
  | @offer y t b seen =>
    cases r <;> cases b <;> simp only [push,Report.more.injEq,Report.done.injEq,List.cons.injEq,
      reduceCtorEq] at e
    all_goals obtain ⟨rfl,rfl⟩ := e; exact ⟨_,rfl,seen⟩

end Producer

open Producer

/-- Only the equation of the selected call is opened. -/
def execute (serve : Q → Producer V) : Code Q V → Producer V
  | .empty => .nil
  | .quote x => single x
  | .call q => serve q
  | .superpose l r => append (execute serve l) fun _ => execute serve r
  | .letE e k => flatMap (fun x => execute serve (k x)) (execute serve e)
  | .once e => first (execute serve e)
  | .collapse e k => gather (fun xs => execute serve (k xs)) (execute serve e)

def run (P : Equations Q V) : Nat → Q → Producer V
  | 0, _ => .stop
  | n+1, q => execute (run P n) (P q)

theorem execute_sound {ρ : Replies Q V} {serve : Q → Producer V}
    (ok : ∀ q, ρ q (serve q).report) (e : Code Q V) :
    e.eval .written ρ (execute serve e).report := by
  induction e with
  | empty | quote => exact Or.inr rfl
  | call q => exact Or.inr (ok q)
  | superpose a b ha hb =>
    exact Or.inl (appended (tail := fun _ => execute serve b) ha hb)
  | letE e k h ih => exact ⟨_,h,mapped _ (fun x => execute serve (k x)) ih⟩
  | once _ h => exact ⟨_,h,report_first _⟩
  | collapse e k h ih =>
    rw [execute,gather]
    cases eq : (execute serve e).report with
    | more xs => exact Or.inr ⟨⟨xs,eq ▸ h⟩,rfl⟩
    | done xs => exact Or.inl ⟨xs,eq ▸ h,ih _⟩

theorem run_sound (P : Equations Q V) (n : Nat) (q : Q) :
    P.runs .written q (run P n q).report := by
  induction n generalizing q with
  | zero => exact .stop _
  | succ n ih =>
    rw [Equations.unfold_at P .written q]
    exact execute_sound ih (P q)

end Mettapedia.GSLT.Compilation.AnswerSearch.Stream
