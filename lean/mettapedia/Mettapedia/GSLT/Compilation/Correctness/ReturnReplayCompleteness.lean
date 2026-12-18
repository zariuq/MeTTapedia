module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

/-!
# Completeness of finite call replay

A reader can recover every ordinary execution when it can name
each offered rule, recheck every positive test, and compare a
request with itself. This concerns programs with explicit scopes
and no cofinite branch. A successful replay can additionally cite
entries in a previously verified result book.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

open CallReturn

universe u

variable {Q A T R K : Type u} {P : Program Q A T R}
  [DecidableEq Q] [DecidableEq A] (reader : Reader P K)

structure Complete : Prop where
  localScopes : P.opensNames = false
  names : ∀ q r b, P.entry q r b → ∃ k, reader.clause q k = some (r,b)
  tests : ∀ g, P.holds g → reader.test g
  reflexive : ∀ q, reader.sameRequest q q

variable {reader} (ok : Complete reader)
include ok

theorem Complete.move {a e b} (edge : Step P a e b) (book : Results Q A) :
    ∃ move, step reader book a move = some b := by
  cases edge with
  | enter h =>
    obtain ⟨k,read⟩ := ok.names _ _ _ h
    exact ⟨.enter k, by simp [step,read]⟩
  | check h => exact ⟨.test,by simp [step,ok.tests _ h]⟩
  | @push q _ _ => exact ⟨.push q,by simp [step,ok.reflexive]⟩
  | @yield v _ => exact ⟨.yield v,by simp [step]⟩
  | @pop v _ _ => exact ⟨.pop v,by simp [step]⟩
  | fresh enabled => exact False.elim (Bool.false_ne_true (ok.localScopes.symm.trans enabled))

theorem Complete.walk {a log b} (h : Walk P a log b)
    (book : Results Q A) (cost : Work Q A T K) :
    ∃ (moves : List (Move Q A K)) (total : Nat), moves.length = log.length ∧
      replay reader book cost moves a = some (b,total) := by
  induction h with
  | refl => exact ⟨[],0,rfl,rfl⟩
  | @step start _ _ _ _ edge _ ih =>
    obtain ⟨move,took⟩ := ok.move edge book
    obtain ⟨rest,t,count,done⟩ := ih
    exact ⟨move :: rest, cost start move + t,congrArg Nat.succ count,by simp [replay,took,done]⟩

theorem Complete.answer {book : Results Q A} (valid : book.Valid P)
    (cost : Work Q A T K) (q : Q) (v : A) :
    (∃ moves total, replay reader book cost moves ⟨.call q,[]⟩ =
      some (⟨.returned v,[]⟩,total)) ↔ ∃ trace, Evaluation P (.call q) v trace := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨trace,walked⟩ := replay_sound reader valid cost h
    exact ⟨trace,(walk_iff _).mp walked⟩
  · rintro ⟨trace,h⟩
    obtain ⟨moves,t,_,done⟩ := ok.walk ((walk_iff _).mpr h) book cost
    exact ⟨moves,t,done⟩

end Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay
