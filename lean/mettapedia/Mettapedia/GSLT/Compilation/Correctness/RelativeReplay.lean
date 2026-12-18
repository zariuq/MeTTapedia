module

public import Mettapedia.GSLT.Compilation.Correctness.ReturnReplayCompleteness
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel

/-!
# Replay relative to assumptions

Reading a book of results as hypotheses permits open derivations. The
ordinary replay algorithm needs no new instruction. Each hypothesis
can be used at its position through a citation. Extending the meaning of
the program with exactly those leaves characterizes every successful
replay. A reader must compare requests exactly, since a comparison that
transports only closed answers need not transport hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

open CallReturn

universe u

variable {Q A T R K : Type u} (P : Program Q A T R) (book : Results Q A)

/-- A missing rule index denotes a positional assumption. -/
def relative : Program Q A T (Option R) where
  entry q r b := match r with
    | some i => P.entry q i b
    | none => ∃ (j : Nat) (v : A), book[j]? = some (q,v) ∧ b = .yield v
  holds := P.holds
  opensNames := P.opensNames

theorem assumed : book.Valid (relative P book) := by
  intro i q v seen
  exact ⟨_,.enter (r := none) ⟨i,v,seen,rfl⟩ (.yield v)⟩

variable {P} [DecidableEq Q] [DecidableEq A] (reader : Reader P K)

def Reader.relative (exactRequest : ∀ q z, reader.sameRequest q z → q = z) :
    Reader (relative P book) K where
  clause q k := (reader.clause q k).map fun p => (some p.1,p.2)
  entered := by
    intro q k r b ok
    cases h : reader.clause q k with
    | none => simp [h] at ok
    | some p =>
      obtain ⟨i,c⟩ := p
      simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact reader.entered h
  test := reader.test
  checked := reader.checked
  sameRequest := reader.sameRequest
  transport := fun h ok => (exactRequest _ _ h).symm ▸ ok

variable (exactRequest : ∀ q z, reader.sameRequest q z → q = z)

theorem step_relative (x : State Q A T) (m : Move Q A K) :
    step (reader.relative book exactRequest) book x m = step reader book x m := by
  obtain ⟨focus,stack⟩ := x
  cases focus with
  | call q =>
    cases m with
    | enter k => cases h : reader.clause q k <;> simp [step,Reader.relative,h]
    | _ => rfl
  | run b => cases b <;> cases m <;> rfl
  | returned v => cases stack <;> cases m <;> rfl

theorem replay_relative (cost : Work Q A T K) (xs : List (Move Q A K)) (x : State Q A T) :
    replay (reader.relative book exactRequest) book cost xs x = replay reader book cost xs x := by
  induction xs generalizing x with
  | nil => rfl
  | cons m xs ih => simp only [replay,step_relative,ih]

variable {reader} (ok : Complete reader)
include ok

/-- An ordinary declaration is read by name. A leaf is read directly
from the chosen position and requires no separate name. -/
theorem Complete.relative_walk {focus v tr}
    (ev : Evaluation (relative P book) focus v tr) (cost : Work Q A T K) (k : List (Frame Q A T)) :
    ∃ ms n, replay reader book cost ms ⟨focus,k⟩ = some (⟨.returned v,k⟩,n) := by
  induction ev generalizing k with
  | @enter q r b v tr entry proof ih =>
    cases r with
    | some i =>
      obtain ⟨ticket,read⟩ := ok.names q i b entry
      obtain ⟨ms,n,yes⟩ := ih k
      exact ⟨.enter ticket :: ms,by simp [replay,step,read,yes]⟩
    | none =>
      obtain ⟨index,value,h,rfl⟩ := entry
      cases proof
      exact ⟨[.cite index q v],by simp [replay,step,h,ok.reflexive]⟩
  | check h _ ih =>
    obtain ⟨ms,n,yes⟩ := ih k
    exact ⟨.test :: ms,by simp [replay,step,ok.tests _ h,yes]⟩
  | @invoke q resume value _ _ _ _ _ first last =>
    obtain ⟨child,m,left⟩ := first (resume :: k)
    obtain ⟨rest,n,right⟩ := last k
    refine ⟨.push q :: child ++ .pop value :: rest,?_⟩
    rw [List.cons_append,replay]
    simp [step,ok.reflexive,replay_append,left,replay,right]
  | fresh active => exact False.elim (Bool.false_ne_true (ok.localScopes.symm.trans active))
  | yield v => exact ⟨[.yield v],by simp [replay,step]⟩
  | returned => exact ⟨[],0,rfl⟩

theorem Complete.relative_answer (strict : ∀ q z, reader.sameRequest q z → q = z)
    (cost : Work Q A T K) (q : Q) (v : A) :
    (∃ moves total, replay reader book cost moves ⟨.call q,[]⟩ =
      some (⟨.returned v,[]⟩,total)) ↔ (relative P book).leastModel q v := by
  rw [CallReturn.Program.leastModel_iff_derivable]
  constructor
  · rintro ⟨ms,n,yes⟩
    rw [← replay_relative book reader strict] at yes
    obtain ⟨tr,h⟩ := replay_sound _ (assumed P book) cost yes
    exact ⟨tr,(walk_iff _).mp h⟩
  · rintro ⟨_,ev⟩
    exact ok.relative_walk book ev cost []

#print axioms Complete.relative_answer

end Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay
