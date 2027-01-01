module

public import Mettapedia.GSLT.Compilation.BottomUp.PartialSearchMachine

/-!
# A recursive empty return with a live local

An entry takes a natural number. Its only recursive call is in tail
position and reduces the number by one. At zero it returns no answer.
An enclosing case has one local. The register that would receive an
answer is also the register holding that local. On absence the arm
still sees the *original* input and adds one.

An empty result from a selected arm goes to the enclosing case.
A missing entry declines even with an absence handler. An unbounded
recursive call has no completed bag of any size.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.PartialSearch.Controls

open AnswerSearch
open Mettapedia.Machines.RegisterCode
open Mettapedia.Machines.RegisterCode.Partial

inductive Label where
  | start | check | zero | failed | subtract | predecessor | recur | result | recover
  | selected | outer | missing | unsupported | defaultArm | ordinary | forever
  deriving DecidableEq

open Example (sem Op Head fuses)

def program : Graph ℕ ℕ ℕ Head Label (Node ℕ Op ℕ Head)
  | .start => .bind .check 0 .result (.arm .recover)
  | .check => .test .zero .failed .subtract
  | .zero => .block (.op .lt [.slot 0, .lit 1])
  | .failed => .empty
  | .subtract => .bind .predecessor 0 .recur .escape
  | .predecessor => .block (.op .sub [.slot 0, .lit 1])
  | .recur => .invoke .tri [.reg 0]
  | .result => .block (.slot 0)
  | .recover => .block (.op .add [.slot 0, .lit 1])
  | .selected => .bind .result 0 .failed (.arm .result)
  | .outer => .bind .selected 0 .result (.arm .recover)
  | .missing => .invoke .tri []
  | .unsupported => .bind .missing 0 .result (.arm .recover)
  | .defaultArm => .bind .failed 0 .result (.token 9)
  | .ordinary => .bind .failed 0 .result .escape
  | .forever => .test .forever .result .failed

def regs (n : ℕ) : Regs ℕ := fun i => if i = 0 then some n else none

def entered : Entry ℕ Head Label
  | .tri,[n] => some (.check,regs n)
  | _,_ => none

def inputs : Label → Finset ℕ
  | .failed | .missing | .defaultArm | .ordinary => ∅
  | _ => {0}

def width (_ : Label) := 1

theorem scoped_blocks : ScopedBlocks sem program width := by
  intro j body eq
  cases j <;> simp only [program,Site.block.injEq,reduceCtorEq] at eq
  all_goals
    subst body
    exact ⟨{0},by simp [Scoped,ScopedArgs],by simp [width]⟩

theorem live : Live.Le sem.toPatterns inputs (lower program width fuses) := by
  intro j
  cases j <;> decide

def pc (l : Label) (n : ℕ) : PC ℕ Label := some (l,regs n)
def calls := source sem entered program (nodeAnswer sem 0)
def machineCode := Live.compact sem entered (lower program width fuses)
  (codeAnswer sem fuses (fun _ _ _ _ => none) 0) inputs

/-- The arithmetic is performed by existing register blocks. -/
theorem ends_iff (l : Label) (n : ℕ) (b : Multiset ℕ) :
    Search.ends (Reported (step calls) (pc l n)) b ↔
      ∃ cost r ys, slice machineCode cost (.run (pc l n) (.root [])) = (.done r,cost) ∧
        r.report = some ys ∧ (ys : Multiset ℕ) = b :=
  compiled sem entered program width fuses inputs (fun _ _ _ _ => none) 0 scoped_blocks
    Example.sem_entersScoped live _ _

private theorem dec (n : ℕ) :
    Returns calls (pc .predecessor (n+1)) (.one n) 1 :=
  .finish rfl

private theorem restart (n : ℕ) :
    normal sem 0 Label.recur (regs (n+1)) n = pc .recur n := by
  unfold normal pc
  simp only [sem, Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
  funext i
  by_cases same : i = 0
  · subst i; simp [regs]
  · simp [regs,same]

theorem fails (n : ℕ) : Returns calls (pc .check n) .empty (5*n+3) := by
  induction n with
  | zero =>
    exact .resume (x := pc .zero 0)
      (f := ⟨fun v => (sem.truth v).map fun b =>
        (if b then Label.failed else Label.subtract,regs 0),none⟩)
      (y := pc .failed 0) rfl (.finish (r := .one 1) rfl) rfl (.finish rfl)
  | succ n ih =>
    have tail : Returns calls (pc .recur n) .empty (5*n+3+1) := .tail rfl ih
    have move : Returns calls (pc .subtract (n+1)) .empty (1+(5*n+3+1)+1) := by
      refine .resume (f := exits sem 0 Label.recur (regs (n+1)) .escape)
        (x := pc .predecessor (n+1)) (mid := .one n) (y := pc .recur n) (n := 1)
        (m := 5*n+3+1) rfl (dec n) ?_ tail
      exact congrArg some (restart n)
    rw [show 5*(n+1)+3 = 1+(1+(5*n+3+1)+1)+1 by omega]
    refine .resume (x := pc .zero (n+1))
      (f := ⟨fun v => (sem.truth v).map fun b =>
        (if b then Label.failed else Label.subtract,regs (n+1)),none⟩)
      (mid := .one 0) (y := pc .subtract (n+1)) (n := 1) (m := 1+(5*n+3+1)+1) rfl ?_ rfl move
    apply Returns.finish
    simp [calls,source,flow,program,pc,completed,eval,evalList,regs,sem,Example.op]

theorem recovered (n : ℕ) : Returns calls (pc .start n) (.one (n+1)) (5*n+5) := by
  rw [show 5*n+5 = (5*n+3)+1+1 by omega]
  exact .resume (f := exits sem 0 Label.result (regs n) (.arm .recover))
    (x := pc .check n) (mid := .empty) (y := pc .recover n) (n := 5*n+3) (m := 1)
    rfl (fails n) rfl (.finish rfl)

theorem original_local (n : ℕ) :
    slice machineCode (5*n+5) (.run (pc .start n) (.root [])) =
      (.done (.one (n+1)),5*n+5) :=
  (transfers sem entered program width fuses inputs (fun _ _ _ _ => none) 0 scoped_blocks
    Example.sem_entersScoped live _ _ _ _).mpr ⟨recovered n,le_rfl⟩

theorem unfinished (n : ℕ) (r : Reply ℕ) (cost : ℕ) :
    slice machineCode (5*n+4) (.run (pc .start n) (.root [])) ≠ (.done r,cost) := by
  intro done
  obtain ⟨run,le⟩ := (transfers sem entered program width fuses inputs
    (fun _ _ _ _ => none) 0 scoped_blocks Example.sem_entersScoped live _ _ _ _).mp done
  have same := (run.unique (recovered n)).2
  omega

/-- A success selects an arm. That arm returns no answer, which
has escaped the inner handler by the time the outer one receives it. -/
theorem selected_empty (n : ℕ) :
    slice machineCode 5 (.run (pc .outer n) (.root [])) = (.done (.one (n+1)),5) := by
  apply (transfers sem entered program width fuses inputs (fun _ _ _ _ => none)
    0 scoped_blocks Example.sem_entersScoped live _ _ _ _).mpr
  refine ⟨?_,le_rfl⟩
  refine .resume (x := pc .selected n) (mid := .empty) (y := pc .recover n)
    (n := 3) (m := 1) (f := exits sem 0 Label.result (regs n) (.arm .recover))
    rfl ?_ rfl (.finish rfl)
  let t := normal sem 0 Label.failed (regs n) n
  exact .resume (x := pc .result n) (mid := .one n) (y := t)
    (n := 1) (m := 1) (f := exits sem 0 Label.failed (regs n) (.arm .result))
    rfl (.finish rfl) rfl (.finish rfl)

/-- Cases agree on actual values, yet can select different targets on
absence. A strict position has no such target. -/
theorem two_policies :
    slice machineCode 3 (.run (pc .defaultArm 3) (.root [])) = (.done (.one 9),3) ∧
    slice machineCode 3 (.run (pc .ordinary 3) (.root [])) = (.done .empty,2) := by
  constructor <;> rfl

theorem unsupported_entry :
    slice machineCode 4 (.run (pc .unsupported 7) (.root [])) = (.done .decline,3) := by
  rfl

theorem destination_is_live :
    0 ∈ Live.across sem.toPatterns inputs 0 Label.result (.arm Label.recover : Absence ℕ Label) ∧
    0 ∉ Live.across sem.toPatterns inputs 0 Label.result (.escape : Absence ℕ Label) := by
  decide

/-- Keeping only the ordinary return's saved registers changes a
successful answer into a decline on the exceptional path. -/
theorem missing_destination :
    let forget := Live.keep (Live.across sem.toPatterns inputs 0 Label.result
      (.escape : Absence ℕ Label)) (regs 6)
    slice machineCode 1 (.run (pc .recover 6) (.root [])) = (.done (.one 7),1) ∧
      slice machineCode 1 (.run (some (Label.recover,forget)) (.root [])) = (.done .decline,1) := by
  constructor <;> rfl

theorem no_completion (r : Reply ℕ) (n : ℕ) :
    ¬ Returns calls (pc .forever 3) r n := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    intro h
    cases h with
    | finish eq | tail eq _ => cases eq
    | escape eq first _ =>
      cases eq
      exact ih _ (by omega) _ first
    | resume eq first _ _ =>
      cases eq
      exact ih _ (by omega) _ first

theorem cannot_observe_absence (b : Multiset ℕ) :
    ¬ Search.ends (Reported (step calls) (pc .forever 3)) b := by
  rintro ⟨xs,seen,_⟩
  obtain ⟨r,n,run,_⟩ := PartialSearch.exact.mp seen
  exact no_completion r n run

/-- Empty and an error carried as data give distinct answers. A
second occurrence, even of the same datum, defeats this fragment. -/
theorem data_and_repetition {A : Type} (x : A) :
    (Reply.one x).report ≠ Reply.empty.report ∧
    ¬ ∃ r : Reply A, r.report = some [x,x] := by
  refine ⟨by simp [Reply.report],?_⟩
  rintro ⟨r,eq⟩
  cases r <;> simp [Reply.report] at eq

end Mettapedia.GSLT.Compilation.BottomUp.PartialSearch.Controls
