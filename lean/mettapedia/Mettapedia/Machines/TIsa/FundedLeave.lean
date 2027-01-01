module

public import Mettapedia.Machines.TIsa.FundedTurn
public import Mettapedia.Machines.TIsa.CarriedResume

/-!
# Leaving a loop, and saving its suspended call

A self-call equation returns at an answer leaf. The compiled loop can
share one copy of the answer code after the loop, using LEAVE to reach
it. A pause also reaches that code, but only after its own handler.
The proof covers an arbitrary returning suffix. A return inside the
loop bypasses both the pause handler and the suffix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Turn

open SourceSyntax WordExecution WordLiveness CarriedFrame PreparedFrameAccess

def Terminal (code : Stmt) : Prop :=
  ∀ s, ∃ tag value t, execute s code = .returned tag value t

theorem returns (tag : ExitStatus) (r : Reg) : Terminal (.ret tag r) :=
  fun s => ⟨tag,s.registers r,s,rfl⟩

theorem terminal_seq (first : Stmt) {last : Stmt} (done : Terminal last) :
    Terminal (.seq first last) := by
  intro s
  rw [execute_seq]
  cases execute s first with
  | continuing next => exact done next
  | returned tag value t => exact ⟨tag,value,t,rfl⟩

variable (turn : Turn) (d : Funding.Grade) (pause : Stmt) {exit : Stmt}

/-- The continuation is called only by a next leaf. -/
theorem follow_then (done : Terminal exit) (s : State) (again : State → Flow) :
    (turn.follow again s).thenContinue (execute · exit) =
      (execute s (turn.statement exit)).thenContinue
        (fun t => (again t).thenContinue (execute · exit)) := by
  induction turn generalizing s with
  | next | ret => rfl
  | leave =>
    obtain ⟨tag,value,t,run⟩ := done s
    rw [statement,run]
    exact run
  | seq a b ih =>
    rw [follow,statement,execute_seq]
    cases execute s a with
    | continuing t => exact ih t
    | returned => rfl
  | branch c a b ia ib =>
    rw [follow,statement,execute_branch]
    split
    · exact ia s
    · split
      · exact ib s
      · rfl

theorem expand_then (done : Terminal exit) (n : ℕ) (s : State) (h : Valid s) :
    (expand d turn pause n s).thenContinue (execute · exit) =
      (visit d (turn.statement exit) n s).thenContinue
        (fun t => (execute t pause).thenContinue (execute · exit)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases fits : d.units.toNat ≤ credit s
    · rw [expand,ite_eq_left fits,follow_then turn done,visit_succ d _ n h fits]
      cases observed : execute (pay s d.units) (turn.statement exit) with
      | returned => rfl
      | continuing t =>
        exact ih t (progress d _ h fits observed).1.valid
    · rw [expand,visit,ite_eq_right fits,ite_eq_right fits]
      rfl

/-- Place the return code once behind the loop. On a pause its handler
may fall through to that suffix, or return an outcome of its own. -/
theorem run_then (done : Terminal exit) (s : State) (h : Valid s) :
    (run d turn pause s h).thenContinue (execute · exit) =
      (FundedLoop.run d (turn.statement exit) s h).thenContinue
        (fun t => (execute t pause).thenContinue (execute · exit)) := by
  let n := credit s / d.units.toNat
  rw [enough d turn pause n s h le_rfl,
    ← FundedLoop.enough d (turn.statement exit) n s h le_rfl]
  exact expand_then turn d pause done n s h

theorem linear (body : Stmt) (s : State) (h : Valid s) :
    run d (.seq body .next) .skip s h = FundedLoop.run d body s h := by
  have same (n : ℕ) (t : State) (valid : Valid t) :
      expand d (.seq body .next) .skip n t = visit d body n t := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      by_cases fits : d.units.toNat ≤ credit t
      · rw [expand, ite_eq_left fits, follow, visit_succ d _ n valid fits]
        cases observed : execute (pay t d.units) body with
        | returned => rfl
        | continuing u => exact ih u (progress d _ valid fits observed).1.valid
      · rw [expand, visit, ite_eq_right fits, ite_eq_right fits]
        rfl
  rw [enough _ _ _ _ _ _ le_rfl, same _ _ h, FundedLoop.enough _ _ _ _ _ le_rfl]

/-- Every equation exit is an exit of the compiled turn. The unpaid
entry is the only one at which saving the staged arguments is needed. -/
theorem completed {s t : State} (h : Valid s) (done : Terminal exit)
    {tag : ExitStatus} {v : Word}
    (result : FundedLoop.run d (turn.statement exit) s h = .returned tag v t) :
    (run d turn pause s h).thenContinue (execute · exit) = .returned tag v t := by
  rw [run_then turn d pause done, result]
  rfl

/-- **The pause boundary.** From agreeing staged inputs an ordinary
sequence of calls stops with the same unentered call, while the
compiled turn saves its parameters and transfers to its suffix. -/
theorem save_pending {World : Type} {program : World → Option SelfTailBackEdge.Equation}
    {world : World} (junk : Registers) {e : SelfTailBackEdge.Equation}
    (current : program world = some e) (carry : Carried e) (shape : e.body = turn.statement exit)
    (done : Terminal exit) {s t pending : State} (h : Valid t)
    (agree : Agree e.staged.toFinset s t)
    (stopped : FundedLoop.run d e.body t h = .continuing pending)
    {c : Convention} {slot : Reg → ℕ} {offset width : ℕ}
    (layout : FrameLayout c pending offset width) (fits : Fits c slot width e.staged) :
    ∃ original saved,
      calls program world junk d (credit t / d.units.toNat) e s = .continuing original ∧
      Agree e.staged.toFinset original pending ∧
      credit pending < d.units.toNat ∧
      Spill c slot offset e.staged pending saved ∧
      (run d turn (save c slot e.staged) t h).thenContinue (execute · exit) =
        execute saved exit := by
  have related := carries_calls program world junk d carry current _ agree h le_rfl
  rw [stopped] at related
  obtain ⟨saved,writes,spill⟩ := save_runs layout fits
  obtain ⟨_,short⟩ := paused d _ stopped
  generalize calls program world junk d (credit t / d.units.toNat) e s = answer at related
  cases related with
  | continuing same =>
    refine ⟨_,saved,rfl,same,short,spill,?_⟩
    rw [run_then turn d _ done, ← shape, stopped]
    change (execute pending (save c slot e.staged)).thenContinue (execute · exit) = _
    rw [writes]
    rfl

end Mettapedia.Machines.TIsa.FundedLoop.Turn
