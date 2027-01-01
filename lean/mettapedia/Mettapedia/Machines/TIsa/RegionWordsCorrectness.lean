module

public import Mettapedia.Machines.TIsa.RegionWordsCompiler

/-!
# Correctness of scoped region-word compilation

The induction includes call specialization under freshly bound locals,
failed accesses, all branch exits and a second invocation of the very
same paid loop. The induction parameter for this last case is the
source execution derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution FundedLoop

/-! ## The continuation interface -/

section

variable {m n : ℕ} {tail : Bool} {ρ : Places n} {x : Store n} {s : State}
    {d : Reg} {free : List Reg} {code : Code}

namespace Code

theorem skip_plug (k : Block) (s : State) :
    ((meaning .skip).plug k).run s = k.run s := by
  rw [meaning, Extended.meaning]
  rfl

theorem leave_plug (k : Block) (s : State) :
    ((meaning (Extended.extra .leave)).plug k).run s = .continuing s := by
  simp only [meaning, Extended.extra, Extended.meaning, Instruction.view]
  rfl

theorem return_plug (r : Reg) (k : Block) (s : State) :
    ((meaning (.ret .completed r)).plug k).run s = .returned .completed (s.registers r) s := by
  rw [meaning, Extended.meaning]
  rfl

theorem move_plug (dest src : Reg) (k : Block) (s : State) :
    ((meaning (basic (.move .u64 dest src))).plug k).run s =
      k.run (s.write dest (s.registers src)) := by
  rw [meaning, basic, Extended.ordinary]
  rfl

theorem branch_plug (d : Reg) (yes no : Code) (k : Block) (s : State) :
    ((meaning (.seq (Cmd.guard d) (.branch d yes no))).plug k).run s =
      ((meaning (if s.registers d = 0 then no else yes)).plug k).run
        (s.write d (booleanWord (s.registers d != 0))) := by
  have guard : run (Cmd.guard d) s = .continuing (s.write d (booleanWord (s.registers d != 0))) :=
    pair_run (.compare .notEqual) d d (.immediate 0) s
  rw [seq_plug, guard, Structured.Flow.thenContinue, meaning, Extended.meaning]
  simp only [OpenBlock.branch, Block.branch, State.write, Function.update_self]
  by_cases z : s.registers d = 0#64 <;> simp [z, booleanWord, meaning]

def loop (price : Funding.Grade) (body pause : Code) : Code := Extended.funded price body pause

/-- Only the continuing exit of a paid body re-enters the loop.
LEAVE reaches k and a return bypasses it. -/
theorem loop_plug (price : Funding.Grade) (body pause : Code) (k : Block)
    (s : State) (valid : Valid s) :
    ((meaning (loop price body pause)).plug k).run s =
      (if price.units.toNat ≤ credit s then
        ((meaning body).plug (meaning (loop price body pause)).close).run (pay s price.units)
       else run pause s).thenContinue k.run := by
  have unfoldLoop : meaning (loop price body pause) =
      OpenBlock.atom (OpenBlock.funded price (meaning body) (meaning pause).close) := by
    simp only [loop, meaning, Extended.funded, Extended.extra, Extended.meaning, Instruction.view]
  rw [unfoldLoop, OpenBlock.close_atom]
  change ((OpenBlock.funded _ _ _).run s).thenContinue _ = _
  rw [OpenBlock.step _ _ _ _ valid]
  rfl

theorem loop_bind (price : Funding.Grade) (body pause : Code) (k : Block) (s : State) :
    (run (loop price body pause) s).thenContinue k.run =
      ((meaning (loop price body pause)).plug k).run s := by
  simp only [run, meaning, loop, Extended.funded, Extended.extra, Extended.meaning,
    Instruction.view, OpenBlock.close_atom]
  rfl

end Code

theorem Expr.ready (e : Expr m) (σ : Subst m n) (l : Layout ρ (d :: free)) (h : Realizes ρ x s)
    {v : Word} (ok : (e.meaning σ.meaning).read x = some v)
    (make : (e.bind σ).compile ρ d free = some code) :
    ∃ t, Realizes ρ x t ∧ Code.run code s = .continuing t ∧ t.registers d = v := by
  have effect := e.specialized σ l h make
  rw [ok] at effect
  obtain ⟨t, changes, result⟩ := effect
  exact ⟨t, h.scratch l changes, result⟩

theorem Expr.invalid (e : Expr m) (σ : Subst m n) (l : Layout ρ (d :: free)) (h : Realizes ρ x s)
    (bad : (e.meaning σ.meaning).read x = none)
    (make : (e.bind σ).compile ρ d free = some code) :
    Produced s d free none (Code.run code s) := by
  have effect := e.specialized σ l h make
  rwa [bad] at effect

theorem compilePut_specialized (a : View) (i v : Expr m) (σ : Subst m n)
    (l : Layout ρ free) (h : Realizes ρ x s)
    (make : compilePut ρ a (i.bind σ) (v.bind σ) free = some code) :
    Stored ρ x (writing x a ((i.meaning σ.meaning).read x) ((v.meaning σ.meaning).read x))
      (Code.run code s) := by
  have effect := compilePut_correct _ _ _ l h make
  rwa [Expr.eval, Expr.eval, Expr.meaning_bind, Expr.meaning_bind] at effect

/-- The successor belongs to the surrounding context. A local may be
dropped before calling it since the target state is unchanged by pop. -/
def Signal.finish (k : Block) (s : State) : Signal tail → Flow
  | .next => k.run s
  | .leave => .continuing s
  | .ret tag value => .returned tag value s

def Matches (ρ : Places n) (x : Store n) (exit : Signal tail) (k : Block) (out : Flow) : Prop :=
  ∃ t, Realizes ρ x t ∧ out = exit.finish k t

namespace Matches

theorem pop {r : Reg} {y : Store (n+1)} {exit : Signal tail} {k : Block} {out : Flow}
    (h : Matches (ρ.push r) y exit k out) : Matches ρ y.pop exit k out := by
  obtain ⟨t, ready, result⟩ := h
  exact ⟨t, ready.pop, result⟩

theorem invalid_seq {next : Code} (h : Realizes ρ x s) (l : Layout ρ (d :: free))
    (fault : Produced s d free none (Code.run code s)) (k : Block) :
    Matches ρ x (invalid (tail := tail)) k ((Code.meaning (.seq code next)).plug k |>.run s) := by
  obtain ⟨t, writes, first⟩ := fault
  rw [Code.seq_plug, show Code.run code s = fail .invalidInput t from first]
  exact ⟨t, h.scratch l writes, rfl⟩

end Matches

end

/-! ## Forward simulation, termination and reflection -/

variable {m n : ℕ} {tail : Bool}
    {env : Env m n} {source : Cmd m tail} {x y : Store n} {exit : Signal tail}

/-- Every source execution of a successfully compiled command has the
same visible effects in the word machine, for *any* continuation. The
substitution presents the closure environment and the register layout
presents its lexical storage. Neither valuation is required to be closed. -/
theorem Run.compositional (execution : Run env source x y exit) :
    ∀ {σ : Subst m n} {ρ : Places n} {free : List Reg} {code : Code} {s : State},
       σ.meaning = env → Layout ρ free → Realizes ρ x s →
       source.compile σ ρ free = some code → ∀ k : Block,
       Matches ρ y exit k (((Code.meaning code).plug k).run s) := by
  induction execution with
  | skip =>
    intro σ ρ free code s _ _ ready make k
    rw [Cmd.compile] at make
    cases make
    rw [Code.skip_plug]
    exact ⟨s, ready, rfl⟩
  | leave =>
    intro σ ρ free code s _ _ ready make k
    rw [Cmd.compile] at make
    cases make
    rw [Code.leave_plug]
    exact ⟨s, ready, rfl⟩
  | @ret m n tail env x e v value =>
    intro σ ρ free code s names l h make k
    subst env
    cases free with
    | nil => simp [Cmd.compile] at make
    | cons d rest =>
      simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨expression, compiled, rfl⟩ := make
      obtain ⟨t, ready, step, reg⟩ := Expr.ready e σ l h value compiled
      rw [Code.seq_plug, step, Structured.Flow.thenContinue, Code.return_plug, reg]
      exact ⟨t, ready, rfl⟩
  | @retFault m n tail env x e fault =>
    intro σ ρ free code s names l h make k
    subst env
    cases free with
    | nil => simp [Cmd.compile] at make
    | cons d rest =>
      simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨expression, compiled, rfl⟩ := make
      exact Matches.invalid_seq h l (Expr.invalid e σ l h fault compiled) k
  | @set m n tail env x i j e v target value =>
    intro σ ρ free code s names l h make k
    subst env
    change ((σ i).meaning Binding.slot).place = some j at target
    rw [Expr.place_eq] at target
    cases free with
    | nil => simp [Cmd.compile] at make
    | cons d rest =>
      simp only [Cmd.compile, target, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨expression, compiled, rfl⟩ := make
      obtain ⟨t, ready, step, reg⟩ := Expr.ready e σ l h value compiled
      rw [Code.seq_plug, step, Structured.Flow.thenContinue, Code.move_plug, reg]
      exact ⟨_, ready.set l j v, rfl⟩
  | @setFault m n tail env x i e fault =>
    intro σ ρ free code s names l h make k
    subst env
    cases free with
    | nil => simp [Cmd.compile] at make
    | cons d rest =>
      simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨_, _, expression, compiled, rfl⟩ := make
      exact Matches.invalid_seq h l (Expr.invalid e σ l h fault compiled) k
  | @put m n tail env x a i v heap write =>
    intro σ ρ free code s names l h make k
    subst env
    simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨update, build, rfl⟩ := make
    have result := compilePut_specialized a i v σ l h build
    rw [write] at result
    obtain ⟨t, ready, step⟩ := result
    rw [Code.seq_plug, step, Structured.Flow.thenContinue, Code.skip_plug]
    exact ⟨t, ready, rfl⟩
  | @putFault m n tail env x a i v fault =>
    intro σ ρ free code s names l h make k
    subst env
    simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨update, build, rfl⟩ := make
    have result := compilePut_specialized a i v σ l h build
    rw [fault] at result
    obtain ⟨t, ready, step⟩ := result
    rw [Code.seq_plug, step]
    exact ⟨t, ready, rfl⟩
  | @letCell m n tail env x y e body v exit value _ ih =>
    intro σ ρ free code s names l h make k
    subst env
    cases free with
    | nil => simp [Cmd.compile] at make
    | cons d rest =>
      simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨expression, compiled, next, bodyCode, rfl⟩ := make
      obtain ⟨t, ready, step, reg⟩ := Expr.ready e σ l h value compiled
      rw [Code.seq_plug, step, Structured.Flow.thenContinue]
      exact (ih σ.under_meaning l.push (ready.push v reg) bodyCode k).pop
  | @letFault m n tail env x e body fault =>
    intro σ ρ free code s names l h make k
    subst env
    cases free with
    | nil => simp [Cmd.compile] at make
    | cons d rest =>
      simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨expression, compiled, _, _, rfl⟩ := make
      exact Matches.invalid_seq h l (Expr.invalid e σ l h fault compiled) k
  | seq _ _ ia ib =>
    intro σ ρ free code s names l h make k
    simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨a, first, b, next, rfl⟩ := make
    obtain ⟨t, ready, step⟩ := ia names l h first (.ofStmt .skip)
    rw [Code.seq_plug, show Code.run a s = .continuing t from step, Structured.Flow.thenContinue]
    exact ib names l ready next k
  | @stopped m n tail env x y a tag v b _ ih =>
    intro σ ρ free code s names l h make k
    simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨left, first, _, _, rfl⟩ := make
    obtain ⟨t, ready, step⟩ := ih names l h first (.ofStmt .skip)
    rw [Code.seq_plug, show Code.run left s = .returned tag v t from step]
    exact ⟨_, ready, rfl⟩
  | @branch m n tail env x y e yes no v exit value _ ih =>
    intro σ ρ free code s names l h make k
    subst env
    cases free with
    | nil => simp [Cmd.compile] at make
    | cons d rest =>
      simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨expression, compiled, left, hl, right, hr, rfl⟩ := make
      obtain ⟨t, ready, step, reg⟩ := Expr.ready e σ l h value compiled
      have chosen : (if v = 0 then no else yes).compile σ ρ (d :: rest) =
          some (if v = 0 then right else left) := by split <;> assumption
      rw [Code.seq_plug, step, Structured.Flow.thenContinue, Code.branch_plug, reg]
      exact ih rfl l (ready.scratch l (Writes.refl.head _)) chosen k
  | @testFault m n tail env x e yes no fault =>
    intro σ ρ free code s names l h make k
    subst env
    cases free with
    | nil => simp [Cmd.compile] at make
    | cons d rest =>
      simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨expression, compiled, _, _, _, _, rfl⟩ := make
      exact Matches.invalid_seq h l (Expr.invalid e σ l h fault compiled) k
  | @apply m n arity tail env x y body args exit _ ih =>
    intro σ ρ free code s names l h make k
    subst env
    rw [Cmd.compile] at make
    exact ih (σ.apply_meaning args) l h make k
  | @pause m n tail env x y d body handler short _ ih =>
    intro σ ρ free code s names l h make k
    simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨b, _, p, pause, rfl⟩ := make
    obtain ⟨t, ready, step⟩ := ih names l h pause (.ofStmt .skip)
    rw [← Code.loop, Code.loop_plug _ _ _ _ _ h.valid, h.credit_eq,
        ite_eq_right short, show Code.run p s = .continuing t from step]
    exact ⟨_, ready, rfl⟩
  | @pauseReturn m n tail env x y d body handler tag v short _ ih =>
    intro σ ρ free code s names l h make k
    simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨b, _, p, pause, rfl⟩ := make
    obtain ⟨t, ready, step⟩ := ih names l h pause (.ofStmt .skip)
    rw [← Code.loop, Code.loop_plug _ _ _ _ _ h.valid, h.credit_eq,
        ite_eq_right short, show Code.run p s = .returned tag v t from step]
    exact ⟨_, ready, rfl⟩
  | @again m n tail env x y z d body handler exit fits _ _ ibody iagain =>
    intro σ ρ free code s names l h make k
    have original := make
    simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨b, bodyCode, p, _, rfl⟩ := make
    obtain ⟨t, ready, step⟩ := ibody names l (h.paid d fits) bodyCode (Code.meaning (Code.loop d b p)).close
    rw [← Code.loop, Code.loop_plug _ _ _ _ _ h.valid, h.credit_eq, ite_eq_left fits, step]
    change Matches ρ z exit k ((Code.run (Code.loop d b p) t).thenContinue k.run)
    rw [Code.loop_bind]
    exact iagain names l ready original k
  | @paidLeave m n tail env x y d body handler fits _ ih =>
    intro σ ρ free code s names l h make k
    simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨b, bodyCode, p, _, rfl⟩ := make
    obtain ⟨t, ready, step⟩ := ih names l (h.paid d fits) bodyCode (Code.meaning (Code.loop d b p)).close
    rw [← Code.loop, Code.loop_plug _ _ _ _ _ h.valid, h.credit_eq, ite_eq_left fits, step]
    exact ⟨_, ready, rfl⟩
  | @paidReturn m n tail env x y d body handler tag v fits _ ih =>
    intro σ ρ free code s names l h make k
    simp only [Cmd.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨b, bodyCode, p, _, rfl⟩ := make
    obtain ⟨t, ready, step⟩ := ih names l (h.paid d fits) bodyCode (Code.meaning (Code.loop d b p)).close
    rw [← Code.loop, Code.loop_plug _ _ _ _ _ h.valid, h.credit_eq, ite_eq_left fits, step]
    exact ⟨_, ready, rfl⟩

namespace Heap

def Within (h : Heap) : Prop := h.spent.toNat ≤ h.budget.toNat

/-- All source actions preserve the region authority and the budget.
Protected bytes are unchanged even if the program returns with a fault
after earlier successful writes. -/
structure Keeps (before after : Heap) : Prop where
  regions : after.regions = before.regions
  protectedBytes : ∀ a, before.Protected a → after.memory a = before.memory a
  budget : after.budget = before.budget
  spent : before.spent.toNat ≤ after.spent.toNat
  valid : after.Within

theorem Keeps.refl {h : Heap} (v : h.Within) : Keeps h h :=
  ⟨rfl, fun _ _ => rfl, rfl, le_rfl, v⟩

theorem Keeps.trans {a b c : Heap} (l : Keeps a b) (r : Keeps b c) : Keeps a c := by
  refine ⟨r.regions.trans l.regions, ?_, r.budget.trans l.budget, l.spent.trans r.spent, r.valid⟩
  intro i hi
  have known : b.Protected i := by rw [Protected, l.regions]; exact hi
  exact (r.protectedBytes i known).trans (l.protectedBytes i hi)

theorem Keeps.credit_le {a b : Heap} (h : Keeps a b) : b.credit ≤ a.credit := by
  rw [credit, credit, h.budget]
  exact Nat.sub_le_sub_left h.spent _

theorem paid {h : Heap} {d : Funding.Grade} (v : h.Within) (fits : d.units.toNat ≤ h.credit) :
    Keeps h (h.pay d) ∧ (h.pay d).credit < h.credit := by
  have room := h.budget.isLt
  have positive := d.positive_toNat
  unfold Within at v
  unfold credit at fits
  have debit : (h.pay d).spent.toNat = h.spent.toNat + d.units.toNat := by
    change (h.spent + d.word).toNat = _
    rw [BitVec.toNat_add, d.word_toNat, Nat.mod_eq_of_lt (by omega)]
  have budget : (h.pay d).budget = h.budget := rfl
  refine ⟨⟨rfl, fun _ _ => rfl, rfl, ?_, ?_⟩, ?_⟩
  · omega
  · rw [Within, debit, budget]
    omega
  · rw [credit, credit, debit, budget]
    omega

theorem stores {s : Store n} {a : View} {i v : Option Word} {h : Heap}
    (valid : s.heap.Within) (write : writing s a i v = some h) : Keeps s.heap h := by
  simp only [writing, Option.bind_eq_some_iff] at write
  obtain ⟨index, _, value, _, done⟩ := write
  have untouched : ∀ addr, s.heap.Protected addr → h.memory addr = s.heap.memory addr :=
    fun addr safe => (put_protected done safe).2
  rw [put] at done
  split at done
  · cases addr : s.heap.address a index <;> rw [addr] at done <;> cases done
    exact ⟨rfl, untouched, rfl, le_rfl, valid⟩
  · contradiction

end Heap

theorem Run.keeps (execution : Run env source x y exit) (valid : x.heap.Within) :
    x.heap.Keeps y.heap := by
  induction execution with
  | put write => exact Heap.stores valid write
  | letCell _ _ ih | branch _ _ ih | apply _ ih | stopped _ _ ih
  | pause _ _ _ ih | pauseReturn _ _ _ ih => exact ih valid
  | seq _ _ left right =>
    have first := left valid
    exact first.trans (right first.valid)
  | again fits _ _ iteration rest =>
    have paid := (Heap.paid valid fits).1
    have body := iteration paid.valid
    exact paid.trans (body.trans (rest body.valid))
  | paidLeave _ fits _ ih | paidReturn _ fits _ ih =>
    have paid := (Heap.paid valid fits).1
    exact paid.trans (ih paid.valid)
  | _ => exact Heap.Keeps.refl valid

/-- Existence of a source run follows from the actual credit. The
induction uses no static bound on the number of loop entries. -/
private theorem entries (env : Env m n) (d : Funding.Grade) (body : Cmd m true) (pause : Cmd m false)
    (step : ∀ s : Store n, s.heap.Within → ∃ t exit, Run env body s t exit)
    (stop : ∀ s : Store n, s.heap.Within → ∃ t exit, Run env pause s t exit)
    (x : Store n) (valid : x.heap.Within) :
    ∃ t exit, Run (tail := tail) env (.paid d body pause) x t exit := by
  by_cases fits : d.units.toNat ≤ x.heap.credit
  · have debit := Heap.paid valid fits
    obtain ⟨y, result, first⟩ := step (x.pay d) debit.1.valid
    cases result with
    | next =>
      have keeps := first.keeps debit.1.valid
      have decreases : y.heap.credit < x.heap.credit := lt_of_le_of_lt keeps.credit_le debit.2
      obtain ⟨z, next, rest⟩ := entries env d body pause step stop y keeps.valid
      exact ⟨z, next, .again fits first rest⟩
    | leave => exact ⟨y, _, .paidLeave pause fits first⟩
    | ret tag v => exact ⟨y, _, .paidReturn pause fits first⟩
  · obtain ⟨y, result, last⟩ := stop x valid
    cases result with
    | next => exact ⟨y, _, .pause body fits last⟩
    | ret tag v => exact ⟨y, _, .pauseReturn body fits last⟩
termination_by x.heap.credit
decreasing_by exact decreases

/-- A successful compilation discharges the place obligations. No
well-formedness of the *contents* of memory is needed for totality. -/
theorem Cmd.runs (c : Cmd m tail) {σ : Subst m n} {ρ : Places n} {free : List Reg} {code : Code}
    (make : c.compile σ ρ free = some code) (x : Store n) (valid : x.heap.Within) :
    ∃ y exit, Run σ.meaning c x y exit := by
  induction c generalizing n free code with
  | skip => exact ⟨x, _, .skip _ _⟩
  | leave => exact ⟨x, _, .leave _ _⟩
  | ret e =>
    cases result : (e.meaning σ.meaning).read x with
    | none => exact ⟨x, _, .retFault result⟩
    | some v => exact ⟨x, _, .ret result⟩
  | set i e =>
    cases free with
    | nil => simp [compile] at make
    | cons d rest =>
      simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨place, target, _⟩ := make
      have destination : (σ.meaning i).place = some place := by
        rw [Subst.meaning, Expr.place_eq]; exact target
      cases result : (e.meaning σ.meaning).read x with
      | none => exact ⟨x, _, .setFault result⟩
      | some v => exact ⟨x.set place v, _, .set destination result⟩
  | put a i v =>
    cases result : writing x a ((i.meaning σ.meaning).read x) ((v.meaning σ.meaning).read x) with
    | none => exact ⟨x, _, .putFault result⟩
    | some h => exact ⟨_, _, .put result⟩
  | letCell e body ih =>
    cases free with
    | nil => simp [compile] at make
    | cons d rest =>
      simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨_, _, _, generated, _⟩ := make
      cases result : (e.meaning σ.meaning).read x with
      | none => exact ⟨x, _, .letFault body result⟩
      | some v =>
        obtain ⟨y, exit, inner⟩ := ih generated (x.push v) valid
        rw [σ.under_meaning] at inner
        exact ⟨_, exit, .letCell result inner⟩
  | seq a b ia ib =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨_, first, _, next, _⟩ := make
    obtain ⟨y, out, left⟩ := ia first x valid
    cases out with
    | next =>
      obtain ⟨z, signal, right⟩ := ib next y (left.keeps valid).valid
      exact ⟨z, signal, .seq left right⟩
    | ret tag v => exact ⟨_, _, .stopped b left⟩
  | branch e yes no ia ib =>
    cases free with
    | nil => simp [compile] at make
    | cons d rest =>
      simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨_, _, _, left, _, right, _⟩ := make
      cases result : (e.meaning σ.meaning).read x with
      | none => exact ⟨x, _, .testFault yes no result⟩
      | some v =>
        have arm : ∃ y out, Run σ.meaning (if v = 0 then no else yes) x y out := by
          split
          · exact ib right x valid
          · exact ia left x valid
        obtain ⟨y, signal, path⟩ := arm
        exact ⟨y, signal, .branch result path⟩
  | paid d body handler ib ip =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨_, bodyCode, _, pauseCode, _⟩ := make
    exact entries _ _ _ _ (ib bodyCode) (ip pauseCode) x valid
  | apply body args ih =>
    rw [compile] at make
    obtain ⟨y, out, inner⟩ := ih make x valid
    rw [σ.apply_meaning] at inner
    exact ⟨y, out, .apply inner⟩

/-- The state projection a source observer can inspect. -/
def snapshot (ρ : Places n) (s : State) : Store n :=
  ⟨fun i => s.registers (ρ i), ⟨s.regions, s.memory, s.budget, s.spent⟩⟩

theorem Realizes.snapshot_eq {ρ : Places n} {s : State} (h : Realizes ρ x s) :
    snapshot ρ s = x := by
  have vars : (fun i => s.registers (ρ i)) = x.locals := funext h.vars
  rw [snapshot, vars, h.regions, h.bytes, h.budget, h.receipt]

theorem Realizes.within {ρ : Places n} {s : State} (h : Realizes ρ x s) : x.heap.Within := by
  rw [Heap.Within, ← h.budget, ← h.receipt]
  exact h.valid

private theorem finish_injective {a b : Signal false} {s t : State}
    (same : a.finish (.ofStmt .skip) s = b.finish (.ofStmt .skip) t) :
    a = b ∧ s = t := by
  cases a <;> cases b <;> simp [Signal.finish, Block.ofStmt, execute_skip] at same ⊢
  · exact same
  · exact ⟨⟨same.1, same.2.1⟩, same.2.2⟩

/-- Two-sided correctness at any entry that does not inherit a loop exit.
The source observation contains the entire memory and receipt, both for
ordinary completion and for a premature return. -/
theorem Cmd.execution_iff {c : Cmd m false} {σ : Subst m n} {ρ : Places n}
    {free : List Reg} {code : Code} {s : State} {signal : Signal false}
    (l : Layout ρ free) (h : Realizes ρ x s)
    (make : c.compile σ ρ free = some code) :
    Run σ.meaning c x y signal ↔
      ∃ t, snapshot ρ t = y ∧ Code.run code s = signal.finish (.ofStmt .skip) t := by
  constructor
  · intro execution
    obtain ⟨t, ready, result⟩ := execution.compositional rfl l h make (.ofStmt .skip)
    exact ⟨t, ready.snapshot_eq, result⟩
  · rintro ⟨t, rfl, result⟩
    obtain ⟨actual, exit, execution⟩ := c.runs make x h.within
    obtain ⟨u, ready, step⟩ := execution.compositional rfl l h make (.ofStmt .skip)
    have same := finish_injective (step.symm.trans result)
    obtain ⟨rfl, rfl⟩ := same
    rw [ready.snapshot_eq]
    exact execution

theorem Cmd.protected_byte {c : Cmd m false} {σ : Subst m n} {ρ : Places n}
    {free : List Reg} {code : Code} {s : State} (l : Layout ρ free) (h : Realizes ρ x s)
    (make : c.compile σ ρ free = some code) (addr : ℕ) (safe : x.heap.Protected addr) :
    (Code.run code s).after.memory addr = s.memory addr := by
  obtain ⟨last, signal, execution⟩ := c.runs make x h.within
  obtain ⟨t, ready, step⟩ := execution.compositional rfl l h make (.ofStmt .skip)
  have same : t.memory addr = s.memory addr := by
    rw [ready.bytes, h.bytes]
    exact (execution.keeps h.within).protectedBytes addr safe
  rw [show Code.run code s = signal.finish (.ofStmt .skip) t from step]
  cases signal <;> exact same

end Mettapedia.Machines.TIsa.RegionWords
