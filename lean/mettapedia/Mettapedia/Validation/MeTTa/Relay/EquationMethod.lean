module

public import Mettapedia.Languages.MeTTa.Relay.EquationObservation
meta import Mettapedia.Languages.MeTTa.Relay.EquationMethod

/-!
# Translation validation for specialized equation methods

Check the proposed register code at its own temporary numbering.
Readback records the expression *currently* denoted by each slot;
overwriting a slot changes later reads, not earlier operands.
The receiver fixes the source program and its natural input parameter.
No claim about machine code or an arbitrary program's termination is
needed for validating a register plan.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.EquationMethod

open Mettapedia.Languages.MeTTa.Relay
open IntegerMethod Mettapedia.Languages.MeTTa.Relay.EquationMethod
open Mettapedia.Machines.RegisterCode Mettapedia.Machines.RegisterCode.Refinement

abbrev Arg := Operand ℤ
abbrev Ins := Instr ℤ Op Empty Label
abbrev Calls := Label → List Value → Option Value

structure Write where
  dst : ℕ
  op : Op
  left : Arg
  right : Arg

inductive Exit where
  | result (a : Arg)
  | again (args : List Arg)

structure Block where
  writes : List Write
  leave : Exit

def get (ρ : Regs Expr) : Arg → Option Expr
  | .lit n => some (.lit n)
  | .reg i => ρ i

def after (ρ : Regs Expr) (w : Write) : Regs Expr :=
  Function.update ρ w.dst (do
    return .op w.op [← get ρ w.left, ← get ρ w.right])

def decode (ρ : Regs Expr) : List Write → Exit → Option Expr
  | [], .result a => get ρ a
  | [], .again args => (args.mapM (get ρ)).map (.call .scan)
  | w::ws, e =>
    -- Even an overwritten write is executed. Do not excuse a read of
    -- an uninitialized slot by dropping its result during readback.
    let next := after ρ w
    if (next w.dst).isSome then decode next ws e else none

def instructions : List Write → Exit → List Ins
  | [], .result a => [.ret a]
  | [], .again args => [.tailCall .scan args]
  | w::ws, e => .op w.dst w.op [w.left,w.right] :: instructions ws e

variable (l : Lookup Label) (call : Calls) (input : Regs Value)

/-- Semantic invariant only for successful reads. A checked word
operation that cannot be realized will decline the whole region. -/
def Aligned (ρ : Regs Expr) (r : Regs Value) : Prop :=
  ∀ i t v, ρ i = some t → r i = some v →
    eval (semantics l) call input t = some (v,input)

variable {l call input} {ρ : Regs Expr} {r : Regs Value}
abbrev fast (l : Lookup Label) := engine (portion l (fun _ => true))

theorem Aligned.operand (ok : Aligned l call input ρ r) {a : Arg} {t v}
    (syntaxOk : get ρ a = some t) (readOk : read (fast l) r a = some v) :
    eval (semantics l) call input t = some (v,input) := by
  cases a with
  | reg i => exact ok i _ _ syntaxOk readOk
  | lit n =>
    simp [get] at syntaxOk
    change some (Value.num n) = some v at readOk
    cases syntaxOk
    cases readOk
    rfl

theorem Aligned.operands (ok : Aligned l call input ρ r) {args : List Arg} {ts vs}
    (syntaxOk : args.mapM (get ρ) = some ts) (readOk : readAll (fast l) r args = some vs) :
    evalList (semantics l) call input ts = some (vs,input) := by
  induction args generalizing ts vs with
  | nil => simp [readAll] at syntaxOk readOk; subst ts vs; rfl
  | cons a rest ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at syntaxOk
    simp [readAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at readOk
    obtain ⟨t,xt,tail,xs,rfl⟩ := syntaxOk
    obtain ⟨v,xv,values,ys,rfl⟩ := readOk
    simp [evalList, ok.operand xt xv, ih xs ys]

theorem Aligned.write (ok : Aligned l call input ρ r) {w : Write} {vs value}
    (reads : readAll (fast l) r [w.left,w.right] = some vs)
    (computed : checkedOp w.op vs = some value) :
    Aligned l call input (after ρ w) (Function.update r w.dst (some value)) := by
  intro i t v desc val
  by_cases target : i = w.dst
  · subst i
    simp [after,Option.bind_eq_some_iff] at desc
    obtain ⟨x,hx,y,hy,rfl⟩ := desc
    rw [Function.update_self, Option.some.injEq] at val
    subst v
    have args := ok.operands (args := [w.left,w.right]) (ts := [x,y])
      (by simp [List.mapM_cons,hx,hy]) reads
    have op : (semantics l).op w.op vs = some value := scalar _ _ value computed
    simp [eval,args,op]
  · rw [after, Function.update_of_ne target] at desc
    rw [Function.update_of_ne target] at val
    exact ok _ _ _ desc val

variable {fastCall : Calls}

theorem block_sound (ok : Aligned l call input ρ r)
    (calls : ∀ h args, Extends (fastCall h args) (call h args))
    {ws e t v} (readback : decode ρ ws e = some t)
    (ran : answer (exec (fast l) fastCall (instructions ws e) r) = some v) :
    eval (semantics l) call input t = some (v,input) := by
  induction ws generalizing ρ r with
  | nil =>
    cases e with
    | result a =>
      rw [instructions,exec_singleton,step] at ran
      cases h : read (fast l) r a with
      | none => simp [h,answer] at ran
      | some x =>
        simp [h,answer] at ran
        subst x
        exact ok.operand (a := a) readback h
    | again args =>
      simp only [decode, Option.map_eq_some_iff] at readback
      obtain ⟨ts,desc,rfl⟩ := readback
      rw [instructions,exec_singleton,step] at ran
      cases h : readAll (fast l) r args with
      | none => simp [h,answer] at ran
      | some vs =>
        cases result : fastCall .scan vs with
        | none => simp [h,result,answer] at ran
        | some x =>
          simp [h,result,answer] at ran
          subst x
          simp [eval,ok.operands desc h,calls _ _ v result]
  | cons w rest ih =>
    rw [instructions,exec,step] at ran
    cases h : readAll (fast l) r [w.left,w.right] with
    | none => simp [h,andThen,answer] at ran
    | some vs =>
      cases f : (fast l).op w.op vs with
      | none => simp [h,f,andThen,answer] at ran
      | some x =>
        refine ih (ok.write (w := w) h f) ?_ ?_
        · simp only [decode] at readback
          split at readback
          · exact readback
          · contradiction
        · simpa only [h,f,Option.bind_some,Option.map_some,andThen] using ran

def initial (n : ℕ) : Regs Expr := fun i =>
  if i < n then some (.slot i) else none

theorem start (l : Lookup Label) (call : Calls) (input : Regs Value) (n : ℕ) :
    Aligned l call input (initial n) input := by
  intro i t v desc val
  simp [initial] at desc
  obtain ⟨_,rfl⟩ := desc
  simp [eval,val]

/-- The scan body has two exits and a fixed loop test. Each block
may allocate or overwrite its own temporaries. -/
structure Plan where
  entry : Block
  done : Block
  more : Block

def executeBlock (l : Lookup Label) (calls : Calls) (input : Regs Value) (b : Block) :=
  answer (exec (fast l) calls (instructions b.writes b.leave) input)

def executeStep (p : Plan) (l : Lookup Label) (calls : Calls)
    (label : Label) (input : Regs Value) : Option Value :=
  match label with
  | .entry => executeBlock l calls input p.entry
  | .scan =>
    answer (exec (fast l) calls [.iteOp .le [.reg 0,.lit 0]
      (instructions p.done.writes p.done.leave)
      (instructions p.more.writes p.more.leave)] input)

def meaning (slots : ℕ) (b : Block) := decode (initial slots) b.writes b.leave

def reconstruct (p : Plan) : Label → Option Expr
  | .entry => meaning 1 p.entry
  | .scan => do
    return .ite (.op .le [.slot 0,.lit 0]) (← meaning 4 p.done) (← meaning 4 p.more)

theorem step_sound (calls : ∀ h args, Extends (fastCall h args) (call h args))
    {p : Plan} {label t v} (shape : reconstruct p label = some t)
    (ran : executeStep p l fastCall label input = some v) :
    eval (semantics l) call input t = some (v,input) := by
  cases label with
  | entry =>
    exact block_sound (start l _ input 1) calls (ws := p.entry.writes) (e := p.entry.leave) shape ran
  | scan =>
    simp [reconstruct, Option.bind_eq_some_iff] at shape
    obtain ⟨a,yes,b,no,rfl⟩ := shape
    rw [executeStep,exec_singleton,step] at ran
    cases e : input 0 with
    | none => simp [readAll,Mettapedia.Machines.RegisterCode.read,e,answer] at ran
    | some w =>
      have lit : (fast l).lit 0 = .num 0 := rfl
      cases h : (fast l).op .le [w,.num 0] with
      | none => simp [readAll,Mettapedia.Machines.RegisterCode.read,e,lit,h,answer] at ran
      | some o =>
        have cmp : (semantics l).op .le [w,.num 0] = some o := scalar _ _ _ h
        have lit' : (semantics l).lit 0 = .num 0 := rfl
        have truth : (fast l).truth = (semantics l).truth := rfl
        cases branch : (semantics l).truth o with
        | none => simp [readAll,Mettapedia.Machines.RegisterCode.read,e,lit,h,answer,truth,branch] at ran
        | some bit =>
          cases bit <;>
            simp [readAll,Mettapedia.Machines.RegisterCode.read,e,lit,h,truth,branch] at ran <;>
            simp [eval,evalList,e,lit',cmp,branch]
          · exact block_sound (start _ _ _ 4) calls (ws := p.more.writes) (e := p.more.leave) no ran
          · exact block_sound (start _ _ _ 4) calls (ws := p.done.writes) (e := p.done.leave) yes ran

/-- Only binary expressions, the loop guard and saturated scan calls
are admitted. Reject unconsumed instructions at the wire boundary. -/
def same : Expr → Expr → Bool
  | .lit a, .lit b => decide (a = b)
  | .slot i, .slot j => decide (i = j)
  | .op f [a,b], .op g [u,v] => decide (f = g) && same a u && same b v
  | .ite a b c, .ite u v w => same a u && same b v && same c w
  | .call .scan [a,b,c,d], .call .scan [u,v,w,x] =>
      same a u && same b v && same c w && same d x
  | _, _ => false
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem same_sound {t u : Expr} (yes : same t u = true) : t = u := by
  fun_induction same t u <;> grind

variable (z : EquationRecursion.Body false) (s : EquationRecursion.Body true) (x : ℕ)

def accepts (p : Plan) : Bool :=
  [Label.entry, .scan].all fun label =>
    (reconstruct p label).any fun t => same t (code z s x label)

variable {z s x}

theorem reconstructed {p : Plan} (ok : accepts z s x p = true) (label : Label) :
    reconstruct p label = some (code z s x label) := by
  have yes := List.all_eq_true.mp ok label (by cases label <;> simp)
  cases eq : reconstruct p label with
  | none => simp [eq] at yes
  | some t =>
    simp [eq] at yes
    rw [same_sound yes]

def perform (p : Plan) (l : Lookup Label) : ℕ → Calls
  | 0, _, _ => none
  | n+1, h, vs => if vs.length = arity h then
      executeStep p l (perform p l n) h (fun i => vs[i]?)
    else none

theorem refines {p : Plan} (ok : accepts z s x p = true) (n : ℕ)
    (label : Label) (vs : List Value) :
    Extends (perform p (table z s x) n label vs) (execute z s x n label vs) := by
  induction n generalizing label vs with
  | zero => intro v observed; contradiction
  | succ n ih =>
    intro v observed
    rw [perform] at observed
    split at observed
    · rename_i fits
      have step := step_sound (l := table z s x) ih (reconstructed ok label) observed
      simp only [execute, nodeAnswer, semantics, table, fits, ↓reduceIte, Option.bind_some]
      unfold execute semantics at step
      rw [step]
      rfl
    · contradiction

theorem answered {p : Plan} (ok : accepts z s x p = true)
    {n fuel : ℕ} {v : Value}
    (ran : perform p (table z s x) fuel .entry [.num n] = some v) :
    n+2 ≤ fuel ∧ v = .num (EquationRecursion.eval z s n x) := by
  have observed := refines ok fuel .entry [.num n] v ran
  apply (succeeds_iff z s x (fun _ _ _ _ => none) n fuel v).mp
  rw [dispatch_exact _ _ _ (table_scoped z s x)]
  exact observed

/-- An arithmetic decline retries the original loop at the original
arguments. No intermediate state becomes an input of the retry. -/
def runOrRetry (z : EquationRecursion.Body false) (s : EquationRecursion.Body true)
    (x : ℕ) (p : Plan) (n fuel : ℕ) :=
  match perform p (table z s x) fuel .entry [.num n] with
  | some v => some v
  | none => execute z s x fuel .entry [.num n]

theorem retry_iff {p : Plan} (ok : accepts z s x p = true)
    (n fuel : ℕ) (v : Value) :
    runOrRetry z s x p n fuel = some v ↔
      n+2 ≤ fuel ∧ v = .num (EquationRecursion.eval z s n x) := by
  have law := succeeds_iff z s x (fun _ _ _ _ => none) n fuel v
  rw [dispatch_exact _ _ _ (table_scoped z s x)] at law
  rw [← law]
  unfold runOrRetry
  cases h : perform p (table z s x) fuel .entry [.num n] with
  | none => rfl
  | some u =>
    have same := refines ok fuel .entry [.num n] u h
    change some u = some v ↔ execute z s x fuel .entry [.num n] = some v
    rw [same]

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId.Presentation
open CumulativePiSigmaId.NativePrimitiveRecursion
open CumulativePiSigmaId.NativeNaturalVectorFamilies

/-- A successful accepted plan cannot invent a numeral. The corresponding
closed induction program has its stated type and reaches that numeral by
directed computation. Nothing is concluded from an out-of-range word. -/
theorem realizes {p : Plan} (ok : accepts z s x p = true)
    {n fuel : ℕ} {v : Value}
    (ran : perform p (table z s x) fuel .entry [.num n] = some v) :
    let source := EquationRecursion.compile z s
    ParameterizedPiSigmaId.Presentation.HasType rules .nil source
      (.pi natTm EquationRecursion.arrow) ∧
    ∃ y : ℕ, v = .num y ∧
      Computes (.app (.app source (numeral n)) (numeral x)) (numeral y) :=
  ⟨EquationRecursion.well_typed z s,_,(answered ok ran).2,EquationRecursion.correct z s n x⟩

open EquationObservation

/-- Check the old plan against its own source. The new source is
independently decoded; only numerical observations are transported. -/
def reuse (z : EquationRecursion.Body false) (s : EquationRecursion.Body true)
    (u : EquationRecursion.Body false) (v : EquationRecursion.Body true)
    (x : ℕ) (p : Plan) : Bool :=
  accepts z s x p && decide (key z s = key u v)

variable {u : EquationRecursion.Body false} {v : EquationRecursion.Body true} {p : Plan}

theorem reuse_iff : reuse z s u v x p = true ↔
    accepts z s x p = true ∧
    ∀ n y, EquationRecursion.eval z s n y = EquationRecursion.eval u v n y := by
  simp only [reuse,Bool.and_eq_true,decide_eq_true_eq,key_iff]

theorem reused (ok : reuse z s u v x p = true) (n fuel : ℕ) :
    let fresh := EquationRecursion.compile u v
    let y := EquationRecursion.eval u v n x
    ParameterizedPiSigmaId.Presentation.HasType rules .nil fresh
      (.pi natTm EquationRecursion.arrow) ∧
    Computes (.app (.app fresh (numeral n)) (numeral x)) (numeral y) ∧
    runOrRetry z s x p n (fuel+n+2) = some (.num y) := by
  obtain ⟨checked,same⟩ := reuse_iff.mp ok
  exact ⟨EquationRecursion.well_typed u v,EquationRecursion.correct u v n x,
    (retry_iff checked _ _ _).mpr ⟨by omega,by rw [same]⟩⟩

namespace Controls

/-- Addition at parameter three. Registers 8 and 13 are deliberately
reused. The live operators allocate other numbers. -/
def plus : Plan where
  entry := ⟨[],.again [.reg 0,.lit 0,.lit 1,.lit 0]⟩
  done := ⟨[⟨8,.mul,.reg 2,.lit 3⟩,⟨8,.add,.reg 8,.reg 3⟩],.result (.reg 8)⟩
  more := ⟨[⟨4,.sub,.reg 0,.lit 1⟩,⟨5,.add,.reg 1,.lit 1⟩,⟨6,.mul,.reg 2,.lit 1⟩,
            ⟨13,.mul,.reg 2,.lit 0⟩,⟨13,.add,.reg 13,.reg 3⟩,⟨13,.add,.reg 13,.lit 1⟩],
           .again [.reg 4,.reg 5,.reg 6,.reg 13]⟩

open EquationRecursion (addition)

#guard accepts .argument addition 3 plus
#guard !accepts .argument addition 4 plus
#guard !accepts .argument addition 3 {plus with
  more := {plus.more with leave := .again [.reg 4,.reg 5,.reg 13,.reg 6]}}
#guard !accepts .argument addition 3 {plus with
  done := ⟨[⟨8,.mul,.reg 8,.lit 3⟩,⟨8,.add,.reg 8,.reg 3⟩],.result (.reg 8)⟩}

#guard !accepts .argument addition 3 {plus with
  done := {plus.done with writes := ⟨8,.add,.reg 8,.lit 0⟩ :: plus.done.writes}}
#guard runOrRetry .argument addition 3 plus 8 9 = none
#guard runOrRetry .argument addition 3 plus 8 10 = some (.num 11)

end Controls

end Mettapedia.Validation.MeTTa.Relay.EquationMethod
