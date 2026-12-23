module

public import Mettapedia.Machines.MachineRefinement

/-!
# Weak-head reduction with delayed arguments

A Krivine machine over a head view of a language. The environment
may close only some of the free variables. Application and lookup
steps preserve readback. Entering a binder with an argument or a
local definition performs one ordinary source contraction.

The machine itself uses only the head view. The substitution operations
are for the source semantics and readback. They impose no allocation
strategy on a machine that represents environments by shared tails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed

/-- Only the outer constructor and the operands needed for control.
A language may retain annotations and binder domains in its terms. -/
inductive View (α : Type) where
  | var (i : Nat)
  | app (fn arg : α)
  | lam (body : α)
  | letE (value body : α)
  | other

/-- Environment slots are ordered from the newest binder outwards. -/
inductive Closure (α : Type) where
  | save (term : α) (env : List (Closure α))

structure State (α : Type) where
  focus : Closure α
  stack : List (Closure α)

variable {α : Type}

def load (t : α) : State α := ⟨.save t [],[]⟩

def step (view : α → View α) : State α → Option (State α)
  | ⟨.save e ρ, stack⟩ =>
    match view e with
    | .app f x => some ⟨.save f ρ, .save x ρ :: stack⟩
    | .var i => ρ[i]?.map (⟨·,stack⟩)
    | .lam b => match stack with
      | [] => none
      | a :: more => some ⟨.save b (a :: ρ),more⟩
    | .letE x b => some ⟨.save b (.save x ρ :: ρ),stack⟩
    | .other => none

def core (view : α → View α) : MachineCore α where
  State := State α
  load := load
  step := step view

/-- Laws of the head view and substitution. `fill` places arguments
under a given number of still-bound variables. `openBody` substitutes
just the newest variable. -/
structure Language (α : Type) [SizeOf α] where
  view : α → View α
  apply : α → α → α
  openBody : α → α → α
  fill : List α → Nat → α → α
  app_view (f a) : view (apply f a) = .app f a
  app_size {t f a} : view t = .app f a → sizeOf f < sizeOf t
  empty (t) : fill [] 0 t = t
  extend (a ρ b) : fill (a :: ρ) 0 b = openBody (fill ρ 1 b) a
  hit {t i ρ a} : view t = .var i → ρ[i]? = some a → fill ρ 0 t = a
  miss {t i ρ} : view t = .var i → ρ[i]? = none → view (fill ρ 0 t) = .var (i - ρ.length)
  application {t f x} (ρ) : view t = .app f x → fill ρ 0 t = apply (fill ρ 0 f) (fill ρ 0 x)
  abstraction {t b} (ρ) : view t = .lam b → view (fill ρ 0 t) = .lam (fill ρ 1 b)
  definition {t v b} (ρ) : view t = .letE v b →
    view (fill ρ 0 t) = .letE (fill ρ 0 v) (fill ρ 1 b)
  inert {t} (ρ) : view t = .other → view (fill ρ 0 t) = .other

namespace Language

variable [SizeOf α] (L : Language α)

/-- The reference strategy traverses the head spine of the original
expression and performs one explicit substitution. -/
def next (e : α) : Option α :=
  match _h : L.view e with
  | .app f a =>
    match L.view f with
    | .lam b => some (L.openBody b a)
    | _ => (next f).map (fun g => L.apply g a)
  | .letE x b => some (L.openBody b x)
  | _ => none
termination_by sizeOf e
decreasing_by exact L.app_size _h

def spine (e : α) (xs : List α) := xs.foldl L.apply e

mutual
  def read : Closure α → α
    | .save t ρ => L.fill (values ρ) 0 t

  def values : List (Closure α) → List α
    | [] => []
    | c :: cs => read c :: values cs
end

def readback (s : State α) := L.spine (L.read s.focus) (L.values s.stack)

theorem read_load (e : α) : L.readback (load e) = e := by
  simp [readback,load,read,values,spine,L.empty]

theorem get_value (xs : List (Closure α)) (i : Nat) :
    (L.values xs)[i]? = xs[i]?.map L.read := by
  induction xs generalizing i with
  | nil => simp [values]
  | cons x xs ih => cases i <;> simp [values,ih]

theorem next_spine {e v : α} (progress : L.next e = some v) (args : List α) :
    L.next (L.spine e args) = some (L.spine v args) := by
  induction args generalizing e v with
  | nil => exact progress
  | cons x xs ih =>
    apply ih (e := L.apply e x) (v := L.apply v x)
    rw [next,L.app_view]
    cases shape : L.view e with
    | lam =>
      rw [next,shape] at progress
      contradiction
    | _ => simp [progress,shape]

theorem stuck_spine {e : α} (normal : L.next e = none)
    (neutral : ∀ b, L.view e ≠ .lam b) (args : List α) :
    L.next (L.spine e args) = none := by
  induction args generalizing e with
  | nil => exact normal
  | cons x xs ih =>
    apply ih (e := L.apply e x)
    · rw [next,L.app_view]
      cases shape : L.view e with
      | lam b => exact (neutral b shape).elim
      | _ => simp [normal,shape]
    · simp [L.app_view]

/-- A silent step consumes a strict subclosure. Consequently the
machine cannot loop on administration alone, including open lookups. -/
inductive Transition (s : State α) : Option (State α) → Prop
  | final : L.next (L.readback s) = none → Transition s none
  | silent {t : State α} : sizeOf t.focus < sizeOf s.focus →
      L.readback s = L.readback t → Transition s (some t)
  | contracts {t : State α} : L.next (L.readback s) = some (L.readback t) →
      Transition s (some t)

theorem transition (s : State α) : L.Transition s (step L.view s) := by
  obtain ⟨⟨e,ρ⟩,stack⟩ := s
  rw [step]
  cases h : L.view e with
  | var i =>
    change L.Transition _ (ρ[i]?.map (fun c => ⟨c,stack⟩))
    cases hit : ρ[i]? with
    | none =>
      apply Transition.final
      have empty := L.miss (ρ := L.values ρ) h (by simp [get_value,hit])
      change L.next (L.spine (L.fill (L.values ρ) 0 e) (L.values stack)) = none
      exact L.stuck_spine (by rw [next,empty]) (by simp [empty]) _
    | some c =>
      apply Transition.silent
      · obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hit
        have small := List.sizeOf_lt_of_mem (List.getElem_mem bound)
        change sizeOf ρ[i] < sizeOf (Closure.save e ρ)
        rw [Closure.save.sizeOf_spec]
        omega
      · have result := L.hit (ρ := L.values ρ) (a := L.read c) h (by simp [get_value,hit])
        change L.spine (L.fill (L.values ρ) 0 e) _ = L.spine (L.read c) _
        rw [result]
  | app f a =>
    apply Transition.silent
    · have lt := L.app_size h
      simp only [Closure.save.sizeOf_spec]
      omega
    · simp [readback,read,values,L.application _ h,spine]
  | lam b =>
    cases stack with
    | nil =>
      apply Transition.final
      change L.next (L.fill (L.values ρ) 0 e) = none
      rw [next,L.abstraction _ h]
    | cons x xs =>
      apply Transition.contracts
      change L.next (L.spine (L.apply (L.fill (L.values ρ) 0 e) (L.read x)) (L.values xs)) =
        some (L.spine (L.fill (L.read x :: L.values ρ) 0 b) (L.values xs))
      apply L.next_spine
      rw [next,L.app_view]
      simp only [L.abstraction _ h,L.extend]
  | letE x b =>
    apply Transition.contracts
    change L.next (L.spine (L.fill (L.values ρ) 0 e) (L.values stack)) =
      some (L.spine (L.fill (L.fill (L.values ρ) 0 x :: L.values ρ) 0 b) (L.values stack))
    apply L.next_spine
    rw [next,L.definition _ h,L.extend]
  | other =>
    apply Transition.final
    change L.next (L.spine (L.fill (L.values ρ) 0 e) (L.values stack)) = none
    exact L.stuck_spine (by rw [next,L.inert _ h]) (by simp [L.inert _ h]) _

/-- Run enough machine steps to expose exactly one source operation
or the final answer. -/
theorem expose (s : State α) :
    ∃ t : State α, (core L.view).Steps s t ∧
      L.readback t = L.readback s ∧
      L.next (L.readback s) = (step L.view t).map L.readback := by
  have act := L.transition s
  cases h : step L.view s with
  | none =>
    rw [h] at act
    cases act with
    | final done => exact ⟨s,.refl,rfl,by rw [h,done]; rfl⟩
  | some t =>
    rw [h] at act
    cases act with
    | contracts advance => exact ⟨s,.refl,rfl,by rw [h,advance]; rfl⟩
    | silent smaller same =>
      obtain ⟨u,path,read,advance⟩ := expose t
      exact ⟨u,.head h path,read.trans same.symm,by rw [same,advance]⟩
termination_by sizeOf s.focus

/-- The caller chooses an observation only when the machine has
stopped. Until then the term is represented by closures alone. -/
def machine : AnswerMachineCore α α where
  toMachineCore := core L.view
  answer s := match step L.view s with
    | none => some (L.readback s)
    | some _ => none
  answer_final := by
    intro s a h
    change step L.view s = none
    split at h
    · assumption
    · contradiction

abbrev Reduces (x y : α) : Prop :=
  Relation.ReflTransGen (fun t u => L.next t = some u) x y

theorem simulate {s t : State α} (h : (core L.view).Steps s t) :
    L.Reduces (L.readback s) (L.readback t) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ move ih =>
    have act := L.transition a
    change step L.view a = some b at move
    rw [move] at act
    cases act with
    | contracts advance => exact ih.tail advance
    | silent _ eq => rwa [← eq]

theorem realize {s : State α} {y : α} (h : L.Reduces (L.readback s) y) :
    ∃ t, (core L.view).Steps s t ∧ L.readback t = y := by
  induction h with
  | refl => exact ⟨_,.refl,rfl⟩
  | @tail a b _ h ih =>
    obtain ⟨u,path,rfl⟩ := ih
    obtain ⟨v,walk,_,advance⟩ := L.expose u
    rw [show L.next _ = some b from h] at advance
    cases endStep : step L.view v with
    | none => simp [endStep] at advance
    | some t =>
      rw [endStep,Option.map_some] at advance
      exact ⟨t,(path.trans walk).tail endStep, (Option.some.inj advance).symm⟩

theorem final_iff (s : State α) (y : α) :
    L.machine.answer s = some y ↔ step L.view s = none ∧ L.readback s = y := by
  cases h : step L.view s <;> simp [machine,h]

/-- Every weak-head reduction that reaches a normal head gives the
machine's answer and conversely. No assumption of normalization. -/
theorem adequacy (x y : α) :
    L.machine.Produces x y ↔ L.Reduces x y ∧ L.next y = none := by
  constructor
  · rintro ⟨t,path,done⟩
    obtain ⟨stopped,rfl⟩ := (L.final_iff t y).mp done
    have act := L.transition t
    rw [stopped] at act
    cases act with
    | final ok =>
      have run := L.simulate (s := load x) (t := t) path
      rw [L.read_load] at run
      exact ⟨run,ok⟩
  · rintro ⟨path,normal⟩
    rw [← L.read_load x] at path
    obtain ⟨s,steps,read⟩ := L.realize path
    obtain ⟨t,more,same,last⟩ := L.expose s
    rw [read,normal] at last
    refine ⟨t,steps.trans more,(L.final_iff t y).mpr ⟨?_,same.trans read⟩⟩
    cases h : step L.view t with
    | none => rfl
    | some => simp [h] at last

end Language

/-- `none` denotes exhausted fuel, including when a further lookup
would expose a final answer. -/
def run (view : α → View α) : Nat → State α → Option (State α)
  | 0, _ => none
  | n+1, s => match step view s with
    | some t => run view n t
    | none => some s

variable {view : α → View α} {n : Nat} {s t : State α}

theorem run_path (result : run view n s = some t) :
    (core view).Steps s t ∧ step view t = none := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [run] at result
    split at result
    · rename_i u h
      have more := ih result
      exact ⟨.head h more.1,more.2⟩
    · cases result
      exact ⟨.refl,by assumption⟩

theorem run_complete (path : (core view).Steps s t) (done : step view t = none) :
    ∃ n, run view n s = some t := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1,by rw [run,done]⟩
  | @head u v h _ ih =>
    obtain ⟨n,ok⟩ := ih
    change step view u = some v at h
    exact ⟨n+1,by rw [run,h]; exact ok⟩

theorem run_mono (result : run view n s = some t) {m : Nat} (le : n ≤ m) :
    run view m s = some t := by
  induction n generalizing s m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [run] at result ⊢
      split at result
      · exact ih result (Nat.le_of_succ_le_succ le)
      · exact result

theorem run_iff [SizeOf α] (L : Language α) (x y : α) :
    (∃ n t, run L.view n (load x) = some t ∧ L.readback t = y) ↔
      L.Reduces x y ∧ L.next y = none := by
  rw [← L.adequacy]
  constructor
  · rintro ⟨_,t,result,read⟩
    have path := run_path result
    exact ⟨t,path.1,(L.final_iff t y).mpr ⟨path.2,read⟩⟩
  · rintro ⟨t,path,answer⟩
    obtain ⟨done,read⟩ := (L.final_iff t y).mp answer
    obtain ⟨n,result⟩ := run_complete (s := load x) path done
    exact ⟨n,t,result,read⟩

/-- Exactly `n` transitions. This exposes intermediate residual
states, unlike `run`, which returns only on reaching a normal head. -/
def advance (view : α → View α) : Nat → State α → Option (State α)
  | 0, s => some s
  | n+1, s => (step view s).bind (advance view n)

theorem advance_add {u : State α} {m : Nat}
    (first : advance view m s = some u) (last : advance view n u = some t) :
    advance view (m + n) s = some t := by
  induction m generalizing s with
  | zero => cases first; simpa using last
  | succ m ih =>
    rw [advance] at first
    rw [Nat.succ_add,advance]
    cases h : step view s <;> simp [h] at first ⊢
    exact ih first

theorem advance_path (done : advance view n s = some t) : (core view).Steps s t := by
  induction n generalizing s with
  | zero => cases done; exact .refl
  | succ n ih =>
    rw [advance] at done
    cases h : step view s with
    | none => simp [h] at done
    | some u =>
      rw [h,Option.bind_some] at done
      exact .head h (ih done)

/-- An argument saved outside any surrounding closure. -/
def pack (e : α) := Closure.save e []

/-- A telescope remembers the body reached after entering its
binders. The language controls what information the binder stores. -/
inductive Opens (view : α → View α) : Nat → α → α → Prop
  | body (b : α) : Opens view 0 b b
  | binder {a b inner : α} {n : Nat} :
      view a = .lam inner → Opens view n inner b → Opens view (n+1) a b

def residual (b : α) (as : List α) : State α :=
  ⟨.save b (as.reverse.map pack),[]⟩

namespace Language

variable [SizeOf α] (L : Language α)

theorem gather (f : α) (args : List α) (stack : List (Closure α)) :
    advance L.view args.length ⟨pack (L.spine f args),stack⟩ =
      some ⟨pack f,args.map pack ++ stack⟩ := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih =>
    rw [List.length_cons]
    have before := ih (L.apply f a)
    have final : advance L.view 1 ⟨pack (L.apply f a),args.map pack ++ stack⟩ =
        some ⟨pack f,(a::args).map pack ++ stack⟩ := by
      rw [advance,pack,step,L.app_view]
      rfl
    exact advance_add before final

theorem enter {f b : α} (as : List α) (opens : Opens L.view as.length f b)
    (env stack : List (Closure α)) :
    advance L.view as.length ⟨.save f env,as.map pack ++ stack⟩ =
      some ⟨.save b (as.reverse.map pack ++ env),stack⟩ := by
  induction as generalizing f env with
  | nil => cases opens; rfl
  | cons a as ih =>
    cases opens with
    | binder h rest =>
      rw [List.length_cons,advance,step,h]
      have more := ih rest (pack a :: env)
      simp only [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
        List.singleton_append]
      exact more

/-- Two steps per argument (save, then bind). This count reaches the
body, whether or not its head needs more work. -/
theorem telescope {f b : α} (as : List α) (opens : Opens L.view as.length f b) :
    advance L.view (as.length + as.length) (load (L.spine f as)) =
      some (residual b as) := by
  have result := advance_add (L.gather f as []) (L.enter as opens [] [])
  simpa only [List.append_nil,load,pack,residual] using result

theorem values_pack (as : List α) : L.values (as.map pack) = as := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.map_cons,values,ih,pack,read,values,L.empty]

theorem residual_read (b : α) (as : List α) :
    L.readback (residual b as) = L.fill as.reverse 0 b := by
  simp only [readback,residual,read,values,values_pack,spine,List.foldl_nil]

end Language

end Mettapedia.Machines.Delayed
