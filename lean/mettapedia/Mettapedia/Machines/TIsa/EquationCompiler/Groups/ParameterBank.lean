module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Semantics
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.StrictUse

/-!
# Shared parameter registers

Arguments finish before the first overwrite. The transfer installs
exactly the destination prefix. The unused suffix is unobservable by
the callee. Scheduling in a larger name space allows the caller's
temporaries to feed any parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Env operands operands_some)

variable {F X : Type} {sig : Signature F} {d : Nat}

def position (sig : Signature F) (f : F) (i : Fin (sig.arity f)) : Fin (width sig) :=
  i.castLE (arity_le sig f)

def params (sig : Signature F) (f : F) (bank : Env (width sig)) : Env (sig.arity f) :=
  fun i => bank (position sig f i)

def install (sig : Signature F) (f : F) (args : Env (sig.arity f))
    (old : Env (width sig)) : Env (width sig) :=
  fun i => if live : i.val < sig.arity f then args ⟨i.val,live⟩ else old i

theorem receives (sig : Signature F) (f : F) (args : Env (sig.arity f))
    (old : Env (width sig)) : params sig f (install sig f args old) = args := by
  funext i
  simp [params,install,position]

theorem outside (sig : Signature F) (f : F) (args : Env (sig.arity f))
    (old : Env (width sig)) (i : Fin (width sig)) (past : sig.arity f ≤ i.val) :
    install sig f args old i = old i := by
  rw [install,dite_eq_right (Nat.not_lt_of_ge past)]

theorem distinct (sig : Signature F) (f : F) : Function.Injective (position sig f) :=
  fun _ _ eq => Fin.ext (congrArg (@Fin.val (width sig)) eq)

variable [DecidableEq X]

/-- The prefix is implemented by the checked parallel-move scheduler.
The state supplying the active expression names need not be the same
size as the target bank. -/
theorem scheduled_call (c : Transfer sig d) (register : Fin (width sig) → X)
    (distinctReg : Function.Injective register) (localName : Fin d → X) (s : X → Word) :
    let program := send (register ∘ position sig c.target)
      (fun i => (c.args i).rename localName)
    (program.run s).map (fun t => t ∘ register) =
      (operands c.args (s ∘ localName)).map
        (fun v => install sig c.target v (s ∘ register)) := by
  let slot := register ∘ position sig c.target
  let arg := fun i => (c.args i).rename localName
  have inj := distinctReg.comp (distinct sig c.target)
  change ((send slot arg).run s).map _ = _
  cases done : (send slot arg).run s with
  | none =>
    have bad : operands c.args (s ∘ localName) = none := by
      cases h : operands c.args (s ∘ localName) with
      | none => rfl
      | some y =>
        have ok := operands_some.mp h
        have ready : ∀ i, ∃ v, (arg i).eval s = some v := by
          intro i
          refine ⟨y i,?_⟩
          dsimp only [arg]
          rw [Expr.rename_eval,ok]
        obtain ⟨t,ran⟩ := (sends_iff inj arg s).mpr ready
        rw [done] at ran
        contradiction
    rw [bad];rfl
  | some t =>
    have value (i : Fin (sig.arity c.target)) :
        (c.args i).eval (s ∘ localName) = some (t (slot i)) := by
      rw [← Expr.rename_eval]
      exact sent inj arg s done i
    have result : operands c.args (s ∘ localName) = some (t ∘ slot) :=
      operands_some.mpr value
    rw [result,Option.map_some,Option.map_some]
    refine congrArg some (funext fun i => ?_)
    by_cases active : i.val < sig.arity c.target
    · simp only [Function.comp_apply,install,active,↓reduceDIte]
      rfl
    · rw [outside _ _ _ _ i (Nat.le_of_not_gt active)]
      change t (register i) = s (register i)
      apply inactive inj arg s done
      intro j eq
      have atSlot : i = position sig c.target j := distinctReg eq
      exact active (by rw [atSlot]; exact j.isLt)

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
