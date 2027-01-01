module

public import Mettapedia.Machines.RegisterCode.TailRegion

/-!
# Delivering a producer directly into its binding

The binder must write the computed value into a single new slot.
Testing an older variable or destructuring the value is different.
We check the footprint of the pattern and its result on an empty
frame. The frame and locality laws extend that check to every frame.

The producer runs once with its result register at the new slot. Its
temporaries are dead when the body starts, so allocation for the body
can restart at the local limit. The body may read the new slot any
number of times. There is no substitution of its producer into uses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.TailRegion

variable {V L O P H : Type} {S : Sem V L O P H}

structure Writer (S : Sem V L O P H) (p : P) (dst : Nat) : Prop where
  reads : S.patReads p = []
  writes : S.patSlots p = [dst]
  blank : ∀ v, ∃ t, S.bindLet p v (fun _ => none) = some t ∧ t dst = some v

theorem Writer.set {p : P} {dst : Nat} (w : Writer S p dst) (v : V) (r : Regs V) :
    S.bindLet p v r = some (Function.update r dst (some v)) := by
  obtain ⟨t,run,hit⟩ := w.blank v
  have pair := S.bindLet_local (p := p) (v := v) (R₁ := r) (R₂ := fun _ => none)
    (by simp [w.reads])
  rw [run] at pair
  cases actual : S.bindLet p v r with
  | none => rw [actual] at pair; cases pair
  | some last =>
    rw [actual] at pair
    cases pair with
    | some same =>
      congr 1
      funext i
      by_cases this : i = dst
      · subst i
        rw [same _ (by simp [w.writes]),hit,Function.update_self]
      · rw [S.bindLet_frame actual i (by simp [w.writes,this]),Function.update_of_ne this]

def leaf : Operand L → Node L O P H
  | .lit l => .lit l
  | .reg i => .slot i

theorem leaf_eval (S : Sem V L O P H) (ans : H → List V → Option V)
    (r : Regs V) (x : Operand L) :
    eval S ans r (leaf x) = (read S r x).map (fun v => (v,r)) := by
  cases x <;> rfl

theorem leaves_eval (S : Sem V L O P H) (ans : H → List V → Option V)
    (r : Regs V) (xs : List (Operand L)) :
    evalList S ans r (xs.map leaf) = (readAll S r xs).map (fun vs => (vs,r)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,evalList,leaf_eval,readAll]
    cases read S r x with
    | none => rfl
    | some v => simp only [Option.map_some,Option.bind_some,ih]; cases readAll S r xs <;> rfl

/-- Selection can be local to a single binding, then repeated at
the next binding or stopped in favor of regular register lowering. -/
inductive Builds (S : Sem V L O P H) (fuse : O → Nat → Bool) (m : Nat) :
    Finset Nat → Node L O P H → Body L O P H → Prop
  | regular {Γ e} (sc : Scoped S.toPatterns m Γ e) :
      Builds S fuse m Γ e (compile fuse e true 0 m).1
  | fork {Γ o y n cy cn} {args : List (Operand L)}
      (available : operandRegs args ⊆ Γ)
      (yes : Builds S fuse m Γ y cy) (no : Builds S fuse m Γ n cn) :
      Builds S fuse m Γ (.ite (.op o (args.map leaf)) y n) [.iteOp o args cy cn]
  | into {Γ p dst key body rest} (w : Writer S p dst)
      (below : ∀ i ∈ Γ, i < dst) (room : dst < m)
      (sc : Scoped S.toPatterns dst Γ key)
      (next : Builds S fuse m (Γ ∪ {dst}) body rest) :
      Builds S fuse m Γ (.bind key p body)
        ((compile fuse key false dst (dst+1)).1 ++ rest)

variable {fuse : O → Nat → Bool} {m : Nat} {Γ : Finset Nat}
  {e : Node L O P H} {code : Body L O P H}

theorem Builds.correct (emission : Builds S fuse m Γ e code)
    (ans : H → List V → Option V) (fits : ∀ i ∈ Γ, i < m)
    {r t : Regs V} (same : ∀ i ∈ Γ, r i = t i) :
    Answers (eval S ans t e) (exec S ans code r) := by
  induction emission generalizing r t with
  | regular sc => exact lower_answers _ _ _ sc fits same le_rfl
  | @fork Γ o y n cy cn args available _ _ yes no =>
    rw [eval,eval,leaves_eval,exec_singleton,step,readAll_congr S (fun i h => same i (available h))]
    cases readAll S t args with
    | none => exact .decline
    | some vs =>
      simp only [Option.map_some,Option.bind_some]
      cases S.op o vs with
      | none => exact .decline
      | some v =>
        simp only [Option.map_some,Option.bind_some]
        cases S.truth v with
        | none => exact .decline
        | some b =>
          cases b
          · exact no fits same
          · exact yes fits same
  | @into Γ p dst key body rest w below room sc _ ih =>
    rw [eval,exec_append]
    have val := lower_lands S ans fuse sc below same (le_refl dst) (Nat.lt_succ_self dst)
    generalize eval S ans t key = out at val ⊢
    generalize exec S ans (compile fuse key false dst (dst+1)).1 r = run at val ⊢
    cases val with
    | decline => exact .decline
    | @fell v t' r' set _ _ agree =>
      simp only [Option.bind_some,w.set,andThen]
      apply ih (by simpa using And.intro room fits)
      intro i hi
      rcases Finset.mem_union.mp hi with old | new
      · rw [Function.update_of_ne (below i old).ne]
        exact agree i (below i old) (same i old)
      · rw [Finset.mem_singleton.mp new,Function.update_self,set]

/-- Only the syntactic derivation is supplied. Correctness is a
consequence of the construction and the register lowering theorem. -/
structure Layout (S : Sem V L O P H) where
  fuse : O → Nat → Bool
  emit : Entered V L O P H → Body L O P H
  built : ∀ h vs e, S.enter h vs = some e →
    Builds S fuse e.locals e.bound e.body (emit e)

def ordinary (S : Sem V L O P H) (fuse : O → Nat → Bool) (scopeOK : EntersScoped S) :
    Layout S where
  fuse := fuse
  emit e := (compile fuse e.body true 0 e.locals).1
  built h vs e he := .regular (scopeOK h vs e he).2

end Mettapedia.Machines.RegisterCode.TailRegion
