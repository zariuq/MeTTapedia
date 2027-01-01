module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Execution

/-!
# Hoisting all the allocation checks in a turn

The bound belongs to a placed turn with all its allocations present.
After a single successful comparison, the unchecked path below passes
only erased proofs of representability to append. If that first
comparison fails, the checked path remains available, since a smaller
arm may still fit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Build

variable {X : Type}

def fast : {X : Type} → (b : Build X) → (X → Word) → (h : Heap) →
    h.used + b.room < 2^61 → Output
  | _, .answer x, regs, h, _ => ⟨.answer (regs x),h⟩
  | _, .back, _, h, _ => ⟨.back,h⟩
  | _, .atom a next, regs, h, fits => next.fast (extend regs a.word) h fits
  | _, .whole w next, regs, h, fits =>
    match pack w with
    | none => ⟨.back,h⟩
    | some code => next.fast (extend regs code) h fits
  | _, .new args next, regs, h, fits =>
    let parts := fun i : Fin args.length => regs (args.get i)
    let g := append h parts (by rw [room] at fits;omega)
    next.fast (extend regs (ptr (h.used+1))) g (by
      change h.used + 2 + args.length + next.room < 2^61
      rw [room] at fits;omega)
  | _, .same x lit yes no, regs, h, fits =>
    if regs x = lit.word then yes.fast regs h (by rw [room] at fits;omega)
    else no.fast regs h (by rw [room] at fits;omega)
  | _, .openPart x _ i yes no, regs, h, fits =>
    match projectWord h (regs x) i with
    | some value => yes.fast (extend regs value) h (by rw [room] at fits;omega)
    | none => no.fast regs h (by rw [room] at fits;omega)

theorem fast_eq (b : Build X) (regs : X → Word) (h : Heap)
    {limit : Nat} (fits : limit < 2^61) (reserved : h.used + b.room ≤ limit) :
    b.fast regs h (reserved.trans_lt fits) = b.run limit regs h := by
  induction b generalizing h with
  | answer | back => rfl
  | atom a next ih => exact ih _ _ reserved
  | whole w next ih =>
    rw [fast,run]
    cases pack w with
    | none => rfl
    | some => exact ih _ _ reserved
  | new args next ih =>
    have enough : h.used + 2 + args.length + next.room ≤ limit := by rw [room] at reserved;omega
    have place : h.used + 2 + args.length ≤ limit := by omega
    rw [fast,run,make,dite_eq_left ⟨place,place.trans_lt fits⟩]
    exact ih _ (append h (fun i => regs (args.get i)) (place.trans_lt fits)) enough
  | same x lit yes no ih jh =>
    rw [fast,run]
    have both : h.used + max yes.room no.room ≤ limit := reserved
    by_cases eq : regs x = lit.word
    · rw [ite_eq_left eq,ite_eq_left eq]
      exact ih _ _ (by omega)
    · rw [ite_eq_right eq,ite_eq_right eq]
      exact jh _ _ (by omega)
  | openPart x bounded i yes no ih jh =>
    rw [fast,run]
    have both : h.used + max yes.room no.room ≤ limit := reserved
    cases projectWord h (regs x) i with
    | none => exact jh _ _ (by omega)
    | some => exact ih _ _ (by omega)

def reserve (b : Build X) (limit : Nat) (fits : limit < 2^61)
    (regs : X → Word) (h : Heap) : Output :=
  if ready : h.used + b.room ≤ limit then b.fast regs h (ready.trans_lt fits)
  else b.run limit regs h

theorem reserve_eq (b : Build X) (limit : Nat) (fits : limit < 2^61)
    (regs : X → Word) (h : Heap) :
    b.reserve limit fits regs h = b.run limit regs h := by
  unfold reserve
  split
  · exact fast_eq _ _ _ fits (by assumption)
  · rfl

end Build

end Mettapedia.Machines.TIsa.EquationCompiler.Records
