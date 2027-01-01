module

public import Mettapedia.Machines.TIsa.RegionWordsCorrectness

/-!
# Exact scratch demand of scoped word expressions

The result register is supplied separately. A right operand may
reuse it only when the operand is an immediate. A dynamic load needs
space for a pointer during the access, and can lend that space to its
index expression until the access is reached. A store must preserve
the value throughout formation of a dynamic address.

These are tight counts for the existing left-to-right compiler. They
are independent of any physical register assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution FundedLoop

variable {m n : ℕ}

namespace Pressure

theorem built {A B : Type} {P Q : Prop} {x : Option A} {k : A → Option B}
    (one : x.isSome = true ↔ P) (next : ∀ a, (k a).isSome = true ↔ Q) :
    (x.bind k).isSome = true ↔ P ∧ Q := by
  cases x with
  | none => simp at one; simp [one]
  | some a => simp at one; simpa [one] using next a

def scratch : Expr n → ℕ
  | .const _ | .var _ | .size _ => 0
  | .shift _ x _ => scratch x
  | .pair _ x y => max (scratch x) (if y.literal.isSome then 0 else scratch y + 1)
  | .get a i => if (i.fixed a).isSome then 0 else max 1 (scratch i)

theorem expression (e : Expr n) (ρ : Places n) (d : Reg) (free : List Reg) :
    (e.compile ρ d free).isSome = true ↔ scratch e ≤ free.length := by
  induction e generalizing d free with
  | const | var | size => simp [Expr.compile,scratch]
  | shift op x k ih =>
    rw [Expr.compile,scratch]
    cases h : x.compile ρ d free <;> simpa [h] using ih d free
  | get a i ih =>
    rw [Expr.compile_get,scratch]
    cases hit : i.fixed a with
    | some => simp
    | none =>
      cases free with
      | nil => simp
      | cons ptr rest =>
        have ok := ih d (ptr::rest)
        cases h : i.compile ρ d (ptr::rest) <;> simpa [h] using ok
  | pair op x y ih jh =>
    rw [Expr.compile,scratch,max_le_iff,Option.bind_eq_bind]
    refine built (ih _ _) ?_
    intro first
    cases right : y.literal with
    | some => simp
    | none =>
      cases free with
      | nil => simp
      | cons r rs =>
        have ok := jh r rs
        cases h : y.compile ρ r rs <;> simpa [h] using ok

def storage (a : View) (index value : Expr n) :=
  max (scratch value + 1)
    (if (index.fixed a).isSome then 2 else max 3 (scratch index + 2))

theorem store (a : View) (index value : Expr n) (ρ : Places n) (free : List Reg) :
    (compilePut ρ a index value free).isSome = true ↔ storage a index value ≤ free.length := by
  rcases free with _ | ⟨d,_ | ⟨ptr,rest⟩⟩
  · simp [compilePut,storage]
  · simp [compilePut,storage]; split <;> omega
  · rw [compilePut,storage,max_le_iff,Option.bind_eq_bind]
    refine built (by simpa using expression value ρ d (ptr::rest)) ?_
    intro first
    cases hit : index.fixed a with
    | some => simp
    | none =>
      cases rest with
      | nil => simp
      | cons q more =>
        have ok := expression index ρ ptr (q::more)
        cases h : index.compile ρ ptr (q::more) <;> simpa [h] using ok

end Pressure

end Mettapedia.Machines.TIsa.RegionWords
