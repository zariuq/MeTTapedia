module

public import Mettapedia.Languages.Lean.Spec.OpenContexts
public import Mettapedia.Languages.Lean.Spec.SubstitutionObservations

/-!
# Allocating names for binders of arbitrary contexts

The table is extended only when no row has the requested meaning and
ordinal. Older entries keep their order and are read one position farther
out after each insertion. This is the index convention used by the
specification. Counting a name from the oldest end instead makes it
independent of insertion.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

variable {Γ : List LocalDecl} {ρ : Nat → Nat}

def cons (i : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => i
  | j+1 => ρ j

def shifted (ρ : Nat → Nat) := fun j => ρ j + 1

private theorem opened_top (i : Nat) (ρ : Nat → Nat) (d : LocalDecl) (Γ : List LocalDecl) :
    opened (cons i ρ) (d :: Γ) 0 = some (meaning ρ d) := by
  have eq : (fun j => cons i ρ (0+1+j)) = ρ := by
    funext j
    rw [Nat.zero_add, Nat.add_comm]
    rfl
  simp only [opened, List.getElem?_cons_zero, Option.map_some, eq]

private theorem opened_old (i : Nat) (ρ : Nat → Nat) (d : LocalDecl) (Γ : List LocalDecl)
    (j : Nat) :
    opened (cons i ρ) (d :: Γ) (j+1) = opened ρ Γ j := by
  have eq : (fun k => cons i ρ (j+1+1+k)) = (fun k => ρ (j+1+k)) := by
    funext k
    rw [Nat.add_right_comm (j+1)]
    rfl
  simp only [opened, List.getElem?_cons_succ, eq]

private theorem cons_id : cons 0 (shifted id) = id := by funext i; cases i <;> rfl

private theorem opened_succ (d : LocalDecl) (Γ : List LocalDecl) (j : Nat) :
    opened id (d :: Γ) (j+1) = opened (shifted id) Γ j := by
  simpa only [cons_id] using opened_old 0 (shifted id) d Γ j

private def weaken (p : Meaning) : Meaning := (p.1.lift, p.2.map Expr.lift)

private theorem weaken_inj : Function.Injective weaken := by
  rintro ⟨A, v⟩ ⟨B, w⟩ eq
  obtain ⟨a, b⟩ := Prod.mk.inj eq
  have ty : A = B := Expr.liftN_injective 1 0 a
  subst B
  cases v <;> cases w <;> try rfl
  · cases b
  · cases b
  · rw [Expr.liftN_injective 1 0 (Option.some.inj b)]

private theorem shifted_meaning (ρ : Nat → Nat) (d : LocalDecl) :
    meaning (shifted ρ) d = weaken (meaning ρ d) := by
  cases d <;> simp only [meaning, weaken, Option.map_none, Option.map_some, lift_eq, compose] <;> rfl

private theorem opened_shift (ρ : Nat → Nat) (Γ : List LocalDecl) (i : Nat) :
    opened (shifted ρ) Γ i = (opened ρ Γ i).map weaken := by
  unfold opened
  cases Γ[i]? with
  | none => rfl
  | some d => exact congrArg some (shifted_meaning (fun j => ρ (i+1+j)) d)

private theorem same_after_shift (ρ : Nat → Nat) (Γ : List LocalDecl) (i j : Nat) :
    opened (shifted ρ) Γ i = opened (shifted ρ) Γ j ↔ opened ρ Γ i = opened ρ Γ j := by
  rw [opened_shift, opened_shift]
  cases opened ρ Γ i <;> cases opened ρ Γ j <;> simp [weaken_inj.eq_iff]

private theorem copies_shift (ρ : Nat → Nat) (Γ : List LocalDecl) (i n : Nat) :
    copies (opened (shifted ρ) Γ) i n = copies (opened ρ Γ) i n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies, ih, same_after_shift]

private theorem copies_old (i : Nat) (ρ : Nat → Nat) (d : LocalDecl)
    (Γ : List LocalDecl) (j n : Nat) :
    copies (opened (cons i ρ) (d :: Γ)) (j+1) (n+1) = copies (opened ρ Γ) j n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, ih, copies.eq_2 _ j n, opened_old, opened_old]
    simp only [Nat.succ_lt_succ_iff]

def ordinal (ρ : Nat → Nat) (Γ : List LocalDecl) (d : LocalDecl) :=
  copies (opened (cons 0 ρ) (d :: Γ)) 0 (Γ.length+1)

private theorem ordinal_name (i : Nat) (ρ : Nat → Nat) (Γ : List LocalDecl) (d : LocalDecl) :
    ordinal ρ Γ d = copies (opened (cons i ρ) (d :: Γ)) 0 (Γ.length+1) := by
  have eq : opened (cons i ρ) (d :: Γ) = opened (cons 0 ρ) (d :: Γ) := by
    funext j
    cases j with
    | zero => rw [opened_top, opened_top]
    | succ j => rw [opened_old, opened_old]
  rw [eq]
  rfl

private theorem ordinal_shift (ρ : Nat → Nat) (Γ : List LocalDecl) (d : LocalDecl) :
    ordinal (shifted ρ) Γ d = ordinal ρ Γ d := by
  have eq : cons 1 (shifted ρ) = shifted (cons 0 ρ) := by funext i; cases i <;> rfl
  rw [ordinal_name 1, eq, copies_shift]
  rfl

def Registry.insert (r : Registry) (d : LocalDecl) (k : Nat) : Registry :=
  ⟨d :: r.context, cons k r.ordinal⟩

variable {r : Registry}

theorem Assigned.grow (w : Assigned r Γ ρ) (d : LocalDecl) (k : Nat) :
    Assigned (r.insert d k) Γ (shifted ρ) where
  entry i := by
    change opened id (d :: r.context) (ρ i + 1) = _
    rw [opened_succ, opened_shift, w.entry, opened_shift]
  number i lt := by
    change r.ordinal (ρ i) = _
    rw [copies_shift, w.number i lt]
  outside i hi := by
    change ρ i + 1 = (d :: r.context).length + _
    rw [w.outside i hi, List.length_cons]
    omega

theorem Assigned.use (w : Assigned r Γ ρ) (d : LocalDecl) (i : Nat)
    (found : opened id r.context i = some (meaning ρ d))
    (position : r.ordinal i = ordinal ρ Γ d) :
    Assigned r (d :: Γ) (cons i ρ) where
  entry j := by
    cases j with
    | zero => rw [opened_top]; exact found
    | succ j => rw [opened_old]; exact w.entry j
  number j lt := by
    cases j with
    | zero => exact position.trans (ordinal_name i ρ Γ d)
    | succ j =>
      rw [List.length_cons, copies_old]
      exact w.number j (Nat.lt_of_succ_lt_succ lt)
  outside j hi := by
    simp only [List.length_cons] at hi
    cases j with
    | zero => omega
    | succ j =>
      rw [cons, w.outside j (by omega), List.length_cons, Nat.succ_sub_succ_eq_sub]

theorem Assigned.allocate (w : Assigned r Γ ρ) (d : LocalDecl) :
    Assigned (r.insert (move ρ d) (ordinal ρ Γ d)) (d :: Γ) (up ρ) := by
  have eq : up ρ = cons 0 (shifted ρ) := by funext i; cases i <;> rfl
  rw [eq]
  apply (w.grow _ _).use
  · change opened id (move ρ d :: r.context) 0 = _
    rw [← cons_id, opened_top]
    cases d <;> simp only [move, meaning, compose] <;> rfl
  · exact (ordinal_shift ρ Γ d).symm

end Mettapedia.Languages.Lean.Spec.OpenTerms
