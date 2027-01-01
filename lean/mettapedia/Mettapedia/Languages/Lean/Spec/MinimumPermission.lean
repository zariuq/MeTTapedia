module

public import Mettapedia.Languages.Lean.Spec.SourcePermission
public import Mettapedia.Languages.Lean.Spec.JudgmentSupport

/-!
# Minimal information for answering access questions

A summary of an arbitrary set of mentioned names has four distinguishable
outcomes. Three are the minimum allowed mode, and the fourth is impossibility.
If only the ordinary mode will ever be asked, one bit suffices instead.

This counts distinctions between answers. It puts no bound on the time
taken by a lookup or on the memory needed to store the declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Permission

open _root_.Lean (Name DefinitionSafety)

theorem bounded (E : Env) (xs : List Name) : bound E xs ≤ 3 := by
  apply bound_iff.mpr
  intro n _
  unfold lookup
  split
  · exact Nat.le_refl _
  · next ci _ =>
    have h := (required .unsafe ci).mpr (greatest ci)
    exact Nat.le_trans h (Nat.le_of_lt (below _))

theorem equivalent {E F : Env} {xs ys : List Name} :
    bound E xs = bound F ys ↔
      ∀ s, (∀ n ∈ xs, NameAvailable E s n) ↔ (∀ n ∈ ys, NameAvailable F s n) := by
  have access (G : Env) (zs : List Name) (s : DefinitionSafety) :
      (∀ n ∈ zs, NameAvailable G s n) ↔ bound G zs ≤ rank s := by
    rw [bound_iff]
    simp only [NameAvailable, lookup_iff]
  simp only [access]
  constructor
  · intro equality
    rw [equality]
    exact fun _ => Iff.rfl
  · intro same
    have low := same .safe
    have middle := same .partial
    have high := same .unsafe
    simp only [rank] at low middle high
    have x := bounded E xs
    have y := bounded F ys
    omega

variable {α : Type}

/-- Any exact representation must distinguish these cases, even if it
is queried about just a single fixed name in changing environments. -/
theorem four_answers (encode : Env → List Name → α)
    (answer : α → DefinitionSafety → Prop)
    (correct : ∀ E xs s, answer (encode E xs) s ↔ ∀ n ∈ xs, NameAvailable E s n) :
    ∃ repr : Fin 4 → α, Function.Injective repr := by
  let t : Expr := .sort (.succ .zero)
  let value : Expr := .sort .zero
  let ordinary := Env.empty.extend (.axiomInfo `key 0 t false)
  let part := Env.empty.extend (.defnInfo `key 0 t value .partial)
  let wild := Env.empty.extend (.defnInfo `key 0 t value .unsafe)
  let rows : Fin 4 → Env := fun i =>
    if i.val = 0 then ordinary else if i.val = 1 then part else if i.val = 2 then wild else Env.empty
  have distinguish (i : Fin 4) : bound (rows i) [`key] = i.val := by
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases cases with h|h|h|h <;>
      simp only [rows, h] <;>
      simp [ordinary, part, wild, Env.extend, Env.empty, ConstInfo.name, bound, lookup,
        requirement, ConstInfo.isPartial, ConstInfo.isUnsafe]
  refine ⟨fun i => encode (rows i) [`key], ?_⟩
  intro i j same
  apply Fin.ext
  rw [← distinguish i, ← distinguish j, equivalent]
  intro s
  rw [← correct, ← correct]
  exact Iff.of_eq (congrArg (fun z => answer z s) same)

/-- An implementation handling only ordinary callers need remember
just whether there is an obstruction. -/
theorem ordinary_bit (E : Env) (xs : List Name) :
    (bound E xs == 0) = true ↔ ∀ n ∈ xs, NameAvailable E .safe n := by
  simp only [NameAvailable, ← lookup_iff, beq_iff_eq]
  exact Nat.le_zero.symm.trans bound_iff

end Mettapedia.Languages.Lean.Spec.Source.Permission
