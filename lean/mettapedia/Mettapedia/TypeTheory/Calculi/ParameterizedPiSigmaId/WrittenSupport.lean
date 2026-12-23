module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenDomains
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking

/-!
# Variables needed to retain written domains

Passing from a written expression to raw syntax may remove uses
of its arguments. The multiplicities below count occurrences of a
particular free variable through any number of binders. They are
syntactic demands, not a count of dynamic evaluations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {H : Type} {n m : ℕ}

namespace ATm

/-- The slot is measured in the ambient context. A newly bound
variable has its own slot and cannot be mistaken for an old one. -/
def visits (written : Bool) : {n : ℕ} → ATm H n → Fin n → ℕ
  | _,.var j,i => if i = j then 1 else 0
  | _,.const _,_ | _,.head _,_ => 0
  | _,.pi a b,i | _,.sigma a b,i => visits written a i + visits written b i.succ
  | _,.lamTyped a b,i => (if written then visits written a i else 0) + visits written b i.succ
  | _,.lamBare b,i => visits written b i.succ
  | _,.id a x y,i => visits written a i + visits written x i + visits written y i
  | _,.app a b,i | _,.pair a b,i => visits written a i + visits written b i
  | _,.fst a,i | _,.snd a,i | _,.refl a,i => visits written a i

private theorem positive {a b : ℕ} : 0 < a + b ↔ 0 < a ∨ 0 < b := by omega

theorem raw_use (t : ATm H n) (i : Fin n) :
    0 < t.visits false i ↔ i ∈ t.erase.freeVariables := by
  induction t <;>
    simp_all [visits,erase,Tm.freeVariables,positive,or_assoc]
  split <;> simp_all

theorem erased_le (t : ATm H n) (i : Fin n) :
    t.visits false i ≤ t.visits true i := by
  induction t with
  | pi _ _ l r | sigma _ _ l r | app _ _ l r | pair _ _ l r =>
    exact Nat.add_le_add (l _) (r _)
  | id _ _ _ l r s => exact Nat.add_le_add (Nat.add_le_add (l _) (r _)) (s _)
  | lamTyped _ _ _ ih => exact Nat.add_le_add (Nat.zero_le _) (ih _)
  | lamBare _ ih | fst _ ih | snd _ ih | refl _ ih => exact ih _
  | _ => exact le_rfl

private theorem lifted {ρ : Ren n m} (inj : Function.Injective ρ) :
    Function.Injective (liftRen ρ) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [liftRen,inj.eq_iff]
  intro h
  exact False.elim (Fin.succ_ne_zero _ h.symm)

theorem rename_injective {ρ : Ren n m} (inj : Function.Injective ρ) :
    Function.Injective (rename ρ (Head := H)) := by
  intro t
  induction t generalizing m with
  | var i =>
    intro r e
    cases r <;> simp_all [rename,inj.eq_iff]
  | pi _ _ l r | sigma _ _ l r | lamTyped _ _ l r =>
    intro v h
    cases v <;> try contradiction
    simp [rename] at h
    obtain ⟨hl,hr⟩ := h
    rw [l inj hl,r (lifted inj) hr]
  | lamBare _ ih =>
    intro v h
    cases v <;> try contradiction
    exact congrArg ATm.lamBare (ih (lifted inj) (ATm.lamBare.inj h))
  | app _ _ l r | pair _ _ l r =>
    intro v h
    cases v <;> try contradiction
    simp [rename] at h
    rw [l inj h.1,r inj h.2]
  | id _ _ _ l r s =>
    intro v h
    cases v <;> try contradiction
    simp [rename] at h
    rw [l inj h.1,r inj h.2.1,s inj h.2.2]
  | fst _ ih | snd _ ih | refl _ ih =>
    intro v h
    cases v <;> try contradiction
    simp [rename] at h
    rw [ih inj h]
  | head | const =>
    intro v h
    cases v <;> simp_all [rename]

private theorem lift_iff (ρ σ : ASub H n m) (t : ATm H (n+1)) :
    (∀ i, 0 < t.visits true i → liftSub ρ i = liftSub σ i) ↔
    ∀ i, 0 < t.visits true i.succ → ρ i = σ i := by
  constructor
  · intro h i used
    exact rename_injective (ρ := wk) (Fin.succ_injective _) (h i.succ used)
  · intro h i
    cases i using Fin.cases with
    | zero => intro _; rfl
    | succ i =>
      intro hi
      exact congrArg (rename wk) (h i hi)

theorem agree (t : ATm H n) (ρ σ : ASub H n m) :
    subst ρ t = subst σ t ↔ ∀ i, 0 < t.visits true i → ρ i = σ i := by
  induction t generalizing m with
  | var i =>
    simp [subst,visits]
    constructor
    · intro h j hj
      split at hj <;> first | contradiction | subst j; exact h
    · intro h; exact h i (by simp)
  | const | head => simp [subst,visits]
  | pi _ _ l r | sigma _ _ l r | lamTyped _ _ l r =>
    simp [subst,visits,l,r,lift_iff,positive,or_imp,forall_and]
  | app _ _ l r | pair _ _ l r =>
    simp [subst,visits,l,r,positive,or_imp,forall_and]
  | id _ _ _ a b c =>
    simp [subst,visits,a,b,c,positive,or_imp,forall_and,and_assoc]
  | lamBare _ ih => simp [subst,visits,ih,lift_iff]
  | fst _ ih | snd _ ih | refl _ ih => simp [subst,visits,ih]

theorem agree_erased (t : ATm H n) (ρ σ : ASub H n m) :
    (subst ρ t).erase = (subst σ t).erase ↔
      ∀ i, 0 < t.visits false i → (ρ i).erase = (σ i).erase := by
  simp only [erase_subst,subst_eq_iff_agree_freeVariables,eraseSub_apply,raw_use]

/-- At fixed erased results the annotation can still change
when the types supplied at an observed slot differ. -/
theorem hidden_domain (a b : ATm H m) (different : a ≠ b) :
    let t : ATm H 1 := .lamTyped (.var 0) (.var 0)
    let x := subst (fun _ => a) t
    let y := subst (fun _ => b) t
    t.visits false 0 = 0 ∧ t.visits true 0 = 1 ∧ x.erase = y.erase ∧ x ≠ y := by
  exact ⟨rfl,rfl,rfl,fun h => different (ATm.lamTyped.inj h).1⟩

end ATm
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
