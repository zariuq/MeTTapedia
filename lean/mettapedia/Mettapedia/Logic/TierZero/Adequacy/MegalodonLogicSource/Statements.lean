module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.NormalForms

/-!
# Propositions with type quantifiers

A proposition of Megalodon may quantify over types in front (`typeAlls`), and the kernel accepts no other
propositions as statements of theorems (`exists_typeAlls`). A derived proposition can have type quantifiers also behind
premises, since a known polymorphic theorem can be the body of a proof with hypotheses. `States` reads such a
proposition at a type for each of these quantifiers. It goes along with normalization and with the substitution of terms
and of types, as `Reads` does.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL

variable {d : Nat} {environment : Environment}

/-! ## Type quantifiers in front -/

/-- The proposition `p` with `n` type quantifiers in front. -/
def typeAlls : Nat → Tm → Tm
  | 0, p => p
  | n + 1, p => .typeAll (typeAlls n p)

/-- The propositions that the kernel accepts have their type quantifiers in front. -/
theorem exists_typeAlls {p : Tm} : ∀ {n : Nat}, checkProposition environment n [] p = true →
    ∃ k q, p = typeAlls k q ∧ inferTerm environment (n + k) [] q = some .prop := by
  induction p with
  | typeAll p ih =>
      intro n h
      obtain ⟨k, q, rfl, typed⟩ := ih (n := n + 1) h
      exact ⟨k + 1, q, rfl, by rw [← typed, Nat.add_right_comm, Nat.add_assoc]⟩
  | _ => intro n h; exact ⟨0, _, rfl, by simpa [checkProposition] using h⟩

theorem normalize_typeAll (fuel : Nat) (p : Tm) :
    MathdataKernel.normalize environment fuel (.typeAll p) =
      (MathdataKernel.normalize environment fuel p).map .typeAll := by
  have passes : ∀ (fuel : Nat) (p : Tm), Tm.normalize fuel (.typeAll p) = (Tm.normalize fuel p).map .typeAll := by
    intro fuel
    induction fuel with
    | zero =>
        intro p
        by_cases stable : (Tm.normalizeOne p).2 = true <;> simp [Tm.normalize, Tm.normalizeOne, stable]
    | succ fuel ih =>
        intro p
        by_cases stable : (Tm.normalizeOne p).2 = true <;> simp [Tm.normalize, Tm.normalizeOne, stable, ih]
  simp only [MathdataKernel.normalize, deltaNormalize]
  cases deltaNormalize environment fuel p with
  | none => rfl
  | some p => exact passes fuel p

theorem normalize_typeAlls (fuel n : Nat) (p : Tm) :
    MathdataKernel.normalize environment fuel (typeAlls n p) =
      (MathdataKernel.normalize environment fuel p).map (typeAlls n) := by
  induction n with
  | zero => simp [typeAlls]
  | succ n ih => rw [typeAlls, normalize_typeAll, ih, Option.map_map]; rfl

theorem typeInstantiateAt_typeAlls (n : Nat) (r : Tp) (p : Tm) : ∀ k : Nat,
    Tm.typeInstantiateAt k r (typeAlls n p) = typeAlls n (Tm.typeInstantiateAt (k + n) r p) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
      intro k
      simp only [typeAlls, Tm.typeInstantiateAt, ih]
      rw [Nat.add_right_comm, Nat.add_assoc]

/-! ## Readings of propositions -/

/-- `States environment σ ts p s`: with the types `σ` for its type variables, and the types `ts` for the type
quantifiers in front of its conclusion, the proposition `p` is the proposition `s`. -/
inductive States (environment : Environment) : {Γ : Ctx (Fin d ⊕ Nat)} → List (Simple d) → List (Simple d) → Tm →
    STerm environment Γ .prop → Prop
  | term {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {p : Tm} {s : STerm environment Γ .prop} :
      Reads environment σ [] p s → States environment σ [] p s
  | imp {Γ : Ctx (Fin d ⊕ Nat)} {σ ts : List (Simple d)} {p q : Tm} {r s : STerm environment Γ .prop} :
      Reads environment σ [] p r → States environment σ ts q s → States environment σ ts (.imp p q) (.imp r s)
  | all {Γ : Ctx (Fin d ⊕ Nat)} {σ ts : List (Simple d)} {τ : Tp} {p : Tm} {a : Simple d}
      {s : STerm environment (a :: Γ) .prop} :
      TypeAt σ [] τ a → States environment σ ts p s → States environment σ ts (.all τ p) (.all s)
  | typeAll {Γ : Ctx (Fin d ⊕ Nat)} {σ ts : List (Simple d)} {p : Tm} {a : Simple d}
      {s : STerm environment Γ .prop} :
      States environment (a :: σ) ts p s → States environment σ (a :: ts) (.typeAll p) s

namespace States

variable {Γ : Ctx (Fin d ⊕ Nat)} {σ σ' ts : List (Simple d)} {p q : Tm} {τ : Tp} {s : STerm environment Γ .prop}

/-- Without types for quantifiers this is the reading of a term. -/
theorem reads (h : States environment σ ts p s) (none : ts = []) : Reads environment σ [] p s := by
  induction h with
  | term h => exact h
  | imp hp _ ih => exact .imp hp (ih none)
  | all ht _ ih => exact .all ht (ih none)
  | typeAll => cases none

theorem pure (h : States environment σ ts p s) : Pure s := by
  induction h with
  | term h => exact h.pure
  | imp hp _ ih => exact ⟨hp.pure, ih⟩
  | all _ _ ih | typeAll _ ih => exact ih

/-- A proposition that is a term of the kernel has no type quantifiers. -/
theorem none (h : States environment σ ts p s) : ∀ {Δ : Ctx (Fin d ⊕ Nat)} {σ' : List (Simple d)} {S : Stack d}
    {a : Simple d} {r : STerm environment Δ a}, Reads environment σ' S p r → ts = [] := by
  induction h with
  | term => exact fun _ => rfl
  | imp _ _ ih => intro _ _ _ _ _ h; obtain ⟨-, _, _, -, h, -⟩ := h.imp_inv; exact ih h
  | all _ _ ih => intro _ _ _ _ _ h; obtain ⟨-, _, _, -, h, -⟩ := h.all_inv; exact ih h
  | typeAll => intro _ _ _ _ _ h; exact h.not_typeAll.elim

theorem imp_inv (h : States environment σ ts (.imp p q) s) :
    ∃ r s', s = .imp r s' ∧ Reads environment σ [] p r ∧ States environment σ ts q s' := by
  cases h with
  | term h =>
      obtain ⟨-, r, r', hp, hq, e⟩ := h.imp_inv
      cases e
      exact ⟨r, r', rfl, hp, .term hq⟩
  | imp hp hq => exact ⟨_, _, rfl, hp, hq⟩

theorem all_inv (h : States environment σ ts (.all τ p) s) :
    ∃ (a : Simple d) (s' : STerm environment (a :: Γ) .prop), s = .all s' ∧ TypeAt σ [] τ a ∧
      States environment σ ts p s' := by
  cases h with
  | term h =>
      obtain ⟨-, a, r, ht, inner, e⟩ := h.all_inv
      cases e
      exact ⟨a, r, rfl, ht, .term inner⟩
  | all ht h => exact ⟨_, _, rfl, ht, h⟩

theorem typeAll_inv (h : States environment σ ts (.typeAll p) s) :
    ∃ a us, ts = a :: us ∧ States environment (a :: σ) us p s := by
  cases h with
  | term h => exact h.not_typeAll.elim
  | typeAll h => exact ⟨_, _, rfl, h⟩

theorem typeAlls {n : Nat} : ∀ {ts : List (Simple d)}, ts.length = n → ∀ {σ us : List (Simple d)},
    States environment (ts.reverse ++ σ) us p s →
      States environment σ (ts ++ us) (MegalodonLogicSource.typeAlls n p) s := by
  induction n with
  | zero =>
      intro ts size σ us h
      obtain rfl := List.length_eq_zero_iff.mp size
      exact h
  | succ n ih =>
      intro ts size σ us h
      obtain ⟨a, ts, rfl⟩ := List.exists_cons_of_length_eq_add_one size
      exact .typeAll (ih (by simpa using size) (by simpa using h))

theorem of_typeAlls {n : Nat} : ∀ {σ ts : List (Simple d)},
    States environment σ ts (MegalodonLogicSource.typeAlls n p) s →
      ∃ us vs, ts = us ++ vs ∧ us.length = n ∧ States environment (us.reverse ++ σ) vs p s := by
  induction n with
  | zero => exact fun h => ⟨[], _, rfl, rfl, h⟩
  | succ n ih =>
      intro σ ts h
      obtain ⟨a, ts, rfl, inner⟩ := h.typeAll_inv
      obtain ⟨us, vs, rfl, size, inner⟩ := ih inner
      exact ⟨a :: us, vs, rfl, by simp [size], by simpa using inner⟩

/-- **A term for a term variable.** -/
theorem instantiate (h : States environment σ ts p s) : ∀ {Δ : Ctx (Fin d ⊕ Nat)}
    {θ : Subst (Constant environment) Γ Δ} {n : Nat} {r : Tm}, Fills environment σ n r θ →
      States environment σ ts (Tm.instantiateAt n r p) (HOL.subst θ s) := by
  induction h with
  | term h => intro _ _ _ _ fills; exact .term (h.instantiate fills)
  | imp hp _ ih => intro _ _ _ _ fills; exact .imp (hp.instantiate fills) (ih fills)
  | all ht _ ih => intro _ _ _ _ fills; exact .all ht (ih (fills.lift _))
  | typeAll _ ih => intro _ _ _ _ fills; exact .typeAll (ih (fills.under _))

/-- **A type for a type variable.** -/
theorem typeInstantiate (h : States environment σ' ts p s) {n : Nat} {r : Tp} (puts : Puts n r σ' σ) :
    States environment σ ts (Tm.typeInstantiateAt n r p) s := by
  induction h generalizing n σ with
  | term h => exact .term (h.typeInstantiate puts)
  | imp hp _ ih => exact .imp (hp.typeInstantiate puts) (ih puts)
  | all ht _ ih => exact .all (ht.instantiate puts) (ih puts)
  | typeAll _ ih => exact .typeAll (ih (puts.under _))

theorem pass (h : States environment σ ts p s) : ∃ s', States environment σ ts (Tm.normalizeOne p).1 s' ∧
    Moves s s' (lams p) (lams (Tm.normalizeOne p).1) (Tm.normalizeOne p).2 := by
  induction h with
  | term h =>
      obtain ⟨s', hs, moved⟩ := h.pass
      exact ⟨s', .term hs, moved⟩
  | imp hp _ ih =>
      obtain ⟨r', hr, one⟩ := hp.pass
      obtain ⟨s', hs, two⟩ := ih
      exact ⟨.imp r' s', .imp hr hs, one.map₂ (make := fun r s => .imp r s) steps_premise steps_conclusion two⟩
  | all ht _ ih =>
      obtain ⟨s', hs, one⟩ := ih
      exact ⟨.all s', .all ht hs, one.map steps_all⟩
  | typeAll _ ih =>
      obtain ⟨s', hs, one⟩ := ih
      exact ⟨s', .typeAll hs, one⟩

theorem expand (checked : Checked environment) (h : States environment σ ts p s) : ∀ {k : Nat} {p' : Tm},
    deltaNormalize environment k p = some p' → States environment σ ts p' (MegalodonLogicSource.expand s) := by
  induction h with
  | term h => exact fun e => .term (h.expand checked e)
  | imp hp _ ih =>
      intro k p' e
      simp [deltaNormalize, Option.bind_eq_some_iff] at e
      obtain ⟨_, ep, _, eq, rfl⟩ := e
      exact .imp (hp.expand checked ep) (ih eq)
  | all ht _ ih =>
      intro k p' e
      simp [deltaNormalize, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      exact .all ht (ih e)
  | typeAll _ ih =>
      intro k p' e
      simp [deltaNormalize, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      exact .typeAll (ih e)

/-- **What the kernel's normalization returns** is a proposition whose reading is reached from the expanded reading by
beta and eta steps. -/
theorem normalized (checked : Checked environment) (h : States environment σ ts p s) {fuel : Nat} {p' : Tm}
    (e : MathdataKernel.normalize environment fuel p = some p') :
    ∃ s', States environment σ ts p' s' ∧ Many (MegalodonLogicSource.expand s) s' := by
  simp only [MathdataKernel.normalize] at e
  obtain ⟨p₁, unfolded, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨s', hs, steps, -⟩ :=
    follows_of_pass (R := fun p s => States environment σ ts p s) (fun h => h.pass) e (h.expand checked unfolded)
  exact ⟨s', hs, steps⟩

end States

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
