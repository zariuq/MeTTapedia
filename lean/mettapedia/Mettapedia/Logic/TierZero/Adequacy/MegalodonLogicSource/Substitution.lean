module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Readings
public import Mettapedia.Languages.Megalodon.HenkinTermSubstitution

/-!
# The operations of the kernel on readings

Readings go along with the operations of the kernel: shifts, the removal of an unused variable, and substitution, for
the variables of terms and for those of types. The substitution for a term variable is used below type abstractions,
and it is here that the type variables of the inserted term must be shifted (`Fills.under`, `Reads.instantiate`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL
open BetaEtaConfluence (varIdx)
open HenkinTermInterpretation (native_shift_add native_shift_zero)

variable {d : Nat} {environment : Environment}

/-! ## Variables of terms -/

/-- A renaming that moves the indices of variables as the kernel's shift does. -/
def Shifts {Γ Δ : Ctx (Fin d ⊕ Nat)} (c k : Nat) (ρ : Rename (Fin d ⊕ Nat) Γ Δ) : Prop :=
  ∀ (a : Simple d) (v : Var Γ a), varIdx (ρ v) = if varIdx v < c then varIdx v else varIdx v + k

theorem Shifts.lift {Γ Δ : Ctx (Fin d ⊕ Nat)} {c k : Nat} {ρ : Rename (Fin d ⊕ Nat) Γ Δ} (h : Shifts c k ρ)
    (b : Simple d) : Shifts (c + 1) k (Rename.lift (σ := b) ρ) := by
  intro a v
  cases v with
  | vz => simp [Rename.lift, varIdx]
  | vs v =>
      have moved := h a v
      by_cases lt : varIdx v < c
      · simpa [Rename.lift, varIdx, lt] using moved
      · simp only [Rename.lift, varIdx, moved, lt, Nat.succ_lt_succ_iff, ite_false]
        omega

theorem shifts_weaken (Γ : Ctx (Fin d ⊕ Nat)) (b : Simple d) :
    Shifts 0 1 (Rename.weaken (Γ := Γ) (σ := b)) := fun _ _ => rfl

/-- The renaming leaves out the variable with the index `c` only. -/
structure Misses {Γ Δ : Ctx (Fin d ⊕ Nat)} (c : Nat) (ρ : Rename (Fin d ⊕ Nat) Γ Δ) : Prop where
  shifts : Shifts c 1 ρ
  onto : ∀ (a : Simple d) (w : Var Δ a), varIdx w ≠ c → ∃ v : Var Γ a, ρ v = w

theorem Misses.lift {Γ Δ : Ctx (Fin d ⊕ Nat)} {c : Nat} {ρ : Rename (Fin d ⊕ Nat) Γ Δ} (h : Misses c ρ)
    (b : Simple d) : Misses (c + 1) (Rename.lift (σ := b) ρ) where
  shifts := h.shifts.lift b
  onto a w other := by
    cases w with
    | vz => exact ⟨.vz, rfl⟩
    | vs w =>
        obtain ⟨v, same⟩ := h.onto a w (fun e => other (by simp [varIdx, e]))
        exact ⟨.vs v, congrArg Var.vs same⟩

theorem misses_weaken (Γ : Ctx (Fin d ⊕ Nat)) (b : Simple d) : Misses 0 (Rename.weaken (Γ := Γ) (σ := b)) where
  shifts := shifts_weaken Γ b
  onto a w other := by
    cases w with
    | vz => exact absurd rfl other
    | vs v => exact ⟨v, rfl⟩

/-- The terms that a substitution puts for the variables are the readings of what the kernel puts for them. -/
def Fills (environment : Environment) (σ : List (Simple d)) (n : Nat) (r : Tm) {Γ Δ : Ctx (Fin d ⊕ Nat)}
    (θ : Subst (Constant environment) Γ Δ) : Prop :=
  ∀ (a : Simple d) (v : Var Γ a), Reads environment σ [] (Tm.instantiateAt n r (.db (varIdx v))) (θ v)

namespace Reads

variable {Γ : Ctx (Fin d ⊕ Nat)} {σ σ' : List (Simple d)} {S : Stack d} {t : Tm} {a : Simple d}
  {s : STerm environment Γ a}

theorem rename (h : Reads environment σ S t s) : ∀ {Δ : Ctx (Fin d ⊕ Nat)} {ρ : Rename (Fin d ⊕ Nat) Γ Δ} {c k : Nat},
    Shifts c k ρ → Reads environment σ S (Tm.shift c k t) (HOL.rename ρ s) := by
  induction h with
  | var v =>
      intro Δ ρ c k shifts
      have same : Tm.shift c k (.db (varIdx v)) = .db (varIdx (ρ v)) := by
        rw [shifts _ v]
        simp only [Tm.shift]
        split <;> rfl
      rw [same]
      exact .var _
  | named c h => intro _ _ _ _ _; exact .named c h
  | prim c h => intro _ _ _ _ _; exact .prim c h
  | app _ _ ihf ihu => intro _ _ _ _ shifts; exact .app (ihf shifts) (ihu shifts)
  | lam ht _ ih => intro _ _ _ _ shifts; exact .lam ht (ih (shifts.lift _))
  | imp _ _ ihp ihq => intro _ _ _ _ shifts; exact .imp (ihp shifts) (ihq shifts)
  | all ht _ ih => intro _ _ _ _ shifts; exact .all ht (ih (shifts.lift _))
  | typeApp ht _ ih => intro _ _ _ _ shifts; exact .typeApp ht (ih shifts)
  | typeLam _ ih => intro _ _ _ _ shifts; exact .typeLam (ih shifts)

theorem weaken (h : Reads environment σ S t s) (b : Simple d) :
    Reads environment σ S (Tm.shift 0 1 t) (HOL.weaken (σ := b) s) := h.rename (shifts_weaken Γ b)

/-- What the kernel finds when it removes an unused variable is a reading without this variable. -/
theorem drop (h : Reads environment σ S t s) : ∀ {Δ : Ctx (Fin d ⊕ Nat)} {ρ : Rename (Fin d ⊕ Nat) Δ Γ} {c : Nat}
    {t' : Tm}, Misses c ρ → Tm.dropAt? c t = some t' →
      ∃ s' : STerm environment Δ a, s = HOL.rename ρ s' ∧ Reads environment σ S t' s' := by
  induction h with
  | var w =>
      intro Δ ρ c t' misses e
      have other : varIdx w ≠ c := by
        intro same
        simp [Tm.dropAt?, same] at e
      obtain ⟨v, rfl⟩ := misses.onto _ w other
      refine ⟨.var v, rfl, ?_⟩
      have moved := misses.shifts _ v
      obtain rfl : t' = .db (varIdx v) := by
        by_cases lt : varIdx v < c
        · simp only [lt, ite_true] at moved
          simpa [Tm.dropAt?, moved, lt] using e.symm
        · simp only [lt, ite_false] at moved
          simpa [Tm.dropAt?, moved, show ¬ varIdx v + 1 < c by omega, show ¬ varIdx v + 1 = c by omega] using e.symm
      exact .var v
  | named c h => intro _ _ _ _ _ e; cases e; exact ⟨.const c, rfl, .named c h⟩
  | prim c h => intro _ _ _ _ _ e; cases e; exact ⟨.const c, rfl, .prim c h⟩
  | app _ _ ihf ihu =>
      intro _ _ _ _ misses e
      simp [Tm.dropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, ef, _, eu, rfl⟩ := e
      obtain ⟨_, rfl, hf⟩ := ihf misses ef
      obtain ⟨_, rfl, hu⟩ := ihu misses eu
      exact ⟨.app _ _, rfl, .app hf hu⟩
  | lam ht _ ih =>
      intro _ _ _ _ misses e
      simp [Tm.dropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      obtain ⟨_, rfl, h⟩ := ih (misses.lift _) e
      exact ⟨.lam _, rfl, .lam ht h⟩
  | imp _ _ ihp ihq =>
      intro _ _ _ _ misses e
      simp [Tm.dropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, ep, _, eq, rfl⟩ := e
      obtain ⟨_, rfl, hp⟩ := ihp misses ep
      obtain ⟨_, rfl, hq⟩ := ihq misses eq
      exact ⟨.imp _ _, rfl, .imp hp hq⟩
  | all ht _ ih =>
      intro _ _ _ _ misses e
      simp [Tm.dropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      obtain ⟨_, rfl, h⟩ := ih (misses.lift _) e
      exact ⟨.all _, rfl, .all ht h⟩
  | typeApp ht _ ih =>
      intro _ _ _ _ misses e
      simp [Tm.dropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      obtain ⟨s', rfl, h⟩ := ih misses e
      exact ⟨s', rfl, .typeApp ht h⟩
  | typeLam _ ih =>
      intro _ _ _ _ misses e
      simp [Tm.dropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      obtain ⟨s', rfl, h⟩ := ih misses e
      exact ⟨s', rfl, .typeLam h⟩

/-! ## Variables of types -/

theorem extend (h : Reads environment σ S t s) (more : List (Simple d)) : Reads environment (σ ++ more) S t s := by
  induction h with
  | var v => exact .var v
  | named c h => exact .named c h
  | prim c h => exact .prim c h
  | app _ _ ihf ihu => exact .app ihf ihu
  | lam ht _ ih => exact .lam (ht.extend more) ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all ht _ ih => exact .all (ht.extend more) ih
  | typeApp ht _ ih => exact .typeApp (ht.extend more) ih
  | typeLam _ ih => exact .typeLam ih

/-- A closed term has its reading in every context. -/
theorem inContext {s : ClosedTerm (Constant environment) a} (h : Reads environment σ S t s) (Γ : Ctx (Fin d ⊕ Nat)) :
    Reads environment σ S t (weakenCtx Γ s) := by
  have none : ∀ (b : Simple d), Var ([] : Ctx (Fin d ⊕ Nat)) b → False := fun _ v => nomatch v
  let ρ : Rename (Fin d ⊕ Nat) [] Γ := fun {b} v => (none b v).elim
  have moved := h.rename (ρ := ρ) (c := 0) (k := 0) fun b v => (none b v).elim
  rwa [native_shift_zero, show HOL.rename ρ s = weakenCtx Γ s from rename_weakenCtx ρ s] at moved

/-- And if it has no type variables, at any types for further ones. -/
theorem closed {s : ClosedTerm (Constant environment) a} (h : Reads environment [] S t s) (σ : List (Simple d))
    (Γ : Ctx (Fin d ⊕ Nat)) : Reads environment σ S t (weakenCtx Γ s) := (h.extend σ).inContext Γ

theorem typeShift (h : Reads environment σ S t s) {c k : Nat} (inserts : Inserts c k σ σ') :
    Reads environment σ' S (Tm.typeShift c k t) s := by
  induction h generalizing c σ' with
  | var v => exact .var v
  | named head h => exact .named head h
  | prim head h => exact .prim head h
  | app _ _ ihf ihu => exact .app (ihf inserts) (ihu inserts)
  | lam ht _ ih => exact .lam (ht.shift inserts) (ih inserts)
  | imp _ _ ihp ihq => exact .imp (ihp inserts) (ihq inserts)
  | all ht _ ih => exact .all (ht.shift inserts) (ih inserts)
  | typeApp ht _ ih => exact .typeApp (ht.shift inserts) (ih inserts)
  | typeLam _ ih => exact .typeLam (ih (inserts.under _))

theorem typeDrop (h : Reads environment σ' S t s) {c : Nat} (drops : Drops c σ' σ) {t' : Tm}
    (e : Tm.typeDropAt? c t = some t') : Reads environment σ S t' s := by
  induction h generalizing c σ t' with
  | var v => cases e; exact .var v
  | named head h => cases e; exact .named head h
  | prim head h => cases e; exact .prim head h
  | app _ _ ihf ihu =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, ef, _, eu, rfl⟩ := e
      exact .app (ihf drops ef) (ihu drops eu)
  | lam ht _ ih =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, et, _, e, rfl⟩ := e
      exact .lam (ht.drop drops et) (ih drops e)
  | imp _ _ ihp ihq =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, ep, _, eq, rfl⟩ := e
      exact .imp (ihp drops ep) (ihq drops eq)
  | all ht _ ih =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, et, _, e, rfl⟩ := e
      exact .all (ht.drop drops et) (ih drops e)
  | typeApp ht _ ih =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, _, et, rfl⟩ := e
      exact .typeApp (ht.drop drops et) (ih drops e)
  | typeLam _ ih =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      exact .typeLam (ih (drops.under _) e)

/-- **A type for a type variable.** -/
theorem typeInstantiate (h : Reads environment σ' S t s) {n : Nat} {r : Tp} (puts : Puts n r σ' σ) :
    Reads environment σ S (Tm.typeInstantiateAt n r t) s := by
  induction h generalizing n σ with
  | var v => exact .var v
  | named c h => exact .named c h
  | prim c h => exact .prim c h
  | app _ _ ihf ihu => exact .app (ihf puts) (ihu puts)
  | lam ht _ ih => exact .lam (ht.instantiate puts) (ih puts)
  | imp _ _ ihp ihq => exact .imp (ihp puts) (ihq puts)
  | all ht _ ih => exact .all (ht.instantiate puts) (ih puts)
  | typeApp ht _ ih => exact .typeApp (ht.instantiate puts) (ih puts)
  | typeLam _ ih => exact .typeLam (ih (puts.under _))

end Reads

/-! ## A term for a variable -/

private theorem shift_instantiateAt_db (n i : Nat) (r : Tm) :
    Tm.instantiateAt (n + 1) r (.db (i + 1)) = Tm.shift 0 1 (Tm.instantiateAt n r (.db i)) := by
  rcases Nat.lt_trichotomy i n with below | rfl | above
  · simp [Tm.instantiateAt, Tm.shift, below]
  · simp [Tm.instantiateAt, native_shift_add]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [Tm.instantiateAt, Tm.shift, show ¬ j + 1 < n by omega, show ¬ j + 1 = n by omega]

private theorem typeShift_instantiateAt_db (n i : Nat) (r : Tm) :
    Tm.instantiateAt n (Tm.typeShift 0 1 r) (.db i) = Tm.typeShift 0 1 (Tm.instantiateAt n r (.db i)) := by
  simp only [Tm.instantiateAt]
  split
  · rfl
  · split
    · rw [Tm.typeShift_shift]
    · rfl

namespace Fills

variable {σ : List (Simple d)} {n : Nat} {r : Tm} {Γ Δ : Ctx (Fin d ⊕ Nat)} {θ : Subst (Constant environment) Γ Δ}

theorem lift (h : Fills environment σ n r θ) (b : Simple d) :
    Fills environment σ (n + 1) r (Subst.lift (σ := b) θ) := by
  intro a v
  cases v with
  | vz =>
      simpa [Tm.instantiateAt, varIdx, Subst.lift] using
        Reads.var (environment := environment) (σ := σ) (.vz : Var (b :: Δ) b)
  | vs v =>
      rw [varIdx, shift_instantiateAt_db]
      exact (h a v).weaken b

/-- Below a type abstraction the type variables of the inserted term are shifted. -/
theorem under (h : Fills environment σ n r θ) (b : Simple d) : Fills environment (b :: σ) n (Tm.typeShift 0 1 r) θ := by
  intro a v
  rw [typeShift_instantiateAt_db]
  exact (h a v).typeShift (inserts_head σ b)

end Fills

theorem fills_single {σ : List (Simple d)} {r : Tm} {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} {u : STerm environment Γ a}
    (h : Reads environment σ [] r u) : Fills environment σ 0 r (Subst.single u) := by
  intro b v
  cases v with
  | vz => simpa [Tm.instantiateAt, varIdx, Subst.single, native_shift_zero] using h
  | vs v => simpa [Tm.instantiateAt, varIdx, Subst.single] using Reads.var (environment := environment) (σ := σ) v

/-- **A term for a term variable**, also below type abstractions. -/
theorem Reads.instantiate {σ : List (Simple d)} {S : Stack d} {t : Tm} {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d}
    {s : STerm environment Γ a} (h : Reads environment σ S t s) : ∀ {Δ : Ctx (Fin d ⊕ Nat)}
      {θ : Subst (Constant environment) Γ Δ} {n : Nat} {r : Tm}, Fills environment σ n r θ →
        Reads environment σ S (Tm.instantiateAt n r t) (HOL.subst θ s) := by
  induction h with
  | var v => intro _ _ _ _ fills; exact fills _ v
  | named c h => intro _ _ _ _ _; exact .named c h
  | prim c h => intro _ _ _ _ _; exact .prim c h
  | app _ _ ihf ihu => intro _ _ _ _ fills; exact .app (ihf fills) (ihu fills)
  | lam ht _ ih => intro _ _ _ _ fills; exact .lam ht (ih (fills.lift _))
  | imp _ _ ihp ihq => intro _ _ _ _ fills; exact .imp (ihp fills) (ihq fills)
  | all ht _ ih => intro _ _ _ _ fills; exact .all ht (ih (fills.lift _))
  | typeApp ht _ ih => intro _ _ _ _ fills; exact .typeApp ht (ih fills)
  | typeLam _ ih => intro _ _ _ _ fills; exact .typeLam (ih (fills.under _))

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
