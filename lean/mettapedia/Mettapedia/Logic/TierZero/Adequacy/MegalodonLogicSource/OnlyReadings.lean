module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Acceptance

/-!
# Normal forms that have one reading

A term of the kernel has at most one reading as a simply typed term. When the beta-eta normal form of a term is a
defined name at given types, or the body of a definition with types put for its type variables, the reading of the term
is convertible to the constant, or to the definition of the constant (`Only.converts`).

`putTypes` puts types for all type variables of a term at once. A reading of the result is a reading of the term with
these types for its variables (`reads_of_putTypes`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx ClosedTerm weakenCtx)
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)

variable {d : Nat} {environment : Environment}

/-! ## Quantifiers and abstractions over types in front -/

/-- The term `q` below `n` abstractions over types. -/
def typeLams : Nat → Tm → Tm
  | 0, q => q
  | n + 1, q => .typeLam (typeLams n q)

theorem reads_typeLams {Γ : Ctx (Fin d ⊕ Nat)} {q : Tm} {a : Simple d} {s : STerm environment Γ a} :
    ∀ {ts σ : List (Simple d)}, Reads environment σ (ts.map some) (typeLams ts.length q) s →
      Reads environment (ts.reverse ++ σ) [] q s
  | [], _, h => h
  | t :: ts, σ, h => by
    obtain ⟨b, S, same, inner⟩ := h.typeLam_inv
    injection same with first rest
    injection first with first
    subst first rest
    simpa using reads_typeLams (ts := ts) inner

theorem typeAlls_injective {p q : Tm} (hp : ∀ r, p ≠ .typeAll r) (hq : ∀ r, q ≠ .typeAll r) :
    ∀ {m n : Nat}, typeAlls m p = typeAlls n q → m = n ∧ p = q
  | 0, 0, h => ⟨rfl, h⟩
  | 0, _ + 1, h => (hp _ h).elim
  | _ + 1, 0, h => (hq _ h.symm).elim
  | _ + 1, _ + 1, h => by
    obtain ⟨rfl, rest⟩ := typeAlls_injective hp hq (Tm.typeAll.inj h)
    exact ⟨rfl, rest⟩

theorem Reads.ne_typeAll {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {t : Tm} {a : Simple d}
    {s : STerm environment Γ a} (h : Reads environment σ S t s) (r : Tm) : t ≠ .typeAll r := by
  rintro rfl
  exact h.not_typeAll

/-! ## Types for all type variables -/

/-- The types `ρ` for the variables of a plain type. A quantified type, which no term is given, stands for a variable
without a type. -/
def putType (ρ : List Tp) : Tp → Tp
  | .var i => ρ.getD i (.all .prop)
  | .prop => .prop
  | .base n => .base n
  | .arr x y => .arr (putType ρ x) (putType ρ y)
  | .all _ => .all .prop

/-- The types `ρ` for the type variables of a term without abstractions over types. -/
def putTypes (ρ : List Tp) : Tm → Tm
  | .db i => .db i
  | .named n => .named n
  | .prim i => .prim i
  | .app f x => .app (putTypes ρ f) (putTypes ρ x)
  | .lam τ t => .lam (putType ρ τ) (putTypes ρ t)
  | .imp p q => .imp (putTypes ρ p) (putTypes ρ q)
  | .all τ p => .all (putType ρ τ) (putTypes ρ p)
  | .typeApp f τ => .typeApp (putTypes ρ f) (putType ρ τ)
  | .typeLam _ | .typeAll _ => .typeAll (.db 0)

theorem typeAt_of_putType {σ : List (Simple d)} : ∀ {y : Tp} {a : Simple d},
    TypeAt (generic d) [] (putType (σ.map reify) y) a → TypeAt σ [] y a
  | .var i, a, h => by
    by_cases less : i < σ.length
    · have same : putType (σ.map reify) (.var i) = reify σ[i] := by
        simp [putType, List.getD, List.getElem?_eq_getElem less]
      rw [same] at h
      rw [h.unique (reify_at _)]
      exact .var (List.getElem?_eq_getElem less)
    · have same : putType (σ.map reify) (.var i) = .all .prop := by
        simp [putType, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt less)]
      rw [same] at h
      obtain ⟨_, _, none, _⟩ := h.all_inv
      cases none
  | .prop, _, h => by obtain ⟨_, rfl⟩ := h.prop_inv; exact .prop
  | .base _, _, h => by obtain ⟨_, rfl⟩ := h.base_inv; exact .base
  | .arr _ _, _, h => by
    obtain ⟨S, _, _, none, rfl, first, second⟩ := h.arr_inv
    obtain rfl := push_eq_nil none.symm
    exact .arr (S := []) (typeAt_of_putType first) (typeAt_of_putType second)
  | .all _, _, h => by obtain ⟨_, _, none, _⟩ := h.all_inv; cases none

/-- **A reading of a term with types put for its type variables** is a reading of the term at these types. -/
theorem reads_of_putTypes {σ : List (Simple d)} : ∀ {q : Tm} {Γ : Ctx (Fin d ⊕ Nat)} {S : Stack d} {a : Simple d}
    {s : STerm environment Γ a}, Reads environment (generic d) S (putTypes (σ.map reify) q) s →
      Reads environment σ S q s
  | .db _, _, _, _, _, h => by obtain ⟨rfl, v, rfl, rfl⟩ := h.db_inv; exact .var v
  | .named _, _, _, _, _, h => by obtain ⟨c, head, rfl, rfl⟩ := h.named_inv; exact .named c head
  | .prim _, _, _, _, _, h => by obtain ⟨c, head, rfl, rfl⟩ := h.prim_inv; exact .prim c head
  | .app _ _, _, _, _, _, h => by
    obtain ⟨_, _, _, rfl, first, second⟩ := h.app_inv
    exact .app (reads_of_putTypes first) (reads_of_putTypes second)
  | .lam _ _, _, _, _, _, h => by
    obtain ⟨_, _, _, _, rfl, type, body, same⟩ := h.lam_inv
    cases same
    exact .lam (typeAt_of_putType type) (reads_of_putTypes body)
  | .imp _ _, _, _, _, _, h => by
    obtain ⟨rfl, _, _, first, second, same⟩ := h.imp_inv
    cases same
    exact .imp (reads_of_putTypes first) (reads_of_putTypes second)
  | .all _ _, _, _, _, _, h => by
    obtain ⟨rfl, _, _, type, body, same⟩ := h.all_inv
    cases same
    exact .all (typeAt_of_putType type) (reads_of_putTypes body)
  | .typeApp _ _, _, _, _, _, h => by
    obtain ⟨_, type, body⟩ := h.typeApp_inv
    exact .typeApp (typeAt_of_putType type) (reads_of_putTypes body)
  | .typeLam _, _, _, _, _, h | .typeAll _, _, _, _, _, h => h.not_typeAll.elim

/-! ## The only reading -/

section
variable {Δ : Ctx (Fin d ⊕ Nat)} {a b : Simple d}

/-- Every reading of the term, at the type variables themselves, is `m`. -/
def Only (u : Tm) (m : STerm environment Δ a) : Prop :=
  ∀ (b : Simple d) (s : STerm environment Δ b), Reads environment (generic d) [] u s →
    (⟨b, s⟩ : Σ b, STerm environment Δ b) = ⟨a, m⟩

/-- A name at types is read as the constant. -/
theorem only_constant (c : Constant environment a) {ts : List Tp} (types : ts = c.types.map reify) :
    Only (typeApps c.head.term ts) (.const c : STerm environment Δ a) := by
  subst types
  exact fun _ _ reads => reads.unique (reads_erase (s := (.const c : STerm environment Δ a)) trivial)

/-- A closed term with types put for its type variables is read as what it is at these types. -/
theorem only_putTypes {σ : List (Simple d)} {q : Tm} {r : ClosedTerm (Constant environment) a}
    (reads : Reads environment σ [] q r) {ts : List Tp} (types : ts = σ.map reify) :
    Only (putTypes ts q) (weakenCtx Δ r) := by
  subst types
  exact fun _ _ h => (reads_of_putTypes h).unique (reads.inContext Δ)

/-- **A term is convertible to the only reading of its normal form.** -/
theorem Only.converts {v : Tm} {m : STerm environment Δ a} {n : STerm environment Δ b} (only : Only v n)
    (pure : Pure m) {u : Tm} (code : erase m = u) {fuel : Nat} (normal : Tm.normalize fuel u = some v) :
    ∃ m' : STerm environment Δ a, (⟨a, m'⟩ : Σ a, STerm environment Δ a) = ⟨b, n⟩ ∧ BetaEtaConv m m' := by
  subst code
  obtain ⟨m', reads, steps, -⟩ :=
    follows_of_pass (R := fun t s => Reads environment (generic d) [] t s) (fun h => h.pass) normal (reads_erase pure)
  exact ⟨m', only _ _ reads, conv_of_many steps⟩
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
