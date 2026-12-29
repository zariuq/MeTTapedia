module

public import Mettapedia.Languages.Lean.Spec.TypedDefEq
public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Sorts

/-!
# Values of terms with `let`

`LeanProofs.Sorts` gives the terms of Lean's core a value: a set of numbers, which acts as a function and as a type.
Here the terms of the specification get one, with `let`: its body has the value that it has when the variable has the
value of the bound term. Constants, literals and projections denote the element that all types have. A sort whose level
is zero for all values of its parameters is a type with a single element, like `Prop`. Every other sort is the type of
all types.

`Formed e ρ` says that the domain of every abstraction and of every product in `e` is a type, at values `ρ` of the
variables, and that `e` has no literal and no projection. Values and this condition respect lifting and instantiation.

`Holds e e' A ρ` is what the values say about `e ≡ e' : A`: all three terms are formed, `A` is a type, and `e` and `e'`
have the same value, an element of `A`. The inferences for variables, sorts, constants, functions, products,
conversion, proofs and `let` preserve it, at all values that fit the context (`Fits`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Refusals

open Lean4Lean (VLevel liftVar)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs
open Sorts (apply graph functions types push Finitary IsClosure push_finitary apply_graph apply_functions apply_mem
  functions_closed functions_single)

/-! ## Values -/

/-- The value of a sort: the type with a single element if its level is always zero, else the type of all types. -/
def sortValue (u : VLevel) : Set ℕ := if u ≈ .zero then Set.univ else types

section SortValue

variable {u : VLevel} {a : Set ℕ}

theorem sortValue_zero (low : u ≈ .zero) : sortValue u = Set.univ := ite_eq_left low

theorem sort_closed (u : VLevel) : IsClosure (sortValue u) := by
  unfold sortValue
  split
  · exact Sorts.single
  · exact Sorts.types_closed

/-- An element of a sort is a type. -/
theorem closed_of_sort (member : apply (sortValue u) a = a) : IsClosure a := by
  unfold sortValue at member
  split at member
  · rw [Sorts.apply_univ] at member
    exact member ▸ Sorts.single
  · exact Sorts.types_iff.mp member

theorem eq_univ_of_sort (low : u ≈ .zero) (member : apply (sortValue u) a = a) : a = Set.univ := by
  rw [sortValue_zero low, Sorts.apply_univ] at member
  exact member.symm

theorem sort_of_closed (closed : IsClosure a) (single : u ≈ .zero → a = Set.univ) : apply (sortValue u) a = a := by
  unfold sortValue
  split
  next low => rw [single low, Sorts.apply_univ]
  · exact Sorts.types_iff.mpr closed

/-- **Equal sorts are equal in their level being zero**, since the type of all types has more than one element. -/
theorem sortValue_univ (same : sortValue u = Set.univ) : u ≈ .zero := by
  by_contra high
  rw [sortValue, ite_eq_right high] at same
  exact Sorts.types_ne_univ same

theorem succ_not_zero (u : VLevel) : ¬ VLevel.succ u ≈ .zero := fun low => by
  simpa [VLevel.eval] using VLevel.equiv_def.mp low []

/-- A product is a proposition only if its codomain is one. -/
theorem zero_of_imax {u w : VLevel} (low : VLevel.imax u w ≈ .zero) : w ≈ .zero :=
  VLevel.equiv_def.mpr fun ns => Nat.le_zero.mp ((Sorts.le_imax _ _).trans (VLevel.equiv_def.mp low ns).le)

end SortValue

/-- **The value of a term** at values of its variables. -/
def value : Expr → (ℕ → Set ℕ) → Set ℕ
  | .bvar i, ρ => ρ i
  | .sort u, _ => sortValue u
  | .const _ _, _ | .lit _, _ | .proj _ _ _, _ => Set.univ
  | .app f x, ρ => apply (value f ρ) (value x ρ)
  | .lam A b, ρ => graph fun x => value b (push (apply (value A ρ) x) ρ)
  | .forallE A B, ρ => functions (value A ρ) fun x => value B (push x ρ)
  | .letE _ v b, ρ => value b (push (value v ρ) ρ)

/-- A value finds each of its elements in finitely many elements of the values of the variables. -/
theorem value_finitary : ∀ (e : Expr) {E : Set ℕ → ℕ → Set ℕ}, (∀ i, Finitary fun x => E x i) →
    Finitary fun x => value e (E x)
  | .bvar i, _, each => each i
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ => .const _
  | .app f x, _, each => .apply (value_finitary f each) (value_finitary x each)
  | .lam A b, _, each => .graph fun y =>
      value_finitary b (push_finitary (.apply (value_finitary A each) (.const y)) each)
  | .forallE A B, _, each => .graph fun f => .graph fun y =>
      have argument := Finitary.apply (value_finitary A each) (.const y)
      .apply (value_finitary B (push_finitary argument each)) (.apply (.const f) argument)
  | .letE _ v b, _, each => value_finitary b (push_finitary (value_finitary v each) each)

/-- A value depends in this way on the innermost variable. -/
theorem family_finitary (B : Expr) (ρ : ℕ → Set ℕ) : Finitary fun x => value B (push x ρ) :=
  value_finitary B (push_finitary .id fun _ => .const _)

/-- A function gives the value of its body, at the element of its domain that the argument generates. -/
theorem apply_lam (A b : Expr) (ρ : ℕ → Set ℕ) (x : Set ℕ) :
    apply (value (.lam A b) ρ) x = value b (push (apply (value A ρ) x) ρ) :=
  apply_graph (F := fun x => value b (push (apply (value A ρ) x) ρ))
    (value_finitary b (push_finitary (E := fun _ => ρ) (.apply (.const _) .id) fun i => .const (ρ i))) x

/-! ## Lifting and instantiation -/

theorem push_liftVar (n k : ℕ) (x : Set ℕ) (ρ : ℕ → Set ℕ) :
    (fun i => push x ρ (liftVar n i (k + 1))) = push x fun i => ρ (liftVar n i k) :=
  funext fun | 0 => by simp [push] | i + 1 => by simp [push]

theorem value_liftN (n : ℕ) : ∀ (e : Expr) (k : ℕ) (ρ : ℕ → Set ℕ),
    value (e.liftN n k) ρ = value e fun i => ρ (liftVar n i k)
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ => rfl
  | .app f x, k, ρ => by simp only [Expr.liftN, value, value_liftN n f, value_liftN n x]
  | .lam A b, k, ρ | .forallE A b, k, ρ => by
    simp only [Expr.liftN, value, value_liftN n A, value_liftN n b, push_liftVar]
  | .letE A v b, k, ρ => by simp only [Expr.liftN, value, value_liftN n v, value_liftN n b, push_liftVar]

theorem push_lift (x : Set ℕ) (ρ : ℕ → Set ℕ) : (fun i => push x ρ (liftVar 1 i 0)) = ρ :=
  funext fun i => by simp [liftVar, Nat.add_comm 1 i, push]

theorem value_lift (e : Expr) (x : Set ℕ) (ρ : ℕ → Set ℕ) : value e.lift (push x ρ) = value e ρ := by
  rw [Expr.lift, value_liftN, push_lift]

theorem instVar_succ (a : Expr) (i k : ℕ) : Expr.instVar (i + 1) a (k + 1) = (Expr.instVar i a k).lift := by
  unfold Expr.instVar
  by_cases h : i < k
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    exact (Expr.lift_bvar i).symm
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    by_cases h' : i = k
    · rw [ite_eq_left h', ite_eq_left (by omega), Expr.lift, Expr.liftN_liftN_merge _ _ _ _ _ le_rfl (Nat.zero_le _)]
    · rw [ite_eq_right h', ite_eq_right (by omega)]
      exact (congrArg Expr.bvar (show i + 1 - 1 = i - 1 + 1 by omega)).trans (Expr.lift_bvar _).symm

theorem push_instVar (a : Expr) (k : ℕ) (x : Set ℕ) (ρ : ℕ → Set ℕ) :
    (fun i => value (Expr.instVar i a (k + 1)) (push x ρ)) = push x fun i => value (Expr.instVar i a k) ρ :=
  funext fun | 0 => rfl | i + 1 => by rw [instVar_succ, value_lift]; rfl

theorem value_instN (a : Expr) : ∀ (e : Expr) (k : ℕ) (ρ : ℕ → Set ℕ),
    value (e.inst a k) ρ = value e fun i => value (Expr.instVar i a k) ρ
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ => rfl
  | .app f x, k, ρ => by simp only [Expr.inst, value, value_instN a f, value_instN a x]
  | .lam A b, k, ρ | .forallE A b, k, ρ => by
    simp only [Expr.inst, value, value_instN a A, value_instN a b, push_instVar]
  | .letE A v b, k, ρ => by simp only [Expr.inst, value, value_instN a v, value_instN a b, push_instVar]

theorem instVar_values (a : Expr) (ρ : ℕ → Set ℕ) :
    (fun i => value (Expr.instVar i a 0) ρ) = push (value a ρ) ρ :=
  funext fun
    | 0 => by rw [show Expr.instVar 0 a 0 = a.liftN 0 from rfl, Expr.liftN_zero]; rfl
    | _ + 1 => rfl

theorem value_inst (e a : Expr) (ρ : ℕ → Set ℕ) : value (e.inst a) ρ = value e (push (value a ρ) ρ) := by
  rw [value_instN, instVar_values]

/-! ## Formed terms -/

/-- **The domain of every abstraction and product in a term is a type**, for all elements of the domains around it, and
there is no literal and no projection. For a product the codomain is a type, too. -/
def Formed : Expr → (ℕ → Set ℕ) → Prop
  | .bvar _, _ | .sort _, _ | .const _ _, _ => True
  | .lit _, _ | .proj _ _ _, _ => False
  | .app f x, ρ => Formed f ρ ∧ Formed x ρ
  | .lam A b, ρ => IsClosure (value A ρ) ∧ Formed A ρ ∧ ∀ x, apply (value A ρ) x = x → Formed b (push x ρ)
  | .forallE A B, ρ => IsClosure (value A ρ) ∧ Formed A ρ ∧
      ∀ x, apply (value A ρ) x = x → IsClosure (value B (push x ρ)) ∧ Formed B (push x ρ)
  | .letE A v b, ρ => Formed A ρ ∧ Formed v ρ ∧ Formed b (push (value v ρ) ρ)

theorem formed_liftN (n : ℕ) : ∀ (e : Expr) (k : ℕ) (ρ : ℕ → Set ℕ),
    Formed (e.liftN n k) ρ ↔ Formed e fun i => ρ (liftVar n i k)
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ => Iff.rfl
  | .app f x, k, ρ => by simp only [Expr.liftN, Formed, formed_liftN n f, formed_liftN n x]
  | .lam A b, k, ρ | .forallE A b, k, ρ => by
    simp only [Expr.liftN, Formed, value_liftN, formed_liftN n A, formed_liftN n b, push_liftVar]
  | .letE A v b, k, ρ => by
    simp only [Expr.liftN, Formed, value_liftN, formed_liftN n A, formed_liftN n v, formed_liftN n b, push_liftVar]

theorem formed_lift (e : Expr) (x : Set ℕ) (ρ : ℕ → Set ℕ) : Formed e.lift (push x ρ) ↔ Formed e ρ := by
  rw [Expr.lift, formed_liftN, push_lift]

theorem formed_instN (a : Expr) : ∀ (e : Expr) (k : ℕ) (ρ : ℕ → Set ℕ), (∀ i, Formed (Expr.instVar i a k) ρ) →
    Formed e (fun i => value (Expr.instVar i a k) ρ) → Formed (e.inst a k) ρ
  | .bvar i, _, _, each, _ => each i
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ => trivial
  | .app f x, k, ρ, each, ⟨function, argument⟩ =>
    ⟨formed_instN a f k ρ each function, formed_instN a x k ρ each argument⟩
  | .lam A b, k, ρ, each, ⟨closed, domain, body⟩ => by
    have under (x : Set ℕ) : ∀ i, Formed (Expr.instVar i a (k + 1)) (push x ρ)
      | 0 => trivial
      | i + 1 => by rw [instVar_succ, formed_lift]; exact each i
    refine ⟨by rwa [value_instN], formed_instN a A k ρ each domain, fun x member => ?_⟩
    rw [value_instN] at member
    exact formed_instN a b (k + 1) (push x ρ) (under x) (by rw [push_instVar]; exact body x member)
  | .forallE A b, k, ρ, each, ⟨closed, domain, body⟩ => by
    have under (x : Set ℕ) : ∀ i, Formed (Expr.instVar i a (k + 1)) (push x ρ)
      | 0 => trivial
      | i + 1 => by rw [instVar_succ, formed_lift]; exact each i
    refine ⟨by rwa [value_instN], formed_instN a A k ρ each domain, fun x member => ?_⟩
    rw [value_instN] at member
    obtain ⟨type, formed⟩ := body x member
    exact ⟨by rwa [value_instN, push_instVar],
      formed_instN a b (k + 1) (push x ρ) (under x) (by rwa [push_instVar])⟩
  | .letE A v b, k, ρ, each, ⟨type, bound, body⟩ => by
    refine ⟨formed_instN a A k ρ each type, formed_instN a v k ρ each bound, ?_⟩
    refine formed_instN a b (k + 1) _ (fun | 0 => trivial | i + 1 => ?_) (by rw [push_instVar, value_instN]; exact body)
    rw [instVar_succ, formed_lift]
    exact each i

theorem formed_inst {e a : Expr} {ρ : ℕ → Set ℕ} (argument : Formed a ρ) (body : Formed e (push (value a ρ) ρ)) :
    Formed (e.inst a) ρ :=
  formed_instN a e 0 ρ
    (fun
      | 0 => by rw [show Expr.instVar 0 a 0 = a.liftN 0 from rfl, Expr.liftN_zero]; exact argument
      | _ + 1 => trivial)
    (by rwa [instVar_values])

/-! ## Values for a context -/

/-- **Values fit a context** when each is an element of the declared type, and the value of the declared term where
there is one. -/
structure Fits (Γ : List LocalDecl) (ρ : ℕ → Set ℕ) : Prop where
  typed {i A} : LocalTyLookup Γ i A → IsClosure (value A ρ) ∧ Formed A ρ ∧ apply (value A ρ) (ρ i) = ρ i
  bound {i v A} : LocalValLookup Γ i v A → Formed v ρ ∧ ρ i = value v ρ

theorem type_of_value {Γ : List LocalDecl} {i : ℕ} {v A : Expr} (h : LocalValLookup Γ i v A) : LocalTyLookup Γ i A := by
  induction h with
  | zero => exact .zeroL
  | succ _ ih => exact .succ ih

theorem fits_nil (ρ : ℕ → Set ℕ) : Fits [] ρ := ⟨nofun, nofun⟩

section Push

variable {Γ : List LocalDecl} {ρ : ℕ → Set ℕ} {A : Expr} (closed : IsClosure (value A ρ)) (formed : Formed A ρ)
include closed formed

theorem Fits.cdecl (fits : Fits Γ ρ) {x : Set ℕ} (member : apply (value A ρ) x = x) :
    Fits (.cdecl A :: Γ) (push x ρ) where
  typed lookup := by
    cases lookup with
    | zeroC => rw [value_lift, formed_lift]; exact ⟨closed, formed, member⟩
    | succ lookup => rw [value_lift, formed_lift]; exact fits.typed lookup
  bound lookup := by
    cases lookup with
    | succ lookup => rw [value_lift, formed_lift]; exact fits.bound lookup

theorem Fits.ldecl (fits : Fits Γ ρ) {v : Expr} (term : Formed v ρ)
    (member : apply (value A ρ) (value v ρ) = value v ρ) :
    Fits (.ldecl A v :: Γ) (push (value v ρ) ρ) where
  typed lookup := by
    cases lookup with
    | zeroL => rw [value_lift, formed_lift]; exact ⟨closed, formed, member⟩
    | succ lookup => rw [value_lift, formed_lift]; exact fits.typed lookup
  bound lookup := by
    cases lookup with
    | zero => rw [value_lift, formed_lift]; exact ⟨term, rfl⟩
    | succ lookup => rw [value_lift, formed_lift]; exact fits.bound lookup

end Push

/-! ## The inferences hold for the values -/

/-- What the values say about `e ≡ e' : A`. -/
structure Holds (e e' A : Expr) (ρ : ℕ → Set ℕ) : Prop where
  left : Formed e ρ
  right : Formed e' ρ
  type : Formed A ρ
  closed : IsClosure (value A ρ)
  same : value e ρ = value e' ρ
  member : apply (value A ρ) (value e ρ) = value e ρ

section Inferences

variable {Γ : List LocalDecl} {ρ : ℕ → Set ℕ} {A A' B B' a a' b b' e e' e'' f f' h h' p v v' : Expr} {u w : VLevel}

theorem Holds.symm (one : Holds e e' A ρ) : Holds e' e A ρ :=
  ⟨one.right, one.left, one.type, one.closed, one.same.symm, one.same ▸ one.member⟩

theorem Holds.trans (one : Holds e e' A ρ) (two : Holds e' e'' A ρ) : Holds e e'' A ρ :=
  ⟨one.left, two.right, one.type, one.closed, one.same.trans two.same, one.member⟩

theorem Holds.var (fits : Fits Γ ρ) {i : ℕ} (lookup : LocalTyLookup Γ i A) : Holds (.bvar i) (.bvar i) A ρ :=
  let ⟨closed, formed, member⟩ := fits.typed lookup
  ⟨trivial, trivial, formed, closed, rfl, member⟩

/-- The variable of a `let` has the value of the bound term. -/
theorem Holds.varZeta (fits : Fits Γ ρ) {i : ℕ} (lookup : LocalValLookup Γ i v A) : Holds (.bvar i) v A ρ :=
  let ⟨closed, formed, member⟩ := fits.typed (type_of_value lookup)
  let ⟨term, same⟩ := fits.bound lookup
  ⟨trivial, term, formed, closed, same, member⟩

theorem Holds.sort (same : u ≈ w) : Holds (.sort u) (.sort w) (.sort (.succ u)) ρ := by
  refine ⟨trivial, trivial, trivial, sort_closed _, ?_,
    sort_of_closed (sort_closed _) fun low => absurd low (succ_not_zero _)⟩
  have zero : u ≈ .zero ↔ w ≈ .zero := ⟨fun h => same.symm.trans h, fun h => same.trans h⟩
  simp only [value, sortValue, zero]

/-- A constant denotes an element of every type. -/
theorem Holds.const (type : Holds A A (.sort u) ρ) {c c' : Lean.Name} {ls ls' : List VLevel} :
    Holds (.const c ls) (.const c' ls') A ρ :=
  have closed := closed_of_sort type.member
  ⟨trivial, trivial, type.left, closed, rfl, closed.inhabited⟩

theorem Holds.app (function : Holds f f' (.forallE A B) ρ) (argument : Holds a a' A ρ) :
    Holds (.app f a) (.app f' a') (B.inst a) ρ := by
  obtain ⟨_, _, family⟩ := function.type
  obtain ⟨closed, formed⟩ := family _ argument.member
  refine ⟨⟨function.left, argument.left⟩, ⟨function.right, argument.right⟩, formed_inst argument.left formed,
    ?_, ?_, ?_⟩
  · rwa [value_inst]
  · simp only [value, function.same, argument.same]
  · rw [value_inst]
    exact apply_mem (family_finitary _ _) function.member argument.member

theorem Holds.lam (fits : Fits Γ ρ) (domain : Holds A A' (.sort u) ρ)
    (body : ∀ {ρ : ℕ → Set ℕ}, Fits (.cdecl A :: Γ) ρ → Holds b b' B ρ) :
    Holds (.lam A b) (.lam A' b') (.forallE A B) ρ := by
  have closed := closed_of_sort domain.member
  have inner {x : Set ℕ} (member : apply (value A ρ) x = x) := body (fits.cdecl closed domain.left member)
  refine ⟨⟨closed, domain.left, fun x member => (inner member).left⟩,
    ⟨domain.same ▸ closed, domain.right, fun x member => (inner (domain.same ▸ member)).right⟩,
    ⟨closed, domain.left, fun x member => ⟨(inner member).closed, (inner member).type⟩⟩,
    functions_closed closed (family_finitary _ _) fun x member => (inner member).closed, ?_, ?_⟩
  · simp only [value, ← domain.same]
    exact congrArg graph (funext fun x => (inner (closed.idempotent x)).same)
  · change apply (functions _ _) _ = _
    rw [apply_functions]
    refine congrArg graph (funext fun x => ?_)
    rw [apply_lam, closed.idempotent]
    exact (inner (closed.idempotent x)).member

theorem Holds.pi (fits : Fits Γ ρ) (domain : Holds A A' (.sort u) ρ)
    (body : ∀ {ρ : ℕ → Set ℕ}, Fits (.cdecl A :: Γ) ρ → Holds B B' (.sort w) ρ) :
    Holds (.forallE A B) (.forallE A' B') (.sort (.imax u w)) ρ := by
  have closed := closed_of_sort domain.member
  have inner {x : Set ℕ} (member : apply (value A ρ) x = x) := body (fits.cdecl closed domain.left member)
  refine ⟨⟨closed, domain.left, fun x member => ⟨closed_of_sort (inner member).member, (inner member).left⟩⟩,
    ⟨domain.same ▸ closed, domain.right, fun x member => ?_⟩, trivial, sort_closed _, ?_,
    sort_of_closed ?_ fun low => ?_⟩
  · have here := inner (domain.same ▸ member)
    exact ⟨here.same ▸ closed_of_sort here.member, here.right⟩
  · simp only [value, functions, ← domain.same]
    exact congrArg graph (funext fun f => congrArg graph (funext fun x => by
      rw [(inner (closed.idempotent x)).same]))
  · exact functions_closed closed (family_finitary _ _) fun x member => closed_of_sort (inner member).member
  · exact functions_single closed fun x member =>
      eq_univ_of_sort (zero_of_imax low) (inner member).member

theorem Holds.conv (types : Holds A B (.sort u) ρ) (term : Holds e e' A ρ) : Holds e e' B ρ :=
  ⟨term.left, term.right, types.right, types.same ▸ closed_of_sort types.member, term.same, types.same ▸ term.member⟩

theorem Holds.beta (fits : Fits Γ ρ) (body : ∀ {ρ : ℕ → Set ℕ}, Fits (.cdecl A :: Γ) ρ → Holds e e B ρ)
    (argument : Holds a a A ρ) : Holds (.app (.lam A e) a) (e.inst a) (B.inst a) ρ := by
  have here := body (fits.cdecl argument.closed argument.type argument.member)
  have same : value (.app (.lam A e) a) ρ = value (e.inst a) ρ := by
    rw [value_inst]
    change apply (value (.lam A e) ρ) (value a ρ) = _
    rw [apply_lam, argument.member]
  refine ⟨⟨⟨argument.closed, argument.type, fun x member =>
      (body (fits.cdecl argument.closed argument.type member)).left⟩, argument.left⟩,
    formed_inst argument.left here.left, formed_inst argument.left here.type, ?_, same, ?_⟩
  · rw [value_inst]
    exact here.closed
  · rw [same, value_inst, value_inst]
    exact here.member

theorem Holds.eta (function : Holds e e (.forallE A B) ρ) :
    Holds (.lam A (.app e.lift (.bvar 0))) e (.forallE A B) ρ := by
  obtain ⟨closed, domain, family⟩ := function.type
  refine (fun same => ⟨⟨closed, domain, fun x _ => ⟨(formed_lift _ _ _).mpr function.left, trivial⟩⟩, function.left,
    function.type, function.closed, same, same ▸ function.member⟩) ?_
  simp only [value, value_lift, push]
  conv_rhs => rw [← function.member]
  change _ = apply (functions _ _) _
  rw [apply_functions]
  exact congrArg graph
    (funext fun x => (apply_mem (family_finitary _ _) function.member (closed.idempotent x)).symm)

/-- A proposition has a single element. -/
theorem Holds.irrelevant (proposition : Holds p p (.sort .zero) ρ) (first : Holds h h p ρ) (second : Holds h' h' p ρ) :
    Holds h h' p ρ := by
  have one := first.member
  have two := second.member
  rw [eq_univ_of_sort (u := .zero) rfl proposition.member, Sorts.apply_univ] at one two
  exact ⟨first.left, second.left, first.type, first.closed, one.symm.trans two, first.member⟩

theorem Holds.letE (fits : Fits Γ ρ) (types : Holds A A' (.sort u) ρ) (bound : Holds v v' A ρ)
    (body : ∀ {ρ : ℕ → Set ℕ}, Fits (.ldecl A v :: Γ) ρ → Holds b b' B ρ) :
    Holds (.letE A v b) (.letE A' v' b') (B.inst v) ρ := by
  have here := body (fits.ldecl bound.closed bound.type bound.left bound.member)
  refine ⟨⟨types.left, bound.left, here.left⟩, ⟨types.right, bound.right, bound.same ▸ here.right⟩,
    formed_inst bound.left here.type, ?_, ?_, ?_⟩
  · rw [value_inst]
    exact here.closed
  · exact here.same.trans (by rw [bound.same]; rfl)
  · rw [value_inst]
    exact here.member

theorem Holds.zeta (fits : Fits Γ ρ) (bound : Holds v v A ρ)
    (body : ∀ {ρ : ℕ → Set ℕ}, Fits (.ldecl A v :: Γ) ρ → Holds b b B ρ) :
    Holds (.letE A v b) (b.inst v) (B.inst v) ρ := by
  have here := body (fits.ldecl bound.closed bound.type bound.left bound.member)
  refine ⟨⟨bound.type, bound.left, here.left⟩, formed_inst bound.left here.left, formed_inst bound.left here.type,
    ?_, ?_, ?_⟩
  · rw [value_inst]
    exact here.closed
  · rw [value_inst]
    rfl
  · rw [value_inst]
    exact here.member

end Inferences

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Refusals
