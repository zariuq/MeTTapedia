module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.SimpleTypes
public import Mettapedia.Logic.HOL.BetaEtaConfluence

/-!
# Megalodon's terms at simple types

A polymorphic constant of Megalodon is a constant of the page at each choice of simple types for its type variables
(`Constant`). A term of the kernel may also apply any other term to a type, and abstract over a type.
`Reads environment σ S t s` says what `t` is then: with the simple types `σ` for its type variables, and applied to the
types in `S`, it is the simply typed term `s`. Applications to types disappear in `s`, and a type abstraction becomes
its body at the type that it is applied to. The readings are unique (`Reads.unique`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL
open BetaEtaConfluence (varIdx)

variable {d : Nat} {environment : Environment}

/-! ## Constants and terms -/

/-- A declared name or a primitive. -/
inductive Head where
  | named (n : Name)
  | prim (i : Nat)

namespace Head

def term : Head → Tm
  | .named n => .named n
  | .prim i => .prim i

/-- The type that the environment declares for it. -/
def type? (environment : Environment) : Head → Option Tp
  | .named n => (environment.lookupTerm? n).map TermDecl.type
  | .prim i => environment.primitives[i]?

/-- Its definition in the environment. -/
def body? (environment : Environment) : Head → Option Tm
  | .named n => (environment.lookupTerm? n).bind TermDecl.definition
  | .prim _ => none

end Head

/-- The constants of the simple type `a`: a declared name or a primitive, with simple types for the type variables that
its declared type quantifies in front. -/
structure Constant (environment : Environment) (a : Simple d) where
  head : Head
  type : Tp
  declared : head.type? environment = some type
  types : List (Simple d)
  typed : TypeAt [] (types.map some) type a

theorem Constant.same {a b : Simple d} (c : Constant environment a) (c' : Constant environment b)
    (heads : c.head = c'.head) (types : c.types = c'.types) :
    (⟨a, c⟩ : Σ a, Constant environment a) = ⟨b, c'⟩ := by
  obtain ⟨head, type, declared, ts, typed⟩ := c
  obtain ⟨head', type', declared', ts', typed'⟩ := c'
  simp only at heads types
  subst heads types
  obtain rfl : type = type' := Option.some.inj (declared.symm.trans declared')
  obtain rfl := typed.unique typed'
  rfl

/-- The simply typed terms over the constants of an environment. Of the constructors of this syntax the page uses
variables, constants, application, abstraction, implication and universal quantification. -/
abbrev STerm (environment : Environment) (Γ : Ctx (Fin d ⊕ Nat)) (a : Simple d) := Term (Constant environment) Γ a

theorem varIdx_injective : {Γ : Ctx (Fin d ⊕ Nat)} → {a b : Simple d} → (v : Var Γ a) → (w : Var Γ b) →
    varIdx v = varIdx w → (⟨a, v⟩ : Σ a, Var Γ a) = ⟨b, w⟩
  | _, _, _, .vz, .vz, _ => rfl
  | _, _, _, .vz, .vs _, h => by simp [varIdx] at h
  | _, _, _, .vs _, .vz, h => by simp [varIdx] at h
  | _, _, _, .vs v, .vs w, h => by
      have same := varIdx_injective v w (by simpa [varIdx] using h)
      cases same
      rfl

/-! ## Readings -/

/-- `Reads environment σ S t s`: with the simple types `σ` for its type variables, and applied to the types in `S`, the
kernel's term `t` is the simply typed term `s`. -/
inductive Reads (environment : Environment) : {Γ : Ctx (Fin d ⊕ Nat)} → List (Simple d) → Stack d → Tm →
    {a : Simple d} → STerm environment Γ a → Prop
  | var {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {a : Simple d} (v : Var Γ a) :
      Reads environment σ [] (.db (varIdx v)) (.var v)
  | named {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {a : Simple d} {n : Name} (c : Constant environment a) :
      c.head = .named n → Reads environment σ (c.types.map some) (.named n) (.const c : STerm environment Γ a)
  | prim {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {a : Simple d} {i : Nat} (c : Constant environment a) :
      c.head = .prim i → Reads environment σ (c.types.map some) (.prim i) (.const c : STerm environment Γ a)
  | app {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {f u : Tm} {a b : Simple d}
      {s : STerm environment Γ (a ⇒ b)} {r : STerm environment Γ a} :
      Reads environment σ (push S) f s → Reads environment σ [] u r → Reads environment σ S (.app f u) (.app s r)
  | lam {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {τ : Tp} {t : Tm} {a b : Simple d}
      {s : STerm environment (a :: Γ) b} :
      TypeAt σ [] τ a → Reads environment σ S t s → Reads environment σ (push S) (.lam τ t) (.lam s)
  | imp {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {p q : Tm} {r s : STerm environment Γ .prop} :
      Reads environment σ [] p r → Reads environment σ [] q s → Reads environment σ [] (.imp p q) (.imp r s)
  | all {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {τ : Tp} {p : Tm} {a : Simple d}
      {s : STerm environment (a :: Γ) .prop} :
      TypeAt σ [] τ a → Reads environment σ [] p s → Reads environment σ [] (.all τ p) (.all s)
  | typeApp {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {f : Tm} {τ : Tp} {a b : Simple d}
      {s : STerm environment Γ b} :
      TypeAt σ [] τ a → Reads environment σ (some a :: S) f s → Reads environment σ S (.typeApp f τ) s
  | typeLam {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {t : Tm} {a b : Simple d}
      {s : STerm environment Γ b} :
      Reads environment (a :: σ) S t s → Reads environment σ (some a :: S) (.typeLam t) s

namespace Reads

variable {Γ Δ : Ctx (Fin d ⊕ Nat)} {σ σ' : List (Simple d)} {S : Stack d} {t f u p q : Tm} {τ : Tp} {a b : Simple d}
  {s : STerm environment Γ a}

/-! ### The reading of each former -/

theorem db_inv {i : Nat} (h : Reads environment σ S (.db i) s) :
    S = [] ∧ ∃ v : Var Γ a, i = varIdx v ∧ s = .var v := by
  cases h with
  | var v => exact ⟨rfl, v, rfl, rfl⟩

theorem named_inv {n : Name} (h : Reads environment σ S (.named n) s) :
    ∃ c : Constant environment a, c.head = .named n ∧ S = c.types.map some ∧ s = .const c := by
  cases h with
  | named c same => exact ⟨c, same, rfl, rfl⟩

theorem prim_inv {i : Nat} (h : Reads environment σ S (.prim i) s) :
    ∃ c : Constant environment a, c.head = .prim i ∧ S = c.types.map some ∧ s = .const c := by
  cases h with
  | prim c same => exact ⟨c, same, rfl, rfl⟩

theorem app_inv (h : Reads environment σ S (.app f u) s) :
    ∃ (b : Simple d) (r : STerm environment Γ (b ⇒ a)) (r' : STerm environment Γ b),
      s = .app r r' ∧ Reads environment σ (push S) f r ∧ Reads environment σ [] u r' := by
  cases h with
  | app hf hu => exact ⟨_, _, _, rfl, hf, hu⟩

theorem lam_inv (h : Reads environment σ S (.lam τ t) s) :
    ∃ (S' : Stack d) (b c : Simple d) (r : STerm environment (b :: Γ) c), S = push S' ∧ TypeAt σ [] τ b ∧
      Reads environment σ S' t r ∧ (⟨a, s⟩ : Σ a, STerm environment Γ a) = ⟨b ⇒ c, .lam r⟩ := by
  cases h with
  | lam ht h => exact ⟨_, _, _, _, rfl, ht, h, rfl⟩

theorem imp_inv (h : Reads environment σ S (.imp p q) s) :
    S = [] ∧ ∃ r r' : STerm environment Γ .prop, Reads environment σ [] p r ∧ Reads environment σ [] q r' ∧
      (⟨a, s⟩ : Σ a, STerm environment Γ a) = ⟨.prop, .imp r r'⟩ := by
  cases h with
  | imp hp hq => exact ⟨rfl, _, _, hp, hq, rfl⟩

theorem all_inv (h : Reads environment σ S (.all τ p) s) :
    S = [] ∧ ∃ (b : Simple d) (r : STerm environment (b :: Γ) .prop), TypeAt σ [] τ b ∧ Reads environment σ [] p r ∧
      (⟨a, s⟩ : Σ a, STerm environment Γ a) = ⟨.prop, .all r⟩ := by
  cases h with
  | all ht h => exact ⟨rfl, _, _, ht, h, rfl⟩

theorem typeApp_inv (h : Reads environment σ S (.typeApp f τ) s) :
    ∃ b, TypeAt σ [] τ b ∧ Reads environment σ (some b :: S) f s := by
  cases h with
  | typeApp ht h => exact ⟨_, ht, h⟩

theorem typeLam_inv (h : Reads environment σ S (.typeLam t) s) :
    ∃ b S', S = some b :: S' ∧ Reads environment (b :: σ) S' t s := by
  cases h with
  | typeLam h => exact ⟨_, _, rfl, h⟩

theorem not_typeAll (h : Reads environment σ S (.typeAll p) s) : False := by cases h

private theorem types_injective {ts ts' : List (Simple d)} (h : ts.map some = ts'.map some) : ts = ts' :=
  List.map_injective_iff.mpr (Option.some_injective _) h

/-- **A term has one reading** at given types. -/
theorem unique (one : Reads environment σ S t s) : ∀ {b : Simple d} {s' : STerm environment Γ b},
    Reads environment σ S t s' → (⟨a, s⟩ : Σ a, STerm environment Γ a) = ⟨b, s'⟩ := by
  induction one with
  | var v =>
      intro b s' two
      obtain ⟨-, w, e, rfl⟩ := two.db_inv
      have same := varIdx_injective v w e
      cases same
      rfl
  | named c h =>
      intro b s' two
      obtain ⟨c', h', e, rfl⟩ := two.named_inv
      have same := c.same c' (h.trans h'.symm) (types_injective e)
      cases same
      rfl
  | prim c h =>
      intro b s' two
      obtain ⟨c', h', e, rfl⟩ := two.prim_inv
      have same := c.same c' (h.trans h'.symm) (types_injective e)
      cases same
      rfl
  | app _ _ ihf ihu =>
      intro b s' two
      obtain ⟨c, r, r', rfl, hf, hu⟩ := two.app_inv
      have same := ihf hf
      cases same
      have same := ihu hu
      cases same
      rfl
  | lam ht _ ih =>
      intro b s' two
      obtain ⟨S', c, c', r, e, ht', h, e'⟩ := two.lam_inv
      obtain rfl := push_injective e
      obtain rfl := ht.unique ht'
      have same := ih h
      cases same
      exact e'.symm
  | imp _ _ ihp ihq =>
      intro b s' two
      obtain ⟨-, r, r', hp, hq, e⟩ := two.imp_inv
      have same := ihp hp
      cases same
      have same := ihq hq
      cases same
      exact e.symm
  | all ht _ ih =>
      intro b s' two
      obtain ⟨-, c, r, ht', h, e⟩ := two.all_inv
      obtain rfl := ht.unique ht'
      have same := ih h
      cases same
      exact e.symm
  | typeApp ht _ ih =>
      intro b s' two
      obtain ⟨c, ht', h⟩ := two.typeApp_inv
      obtain rfl := ht.unique ht'
      exact ih h
  | typeLam _ ih =>
      intro b s' two
      obtain ⟨c, S', e, h⟩ := two.typeLam_inv
      cases e
      exact ih h

theorem unique_at (one : Reads environment σ S t s) {s' : STerm environment Γ a} (two : Reads environment σ S t s') :
    s = s' := by
  have same := one.unique two
  cases same
  rfl

end Reads

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
