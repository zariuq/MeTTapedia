module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Statements

/-!
# Readings are computed

`Reads` says which simply typed term a term of the kernel is, at simple types for its type variables. Here this term is
computed: `read?` returns it with its type, or nothing if the kernel's term has no reading (`read?_iff`). Types are read
in the same way (`typeAt?_iff`).

So the proposition of a known theorem can be looked up. `knownAt?` computes it from the name of the theorem and simple
types for its type variables (`knownAt?_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL
open BetaEtaConfluence (varIdx)

variable {d : Nat} {environment : Environment} {Γ : Ctx (Fin d ⊕ Nat)}

/-! ## Arguments -/

/-- The arguments behind the first one, if that one is a term. -/
def pop : Stack d → Option (Stack d)
  | [] => some []
  | none :: x :: S => some (x :: S)
  | _ => none

theorem pop_iff {S S' : Stack d} : pop S = some S' ↔ S = push S' := by
  rcases S with _ | ⟨_ | a, _ | ⟨x, S⟩⟩ <;> rcases S' with _ | ⟨y, S'⟩ <;> simp [pop, push]

/-- The arguments, if all of them are types. -/
def types? : Stack d → Option (List (Simple d))
  | [] => some []
  | some a :: S => (types? S).map (a :: ·)
  | none :: _ => none

theorem types?_iff {S : Stack d} : ∀ {ts : List (Simple d)}, types? S = some ts ↔ S = ts.map some := by
  induction S with
  | nil => intro ts; cases ts <;> simp [types?]
  | cons x S ih =>
      intro ts
      cases x <;> cases ts <;> simp [types?, ih, and_comm]

/-! ## Types -/

/-- The simple type that a type of the kernel is, with simple types for its type variables and for its quantifiers. -/
def typeAt? : Tp → List (Simple d) → Stack d → Option (Simple d)
  | .var i, σ, [] => σ[i]?
  | .prop, _, [] => some .prop
  | .base n, _, [] => some (.base (.inr n))
  | .arr x y, σ, S =>
      (typeAt? x σ []).bind fun a => (pop S).bind fun S' => (typeAt? y σ S').map fun b => a ⇒ b
  | .all y, σ, some a :: S => typeAt? y (a :: σ) S
  | _, _, _ => none

theorem typeAt?_iff {τ : Tp} : ∀ {σ : List (Simple d)} {S : Stack d} {a : Simple d},
    typeAt? τ σ S = some a ↔ TypeAt σ S τ a := by
  refine fun {σ S a} => ⟨?_, fun typed => ?_⟩
  · induction τ generalizing σ S a with
    | var i => cases S <;> simp only [typeAt?, reduceCtorEq, false_implies]; exact .var
    | prop => cases S <;> simp only [typeAt?, reduceCtorEq, false_implies]; rintro ⟨⟩; exact .prop
    | base n => cases S <;> simp only [typeAt?, reduceCtorEq, false_implies]; rintro ⟨⟩; exact .base
    | arr x y ihx ihy =>
        intro found
        simp only [typeAt?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
        obtain ⟨b, hx, S', popped, c, hy, rfl⟩ := found
        obtain rfl := pop_iff.mp popped
        exact .arr (ihx hx) (ihy hy)
    | all y ih =>
        rcases S with _ | ⟨_ | b, S⟩ <;> simp only [typeAt?, reduceCtorEq, false_implies]
        exact fun found => .all (ih found)
  · induction typed with
    | var found => exact found
    | prop | base => rfl
    | arr _ _ ihx ihy => simp [typeAt?, ihx, ihy, pop_iff.mpr rfl]
    | all _ ih => exact ih

/-! ## Variables and constants -/

/-- The variable with a number, and its type. -/
def variableAt? : (Γ : Ctx (Fin d ⊕ Nat)) → Nat → Option (Σ a, Var Γ a)
  | [], _ => none
  | _ :: _, 0 => some ⟨_, .vz⟩
  | _ :: Γ, i + 1 => (variableAt? Γ i).map fun v => ⟨v.1, .vs v.2⟩

theorem variableAt?_varIdx : ∀ {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (v : Var Γ a),
    variableAt? Γ (varIdx v) = some ⟨a, v⟩
  | _, _, .vz => rfl
  | _, _, .vs v => congrArg (Option.map _) (variableAt?_varIdx v)

theorem varIdx_of_variableAt? : ∀ {Γ : Ctx (Fin d ⊕ Nat)} {i : Nat} {v : Σ a, Var Γ a},
    variableAt? Γ i = some v → i = varIdx v.2
  | [], _, _, found => nomatch found
  | _ :: _, 0, _, found => by cases found; rfl
  | _ :: Γ, i + 1, _, found => by
      obtain ⟨v, below, rfl⟩ := Option.map_eq_some_iff.mp found
      exact congrArg (· + 1) (varIdx_of_variableAt? below)

/-- The constant with a given head, at the types to which it is applied. -/
def constant? (environment : Environment) (h : Head) (S : Stack d) : Option (Σ a : Simple d, Constant environment a) :=
  (h.type? environment).pbind fun τ declared => (types? S).bind fun ts =>
    (typeAt? τ [] (ts.map some)).pbind fun a typed => some ⟨a, h, τ, declared, ts, typeAt?_iff.mp typed⟩

theorem constant?_iff {h : Head} {S : Stack d} {c : Σ a : Simple d, Constant environment a} :
    constant? environment h S = some c ↔ c.2.head = h ∧ S = c.2.types.map some := by
  simp only [constant?, Option.pbind_eq_some_iff, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨τ, declared, ts, types, a, typed, same⟩
    cases same
    exact ⟨rfl, types?_iff.mp types⟩
  · obtain ⟨a, h', τ, declared, ts, typed⟩ := c
    rintro ⟨rfl, rfl⟩
    exact ⟨τ, declared, ts, types?_iff.mpr rfl, a, typeAt?_iff.mpr typed, rfl⟩

/-! ## Terms -/

/-- A term, if it is a proposition. -/
def proposition? : (Σ a, STerm environment Γ a) → Option (STerm environment Γ .prop)
  | ⟨.prop, s⟩ => some s
  | _ => none

theorem proposition?_iff {x : Σ a, STerm environment Γ a} {s : STerm environment Γ .prop} :
    proposition? x = some s ↔ x = ⟨.prop, s⟩ := by
  obtain ⟨_ | _ | _, x⟩ := x <;> simp [proposition?]

/-- The application of a term to another, if the types fit. -/
def applied? : (Σ a, STerm environment Γ a) → (Σ a, STerm environment Γ a) → Option (Σ a, STerm environment Γ a)
  | ⟨.arr a b, s⟩, ⟨a', r⟩ => if same : a' = a then some ⟨b, .app s (same ▸ r)⟩ else none
  | _, _ => none

theorem applied?_iff {x y z : Σ a, STerm environment Γ a} : applied? x y = some z ↔
    ∃ (a b : Simple d) (s : STerm environment Γ (a ⇒ b)) (r : STerm environment Γ a),
      x = ⟨a ⇒ b, s⟩ ∧ y = ⟨a, r⟩ ∧ z = ⟨b, .app s r⟩ := by
  constructor
  · obtain ⟨_ | _ | ⟨a, b⟩, s⟩ := x <;> simp only [applied?, reduceCtorEq, false_implies]
    split
    · rename_i same
      obtain ⟨_, r⟩ := y
      cases same
      rintro ⟨⟩
      exact ⟨_, b, s, r, rfl, rfl, rfl⟩
    · exact fun found => nomatch found
  · rintro ⟨a, b, s, r, rfl, rfl, rfl⟩
    simp [applied?]

/-- **The simply typed term that a term of the kernel is**, with its type. The simple types `σ` stand for the type
variables, and the term is applied to the arguments in the stack. -/
def read? (environment : Environment) :
    Tm → (Γ : Ctx (Fin d ⊕ Nat)) → List (Simple d) → Stack d → Option (Σ a, STerm environment Γ a)
  | .db i, Γ, _, [] => (variableAt? Γ i).map fun v => ⟨v.1, .var v.2⟩
  | .named n, _, _, S => (constant? environment (.named n) S).map fun c => ⟨c.1, .const c.2⟩
  | .prim i, _, _, S => (constant? environment (.prim i) S).map fun c => ⟨c.1, .const c.2⟩
  | .app f u, Γ, σ, S =>
      (read? environment f Γ σ (push S)).bind fun s => (read? environment u Γ σ []).bind fun r => applied? s r
  | .lam τ t, Γ, σ, S =>
      (typeAt? τ σ []).bind fun a => (pop S).bind fun S' =>
        (read? environment t (a :: Γ) σ S').map fun s => ⟨a ⇒ s.1, .lam s.2⟩
  | .imp p q, Γ, σ, [] =>
      ((read? environment p Γ σ []).bind proposition?).bind fun r =>
        ((read? environment q Γ σ []).bind proposition?).map fun s => ⟨.prop, .imp r s⟩
  | .all τ p, Γ, σ, [] =>
      (typeAt? τ σ []).bind fun a =>
        ((read? environment p (a :: Γ) σ []).bind proposition?).map fun s => ⟨.prop, .all s⟩
  | .typeApp f τ, Γ, σ, S => (typeAt? τ σ []).bind fun a => read? environment f Γ σ (some a :: S)
  | .typeLam t, Γ, σ, some a :: S => read? environment t Γ (a :: σ) S
  | _, _, _, _ => none

theorem reads_of_read? {t : Tm} : ∀ {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d}
    {s : Σ a, STerm environment Γ a}, read? environment t Γ σ S = some s → Reads environment σ S t s.2 := by
  induction t with
  | db i =>
      intro Γ σ S s
      cases S <;> simp only [read?, reduceCtorEq, false_implies, Option.map_eq_some_iff]
      rintro ⟨v, found, rfl⟩
      exact varIdx_of_variableAt? found ▸ .var v.2
  | named n =>
      intro Γ σ S s found
      obtain ⟨c, declared, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨head, rfl⟩ := constant?_iff.mp declared
      exact .named c.2 head
  | prim i =>
      intro Γ σ S s found
      obtain ⟨c, declared, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨head, rfl⟩ := constant?_iff.mp declared
      exact .prim c.2 head
  | app f u ihf ihu =>
      intro Γ σ S s found
      simp only [read?, Option.bind_eq_some_iff, applied?_iff] at found
      obtain ⟨_, first, _, second, _, _, _, _, rfl, rfl, rfl⟩ := found
      exact .app (ihf first) (ihu second)
  | lam τ t ih =>
      intro Γ σ S s found
      simp only [read?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨a, typed, S', popped, _, inner, rfl⟩ := found
      obtain rfl := pop_iff.mp popped
      exact .lam (typeAt?_iff.mp typed) (ih inner)
  | imp p q ihp ihq =>
      intro Γ σ S s
      cases S <;> simp only [read?, reduceCtorEq, false_implies, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        proposition?_iff]
      rintro ⟨_, ⟨_, first, rfl⟩, _, ⟨_, second, rfl⟩, rfl⟩
      exact .imp (ihp first) (ihq second)
  | all τ p ih =>
      intro Γ σ S s
      cases S <;> simp only [read?, reduceCtorEq, false_implies, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        proposition?_iff]
      rintro ⟨_, typed, _, ⟨_, inner, rfl⟩, rfl⟩
      exact .all (typeAt?_iff.mp typed) (ih inner)
  | typeApp f τ ih =>
      intro Γ σ S s found
      simp only [read?, Option.bind_eq_some_iff] at found
      obtain ⟨_, typed, inner⟩ := found
      exact .typeApp (typeAt?_iff.mp typed) (ih inner)
  | typeLam t ih =>
      intro Γ σ S s
      rcases S with _ | ⟨_ | a, S⟩ <;> simp only [read?, reduceCtorEq, false_implies]
      exact fun found => .typeLam (ih found)
  | typeAll => intro _ _ _ _ found; exact nomatch found

/-- **The function returns the reading of a term**, and nothing for a term that has none. -/
theorem read?_iff {t : Tm} {σ : List (Simple d)} {S : Stack d} {a : Simple d} {s : STerm environment Γ a} :
    read? environment t Γ σ S = some ⟨a, s⟩ ↔ Reads environment σ S t s := by
  refine ⟨reads_of_read?, fun reads => ?_⟩
  induction reads with
  | var v => simp [read?, variableAt?_varIdx]
  | named c head => exact Option.map_eq_some_iff.mpr ⟨⟨_, c⟩, constant?_iff.mpr ⟨head, rfl⟩, rfl⟩
  | prim c head => exact Option.map_eq_some_iff.mpr ⟨⟨_, c⟩, constant?_iff.mpr ⟨head, rfl⟩, rfl⟩
  | app _ _ ihf ihu => simp [read?, ihf, ihu, applied?]
  | lam typed _ ih => simp [read?, typeAt?_iff.mpr typed, pop_iff.mpr rfl, ih]
  | imp _ _ ihp ihq => simp [read?, ihp, ihq, proposition?]
  | all typed _ ih => simp [read?, typeAt?_iff.mpr typed, ih, proposition?]
  | typeApp typed _ ih => simp [read?, typeAt?_iff.mpr typed, ih]
  | typeLam _ ih => exact ih

/-! ## Known theorems -/

/-- What stands below `n` type quantifiers. -/
def belowTypes? : Nat → Tm → Option Tm
  | 0, p => some p
  | n + 1, .typeAll p => belowTypes? n p
  | _ + 1, _ => none

theorem belowTypes?_iff {q : Tm} : ∀ {n : Nat} {p : Tm}, belowTypes? n p = some q ↔ p = typeAlls n q
  | 0, p => by simp [belowTypes?, typeAlls]
  | n + 1, p => by cases p <;> simp [belowTypes?, typeAlls, belowTypes?_iff]

/-- **The proposition of a known theorem**, at simple types for its type variables. -/
def knownAt? (environment : Environment) (h : Name) (σ : List (Simple d)) :
    Option (ClosedTerm (Constant (d := d) environment) .prop) :=
  (environment.lookupKnown? h).bind fun p => (belowTypes? σ.length p).bind fun q =>
    (read? environment q [] σ []).bind proposition?

theorem knownAt?_iff {h : Name} {σ : List (Simple d)} {s : ClosedTerm (Constant (d := d) environment) .prop} :
    knownAt? environment h σ = some s ↔
      ∃ q, environment.lookupKnown? h = some (typeAlls σ.length q) ∧ Reads environment σ [] q s := by
  simp only [knownAt?, Option.bind_eq_some_iff, belowTypes?_iff, proposition?_iff]
  constructor
  · rintro ⟨_, found, q, rfl, _, reads, rfl⟩
    exact ⟨q, found, read?_iff.mp reads⟩
  · rintro ⟨q, found, reads⟩
    exact ⟨_, found, q, rfl, _, read?_iff.mpr reads, rfl⟩

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
