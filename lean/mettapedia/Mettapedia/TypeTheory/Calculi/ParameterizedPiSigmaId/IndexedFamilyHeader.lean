module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyFields

/-!
# Reading a uniform parameter block

The final part of a header binds typed indices, not parameters.
The level at the end of the telescope determines whether a field
can store a code for a type of the lowest universe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

variable {p n : ℕ}

theorem shift (p n : ℕ) : (p+1)+n = p+(n+1) := Nat.succ_add p n

def move {a b : ℕ} (e : a = b) (t : Term a) : Term b := e ▸ t

theorem back {a b : ℕ} (e : a = b) (e' : b = a) (t : Term a) : move e' (move e t) = t := by
  subst b; rfl


/-- The declarations identify the source binder as well as the
axis it denotes. Later index types may refer to a type parameter,
not to the values of previous coordinates. -/
inductive Column (Γ : Context p n) where
  | number
  | item (i : Fin n) (j : Fin p) (ok : Γ i = .parameter j)
  | sequence (i : Fin n) (j : Fin p) (ok : Γ i = .parameter j)

variable {Γ : Context p n}

def Column.domain : Column Γ → Domain Γ
  | .number => .nat
  | .item i j h => .parameter i j h
  | .sequence i j h => .sequence i j h

def Column.axis : Column Γ → Axis p
  | .number => .number
  | .item _ j _ => .item j
  | .sequence _ j _ => .sequence j

def Domain.column : Domain Γ → Option (Column Γ)
  | .nat => some .number
  | .parameter i j h => some (.item i j h)
  | .sequence i j h => some (.sequence i j h)
  | _ => none

inductive Telescope {p : ℕ} : {n : ℕ} → Context p n → Type
  | sort {n : ℕ} {Γ : Context p n} (level : ℕ) : Telescope Γ
  | more {n : ℕ} {Γ : Context p n} (a : Column Γ) (xs : Telescope (push Γ .other)) : Telescope Γ

def Telescope.raw : {n : ℕ} → {Γ : Context p n} → Telescope Γ → Term n
  | _,_,.sort l => .head l
  | _,_,.more a xs => .pi a.domain.raw xs.raw

def Telescope.axes : {n : ℕ} → {Γ : Context p n} → Telescope Γ → List (Axis p)
  | _,_,.sort _ => []
  | _,_,.more a xs => a.axis :: xs.axes

def Telescope.level : {n : ℕ} → {Γ : Context p n} → Telescope Γ → ℕ
  | _,_,.sort l => l
  | _,_,.more _ xs => xs.level

def telescope : {n : ℕ} → (Γ : Context p n) → Term n → Option (Telescope Γ)
  | _,_,.head l => some (.sort l)
  | _,Γ,.pi a t => do
    let d ← domain Γ a
    return .more (← d.column) (← telescope (push Γ .other) t)
  | _,_,_ => none

theorem telescope_exact (t : Telescope Γ) : telescope Γ t.raw = some t := by
  induction t with
  | sort => rfl
  | more a xs ih =>
    have back : a.domain.column = some a := by cases a <;> rfl
    simp [Telescope.raw,telescope,read_domain,back,ih]

theorem telescope_sound {t : Term n} {a : Telescope Γ}
    (ok : telescope Γ t = some a) : a.raw = t := by
  induction t with
  | head => cases ok; rfl
  | pi d t _ ih =>
    simp only [telescope,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨x,hx,c,hc,xs,hs,rfl⟩ := ok
    have e : c.domain = x := by cases x <;> first | contradiction | cases hc; rfl
    rw [Telescope.raw,e,written_domain hx,ih hs]
  | _ => contradiction

variable {axes : List (Axis p)}

def Domain.storesCode {Γ : Context p n} : Domain Γ → Bool
  | .codes => true
  | _ => false

def Argument.storesCode : {n : ℕ} → {Γ : Context p n} → {s : Slot p} →
    Argument axes Γ s → Bool
  | _,_,_,.plain d => d.storesCode
  | _,_,_,.recursive _ => false
  | _,_,_,.each d b => d.storesCode || b.storesCode
  | _,_,_,.pair a b => a.storesCode || b.storesCode

def Row.storesCode : {n : ℕ} → {Γ : Context p n} → Row axes Γ → Bool
  | _,_,.endAt _ => false
  | _,_,.bind a b => a.storesCode || b.storesCode

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
