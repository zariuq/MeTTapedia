module

public import Mettapedia.OSLF.Syntax.ProcAsBindingSignature
public import Mettapedia.OSLF.Syntax.BindingInstantiationNaturality

/-!
# Reading a datum and using it as a channel

One received datum can occur as data, as a channel or within a
quotation. A projection to names is partial. A quotation can still
see enclosing lexical binders but does not perform substitutions.

Each new local introduces a single variable. All its uses, including
the ones under quotations, refer to that variable. Earlier values move
by weakening, with their availability preserved.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene

abbrev D (Γ : Ctx psig) := Term psig Γ PSrt.dat
abbrev N (Γ : Ctx psig) := Term psig Γ PSrt.nm
abbrev P (Γ : Ctx psig) := Term psig Γ PSrt.pr
abbrev locals (n : ℕ) (Γ : Ctx psig) : Ctx psig := List.replicate n PSrt.dat ++ Γ

variable {Γ Δ : Ctx psig}

def nameOf (d : D Γ) : N Γ := .op .nameOf (.cons d .nil)
def nameD (n : N Γ) : D Γ := .op .nameD (.cons n .nil)

structure Valuation (Γ : Ctx psig) where
  data : ℕ → Option (D Γ)
  channel : ℕ → Option (N Γ)

structure Scope (Γ : Ctx psig) where
  active : Valuation Γ
  quoted : Valuation Γ

def Valuation.empty (Γ : Ctx psig) : Valuation Γ := ⟨fun _ => none,fun _ => none⟩
def Scope.empty (Γ : Ctx psig) : Scope Γ := ⟨.empty Γ,.empty Γ⟩
def Scope.seal (v : Scope Γ) : Scope Γ := ⟨v.quoted,v.quoted⟩

def Valuation.push (v : Valuation Γ) (x : ℕ) : Valuation (PSrt.dat :: Γ) where
  data y := if x = y then some (.var .zero) else (v.data y).map weaken
  channel y := if x = y then some (nameOf (.var .zero)) else (v.channel y).map weaken

def Scope.push (v : Scope Γ) (x : ℕ) : Scope (PSrt.dat :: Γ) :=
  ⟨v.active.push x,v.quoted.push x⟩

def Scope.under (v : Scope Γ) : (xs : List ℕ) → Scope (locals xs.length Γ)
  | [] => v
  | x :: xs => (v.under xs).push x

def Valuation.map (v : Valuation Γ) (σ : Sub psig Γ Δ) : Valuation Δ where
  data x := (v.data x).map (bind σ)
  channel x := (v.channel x).map (bind σ)

def Scope.map (v : Scope Γ) (σ : Sub psig Γ Δ) : Scope Δ :=
  ⟨v.active.map σ,v.quoted.map σ⟩

@[ext] theorem Valuation.ext {v w : Valuation Γ} (data : ∀ i, v.data i = w.data i)
    (channels : ∀ i, v.channel i = w.channel i) : v = w := by
  cases v; cases w
  congr
  · exact funext data
  · exact funext channels

theorem Valuation.map_push (v : Valuation Γ) (σ : Sub psig Γ Δ) (x : ℕ) :
    (v.push x).map (liftSub σ [PSrt.dat]) = (v.map σ).push x := by
  apply Valuation.ext <;> intro i
  · by_cases eq : x = i
    · subst i; simp only [map,push,↓reduceIte]; rfl
    · cases h : v.data i <;> simp [map,push,eq,h]
      exact bind_weaken _ σ
  · by_cases eq : x = i
    · subst i; simp only [map,push,↓reduceIte]; rfl
    · cases h : v.channel i <;> simp [map,push,eq,h]
      exact bind_weaken _ σ

theorem Scope.map_push (v : Scope Γ) (σ : Sub psig Γ Δ) (x : ℕ) :
    (v.push x).map (liftSub σ [PSrt.dat]) = (v.map σ).push x := by
  exact congrArg₂ Scope.mk (Valuation.map_push v.active σ x) (Valuation.map_push v.quoted σ x)

theorem Scope.map_under (v : Scope Γ) (σ : Sub psig Γ Δ) (xs : List ℕ) :
    (v.under xs).map (liftSub σ (List.replicate xs.length PSrt.dat)) = (v.map σ).under xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((v.under xs).push x).map (liftSub σ (PSrt.dat :: List.replicate xs.length PSrt.dat)) =
      ((v.map σ).under xs).push x
    rw [liftSub_cons σ PSrt.dat (List.replicate xs.length PSrt.dat)]
    exact (map_push _ _ x).trans (congrArg (fun w => Scope.push w x) ih)

def Valuation.name (v : Valuation Γ) : Name → Option (N Γ)
  | .var x => v.channel x
  | .free x => some (.op (.freeN x) .nil)
  | .fresh x => some (.op (.freshN x) .nil)

abbrev Ordinary (Γ : Ctx psig) (s : PSrt) (n : ℕ) :=
  Args psig (List.replicate n ([],s)) Γ

abbrev Row (Γ : Ctx psig) (s : PSrt) := Σ n, Ordinary Γ s n

def rowCons {s : PSrt} (t : Term psig Γ s) (r : Row Γ s) : Row Γ s :=
  ⟨r.1+1,.cons t r.2⟩

def row {s : PSrt} : List (Term psig Γ s) → Row Γ s
  | [] => ⟨0,.nil⟩
  | x :: xs => rowCons x (row xs)

def bindRow {s : PSrt} (σ : Sub psig Γ Δ) (r : Row Γ s) : Row Δ s :=
  ⟨r.1,bindArgs σ r.2⟩

theorem row_bind {s : PSrt} (σ : Sub psig Γ Δ) (vs : List (Term psig Γ s)) :
    bindRow σ (row vs) = row (vs.map (bind σ)) := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,row,row,← ih]
    rfl

def buildTuple (r : Row Γ .dat) : D Γ := .op (.tuple r.1) r.2
def buildParallel (r : Row Γ .pr) : P Γ := .op (.parallel r.1) r.2

def tuple (vs : List (D Γ)) : D Γ := buildTuple (row vs)
def parallel (vs : List (P Γ)) : P Γ := buildParallel (row vs)

mutual
def Valuation.value (v : Valuation Γ) : Data → Option (D Γ)
  | .var x => v.data x
  | .atom x => some (.op (.atomD x) .nil)
  | .name n => (v.name n).map nameD
  | .tuple ds => (v.values ds).map tuple
termination_by structural d => d

def Valuation.values (v : Valuation Γ) : List Data → Option (List (D Γ))
  | [] => some []
  | d :: ds => do
    let x ← v.value d
    let xs ← v.values ds
    return x :: xs
termination_by structural ds => ds
end

theorem Valuation.name_map (v : Valuation Γ) (σ : Sub psig Γ Δ) (n : Name) :
    (v.map σ).name n = (v.name n).map (bind σ) := by cases n <;> rfl

theorem tuple_bind (σ : Sub psig Γ Δ) (vs : List (D Γ)) :
    bind σ (tuple vs) = tuple (vs.map (bind σ)) :=
  congrArg buildTuple (row_bind σ vs)

theorem parallel_bind (σ : Sub psig Γ Δ) (vs : List (P Γ)) :
    bind σ (parallel vs) = parallel (vs.map (bind σ)) :=
  congrArg buildParallel (row_bind σ vs)

theorem nameD_bind (σ : Sub psig Γ Δ) (n : N Γ) :
    bind σ (nameD n) = nameD (bind σ n) := rfl

mutual
theorem Valuation.value_map (v : Valuation Γ) (σ : Sub psig Γ Δ) : ∀ d : Data,
    (v.map σ).value d = (v.value d).map (bind σ)
  | .atom _ | .var _ => rfl
  | .name n => by
    rw [value,value,name_map]
    cases v.name n <;> rfl
  | .tuple ds => by
    rw [value,value,values_map]
    cases v.values ds with
    | none => rfl
    | some vs => exact congrArg some (tuple_bind σ vs).symm
termination_by structural d => d

theorem Valuation.values_map (v : Valuation Γ) (σ : Sub psig Γ Δ) : ∀ ds : List Data,
    (v.map σ).values ds = (v.values ds).map (List.map (bind σ))
  | [] => rfl
  | d :: ds => by
    rw [values,values,value_map,values_map]
    cases v.value d <;> cases v.values ds <;> rfl
termination_by structural ds => ds
end

end Mettapedia.OSLF.Binding.ProcMigration
