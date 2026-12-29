module

public import Mettapedia.OSLF.Syntax.ProcSubstitution
public import Mettapedia.OSLF.Syntax.FiniteAssignment

/-!
# Input requirements of a process

Each variable can have two uses in each of two scopes. A requirement
for a channel survives even if the datum with the same spelling is
available. A lexical binder discharges all uses of its variable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


inductive Use where
  | datum | channel | quotedDatum | quotedChannel
  deriving DecidableEq, Repr

abbrev Request := Use × ℕ

def inputSort : Request → PSrt
  | (.datum,_) | (.quotedDatum,_) => .dat
  | (.channel,_) | (.quotedChannel,_) => .nm

def freeze : Request → Request
  | (.datum,x) | (.quotedDatum,x) => (.quotedDatum,x)
  | (.channel,x) | (.quotedChannel,x) => (.quotedChannel,x)

variable {Γ Δ : Ctx psig}

def Scope.get (v : Scope Γ) : (i : Request) → Option (Term psig Γ (inputSort i))
  | (.datum,x) => v.active.data x
  | (.channel,x) => v.active.channel x
  | (.quotedDatum,x) => v.quoted.data x
  | (.quotedChannel,x) => v.quoted.channel x

theorem Scope.get_map (v : Scope Γ) (σ : Sub psig Γ Δ) (i : Request) :
    (v.map σ).get i = (v.get i).map (bind σ) := by
  obtain ⟨k,x⟩ := i; cases k <;> rfl

theorem Scope.present_under (v : Scope Γ) (xs : List ℕ) (i : Request) :
    ((v.under xs).get i).isSome ↔ i.2 ∈ xs ∨ (v.get i).isSome := by
  induction xs with
  | nil => simp [under]
  | cons x xs ih =>
    rw [under,List.mem_cons,or_assoc,← ih]
    obtain ⟨k,y⟩ := i
    by_cases h : x = y
    · subst y; cases k <;> simp [push,get,Valuation.push] <;> rfl
    · cases k <;> simp [push,get,Valuation.push,h,Ne.symm h] <;> exact Option.isSome_map

theorem Scope.agree_under (v w : Scope Γ) (xs : List ℕ) (i : Request)
    (h : i.2 ∉ xs → v.get i = w.get i) :
    (v.under xs).get i = (w.under xs).get i := by
  induction xs with
  | nil => exact h (by simp)
  | cons x xs ih =>
    rw [under,under]
    obtain ⟨k,y⟩ := i
    by_cases eq : x = y
    · subst y; cases k <;> simp [push,get,Valuation.push] <;> rfl
    · have old := ih (fun hy => h (by simp [Ne.symm eq,hy]))
      cases k <;> simp only [get,push,Valuation.push,ite_eq_right eq] at old ⊢ <;> rw [old]

def external (xs : List ℕ) (ks : List Request) : List Request :=
  ks.filter fun k => k.2 ∉ xs

theorem mem_external {i : Request} {xs : List ℕ} {ks : List Request} :
    i ∈ external xs ks ↔ i ∈ ks ∧ i.2 ∉ xs := by simp [external]

variable {α β γ : Type} {ks ls : List Request}

/-- Every listed input is necessary for success. Together these inputs
determine the whole result, including failure. -/
structure Reads (ks : List Request) (f : Scope Γ → Option α) : Prop where
  needs : ∀ {v}, (f v).isSome → ∀ i ∈ ks, (Scope.get v i).isSome
  same : ∀ {v w : Scope Γ}, (∀ i ∈ ks, v.get i = w.get i) → f v = f w

variable {f : Scope Γ → Option α} {g : Scope Γ → Option β}

theorem Reads.fixed (x : Option α) : Reads (Γ := Γ) [] (fun _ => x) :=
  ⟨by simp,fun _ => rfl⟩

theorem Reads.fail (ks : List Request) : Reads (Γ := Γ) ks (fun _ => (none : Option α)) :=
  ⟨by simp,fun _ => rfl⟩

theorem Reads.one (i : Request) : Reads (Γ := Γ) [i] (fun v => v.get i) := by
  constructor
  · intro v h j eq
    obtain rfl := List.mem_singleton.mp eq
    exact h
  · exact fun h => h _ (by simp)

theorem Reads.map (r : Reads ks f) (j : α → β) : Reads ks (fun v => (f v).map j) where
  needs h := r.needs (by simpa using h)
  same h := congrArg (Option.map j) (r.same h)

theorem Reads.pair (r : Reads ks f) (t : Reads ls g) (j : α → β → Option γ) :
    Reads (ks ++ ls) (fun v => do
      let x ← f v
      let y ← g v
      j x y) where
  needs := by
    intro v h i hi
    have left : (f v).isSome := by
      cases hf : f v with
      | none => simp [hf] at h
      | some => rfl
    have right : (g v).isSome := by
      cases eq : g v with
      | none => cases hf : f v <;> simp [eq,hf] at h
      | some => rfl
    exact (List.mem_append.mp hi).elim (r.needs left i) (t.needs right i)
  same := by
    intro v w h
    rw [r.same (fun i hi => h i (List.mem_append_left _ hi)),
      t.same (fun i hi => h i (List.mem_append_right _ hi))]

theorem Reads.under (xs : List ℕ) {g : Scope (locals xs.length Γ) → Option α}
    (r : Reads ks g) : Reads (external xs ks) (fun v => g (v.under xs)) where
  needs := by
    intro v h i hi
    obtain ⟨hit,free⟩ := mem_external.mp hi
    exact ((v.present_under xs i).mp (r.needs h i hit)).resolve_left free
  same := by
    intro v w h
    apply r.same
    exact fun i hi => v.agree_under w xs i (fun free => h i (mem_external.mpr ⟨hi,free⟩))

theorem Reads.seal (r : Reads ks f) : Reads (ks.map freeze) (fun v => f v.seal) where
  needs := by
    intro v h i hi
    obtain ⟨⟨k,x⟩,mem,rfl⟩ := List.mem_map.mp hi
    have ok := r.needs h (k,x) mem
    cases k <;> exact ok
  same := by
    intro v w h
    apply r.same
    rintro ⟨k,x⟩ mem
    have eq := h _ (List.mem_map.mpr ⟨(k,x),mem,rfl⟩)
    cases k <;> exact eq

end Mettapedia.OSLF.Binding.ProcMigration
