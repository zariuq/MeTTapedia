module

public import Mettapedia.Logic.LP.VariantMatching
public import Mettapedia.Util.IncrementalNameAlignment

/-! # One variant substitution for all fields and all earlier observations
Use the existing structural variant matcher to collect obligations. Keep
field boundaries: moving a value between the caller and its environment
must not pass just because their concatenations coincide. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Logic.LP.IncrementalVariantMatching
open Mettapedia.Util.IncrementalNameAlignment
open UnificationRenaming (rename)
variable {σ : LPSignature} [DecidableEq σ.functionSymbols] [DecidableEq σ.constants]

abbrev Fields (σ : LPSignature) := List (List (Term σ))
def act (p : Equiv.Perm σ.vars) (xs : Fields σ) := xs.map (List.map (rename p))

def requirements : Fields σ → Fields σ → Option (Links σ.vars)
  | [],[] => some []
  | a::xs,b::ys => do
    let here ← VariantMatching.collect a b
    let later ← requirements xs ys
    return here ++ later
  | _,_ => none

theorem forces (xs ys : Fields σ) (r : Links σ.vars) (got : requirements xs ys = some r)
    (p : Equiv.Perm σ.vars) : Obeys p r ↔ act p xs = ys := by
  induction xs generalizing ys r with
  | nil => cases ys <;> simp [requirements] at got; subst r; simp [act,Obeys]
  | cons a xs ih =>
    cases ys with
    | nil => cases got
    | cons b ys =>
      cases h : VariantMatching.collect a b <;> cases t : requirements xs ys <;> simp [requirements,h,t] at got
      subst r
      rename_i head tail
      have here : Obeys p head ↔ a.map (rename p) = b := by
        constructor
        · exact VariantMatching.collect_sound a b head h p
        · intro same
          obtain ⟨ps,other,agree⟩ := VariantMatching.collect_complete a b p same
          cases h.symm.trans other
          exact agree
      simp only [act,List.map_cons,List.cons.injEq]
      rw [← here]
      change _ ↔ Obeys p head ∧ act p xs = ys
      rw [← ih _ _ t]
      simp only [Obeys,List.mem_append]
      constructor
      · intro all
        exact ⟨fun a b h => all a b (.inl h),fun a b h => all a b (.inr h)⟩
      · rintro ⟨left,right⟩ a b (h|h)
        · exact left a b h
        · exact right a b h

theorem collect_of_action (xs : Fields σ) (p : Equiv.Perm σ.vars) :
    (requirements xs (act p xs)).isSome := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ps,h,_⟩ := VariantMatching.collect_complete a (a.map (rename p)) p rfl
    obtain ⟨rs,t⟩ := Option.isSome_iff_exists.mp ih
    simp [requirements,act,h] at t ⊢
    rw [t]; rfl

variable [DecidableEq σ.vars] [Hashable σ.vars]

def check (h : Table σ.vars) (xs ys : Fields σ) : Option (Table σ.vars) :=
  (requirements xs ys).bind (extend h)

theorem exact_check {h : Table σ.vars} {prior : Links σ.vars} (cert : Represents h prior) (xs ys : Fields σ) :
    (check h xs ys).isSome = true ↔ ∃ p : Equiv.Perm σ.vars, Obeys p prior ∧ act p xs = ys := by
  cases got : requirements xs ys with
  | none =>
    simp [check,got]
    intro p _ same
    have := collect_of_action xs p
    rw [same,got] at this; cases this
  | some r =>
    simp only [check,got,Option.bind_some,exact_extension cert]
    exact exists_congr fun p => and_congr_right (fun _ => forces _ _ _ got p)

theorem extended {h h' : Table σ.vars} {prior : Links σ.vars} (cert : Represents h prior) {xs ys : Fields σ}
    (ok : check h xs ys = some h') :
    ∃ r, Represents h' (r ++ prior) ∧ ∀ p : Equiv.Perm σ.vars, Obeys p r ↔ act p xs = ys := by
  cases got : requirements xs ys with
  | none => simp [check,got] at ok
  | some r => exact ⟨r,extend_sound cert _ (by simpa [check,got] using ok),forces xs ys r got⟩

end Mettapedia.Logic.LP.IncrementalVariantMatching

