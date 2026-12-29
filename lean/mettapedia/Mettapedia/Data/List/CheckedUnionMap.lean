module

public import Mettapedia.Data.List.CheckedUnion

/-!
# Refining the names in a checked union

An embedding preserving admissible pairs can make an old refusal
admissible. It cannot change order or duplicate elimination on a success.
-/

@[expose] public section
set_option autoImplicit false

namespace List
universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {p : α → α → Bool} {q : β → β → Bool} (f : α → β)
    (inj : Function.Injective f) (preserve : ∀ a b, p a b → q (f a) (f b))

include inj preserve
theorem insertCompatible?_map {x : α} {xs ys : List α}
    (ok : insertCompatible? p x xs = some ys) :
    insertCompatible? q (f x) (xs.map f) = some (ys.map f) := by
  induction xs generalizing ys with
  | nil =>
    simp [insertCompatible?] at ok
    simp [← ok, insertCompatible?]
  | cons a xs ih =>
    by_cases same : x = a
    · simp [insertCompatible?, same] at ok
      simp [insertCompatible?, same, ← ok]
    · cases h : p a x with
      | false => simp [insertCompatible?, same, h] at ok
      | true =>
        cases next : insertCompatible? p x xs with
        | none => simp [insertCompatible?, same, h, next] at ok
        | some zs =>
          simp [insertCompatible?, same, h, next] at ok
          simp [insertCompatible?, inj.eq_iff, same, preserve _ _ h, ih next, ← ok]

theorem unionCompatible?_map {xs ys zs : List α}
    (ok : unionCompatible? p xs ys = some zs) :
    unionCompatible? q (xs.map f) (ys.map f) = some (zs.map f) := by
  induction ys generalizing xs with
  | nil =>
    simp [unionCompatible?] at ok
    rw [ok]
    rfl
  | cons a ys ih =>
    cases h : insertCompatible? p a xs with
    | none => simp [unionCompatible?, h] at ok
    | some next =>
      simp only [unionCompatible?, h] at ok
      rw [List.map_cons, unionCompatible?, insertCompatible?_map f inj preserve h]
      exact ih ok

end List
