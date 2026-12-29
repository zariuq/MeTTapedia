module

public import Mettapedia.OSLF.Syntax.CollectionInhabitants

/-!
# Empty collections, names in scope and positive arities

A collection may exist even when its elements have no closed realization.
A callback binds its own key, whereas a record of keys needs actual keys.
The unused ambient name in the last control has a different sort.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes.Inhabitation.Collections.Controls

open ContextualRootEvents.Inhabitation

inductive ItemSort where
  | key | other | keys | callbacks | package
  deriving DecidableEq

inductive BaseOp : ItemSort → Type where
  | pair : BaseOp .package

abbrev base : Signature where
  Srt := ItemSort
  Op := BaseOp
  arity op := match op with
    | .pair => [([], .keys), ([], .callbacks)]

def baseTable : Catalogue base where
  sorts := [.key, .other, .keys, .callbacks, .package]
  covers s := by cases s <;> decide
  operators _
    | .package => [.pair]
    | _ => []
  sufficient _ _ _ op := by
    cases op
    exact ⟨.pair, List.mem_cons_self, Set.Subset.rfl⟩

inductive Container : ItemSort → Type where
  | batch : Container .keys
  | log : Container .keys
  | functions : Container .callbacks

abbrev family : Collections base where
  Kind := Container
  field k := match k with
    | .batch => ([], .key)
    | .log => ([], .key)
    | .functions => ([.key], .key)

def seed : (s : ItemSort) → Option (Container s)
  | .keys => some .batch
  | .callbacks => some .functions
  | _ => none

def basis : Catalogue family.extension :=
  family.catalogue baseTable seed (by
    intro s k
    cases k <;> rfl)

theorem no_keys : (term basis [] .key).isSome = false := by decide
theorem unrelated_name : (term basis [.other] .key).isSome = false := by decide
theorem with_key : (term basis [.other, .key] .key).isSome = true := by decide
theorem package_ready : (term basis [] .package).isSome = true := by decide

/-- Only one empty constructor was retained at this sort. The other
family and all its positive arities are still present in the language. -/
theorem one_choice (P : Policy family.extension) :
    basis.operators P .keys = [.inr (.batch, 0)] := rfl

theorem empty_log : (family.form .log basis [] 0).isSome = true := by decide

theorem positive_needs_key (n : ℕ) :
    (family.form .log basis [] (n + 1)).isSome = false := by
  rw [form, Option.isSome_map]
  exact no_keys

theorem positive_with_key (n : ℕ) :
    (family.form .log basis [.other, .key] (n + 1)).isSome = true := by
  rw [form, Option.isSome_map]
  exact with_key

theorem callback_valued (n : ℕ) :
    (family.form .functions basis [] n).isSome = true := by
  exact (family.form_exact .functions basis n).mpr ⟨family.repeated .functions (.var .zero) n⟩

theorem infinitely_many_callbacks : Infinite (Term family.extension [] .callbacks) :=
  Infinite.of_injective _ (family.pack_injective (Γ := []) .functions (.var .zero))

theorem zero_does_not_cover_members :
    ¬ ∀ n : ℕ, Nonempty (Args family.extension (family.extension.arity (.inr (.log, n))) []) := by
  intro all
  have yes := (family.form_exact .log basis 1).mpr (all 1)
  exact Bool.false_ne_true ((positive_needs_key 0).symm.trans yes)

end Mettapedia.OSLF.Binding.FieldScopes.Inhabitation.Collections.Controls
