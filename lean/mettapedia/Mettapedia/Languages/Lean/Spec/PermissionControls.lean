module

public import Mettapedia.Languages.Lean.Spec.InferencePermission
public import Mettapedia.Languages.Lean.Spec.MinimumPermission
public import Mettapedia.Languages.Lean.Spec.PermissionCosts
public import Mettapedia.Languages.Lean.Spec.SourceAdmissionControls

/-!
# Permission examples at the boundary between missing and refused

The same name may be presented at another mode on another branch.
An extension cannot erase the mark of a name already present.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Permission.Examples

open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Machines.ReadOnlyQuery.Requirements
open Controls (head tail block)

def U : Expr := .sort (.succ .zero)
def v : Expr := .sort .zero

def table (s : DefinitionSafety) : Env :=
  Env.ofInfos [.defnInfo `key 0 U v s]

def keys : List Name := [`later, `key, `later]

theorem direct :
    resolve (table .partial) .safe [`key] = .blocked ∧
    resolve (table .partial) .partial [`key] = .ready ∧
    resolve (table .unsafe) .partial [`key] = .blocked ∧
    resolve (table .unsafe) .unsafe [`key] = .ready := by
  decide +kernel

/-- On seeing a hole, continue to look for obstructions. -/
theorem later_conflict :
    resolve (table .safe) .safe keys = .pending ∧
    resolve (table .partial) .safe keys = .blocked ∧
    resolve (table .partial) .partial keys = .pending := by
  decide +kernel

theorem same_bound_different_future :
    bound (table .safe) keys = bound (table .partial) keys ∧
    resolve (table .safe) .safe keys ≠ resolve (table .partial) .safe keys := by
  decide +kernel

theorem branch_is_not_extension : ¬ (table .safe).LE (table .partial) := by
  intro more
  have wrong := more.lookup (c := `key) (ci := .defnInfo `key 0 U v .safe) (by rfl)
  have hit : (table .partial).lookup `key = some (.defnInfo `key 0 U v .partial) := by rfl
  rw [hit] at wrong
  cases wrong

/-- Both distinct holes have to be checked for a possible forbidden
entry at ordinary permission. At full permission either missing entry
is enough to establish that the answer is still pending. -/
theorem two_or_one :
    minimumReads Env.empty Env.empty .safe keys = 2 ∧
    minimumReads Env.empty Env.empty .partial keys = 2 ∧
    minimumReads Env.empty Env.empty .unsafe keys = 1 ∧
    minimumReads (table .unsafe) (table .unsafe) .safe keys = 0 := by
  have miss (s) : resolve Env.empty s keys = .pending := by
    cases s <;> decide +kernel
  have stop : resolve (table .unsafe) .safe keys = .blocked := by decide +kernel
  simp only [minimumReads, miss, stop]
  simp [holes, Env.empty, keys, List.dedup_cons_of_mem]

def discarded : Expr := .letE U (.const `key []) v

theorem discard_checked :
    infer true (table .partial) 0 .safe 3 [] discarded = none ∧
    infer true (table .partial) 0 .partial 3 [] discarded = some U ∧
    infer true (table .partial) 0 .unsafe 3 [] discarded = some U := by
  decide +kernel

theorem binder_and_label :
    raw (table .partial) (.lam `key (.sort .zero) (.bvar 0) .default) = 0 ∧
    raw (table .partial) (.proj `key 0 (.bvar 0)) = 0 ∧
    raw (table .partial) (.proj `key 0 (.const `key [])) = 1 ∧
    raw (table .partial) (.lam `x (.const `key []) (.bvar 0) .default) = 1 := by
  decide +kernel

theorem obligation :
    ordinary Env.empty (.defnDecl head) = some 3 ∧
    ordinary Env.empty (.defnDecl tail) = some 0 ∧
    ordinary Env.empty block = none ∧
    ordinary Env.empty (.opaqueDecl {
      name := `x, levelParams := [], isUnsafe := true,
      type := .sort (.succ .zero), value := .const `key []}) = some 3 ∧
    ordinary Env.empty (.axiomDecl {
      name := `x, levelParams := [], isUnsafe := true,
      type := .const `key []}) = none := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.Source.Permission.Examples
