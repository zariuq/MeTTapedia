module

public import Mettapedia.Machines.UnboundSubtermSubstitution
public import Mettapedia.Machines.VariableInventory

/-!
# Enumerating free variables under a fixed substitution

A variable can stand for a constructor with several free variables.
Following bindings during a left-to-right walk therefore requires
expanding the image at the position of the name. Taking the inventory
of the source first can give a different result.

A finite derivation of the substitution bounds the depth of the walk.
No assumption is needed about unrelated bindings. The separate graph
semantics determines where to close a cycle when no such derivation exists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedVariableRead

open UnboundSubtermSubstitution VariableInventory

variable {V A : Type} [DecidableEq V]

/-- A payload is the original free variable at its first occurrence. -/
def leaves : Term V A → List (Entry V (Term V A))
  | .literal _ => []
  | .var v => [(v, .var v)]
  | .pair l r => leaves l ++ leaves r

abbrev Names (V A : Type) := State V (Term V A)

/-- Read the binding at each encountered name. Only an unbound name
enters the inventory. No intermediate substituted constructor is built. -/
def visit (env : Environment V A) : Nat → Term V A → Names V A → Option (Names V A)
  | 0, _, _ => none
  | _ + 1, .literal _, acc => some acc
  | n + 1, .var v, acc =>
    match env v with
    | none => some (VariableInventory.insert acc (v, .var v))
    | some t => visit env n t acc
  | n + 1, .pair l r, acc => do
    let left ← visit env n l acc
    visit env n r left

variable {env : Environment V A} {t image : Term V A}

theorem visit_image (h : Rewrites env t image) :
    ∃ bound, ∀ n ≥ bound, ∀ acc,
      visit env n t acc = some (build (leaves image) acc) := by
  induction h with
  | literal =>
    refine ⟨1, fun n hn acc => ?_⟩
    cases n with
    | zero => cases hn
    | succ => rfl
  | free absent =>
    refine ⟨1, fun n hn acc => ?_⟩
    cases n with
    | zero => cases hn
    | succ => simp [visit, absent, leaves, build]
  | bound found _ ih =>
    obtain ⟨b, enough⟩ := ih
    refine ⟨b + 1, fun n hn acc => ?_⟩
    cases n with
    | zero => cases hn
    | succ k => simp [visit, found, enough k (Nat.le_of_succ_le_succ hn)]
  | pair _ _ left right =>
    obtain ⟨a, hl⟩ := left
    obtain ⟨b, hr⟩ := right
    refine ⟨max a b + 1, fun n hn acc => ?_⟩
    cases n with
    | zero => cases hn
    | succ k =>
      obtain ⟨ha,hb⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ hn)
      simp [visit, hl k ha, hr k hb, leaves, build, List.foldl_append]

/-- Equality of ordered lists includes the payloads and distinguishes
the order of two distinct free variables. -/
theorem first_names (h : Rewrites env t image) (proposal : V → Option Nat) :
    ∃ bound, ∀ n ≥ bound, (visit env n t (reset proposal)).map State.entries =
      some (firstOccurrences [] (leaves image)) := by
  obtain ⟨bound, enough⟩ := visit_image h
  exact ⟨bound, fun n hn => by rw [enough n hn, Option.map_some, build_from_reset]⟩

theorem retains (acc : Names V A) (valid : acc.Valid)
    (xs : List (Entry V (Term V A))) (v : V) :
    v ∈ (build xs acc).entries.map Prod.fst ↔
      v ∈ acc.entries.map Prod.fst ∨ v ∈ xs.map Prod.fst := by
  rw [build_firstOccurrences xs acc valid, List.map_append, List.mem_append,
      mem_firstOccurrences_keys]
  by_cases old : v ∈ acc.entries.map Prod.fst <;> simp [old]

theorem saturated (acc : Names V A) (valid : acc.Valid)
    (xs : List (Entry V (Term V A)))
    (seen : ∀ x ∈ xs, x.1 ∈ acc.entries.map Prod.fst) :
    build xs acc = acc := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨e, found⟩ := indexed_complete valid.2 (seen x List.mem_cons_self)
    have same : VariableInventory.insert acc x = acc := by
      simp [VariableInventory.insert, found]
    change build xs (VariableInventory.insert acc x) = acc
    rw [same]
    exact ih fun y hy => seen y (List.mem_cons_of_mem _ hy)

/-- If two occurrences have the same resolved subterm, finishing the
first makes re-expanding the second unnecessary, even with other
observations between them. The environment is fixed for this walk. -/
theorem skip_finished (acc : Names V A) (valid : acc.Valid)
    (between : List (Entry V (Term V A))) (h : Rewrites env t image) :
    ∃ bound, ∀ n ≥ bound,
      let after := build between (build (leaves image) acc)
      visit env n t after = some after := by
  obtain ⟨b, enough⟩ := visit_image h
  refine ⟨b, fun n hn => ?_⟩
  have v := build_valid (leaves image) acc valid
  dsimp only
  rw [enough n hn, saturated _ (build_valid between _ v)]
  intro x hx
  exact (retains _ v between _).mpr (.inl
    ((retains acc valid (leaves image) _).mpr (.inr (List.mem_map_of_mem hx))))

theorem closed_read (h : Rewrites env t image) (closed : leaves image = []) :
    ∃ bound, ∀ n ≥ bound, ∀ acc, visit env n t acc = some acc := by
  obtain ⟨b, enough⟩ := visit_image h
  exact ⟨b, fun n hn acc => by rw [enough n hn, closed]; rfl⟩

def exampleEnv : Environment Nat Nat
  | 0 => some (.pair (.var 3) (.var 2))
  | 1 => some (.var 3)
  | _ => none

def subject : Term Nat Nat := .pair (.var 0) (.pair (.var 1) (.var 2))

theorem alias_order :
    (visit exampleEnv 4 subject (reset fun _ => none)).map
      (fun state => state.entries.map Prod.fst) = some [3,2] := by decide

theorem raw_names_differ :
    (firstOccurrences [] (leaves subject)).map Prod.fst = [0,1,2] ∧
    (firstOccurrences [] (leaves subject)).map Prod.fst ≠ [3,2] := by decide

theorem cyclic_read_needs_graph (n : Nat) (acc : Names Nat Nat) :
    visit (fun v => some (.var v)) n (.var 0) acc = none := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [visit] using ih

end Mettapedia.Machines.OrderedVariableRead
