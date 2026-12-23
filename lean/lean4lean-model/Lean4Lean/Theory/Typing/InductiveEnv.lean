module

public import Lean4Lean.Theory.Typing.Lemmas
public import Lean4Lean.Theory.Typing.Telescope

@[expose] public section

/-!
# Declaring lists of constants and rules

The environment an inductive block is declared into grows by lists of constants, each typed in
the environment before the list, and by lists of rules, each well formed in the environment
before the list.
-/

namespace Lean4Lean
namespace VEnv

theorem addConstList_le : ∀ {env env' : VEnv} {cs : List (Name × VConstant)},
    env.addConstList cs = some env' → env ≤ env'
  | _, _, [], h => by cases h; exact .rfl
  | env, env', c :: cs, h => by
    simp only [addConstList, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨env1, h1, h2⟩ := h
    exact (addConst_le h1).trans (addConstList_le (cs := cs) h2)

theorem addConstList_ordered : ∀ {env env' : VEnv} {cs : List (Name × VConstant)},
    Ordered env → (∀ c ∈ cs, c.2.WF env) → env.addConstList cs = some env' → Ordered env'
  | _, _, [], h, _, e => by cases e; exact h
  | env, env', c :: cs, h, hw, e => by
    simp only [addConstList, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨env1, h1, h2⟩ := e
    refine addConstList_ordered (cs := cs) (.const h (hw _ (.head _)) h1) (fun c' hc => ?_) h2
    exact (hw c' (.tail _ hc)).mono (addConst_le h1)

theorem addConstList_mem : ∀ {env env' : VEnv} {cs : List (Name × VConstant)},
    env.addConstList cs = some env' → ∀ c ∈ cs, env'.constants c.1 = some c.2
  | _, _, [], _, _, hc => nomatch hc
  | env, env', c :: cs, e, c', hc => by
    simp only [addConstList, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨env1, h1, h2⟩ := e
    cases hc with
    | head => exact (addConstList_le (cs := cs) h2).constants (addConst_self h1)
    | tail _ hc => exact addConstList_mem (cs := cs) h2 c' hc

theorem foldl_addDefEq_le {env : VEnv} {dfs : List VDefEq} : env ≤ dfs.foldl addDefEq env := by
  induction dfs generalizing env with
  | nil => exact .rfl
  | cons df dfs ih => exact addDefEq_le.trans ih

theorem foldl_addDefEq_mem {env : VEnv} {dfs : List VDefEq} {df} (h : df ∈ dfs) :
    (dfs.foldl addDefEq env).defeqs df := by
  induction dfs generalizing env with
  | nil => cases h
  | cons d dfs ih =>
    cases h with
    | head => exact (foldl_addDefEq_le (env := env.addDefEq df) (dfs := dfs)).defeqs addDefEq_self
    | tail _ h => exact ih h

theorem foldl_addDefEq_ordered {env : VEnv} {dfs : List VDefEq} (h : Ordered env)
    (hw : ∀ df ∈ dfs, df.WF env) : Ordered (dfs.foldl addDefEq env) := by
  induction dfs generalizing env with
  | nil => exact h
  | cons df dfs ih =>
    exact ih (.defeq h (hw df (.head _))) fun df' hd => (hw df' (.tail _ hd)).mono addDefEq_le

end VEnv
end Lean4Lean
