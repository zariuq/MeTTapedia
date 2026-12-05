/-!
# Moded shared logic variables, Miller eigenvariable scope, and goal suspension

This module formalizes Focus component 4 of declarative control:
moded logic resolution with shared existential variables, clause freshening,
occurs check, Miller quantifier-level eigenvariable non-escape with compound
level lowering, and `in`/`ground` goal suspension with honest 4-valued verdicts
(`proved`, `refuted`, `floundered`, `unknown`).

## Main results

* `Term.RespectsLevel`, `Term.WellLeveled`, `ScopeValid`, `GroundValuation`:
  semantic scope discipline forbidding any logic variable at quantifier level
  `lvl` from receiving an eigenvariable at level `> lvl`, directly or indirectly
  through a higher-level logic variable.
* `unify`: fuel-free Martelli–Montanari unification with occurs check and
  compound level lowering (when binding `(id, lvl) := t`, every unbound logic
  variable `(id2, lvl2)` occurring in `t` with `lvl2 > lvl` is lowered to a
  fresh variable at level `lvl`, closing indirect compound escape such as
  `∃X ∀a ∃Y. X = Wrap(Y) ∧ Y = a`).
* `unify_sound`: every returned unifier equalizes the input terms, extends the
  input substitution, preserves idempotence, and preserves `ScopeValid`.
* `unify_complete` & `no_ground_scopeValid_unifier_of_unify_none`: if any
  `GroundValuation` models `s` and equalizes the input terms, `unify` succeeds
  with a more general unifier; hence `unify = none` proves no scope-valid
  ground unifier exists.
* `solve_proved_sound`, `solve_refuted_sound`, `solve_floundered_sound`:
  soundness of moded suspending 4-valued resolution against declarative scoped
  derivability (`GroundDerives`), with universal instantiation over all
  locally-closed ground terms (`GroundDerives.forallGoal_inst_ground`),
  independent of goal scheduling order.
* `resolveGuarded_floundered_no_premature_otherwise`,
  `resolveGuarded_unknown_no_premature_otherwise`,
  `resolveGuarded_otherwise_requires_refutation`: guarded resolution dispatch
  advances to `otherwise` only upon definite refutation.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ModedLogic

/-! ## Small finite-set helpers over a pure core-Lean `dedup` -/

private def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedup as else a :: dedup as

private theorem mem_dedup_iff {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x : α}, x ∈ dedup l ↔ x ∈ l
  | [], _ => by simp [dedup]
  | a :: as, x => by
      simp only [dedup]
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte, mem_dedup_iff, List.mem_cons]
        constructor
        · intro hx; exact .inr hx
        · rintro (rfl | hx); exact ha; exact hx
      · simp only [ha, ↓reduceIte, List.mem_cons, mem_dedup_iff]

private theorem nodup_dedup {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedup l).Nodup
  | [] => List.nodup_nil
  | a :: as => by
      simp only [dedup]
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte]; exact nodup_dedup as
      · simp only [ha, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨fun h => ha (mem_dedup_iff.mp h), nodup_dedup as⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l2, hnd, hsub => by
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      have hain : a ∈ l2 := hsub a (List.mem_cons_self ..)
      have hsub' : ∀ x ∈ as, x ∈ l2.erase a := fun x hx => by
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have ih := nodup_length_le_of_subset hnd' hsub'
      have hlen : (l2.erase a).length + 1 = l2.length := by
        rw [List.length_erase_of_mem hain]
        have : 0 < l2.length := List.length_pos_of_mem hain
        omega
      simp only [List.length_cons]
      omega

private theorem dedup_length_le_of_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hsub : ∀ x ∈ l1, x ∈ l2) :
    (dedup l1).length ≤ (dedup l2).length :=
  nodup_length_le_of_subset (nodup_dedup l1) fun x hx =>
    mem_dedup_iff.mpr (hsub x (mem_dedup_iff.mp hx))

private theorem dedup_length_lt_of_ssubset {α : Type} [DecidableEq α]
    {l1 l2 : List α} {a : α} (hsub : ∀ x ∈ l1, x ∈ l2) (hain : a ∈ l2) (hanot : a ∉ l1) :
    (dedup l1).length < (dedup l2).length := by
  have hain' : a ∈ dedup l2 := mem_dedup_iff.mpr hain
  have hsub' : ∀ x ∈ dedup l1, x ∈ (dedup l2).erase a := fun x hx => by
    have hx1 : x ∈ l1 := mem_dedup_iff.mp hx
    have hne : x ≠ a := fun h => hanot (h ▸ hx1)
    exact (List.mem_erase_of_ne hne).mpr (mem_dedup_iff.mpr (hsub x hx1))
  have hle := nodup_length_le_of_subset (nodup_dedup l1) hsub'
  have hlen : ((dedup l2).erase a).length + 1 = (dedup l2).length := by
    rw [List.length_erase_of_mem hain']
    have : 0 < (dedup l2).length := List.length_pos_of_mem hain'
    omega
  omega

private theorem dedup_map_length_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (dedup (l.map f)).length ≤ (dedup l).length := by
  have hsub : ∀ y ∈ l.map f, y ∈ (dedup l).map f := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨x, mem_dedup_iff.mpr hx, rfl⟩
  have h1 : (dedup (l.map f)).length ≤ (dedup ((dedup l).map f)).length :=
    dedup_length_le_of_subset hsub
  have h2 : (dedup ((dedup l).map f)).length ≤ ((dedup l).map f).length :=
    nodup_length_le_of_subset (nodup_dedup _) fun _ hx => mem_dedup_iff.mp hx
  rw [List.length_map] at h2
  exact Nat.le_trans h1 h2

/-! ## Terms, variables, and scope levels -/

/-- First-order terms with level-tagged existential logic variables (`lvar`),
level-tagged universal eigenvariables (`eigen`), de Bruijn bound variables
(`bvar`), constructor applications (`apply`), and single binders (`lam`). -/
inductive Term (Con : Type) where
  | lvar  (id : Nat) (lvl : Nat)
  | eigen (id : Nat) (lvl : Nat)
  | bvar  (idx : Nat)
  | apply (con : Con) (args : List (Term Con))
  | lam   (body : Term Con)
  deriving Repr

section TermOps

variable {Con : Type}

mutual
  def Term.beq [DecidableEq Con] : Term Con → Term Con → Bool
    | .lvar i1 l1, .lvar i2 l2 => i1 == i2 && l1 == l2
    | .eigen i1 l1, .eigen i2 l2 => i1 == i2 && l1 == l2
    | .bvar i1, .bvar i2 => i1 == i2
    | .apply c1 a1, .apply c2 a2 => decide (c1 = c2) && Term.beqList a1 a2
    | .lam b1, .lam b2 => Term.beq b1 b2
    | _, _ => false

  def Term.beqList [DecidableEq Con] : List (Term Con) → List (Term Con) → Bool
    | [], [] => true
    | x :: xs, y :: ys => Term.beq x y && Term.beqList xs ys
    | _, _ => false
end

mutual
  theorem Term.beq_iff [DecidableEq Con] : ∀ (a b : Term Con), Term.beq a b = true ↔ a = b
    | .lvar i1 l1, .lvar i2 l2 => by simp [Term.beq]
    | .eigen i1 l1, .eigen i2 l2 => by simp [Term.beq]
    | .bvar i1, .bvar i2 => by simp [Term.beq]
    | .apply c1 a1, .apply c2 a2 => by simp [Term.beq, Term.beqList_iff a1 a2]
    | .lam b1, .lam b2 => by simp [Term.beq, Term.beq_iff b1 b2]
    | .lvar _ _, .eigen _ _ | .lvar _ _, .bvar _ | .lvar _ _, .apply _ _ | .lvar _ _, .lam _
    | .eigen _ _, .lvar _ _ | .eigen _ _, .bvar _ | .eigen _ _, .apply _ _ | .eigen _ _, .lam _
    | .bvar _, .lvar _ _ | .bvar _, .eigen _ _ | .bvar _, .apply _ _ | .bvar _, .lam _
    | .apply _ _, .lvar _ _ | .apply _ _, .eigen _ _ | .apply _ _, .bvar _ | .apply _ _, .lam _
    | .lam _, .lvar _ _ | .lam _, .eigen _ _ | .lam _, .bvar _ | .lam _, .apply _ _ => by
        simp [Term.beq]

  theorem Term.beqList_iff [DecidableEq Con] :
      ∀ (xs ys : List (Term Con)), Term.beqList xs ys = true ↔ xs = ys
    | [], [] => by simp [Term.beqList]
    | _ :: _, [] => by simp [Term.beqList]
    | [], _ :: _ => by simp [Term.beqList]
    | x :: xs, y :: ys => by simp [Term.beqList, Term.beq_iff x y, Term.beqList_iff xs ys]
end

instance [DecidableEq Con] : DecidableEq (Term Con) := fun a b =>
  if h : Term.beq a b = true then isTrue ((Term.beq_iff a b).mp h)
  else isFalse (fun heq => h ((Term.beq_iff a b).mpr heq))

mutual
  /-- Structural size of a term. -/
  def Term.size : Term Con → Nat
    | .lvar _ _ => 1
    | .eigen _ _ => 1
    | .bvar _ => 1
    | .apply _ args => 1 + Term.sizeList args
    | .lam body => 1 + Term.size body

  def Term.sizeList : List (Term Con) → Nat
    | [] => 0
    | t :: ts => Term.size t + Term.sizeList ts
end

mutual
  /-- All logic-variable `(id, lvl)` pairs occurring in a term. -/
  def Term.lvars : Term Con → List (Nat × Nat)
    | .lvar id lvl => [(id, lvl)]
    | .eigen _ _ => []
    | .bvar _ => []
    | .apply _ args => Term.lvarsList args
    | .lam body => Term.lvars body

  def Term.lvarsList : List (Term Con) → List (Nat × Nat)
    | [] => []
    | t :: ts => Term.lvars t ++ Term.lvarsList ts
end

/-- All logic-variable IDs occurring in a term. -/
def Term.varIds (t : Term Con) : List Nat := t.lvars.map Prod.fst

mutual
  /-- All eigenvariable levels occurring in a term. -/
  def Term.eigenLevels : Term Con → List Nat
    | .lvar _ _ => []
    | .eigen _ lvl => [lvl]
    | .bvar _ => []
    | .apply _ args => Term.eigenLevelsList args
    | .lam body => Term.eigenLevels body

  def Term.eigenLevelsList : List (Term Con) → List Nat
    | [] => []
    | t :: ts => Term.eigenLevels t ++ Term.eigenLevelsList ts
end

/-- Whether logic variable `id` occurs anywhere in `t`. -/
def Term.occurs (id : Nat) (t : Term Con) : Bool := t.varIds.contains id

theorem Term.occurs_iff {id : Nat} {t : Term Con} : t.occurs id = true ↔ id ∈ t.varIds := by
  simp [Term.occurs]

theorem Term.occurs_false_iff {id : Nat} {t : Term Con} : t.occurs id = false ↔ id ∉ t.varIds := by
  constructor
  · intro h hin; exact Bool.false_ne_true (h.symm.trans (Term.occurs_iff.mpr hin))
  · intro h; cases hc : t.occurs id with
    | false => rfl
    | true => exact absurd (Term.occurs_iff.mp hc) h

/-- Maximum eigenvariable level occurring in `t` (0 if none). -/
def Term.maxEigenLevel (t : Term Con) : Nat := t.eigenLevels.foldl Nat.max 0

private theorem foldl_max_le_iff {bound : Nat} :
    ∀ (init : Nat) (ls : List Nat), ls.foldl Nat.max init ≤ bound ↔ init ≤ bound ∧ ∀ l ∈ ls, l ≤ bound
  | init, [] => by simp
  | init, x :: xs => by
      simp only [List.foldl_cons, foldl_max_le_iff, Nat.max_le, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem Term.maxEigenLevel_le_iff {t : Term Con} {bound : Nat} :
    t.maxEigenLevel ≤ bound ↔ ∀ elvl ∈ t.eigenLevels, elvl ≤ bound := by
  simp [Term.maxEigenLevel, foldl_max_le_iff]

/-- Every logic variable `(id, lvl)` in `t` agrees with the level map `lvls`. -/
def Term.WellLeveled (lvls : Nat → Nat) (t : Term Con) : Prop :=
  ∀ p ∈ t.lvars, p.2 = lvls p.1

/-- **Miller scope invariant on a term**: every eigenvariable and every logic
variable inside `t` has level `≤ bound`. -/
def Term.RespectsLevel (bound : Nat) (t : Term Con) : Prop :=
  (∀ elvl ∈ t.eigenLevels, elvl ≤ bound) ∧ (∀ p ∈ t.lvars, p.2 ≤ bound)

theorem Term.RespectsLevel.mono {a b : Nat} {t : Term Con} (hle : a ≤ b)
    (h : t.RespectsLevel a) : t.RespectsLevel b :=
  ⟨fun e he => Nat.le_trans (h.1 e he) hle, fun p hp => Nat.le_trans (h.2 p hp) hle⟩

theorem Term.WellLeveled.apply_iff {lvls : Nat → Nat} {c : Con} {args : List (Term Con)} :
    (Term.apply c args).WellLeveled lvls ↔ ∀ a ∈ args, a.WellLeveled lvls := by
  unfold Term.WellLeveled
  simp only [Term.lvars]
  induction args with
  | nil => simp [Term.lvarsList]
  | cons x xs ih =>
      simp only [Term.lvarsList, List.mem_append, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro h; exact ⟨fun p hp => h p (.inl hp), ih.mp (fun p hp => h p (.inr hp))⟩
      · rintro ⟨hx, hxs⟩ p (hp | hp)
        · exact hx p hp
        · exact ih.mpr hxs p hp

theorem Term.RespectsLevel.apply_iff {bound : Nat} {c : Con} {args : List (Term Con)} :
    (Term.apply c args).RespectsLevel bound ↔ ∀ a ∈ args, a.RespectsLevel bound := by
  unfold Term.RespectsLevel
  simp only [Term.eigenLevels, Term.lvars]
  induction args with
  | nil => simp [Term.eigenLevelsList, Term.lvarsList]
  | cons x xs ih =>
      simp only [Term.eigenLevelsList, Term.lvarsList, List.mem_append, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨he, hv⟩
        exact ⟨⟨fun e h => he e (.inl h), fun p h => hv p (.inl h)⟩,
               ih.mp ⟨fun e h => he e (.inr h), fun p h => hv p (.inr h)⟩⟩
      · rintro ⟨⟨hex, hvx⟩, hxs⟩
        obtain ⟨hexs, hvxs⟩ := ih.mpr hxs
        exact ⟨fun e h => h.elim (hex e) (hexs e), fun p h => h.elim (hvx p) (hvxs p)⟩

/-- Whether a term contains no logic variables anywhere (`ground` mode). -/
def Term.isGround (t : Term Con) : Bool := t.lvars.isEmpty

theorem Term.isGround_iff {t : Term Con} : t.isGround = true ↔ t.lvars = [] := by
  simp [Term.isGround]

mutual
  /-- Open de Bruijn index `k` with a closed term `arg` (for universal eigenvariables). -/
  def openBVar (k : Nat) (arg : Term Con) : Term Con → Term Con
    | .lvar id lvl => .lvar id lvl
    | .eigen id lvl => .eigen id lvl
    | .bvar idx => if idx == k then arg else if idx > k then .bvar (idx - 1) else .bvar idx
    | .apply con args => .apply con (openBVarList k arg args)
    | .lam body => .lam (openBVar (k + 1) arg body)

  def openBVarList (k : Nat) (arg : Term Con) : List (Term Con) → List (Term Con)
    | [] => []
    | t :: ts => openBVar k arg t :: openBVarList k arg ts
end

mutual
  /-- Local closure at binder depth `d`: every de Bruijn index is `< d`. -/
  def Term.ClosedAt (d : Nat) : Term Con → Prop
    | .lvar _ _ => True
    | .eigen _ _ => True
    | .bvar idx => idx < d
    | .apply _ args => Term.ClosedAtList d args
    | .lam body => Term.ClosedAt (d + 1) body

  def Term.ClosedAtList (d : Nat) : List (Term Con) → Prop
    | [] => True
    | t :: ts => Term.ClosedAt d t ∧ Term.ClosedAtList d ts
end

theorem Term.ClosedAtList_iff {d : Nat} :
    ∀ {ts : List (Term Con)}, Term.ClosedAtList d ts ↔ ∀ t ∈ ts, t.ClosedAt d
  | [] => by simp [Term.ClosedAtList]
  | t :: ts => by simp [Term.ClosedAtList, Term.ClosedAtList_iff]

mutual
  theorem Term.ClosedAt.mono {d1 d2 : Nat} (hle : d1 ≤ d2) :
      ∀ {t : Term Con}, t.ClosedAt d1 → t.ClosedAt d2
    | .lvar _ _, _ => trivial
    | .eigen _ _, _ => trivial
    | .bvar _, h => Nat.lt_of_lt_of_le h hle
    | .apply _ _, h => Term.ClosedAtList.mono hle h
    | .lam _, h => Term.ClosedAt.mono (Nat.succ_le_succ hle) h

  theorem Term.ClosedAtList.mono {d1 d2 : Nat} (hle : d1 ≤ d2) :
      ∀ {ts : List (Term Con)}, Term.ClosedAtList d1 ts → Term.ClosedAtList d2 ts
    | [], _ => trivial
    | _ :: _, ⟨h1, h2⟩ => ⟨Term.ClosedAt.mono hle h1, Term.ClosedAtList.mono hle h2⟩
end

mutual
  theorem openBVar_eq_self_of_closedAt {d k : Nat} {arg : Term Con} (hle : d ≤ k) :
      ∀ (t : Term Con), t.ClosedAt d → openBVar k arg t = t
    | .lvar _ _, _ => rfl
    | .eigen _ _, _ => rfl
    | .bvar idx, h => by
        dsimp only [Term.ClosedAt] at h
        have hne : idx ≠ k := by omega
        have hng : ¬ (idx > k) := by omega
        simp [openBVar, beq_false_of_ne hne, hng]
    | .apply _ args, h => by
        simp only [openBVar]
        congr 1
        exact openBVarList_eq_self_of_closedAt hle args h
    | .lam body, h => by
        simp only [openBVar]
        congr 1
        exact openBVar_eq_self_of_closedAt (Nat.succ_le_succ hle) body h

  theorem openBVarList_eq_self_of_closedAt {d k : Nat} {arg : Term Con} (hle : d ≤ k) :
      ∀ (ts : List (Term Con)), Term.ClosedAtList d ts → openBVarList k arg ts = ts
    | [], _ => rfl
    | t :: ts, ⟨ht, hts⟩ => by
        simp [openBVarList, openBVar_eq_self_of_closedAt hle t ht,
          openBVarList_eq_self_of_closedAt hle ts hts]
end

/-! ## Parallel / idempotent substitutions and semantic ground valuations -/

/-- A substitution mapping logic-variable IDs to terms. -/
abbrev Subst (Con : Type) := List (Nat × Term Con)

def lookupSubst (s : Subst Con) (id : Nat) : Option (Term Con) :=
  match s with
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupSubst rest id

mutual
  def applySubst (s : Subst Con) : Term Con → Term Con
    | .lvar id lvl =>
        match lookupSubst s id with
        | some t => t
        | none => .lvar id lvl
    | .eigen id lvl => .eigen id lvl
    | .bvar idx => .bvar idx
    | .apply con args => .apply con (applySubstList s args)
    | .lam body => .lam (applySubst s body)

  def applySubstList (s : Subst Con) : List (Term Con) → List (Term Con)
    | [] => []
    | t :: ts => applySubst s t :: applySubstList s ts
end

theorem applySubstList_eq_map (s : Subst Con) :
    ∀ (ts : List (Term Con)), applySubstList s ts = ts.map (applySubst s)
  | [] => rfl
  | t :: ts => by simp [applySubstList, applySubstList_eq_map s ts]

mutual
  theorem applySubst_nil : ∀ (t : Term Con), applySubst [] t = t
    | .lvar _ _ => rfl
    | .eigen _ _ => rfl
    | .bvar _ => rfl
    | .apply _ args => by simp [applySubst, applySubstList_nil args]
    | .lam body => by simp [applySubst, applySubst_nil body]

  theorem applySubstList_nil : ∀ (ts : List (Term Con)), applySubstList [] ts = ts
    | [] => rfl
    | x :: xs => by simp [applySubstList, applySubst_nil x, applySubstList_nil xs]
end

/-- Semantic valuation mapping every logic variable ID to a term. -/
abbrev Valuation (Con : Type) := Nat → Term Con

mutual
  def evalVal (ρ : Valuation Con) : Term Con → Term Con
    | .lvar id _ => ρ id
    | .eigen id lvl => .eigen id lvl
    | .bvar idx => .bvar idx
    | .apply con args => .apply con (evalValList ρ args)
    | .lam body => .lam (evalVal ρ body)

  def evalValList (ρ : Valuation Con) : List (Term Con) → List (Term Con)
    | [] => []
    | t :: ts => evalVal ρ t :: evalValList ρ ts
end

theorem evalValList_eq_map (ρ : Valuation Con) :
    ∀ (ts : List (Term Con)), evalValList ρ ts = ts.map (evalVal ρ)
  | [] => rfl
  | t :: ts => by simp [evalValList, evalValList_eq_map ρ ts]

/-- A ground scope-valid locally-closed semantic valuation: every variable `id`
maps to a logic-variable-free, locally closed term respecting `lvls id`. -/
def GroundValuation (lvls : Nat → Nat) (ρ : Valuation Con) : Prop :=
  ∀ id, (ρ id).lvars = [] ∧ (ρ id).RespectsLevel (lvls id) ∧ (ρ id).ClosedAt 0

/-- Valuation `ρ` models substitution `s`. -/
def ModelsSubst (ρ : Valuation Con) (s : Subst Con) : Prop :=
  ∀ id v, lookupSubst s id = some v → ρ id = evalVal ρ v

mutual
  theorem evalVal_applySubst_of_models {ρ : Valuation Con} {s : Subst Con}
      (hm : ModelsSubst ρ s) :
      ∀ (t : Term Con), evalVal ρ (applySubst s t) = evalVal ρ t
    | .lvar id _ => by
        simp only [applySubst]
        cases h : lookupSubst s id with
        | none => rfl
        | some v => exact (hm id v h).symm
    | .eigen _ _ => rfl
    | .bvar _ => rfl
    | .apply _ args => by
        simp only [applySubst, evalVal]
        congr 1
        exact evalValList_applySubstList_of_models hm args
    | .lam body => by
        simp only [applySubst, evalVal]
        congr 1
        exact evalVal_applySubst_of_models hm body

  theorem evalValList_applySubstList_of_models {ρ : Valuation Con} {s : Subst Con}
      (hm : ModelsSubst ρ s) :
      ∀ (ts : List (Term Con)), evalValList ρ (applySubstList s ts) = evalValList ρ ts
    | [] => rfl
    | x :: xs => by
        simp [applySubstList, evalValList, evalVal_applySubst_of_models hm x,
          evalValList_applySubstList_of_models hm xs]
end

mutual
  theorem size_le_evalVal_of_mem_varIds (ρ : Valuation Con) :
      ∀ {t : Term Con} {id : Nat}, id ∈ t.varIds → (ρ id).size ≤ (evalVal ρ t).size
    | .lvar _ _, _, hid => by
        simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hid
        subst hid; exact Nat.le_refl _
    | .eigen _ _, _, hid => by simp [Term.varIds, Term.lvars] at hid
    | .bvar _, _, hid => by simp [Term.varIds, Term.lvars] at hid
    | .apply _ args, _, hid => by
        simp only [Term.varIds, Term.lvars] at hid
        simp only [evalVal, Term.size]
        have := size_le_evalValList_of_mem_lvarsList ρ hid
        omega
    | .lam body, _, hid => by
        simp only [evalVal, Term.size]
        have := size_le_evalVal_of_mem_varIds ρ (t := body) hid
        omega

  theorem size_le_evalValList_of_mem_lvarsList (ρ : Valuation Con) :
      ∀ {ts : List (Term Con)} {id : Nat},
        id ∈ (Term.lvarsList ts).map Prod.fst → (ρ id).size ≤ Term.sizeList (evalValList ρ ts)
    | [], _, hid => by simp [Term.lvarsList] at hid
    | x :: xs, _, hid => by
        simp only [Term.lvarsList, List.map_append, List.mem_append] at hid
        simp only [evalValList, Term.sizeList]
        rcases hid with hx | hxs
        · exact Nat.le_trans (size_le_evalVal_of_mem_varIds ρ hx) (Nat.le_add_right _ _)
        · exact Nat.le_trans (size_le_evalValList_of_mem_lvarsList ρ hxs) (Nat.le_add_left _ _)
end

/-- Occurs-check impossibility for any valuation `ρ`: if `id` occurs in a
non-variable term `t`, `ρ id` cannot equal `evalVal ρ t`. -/
theorem evalVal_ne_of_occurs_nonvar (ρ : Valuation Con) {id lvl : Nat} {t : Term Con}
    (hocc : id ∈ t.varIds) (hnonvar : ∀ k l, t ≠ .lvar k l) :
    evalVal ρ (.lvar id lvl) ≠ evalVal ρ t := by
  intro heq
  have hsz : (ρ id).size = (evalVal ρ t).size := congrArg Term.size heq
  cases t with
  | lvar k l => exact hnonvar k l rfl
  | eigen _ _ => simp [Term.varIds, Term.lvars] at hocc
  | bvar _ => simp [Term.varIds, Term.lvars] at hocc
  | apply c args =>
      simp only [Term.varIds, Term.lvars] at hocc
      simp only [evalVal, Term.size] at hsz
      have harg := size_le_evalValList_of_mem_lvarsList ρ hocc
      omega
  | lam body =>
      simp only [evalVal, Term.size] at hsz
      have := size_le_evalVal_of_mem_varIds ρ (t := body) hocc
      omega

mutual
  theorem eigenLevels_subset_evalVal (ρ : Valuation Con) :
      ∀ (t : Term Con) {e : Nat}, e ∈ t.eigenLevels → e ∈ (evalVal ρ t).eigenLevels
    | .lvar _ _, _, h => by simp [Term.eigenLevels] at h
    | .eigen _ _, _, h => h
    | .bvar _, _, h => by simp [Term.eigenLevels] at h
    | .apply _ args, _, h => eigenLevelsList_subset_evalValList ρ args h
    | .lam body, _, h => eigenLevels_subset_evalVal ρ body h

  theorem eigenLevelsList_subset_evalValList (ρ : Valuation Con) :
      ∀ (ts : List (Term Con)) {e : Nat},
        e ∈ Term.eigenLevelsList ts → e ∈ Term.eigenLevelsList (evalValList ρ ts)
    | [], _, h => by simp [Term.eigenLevelsList] at h
    | x :: xs, _, h => by
        simp only [Term.eigenLevelsList, evalValList, List.mem_append] at h ⊢
        rcases h with hx | hxs
        · exact .inl (eigenLevels_subset_evalVal ρ x hx)
        · exact .inr (eigenLevelsList_subset_evalValList ρ xs hxs)
end

mutual
  theorem respectsLevel_var_of_evalVal (ρ : Valuation Con) {L : Nat} :
      ∀ (t : Term Con), (evalVal ρ t).RespectsLevel L →
        ∀ p ∈ t.lvars, (ρ p.1).RespectsLevel L
    | .lvar _ _, h, p, hp => by
        simp only [Term.lvars, List.mem_singleton] at hp; subst hp; exact h
    | .eigen _ _, _, _, hp => by simp [Term.lvars] at hp
    | .bvar _, _, _, hp => by simp [Term.lvars] at hp
    | .apply _ args, h, p, hp => by
        simp only [evalVal, evalValList_eq_map, Term.RespectsLevel.apply_iff] at h
        exact respectsLevel_var_of_evalValList ρ args (fun a ha => h (evalVal ρ a) (List.mem_map_of_mem ha)) p hp
    | .lam body, h, p, hp => respectsLevel_var_of_evalVal ρ body h p hp

  theorem respectsLevel_var_of_evalValList (ρ : Valuation Con) {L : Nat} :
      ∀ (ts : List (Term Con)), (∀ a ∈ ts, (evalVal ρ a).RespectsLevel L) →
        ∀ p ∈ Term.lvarsList ts, (ρ p.1).RespectsLevel L
    | [], _, _, hp => by simp [Term.lvarsList] at hp
    | x :: xs, h, p, hp => by
        simp only [Term.lvarsList, List.mem_append] at hp
        rcases hp with hpx | hpxs
        · exact respectsLevel_var_of_evalVal ρ x (h x (List.mem_cons_self ..)) p hpx
        · exact respectsLevel_var_of_evalValList ρ xs (fun a ha => h a (List.mem_cons_of_mem _ ha)) p hpxs
end

mutual
  theorem applySubst_eq_self_of_disjoint (s : Subst Con) :
      ∀ (t : Term Con), (∀ id ∈ t.varIds, lookupSubst s id = none) → applySubst s t = t
    | .lvar id _, h => by
        have hnone := h id (by simp [Term.varIds, Term.lvars])
        simp [applySubst, hnone]
    | .eigen _ _, _ => rfl
    | .bvar _, _ => rfl
    | .apply _ args, h => by
        simp only [applySubst]
        congr 1
        exact applySubstList_eq_self_of_disjoint s args h
    | .lam body, h => by
        simp only [applySubst]
        congr 1
        exact applySubst_eq_self_of_disjoint s body h

  theorem applySubstList_eq_self_of_disjoint (s : Subst Con) :
      ∀ (ts : List (Term Con)), (∀ id ∈ (Term.lvarsList ts).map Prod.fst, lookupSubst s id = none) →
        applySubstList s ts = ts
    | [], _ => rfl
    | x :: xs, h => by
        simp only [applySubstList]
        congr 1
        · exact applySubst_eq_self_of_disjoint s x fun id hid =>
            h id (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inl hid)
        · exact applySubstList_eq_self_of_disjoint s xs fun id hid =>
            h id (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inr hid)
end

/-- Extending a substitution with `id ↦ t` while applying `[(id, t)]` to existing images. -/
def extendSubst (s : Subst Con) (id : Nat) (t : Term Con) : Subst Con :=
  (id, t) :: s.map (fun kv => (kv.1, applySubst [(id, t)] kv.2))

theorem lookupSubst_map (f : Term Con → Term Con) (s : Subst Con) (id : Nat) :
    lookupSubst (s.map (fun kv => (kv.1, f kv.2))) id = (lookupSubst s id).map f := by
  induction s with
  | nil => rfl
  | cons kv rest ih =>
      simp only [List.map_cons, lookupSubst]
      split
      · rfl
      · exact ih

mutual
  theorem applySubst_extendSubst {s : Subst Con} {id : Nat} {t : Term Con}
      (hunbound : lookupSubst s id = none) :
      ∀ (u : Term Con), applySubst (extendSubst s id t) u = applySubst [(id, t)] (applySubst s u)
    | .lvar k _ => by
        simp only [extendSubst, applySubst, lookupSubst]
        by_cases hk : id = k
        · subst hk; simp [hunbound, applySubst, lookupSubst]
        · have hbeq : (id == k) = false := beq_false_of_ne hk
          simp only [hbeq, lookupSubst_map]
          cases hs : lookupSubst s k with
          | none => simp [applySubst, lookupSubst, hbeq]
          | some v => simp
    | .eigen _ _ => rfl
    | .bvar _ => rfl
    | .apply _ args => by
        simp only [applySubst]
        congr 1
        exact applySubstList_extendSubst hunbound args
    | .lam body => by
        simp only [applySubst]
        congr 1
        exact applySubst_extendSubst hunbound body

  theorem applySubstList_extendSubst {s : Subst Con} {id : Nat} {t : Term Con}
      (hunbound : lookupSubst s id = none) :
      ∀ (ts : List (Term Con)),
        applySubstList (extendSubst s id t) ts = applySubstList [(id, t)] (applySubstList s ts)
    | [] => rfl
    | x :: xs => by
        simp [applySubstList, applySubst_extendSubst hunbound x,
          applySubstList_extendSubst hunbound xs]
end

/-- **Semantic scope validity of a substitution** relative to level assignment `lvls`. -/
def ScopeValid (lvls : Nat → Nat) (s : Subst Con) : Prop :=
  ∀ id v, lookupSubst s id = some v → v.WellLeveled lvls ∧ v.RespectsLevel (lvls id)

/-- **Idempotence** of a substitution. -/
def Idempotent (s : Subst Con) : Prop :=
  ∀ id v, lookupSubst s id = some v → ∀ k ∈ v.varIds, lookupSubst s k = none

def Term.AllIdsLt (next : Nat) (t : Term Con) : Prop := ∀ id ∈ t.varIds, id < next

def Subst.AllIdsLt (next : Nat) (s : Subst Con) : Prop :=
  ∀ id v, lookupSubst s id = some v → id < next ∧ v.AllIdsLt next

def Term.SimplifiedUnder (s : Subst Con) (t : Term Con) : Prop :=
  ∀ id ∈ t.varIds, lookupSubst s id = none

mutual
  theorem evalVal_congr_of_lt {ρ1 ρ2 : Valuation Con} {next : Nat}
      (hagree : ∀ k < next, ρ1 k = ρ2 k) :
      ∀ {t : Term Con}, t.AllIdsLt next → evalVal ρ1 t = evalVal ρ2 t
    | .lvar id _, ht => hagree id (ht id (by simp [Term.varIds, Term.lvars]))
    | .eigen _ _, _ => rfl
    | .bvar _, _ => rfl
    | .apply _ args, ht => by
        simp only [evalVal]
        congr 1
        exact evalValList_congr_of_lt hagree ht
    | .lam body, ht => by
        simp only [evalVal]
        congr 1
        exact evalVal_congr_of_lt hagree ht

  theorem evalValList_congr_of_lt {ρ1 ρ2 : Valuation Con} {next : Nat}
      (hagree : ∀ k < next, ρ1 k = ρ2 k) :
      ∀ {ts : List (Term Con)},
        (∀ k ∈ (Term.lvarsList ts).map Prod.fst, k < next) →
        evalValList ρ1 ts = evalValList ρ2 ts
    | [], _ => rfl
    | x :: xs, ht => by
        simp only [evalValList]
        congr 1
        · exact evalVal_congr_of_lt hagree fun k hk =>
            ht k (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inl hk)
        · exact evalValList_congr_of_lt hagree fun k hk =>
            ht k (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inr hk)
end

theorem modelsSubst_extendSubst {ρ : Valuation Con} {s : Subst Con} {id : Nat} {t : Term Con}
    (hm : ModelsSubst ρ s) (heq : ρ id = evalVal ρ t) :
    ModelsSubst ρ (extendSubst s id t) := by
  intro k v hk
  simp only [extendSubst, lookupSubst] at hk
  split at hk
  · rename_i hbeq
    have : id = k := eq_of_beq hbeq
    cases hk; subst this; exact heq
  · rw [lookupSubst_map] at hk
    cases hsk : lookupSubst s k with
    | none => rw [hsk] at hk; cases hk
    | some u =>
        rw [hsk] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        have hsing : ModelsSubst ρ [(id, t)] := by
          intro x w hx
          simp only [lookupSubst] at hx
          split at hx
          · rename_i hbx
            have : id = x := eq_of_beq hbx
            cases hx; subst this; exact heq
          · cases hx
        rw [evalVal_applySubst_of_models hsing u]
        exact hm k u hsk

mutual
  theorem applySubst_idempotent {s : Subst Con} (hidem : Idempotent s) :
      ∀ (t : Term Con), applySubst s (applySubst s t) = applySubst s t
    | .lvar id _ => by
        simp only [applySubst]
        cases h : lookupSubst s id with
        | none => simp [applySubst, h]
        | some v => exact applySubst_eq_self_of_disjoint s v (hidem id v h)
    | .eigen _ _ => rfl
    | .bvar _ => rfl
    | .apply _ args => by
        simp only [applySubst]
        congr 1
        exact applySubstList_idempotent hidem args
    | .lam body => by
        simp only [applySubst]
        congr 1
        exact applySubst_idempotent hidem body

  theorem applySubstList_idempotent {s : Subst Con} (hidem : Idempotent s) :
      ∀ (ts : List (Term Con)), applySubstList s (applySubstList s ts) = applySubstList s ts
    | [] => rfl
    | x :: xs => by
        simp [applySubstList, applySubst_idempotent hidem x, applySubstList_idempotent hidem xs]
end

mutual
  theorem applySubst_simplified {s : Subst Con} (hidem : Idempotent s) :
      ∀ (t : Term Con), (applySubst s t).SimplifiedUnder s
    | .lvar id _ => by
        simp only [applySubst]
        cases h : lookupSubst s id with
        | none =>
            intro k hk
            simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hk
            subst hk; exact h
        | some v => exact hidem id v h
    | .eigen _ _ => fun _ h => by simp [applySubst, Term.varIds, Term.lvars] at h
    | .bvar _ => fun _ h => by simp [applySubst, Term.varIds, Term.lvars] at h
    | .apply _ args => applySubstList_simplified hidem args
    | .lam body => applySubst_simplified hidem body

  theorem applySubstList_simplified {s : Subst Con} (hidem : Idempotent s) :
      ∀ (ts : List (Term Con)),
        ∀ k ∈ (Term.lvarsList (applySubstList s ts)).map Prod.fst, lookupSubst s k = none
    | [] => fun _ h => by simp [applySubstList, Term.lvarsList] at h
    | x :: xs => fun k hk => by
        simp only [applySubstList, Term.lvarsList, List.map_append, List.mem_append] at hk
        rcases hk with hkx | hkxs
        · exact applySubst_simplified hidem x k hkx
        · exact applySubstList_simplified hidem xs k hkxs
end

mutual
  theorem applySubst_respectsLevel {lvls : Nat → Nat} {s : Subst Con} (hvalid : ScopeValid lvls s) :
      ∀ {L : Nat} (t : Term Con),
        t.WellLeveled lvls → t.RespectsLevel L →
        (applySubst s t).WellLeveled lvls ∧ (applySubst s t).RespectsLevel L
    | L, .lvar id lvl, hwl, hrl => by
        have hlvl : lvl = lvls id := hwl (id, lvl) (by simp [Term.lvars])
        have hle : lvl ≤ L := hrl.2 (id, lvl) (by simp [Term.lvars])
        simp only [applySubst]
        cases h : lookupSubst s id with
        | none => exact ⟨hwl, hrl⟩
        | some v =>
            obtain ⟨hvwl, hvrl⟩ := hvalid id v h
            exact ⟨hvwl, hvrl.mono (hlvl ▸ hle)⟩
    | _, .eigen _ _, hwl, hrl => ⟨hwl, hrl⟩
    | _, .bvar _, hwl, hrl => ⟨hwl, hrl⟩
    | L, .apply _ args, hwl, hrl => by
        simp only [applySubst, applySubstList_eq_map]
        rw [Term.WellLeveled.apply_iff] at hwl
        rw [Term.RespectsLevel.apply_iff] at hrl
        rw [Term.WellLeveled.apply_iff, Term.RespectsLevel.apply_iff]
        exact applySubstList_respectsLevel hvalid args hwl hrl
    | L, .lam body, hwl, hrl => applySubst_respectsLevel hvalid body hwl hrl

  theorem applySubstList_respectsLevel {lvls : Nat → Nat} {s : Subst Con} (hvalid : ScopeValid lvls s) :
      ∀ {L : Nat} (ts : List (Term Con)),
        (∀ a ∈ ts, a.WellLeveled lvls) → (∀ a ∈ ts, a.RespectsLevel L) →
        (∀ a ∈ ts.map (applySubst s), a.WellLeveled lvls) ∧
        (∀ a ∈ ts.map (applySubst s), a.RespectsLevel L)
    | _, [], _, _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | L, x :: xs, hwl, hrl => by
        have hx := applySubst_respectsLevel hvalid x (hwl x (List.mem_cons_self ..)) (hrl x (List.mem_cons_self ..))
        have hxs := applySubstList_respectsLevel hvalid xs
          (fun a ha => hwl a (List.mem_cons_of_mem _ ha))
          (fun a ha => hrl a (List.mem_cons_of_mem _ ha))
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · rcases List.mem_cons.mp ha with rfl | hrest
          · exact hx.1
          · exact hxs.1 a hrest
        · rcases List.mem_cons.mp ha with rfl | hrest
          · exact hx.2
          · exact hxs.2 a hrest
end

mutual
  theorem applySubst_wellLeveled {lvls : Nat → Nat} {s : Subst Con} (hvalid : ScopeValid lvls s) :
      ∀ (t : Term Con), t.WellLeveled lvls → (applySubst s t).WellLeveled lvls
    | .lvar id _, hwl => by
        simp only [applySubst]
        cases h : lookupSubst s id with
        | none => exact hwl
        | some v => exact (hvalid id v h).1
    | .eigen _ _, hwl => hwl
    | .bvar _, hwl => hwl
    | .apply _ args, hwl => by
        simp only [applySubst, applySubstList_eq_map]
        rw [Term.WellLeveled.apply_iff] at hwl ⊢
        exact applySubstList_wellLeveled hvalid args hwl
    | .lam body, hwl => applySubst_wellLeveled hvalid body hwl

  theorem applySubstList_wellLeveled {lvls : Nat → Nat} {s : Subst Con} (hvalid : ScopeValid lvls s) :
      ∀ (ts : List (Term Con)),
        (∀ a ∈ ts, a.WellLeveled lvls) → ∀ a ∈ ts.map (applySubst s), a.WellLeveled lvls
    | [], _ => fun _ h => nomatch h
    | x :: xs, hwl => fun a ha => by
        rcases List.mem_cons.mp ha with rfl | hrest
        · exact applySubst_wellLeveled hvalid x (hwl x (List.mem_cons_self ..))
        · exact applySubstList_wellLeveled hvalid xs (fun b hb => hwl b (List.mem_cons_of_mem _ hb)) a hrest
end

theorem scopeValid_singleton {lvls : Nat → Nat} {id : Nat} {t : Term Con}
    (hwl : t.WellLeveled lvls) (hrl : t.RespectsLevel (lvls id)) :
    ScopeValid lvls [(id, t)] := by
  intro k v h
  simp only [lookupSubst] at h
  split at h
  · rename_i heq
    have hk : id = k := eq_of_beq heq
    cases h; subst hk; exact ⟨hwl, hrl⟩
  · cases h

theorem scopeValid_extendSubst {lvls : Nat → Nat} {s : Subst Con} {id : Nat} {t : Term Con}
    (hs : ScopeValid lvls s) (hwl : t.WellLeveled lvls) (hrl : t.RespectsLevel (lvls id)) :
    ScopeValid lvls (extendSubst s id t) := by
  have hsing := scopeValid_singleton hwl hrl
  intro k v hk
  simp only [extendSubst, lookupSubst] at hk
  split at hk
  · rename_i heq
    have : id = k := eq_of_beq heq
    cases hk; subst this; exact ⟨hwl, hrl⟩
  · rw [lookupSubst_map] at hk
    cases hsk : lookupSubst s k with
    | none => rw [hsk] at hk; cases hk
    | some u =>
        rw [hsk] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        obtain ⟨huwl, hurl⟩ := hs k u hsk
        exact applySubst_respectsLevel hsing u huwl hurl

mutual
  theorem varIds_applySubst_singleton {id : Nat} {t : Term Con} :
      ∀ (u : Term Con) {k : Nat},
        k ∈ (applySubst [(id, t)] u).varIds → (k ∈ u.varIds ∧ k ≠ id) ∨ (id ∈ u.varIds ∧ k ∈ t.varIds)
    | .lvar x _, k, hk => by
        simp only [applySubst, lookupSubst] at hk
        by_cases hx : id = x
        · subst hx
          simp only [beq_self_eq_true, ↓reduceIte] at hk
          exact .inr ⟨by simp [Term.varIds, Term.lvars], hk⟩
        · have hne : (id == x) = false := beq_false_of_ne hx
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Term.varIds, Term.lvars, List.map_cons,
            List.map_nil, List.mem_singleton] at hk ⊢
          subst hk; exact .inl ⟨rfl, Ne.symm hx⟩
    | .eigen _ _, _, hk => by simp [applySubst, Term.varIds, Term.lvars] at hk
    | .bvar _, _, hk => by simp [applySubst, Term.varIds, Term.lvars] at hk
    | .apply _ args, _, hk => varIdsList_applySubst_singleton args hk
    | .lam body, _, hk => varIds_applySubst_singleton body hk

  theorem varIdsList_applySubst_singleton {id : Nat} {t : Term Con} :
      ∀ (ts : List (Term Con)) {k : Nat},
        k ∈ (Term.lvarsList (applySubstList [(id, t)] ts)).map Prod.fst →
        (k ∈ (Term.lvarsList ts).map Prod.fst ∧ k ≠ id) ∨
        (id ∈ (Term.lvarsList ts).map Prod.fst ∧ k ∈ t.varIds)
    | [], _, hk => by simp [applySubstList, Term.lvarsList] at hk
    | x :: xs, _, hk => by
        simp only [applySubstList, Term.lvarsList, List.map_append, List.mem_append] at hk ⊢
        rcases hk with hkx | hkxs
        · rcases varIds_applySubst_singleton x hkx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact .inl ⟨.inl h1, h2⟩
          · exact .inr ⟨.inl h1, h2⟩
        · rcases varIdsList_applySubst_singleton xs hkxs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact .inl ⟨.inr h1, h2⟩
          · exact .inr ⟨.inr h1, h2⟩
end

mutual
  theorem lvars_applySubst_singleton {id : Nat} {t : Term Con} :
      ∀ (u : Term Con) {p : Nat × Nat},
        p ∈ (applySubst [(id, t)] u).lvars → (p ∈ u.lvars ∧ p.1 ≠ id) ∨ p ∈ t.lvars
    | .lvar x _, p, hp => by
        simp only [applySubst, lookupSubst] at hp
        by_cases hx : id = x
        · subst hx; simp only [beq_self_eq_true, ↓reduceIte] at hp; exact .inr hp
        · have hne : (id == x) = false := beq_false_of_ne hx
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Term.lvars, List.mem_singleton] at hp ⊢
          subst hp; exact .inl ⟨rfl, Ne.symm hx⟩
    | .eigen _ _, _, hp => by simp [applySubst, Term.lvars] at hp
    | .bvar _, _, hp => by simp [applySubst, Term.lvars] at hp
    | .apply _ args, _, hp => lvarsList_applySubst_singleton args hp
    | .lam body, _, hp => lvars_applySubst_singleton body hp

  theorem lvarsList_applySubst_singleton {id : Nat} {t : Term Con} :
      ∀ (ts : List (Term Con)) {p : Nat × Nat},
        p ∈ Term.lvarsList (applySubstList [(id, t)] ts) →
        (p ∈ Term.lvarsList ts ∧ p.1 ≠ id) ∨ p ∈ t.lvars
    | [], _, hp => by simp [applySubstList, Term.lvarsList] at hp
    | x :: xs, _, hp => by
        simp only [applySubstList, Term.lvarsList, List.mem_append] at hp ⊢
        rcases hp with hpx | hpxs
        · rcases lvars_applySubst_singleton x hpx with ⟨h1, h2⟩ | h3
          · exact .inl ⟨.inl h1, h2⟩
          · exact .inr h3
        · rcases lvarsList_applySubst_singleton xs hpxs with ⟨h1, h2⟩ | h3
          · exact .inl ⟨.inr h1, h2⟩
          · exact .inr h3
end

mutual
  theorem eigenLevels_applySubst_singleton {id : Nat} {t : Term Con} :
      ∀ (u : Term Con) {e : Nat},
        e ∈ (applySubst [(id, t)] u).eigenLevels → e ∈ u.eigenLevels ∨ e ∈ t.eigenLevels
    | .lvar x _, _, he => by
        simp only [applySubst, lookupSubst] at he
        by_cases hx : id = x
        · subst hx; simp only [beq_self_eq_true, ↓reduceIte] at he; exact .inr he
        · simp [beq_false_of_ne hx, Term.eigenLevels] at he
    | .eigen _ _, _, he => .inl he
    | .bvar _, _, he => by simp [applySubst, Term.eigenLevels] at he
    | .apply _ args, _, he => eigenLevelsList_applySubst_singleton args he
    | .lam body, _, he => eigenLevels_applySubst_singleton body he

  theorem eigenLevelsList_applySubst_singleton {id : Nat} {t : Term Con} :
      ∀ (ts : List (Term Con)) {e : Nat},
        e ∈ Term.eigenLevelsList (applySubstList [(id, t)] ts) →
        e ∈ Term.eigenLevelsList ts ∨ e ∈ t.eigenLevels
    | [], _, he => by simp [applySubstList, Term.eigenLevelsList] at he
    | x :: xs, _, he => by
        simp only [applySubstList, Term.eigenLevelsList, List.mem_append] at he ⊢
        rcases he with hex | hexs
        · rcases eigenLevels_applySubst_singleton x hex with h1 | h2
          · exact .inl (.inl h1)
          · exact .inr h2
        · rcases eigenLevelsList_applySubst_singleton xs hexs with h1 | h2
          · exact .inl (.inr h1)
          · exact .inr h2
end

theorem idempotent_extendSubst {s : Subst Con} {id : Nat} {t : Term Con}
    (hs : Idempotent s) (hno : id ∉ t.varIds) (htfree : t.SimplifiedUnder s) :
    Idempotent (extendSubst s id t) := by
  intro x v hx k hk
  simp only [extendSubst, lookupSubst] at hx ⊢
  have hkn : (id == k) = false := by
    apply beq_false_of_ne
    intro hEq; subst hEq
    split at hx
    · cases hx; exact hno hk
    · rw [lookupSubst_map] at hx
      cases hsx : lookupSubst s x with
      | none => rw [hsx] at hx; cases hx
      | some u =>
          rw [hsx] at hx
          simp only [Option.map_some, Option.some.injEq] at hx
          subst hx
          rcases varIds_applySubst_singleton u hk with ⟨_, hne⟩ | ⟨_, hin⟩
          · exact hne rfl
          · exact hno hin
  rw [hkn, lookupSubst_map]
  split at hx
  · cases hx; rw [htfree k hk]; rfl
  · rw [lookupSubst_map] at hx
    cases hsx : lookupSubst s x with
    | none => rw [hsx] at hx; cases hx
    | some u =>
        rw [hsx] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        subst hx
        rcases varIds_applySubst_singleton u hk with ⟨hku, _⟩ | ⟨_, hkt⟩
        · rw [hs x u hsx k hku]; rfl
        · rw [htfree k hkt]; rfl

theorem Term.AllIdsLt.mono {m n : Nat} {t : Term Con} (h : m ≤ n) (ht : t.AllIdsLt m) :
    t.AllIdsLt n := fun id hid => Nat.lt_of_lt_of_le (ht id hid) h

theorem Subst.AllIdsLt.mono {m n : Nat} {s : Subst Con} (h : m ≤ n) (hs : s.AllIdsLt m) :
    s.AllIdsLt n := fun id v hv =>
  ⟨Nat.lt_of_lt_of_le (hs id v hv).1 h, (hs id v hv).2.mono h⟩

theorem Term.WellLeveled.congr_of_lt {lvls1 lvls2 : Nat → Nat} {next : Nat} {t : Term Con}
    (hagree : ∀ k < next, lvls1 k = lvls2 k) (hlt : t.AllIdsLt next)
    (hwl : t.WellLeveled lvls1) : t.WellLeveled lvls2 := by
  intro p hp
  have hpv : p.1 ∈ t.varIds := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [← hagree p.1 (hlt p.1 hpv)]
  exact hwl p hp

theorem ScopeValid.congr_of_lt {lvls1 lvls2 : Nat → Nat} {next : Nat} {s : Subst Con}
    (hagree : ∀ k < next, lvls1 k = lvls2 k) (hlt : s.AllIdsLt next)
    (hsv : ScopeValid lvls1 s) : ScopeValid lvls2 s := by
  intro id v h
  obtain ⟨hid, hvlt⟩ := hlt id v h
  obtain ⟨hvwl, hvrl⟩ := hsv id v h
  rw [← hagree id hid]
  exact ⟨hvwl.congr_of_lt hagree hvlt, hvrl⟩

theorem lookupSubst_none_of_ge {s : Subst Con} {next id : Nat}
    (hlt : s.AllIdsLt next) (hge : next ≤ id) : lookupSubst s id = none := by
  cases h : lookupSubst s id with
  | none => rfl
  | some v => have := (hlt id v h).1; omega

theorem extendSubst_allIdsLt {s : Subst Con} {id next : Nat} {t : Term Con}
    (hs : s.AllIdsLt next) (hid : id < next) (ht : t.AllIdsLt next) :
    (extendSubst s id t).AllIdsLt next := by
  intro k v hk
  simp only [extendSubst, lookupSubst] at hk
  split at hk
  · rename_i heq
    have : id = k := eq_of_beq heq
    cases hk; subst this
    exact ⟨hid, ht⟩
  · rw [lookupSubst_map] at hk
    cases hsk : lookupSubst s k with
    | none => rw [hsk] at hk; cases hk
    | some u =>
        rw [hsk] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        obtain ⟨hklt, hult⟩ := hs k u hsk
        refine ⟨hklt, fun x hx => ?_⟩
        rcases varIds_applySubst_singleton u hx with ⟨hxu, _⟩ | ⟨_, hxt⟩
        · exact hult x hxu
        · exact ht x hxt

mutual
  theorem applySubst_allIdsLt {s : Subst Con} {next : Nat} (hs : s.AllIdsLt next) :
      ∀ (t : Term Con), t.AllIdsLt next → (applySubst s t).AllIdsLt next
    | .lvar id _, ht => by
        simp only [applySubst]
        cases h : lookupSubst s id with
        | none => exact ht
        | some v => exact (hs id v h).2
    | .eigen _ _, _ => fun _ h => by simp [applySubst, Term.varIds, Term.lvars] at h
    | .bvar _, _ => fun _ h => by simp [applySubst, Term.varIds, Term.lvars] at h
    | .apply _ args, ht => applySubstList_allIdsLt hs args ht
    | .lam body, ht => applySubst_allIdsLt hs body ht

  theorem applySubstList_allIdsLt {s : Subst Con} {next : Nat} (hs : s.AllIdsLt next) :
      ∀ (ts : List (Term Con)),
        (∀ y ∈ (Term.lvarsList ts).map Prod.fst, y < next) →
        ∀ x ∈ (Term.lvarsList (applySubstList s ts)).map Prod.fst, x < next
    | [], _ => fun _ h => by simp [applySubstList, Term.lvarsList] at h
    | a :: as, ht => fun x hx => by
        simp only [applySubstList, Term.lvarsList, List.map_append, List.mem_append] at hx
        rcases hx with hxa | hxas
        · exact applySubst_allIdsLt hs a (fun y hy => ht y (by
            simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inl hy)) x hxa
        · exact applySubstList_allIdsLt hs as (fun y hy => ht y (by
            simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inr hy)) x hxas
end

/-- Substitution `σ` extends `s` when applying `σ` after `s` equals applying `σ`. -/
def ExtendsSubst (σ s : Subst Con) : Prop :=
  ∀ t : Term Con, applySubst σ (applySubst s t) = applySubst σ t

theorem extendsSubst_trans {s3 s2 s1 : Subst Con}
    (h32 : ExtendsSubst s3 s2) (h21 : ExtendsSubst s2 s1) : ExtendsSubst s3 s1 := fun t => by
  rw [← h32 (applySubst s1 t), h21 t, h32 t]

/-! ## Compound level lowering & Martelli–Montanari scoped unification -/

/-- Collect all `(id, lvl)` pairs from `vars` whose `lvl > targetLvl`, deduplicated by `id`. -/
def highVars (targetLvl : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (id, lvl) :: rest =>
      let tail := highVars targetLvl rest
      if lvl > targetLvl && !(tail.any (fun p => p.1 == id)) then (id, lvl) :: tail else tail

theorem highVars_mem {targetLvl : Nat} :
    ∀ {vs : List (Nat × Nat)} {p : Nat × Nat}, p ∈ highVars targetLvl vs →
      p ∈ vs ∧ p.2 > targetLvl
  | [], _, h => by simp [highVars] at h
  | (id, lvl) :: rest, p, h => by
      simp only [highVars] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases List.mem_cons.mp h with rfl | htail
        · exact ⟨List.mem_cons_self .., hc.1⟩
        · obtain ⟨h1, h2⟩ := highVars_mem htail
          exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · obtain ⟨h1, h2⟩ := highVars_mem h
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem highVars_covers {targetLvl : Nat} :
    ∀ {vs : List (Nat × Nat)} {p : Nat × Nat}, p ∈ vs → p.2 > targetLvl →
      p.1 ∈ (highVars targetLvl vs).map Prod.fst
  | [], _, h, _ => nomatch h
  | (id, lvl) :: rest, p, h, hgt => by
      · rcases List.mem_cons.mp h with rfl | htail
        · simp only [highVars]
          by_cases hany : (highVars targetLvl rest).any (fun q => q.1 == id)
          · obtain ⟨q, hq, hqeq⟩ := List.any_eq_true.mp hany
            have heq : q.1 = id := eq_of_beq hqeq
            have hc : (decide (lvl > targetLvl) && !((highVars targetLvl rest).any (fun q => q.1 == id))) = false := by
              simp [hany]
            simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_map.mpr ⟨q, hq, heq⟩
          · have hc : (decide (lvl > targetLvl) && !((highVars targetLvl rest).any (fun q => q.1 == id))) = true := by
              simp [hgt, hany]
            simp only [hc, ↓reduceIte]
            simp
        · simp only [highVars]
          have ih := highVars_covers htail hgt
          split
          · exact List.mem_cons_of_mem _ ih
          · exact ih

/-- Lower every high-level logic variable in `vs` to a fresh variable at level `targetLvl`. -/
def lowerHighVars (targetLvl : Nat) :
    List (Nat × Nat) → Subst Con → Nat → Subst Con × Nat
  | [], s, next => (s, next)
  | (k, _) :: rest, s, next =>
      match lookupSubst s k with
      | some _ => lowerHighVars targetLvl rest s next
      | none => lowerHighVars targetLvl rest (extendSubst s k (.lvar next targetLvl)) (next + 1)

/-- Pure renaming function induced by `lowerHighVars` (used for the termination measure!). -/
def lowerRename : List (Nat × Nat) → Subst Con → Nat → Nat → Nat
  | [], _, _, x => x
  | (k, _) :: rest, s, next, x =>
      match lookupSubst s k with
      | some _ => lowerRename rest s next x
      | none => lowerRename rest (extendSubst s k (.lvar next 0)) (next + 1) (if x == k then next else x)

def updateLvl (lvls : Nat → Nat) (freshId targetLvl : Nat) : Nat → Nat :=
  fun k => if k == freshId then targetLvl else lvls k

theorem updateLvl_self (lvls : Nat → Nat) (f l : Nat) : updateLvl lvls f l f = l := by
  simp [updateLvl]

theorem updateLvl_of_ne (lvls : Nat → Nat) {f l k : Nat} (hne : k ≠ f) :
    updateLvl lvls f l k = lvls k := by
  simp [updateLvl, beq_false_of_ne hne]

/-- Core specification of `lowerHighVars`: preserves idempotence, ID bounds,
scope validity, substitution extension, ground valuation lifting, and acts as
a pure variable-ID renaming on simplified terms (never increasing distinct var count!). -/
theorem lowerHighVars_spec {targetLvl : Nat} :
    ∀ (vs : List (Nat × Nat)) {s : Subst Con} {next : Nat} {lvls : Nat → Nat},
      (∀ p ∈ vs, p.2 > targetLvl ∧ p.2 = lvls p.1 ∧ p.1 < next) →
      Idempotent s → s.AllIdsLt next → ScopeValid lvls s →
      let res := lowerHighVars targetLvl vs s next
      next ≤ res.2 ∧
      Idempotent res.1 ∧
      res.1.AllIdsLt res.2 ∧
      ExtendsSubst res.1 s ∧
      (∀ {id : Nat}, id ∉ vs.map Prod.fst → lookupSubst s id = none → lookupSubst res.1 id = none) ∧
      (∃ lvls' : Nat → Nat,
        (∀ k < next, lvls k = lvls' k) ∧
        ScopeValid lvls' res.1 ∧
        (∀ {ρ : Valuation Con}, GroundValuation lvls ρ → ModelsSubst ρ s →
          (∀ p ∈ vs, (ρ p.1).RespectsLevel targetLvl) →
          ∃ ρ' : Valuation Con, GroundValuation lvls' ρ' ∧ ModelsSubst ρ' res.1 ∧
            ∀ k < next, ρ k = ρ' k)) ∧
      (∃ ren : Nat → Nat,
        (∀ {id : Nat}, id ∉ vs.map Prod.fst → ren id = id) ∧
        (∀ {u : Term Con}, u.SimplifiedUnder s →
          (∀ y ∈ (applySubst res.1 u).varIds, ∃ x ∈ u.varIds, y = ren x) ∧
          (∀ e ∈ (applySubst res.1 u).eigenLevels, e ∈ u.eigenLevels) ∧
          (∀ p ∈ (applySubst res.1 u).lvars,
            (∃ q ∈ u.lvars, q.1 ∉ vs.map Prod.fst ∧ p = q) ∨ (next ≤ p.1 ∧ p.2 = targetLvl)))) := by
  intro vs
  induction vs with
  | nil =>
      intro s next lvls _ hidem hlt hsv
      refine ⟨Nat.le_refl _, hidem, hlt, applySubst_idempotent hidem,
        fun _ hnone => hnone,
        ⟨lvls, fun _ _ => rfl, hsv, fun hρ hρm _ => ⟨_, hρ, hρm, fun _ _ => rfl⟩⟩,
        ⟨id, fun _ => rfl, fun {u} hsimp => ?_⟩⟩
      simp only [lowerHighVars]
      rw [applySubst_eq_self_of_disjoint s u hsimp]
      exact ⟨fun y hy => ⟨y, hy, rfl⟩, fun e he => he,
             fun p hp => .inl ⟨p, hp, by simp, rfl⟩⟩
  | cons kv rest ih =>
      rcases kv with ⟨k, klvl⟩
      intro s next lvls hvs hidem hlt hsv
      have hkspec := hvs (k, klvl) (List.mem_cons_self ..)
      have hrest : ∀ p ∈ rest, p.2 > targetLvl ∧ p.2 = lvls p.1 ∧ p.1 < next :=
        fun p hp => hvs p (List.mem_cons_of_mem _ hp)
      simp only [lowerHighVars]
      cases hsk : lookupSubst s k with
      | some val =>
          obtain ⟨hle, hidem', hlt', hext', hkeep', ⟨lvls', hagree', hsv', hρlift'⟩, ⟨ren', hrenId', hren'⟩⟩ :=
            ih hrest hidem hlt hsv
          refine ⟨hle, hidem', hlt', hext', ?_, ⟨lvls', hagree', hsv', ?_⟩, ⟨ren', ?_, ?_⟩⟩
          · intro id hnot hnone
            exact hkeep' (fun hin => hnot (List.mem_cons_of_mem _ hin)) hnone
          · intro ρ hρ hρm hρrl
            exact hρlift' hρ hρm (fun p hp => hρrl p (List.mem_cons_of_mem _ hp))
          · intro id hnot
            exact hrenId' (fun hin => hnot (List.mem_cons_of_mem _ hin))
          · intro u hsimp
            obtain ⟨h1, h2, h3⟩ := hren' hsimp
            refine ⟨h1, h2, fun p hp => ?_⟩
            rcases h3 p hp with ⟨q, hqu, hqnot, rfl⟩ | hpl
            · have hqnek : p.1 ≠ k := fun h => by
                have hnone := hsimp p.1 (List.mem_map.mpr ⟨p, hqu, rfl⟩)
                rw [h, hsk] at hnone; cases hnone
              exact .inl ⟨p, hqu, fun hin => by
                rcases List.mem_cons.mp hin with rfl | hr
                · exact hqnek rfl
                · exact hqnot hr, rfl⟩
            · exact .inr hpl
      | none =>
          let lvls1 := updateLvl lvls next targetLvl
          let s1 := extendSubst s k (.lvar next targetLvl)
          have hagree1 : ∀ x < next, lvls x = lvls1 x := fun x hx =>
            (updateLvl_of_ne lvls (Nat.ne_of_lt hx)).symm
          have hfreshNone : lookupSubst s next = none := lookupSubst_none_of_ge hlt (Nat.le_refl _)
          have hno : k ∉ (Term.lvar (Con := Con) next targetLvl).varIds := by
            simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton]
            omega
          have htfree : (Term.lvar (Con := Con) next targetLvl).SimplifiedUnder s := by
            intro x hx
            simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hx
            subst hx; exact hfreshNone
          have hidem1 : Idempotent s1 := idempotent_extendSubst hidem hno htfree
          have hlt1 : s1.AllIdsLt (next + 1) :=
            extendSubst_allIdsLt (hlt.mono (Nat.le_succ _)) (Nat.lt_succ_of_lt hkspec.2.2) (by
              intro x hx
              simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hx
              subst hx; exact Nat.lt_succ_self _)
          have hsv1 : ScopeValid lvls1 s1 := by
            have hsv_s1 : ScopeValid lvls1 s := hsv.congr_of_lt hagree1 hlt
            refine scopeValid_extendSubst hsv_s1 ?_ ?_
            · intro p hp
              simp only [Term.lvars, List.mem_singleton] at hp; subst hp
              exact (updateLvl_self lvls next targetLvl).symm
            · refine ⟨fun e he => by simp [Term.eigenLevels] at he, fun p hp => ?_⟩
              simp only [Term.lvars, List.mem_singleton] at hp; subst hp
              rw [← hagree1 k hkspec.2.2, ← hkspec.2.1]
              exact Nat.le_of_lt hkspec.1
          have hrest1 : ∀ p ∈ rest, p.2 > targetLvl ∧ p.2 = lvls1 p.1 ∧ p.1 < next + 1 := by
            intro p hp
            obtain ⟨h1, h2, h3⟩ := hrest p hp
            exact ⟨h1, h2.trans (hagree1 p.1 h3), Nat.lt_succ_of_lt h3⟩
          obtain ⟨hle2, hidem2, hlt2, hext2, hkeep2, ⟨lvls2, hagree2, hsv2, hρlift2⟩, ⟨ren2, hrenId2, hren2⟩⟩ :=
            ih hrest1 hidem1 hlt1 hsv1
          have hext_s1 : ExtendsSubst s1 s := fun u => by
            rw [applySubst_extendSubst hsk (applySubst s u), applySubst_idempotent hidem u,
                applySubst_extendSubst hsk u]
          have hext_total : ExtendsSubst (lowerHighVars targetLvl rest s1 (next + 1)).1 s :=
            extendsSubst_trans hext2 hext_s1
          refine ⟨Nat.le_trans (Nat.le_succ _) hle2, hidem2, hlt2, hext_total, ?_, ?_, ?_⟩
          · intro id hnot hnone
            have hnek : id ≠ k := fun h => hnot (h ▸ List.mem_cons_self ..)
            have hnotr : id ∉ rest.map Prod.fst := fun hin => hnot (List.mem_cons_of_mem _ hin)
            have hs1none : lookupSubst s1 id = none := by
              simp only [s1, extendSubst, lookupSubst, beq_false_of_ne (Ne.symm hnek),
                Bool.false_eq_true, ↓reduceIte, lookupSubst_map, hnone, Option.map_none]
            exact hkeep2 hnotr hs1none
          · refine ⟨lvls2, fun x hx => (hagree1 x hx).trans (hagree2 x (Nat.lt_succ_of_lt hx)), hsv2, ?_⟩
            intro ρ hρ hρm hρrl
            let ρ1 : Valuation Con := fun x => if x == next then ρ k else ρ x
            have hρ1_agree : ∀ x < next, ρ x = ρ1 x := fun x hx => by
              simp only [ρ1, beq_false_of_ne (Nat.ne_of_lt hx), Bool.false_eq_true, ↓reduceIte]
            have hρ1_gv : GroundValuation lvls1 ρ1 := by
              intro x
              by_cases hx : x = next
              · subst hx
                simp only [ρ1, beq_self_eq_true, ↓reduceIte, lvls1, updateLvl_self]
                exact ⟨(hρ k).1, hρrl (k, klvl) (List.mem_cons_self ..), (hρ k).2.2⟩
              · have hne : (x == next) = false := beq_false_of_ne hx
                simp only [ρ1, hne, Bool.false_eq_true, ↓reduceIte, lvls1, updateLvl_of_ne lvls hx]
                exact hρ x
            have hρ1_ms : ModelsSubst ρ1 s := by
              intro x v hxv
              obtain ⟨hxlt, hvlt⟩ := hlt x v hxv
              rw [← hρ1_agree x hxlt, evalVal_congr_of_lt (fun y hy => (hρ1_agree y hy).symm) hvlt]
              exact hρm x v hxv
            have hρ1_ms1 : ModelsSubst ρ1 s1 :=
              modelsSubst_extendSubst hρ1_ms (by
                simp only [evalVal, ρ1, beq_self_eq_true, ↓reduceIte,
                  beq_false_of_ne (Nat.ne_of_lt hkspec.2.2), Bool.false_eq_true])
            have hρ1_rest : ∀ p ∈ rest, (ρ1 p.1).RespectsLevel targetLvl := by
              intro p hp
              have hpSpec := hrest p hp
              rw [← hρ1_agree p.1 hpSpec.2.2]
              exact hρrl p (List.mem_cons_of_mem _ hp)
            obtain ⟨ρ2, hρ2_gv, hρ2_ms, hρ2_agree⟩ := hρlift2 hρ1_gv hρ1_ms1 hρ1_rest
            exact ⟨ρ2, hρ2_gv, hρ2_ms, fun x hx => (hρ1_agree x hx).trans (hρ2_agree x (Nat.lt_succ_of_lt hx))⟩
          · refine ⟨fun x => ren2 (if x == k then next else x), ?_, fun {u} hsimp => ?_⟩
            · intro id hnot
              have hnek : id ≠ k := fun h => hnot (h ▸ List.mem_cons_self ..)
              have hnotr : id ∉ rest.map Prod.fst := fun hin => hnot (List.mem_cons_of_mem _ hin)
              simp only [beq_false_of_ne hnek, Bool.false_eq_true, ↓reduceIte]
              exact hrenId2 hnotr
            · have hu_eq : applySubst s1 u = applySubst [(k, .lvar next targetLvl)] u := by
                rw [applySubst_extendSubst hsk u, applySubst_eq_self_of_disjoint s u hsimp]
              have hsimp1 : (applySubst s1 u).SimplifiedUnder s1 := applySubst_simplified hidem1 u
              obtain ⟨h1, h2, h3⟩ := hren2 hsimp1
              have hrew : applySubst (lowerHighVars targetLvl rest s1 (next + 1)).1 (applySubst s1 u) =
                  applySubst (lowerHighVars targetLvl rest s1 (next + 1)).1 u := hext2 u
              rw [hrew] at h1 h2 h3
              refine ⟨?_, ?_, ?_⟩
              · intro y hy
                obtain ⟨z, hz, rfl⟩ := h1 y hy
                rw [hu_eq] at hz
                rcases varIds_applySubst_singleton u hz with ⟨hzu, hzne⟩ | ⟨hku, hzn⟩
                · exact ⟨z, hzu, by simp [beq_false_of_ne hzne]⟩
                · simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hzn
                  subst hzn
                  exact ⟨k, hku, by simp⟩
              · intro e he
                have he1 := h2 e he
                rw [hu_eq] at he1
                rcases eigenLevels_applySubst_singleton u he1 with h | h
                · exact h
                · simp [Term.eigenLevels] at h
              · intro p hp
                rcases h3 p hp with ⟨q, hqu, hqnot, rfl⟩ | ⟨hge, hpl⟩
                · rw [hu_eq] at hqu
                  rcases lvars_applySubst_singleton u hqu with ⟨hqu', hqne⟩ | hqn
                  · exact .inl ⟨p, hqu', fun hin => by
                      rcases List.mem_cons.mp hin with rfl | hr
                      · exact hqne rfl
                      · exact hqnot hr, rfl⟩
                  · simp only [Term.lvars, List.mem_singleton] at hqn
                    subst hqn; exact .inr ⟨Nat.le_refl _, rfl⟩
                · exact .inr ⟨Nat.le_trans (Nat.le_succ _) hge, hpl⟩

/-- Bind unbound `(id, lvl)` to simplified term `t`: checks occurs check (`id ∉ t`),
checks eigenvariable non-escape (`maxEigenLevel t ≤ lvl`), lowers any higher-level
logic variables inside `t` to level `lvl`, and extends `s`. -/
def bindVar (id lvl : Nat) (t : Term Con) (s : Subst Con) (next : Nat) :
    Option (Subst Con × Nat) :=
  if t.occurs id then none
  else if t.maxEigenLevel > lvl then none
  else
    let low := lowerHighVars lvl (highVars lvl t.lvars) s next
    let tLow := applySubst low.1 t
    some (extendSubst low.1 id tLow, low.2)

/-- Full soundness, scope preservation, idempotence, and variable-elimination
certificate for `bindVar`. -/
theorem bindVar_spec {id lvl : Nat} {t : Term Con} {s : Subst Con} {next : Nat} {lvls : Nat → Nat}
    {s' : Subst Con} {next' : Nat}
    (hbind : bindVar id lvl t s next = some (s', next'))
    (hid : id < next) (hlvl : lvl = lvls id) (hunbound : lookupSubst s id = none)
    (htlt : t.AllIdsLt next) (htwl : t.WellLeveled lvls) (htsimp : t.SimplifiedUnder s)
    (hidem : Idempotent s) (hlt : s.AllIdsLt next) (hsv : ScopeValid lvls s) :
    next ≤ next' ∧
    Idempotent s' ∧
    s'.AllIdsLt next' ∧
    ExtendsSubst s' s ∧
    applySubst s' (.lvar id lvl) = applySubst s' t ∧
    (∃ lvls' : Nat → Nat,
      (∀ k < next, lvls k = lvls' k) ∧
      ScopeValid lvls' s' ∧
      (∀ {ρ : Valuation Con}, GroundValuation lvls ρ → ModelsSubst ρ s →
        ρ id = evalVal ρ t →
        ∃ ρ' : Valuation Con, GroundValuation lvls' ρ' ∧ ModelsSubst ρ' s' ∧
          ∀ k < next, ρ k = ρ' k)) ∧
    (∃ ren : Nat → Nat,
      ∀ {u : Term Con}, u.SimplifiedUnder s →
        ∀ y ∈ (applySubst s' u).varIds,
          ∃ x ∈ (u.varIds ++ t.varIds), x ≠ id ∧ y = ren x) := by
  unfold bindVar at hbind
  split at hbind
  · cases hbind
  rename_i hnoOcc
  have hnoId : id ∉ t.varIds := Term.occurs_false_iff.mp (Bool.eq_false_iff.mpr hnoOcc)
  split at hbind
  · cases hbind
  rename_i hnotGt
  have hmaxLe : t.maxEigenLevel ≤ lvl := Nat.le_of_not_lt hnotGt
  simp only [Option.some.injEq, Prod.mk.injEq] at hbind
  obtain ⟨rfl, rfl⟩ := hbind
  let vs := highVars lvl t.lvars
  have hvs : ∀ p ∈ vs, p.2 > lvl ∧ p.2 = lvls p.1 ∧ p.1 < next := fun p hp => by
    obtain ⟨hpt, hgt⟩ := highVars_mem hp
    exact ⟨hgt, htwl p hpt, htlt p.1 (List.mem_map.mpr ⟨p, hpt, rfl⟩)⟩
  obtain ⟨hleL, hidemL, hltL, hextL, hkeepL, ⟨lvls', hagreeL, hsvL, hρliftL⟩, ⟨ren, hrenId, hrenL⟩⟩ :=
    lowerHighVars_spec vs hvs hidem hlt hsv
  let low := lowerHighVars lvl vs s next
  let tLow := applySubst low.1 t
  have hidNotVs : id ∉ vs.map Prod.fst := fun hin => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hin
    have hpt := (highVars_mem hp).1
    exact hnoId (List.mem_map.mpr ⟨p, hpt, rfl⟩)
  have hidUnboundL : lookupSubst low.1 id = none := hkeepL hidNotVs hunbound
  obtain ⟨htLowVars, htLowEig, htLowLvars⟩ := hrenL htsimp
  have hnoIdLow : id ∉ tLow.varIds := fun hin => by
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hin
    rcases htLowLvars p hp with ⟨q, hqt, _, rfl⟩ | ⟨hge, _⟩
    · exact hnoId (List.mem_map.mpr ⟨p, hqt, hpeq⟩)
    · omega
  have htLowSimp : tLow.SimplifiedUnder low.1 := applySubst_simplified hidemL t
  have hidem' : Idempotent (extendSubst low.1 id tLow) :=
    idempotent_extendSubst hidemL hnoIdLow htLowSimp
  have htLowLt : tLow.AllIdsLt low.2 := applySubst_allIdsLt hltL t (htlt.mono hleL)
  have hlt' : (extendSubst low.1 id tLow).AllIdsLt low.2 :=
    extendSubst_allIdsLt hltL (Nat.lt_of_lt_of_le hid hleL) htLowLt
  have hext' : ExtendsSubst (extendSubst low.1 id tLow) s := by
    have h1 : ExtendsSubst (extendSubst low.1 id tLow) low.1 := fun u => by
      rw [applySubst_extendSubst hidUnboundL (applySubst low.1 u), applySubst_idempotent hidemL u,
          applySubst_extendSubst hidUnboundL u]
    exact extendsSubst_trans h1 hextL
  have heq_id_t : applySubst (extendSubst low.1 id tLow) (.lvar id lvl) =
      applySubst (extendSubst low.1 id tLow) t := by
    rw [applySubst_extendSubst hidUnboundL (.lvar id lvl), applySubst_extendSubst hidUnboundL t]
    simp only [applySubst, hidUnboundL, lookupSubst, beq_self_eq_true, ↓reduceIte]
    have hfix : applySubst [(id, tLow)] tLow = tLow :=
      applySubst_eq_self_of_disjoint [(id, tLow)] tLow fun k hk => by
        have hne : id ≠ k := fun h => hnoIdLow (h ▸ hk)
        simp [lookupSubst, beq_false_of_ne hne]
    exact hfix.symm
  have htLowWl : tLow.WellLeveled lvls' :=
    applySubst_wellLeveled hsvL t (htwl.congr_of_lt hagreeL htlt)
  have htLowRl : tLow.RespectsLevel (lvls' id) := by
    rw [← hagreeL id hid, ← hlvl]
    refine ⟨fun e he => (Term.maxEigenLevel_le_iff.mp hmaxLe) e (htLowEig e he), fun p hp => ?_⟩
    rcases htLowLvars p hp with ⟨q, hqt, hqnot, rfl⟩ | ⟨_, hpl⟩
    · by_cases hle : p.2 ≤ lvl
      · exact hle
      · exfalso
        have hqgt : p.2 > lvl := Nat.lt_of_not_le hle
        exact hqnot (highVars_covers hqt hqgt)
    · exact Nat.le_of_eq hpl
  have hsv' : ScopeValid lvls' (extendSubst low.1 id tLow) :=
    scopeValid_extendSubst hsvL htLowWl htLowRl
  refine ⟨hleL, hidem', hlt', hext', heq_id_t, ⟨lvls', hagreeL, hsv', ?_⟩, ⟨ren, ?_⟩⟩
  · intro ρ hρ hρm hρeq
    have hρ_rl_id : (ρ id).RespectsLevel lvl := by
      rw [hlvl]; exact (hρ id).2.1
    have hρ_vs : ∀ p ∈ vs, (ρ p.1).RespectsLevel lvl := fun p hp => by
      have hpt := (highVars_mem hp).1
      exact respectsLevel_var_of_evalVal ρ t (hρeq ▸ hρ_rl_id) p hpt
    obtain ⟨ρ', hρ'gv, hρ'm, hρ'agree⟩ := hρliftL hρ hρm hρ_vs
    refine ⟨ρ', hρ'gv, ?_, hρ'agree⟩
    refine modelsSubst_extendSubst hρ'm ?_
    rw [evalVal_applySubst_of_models hρ'm t, ← hρ'agree id hid,
        ← evalVal_congr_of_lt hρ'agree htlt]
    exact hρeq
  · intro u husimp y hy
    rw [applySubst_extendSubst hidUnboundL u] at hy
    obtain ⟨huLowVars, _, _⟩ := hrenL husimp
    rcases varIds_applySubst_singleton (applySubst low.1 u) hy with ⟨hyu, hyne⟩ | ⟨_, hyt⟩
    · obtain ⟨x, hxu, rfl⟩ := huLowVars y hyu
      have hxne : x ≠ id := fun h => by
        subst h; rw [hrenId hidNotVs] at hyne; exact hyne rfl
      exact ⟨x, List.mem_append_left _ hxu, hxne, rfl⟩
    · obtain ⟨x, hxt, rfl⟩ := htLowVars y hyt
      have hxne : x ≠ id := fun h => hnoId (h ▸ hxt)
      exact ⟨x, List.mem_append_right _ hxt, hxne, rfl⟩

/-- Pure syntactic termination invariant for `lowerHighVars` (independent of `lvls` / `ScopeValid`). -/
private theorem lowerHighVars_syn {targetLvl : Nat} :
    ∀ (vs : List (Nat × Nat)) {s : Subst Con} {next : Nat},
      (∀ p ∈ vs, p.1 < next) → Idempotent s → s.AllIdsLt next →
      let res := lowerHighVars targetLvl vs s next
      next ≤ res.2 ∧ Idempotent res.1 ∧ res.1.AllIdsLt res.2 ∧ ExtendsSubst res.1 s ∧
      (∀ {id : Nat}, id ∉ vs.map Prod.fst → lookupSubst s id = none → lookupSubst res.1 id = none) ∧
      (∃ ren : Nat → Nat,
        (∀ {id : Nat}, id ∉ vs.map Prod.fst → ren id = id) ∧
        (∀ {u : Term Con}, u.SimplifiedUnder s →
          (∀ y ∈ (applySubst res.1 u).varIds, ∃ x ∈ u.varIds, y = ren x) ∧
          (∀ y ∈ (applySubst res.1 u).varIds, y ∈ u.varIds ∨ next ≤ y)))
  | [], s, next, _, hidem, hlt =>
      ⟨Nat.le_refl _, hidem, hlt, applySubst_idempotent hidem, fun _ h => h,
       ⟨id, fun _ => rfl, fun {u} hsimp => by
         simp only [lowerHighVars]
         rw [applySubst_eq_self_of_disjoint s u hsimp]
         exact ⟨fun y hy => ⟨y, hy, rfl⟩, fun y hy => .inl hy⟩⟩⟩
  | (k, klvl) :: rest, s, next, hvs, hidem, hlt => by
      have hklt : k < next := hvs (k, klvl) (List.mem_cons_self ..)
      have hrest : ∀ p ∈ rest, p.1 < next := fun p hp => hvs p (List.mem_cons_of_mem _ hp)
      simp only [lowerHighVars]
      cases hsk : lookupSubst s k with
      | some _ =>
          obtain ⟨hle, hidem', hlt', hext', hkeep', ⟨ren', hrenId', hren'⟩⟩ :=
            lowerHighVars_syn rest hrest hidem hlt
          exact ⟨hle, hidem', hlt', hext',
            fun hnot hnone => hkeep' (fun h => hnot (List.mem_cons_of_mem _ h)) hnone,
            ⟨ren', fun hnot => hrenId' (fun h => hnot (List.mem_cons_of_mem _ h)), hren'⟩⟩
      | none =>
          let s1 := extendSubst s k (.lvar next targetLvl)
          have hfreshNone : lookupSubst s next = none := lookupSubst_none_of_ge hlt (Nat.le_refl _)
          have hno : k ∉ (Term.lvar (Con := Con) next targetLvl).varIds := by
            simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton]; omega
          have htfree : (Term.lvar (Con := Con) next targetLvl).SimplifiedUnder s := by
            intro x hx
            simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hx
            subst hx; exact hfreshNone
          have hidem1 : Idempotent s1 := idempotent_extendSubst hidem hno htfree
          have hlt1 : s1.AllIdsLt (next + 1) :=
            extendSubst_allIdsLt (hlt.mono (Nat.le_succ _)) (Nat.lt_succ_of_lt hklt) (by
              intro x hx
              simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hx
              subst hx; exact Nat.lt_succ_self _)
          have hext1 : ExtendsSubst s1 s := fun u => by
            rw [applySubst_extendSubst hsk (applySubst s u), applySubst_idempotent hidem u,
                applySubst_extendSubst hsk u]
          have hrest1 : ∀ p ∈ rest, p.1 < next + 1 := fun p hp => Nat.lt_succ_of_lt (hrest p hp)
          obtain ⟨hle2, hidem2, hlt2, hext2, hkeep2, ⟨ren2, hrenId2, hren2⟩⟩ :=
            lowerHighVars_syn rest hrest1 hidem1 hlt1
          refine ⟨Nat.le_trans (Nat.le_succ _) hle2, hidem2, hlt2, extendsSubst_trans hext2 hext1, ?_, ?_⟩
          · intro id hnot hnone
            have hnek : id ≠ k := fun h => hnot (h ▸ List.mem_cons_self ..)
            have hnotr : id ∉ rest.map Prod.fst := fun hin => hnot (List.mem_cons_of_mem _ hin)
            have hs1none : lookupSubst s1 id = none := by
              simp only [s1, extendSubst, lookupSubst, beq_false_of_ne (Ne.symm hnek),
                Bool.false_eq_true, ↓reduceIte, lookupSubst_map, hnone, Option.map_none]
            exact hkeep2 hnotr hs1none
          · refine ⟨fun x => ren2 (if x == k then next else x), ?_, fun {u} hsimp => ?_⟩
            · intro id hnot
              have hnek : id ≠ k := fun h => hnot (h ▸ List.mem_cons_self ..)
              have hnotr : id ∉ rest.map Prod.fst := fun hin => hnot (List.mem_cons_of_mem _ hin)
              simp only [beq_false_of_ne hnek, Bool.false_eq_true, ↓reduceIte]
              exact hrenId2 hnotr
            · have hu_eq : applySubst s1 u = applySubst [(k, .lvar next targetLvl)] u := by
                rw [applySubst_extendSubst hsk u, applySubst_eq_self_of_disjoint s u hsimp]
              have hsimp1 : (applySubst s1 u).SimplifiedUnder s1 := applySubst_simplified hidem1 u
              obtain ⟨h1, h2⟩ := hren2 hsimp1
              have hrew := hext2 u
              rw [hrew] at h1 h2
              refine ⟨fun y hy => ?_, fun y hy => ?_⟩
              · obtain ⟨z, hz, rfl⟩ := h1 y hy
                rw [hu_eq] at hz
                rcases varIds_applySubst_singleton u hz with ⟨hzu, hzne⟩ | ⟨hku, hzn⟩
                · exact ⟨z, hzu, by simp [beq_false_of_ne hzne]⟩
                · simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hzn
                  subst hzn
                  exact ⟨k, hku, by simp⟩
              · rcases h2 y hy with hy1 | hge
                · rw [hu_eq] at hy1
                  rcases varIds_applySubst_singleton u hy1 with ⟨hyu, _⟩ | ⟨_, hyn⟩
                  · exact .inl hyu
                  · simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hyn
                    subst hyn; exact .inr (Nat.le_refl _)
                · exact .inr (Nat.le_trans (Nat.le_succ _) hge)

/-- Pure syntactic termination certificate for `bindVar`. -/
private theorem bindVar_syn {id lvl : Nat} {t : Term Con} {s : Subst Con} {next : Nat}
    {s' : Subst Con} {next' : Nat}
    (hbind : bindVar id lvl t s next = some (s', next'))
    (hid : id < next) (hunbound : lookupSubst s id = none)
    (htlt : t.AllIdsLt next) (htsimp : t.SimplifiedUnder s)
    (hidem : Idempotent s) (hlt : s.AllIdsLt next) :
    next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s ∧
    (∃ ren : Nat → Nat,
      ∀ {u : Term Con}, u.SimplifiedUnder s →
        ∀ y ∈ (applySubst s' u).varIds,
          ∃ x ∈ (u.varIds ++ t.varIds), x ≠ id ∧ y = ren x) := by
  unfold bindVar at hbind
  split at hbind
  · cases hbind
  rename_i hnoOcc
  have hnoId : id ∉ t.varIds := Term.occurs_false_iff.mp (Bool.eq_false_iff.mpr hnoOcc)
  split at hbind
  · cases hbind
  simp only [Option.some.injEq, Prod.mk.injEq] at hbind
  obtain ⟨rfl, rfl⟩ := hbind
  let vs := highVars lvl t.lvars
  have hvs : ∀ p ∈ vs, p.1 < next := fun p hp =>
    htlt p.1 (List.mem_map.mpr ⟨p, (highVars_mem hp).1, rfl⟩)
  obtain ⟨hleL, hidemL, hltL, hextL, hkeepL, ⟨ren, hrenId, hrenL⟩⟩ :=
    lowerHighVars_syn (targetLvl := lvl) vs hvs hidem hlt
  let low := lowerHighVars lvl vs s next
  let tLow := applySubst low.1 t
  have hidNotVs : id ∉ vs.map Prod.fst := fun hin => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hin
    exact hnoId (List.mem_map.mpr ⟨p, (highVars_mem hp).1, rfl⟩)
  have hidUnboundL : lookupSubst low.1 id = none := hkeepL hidNotVs hunbound
  have hnoIdLow : id ∉ tLow.varIds := fun hin => by
    rcases (hrenL htsimp).2 id hin with hmem | hge
    · exact hnoId hmem
    · omega
  have htLowSimp : tLow.SimplifiedUnder low.1 := applySubst_simplified hidemL t
  have hidem' : Idempotent (extendSubst low.1 id tLow) :=
    idempotent_extendSubst hidemL hnoIdLow htLowSimp
  have htLowLt : tLow.AllIdsLt low.2 := applySubst_allIdsLt hltL t (htlt.mono hleL)
  have hlt' : (extendSubst low.1 id tLow).AllIdsLt low.2 :=
    extendSubst_allIdsLt hltL (Nat.lt_of_lt_of_le hid hleL) htLowLt
  have hext' : ExtendsSubst (extendSubst low.1 id tLow) s := by
    have h1 : ExtendsSubst (extendSubst low.1 id tLow) low.1 := fun u => by
      rw [applySubst_extendSubst hidUnboundL (applySubst low.1 u), applySubst_idempotent hidemL u,
          applySubst_extendSubst hidUnboundL u]
    exact extendsSubst_trans h1 hextL
  refine ⟨hleL, hidem', hlt', hext', ⟨ren, fun {u} husimp y hy => ?_⟩⟩
  rw [applySubst_extendSubst hidUnboundL u] at hy
  rcases varIds_applySubst_singleton (applySubst low.1 u) hy with ⟨hyu, hyne⟩ | ⟨_, hyt⟩
  · obtain ⟨x, hxu, rfl⟩ := (hrenL husimp).1 y hyu
    have hxne : x ≠ id := fun h => by
      subst h; rw [hrenId hidNotVs] at hyne; exact hyne rfl
    exact ⟨x, List.mem_append_left _ hxu, hxne, rfl⟩
  · obtain ⟨x, hxt, rfl⟩ := (hrenL htsimp).1 y hyt
    have hxne : x ≠ id := fun h => hnoId (h ▸ hxt)
    exact ⟨x, List.mem_append_right _ hxt, hxne, rfl⟩

/-! ## Worklist equations, measure, and fuel-free Martelli–Montanari unification -/

abbrev EqList (Con : Type) := List (Term Con × Term Con)

def eqsVars (eqs : EqList Con) : List Nat :=
  eqs.foldr (fun p acc => p.1.varIds ++ p.2.varIds ++ acc) []

def eqsSize (eqs : EqList Con) : Nat :=
  eqs.foldr (fun p acc => p.1.size + p.2.size + acc) 0

def distinctVarCount (eqs : EqList Con) : Nat := (dedup (eqsVars eqs)).length

def EqsSimplified (s : Subst Con) (eqs : EqList Con) : Prop :=
  ∀ p ∈ eqs, p.1.SimplifiedUnder s ∧ p.2.SimplifiedUnder s

def EqsAllIdsLt (next : Nat) (eqs : EqList Con) : Prop :=
  ∀ p ∈ eqs, p.1.AllIdsLt next ∧ p.2.AllIdsLt next

def EqsWellLeveled (lvls : Nat → Nat) (eqs : EqList Con) : Prop :=
  ∀ p ∈ eqs, p.1.WellLeveled lvls ∧ p.2.WellLeveled lvls

def applySubstEqs (s : Subst Con) (eqs : EqList Con) : EqList Con :=
  eqs.map (fun p => (applySubst s p.1, applySubst s p.2))

def zipEqs : List (Term Con) → List (Term Con) → Option (EqList Con)
  | [], [] => some []
  | a :: as, b :: bs => (zipEqs as bs).map (fun rest => (a, b) :: rest)
  | _, _ => none

theorem eqsVars_cons (p : Term Con × Term Con) (rest : EqList Con) :
    eqsVars (p :: rest) = p.1.varIds ++ p.2.varIds ++ eqsVars rest := rfl

theorem eqsSize_cons (p : Term Con × Term Con) (rest : EqList Con) :
    eqsSize (p :: rest) = p.1.size + p.2.size + eqsSize rest := rfl

theorem eqsVars_append : ∀ (xs ys : EqList Con), eqsVars (xs ++ ys) = eqsVars xs ++ eqsVars ys
  | [], _ => rfl
  | p :: xs, ys => by simp [eqsVars_cons, eqsVars_append xs ys, List.append_assoc]

theorem eqsSize_append : ∀ (xs ys : EqList Con), eqsSize (xs ++ ys) = eqsSize xs + eqsSize ys
  | [], _ => by simp [eqsSize]
  | p :: xs, ys => by simp [eqsSize_cons, eqsSize_append xs ys]; omega

theorem zipEqs_vars : ∀ {as bs : List (Term Con)} {eqs : EqList Con},
    zipEqs as bs = some eqs →
    ∀ x ∈ eqsVars eqs, x ∈ (Term.lvarsList as).map Prod.fst ∨ x ∈ (Term.lvarsList bs).map Prod.fst
  | [], [], _, h, x, hx => by
      simp [zipEqs] at h; subst h; simp [eqsVars] at hx
  | _ :: _, [], _, h, _, _ => by simp [zipEqs] at h
  | [], _ :: _, _, h, _, _ => by simp [zipEqs] at h
  | a :: as, b :: bs, eqs, h, x, hx => by
      simp only [zipEqs, Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      simp only [eqsVars_cons, List.mem_append] at hx
      simp only [Term.lvarsList, List.map_append, List.mem_append]
      rcases hx with (ha | hb) | hxr
      · exact .inl (.inl ha)
      · exact .inr (.inl hb)
      · rcases zipEqs_vars hrest x hxr with h1 | h2
        · exact .inl (.inr h1)
        · exact .inr (.inr h2)

theorem zipEqs_size : ∀ {as bs : List (Term Con)} {eqs : EqList Con},
    zipEqs as bs = some eqs → eqsSize eqs = Term.sizeList as + Term.sizeList bs
  | [], [], _, h => by simp [zipEqs] at h; subst h; simp [eqsSize, Term.sizeList]
  | _ :: _, [], _, h => by simp [zipEqs] at h
  | [], _ :: _, _, h => by simp [zipEqs] at h
  | a :: as, b :: bs, eqs, h => by
      simp only [zipEqs, Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      have ih := zipEqs_size hrest
      simp only [eqsSize_cons, Term.sizeList]
      omega

theorem zipEqs_simplified {s : Subst Con} : ∀ {as bs : List (Term Con)} {eqs : EqList Con},
    zipEqs as bs = some eqs →
    (∀ id ∈ (Term.lvarsList as).map Prod.fst, lookupSubst s id = none) →
    (∀ id ∈ (Term.lvarsList bs).map Prod.fst, lookupSubst s id = none) →
    EqsSimplified s eqs
  | [], [], _, h, _, _ => by simp [zipEqs] at h; subst h; intro _ hp; cases hp
  | _ :: _, [], _, h, _, _ => by simp [zipEqs] at h
  | [], _ :: _, _, h, _, _ => by simp [zipEqs] at h
  | a :: as, b :: bs, eqs, h, ha, hb => by
      simp only [zipEqs, Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpr
      · refine ⟨fun id hid => ha id ?_, fun id hid => hb id ?_⟩
        · simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inl hid
        · simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inl hid
      · exact zipEqs_simplified hrest
          (fun id hid => ha id (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inr hid))
          (fun id hid => hb id (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inr hid))
          p hpr

theorem zipEqs_allIdsLt {next : Nat} : ∀ {as bs : List (Term Con)} {eqs : EqList Con},
    zipEqs as bs = some eqs →
    (∀ id ∈ (Term.lvarsList as).map Prod.fst, id < next) →
    (∀ id ∈ (Term.lvarsList bs).map Prod.fst, id < next) →
    EqsAllIdsLt next eqs
  | [], [], _, h, _, _ => by simp [zipEqs] at h; subst h; intro _ hp; cases hp
  | _ :: _, [], _, h, _, _ => by simp [zipEqs] at h
  | [], _ :: _, _, h, _, _ => by simp [zipEqs] at h
  | a :: as, b :: bs, eqs, h, ha, hb => by
      simp only [zipEqs, Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpr
      · refine ⟨fun id hid => ha id ?_, fun id hid => hb id ?_⟩
        · simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inl hid
        · simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inl hid
      · exact zipEqs_allIdsLt hrest
          (fun id hid => ha id (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inr hid))
          (fun id hid => hb id (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inr hid))
          p hpr

theorem zipEqs_wellLeveled {lvls : Nat → Nat} : ∀ {as bs : List (Term Con)} {eqs : EqList Con},
    zipEqs as bs = some eqs →
    (∀ a ∈ as, a.WellLeveled lvls) → (∀ b ∈ bs, b.WellLeveled lvls) →
    EqsWellLeveled lvls eqs
  | [], [], _, h, _, _ => by simp [zipEqs] at h; subst h; intro _ hp; cases hp
  | _ :: _, [], _, h, _, _ => by simp [zipEqs] at h
  | [], _ :: _, _, h, _, _ => by simp [zipEqs] at h
  | a :: as, b :: bs, eqs, h, ha, hb => by
      simp only [zipEqs, Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpr
      · exact ⟨ha a (List.mem_cons_self ..), hb b (List.mem_cons_self ..)⟩
      · exact zipEqs_wellLeveled hrest
          (fun x hx => ha x (List.mem_cons_of_mem _ hx))
          (fun x hx => hb x (List.mem_cons_of_mem _ hx)) p hpr

theorem zipEqs_applySubst_iff {σ : Subst Con} : ∀ {as bs : List (Term Con)} {eqs : EqList Con},
    zipEqs as bs = some eqs →
    ((∀ p ∈ eqs, applySubst σ p.1 = applySubst σ p.2) ↔ applySubstList σ as = applySubstList σ bs)
  | [], [], _, h => by simp [zipEqs] at h; subst h; simp [applySubstList]
  | _ :: _, [], _, h => by simp [zipEqs] at h
  | [], _ :: _, _, h => by simp [zipEqs] at h
  | a :: as, b :: bs, eqs, h => by
      simp only [zipEqs, Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      simp only [applySubstList, List.cons.injEq, List.mem_cons, forall_eq_or_imp,
        zipEqs_applySubst_iff hrest]

theorem zipEqs_evalVal_iff {ρ : Valuation Con} : ∀ {as bs : List (Term Con)} {eqs : EqList Con},
    zipEqs as bs = some eqs →
    ((∀ p ∈ eqs, evalVal ρ p.1 = evalVal ρ p.2) ↔ evalValList ρ as = evalValList ρ bs)
  | [], [], _, h => by simp [zipEqs] at h; subst h; simp [evalValList]
  | _ :: _, [], _, h => by simp [zipEqs] at h
  | [], _ :: _, _, h => by simp [zipEqs] at h
  | a :: as, b :: bs, eqs, h => by
      simp only [zipEqs, Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      simp only [evalValList, List.cons.injEq, List.mem_cons, forall_eq_or_imp,
        zipEqs_evalVal_iff hrest]

theorem zipEqs_none_ne_evalVal {ρ : Valuation Con} : ∀ {as bs : List (Term Con)},
    zipEqs as bs = none → evalValList ρ as ≠ evalValList ρ bs
  | [], [], h => by simp [zipEqs] at h
  | _ :: _, [], _ => by simp [evalValList]
  | [], _ :: _, _ => by simp [evalValList]
  | a :: as, b :: bs, h => by
      simp only [zipEqs, Option.map_eq_none_iff] at h
      intro heq
      simp only [evalValList, List.cons.injEq] at heq
      exact zipEqs_none_ne_evalVal h heq.2

private theorem applySubstEqs_vars {s' : Subst Con} {ren : Nat → Nat} {id : Nat} {t : Term Con}
    {s : Subst Con}
    (hren : ∀ {u : Term Con}, u.SimplifiedUnder s →
      ∀ y ∈ (applySubst s' u).varIds, ∃ x ∈ (u.varIds ++ t.varIds), x ≠ id ∧ y = ren x) :
    ∀ {rest : EqList Con}, EqsSimplified s rest →
      ∀ y ∈ eqsVars (applySubstEqs s' rest),
        ∃ x ∈ (eqsVars rest ++ t.varIds), x ≠ id ∧ y = ren x
  | [], _, _, hy => by simp [applySubstEqs, eqsVars] at hy
  | (u1, u2) :: rest, hsimp, y, hy => by
      have h12 := hsimp (u1, u2) (List.mem_cons_self ..)
      have hrest : EqsSimplified s rest := fun p hp => hsimp p (List.mem_cons_of_mem _ hp)
      simp only [applySubstEqs, List.map_cons, eqsVars_cons, List.mem_append] at hy
      rcases hy with (hy1 | hy2) | hyr
      · obtain ⟨x, hx, hne, rfl⟩ := hren h12.1 y hy1
        rcases List.mem_append.mp hx with hxu | hxt
        · exact ⟨x, by simp [eqsVars_cons, hxu], hne, rfl⟩
        · exact ⟨x, by simp [eqsVars_cons, hxt], hne, rfl⟩
      · obtain ⟨x, hx, hne, rfl⟩ := hren h12.2 y hy2
        rcases List.mem_append.mp hx with hxu | hxt
        · exact ⟨x, by simp [eqsVars_cons, hxu], hne, rfl⟩
        · exact ⟨x, by simp [eqsVars_cons, hxt], hne, rfl⟩
      · obtain ⟨x, hx, hne, rfl⟩ := applySubstEqs_vars hren hrest y hyr
        rcases List.mem_append.mp hx with hxr | hxt
        · exact ⟨x, by simp [eqsVars_cons, hxr], hne, rfl⟩
        · exact ⟨x, by simp [eqsVars_cons, hxt], hne, rfl⟩

private theorem distinctVarCount_bind_lt {id lvl : Nat} {t u1 u2 : Term Con} {rest : EqList Con}
    {s s' : Subst Con} {next next' : Nat}
    (hbind : bindVar id lvl t s next = some (s', next'))
    (hid : id < next) (hunbound : lookupSubst s id = none)
    (htlt : t.AllIdsLt next) (htsimp : t.SimplifiedUnder s)
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (hrestSimp : EqsSimplified s rest)
    (hidIn : id ∈ eqsVars ((u1, u2) :: rest))
    (htSub : ∀ x ∈ t.varIds, x ∈ eqsVars ((u1, u2) :: rest)) :
    distinctVarCount (applySubstEqs s' rest) < distinctVarCount ((u1, u2) :: rest) := by
  obtain ⟨_, _, _, _, ⟨ren, hren⟩⟩ :=
    bindVar_syn hbind hid hunbound htlt htsimp hidem hlt
  let allV := eqsVars ((u1, u2) :: rest)
  let filt := allV.filter (fun x => x != id)
  have hsubMap : ∀ y ∈ eqsVars (applySubstEqs s' rest), y ∈ filt.map ren := fun y hy => by
    obtain ⟨x, hx, hne, rfl⟩ := applySubstEqs_vars hren hrestSimp y hy
    have hxAll : x ∈ allV := by
      rcases List.mem_append.mp hx with hxr | hxt
      · simp [allV, eqsVars_cons, hxr]
      · exact htSub x hxt
    have hxFilt : x ∈ filt := List.mem_filter.mpr ⟨hxAll, by simp [bne_iff_ne, hne]⟩
    exact List.mem_map_of_mem hxFilt
  have h1 : distinctVarCount (applySubstEqs s' rest) ≤ (dedup (filt.map ren)).length :=
    dedup_length_le_of_subset hsubMap
  have h2 : (dedup (filt.map ren)).length ≤ (dedup filt).length :=
    dedup_map_length_le ren filt
  have h3 : (dedup filt).length < (dedup allV).length :=
    dedup_length_lt_of_ssubset (fun x hx => (List.mem_filter.mp hx).1) hidIn
      (fun hin => by have := (List.mem_filter.mp hin).2; simp at this)
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3

/-- Syntactic invariant maintained across Martelli–Montanari worklist steps. -/
structure UnifyInv (eqs : EqList Con) (s : Subst Con) (next : Nat) : Prop where
  idem : Idempotent s
  sLt : s.AllIdsLt next
  eqsLt : EqsAllIdsLt next eqs
  eqsSimp : EqsSimplified s eqs

private theorem unifyInv_bind {id lvl : Nat} {t : Term Con} {rest : EqList Con}
    {s s' : Subst Con} {next next' : Nat}
    (hbind : bindVar id lvl t s next = some (s', next'))
    (hid : id < next) (hunbound : lookupSubst s id = none)
    (htlt : t.AllIdsLt next) (htsimp : t.SimplifiedUnder s)
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (hrestLt : EqsAllIdsLt next rest) :
    UnifyInv (applySubstEqs s' rest) s' next' := by
  obtain ⟨hle, hidem', hlt', _, _⟩ := bindVar_syn hbind hid hunbound htlt htsimp hidem hlt
  refine ⟨hidem', hlt', ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hq1, hq2⟩ := hrestLt q hq
    exact ⟨applySubst_allIdsLt hlt' q.1 (hq1.mono hle),
           applySubst_allIdsLt hlt' q.2 (hq2.mono hle)⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨applySubst_simplified hidem' q.1, applySubst_simplified hidem' q.2⟩

/-- Fuel-free Martelli–Montanari unification over a simplified equation worklist,
with occurs check and compound Miller eigenvariable level lowering. -/
def unifyWorklist [DecidableEq Con] :
    (eqs : EqList Con) → (s : Subst Con) → (next : Nat) →
    UnifyInv eqs s next → Option (Subst Con × Nat)
  | [], s, next, _ => some (s, next)
  | (u1, u2) :: rest, s, next, inv =>
      have hrestLt : EqsAllIdsLt next rest := fun p hp => inv.eqsLt p (List.mem_cons_of_mem _ hp)
      have hrestSimp : EqsSimplified s rest := fun p hp => inv.eqsSimp p (List.mem_cons_of_mem _ hp)
      match u1, u2 with
      | .lvar i1 l1, .lvar i2 l2 =>
          if i1 == i2 then
            have hdec : Prod.Lex (· < ·) (· < ·)
                (distinctVarCount rest, eqsSize rest)
                (distinctVarCount ((.lvar i1 l1, .lvar i2 l2) :: rest),
                 eqsSize ((.lvar i1 l1, .lvar i2 l2) :: rest)) := by
              by_cases hltv : distinctVarCount rest < distinctVarCount ((.lvar i1 l1, .lvar i2 l2) :: rest)
              · exact Prod.Lex.left _ _ hltv
              · have hle : distinctVarCount rest ≤ distinctVarCount ((.lvar i1 l1, .lvar i2 l2) :: rest) :=
                  dedup_length_le_of_subset fun x hx => by simp [eqsVars_cons, hx]
                have heq : distinctVarCount rest = distinctVarCount ((.lvar i1 l1, .lvar i2 l2) :: rest) := by omega
                rw [heq]
                exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size])
            unifyWorklist rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩
          else
            match hbind : bindVar i1 l1 (.lvar i2 l2) s next with
            | none => none
            | some (s', next') =>
                have hu12Lt := inv.eqsLt (.lvar i1 l1, .lvar i2 l2) (List.mem_cons_self ..)
                have hu12Simp := inv.eqsSimp (.lvar i1 l1, .lvar i2 l2) (List.mem_cons_self ..)
                have hid : i1 < next := hu12Lt.1 i1 (by simp [Term.varIds, Term.lvars])
                have hunb : lookupSubst s i1 = none := hu12Simp.1 i1 (by simp [Term.varIds, Term.lvars])
                have hdec : Prod.Lex (· < ·) (· < ·)
                    (distinctVarCount (applySubstEqs s' rest), eqsSize (applySubstEqs s' rest))
                    (distinctVarCount ((.lvar i1 l1, .lvar i2 l2) :: rest),
                     eqsSize ((.lvar i1 l1, .lvar i2 l2) :: rest)) :=
                  Prod.Lex.left _ _ (distinctVarCount_bind_lt hbind hid hunb hu12Lt.2 hu12Simp.2
                    inv.idem inv.sLt hrestSimp
                    (by simp [eqsVars_cons, Term.varIds, Term.lvars])
                    (fun x hx => by simp [eqsVars_cons, hx]))
                unifyWorklist (applySubstEqs s' rest) s' next'
                  (unifyInv_bind hbind hid hunb hu12Lt.2 hu12Simp.2 inv.idem inv.sLt hrestLt)
      | .lvar id lvl, t =>
          match hbind : bindVar id lvl t s next with
          | none => none
          | some (s', next') =>
              have hu12Lt := inv.eqsLt (.lvar id lvl, t) (List.mem_cons_self ..)
              have hu12Simp := inv.eqsSimp (.lvar id lvl, t) (List.mem_cons_self ..)
              have hid : id < next := hu12Lt.1 id (by simp [Term.varIds, Term.lvars])
              have hunb : lookupSubst s id = none := hu12Simp.1 id (by simp [Term.varIds, Term.lvars])
              have hdec : Prod.Lex (· < ·) (· < ·)
                  (distinctVarCount (applySubstEqs s' rest), eqsSize (applySubstEqs s' rest))
                  (distinctVarCount ((.lvar id lvl, t) :: rest), eqsSize ((.lvar id lvl, t) :: rest)) :=
                Prod.Lex.left _ _ (distinctVarCount_bind_lt hbind hid hunb hu12Lt.2 hu12Simp.2
                  inv.idem inv.sLt hrestSimp
                  (by simp [eqsVars_cons, Term.varIds, Term.lvars])
                  (fun x hx => by simp [eqsVars_cons, hx]))
              unifyWorklist (applySubstEqs s' rest) s' next'
                (unifyInv_bind hbind hid hunb hu12Lt.2 hu12Simp.2 inv.idem inv.sLt hrestLt)
      | t, .lvar id lvl =>
          match hbind : bindVar id lvl t s next with
          | none => none
          | some (s', next') =>
              have hu12Lt := inv.eqsLt (t, .lvar id lvl) (List.mem_cons_self ..)
              have hu12Simp := inv.eqsSimp (t, .lvar id lvl) (List.mem_cons_self ..)
              have hid : id < next := hu12Lt.2 id (by simp [Term.varIds, Term.lvars])
              have hunb : lookupSubst s id = none := hu12Simp.2 id (by simp [Term.varIds, Term.lvars])
              have hdec : Prod.Lex (· < ·) (· < ·)
                  (distinctVarCount (applySubstEqs s' rest), eqsSize (applySubstEqs s' rest))
                  (distinctVarCount ((t, .lvar id lvl) :: rest), eqsSize ((t, .lvar id lvl) :: rest)) :=
                Prod.Lex.left _ _ (distinctVarCount_bind_lt hbind hid hunb hu12Lt.1 hu12Simp.1
                  inv.idem inv.sLt hrestSimp
                  (by simp [eqsVars_cons, Term.varIds, Term.lvars])
                  (fun x hx => by simp [eqsVars_cons, hx]))
              unifyWorklist (applySubstEqs s' rest) s' next'
                (unifyInv_bind hbind hid hunb hu12Lt.1 hu12Simp.1 inv.idem inv.sLt hrestLt)
      | .eigen i1 l1, .eigen i2 l2 =>
          if i1 == i2 && l1 == l2 then
            have hdec : Prod.Lex (· < ·) (· < ·)
                (distinctVarCount rest, eqsSize rest)
                (distinctVarCount ((.eigen i1 l1, .eigen i2 l2) :: rest),
                 eqsSize ((.eigen i1 l1, .eigen i2 l2) :: rest)) := by
              have heq : distinctVarCount rest = distinctVarCount ((.eigen i1 l1, .eigen i2 l2) :: rest) := by
                simp [distinctVarCount, eqsVars_cons, Term.varIds, Term.lvars]
              rw [heq]
              exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size])
            unifyWorklist rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩
          else none
      | .bvar i1, .bvar i2 =>
          if i1 == i2 then
            have hdec : Prod.Lex (· < ·) (· < ·)
                (distinctVarCount rest, eqsSize rest)
                (distinctVarCount ((.bvar i1, .bvar i2) :: rest),
                 eqsSize ((.bvar i1, .bvar i2) :: rest)) := by
              have heq : distinctVarCount rest = distinctVarCount ((.bvar i1, .bvar i2) :: rest) := by
                simp [distinctVarCount, eqsVars_cons, Term.varIds, Term.lvars]
              rw [heq]
              exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size])
            unifyWorklist rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩
          else none
      | .lam b1, .lam b2 =>
          have hu12Lt := inv.eqsLt (.lam b1, .lam b2) (List.mem_cons_self ..)
          have hu12Simp := inv.eqsSimp (.lam b1, .lam b2) (List.mem_cons_self ..)
          have hdec : Prod.Lex (· < ·) (· < ·)
              (distinctVarCount ((b1, b2) :: rest), eqsSize ((b1, b2) :: rest))
              (distinctVarCount ((.lam b1, .lam b2) :: rest),
               eqsSize ((.lam b1, .lam b2) :: rest)) := by
            have heq : distinctVarCount ((b1, b2) :: rest) =
                distinctVarCount ((.lam b1, .lam b2) :: rest) := by
              simp [distinctVarCount, eqsVars_cons, Term.varIds, Term.lvars]
            rw [heq]
            exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size]; omega)
          unifyWorklist ((b1, b2) :: rest) s next ⟨inv.idem, inv.sLt,
            fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu12Lt; exact hrestLt p hr,
            fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu12Simp; exact hrestSimp p hr⟩
      | .apply c1 a1, .apply c2 a2 =>
          if c1 = c2 then
            match hzip : zipEqs a1 a2 with
            | none => none
            | some sub =>
                have hu12Lt := inv.eqsLt (.apply c1 a1, .apply c2 a2) (List.mem_cons_self ..)
                have hu12Simp := inv.eqsSimp (.apply c1 a1, .apply c2 a2) (List.mem_cons_self ..)
                have hdec : Prod.Lex (· < ·) (· < ·)
                    (distinctVarCount (sub ++ rest), eqsSize (sub ++ rest))
                    (distinctVarCount ((.apply c1 a1, .apply c2 a2) :: rest),
                     eqsSize ((.apply c1 a1, .apply c2 a2) :: rest)) := by
                  have hsubV : ∀ x ∈ eqsVars (sub ++ rest),
                      x ∈ eqsVars ((.apply c1 a1, .apply c2 a2) :: rest) := fun x hx => by
                    rw [eqsVars_append] at hx
                    simp only [eqsVars_cons, Term.varIds, Term.lvars, List.mem_append] at hx ⊢
                    rcases hx with hxs | hxr
                    · rcases zipEqs_vars hzip x hxs with h1 | h2
                      · exact .inl (.inl h1)
                      · exact .inl (.inr h2)
                    · exact .inr hxr
                  have hle : distinctVarCount (sub ++ rest) ≤
                      distinctVarCount ((.apply c1 a1, .apply c2 a2) :: rest) :=
                    dedup_length_le_of_subset hsubV
                  by_cases hltv : distinctVarCount (sub ++ rest) <
                      distinctVarCount ((.apply c1 a1, .apply c2 a2) :: rest)
                  · exact Prod.Lex.left _ _ hltv
                  · have heq : distinctVarCount (sub ++ rest) =
                        distinctVarCount ((.apply c1 a1, .apply c2 a2) :: rest) := by omega
                    rw [heq]
                    exact Prod.Lex.right _ (by
                      rw [eqsSize_append, zipEqs_size hzip, eqsSize_cons]
                      simp only [Term.size]; omega)
                have hsubLt := zipEqs_allIdsLt hzip hu12Lt.1 hu12Lt.2
                have hsubSimp := zipEqs_simplified hzip hu12Simp.1 hu12Simp.2
                unifyWorklist (sub ++ rest) s next ⟨inv.idem, inv.sLt,
                  fun p hp => (List.mem_append.mp hp).elim (hsubLt p) (hrestLt p),
                  fun p hp => (List.mem_append.mp hp).elim (hsubSimp p) (hrestSimp p)⟩
          else none
      | _, _ => none
termination_by eqs _ _ _ => (distinctVarCount eqs, eqsSize eqs)
decreasing_by all_goals exact hdec

/-- Top-level fuel-free scoped unification with occurs check and compound level lowering. -/
def unify [DecidableEq Con] (t1 t2 : Term Con) (s : Subst Con) (next : Nat)
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (ht1 : t1.AllIdsLt next) (ht2 : t2.AllIdsLt next) : Option (Subst Con × Nat) :=
  unifyWorklist [(applySubst s t1, applySubst s t2)] s next
    ⟨hidem, hlt,
      fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨applySubst_allIdsLt hlt t1 ht1, applySubst_allIdsLt hlt t2 ht2⟩,
      fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨applySubst_simplified hidem t1, applySubst_simplified hidem t2⟩⟩

/-! ## Soundness and completeness of fuel-free scoped unification -/

private theorem bindVar_none_no_model {id lvl : Nat} {t : Term Con} {s : Subst Con} {next : Nat}
    {lvls : Nat → Nat} {ρ : Valuation Con}
    (hnone : bindVar id lvl t s next = none)
    (hnonvar : ∀ k l, t ≠ .lvar k l ∨ k ≠ id)
    (hlvl : lvl = lvls id)
    (hρ : GroundValuation lvls ρ) :
    evalVal ρ (.lvar id lvl) ≠ evalVal ρ t := by
  unfold bindVar at hnone
  split at hnone
  · rename_i hocc
    have hidIn : id ∈ t.varIds := Term.occurs_iff.mp hocc
    have hnv : ∀ k l, t ≠ .lvar k l := fun k l heq => by
      subst heq
      simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hidIn
      rcases hnonvar k l with h1 | h2
      · exact h1 rfl
      · exact h2 hidIn.symm
    exact evalVal_ne_of_occurs_nonvar ρ hidIn hnv
  · split at hnone
    · rename_i hgt
      intro heq
      have hnotLe : ¬ (t.maxEigenLevel ≤ lvl) := Nat.not_le_of_gt hgt
      have hrl : (ρ id).RespectsLevel lvl := hlvl ▸ (hρ id).2.1
      apply hnotLe
      rw [Term.maxEigenLevel_le_iff]
      intro e he
      have heEval : e ∈ (evalVal ρ t).eigenLevels := eigenLevels_subset_evalVal ρ t he
      rw [← heq] at heEval
      exact hrl.1 e heEval
    · cases hnone

/-- Joint soundness and completeness of `unifyWorklist` by well-founded induction
on `(distinctVarCount eqs, eqsSize eqs)`. -/
theorem unifyWorklist_spec [DecidableEq Con]
    (eqs : EqList Con) (s : Subst Con) (next : Nat)
    (inv : UnifyInv eqs s next) {lvls : Nat → Nat}
    (heqsWl : EqsWellLeveled lvls eqs) (hsv : ScopeValid lvls s) :
    (∀ {s' : Subst Con} {next' : Nat},
      unifyWorklist eqs s next inv = some (s', next') →
      next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s ∧
      (∀ p ∈ eqs, applySubst s' p.1 = applySubst s' p.2) ∧
      ∃ lvls' : Nat → Nat, (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s') ∧
    (∀ {ρ : Valuation Con}, GroundValuation lvls ρ → ModelsSubst ρ s →
      (∀ p ∈ eqs, evalVal ρ p.1 = evalVal ρ p.2) →
      ∃ s' next' lvls' ρ',
        unifyWorklist eqs s next inv = some (s', next') ∧
        (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' ∧
        GroundValuation lvls' ρ' ∧ ModelsSubst ρ' s' ∧ ∀ k < next, ρ k = ρ' k) := by
  suffices hmain : ∀ (m : Nat × Nat) (eqs : EqList Con) (s : Subst Con) (next : Nat)
      (inv : UnifyInv eqs s next) {lvls : Nat → Nat},
      (distinctVarCount eqs, eqsSize eqs) = m →
      EqsWellLeveled lvls eqs → ScopeValid lvls s →
      (∀ {s' : Subst Con} {next' : Nat},
        unifyWorklist eqs s next inv = some (s', next') →
        next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s ∧
        (∀ p ∈ eqs, applySubst s' p.1 = applySubst s' p.2) ∧
        ∃ lvls' : Nat → Nat, (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s') ∧
      (∀ {ρ : Valuation Con}, GroundValuation lvls ρ → ModelsSubst ρ s →
        (∀ p ∈ eqs, evalVal ρ p.1 = evalVal ρ p.2) →
        ∃ s' next' lvls' ρ',
          unifyWorklist eqs s next inv = some (s', next') ∧
          (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' ∧
          GroundValuation lvls' ρ' ∧ ModelsSubst ρ' s' ∧ ∀ k < next, ρ k = ρ' k) from
    hmain (distinctVarCount eqs, eqsSize eqs) eqs s next inv rfl heqsWl hsv
  intro m
  induction m using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction with
  | h m ih =>
  intro eqs s next inv lvls hm heqsWl hsv
  subst hm
  cases eqs with
  | nil =>
      simp only [unifyWorklist]
      refine ⟨fun h => ?_, fun hρ hρm _ => ?_⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Nat.le_refl _, inv.idem, inv.sLt, applySubst_idempotent inv.idem,
          (fun _ hp => by cases hp), ⟨lvls, fun _ _ => rfl, hsv⟩⟩
      · exact ⟨s, next, lvls, _, rfl, fun _ _ => rfl, hsv, hρ, hρm, fun _ _ => rfl⟩
  | cons hd rest =>
      rcases hd with ⟨u1, u2⟩
      have hu12Lt := inv.eqsLt (u1, u2) (List.mem_cons_self ..)
      have hrestLt : EqsAllIdsLt next rest := fun p hp => inv.eqsLt p (List.mem_cons_of_mem _ hp)
      have hu12Simp := inv.eqsSimp (u1, u2) (List.mem_cons_self ..)
      have hrestSimp : EqsSimplified s rest := fun p hp => inv.eqsSimp p (List.mem_cons_of_mem _ hp)
      have hu12Wl := heqsWl (u1, u2) (List.mem_cons_self ..)
      have hrestWl : EqsWellLeveled lvls rest := fun p hp => heqsWl p (List.mem_cons_of_mem _ hp)
      -- Helper for a single `bindVar` branch:
      have bind_case : ∀ {id lvl : Nat} {t : Term Con},
          (u1 = .lvar id lvl ∧ u2 = t ∨ u1 = t ∧ u2 = .lvar id lvl) →
          (∀ k l, t ≠ .lvar k l ∨ k ≠ id) →
          (∀ {s' next'}, bindVar id lvl t s next = some (s', next') →
            ∀ inv' : UnifyInv (applySubstEqs s' rest) s' next',
            unifyWorklist ((u1, u2) :: rest) s next inv =
              unifyWorklist (applySubstEqs s' rest) s' next' inv') →
          (bindVar id lvl t s next = none → unifyWorklist ((u1, u2) :: rest) s next inv = none) →
          (∀ {s' : Subst Con} {next' : Nat},
            unifyWorklist ((u1, u2) :: rest) s next inv = some (s', next') →
            next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s ∧
            (∀ p ∈ (u1, u2) :: rest, applySubst s' p.1 = applySubst s' p.2) ∧
            ∃ lvls' : Nat → Nat, (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s') ∧
          (∀ {ρ : Valuation Con}, GroundValuation lvls ρ → ModelsSubst ρ s →
            (∀ p ∈ (u1, u2) :: rest, evalVal ρ p.1 = evalVal ρ p.2) →
            ∃ s' next' lvls' ρ',
              unifyWorklist ((u1, u2) :: rest) s next inv = some (s', next') ∧
              (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' ∧
              GroundValuation lvls' ρ' ∧ ModelsSubst ρ' s' ∧ ∀ k < next, ρ k = ρ' k) := by
        intro id lvl t hor hnv hsomeEq hnoneEq
        have hid : id < next := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu12Lt.1 id (by simp [Term.varIds, Term.lvars])
          · exact hu12Lt.2 id (by simp [Term.varIds, Term.lvars])
        have hlvl : lvl = lvls id := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu12Wl.1 (id, lvl) (by simp [Term.lvars])
          · exact hu12Wl.2 (id, lvl) (by simp [Term.lvars])
        have hunb : lookupSubst s id = none := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu12Simp.1 id (by simp [Term.varIds, Term.lvars])
          · exact hu12Simp.2 id (by simp [Term.varIds, Term.lvars])
        have htlt : t.AllIdsLt next := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu12Lt.2; exact hu12Lt.1
        have htwl : t.WellLeveled lvls := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu12Wl.2; exact hu12Wl.1
        have htsimp : t.SimplifiedUnder s := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu12Simp.2; exact hu12Simp.1
        cases hbind : bindVar id lvl t s next with
        | none =>
            rw [hnoneEq hbind]
            refine ⟨(fun h => by cases h), fun hρ _ heqs => ?_⟩
            have h12 := heqs (u1, u2) (List.mem_cons_self ..)
            have hne := bindVar_none_no_model hbind hnv hlvl hρ
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd h12 hne
            · exact absurd h12.symm hne
        | some p1 =>
            rcases p1 with ⟨s1, next1⟩
            let inv1 := unifyInv_bind hbind hid hunb htlt htsimp inv.idem inv.sLt hrestLt
            rw [hsomeEq hbind inv1]
            have hdec : Prod.Lex (· < ·) (· < ·)
                (distinctVarCount (applySubstEqs s1 rest), eqsSize (applySubstEqs s1 rest))
                (distinctVarCount ((u1, u2) :: rest), eqsSize ((u1, u2) :: rest)) :=
              Prod.Lex.left _ _ (distinctVarCount_bind_lt hbind hid hunb htlt htsimp
                inv.idem inv.sLt hrestSimp
                (by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eqsVars_cons, Term.varIds, Term.lvars])
                (fun x hx => by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eqsVars_cons, hx]))
            obtain ⟨hle1, hidem1, hlt1, hext1, heq1, ⟨lvls1, hagree1, hsv1, hρlift1⟩, _⟩ :=
              bindVar_spec hbind hid hlvl hunb htlt htwl htsimp inv.idem inv.sLt hsv
            have hrestWl1 : EqsWellLeveled lvls1 (applySubstEqs s1 rest) := by
              intro p hp
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hq1lt, hq2lt⟩ := hrestLt q hq
              obtain ⟨hq1wl, hq2wl⟩ := hrestWl q hq
              exact ⟨applySubst_wellLeveled hsv1 q.1 (hq1wl.congr_of_lt hagree1 hq1lt),
                     applySubst_wellLeveled hsv1 q.2 (hq2wl.congr_of_lt hagree1 hq2lt)⟩
            obtain ⟨ihSound, ihComp⟩ := ih _ hdec (applySubstEqs s1 rest) s1 next1 inv1 rfl hrestWl1 hsv1
            refine ⟨fun {s'} {next'} h => ?_, fun {ρ} hρ hρm heqs => ?_⟩
            · obtain ⟨hle2, hidem2, hlt2, hext2, heqs2, ⟨lvls2, hagree2, hsv2⟩⟩ := ihSound h
              refine ⟨Nat.le_trans hle1 hle2, hidem2, hlt2, extendsSubst_trans hext2 hext1, ?_,
                ⟨lvls2, fun k hk => (hagree1 k hk).trans (hagree2 k (Nat.lt_of_lt_of_le hk hle1)), hsv2⟩⟩
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hpr
              · have h12eq : applySubst s' (.lvar id lvl) = applySubst s' t := by
                  rw [← hext2 (.lvar id lvl), heq1, hext2 t]
                rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h12eq
                · exact h12eq.symm
              · have hmem : (applySubst s1 p.1, applySubst s1 p.2) ∈ applySubstEqs s1 rest :=
                  List.mem_map_of_mem hpr
                have heqP := heqs2 _ hmem
                rw [hext2 p.1, hext2 p.2] at heqP
                exact heqP
            · have h12 := heqs (u1, u2) (List.mem_cons_self ..)
              have hρeq : ρ id = evalVal ρ t := by
                rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h12
                · exact h12.symm
              obtain ⟨ρ1, hρ1gv, hρ1m, hρ1agree⟩ := hρlift1 hρ hρm hρeq
              have hrestEq1 : ∀ p ∈ applySubstEqs s1 rest, evalVal ρ1 p.1 = evalVal ρ1 p.2 := by
                intro p hp
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
                rw [evalVal_applySubst_of_models hρ1m q.1, evalVal_applySubst_of_models hρ1m q.2]
                obtain ⟨hq1lt, hq2lt⟩ := hrestLt q hq
                rw [← evalVal_congr_of_lt hρ1agree hq1lt, ← evalVal_congr_of_lt hρ1agree hq2lt]
                exact heqs q (List.mem_cons_of_mem _ hq)
              obtain ⟨s', next', lvls', ρ', hres, hlagree', hsv', hρ'gv, hρ'm, hρ'agree⟩ := ihComp hρ1gv hρ1m hrestEq1
              exact ⟨s', next', lvls', ρ', hres,
                fun k hk => (hagree1 k hk).trans (hlagree' k (Nat.lt_of_lt_of_le hk hle1)), hsv',
                hρ'gv, hρ'm,
                fun k hk => (hρ1agree k hk).trans (hρ'agree k (Nat.lt_of_lt_of_le hk hle1))⟩
      -- Dispatch on `(u1, u2)`:
      cases u1 with
      | lvar i1 l1 =>
          cases u2 with
          | lvar i2 l2 =>
              by_cases heq : i1 = i2
              · subst heq
                have hstep : unifyWorklist ((.lvar i1 l1, .lvar i1 l2) :: rest) s next inv =
                    unifyWorklist rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ := by
                  conv => lhs; rw [unifyWorklist]
                  simp
                rw [hstep]
                have hdec : Prod.Lex (· < ·) (· < ·)
                    (distinctVarCount rest, eqsSize rest)
                    (distinctVarCount ((.lvar i1 l1, .lvar i1 l2) :: rest),
                     eqsSize ((.lvar i1 l1, .lvar i1 l2) :: rest)) := by
                  by_cases hltv : distinctVarCount rest < distinctVarCount ((.lvar i1 l1, .lvar i1 l2) :: rest)
                  · exact Prod.Lex.left _ _ hltv
                  · have hle : distinctVarCount rest ≤ distinctVarCount ((.lvar i1 l1, .lvar i1 l2) :: rest) :=
                      dedup_length_le_of_subset fun x hx => by simp [eqsVars_cons, hx]
                    have heqv : distinctVarCount rest = distinctVarCount ((.lvar i1 l1, .lvar i1 l2) :: rest) := by omega
                    rw [heqv]
                    exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size])
                obtain ⟨ihS, ihC⟩ := ih _ hdec rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ rfl hrestWl hsv
                have hl12 : l1 = l2 := by
                  have h1 := hu12Wl.1 (i1, l1) (by simp [Term.lvars])
                  have h2 := hu12Wl.2 (i1, l2) (by simp [Term.lvars])
                  exact h1.trans h2.symm
                refine ⟨fun h => ?_, fun hρ hρm heqs => ihC hρ hρm (fun p hp => heqs p (List.mem_cons_of_mem _ hp))⟩
                obtain ⟨hle, hidem', hlt', hext', heqs', hsv'⟩ := ihS h
                refine ⟨hle, hidem', hlt', hext', fun p hp => ?_, hsv'⟩
                rcases List.mem_cons.mp hp with rfl | hpr
                · subst hl12; rfl
                · exact heqs' p hpr
              · refine bind_case (.inl ⟨rfl, rfl⟩)
                  (fun k _ => by
                    by_cases hk : k = i1
                    · subst hk; exact .inl (fun h => heq (Term.lvar.inj h).1.symm)
                    · exact .inr hk) ?_ ?_
                · intro s' next' hbind inv'
                  conv => lhs; rw [unifyWorklist]
                  simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rename_i hn; rw [hbind] at hn; cases hn
                  · rename_i hs; rw [hbind] at hs; cases hs; rfl
                · intro hbind
                  conv => lhs; rw [unifyWorklist]
                  simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rfl
                  · rename_i hs; rw [hbind] at hs; cases hs
          | eigen _ _ | bvar _ | apply _ _ | lam _ =>
              refine bind_case (.inl ⟨rfl, rfl⟩) (fun _ _ => .inl (by intro h; cases h)) ?_ ?_
              · intro s' next' hbind inv'
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
      | eigen i1 l1 =>
          cases u2 with
          | lvar id lvl =>
              refine bind_case (.inr ⟨rfl, rfl⟩) (fun _ _ => .inl (by intro h; cases h)) ?_ ?_
              · intro s' next' hbind inv'
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
          | eigen i2 l2 =>
              by_cases heq : i1 = i2 ∧ l1 = l2
              · obtain ⟨rfl, rfl⟩ := heq
                have hstep : unifyWorklist ((.eigen i1 l1, .eigen i1 l1) :: rest) s next inv =
                    unifyWorklist rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp
                rw [hstep]
                have hdec : Prod.Lex (· < ·) (· < ·)
                    (distinctVarCount rest, eqsSize rest)
                    (distinctVarCount ((.eigen i1 l1, .eigen i1 l1) :: rest),
                     eqsSize ((.eigen i1 l1, .eigen i1 l1) :: rest)) := by
                  have heqv : distinctVarCount rest = distinctVarCount ((.eigen i1 l1, .eigen i1 l1) :: rest) := by
                    simp [distinctVarCount, eqsVars_cons, Term.varIds, Term.lvars]
                  rw [heqv]; exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size])
                obtain ⟨ihS, ihC⟩ := ih _ hdec rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ rfl hrestWl hsv
                refine ⟨fun h => ?_, fun hρ hρm heqs => ihC hρ hρm (fun p hp => heqs p (List.mem_cons_of_mem _ hp))⟩
                obtain ⟨hle, hidem', hlt', hext', heqs', hsv'⟩ := ihS h
                exact ⟨hle, hidem', hlt', hext', fun p hp => by
                  rcases List.mem_cons.mp hp with rfl | hpr; rfl; exact heqs' p hpr, hsv'⟩
              · have hcond : ((i1 == i2) && (l1 == l2)) = false := by
                  cases h1 : (i1 == i2) <;> cases h2 : (l1 == l2) <;> simp_all
                have hstep : unifyWorklist ((.eigen i1 l1, .eigen i2 l2) :: rest) s next inv = none := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp [hcond]
                rw [hstep]
                refine ⟨(fun h => by cases h), fun _ _ heqs => ?_⟩
                have h12 := heqs _ (List.mem_cons_self ..)
                simp only [evalVal, Term.eigen.injEq] at h12
                exact absurd h12 heq
          | bvar _ | apply _ _ | lam _ =>
              have hstep : unifyWorklist ((.eigen i1 l1, _) :: rest) s next inv = none := by
                conv => lhs; rw [unifyWorklist.eq_def]; simp
              rw [hstep]
              refine ⟨(fun h => by cases h), fun _ _ heqs => ?_⟩
              have h12 := heqs _ (List.mem_cons_self ..); simp [evalVal] at h12
      | bvar i1 =>
          cases u2 with
          | lvar id lvl =>
              refine bind_case (.inr ⟨rfl, rfl⟩) (fun _ _ => .inl (by intro h; cases h)) ?_ ?_
              · intro s' next' hbind inv'
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
          | bvar i2 =>
              by_cases heq : i1 = i2
              · subst heq
                have hstep : unifyWorklist ((.bvar i1, .bvar i1) :: rest) s next inv =
                    unifyWorklist rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp
                rw [hstep]
                have hdec : Prod.Lex (· < ·) (· < ·)
                    (distinctVarCount rest, eqsSize rest)
                    (distinctVarCount ((.bvar i1, .bvar i1) :: rest),
                     eqsSize ((.bvar i1, .bvar i1) :: rest)) := by
                  have heqv : distinctVarCount rest = distinctVarCount ((.bvar i1, .bvar i1) :: rest) := by
                    simp [distinctVarCount, eqsVars_cons, Term.varIds, Term.lvars]
                  rw [heqv]; exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size])
                obtain ⟨ihS, ihC⟩ := ih _ hdec rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ rfl hrestWl hsv
                refine ⟨fun h => ?_, fun hρ hρm heqs => ihC hρ hρm (fun p hp => heqs p (List.mem_cons_of_mem _ hp))⟩
                obtain ⟨hle, hidem', hlt', hext', heqs', hsv'⟩ := ihS h
                exact ⟨hle, hidem', hlt', hext', fun p hp => by
                  rcases List.mem_cons.mp hp with rfl | hpr; rfl; exact heqs' p hpr, hsv'⟩
              · have hstep : unifyWorklist ((.bvar i1, .bvar i2) :: rest) s next inv = none := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp [beq_false_of_ne heq]
                rw [hstep]
                refine ⟨(fun h => by cases h), fun _ _ heqs => ?_⟩
                have h12 := heqs _ (List.mem_cons_self ..); simp only [evalVal, Term.bvar.injEq] at h12
                exact absurd h12 heq
          | eigen _ _ | apply _ _ | lam _ =>
              have hstep : unifyWorklist ((.bvar i1, _) :: rest) s next inv = none := by
                conv => lhs; rw [unifyWorklist.eq_def]; simp
              rw [hstep]
              refine ⟨(fun h => by cases h), fun _ _ heqs => ?_⟩
              have h12 := heqs _ (List.mem_cons_self ..); simp [evalVal] at h12
      | lam b1 =>
          cases u2 with
          | lvar id lvl =>
              refine bind_case (.inr ⟨rfl, rfl⟩) (fun _ _ => .inl (by intro h; cases h)) ?_ ?_
              · intro s' next' hbind inv'
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
          | lam b2 =>
              let inv' : UnifyInv ((b1, b2) :: rest) s next :=
                ⟨inv.idem, inv.sLt,
                 fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu12Lt; exact hrestLt p hr,
                 fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu12Simp; exact hrestSimp p hr⟩
              have hstep : unifyWorklist ((.lam b1, .lam b2) :: rest) s next inv =
                  unifyWorklist ((b1, b2) :: rest) s next inv' := by
                conv => lhs; rw [unifyWorklist.eq_def]
              rw [hstep]
              have hdec : Prod.Lex (· < ·) (· < ·)
                  (distinctVarCount ((b1, b2) :: rest), eqsSize ((b1, b2) :: rest))
                  (distinctVarCount ((.lam b1, .lam b2) :: rest),
                   eqsSize ((.lam b1, .lam b2) :: rest)) := by
                have heqv : distinctVarCount ((b1, b2) :: rest) =
                    distinctVarCount ((.lam b1, .lam b2) :: rest) := by
                  simp [distinctVarCount, eqsVars_cons, Term.varIds, Term.lvars]
                rw [heqv]; exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size]; omega)
              have hwl' : EqsWellLeveled lvls ((b1, b2) :: rest) := fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hr; exact hu12Wl; exact hrestWl p hr
              obtain ⟨ihS, ihC⟩ := ih _ hdec ((b1, b2) :: rest) s next inv' rfl hwl' hsv
              refine ⟨fun h => ?_, fun hρ hρm heqs => ihC hρ hρm fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hpr
                · have h12 := heqs _ (List.mem_cons_self ..); simp only [evalVal, Term.lam.injEq] at h12; exact h12
                · exact heqs p (List.mem_cons_of_mem _ hpr)⟩
              obtain ⟨hle, hidem', hlt', hext', heqs', hsv'⟩ := ihS h
              refine ⟨hle, hidem', hlt', hext', fun p hp => ?_, hsv'⟩
              rcases List.mem_cons.mp hp with rfl | hpr
              · simp only [applySubst]; congr 1; exact heqs' (b1, b2) (List.mem_cons_self ..)
              · exact heqs' p (List.mem_cons_of_mem _ hpr)
          | eigen _ _ | bvar _ | apply _ _ =>
              have hstep : unifyWorklist ((.lam b1, _) :: rest) s next inv = none := by
                conv => lhs; rw [unifyWorklist.eq_def]; simp
              rw [hstep]
              refine ⟨(fun h => by cases h), fun _ _ heqs => ?_⟩
              have h12 := heqs _ (List.mem_cons_self ..); simp [evalVal] at h12
      | apply c1 a1 =>
          cases u2 with
          | lvar id lvl =>
              refine bind_case (.inr ⟨rfl, rfl⟩) (fun _ _ => .inl (by intro h; cases h)) ?_ ?_
              · intro s' next' hbind inv'
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]
                dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
          | apply c2 a2 =>
              by_cases hc : c1 = c2
              · subst hc
                cases hzip : zipEqs a1 a2 with
                | none =>
                    have hstep : unifyWorklist ((.apply c1 a1, .apply c1 a2) :: rest) s next inv = none := by
                      conv => lhs; rw [unifyWorklist.eq_def]
                      dsimp only
                      simp only [↓reduceIte]
                      split
                      · rfl
                      · rename_i hs; rw [hzip] at hs; cases hs
                    rw [hstep]
                    refine ⟨(fun h => by cases h), fun _ _ heqs => ?_⟩
                    have h12 := heqs _ (List.mem_cons_self ..)
                    simp only [evalVal, Term.apply.injEq, true_and] at h12
                    exact False.elim (zipEqs_none_ne_evalVal hzip h12)
                | some sub =>
                    have hsubLt := zipEqs_allIdsLt hzip hu12Lt.1 hu12Lt.2
                    have hsubSimp := zipEqs_simplified hzip hu12Simp.1 hu12Simp.2
                    let inv' : UnifyInv (sub ++ rest) s next :=
                      ⟨inv.idem, inv.sLt,
                       fun p hp => (List.mem_append.mp hp).elim (hsubLt p) (hrestLt p),
                       fun p hp => (List.mem_append.mp hp).elim (hsubSimp p) (hrestSimp p)⟩
                    have hstep : unifyWorklist ((.apply c1 a1, .apply c1 a2) :: rest) s next inv =
                        unifyWorklist (sub ++ rest) s next inv' := by
                      conv => lhs; rw [unifyWorklist.eq_def]
                      dsimp only
                      simp only [↓reduceIte]
                      split
                      · rename_i hn; rw [hzip] at hn; cases hn
                      · rename_i hs; rw [hzip] at hs; cases hs; rfl
                    rw [hstep]
                    have hdec : Prod.Lex (· < ·) (· < ·)
                        (distinctVarCount (sub ++ rest), eqsSize (sub ++ rest))
                        (distinctVarCount ((.apply c1 a1, .apply c1 a2) :: rest),
                         eqsSize ((.apply c1 a1, .apply c1 a2) :: rest)) := by
                      have hsubV : ∀ x ∈ eqsVars (sub ++ rest),
                          x ∈ eqsVars ((.apply c1 a1, .apply c1 a2) :: rest) := fun x hx => by
                        rw [eqsVars_append] at hx
                        simp only [eqsVars_cons, Term.varIds, Term.lvars, List.mem_append] at hx ⊢
                        rcases hx with hxs | hxr
                        · rcases zipEqs_vars hzip x hxs with h1 | h2
                          · exact .inl (.inl h1)
                          · exact .inl (.inr h2)
                        · exact .inr hxr
                      have hle : distinctVarCount (sub ++ rest) ≤
                          distinctVarCount ((.apply c1 a1, .apply c1 a2) :: rest) :=
                        dedup_length_le_of_subset hsubV
                      by_cases hltv : distinctVarCount (sub ++ rest) <
                          distinctVarCount ((.apply c1 a1, .apply c1 a2) :: rest)
                      · exact Prod.Lex.left _ _ hltv
                      · have heqv : distinctVarCount (sub ++ rest) =
                            distinctVarCount ((.apply c1 a1, .apply c1 a2) :: rest) := by omega
                        rw [heqv]
                        exact Prod.Lex.right _ (by
                          rw [eqsSize_append, zipEqs_size hzip, eqsSize_cons]
                          simp only [Term.size]; omega)
                    have hsubWl := zipEqs_wellLeveled hzip
                      (Term.WellLeveled.apply_iff.mp hu12Wl.1) (Term.WellLeveled.apply_iff.mp hu12Wl.2)
                    have hwl' : EqsWellLeveled lvls (sub ++ rest) := fun p hp =>
                      (List.mem_append.mp hp).elim (hsubWl p) (hrestWl p)
                    obtain ⟨ihS, ihC⟩ := ih _ hdec (sub ++ rest) s next inv' rfl hwl' hsv
                    refine ⟨fun h => ?_, fun hρ hρm heqs => ihC hρ hρm fun p hp => by
                      rcases List.mem_append.mp hp with hps | hpr
                      · have h12 := heqs _ (List.mem_cons_self ..)
                        simp only [evalVal, Term.apply.injEq, true_and] at h12
                        exact (zipEqs_evalVal_iff hzip).mpr h12 p hps
                      · exact heqs p (List.mem_cons_of_mem _ hpr)⟩
                    obtain ⟨hle, hidem', hlt', hext', heqs', hsv'⟩ := ihS h
                    refine ⟨hle, hidem', hlt', hext', fun p hp => ?_, hsv'⟩
                    rcases List.mem_cons.mp hp with rfl | hpr
                    · simp only [applySubst]; congr 1
                      exact (zipEqs_applySubst_iff hzip).mp fun q hq => heqs' q (List.mem_append_left _ hq)
                    · exact heqs' p (List.mem_append_right _ hpr)
              · have hstep : unifyWorklist ((.apply c1 a1, .apply c2 a2) :: rest) s next inv = none := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp [hc]
                rw [hstep]
                refine ⟨(fun h => by cases h), fun _ _ heqs => ?_⟩
                have h12 := heqs _ (List.mem_cons_self ..)
                simp only [evalVal, Term.apply.injEq] at h12
                exact False.elim (hc h12.1)
          | eigen _ _ | bvar _ | lam _ =>
              have hstep : unifyWorklist ((.apply c1 a1, _) :: rest) s next inv = none := by
                conv => lhs; rw [unifyWorklist.eq_def]; simp
              rw [hstep]
              refine ⟨(fun h => by cases h), fun _ _ heqs => ?_⟩
              have h12 := heqs _ (List.mem_cons_self ..); simp [evalVal] at h12

/-- **Soundness of scoped unification**: every returned unifier is idempotent,
extends `s`, preserves `AllIdsLt`, equalizes `t1` and `t2`, and preserves
Miller `ScopeValid` under an extended level assignment. -/
theorem unify_sound [DecidableEq Con] {t1 t2 : Term Con} {s s' : Subst Con} {next next' : Nat}
    {lvls : Nat → Nat}
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (ht1 : t1.AllIdsLt next) (ht2 : t2.AllIdsLt next)
    (ht1wl : t1.WellLeveled lvls) (ht2wl : t2.WellLeveled lvls) (hsv : ScopeValid lvls s)
    (hu : unify t1 t2 s next hidem hlt ht1 ht2 = some (s', next')) :
    next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s ∧
    applySubst s' t1 = applySubst s' t2 ∧
    ∃ lvls' : Nat → Nat, (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' := by
  have heqsWl : EqsWellLeveled lvls [(applySubst s t1, applySubst s t2)] := fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨applySubst_wellLeveled hsv t1 ht1wl, applySubst_wellLeveled hsv t2 ht2wl⟩
  obtain ⟨hS, _⟩ := unifyWorklist_spec [(applySubst s t1, applySubst s t2)] s next _ heqsWl hsv
  obtain ⟨hle, hidem', hlt', hext', heqs', hsv'⟩ := hS hu
  have heq12 := heqs' _ (List.mem_cons_self ..)
  rw [hext' t1, hext' t2] at heq12
  exact ⟨hle, hidem', hlt', hext', heq12, hsv'⟩

/-- **Completeness of scoped unification**: if any scope-valid ground valuation
models `s` and equalizes `t1` and `t2`, then `unify` succeeds with a unifier
modeled by an extension of that valuation. -/
theorem unify_complete [DecidableEq Con] {t1 t2 : Term Con} {s : Subst Con} {next : Nat}
    {lvls : Nat → Nat} {ρ : Valuation Con}
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (ht1 : t1.AllIdsLt next) (ht2 : t2.AllIdsLt next)
    (ht1wl : t1.WellLeveled lvls) (ht2wl : t2.WellLeveled lvls) (hsv : ScopeValid lvls s)
    (hρ : GroundValuation lvls ρ) (hρm : ModelsSubst ρ s) (heq : evalVal ρ t1 = evalVal ρ t2) :
    ∃ s' next' lvls' ρ',
      unify t1 t2 s next hidem hlt ht1 ht2 = some (s', next') ∧
      (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' ∧
      GroundValuation lvls' ρ' ∧ ModelsSubst ρ' s' ∧ ∀ k < next, ρ k = ρ' k := by
  have heqsWl : EqsWellLeveled lvls [(applySubst s t1, applySubst s t2)] := fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨applySubst_wellLeveled hsv t1 ht1wl, applySubst_wellLeveled hsv t2 ht2wl⟩
  obtain ⟨_, hC⟩ := unifyWorklist_spec [(applySubst s t1, applySubst s t2)] s next _ heqsWl hsv
  exact hC hρ hρm fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    rw [evalVal_applySubst_of_models hρm t1, evalVal_applySubst_of_models hρm t2]
    exact heq

/-- **Refutation soundness of scoped unification**: if `unify` returns `none`,
no scope-valid ground valuation modeling `s` equalizes `t1` and `t2`. -/
theorem no_ground_scopeValid_unifier_of_unify_none [DecidableEq Con]
    {t1 t2 : Term Con} {s : Subst Con} {next : Nat} {lvls : Nat → Nat}
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (ht1 : t1.AllIdsLt next) (ht2 : t2.AllIdsLt next)
    (ht1wl : t1.WellLeveled lvls) (ht2wl : t2.WellLeveled lvls) (hsv : ScopeValid lvls s)
    (hnone : unify t1 t2 s next hidem hlt ht1 ht2 = none) :
    ∀ ρ : Valuation Con, GroundValuation lvls ρ → ModelsSubst ρ s →
      evalVal ρ t1 ≠ evalVal ρ t2 := by
  intro ρ hρ hρm heq
  obtain ⟨s', next', _, _, hsome, _⟩ :=
    unify_complete hidem hlt ht1 ht2 ht1wl ht2wl hsv hρ hρm heq
  rw [hnone] at hsome
  cases hsome

/-! ## Multi-argument scoped unification (`unifyTermLists`) -/

private theorem lvarsList_allIdsLt_of_forall {next : Nat} :
    ∀ {ts : List (Term Con)}, (∀ t ∈ ts, t.AllIdsLt next) →
      ∀ id ∈ (Term.lvarsList ts).map Prod.fst, id < next
  | [], _, _, h => by simp [Term.lvarsList] at h
  | t :: ts, hall, id, hid => by
      simp only [Term.lvarsList, List.map_append, List.mem_append] at hid
      rcases hid with h1 | h2
      · exact hall t (List.mem_cons_self ..) id h1
      · exact lvarsList_allIdsLt_of_forall (fun x hx => hall x (List.mem_cons_of_mem _ hx)) id h2

private theorem lvarsList_simplified_of_forall {s : Subst Con} :
    ∀ {ts : List (Term Con)}, (∀ t ∈ ts, t.SimplifiedUnder s) →
      ∀ id ∈ (Term.lvarsList ts).map Prod.fst, lookupSubst s id = none
  | [], _, _, h => by simp [Term.lvarsList] at h
  | t :: ts, hall, id, hid => by
      simp only [Term.lvarsList, List.map_append, List.mem_append] at hid
      rcases hid with h1 | h2
      · exact hall t (List.mem_cons_self ..) id h1
      · exact lvarsList_simplified_of_forall (fun x hx => hall x (List.mem_cons_of_mem _ hx)) id h2

/-- Fuel-free scoped unification of two argument lists. -/
def unifyTermLists [DecidableEq Con]
    (ts1 ts2 : List (Term Con)) (s : Subst Con) (next : Nat)
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (ht1 : ∀ t ∈ ts1, t.AllIdsLt next) (ht2 : ∀ t ∈ ts2, t.AllIdsLt next) :
    Option (Subst Con × Nat) :=
  match hzip : zipEqs (applySubstList s ts1) (applySubstList s ts2) with
  | none => none
  | some eqs =>
      let haLt : ∀ t ∈ applySubstList s ts1, t.AllIdsLt next := fun t ht => by
        rw [applySubstList_eq_map] at ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact applySubst_allIdsLt hlt u (ht1 u hu)
      let hbLt : ∀ t ∈ applySubstList s ts2, t.AllIdsLt next := fun t ht => by
        rw [applySubstList_eq_map] at ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact applySubst_allIdsLt hlt u (ht2 u hu)
      let haSimp : ∀ t ∈ applySubstList s ts1, t.SimplifiedUnder s := fun t ht => by
        rw [applySubstList_eq_map] at ht
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
        exact applySubst_simplified hidem u
      let hbSimp : ∀ t ∈ applySubstList s ts2, t.SimplifiedUnder s := fun t ht => by
        rw [applySubstList_eq_map] at ht
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
        exact applySubst_simplified hidem u
      unifyWorklist eqs s next
        ⟨hidem, hlt,
         zipEqs_allIdsLt hzip (lvarsList_allIdsLt_of_forall haLt) (lvarsList_allIdsLt_of_forall hbLt),
         zipEqs_simplified hzip (lvarsList_simplified_of_forall haSimp) (lvarsList_simplified_of_forall hbSimp)⟩

theorem unifyTermLists_sound [DecidableEq Con]
    {ts1 ts2 : List (Term Con)} {s s' : Subst Con} {next next' : Nat} {lvls : Nat → Nat}
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (ht1 : ∀ t ∈ ts1, t.AllIdsLt next) (ht2 : ∀ t ∈ ts2, t.AllIdsLt next)
    (ht1wl : ∀ t ∈ ts1, t.WellLeveled lvls) (ht2wl : ∀ t ∈ ts2, t.WellLeveled lvls)
    (hsv : ScopeValid lvls s)
    (hu : unifyTermLists ts1 ts2 s next hidem hlt ht1 ht2 = some (s', next')) :
    next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s ∧
    applySubstList s' ts1 = applySubstList s' ts2 ∧
    ∃ lvls' : Nat → Nat, (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' := by
  unfold unifyTermLists at hu
  split at hu
  · cases hu
  · rename_i eqs hzip
    have haWl : ∀ t ∈ applySubstList s ts1, t.WellLeveled lvls := fun t ht => by
      rw [applySubstList_eq_map] at ht
      obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ht
      exact applySubst_wellLeveled hsv u (ht1wl u hu')
    have hbWl : ∀ t ∈ applySubstList s ts2, t.WellLeveled lvls := fun t ht => by
      rw [applySubstList_eq_map] at ht
      obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ht
      exact applySubst_wellLeveled hsv u (ht2wl u hu')
    have heqsWl := zipEqs_wellLeveled hzip haWl hbWl
    obtain ⟨hS, _⟩ := unifyWorklist_spec eqs s next _ heqsWl hsv
    obtain ⟨hle, hidem', hlt', hext', heqs', hsv'⟩ := hS hu
    have hlist : applySubstList s' (applySubstList s ts1) = applySubstList s' (applySubstList s ts2) :=
      (zipEqs_applySubst_iff hzip).mp heqs'
    have hcomp : ∀ ts : List (Term Con), applySubstList s' (applySubstList s ts) = applySubstList s' ts := by
      intro ts
      rw [applySubstList_eq_map, applySubstList_eq_map, applySubstList_eq_map, List.map_map]
      apply List.map_congr_left
      intro t _
      exact hext' t
    rw [hcomp ts1, hcomp ts2] at hlist
    exact ⟨hle, hidem', hlt', hext', hlist, hsv'⟩

theorem unifyTermLists_complete [DecidableEq Con]
    {ts1 ts2 : List (Term Con)} {s : Subst Con} {next : Nat} {lvls : Nat → Nat}
    {ρ : Valuation Con}
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (ht1 : ∀ t ∈ ts1, t.AllIdsLt next) (ht2 : ∀ t ∈ ts2, t.AllIdsLt next)
    (ht1wl : ∀ t ∈ ts1, t.WellLeveled lvls) (ht2wl : ∀ t ∈ ts2, t.WellLeveled lvls)
    (hsv : ScopeValid lvls s)
    (hρ : GroundValuation lvls ρ) (hρm : ModelsSubst ρ s)
    (heq : evalValList ρ ts1 = evalValList ρ ts2) :
    ∃ s' next' lvls' ρ',
      unifyTermLists ts1 ts2 s next hidem hlt ht1 ht2 = some (s', next') ∧
      (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' ∧
      GroundValuation lvls' ρ' ∧ ModelsSubst ρ' s' ∧ ∀ k < next, ρ k = ρ' k := by
  unfold unifyTermLists
  split
  · rename_i hzip
    have heq' : evalValList ρ (applySubstList s ts1) = evalValList ρ (applySubstList s ts2) := by
      rw [evalValList_applySubstList_of_models hρm ts1, evalValList_applySubstList_of_models hρm ts2]
      exact heq
    exact False.elim (zipEqs_none_ne_evalVal hzip heq')
  · rename_i eqs hzip
    have haWl : ∀ t ∈ applySubstList s ts1, t.WellLeveled lvls := fun t ht => by
      rw [applySubstList_eq_map] at ht
      obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ht
      exact applySubst_wellLeveled hsv u (ht1wl u hu')
    have hbWl : ∀ t ∈ applySubstList s ts2, t.WellLeveled lvls := fun t ht => by
      rw [applySubstList_eq_map] at ht
      obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ht
      exact applySubst_wellLeveled hsv u (ht2wl u hu')
    have heqsWl := zipEqs_wellLeveled hzip haWl hbWl
    obtain ⟨_, hC⟩ := unifyWorklist_spec eqs s next _ heqsWl hsv
    have heq' : evalValList ρ (applySubstList s ts1) = evalValList ρ (applySubstList s ts2) := by
      rw [evalValList_applySubstList_of_models hρm ts1, evalValList_applySubstList_of_models hρm ts2]
      exact heq
    exact hC hρ hρm ((zipEqs_evalVal_iff hzip).mpr heq')

/-! ## Additional term helpers for scoped resolution: `isNonVar`, `substEigen`, `freshenTerm`, `openBVar` -/

/-- Whether a term's outermost constructor is not an unbound logic variable (`in` mode). -/
def Term.isNonVar : Term Con → Bool
  | .lvar _ _ => false
  | _ => true

/-- Whether a term contains no eigenvariables (standard for closed logic program clauses). -/
def Term.EigenFree (t : Term Con) : Prop := t.eigenLevels = []

theorem modelsSubst_of_agree_lt {s : Subst Con} {next : Nat} {ρ1 ρ2 : Valuation Con}
    (hsLt : s.AllIdsLt next) (hagree : ∀ k < next, ρ1 k = ρ2 k) (hm : ModelsSubst ρ1 s) :
    ModelsSubst ρ2 s := by
  intro id v hlu
  obtain ⟨hid, hvLt⟩ := hsLt id v hlu
  rw [← hagree id hid, ← evalVal_congr_of_lt hagree hvLt]
  exact hm id v hlu

theorem modelsSubst_of_extends {ρ : Valuation Con} {s' s : Subst Con}
    (hext : ExtendsSubst s' s) (hm : ModelsSubst ρ s') : ModelsSubst ρ s := by
  intro id v hlu
  have h1 : evalVal ρ (applySubst s' (.lvar id 0)) = evalVal ρ (.lvar id 0) :=
    evalVal_applySubst_of_models hm (.lvar id 0)
  have h2 : applySubst s (.lvar id 0) = v := by simp [applySubst, hlu]
  have h3 := hext (.lvar id 0)
  rw [h2] at h3
  calc ρ id = evalVal ρ (.lvar id 0) := rfl
    _ = evalVal ρ (applySubst s' (.lvar id 0)) := h1.symm
    _ = evalVal ρ (applySubst s' v) := by rw [← h3]
    _ = evalVal ρ v := evalVal_applySubst_of_models hm v

mutual
  theorem evalVal_lvars_nil {lvls : Nat → Nat} {ρ : Valuation Con} (hρ : GroundValuation lvls ρ) :
      ∀ (t : Term Con), (evalVal ρ t).lvars = []
    | .lvar id _ => (hρ id).1
    | .eigen _ _ => rfl
    | .bvar _ => rfl
    | .apply _ args => evalValList_lvarsList_nil hρ args
    | .lam body => evalVal_lvars_nil hρ body

  theorem evalValList_lvarsList_nil {lvls : Nat → Nat} {ρ : Valuation Con} (hρ : GroundValuation lvls ρ) :
      ∀ (ts : List (Term Con)), Term.lvarsList (evalValList ρ ts) = []
    | [] => rfl
    | t :: ts => by simp [evalValList, Term.lvarsList, evalVal_lvars_nil hρ t, evalValList_lvarsList_nil hρ ts]
end

mutual
  theorem evalVal_respectsLevel {lvls : Nat → Nat} {ρ : Valuation Con} {bound : Nat}
      (hρ : GroundValuation lvls ρ) :
      ∀ (t : Term Con), t.WellLeveled lvls → t.RespectsLevel bound → (evalVal ρ t).RespectsLevel bound
    | .lvar id lvl, hwl, hresp => by
        have hl : lvl = lvls id := hwl (id, lvl) (by simp [Term.lvars])
        have hle : lvl ≤ bound := hresp.2 (id, lvl) (by simp [Term.lvars])
        rw [hl] at hle
        exact (hρ id).2.1.mono hle
    | .eigen id lvl, _, hresp => hresp
    | .bvar idx, _, hresp => hresp
    | .apply c args, hwl, hresp => by
        rw [Term.WellLeveled.apply_iff] at hwl
        rw [Term.RespectsLevel.apply_iff] at hresp
        simp only [evalVal]
        rw [Term.RespectsLevel.apply_iff]
        intro u hu
        rw [evalValList_eq_map] at hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        exact evalVal_respectsLevel hρ a (hwl a ha) (hresp a ha)
    | .lam body, hwl, hresp => evalVal_respectsLevel hρ body hwl hresp
end

mutual
  /-- Substitute a specific eigenvariable `(eid, elvl)` with a term `rep`. -/
  def substEigen (eid elvl : Nat) (rep : Term Con) : Term Con → Term Con
    | .lvar id lvl => .lvar id lvl
    | .eigen id lvl => if id == eid && lvl == elvl then rep else .eigen id lvl
    | .bvar idx => .bvar idx
    | .apply c args => .apply c (substEigenList eid elvl rep args)
    | .lam body => .lam (substEigen eid elvl rep body)

  def substEigenList (eid elvl : Nat) (rep : Term Con) : List (Term Con) → List (Term Con)
    | [] => []
    | t :: ts => substEigen eid elvl rep t :: substEigenList eid elvl rep ts
end

theorem substEigenList_eq_map (eid elvl : Nat) (rep : Term Con) :
    ∀ (ts : List (Term Con)), substEigenList eid elvl rep ts = ts.map (substEigen eid elvl rep)
  | [] => rfl
  | t :: ts => by simp [substEigenList, substEigenList_eq_map eid elvl rep ts]

mutual
  theorem substEigen_eq_self_of_respectsLevel {eid elvl bound : Nat} {rep : Term Con}
      (hlt : bound < elvl) :
      ∀ (t : Term Con), t.RespectsLevel bound → substEigen eid elvl rep t = t
    | .lvar _ _, _ => rfl
    | .eigen id lvl, hresp => by
        have hle : lvl ≤ bound := hresp.1 lvl (by simp [Term.eigenLevels])
        have hne : lvl ≠ elvl := by omega
        simp [substEigen, beq_false_of_ne hne]
    | .bvar _, _ => rfl
    | .apply c args, hresp => by
        rw [Term.RespectsLevel.apply_iff] at hresp
        simp only [substEigen]
        congr 1
        exact substEigenList_eq_self_of_respectsLevel hlt args hresp
    | .lam body, hresp => by
        simp only [substEigen]
        congr 1
        exact substEigen_eq_self_of_respectsLevel hlt body hresp

  theorem substEigenList_eq_self_of_respectsLevel {eid elvl bound : Nat} {rep : Term Con}
      (hlt : bound < elvl) :
      ∀ (ts : List (Term Con)), (∀ t ∈ ts, t.RespectsLevel bound) →
        substEigenList eid elvl rep ts = ts
    | [], _ => rfl
    | t :: ts, hall => by
        simp [substEigenList,
          substEigen_eq_self_of_respectsLevel hlt t (hall t (List.mem_cons_self ..)),
          substEigenList_eq_self_of_respectsLevel hlt ts (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
end

mutual
  theorem substEigen_lvars_nil {eid elvl : Nat} {rep : Term Con} (hrep : rep.lvars = []) :
      ∀ (t : Term Con), t.lvars = [] → (substEigen eid elvl rep t).lvars = []
    | .lvar _ _, h => by simp [Term.lvars] at h
    | .eigen id lvl, _ => by
        simp only [substEigen]
        split
        · exact hrep
        · rfl
    | .bvar _, _ => rfl
    | .apply _ args, h => substEigenList_lvarsList_nil hrep args h
    | .lam body, h => substEigen_lvars_nil hrep body h

  theorem substEigenList_lvarsList_nil {eid elvl : Nat} {rep : Term Con} (hrep : rep.lvars = []) :
      ∀ (ts : List (Term Con)), Term.lvarsList ts = [] →
        Term.lvarsList (substEigenList eid elvl rep ts) = []
    | [], _ => rfl
    | t :: ts, h => by
        simp only [Term.lvarsList, List.append_eq_nil_iff] at h
        simp [substEigenList, Term.lvarsList,
          substEigen_lvars_nil hrep t h.1, substEigenList_lvarsList_nil hrep ts h.2]
end

mutual
  theorem substEigen_respectsLevel {eid elvl bound : Nat} {rep : Term Con}
      (hrep : rep.RespectsLevel elvl) (hle : elvl ≤ bound) :
      ∀ (t : Term Con), t.RespectsLevel bound → (substEigen eid elvl rep t).RespectsLevel bound
    | .lvar _ _, h => h
    | .eigen id lvl, h => by
        simp only [substEigen]
        split
        · exact hrep.mono hle
        · exact h
    | .bvar _, h => h
    | .apply _ args, h => by
        rw [Term.RespectsLevel.apply_iff] at h
        simp only [substEigen]
        rw [Term.RespectsLevel.apply_iff]
        intro u hu
        rw [substEigenList_eq_map] at hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        exact substEigen_respectsLevel hrep hle a (h a ha)
    | .lam body, h => substEigen_respectsLevel hrep hle body h
end

mutual
  theorem substEigen_closedAt {eid elvl : Nat} {rep : Term Con} (hrep : rep.ClosedAt 0) :
      ∀ {d : Nat} (t : Term Con), t.ClosedAt d → (substEigen eid elvl rep t).ClosedAt d
    | _, .lvar _ _, _ => trivial
    | d, .eigen id lvl, _ => by
        simp only [substEigen]
        split
        · exact hrep.mono (Nat.zero_le d)
        · trivial
    | _, .bvar _, h => h
    | d, .apply _ args, h => substEigenList_closedAt hrep args h
    | d, .lam body, h => substEigen_closedAt hrep body h

  theorem substEigenList_closedAt {eid elvl : Nat} {rep : Term Con} (hrep : rep.ClosedAt 0) :
      ∀ {d : Nat} (ts : List (Term Con)), Term.ClosedAtList d ts →
        Term.ClosedAtList d (substEigenList eid elvl rep ts)
    | _, [], _ => trivial
    | _, t :: ts, ⟨ht, hts⟩ => ⟨substEigen_closedAt hrep t ht, substEigenList_closedAt hrep ts hts⟩
end

mutual
  theorem substEigen_openBVar {eid elvl : Nat} {rep : Term Con} (hrep : rep.ClosedAt 0) :
      ∀ (k : Nat) (arg t : Term Con),
        substEigen eid elvl rep (openBVar k arg t) =
          openBVar k (substEigen eid elvl rep arg) (substEigen eid elvl rep t)
    | _, _, .lvar _ _ => rfl
    | k, arg, .eigen id lvl => by
        simp only [openBVar, substEigen]
        split
        · exact (openBVar_eq_self_of_closedAt (Nat.zero_le k) rep hrep).symm
        · rfl
    | k, arg, .bvar idx => by
        simp only [openBVar, substEigen]
        split
        · rfl
        · split <;> rfl
    | k, arg, .apply c args => by
        simp only [openBVar, substEigen]
        congr 1
        exact substEigenList_openBVarList hrep k arg args
    | k, arg, .lam body => by
        simp only [openBVar, substEigen]
        congr 1
        exact substEigen_openBVar hrep (k + 1) arg body

  theorem substEigenList_openBVarList {eid elvl : Nat} {rep : Term Con} (hrep : rep.ClosedAt 0) :
      ∀ (k : Nat) (arg : Term Con) (ts : List (Term Con)),
        substEigenList eid elvl rep (openBVarList k arg ts) =
          openBVarList k (substEigen eid elvl rep arg) (substEigenList eid elvl rep ts)
    | _, _, [] => rfl
    | k, arg, t :: ts => by
        simp [openBVarList, substEigenList,
          substEigen_openBVar hrep k arg t,
          substEigenList_openBVarList hrep k arg ts]
end

mutual
  theorem substEigen_evalVal_of_eigenFree (eid elvl : Nat) (rep : Term Con) (θ : Valuation Con) :
      ∀ (t : Term Con), t.eigenLevels = [] →
        substEigen eid elvl rep (evalVal θ t) =
          evalVal (fun i => substEigen eid elvl rep (θ i)) t
    | .lvar _ _, _ => rfl
    | .eigen _ _, h => by simp [Term.eigenLevels] at h
    | .bvar _, _ => rfl
    | .apply _ args, h => by
        simp only [evalVal, substEigen]
        congr 1
        exact substEigenList_evalValList_of_eigenFree eid elvl rep θ args h
    | .lam body, h => by
        simp only [evalVal, substEigen]
        congr 1
        exact substEigen_evalVal_of_eigenFree eid elvl rep θ body h

  theorem substEigenList_evalValList_of_eigenFree (eid elvl : Nat) (rep : Term Con) (θ : Valuation Con) :
      ∀ (ts : List (Term Con)), Term.eigenLevelsList ts = [] →
        substEigenList eid elvl rep (evalValList θ ts) =
          evalValList (fun i => substEigen eid elvl rep (θ i)) ts
    | [], _ => rfl
    | t :: ts, h => by
        simp only [Term.eigenLevelsList, List.append_eq_nil_iff] at h
        simp [evalValList, substEigenList,
          substEigen_evalVal_of_eigenFree eid elvl rep θ t h.1,
          substEigenList_evalValList_of_eigenFree eid elvl rep θ ts h.2]
end

theorem Term.eigenLevelsList_eq_nil_iff :
    ∀ {ts : List (Term Con)}, Term.eigenLevelsList ts = [] ↔ ∀ t ∈ ts, t.eigenLevels = []
  | [] => by simp [Term.eigenLevelsList]
  | t :: ts => by simp [Term.eigenLevelsList, List.append_eq_nil_iff, Term.eigenLevelsList_eq_nil_iff]

mutual
  /-- Freshen all logic variables in a clause template by shifting IDs by `base`
  and stamping them at quantifier level `lvl`. -/
  def freshenTerm (base lvl : Nat) : Term Con → Term Con
    | .lvar id _ => .lvar (base + id) lvl
    | .eigen id l => .eigen id l
    | .bvar idx => .bvar idx
    | .apply c args => .apply c (freshenTermList base lvl args)
    | .lam body => .lam (freshenTerm base lvl body)

  def freshenTermList (base lvl : Nat) : List (Term Con) → List (Term Con)
    | [] => []
    | t :: ts => freshenTerm base lvl t :: freshenTermList base lvl ts
end

theorem freshenTermList_eq_map (base lvl : Nat) :
    ∀ (ts : List (Term Con)), freshenTermList base lvl ts = ts.map (freshenTerm base lvl)
  | [] => rfl
  | t :: ts => by simp [freshenTermList, freshenTermList_eq_map base lvl ts]

mutual
  theorem freshenTerm_allIdsLt {base lvl n : Nat} :
      ∀ (t : Term Con), t.AllIdsLt n → (freshenTerm base lvl t).AllIdsLt (base + n)
    | .lvar id _, h => by
        have hid : id < n := h id (by simp [Term.varIds, Term.lvars])
        intro x hx
        simp only [freshenTerm, Term.varIds, Term.lvars, List.map_cons, List.map_nil,
          List.mem_singleton] at hx
        subst hx; omega
    | .eigen _ _, _ => fun _ h => by simp [freshenTerm, Term.varIds, Term.lvars] at h
    | .bvar _, _ => fun _ h => by simp [freshenTerm, Term.varIds, Term.lvars] at h
    | .apply c args, h => by
        intro id hid
        simp only [freshenTerm, Term.varIds, Term.lvars] at hid
        exact freshenTermList_allIdsLt args h id hid
    | .lam body, h => freshenTerm_allIdsLt body h

  theorem freshenTermList_allIdsLt {base lvl n : Nat} :
      ∀ (ts : List (Term Con)),
        (∀ id ∈ (Term.lvarsList ts).map Prod.fst, id < n) →
        ∀ id ∈ (Term.lvarsList (freshenTermList base lvl ts)).map Prod.fst, id < base + n
    | [], _, _, h => by simp [freshenTermList, Term.lvarsList] at h
    | t :: ts, hall, id, hid => by
        simp only [freshenTermList, Term.lvarsList, List.map_append, List.mem_append] at hid
        rcases hid with h1 | h2
        · exact freshenTerm_allIdsLt t
            (fun x hx => hall x (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inl hx))
            id h1
        · exact freshenTermList_allIdsLt ts
            (fun x hx => hall x (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inr hx))
            id h2
end

mutual
  theorem freshenTerm_wellLeveled {base lvl n : Nat} {lvls : Nat → Nat}
      (hl : ∀ i < n, lvls (base + i) = lvl) :
      ∀ (t : Term Con), t.AllIdsLt n → (freshenTerm base lvl t).WellLeveled lvls
    | .lvar id _, h => by
        have hid : id < n := h id (by simp [Term.varIds, Term.lvars])
        intro p hp
        simp only [freshenTerm, Term.lvars, List.mem_singleton] at hp
        subst hp
        exact (hl id hid).symm
    | .eigen _ _, _ => fun _ h => by simp [freshenTerm, Term.lvars] at h
    | .bvar _, _ => fun _ h => by simp [freshenTerm, Term.lvars] at h
    | .apply c args, h => by
        simp only [freshenTerm]
        rw [Term.WellLeveled.apply_iff]
        intro u hu
        rw [freshenTermList_eq_map] at hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        have haLt : a.AllIdsLt n := fun id hid =>
          h id (by
            simp only [Term.varIds, Term.lvars]
            have : ∀ (xs : List (Term Con)), a ∈ xs → id ∈ a.varIds → id ∈ (Term.lvarsList xs).map Prod.fst := by
              intro xs; induction xs with
              | nil => intro h0; cases h0
              | cons y ys ihy =>
                  intro hmem hidx
                  simp only [Term.lvarsList, List.map_append, List.mem_append]
                  rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact .inl hidx
                  · exact .inr (ihy hmem' hidx)
            exact this args ha hid)
        exact freshenTerm_wellLeveled hl a haLt
    | .lam body, h => freshenTerm_wellLeveled hl body h
end

mutual
  theorem freshenTerm_respectsLevel {base lvl : Nat} :
      ∀ (t : Term Con), t.eigenLevels = [] → (freshenTerm base lvl t).RespectsLevel lvl
    | .lvar _ _, _ => ⟨fun _ h => by simp [freshenTerm, Term.eigenLevels] at h,
                       fun p hp => by simp [freshenTerm, Term.lvars] at hp; subst hp; exact Nat.le_refl _⟩
    | .eigen _ _, h => by simp [Term.eigenLevels] at h
    | .bvar _, _ => ⟨fun _ h => by simp [freshenTerm, Term.eigenLevels] at h,
                     fun _ h => by simp [freshenTerm, Term.lvars] at h⟩
    | .apply _ args, h => by
        simp only [freshenTerm]
        rw [Term.RespectsLevel.apply_iff]
        intro u hu
        rw [freshenTermList_eq_map] at hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        exact freshenTerm_respectsLevel a ((Term.eigenLevelsList_eq_nil_iff.mp h) a ha)
    | .lam body, h => freshenTerm_respectsLevel body h
end

mutual
  theorem evalVal_freshenTerm (ρ : Valuation Con) (base lvl : Nat) :
      ∀ (t : Term Con), evalVal ρ (freshenTerm base lvl t) = evalVal (fun i => ρ (base + i)) t
    | .lvar _ _ => rfl
    | .eigen _ _ => rfl
    | .bvar _ => rfl
    | .apply _ args => by
        simp only [freshenTerm, evalVal]
        congr 1
        exact evalValList_freshenTermList ρ base lvl args
    | .lam body => by
        simp only [freshenTerm, evalVal]
        congr 1
        exact evalVal_freshenTerm ρ base lvl body

  theorem evalValList_freshenTermList (ρ : Valuation Con) (base lvl : Nat) :
      ∀ (ts : List (Term Con)),
        evalValList ρ (freshenTermList base lvl ts) = evalValList (fun i => ρ (base + i)) ts
    | [] => rfl
    | t :: ts => by
        simp [freshenTermList, evalValList,
          evalVal_freshenTerm ρ base lvl t, evalValList_freshenTermList ρ base lvl ts]
end

mutual
  theorem openBVar_allIdsLt {next : Nat} {arg : Term Con} (harg : arg.AllIdsLt next) :
      ∀ (k : Nat) (t : Term Con), t.AllIdsLt next → (openBVar k arg t).AllIdsLt next
    | _, .lvar _ _, h => h
    | _, .eigen _ _, h => h
    | k, .bvar idx, _ => by
        simp only [openBVar]
        split
        · exact harg
        · split <;> exact fun _ h => by simp [Term.varIds, Term.lvars] at h
    | k, .apply _ args, h => by
        intro id hid
        simp only [openBVar, Term.varIds, Term.lvars] at hid
        exact openBVarList_allIdsLt harg k args h id hid
    | k, .lam body, h => openBVar_allIdsLt harg (k + 1) body h

  theorem openBVarList_allIdsLt {next : Nat} {arg : Term Con} (harg : arg.AllIdsLt next) :
      ∀ (k : Nat) (ts : List (Term Con)),
        (∀ id ∈ (Term.lvarsList ts).map Prod.fst, id < next) →
        ∀ id ∈ (Term.lvarsList (openBVarList k arg ts)).map Prod.fst, id < next
    | _, [], _, _, h => by simp [openBVarList, Term.lvarsList] at h
    | k, t :: ts, hall, id, hid => by
        simp only [openBVarList, Term.lvarsList, List.map_append, List.mem_append] at hid
        rcases hid with h1 | h2
        · exact openBVar_allIdsLt harg k t
            (fun x hx => hall x (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inl hx))
            id h1
        · exact openBVarList_allIdsLt harg k ts
            (fun x hx => hall x (by simp only [Term.lvarsList, List.map_append, List.mem_append]; exact .inr hx))
            id h2
end

theorem openBVarList_eq_map (k : Nat) (arg : Term Con) :
    ∀ (ts : List (Term Con)), openBVarList k arg ts = ts.map (openBVar k arg)
  | [] => rfl
  | t :: ts => by simp [openBVarList, openBVarList_eq_map k arg ts]

mutual
  theorem openBVar_wellLeveled {lvls : Nat → Nat} {arg : Term Con} (harg : arg.WellLeveled lvls) :
      ∀ (k : Nat) (t : Term Con), t.WellLeveled lvls → (openBVar k arg t).WellLeveled lvls
    | _, .lvar _ _, h => h
    | _, .eigen _ _, h => h
    | k, .bvar idx, _ => by
        simp only [openBVar]
        split
        · exact harg
        · split <;> exact fun _ h => by simp [Term.lvars] at h
    | k, .apply _ args, h => by
        rw [Term.WellLeveled.apply_iff] at h
        simp only [openBVar]
        rw [Term.WellLeveled.apply_iff]
        intro u hu
        rw [openBVarList_eq_map] at hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        exact openBVar_wellLeveled harg k a (h a ha)
    | k, .lam body, h => openBVar_wellLeveled harg (k + 1) body h
end

mutual
  theorem openBVar_respectsLevel {bound : Nat} {arg : Term Con} (harg : arg.RespectsLevel bound) :
      ∀ (k : Nat) (t : Term Con), t.RespectsLevel bound → (openBVar k arg t).RespectsLevel bound
    | _, .lvar _ _, h => h
    | _, .eigen _ _, h => h
    | k, .bvar idx, _ => by
        simp only [openBVar]
        split
        · exact harg
        · split <;> exact ⟨fun _ h => by simp [Term.eigenLevels] at h, fun _ h => by simp [Term.lvars] at h⟩
    | k, .apply _ args, h => by
        rw [Term.RespectsLevel.apply_iff] at h
        simp only [openBVar]
        rw [Term.RespectsLevel.apply_iff]
        intro u hu
        rw [openBVarList_eq_map] at hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        exact openBVar_respectsLevel harg k a (h a ha)
    | k, .lam body, h => openBVar_respectsLevel harg (k + 1) body h
end

mutual
  theorem evalVal_openBVar {ρ : Valuation Con} (hclosed : ∀ id, (ρ id).ClosedAt 0) :
      ∀ (k : Nat) (arg t : Term Con),
        evalVal ρ (openBVar k arg t) = openBVar k (evalVal ρ arg) (evalVal ρ t)
    | k, _, .lvar id _ => (openBVar_eq_self_of_closedAt (Nat.zero_le k) (ρ id) (hclosed id)).symm
    | _, _, .eigen _ _ => rfl
    | k, arg, .bvar idx => by
        simp only [openBVar, evalVal]
        split
        · rfl
        · split <;> rfl
    | k, arg, .apply _ args => by
        simp only [openBVar, evalVal]
        congr 1
        exact evalValList_openBVarList hclosed k arg args
    | k, arg, .lam body => by
        simp only [openBVar, evalVal]
        congr 1
        exact evalVal_openBVar hclosed (k + 1) arg body

  theorem evalValList_openBVarList {ρ : Valuation Con} (hclosed : ∀ id, (ρ id).ClosedAt 0) :
      ∀ (k : Nat) (arg : Term Con) (ts : List (Term Con)),
        evalValList ρ (openBVarList k arg ts) = openBVarList k (evalVal ρ arg) (evalValList ρ ts)
    | _, _, [] => rfl
    | k, arg, t :: ts => by
        simp [openBVarList, evalValList,
          evalVal_openBVar hclosed k arg t, evalValList_openBVarList hclosed k arg ts]
end

end TermOps

/-! ## Moded goal suspension, scoped logic programs, and declarative semantics -/

section ModedResolution

variable {Pred Con : Type}

/-- Argument-level mode annotation for moded suspension declarations. -/
inductive ArgMode where
  | inMode
  | outMode
  | groundMode
  | anyMode
  deriving DecidableEq, Repr

/-- An atomic goal `P(t₁, …, tₙ)`. -/
structure Atom (Pred Con : Type) where
  pred : Pred
  args : List (Term Con)
  deriving DecidableEq, Repr

/-- Goals of a scoped moded logic program (atoms, scoped equality, conjunction,
explicit existential and universal quantification with Miller eigenvariables). -/
inductive Goal (Pred Con : Type) where
  | atom (a : Atom Pred Con)
  | eq (lhs rhs : Term Con)
  | conj (g1 g2 : Goal Pred Con)
  | existsGoal (body : Goal Pred Con)
  | forallGoal (body : Goal Pred Con)
  deriving DecidableEq, Repr

/-- A goal tagged with the quantifier depth `lvl` at which it is evaluated. -/
structure ScopedGoal (Pred Con : Type) where
  lvl : Nat
  goal : Goal Pred Con
  deriving DecidableEq, Repr

/-- A logic-program clause template `head :- body` with `numVars` template variables
indexed `0 .. numVars - 1`. -/
structure Clause (Pred Con : Type) where
  numVars : Nat
  head : Atom Pred Con
  body : List (Goal Pred Con)
  deriving DecidableEq, Repr

/-- A moded logic program: a finite list of clauses plus per-predicate mode
declarations (`none` means unconstrained / `anyMode`). -/
structure Program (Pred Con : Type) where
  clauses : List (Clause Pred Con)
  modeOf : Pred → Option (List ArgMode)

def Atom.AllIdsLt (next : Nat) (a : Atom Pred Con) : Prop :=
  ∀ t ∈ a.args, t.AllIdsLt next

def Atom.WellLeveled (lvls : Nat → Nat) (a : Atom Pred Con) : Prop :=
  ∀ t ∈ a.args, t.WellLeveled lvls

def Atom.RespectsLevel (bound : Nat) (a : Atom Pred Con) : Prop :=
  ∀ t ∈ a.args, t.RespectsLevel bound

def Atom.EigenFree (a : Atom Pred Con) : Prop :=
  ∀ t ∈ a.args, t.eigenLevels = []

def Goal.AllIdsLt (next : Nat) : Goal Pred Con → Prop
  | .atom a => a.AllIdsLt next
  | .eq t1 t2 => t1.AllIdsLt next ∧ t2.AllIdsLt next
  | .conj g1 g2 => g1.AllIdsLt next ∧ g2.AllIdsLt next
  | .existsGoal body => body.AllIdsLt next
  | .forallGoal body => body.AllIdsLt next

def Goal.WellLeveled (lvls : Nat → Nat) : Goal Pred Con → Prop
  | .atom a => a.WellLeveled lvls
  | .eq t1 t2 => t1.WellLeveled lvls ∧ t2.WellLeveled lvls
  | .conj g1 g2 => g1.WellLeveled lvls ∧ g2.WellLeveled lvls
  | .existsGoal body => body.WellLeveled lvls
  | .forallGoal body => body.WellLeveled lvls

def Goal.RespectsLevel (bound : Nat) : Goal Pred Con → Prop
  | .atom a => a.RespectsLevel bound
  | .eq t1 t2 => t1.RespectsLevel bound ∧ t2.RespectsLevel bound
  | .conj g1 g2 => g1.RespectsLevel bound ∧ g2.RespectsLevel bound
  | .existsGoal body => body.RespectsLevel bound
  | .forallGoal body => body.RespectsLevel bound

def Goal.EigenFree : Goal Pred Con → Prop
  | .atom a => a.EigenFree
  | .eq t1 t2 => t1.eigenLevels = [] ∧ t2.eigenLevels = []
  | .conj g1 g2 => g1.EigenFree ∧ g2.EigenFree
  | .existsGoal body => body.EigenFree
  | .forallGoal body => body.EigenFree

def Clause.WellFormed (c : Clause Pred Con) : Prop :=
  c.head.AllIdsLt c.numVars ∧ c.head.EigenFree ∧
  ∀ g ∈ c.body, g.AllIdsLt c.numVars ∧ g.EigenFree

def Program.WellFormed (prog : Program Pred Con) : Prop :=
  ∀ c ∈ prog.clauses, c.WellFormed

def evalAtom (ρ : Valuation Con) (a : Atom Pred Con) : Atom Pred Con :=
  ⟨a.pred, evalValList ρ a.args⟩

def evalGoal (ρ : Valuation Con) : Goal Pred Con → Goal Pred Con
  | .atom a => .atom (evalAtom ρ a)
  | .eq t1 t2 => .eq (evalVal ρ t1) (evalVal ρ t2)
  | .conj g1 g2 => .conj (evalGoal ρ g1) (evalGoal ρ g2)
  | .existsGoal body => .existsGoal (evalGoal ρ body)
  | .forallGoal body => .forallGoal (evalGoal ρ body)

def openBVarAtom (k : Nat) (arg : Term Con) (a : Atom Pred Con) : Atom Pred Con :=
  ⟨a.pred, openBVarList k arg a.args⟩

def openBVarGoal (k : Nat) (arg : Term Con) : Goal Pred Con → Goal Pred Con
  | .atom a => .atom (openBVarAtom k arg a)
  | .eq t1 t2 => .eq (openBVar k arg t1) (openBVar k arg t2)
  | .conj g1 g2 => .conj (openBVarGoal k arg g1) (openBVarGoal k arg g2)
  | .existsGoal body => .existsGoal (openBVarGoal (k + 1) arg body)
  | .forallGoal body => .forallGoal (openBVarGoal (k + 1) arg body)

def substEigenAtom (eid elvl : Nat) (rep : Term Con) (a : Atom Pred Con) : Atom Pred Con :=
  ⟨a.pred, substEigenList eid elvl rep a.args⟩

def substEigenGoal (eid elvl : Nat) (rep : Term Con) : Goal Pred Con → Goal Pred Con
  | .atom a => .atom (substEigenAtom eid elvl rep a)
  | .eq t1 t2 => .eq (substEigen eid elvl rep t1) (substEigen eid elvl rep t2)
  | .conj g1 g2 => .conj (substEigenGoal eid elvl rep g1) (substEigenGoal eid elvl rep g2)
  | .existsGoal body => .existsGoal (substEigenGoal eid elvl rep body)
  | .forallGoal body => .forallGoal (substEigenGoal eid elvl rep body)

def freshenAtom (base lvl : Nat) (a : Atom Pred Con) : Atom Pred Con :=
  ⟨a.pred, freshenTermList base lvl a.args⟩

def freshenGoal (base lvl : Nat) : Goal Pred Con → Goal Pred Con
  | .atom a => .atom (freshenAtom base lvl a)
  | .eq t1 t2 => .eq (freshenTerm base lvl t1) (freshenTerm base lvl t2)
  | .conj g1 g2 => .conj (freshenGoal base lvl g1) (freshenGoal base lvl g2)
  | .existsGoal body => .existsGoal (freshenGoal base lvl body)
  | .forallGoal body => .forallGoal (freshenGoal base lvl body)

theorem Goal.AllIdsLt.mono {m n : Nat} (hle : m ≤ n) :
    ∀ (g : Goal Pred Con), g.AllIdsLt m → g.AllIdsLt n
  | .atom _, h => fun t ht => (h t ht).mono hle
  | .eq _ _, ⟨h1, h2⟩ => ⟨h1.mono hle, h2.mono hle⟩
  | .conj g1 g2, ⟨h1, h2⟩ => ⟨Goal.AllIdsLt.mono hle g1 h1, Goal.AllIdsLt.mono hle g2 h2⟩
  | .existsGoal body, h => Goal.AllIdsLt.mono hle body h
  | .forallGoal body, h => Goal.AllIdsLt.mono hle body h

theorem Goal.WellLeveled.congr_of_lt {lvls1 lvls2 : Nat → Nat} {next : Nat}
    (hagree : ∀ k < next, lvls1 k = lvls2 k) :
    ∀ (g : Goal Pred Con), g.AllIdsLt next → g.WellLeveled lvls1 → g.WellLeveled lvls2
  | .atom _, hlt, hwl => fun t ht => (hwl t ht).congr_of_lt hagree (hlt t ht)
  | .eq _ _, ⟨hl1, hl2⟩, ⟨hw1, hw2⟩ =>
      ⟨hw1.congr_of_lt hagree hl1, hw2.congr_of_lt hagree hl2⟩
  | .conj g1 g2, ⟨hl1, hl2⟩, ⟨hw1, hw2⟩ =>
      ⟨Goal.WellLeveled.congr_of_lt hagree g1 hl1 hw1, Goal.WellLeveled.congr_of_lt hagree g2 hl2 hw2⟩
  | .existsGoal body, hlt, hwl => Goal.WellLeveled.congr_of_lt hagree body hlt hwl
  | .forallGoal body, hlt, hwl => Goal.WellLeveled.congr_of_lt hagree body hlt hwl

theorem Goal.RespectsLevel.mono {a b : Nat} (hle : a ≤ b) :
    ∀ (g : Goal Pred Con), g.RespectsLevel a → g.RespectsLevel b
  | .atom _, h => fun t ht => (h t ht).mono hle
  | .eq _ _, ⟨h1, h2⟩ => ⟨h1.mono hle, h2.mono hle⟩
  | .conj g1 g2, ⟨h1, h2⟩ => ⟨Goal.RespectsLevel.mono hle g1 h1, Goal.RespectsLevel.mono hle g2 h2⟩
  | .existsGoal body, h => Goal.RespectsLevel.mono hle body h
  | .forallGoal body, h => Goal.RespectsLevel.mono hle body h

theorem evalGoal_congr_of_lt {next : Nat} {ρ1 ρ2 : Valuation Con}
    (hagree : ∀ k < next, ρ1 k = ρ2 k) :
    ∀ (g : Goal Pred Con), g.AllIdsLt next → evalGoal ρ1 g = evalGoal ρ2 g
  | .atom a, hlt => by
      cases a
      simp only [evalGoal, evalAtom]
      congr 2
      rw [evalValList_eq_map, evalValList_eq_map]
      exact List.map_congr_left fun t ht => evalVal_congr_of_lt hagree (hlt t ht)
  | .eq t1 t2, ⟨h1, h2⟩ => by
      simp only [evalGoal, evalVal_congr_of_lt hagree h1, evalVal_congr_of_lt hagree h2]
  | .conj g1 g2, ⟨h1, h2⟩ => by
      simp only [evalGoal, evalGoal_congr_of_lt hagree g1 h1, evalGoal_congr_of_lt hagree g2 h2]
  | .existsGoal body, h => by
      simp only [evalGoal, evalGoal_congr_of_lt hagree body h]
  | .forallGoal body, h => by
      simp only [evalGoal, evalGoal_congr_of_lt hagree body h]

theorem evalGoal_respectsLevel {lvls : Nat → Nat} {ρ : Valuation Con} {bound : Nat}
    (hρ : GroundValuation lvls ρ) :
    ∀ (g : Goal Pred Con), g.WellLeveled lvls → g.RespectsLevel bound →
      (evalGoal ρ g).RespectsLevel bound
  | .atom a, hwl, hresp => by
      intro u hu
      simp only [evalAtom, evalValList_eq_map] at hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact evalVal_respectsLevel hρ t (hwl t ht) (hresp t ht)
  | .eq t1 t2, ⟨hw1, hw2⟩, ⟨hr1, hr2⟩ =>
      ⟨evalVal_respectsLevel hρ t1 hw1 hr1, evalVal_respectsLevel hρ t2 hw2 hr2⟩
  | .conj g1 g2, ⟨hw1, hw2⟩, ⟨hr1, hr2⟩ =>
      ⟨evalGoal_respectsLevel hρ g1 hw1 hr1, evalGoal_respectsLevel hρ g2 hw2 hr2⟩
  | .existsGoal body, hwl, hresp => evalGoal_respectsLevel hρ body hwl hresp
  | .forallGoal body, hwl, hresp => evalGoal_respectsLevel hρ body hwl hresp

theorem evalGoal_openBVarGoal {ρ : Valuation Con} (hclosed : ∀ id, (ρ id).ClosedAt 0) :
    ∀ (k : Nat) (arg : Term Con) (g : Goal Pred Con),
      evalGoal ρ (openBVarGoal k arg g) = openBVarGoal k (evalVal ρ arg) (evalGoal ρ g)
  | k, arg, .atom a => by
      simp only [openBVarGoal, evalGoal, openBVarAtom, evalAtom,
        evalValList_openBVarList hclosed k arg a.args]
  | k, arg, .eq t1 t2 => by
      simp only [openBVarGoal, evalGoal,
        evalVal_openBVar hclosed k arg t1, evalVal_openBVar hclosed k arg t2]
  | k, arg, .conj g1 g2 => by
      simp only [openBVarGoal, evalGoal,
        evalGoal_openBVarGoal hclosed k arg g1, evalGoal_openBVarGoal hclosed k arg g2]
  | k, arg, .existsGoal body => by
      simp only [openBVarGoal, evalGoal, evalGoal_openBVarGoal hclosed (k + 1) arg body]
  | k, arg, .forallGoal body => by
      simp only [openBVarGoal, evalGoal, evalGoal_openBVarGoal hclosed (k + 1) arg body]

theorem substEigenGoal_eq_self_of_respectsLevel {eid elvl bound : Nat} {rep : Term Con}
    (hlt : bound < elvl) :
    ∀ (g : Goal Pred Con), g.RespectsLevel bound → substEigenGoal eid elvl rep g = g
  | .atom a, hresp => by
      cases a
      simp only [substEigenGoal, substEigenAtom]
      congr 2
      exact substEigenList_eq_self_of_respectsLevel hlt _ hresp
  | .eq t1 t2, ⟨h1, h2⟩ => by
      simp only [substEigenGoal,
        substEigen_eq_self_of_respectsLevel hlt t1 h1,
        substEigen_eq_self_of_respectsLevel hlt t2 h2]
  | .conj g1 g2, ⟨h1, h2⟩ => by
      simp only [substEigenGoal,
        substEigenGoal_eq_self_of_respectsLevel hlt g1 h1,
        substEigenGoal_eq_self_of_respectsLevel hlt g2 h2]
  | .existsGoal body, h => by
      simp only [substEigenGoal, substEigenGoal_eq_self_of_respectsLevel hlt body h]
  | .forallGoal body, h => by
      simp only [substEigenGoal, substEigenGoal_eq_self_of_respectsLevel hlt body h]

theorem substEigenGoal_openBVarGoal {eid elvl : Nat} {rep : Term Con} (hrep : rep.ClosedAt 0) :
    ∀ (k : Nat) (arg : Term Con) (g : Goal Pred Con),
      substEigenGoal eid elvl rep (openBVarGoal k arg g) =
        openBVarGoal k (substEigen eid elvl rep arg) (substEigenGoal eid elvl rep g)
  | k, arg, .atom a => by
      simp only [openBVarGoal, substEigenGoal, openBVarAtom, substEigenAtom,
        substEigenList_openBVarList hrep k arg a.args]
  | k, arg, .eq t1 t2 => by
      simp only [openBVarGoal, substEigenGoal,
        substEigen_openBVar hrep k arg t1, substEigen_openBVar hrep k arg t2]
  | k, arg, .conj g1 g2 => by
      simp only [openBVarGoal, substEigenGoal,
        substEigenGoal_openBVarGoal hrep k arg g1, substEigenGoal_openBVarGoal hrep k arg g2]
  | k, arg, .existsGoal body => by
      simp only [openBVarGoal, substEigenGoal, substEigenGoal_openBVarGoal hrep (k + 1) arg body]
  | k, arg, .forallGoal body => by
      simp only [openBVarGoal, substEigenGoal, substEigenGoal_openBVarGoal hrep (k + 1) arg body]

theorem substEigenGoal_evalGoal_of_eigenFree (eid elvl : Nat) (rep : Term Con) (θ : Valuation Con) :
    ∀ (g : Goal Pred Con), g.EigenFree →
      substEigenGoal eid elvl rep (evalGoal θ g) =
        evalGoal (fun i => substEigen eid elvl rep (θ i)) g
  | .atom a, hef => by
      cases a
      simp only [evalGoal, substEigenGoal, evalAtom, substEigenAtom]
      congr 2
      exact substEigenList_evalValList_of_eigenFree eid elvl rep θ _
        (Term.eigenLevelsList_eq_nil_iff.mpr hef)
  | .eq t1 t2, ⟨h1, h2⟩ => by
      simp only [evalGoal, substEigenGoal,
        substEigen_evalVal_of_eigenFree eid elvl rep θ t1 h1,
        substEigen_evalVal_of_eigenFree eid elvl rep θ t2 h2]
  | .conj g1 g2, ⟨h1, h2⟩ => by
      simp only [evalGoal, substEigenGoal,
        substEigenGoal_evalGoal_of_eigenFree eid elvl rep θ g1 h1,
        substEigenGoal_evalGoal_of_eigenFree eid elvl rep θ g2 h2]
  | .existsGoal body, h => by
      simp only [evalGoal, substEigenGoal, substEigenGoal_evalGoal_of_eigenFree eid elvl rep θ body h]
  | .forallGoal body, h => by
      simp only [evalGoal, substEigenGoal, substEigenGoal_evalGoal_of_eigenFree eid elvl rep θ body h]

theorem openBVarGoal_allIdsLt {next : Nat} {arg : Term Con} (harg : arg.AllIdsLt next) :
    ∀ (k : Nat) (g : Goal Pred Con), g.AllIdsLt next → (openBVarGoal k arg g).AllIdsLt next
  | k, .atom a, h => by
      intro u hu
      simp only [openBVarAtom, openBVarList_eq_map] at hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact openBVar_allIdsLt harg k t (h t ht)
  | k, .eq t1 t2, ⟨h1, h2⟩ => ⟨openBVar_allIdsLt harg k t1 h1, openBVar_allIdsLt harg k t2 h2⟩
  | k, .conj g1 g2, ⟨h1, h2⟩ => ⟨openBVarGoal_allIdsLt harg k g1 h1, openBVarGoal_allIdsLt harg k g2 h2⟩
  | k, .existsGoal body, h => openBVarGoal_allIdsLt harg (k + 1) body h
  | k, .forallGoal body, h => openBVarGoal_allIdsLt harg (k + 1) body h

theorem openBVarGoal_wellLeveled {lvls : Nat → Nat} {arg : Term Con} (harg : arg.WellLeveled lvls) :
    ∀ (k : Nat) (g : Goal Pred Con), g.WellLeveled lvls → (openBVarGoal k arg g).WellLeveled lvls
  | k, .atom a, h => by
      intro u hu
      simp only [openBVarAtom, openBVarList_eq_map] at hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact openBVar_wellLeveled harg k t (h t ht)
  | k, .eq t1 t2, ⟨h1, h2⟩ => ⟨openBVar_wellLeveled harg k t1 h1, openBVar_wellLeveled harg k t2 h2⟩
  | k, .conj g1 g2, ⟨h1, h2⟩ => ⟨openBVarGoal_wellLeveled harg k g1 h1, openBVarGoal_wellLeveled harg k g2 h2⟩
  | k, .existsGoal body, h => openBVarGoal_wellLeveled harg (k + 1) body h
  | k, .forallGoal body, h => openBVarGoal_wellLeveled harg (k + 1) body h

theorem openBVarGoal_respectsLevel {bound : Nat} {arg : Term Con} (harg : arg.RespectsLevel bound) :
    ∀ (k : Nat) (g : Goal Pred Con), g.RespectsLevel bound → (openBVarGoal k arg g).RespectsLevel bound
  | k, .atom a, h => by
      intro u hu
      simp only [openBVarAtom, openBVarList_eq_map] at hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact openBVar_respectsLevel harg k t (h t ht)
  | k, .eq t1 t2, ⟨h1, h2⟩ => ⟨openBVar_respectsLevel harg k t1 h1, openBVar_respectsLevel harg k t2 h2⟩
  | k, .conj g1 g2, ⟨h1, h2⟩ => ⟨openBVarGoal_respectsLevel harg k g1 h1, openBVarGoal_respectsLevel harg k g2 h2⟩
  | k, .existsGoal body, h => openBVarGoal_respectsLevel harg (k + 1) body h
  | k, .forallGoal body, h => openBVarGoal_respectsLevel harg (k + 1) body h

theorem freshenGoal_allIdsLt {base lvl n : Nat} :
    ∀ (g : Goal Pred Con), g.AllIdsLt n → (freshenGoal base lvl g).AllIdsLt (base + n)
  | .atom a, h => by
      intro u hu
      simp only [freshenAtom, freshenTermList_eq_map] at hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact freshenTerm_allIdsLt t (h t ht)
  | .eq t1 t2, ⟨h1, h2⟩ => ⟨freshenTerm_allIdsLt t1 h1, freshenTerm_allIdsLt t2 h2⟩
  | .conj g1 g2, ⟨h1, h2⟩ => ⟨freshenGoal_allIdsLt g1 h1, freshenGoal_allIdsLt g2 h2⟩
  | .existsGoal body, h => freshenGoal_allIdsLt body h
  | .forallGoal body, h => freshenGoal_allIdsLt body h

theorem freshenGoal_wellLeveled {base lvl n : Nat} {lvls : Nat → Nat}
    (hl : ∀ i < n, lvls (base + i) = lvl) :
    ∀ (g : Goal Pred Con), g.AllIdsLt n → (freshenGoal base lvl g).WellLeveled lvls
  | .atom a, h => by
      intro u hu
      simp only [freshenAtom, freshenTermList_eq_map] at hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact freshenTerm_wellLeveled hl t (h t ht)
  | .eq t1 t2, ⟨h1, h2⟩ => ⟨freshenTerm_wellLeveled hl t1 h1, freshenTerm_wellLeveled hl t2 h2⟩
  | .conj g1 g2, ⟨h1, h2⟩ => ⟨freshenGoal_wellLeveled hl g1 h1, freshenGoal_wellLeveled hl g2 h2⟩
  | .existsGoal body, h => freshenGoal_wellLeveled hl body h
  | .forallGoal body, h => freshenGoal_wellLeveled hl body h

theorem freshenGoal_respectsLevel {base lvl : Nat} :
    ∀ (g : Goal Pred Con), g.EigenFree → (freshenGoal base lvl g).RespectsLevel lvl
  | .atom a, h => by
      intro u hu
      simp only [freshenAtom, freshenTermList_eq_map] at hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact freshenTerm_respectsLevel t (h t ht)
  | .eq t1 t2, ⟨h1, h2⟩ => ⟨freshenTerm_respectsLevel t1 h1, freshenTerm_respectsLevel t2 h2⟩
  | .conj g1 g2, ⟨h1, h2⟩ => ⟨freshenGoal_respectsLevel g1 h1, freshenGoal_respectsLevel g2 h2⟩
  | .existsGoal body, h => freshenGoal_respectsLevel body h
  | .forallGoal body, h => freshenGoal_respectsLevel body h

theorem evalGoal_freshenGoal (ρ : Valuation Con) (base lvl : Nat) :
    ∀ (g : Goal Pred Con), evalGoal ρ (freshenGoal base lvl g) = evalGoal (fun i => ρ (base + i)) g
  | .atom a => by
      simp only [freshenGoal, evalGoal, freshenAtom, evalAtom,
        evalValList_freshenTermList ρ base lvl a.args]
  | .eq t1 t2 => by
      simp only [freshenGoal, evalGoal,
        evalVal_freshenTerm ρ base lvl t1, evalVal_freshenTerm ρ base lvl t2]
  | .conj g1 g2 => by
      simp only [freshenGoal, evalGoal,
        evalGoal_freshenGoal ρ base lvl g1, evalGoal_freshenGoal ρ base lvl g2]
  | .existsGoal body => by
      simp only [freshenGoal, evalGoal, evalGoal_freshenGoal ρ base lvl body]
  | .forallGoal body => by
      simp only [freshenGoal, evalGoal, evalGoal_freshenGoal ρ base lvl body]

/-- **Declarative scoped derivability** (`GroundDerives prog lvl g`) for ground
(logic-variable-free) goals at quantifier depth `lvl`:
* `.eq`: reflexivity on equal ground terms.
* `.conj`: derivability of both conjuncts.
* `.existsGoal`: witnessed by a ground, locally-closed term respecting `lvl`.
* `.forallGoal`: holds for every fresh eigenvariable at depth `lvl + 1`.
* `.clause`: clause instantiation by a ground, locally-closed valuation respecting `lvl`. -/
inductive GroundDerives (prog : Program Pred Con) : Nat → Goal Pred Con → Prop where
  | eq {lvl : Nat} {t : Term Con} :
      GroundDerives prog lvl (.eq t t)
  | conj {lvl : Nat} {g1 g2 : Goal Pred Con} :
      GroundDerives prog lvl g1 →
      GroundDerives prog lvl g2 →
      GroundDerives prog lvl (.conj g1 g2)
  | existsGoal {lvl : Nat} {body : Goal Pred Con} (w : Term Con) :
      w.lvars = [] →
      w.RespectsLevel lvl →
      w.ClosedAt 0 →
      GroundDerives prog lvl (openBVarGoal 0 w body) →
      GroundDerives prog lvl (.existsGoal body)
  | forallGoal {lvl : Nat} {body : Goal Pred Con} :
      (∀ eid : Nat, GroundDerives prog (lvl + 1) (openBVarGoal 0 (.eigen eid (lvl + 1)) body)) →
      GroundDerives prog lvl (.forallGoal body)
  | clause {lvl : Nat} {a : Atom Pred Con} (c : Clause Pred Con) (θ : Valuation Con) :
      c ∈ prog.clauses →
      (∀ i, (θ i).lvars = [] ∧ (θ i).RespectsLevel lvl ∧ (θ i).ClosedAt 0) →
      a = evalAtom θ c.head →
      (∀ g ∈ c.body, GroundDerives prog lvl (evalGoal θ g)) →
      GroundDerives prog lvl (.atom a)

/-- Eigenvariable substitution preserves `GroundDerives` for well-formed
(eigen-free) programs whenever `elvl ≤ lvl` and `rep` is ground, locally closed,
and respects `elvl`. -/
theorem GroundDerives.substEigen {prog : Program Pred Con} (hprog : prog.WellFormed)
    {eid elvl : Nat} {rep : Term Con}
    (hrepG : rep.lvars = []) (hrepR : rep.RespectsLevel elvl) (hrepC : rep.ClosedAt 0) :
    ∀ {lvl : Nat} {g : Goal Pred Con},
      elvl ≤ lvl → GroundDerives prog lvl g →
      GroundDerives prog lvl (substEigenGoal eid elvl rep g) := by
  intro lvl g hle hd
  induction hd with
  | eq => exact .eq
  | conj _ _ ih1 ih2 => exact .conj (ih1 hle) (ih2 hle)
  | existsGoal w hwG hwR hwC _ ih =>
      refine .existsGoal (ModedLogic.substEigen eid elvl rep w)
        (substEigen_lvars_nil hrepG w hwG)
        (substEigen_respectsLevel hrepR hle w hwR)
        (substEigen_closedAt hrepC w hwC) ?_
      have hih := ih hle
      rw [substEigenGoal_openBVarGoal hrepC] at hih
      exact hih
  | @forallGoal lvl' _ _ ih =>
      refine .forallGoal fun eid' => ?_
      have hle' : elvl ≤ lvl' + 1 := Nat.le_succ_of_le hle
      have hih := ih eid' hle'
      rw [substEigenGoal_openBVarGoal hrepC] at hih
      have hne : lvl' + 1 ≠ elvl := by omega
      have heig : ModedLogic.substEigen eid elvl rep (.eigen eid' (lvl' + 1)) = .eigen eid' (lvl' + 1) := by
        simp [ModedLogic.substEigen, beq_false_of_ne hne]
      rw [heig] at hih
      exact hih
  | clause c θ hc hθ ha hbody ih =>
      obtain ⟨_, hheadEF, hbodyWF⟩ := hprog c hc
      let θ' : Valuation Con := fun i => ModedLogic.substEigen eid elvl rep (θ i)
      refine .clause c θ' hc ?_ ?_ ?_
      · intro i
        exact ⟨substEigen_lvars_nil hrepG (θ i) (hθ i).1,
               substEigen_respectsLevel hrepR hle (θ i) (hθ i).2.1,
               substEigen_closedAt hrepC (θ i) (hθ i).2.2⟩
      · subst ha
        simp only [substEigenAtom, evalAtom]
        congr 1
        exact substEigenList_evalValList_of_eigenFree eid elvl rep θ c.head.args
          (Term.eigenLevelsList_eq_nil_iff.mpr hheadEF)
      · intro g hg
        have hih := ih g hg hle
        rw [substEigenGoal_evalGoal_of_eigenFree eid elvl rep θ g (hbodyWF g hg).2] at hih
        exact hih

/-- **Semantic universal instantiation**: a derivable `forallGoal` at depth `lvl`
whose body respects `lvl` holds for **every** ground, locally-closed term `u`
respecting `lvl + 1` (not merely eigenvariables). -/
theorem GroundDerives.forallGoal_inst_ground {prog : Program Pred Con} (hprog : prog.WellFormed)
    {lvl : Nat} {body : Goal Pred Con}
    (hresp : body.RespectsLevel lvl)
    (hd : GroundDerives prog lvl (.forallGoal body))
    {u : Term Con} (huG : u.lvars = []) (huR : u.RespectsLevel (lvl + 1)) (huC : u.ClosedAt 0) :
    GroundDerives prog (lvl + 1) (openBVarGoal 0 u body) := by
  cases hd with
  | forallGoal hall =>
      have h0 := hall 0
      have hsub := GroundDerives.substEigen hprog (eid := 0) (elvl := lvl + 1) huG huR huC
        (Nat.le_refl _) h0
      rw [substEigenGoal_openBVarGoal huC] at hsub
      have hrep : ModedLogic.substEigen 0 (lvl + 1) u (.eigen 0 (lvl + 1)) = u := by
        simp [ModedLogic.substEigen]
      rw [hrep, substEigenGoal_eq_self_of_respectsLevel (Nat.lt_succ_self lvl) body hresp] at hsub
      exact hsub

/-! ## Pure syntactic invariant preservation for unification (`unifyWorklist_syn`, `unify_syn`, `unifyTermLists_syn`) -/

private theorem unifyWorklist_syn [DecidableEq Con]
    (eqs : EqList Con) (s : Subst Con) (next : Nat) (inv : UnifyInv eqs s next)
    {s' : Subst Con} {next' : Nat}
    (hu : unifyWorklist eqs s next inv = some (s', next')) :
    next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s := by
  suffices hmain : ∀ (m : Nat × Nat) (eqs : EqList Con) (s : Subst Con) (next : Nat)
      (inv : UnifyInv eqs s next),
      (distinctVarCount eqs, eqsSize eqs) = m →
      ∀ {s' : Subst Con} {next' : Nat},
        unifyWorklist eqs s next inv = some (s', next') →
        next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s from
    hmain (distinctVarCount eqs, eqsSize eqs) eqs s next inv rfl hu
  intro m
  induction m using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction with
  | h m ih =>
  intro eqs s next inv hm s' next' hu
  subst hm
  cases eqs with
  | nil =>
      simp only [unifyWorklist, Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact ⟨Nat.le_refl _, inv.idem, inv.sLt, applySubst_idempotent inv.idem⟩
  | cons hd rest =>
      rcases hd with ⟨u1, u2⟩
      have hu12Lt := inv.eqsLt (u1, u2) (List.mem_cons_self ..)
      have hrestLt : EqsAllIdsLt next rest := fun p hp => inv.eqsLt p (List.mem_cons_of_mem _ hp)
      have hu12Simp := inv.eqsSimp (u1, u2) (List.mem_cons_self ..)
      have hrestSimp : EqsSimplified s rest := fun p hp => inv.eqsSimp p (List.mem_cons_of_mem _ hp)
      have bind_syn_case : ∀ {id lvl : Nat} {t : Term Con},
          (u1 = .lvar id lvl ∧ u2 = t ∨ u1 = t ∧ u2 = .lvar id lvl) →
          (∀ {s1 next1}, bindVar id lvl t s next = some (s1, next1) →
            ∀ inv1 : UnifyInv (applySubstEqs s1 rest) s1 next1,
            unifyWorklist ((u1, u2) :: rest) s next inv =
              unifyWorklist (applySubstEqs s1 rest) s1 next1 inv1) →
          (bindVar id lvl t s next = none → unifyWorklist ((u1, u2) :: rest) s next inv = none) →
          next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s := by
        intro id lvl t hor hsomeEq hnoneEq
        have hid : id < next := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu12Lt.1 id (by simp [Term.varIds, Term.lvars])
          · exact hu12Lt.2 id (by simp [Term.varIds, Term.lvars])
        have hunb : lookupSubst s id = none := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu12Simp.1 id (by simp [Term.varIds, Term.lvars])
          · exact hu12Simp.2 id (by simp [Term.varIds, Term.lvars])
        have htlt : t.AllIdsLt next := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu12Lt.2; exact hu12Lt.1
        have htsimp : t.SimplifiedUnder s := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu12Simp.2; exact hu12Simp.1
        cases hbind : bindVar id lvl t s next with
        | none => rw [hnoneEq hbind] at hu; cases hu
        | some p1 =>
            rcases p1 with ⟨s1, next1⟩
            let inv1 := unifyInv_bind hbind hid hunb htlt htsimp inv.idem inv.sLt hrestLt
            rw [hsomeEq hbind inv1] at hu
            have hdec : Prod.Lex (· < ·) (· < ·)
                (distinctVarCount (applySubstEqs s1 rest), eqsSize (applySubstEqs s1 rest))
                (distinctVarCount ((u1, u2) :: rest), eqsSize ((u1, u2) :: rest)) :=
              Prod.Lex.left _ _ (distinctVarCount_bind_lt hbind hid hunb htlt htsimp
                inv.idem inv.sLt hrestSimp
                (by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eqsVars_cons, Term.varIds, Term.lvars])
                (fun x hx => by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [eqsVars_cons, hx]))
            obtain ⟨hle1, _, _, hext1, _⟩ := bindVar_syn hbind hid hunb htlt htsimp inv.idem inv.sLt
            obtain ⟨hle2, hidem2, hlt2, hext2⟩ := ih _ hdec (applySubstEqs s1 rest) s1 next1 inv1 rfl hu
            exact ⟨Nat.le_trans hle1 hle2, hidem2, hlt2, extendsSubst_trans hext2 hext1⟩
      cases u1 with
      | lvar i1 l1 =>
          cases u2 with
          | lvar i2 l2 =>
              by_cases heq : i1 = i2
              · subst heq
                have hstep : unifyWorklist ((.lvar i1 l1, .lvar i1 l2) :: rest) s next inv =
                    unifyWorklist rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp
                rw [hstep] at hu
                have hdec : Prod.Lex (· < ·) (· < ·)
                    (distinctVarCount rest, eqsSize rest)
                    (distinctVarCount ((.lvar i1 l1, .lvar i1 l2) :: rest),
                     eqsSize ((.lvar i1 l1, .lvar i1 l2) :: rest)) := by
                  by_cases hltv : distinctVarCount rest < distinctVarCount ((.lvar i1 l1, .lvar i1 l2) :: rest)
                  · exact Prod.Lex.left _ _ hltv
                  · have hle : distinctVarCount rest ≤ distinctVarCount ((.lvar i1 l1, .lvar i1 l2) :: rest) :=
                      dedup_length_le_of_subset fun x hx => by simp [eqsVars_cons, hx]
                    have heqv : distinctVarCount rest = distinctVarCount ((.lvar i1 l1, .lvar i1 l2) :: rest) := by omega
                    rw [heqv]; exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size])
                exact ih _ hdec rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ rfl hu
              · refine bind_syn_case (.inl ⟨rfl, rfl⟩) ?_ ?_
                · intro s1 next1 hbind inv1
                  conv => lhs; rw [unifyWorklist.eq_def]
                  dsimp only
                  simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rename_i hn; rw [hbind] at hn; cases hn
                  · rename_i hs; rw [hbind] at hs; cases hs; rfl
                · intro hbind
                  conv => lhs; rw [unifyWorklist.eq_def]
                  dsimp only
                  simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rfl
                  · rename_i hs; rw [hbind] at hs; cases hs
          | eigen _ _ | bvar _ | apply _ _ | lam _ =>
              refine bind_syn_case (.inl ⟨rfl, rfl⟩) ?_ ?_
              · intro s1 next1 hbind inv1
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
      | eigen i1 l1 =>
          cases u2 with
          | lvar id lvl =>
              refine bind_syn_case (.inr ⟨rfl, rfl⟩) ?_ ?_
              · intro s1 next1 hbind inv1
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
          | eigen i2 l2 =>
              by_cases heq : i1 = i2 ∧ l1 = l2
              · obtain ⟨rfl, rfl⟩ := heq
                have hstep : unifyWorklist ((.eigen i1 l1, .eigen i1 l1) :: rest) s next inv =
                    unifyWorklist rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp
                rw [hstep] at hu
                have hdec : Prod.Lex (· < ·) (· < ·)
                    (distinctVarCount rest, eqsSize rest)
                    (distinctVarCount ((.eigen i1 l1, .eigen i1 l1) :: rest),
                     eqsSize ((.eigen i1 l1, .eigen i1 l1) :: rest)) := by
                  have heqv : distinctVarCount rest = distinctVarCount ((.eigen i1 l1, .eigen i1 l1) :: rest) := by
                    simp [distinctVarCount, eqsVars_cons, Term.varIds, Term.lvars]
                  rw [heqv]; exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size])
                exact ih _ hdec rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ rfl hu
              · have hcond : ((i1 == i2) && (l1 == l2)) = false := by
                  cases h1 : (i1 == i2) <;> cases h2 : (l1 == l2) <;> simp_all
                have hstep : unifyWorklist ((.eigen i1 l1, .eigen i2 l2) :: rest) s next inv = none := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp [hcond]
                rw [hstep] at hu; cases hu
          | bvar _ | apply _ _ | lam _ =>
              have hstep : unifyWorklist ((.eigen i1 l1, _) :: rest) s next inv = none := by
                conv => lhs; rw [unifyWorklist.eq_def]; simp
              rw [hstep] at hu; cases hu
      | bvar i1 =>
          cases u2 with
          | lvar id lvl =>
              refine bind_syn_case (.inr ⟨rfl, rfl⟩) ?_ ?_
              · intro s1 next1 hbind inv1
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
          | bvar i2 =>
              by_cases heq : i1 = i2
              · subst heq
                have hstep : unifyWorklist ((.bvar i1, .bvar i1) :: rest) s next inv =
                    unifyWorklist rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp
                rw [hstep] at hu
                have hdec : Prod.Lex (· < ·) (· < ·)
                    (distinctVarCount rest, eqsSize rest)
                    (distinctVarCount ((.bvar i1, .bvar i1) :: rest),
                     eqsSize ((.bvar i1, .bvar i1) :: rest)) := by
                  have heqv : distinctVarCount rest = distinctVarCount ((.bvar i1, .bvar i1) :: rest) := by
                    simp [distinctVarCount, eqsVars_cons, Term.varIds, Term.lvars]
                  rw [heqv]; exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size])
                exact ih _ hdec rest s next ⟨inv.idem, inv.sLt, hrestLt, hrestSimp⟩ rfl hu
              · have hstep : unifyWorklist ((.bvar i1, .bvar i2) :: rest) s next inv = none := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp [beq_false_of_ne heq]
                rw [hstep] at hu; cases hu
          | eigen _ _ | apply _ _ | lam _ =>
              have hstep : unifyWorklist ((.bvar i1, _) :: rest) s next inv = none := by
                conv => lhs; rw [unifyWorklist.eq_def]; simp
              rw [hstep] at hu; cases hu
      | lam b1 =>
          cases u2 with
          | lvar id lvl =>
              refine bind_syn_case (.inr ⟨rfl, rfl⟩) ?_ ?_
              · intro s1 next1 hbind inv1
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
          | lam b2 =>
              let inv' : UnifyInv ((b1, b2) :: rest) s next :=
                ⟨inv.idem, inv.sLt,
                 fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu12Lt; exact hrestLt p hr,
                 fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu12Simp; exact hrestSimp p hr⟩
              have hstep : unifyWorklist ((.lam b1, .lam b2) :: rest) s next inv =
                  unifyWorklist ((b1, b2) :: rest) s next inv' := by
                conv => lhs; rw [unifyWorklist.eq_def]
              rw [hstep] at hu
              have hdec : Prod.Lex (· < ·) (· < ·)
                  (distinctVarCount ((b1, b2) :: rest), eqsSize ((b1, b2) :: rest))
                  (distinctVarCount ((.lam b1, .lam b2) :: rest),
                   eqsSize ((.lam b1, .lam b2) :: rest)) := by
                have heqv : distinctVarCount ((b1, b2) :: rest) =
                    distinctVarCount ((.lam b1, .lam b2) :: rest) := by
                  simp [distinctVarCount, eqsVars_cons, Term.varIds, Term.lvars]
                rw [heqv]; exact Prod.Lex.right _ (by simp [eqsSize_cons, Term.size]; omega)
              exact ih _ hdec ((b1, b2) :: rest) s next inv' rfl hu
          | eigen _ _ | bvar _ | apply _ _ =>
              have hstep : unifyWorklist ((.lam b1, _) :: rest) s next inv = none := by
                conv => lhs; rw [unifyWorklist.eq_def]; simp
              rw [hstep] at hu; cases hu
      | apply c1 a1 =>
          cases u2 with
          | lvar id lvl =>
              refine bind_syn_case (.inr ⟨rfl, rfl⟩) ?_ ?_
              · intro s1 next1 hbind inv1
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rename_i hn; rw [hbind] at hn; cases hn
                · rename_i hs; rw [hbind] at hs; cases hs; rfl
              · intro hbind
                conv => lhs; rw [unifyWorklist.eq_def]; dsimp only
                split
                · rfl
                · rename_i hs; rw [hbind] at hs; cases hs
          | apply c2 a2 =>
              by_cases hc : c1 = c2
              · subst hc
                cases hzip : zipEqs a1 a2 with
                | none =>
                    have hstep : unifyWorklist ((.apply c1 a1, .apply c1 a2) :: rest) s next inv = none := by
                      conv => lhs; rw [unifyWorklist.eq_def]; dsimp only; simp only [↓reduceIte]
                      split
                      · rfl
                      · rename_i hs; rw [hzip] at hs; cases hs
                    rw [hstep] at hu; cases hu
                | some sub =>
                    have hsubLt := zipEqs_allIdsLt hzip hu12Lt.1 hu12Lt.2
                    have hsubSimp := zipEqs_simplified hzip hu12Simp.1 hu12Simp.2
                    let inv' : UnifyInv (sub ++ rest) s next :=
                      ⟨inv.idem, inv.sLt,
                       fun p hp => (List.mem_append.mp hp).elim (hsubLt p) (hrestLt p),
                       fun p hp => (List.mem_append.mp hp).elim (hsubSimp p) (hrestSimp p)⟩
                    have hstep : unifyWorklist ((.apply c1 a1, .apply c1 a2) :: rest) s next inv =
                        unifyWorklist (sub ++ rest) s next inv' := by
                      conv => lhs; rw [unifyWorklist.eq_def]; dsimp only; simp only [↓reduceIte]
                      split
                      · rename_i hn; rw [hzip] at hn; cases hn
                      · rename_i hs; rw [hzip] at hs; cases hs; rfl
                    rw [hstep] at hu
                    have hdec : Prod.Lex (· < ·) (· < ·)
                        (distinctVarCount (sub ++ rest), eqsSize (sub ++ rest))
                        (distinctVarCount ((.apply c1 a1, .apply c1 a2) :: rest),
                         eqsSize ((.apply c1 a1, .apply c1 a2) :: rest)) := by
                      have hsubV : ∀ x ∈ eqsVars (sub ++ rest),
                          x ∈ eqsVars ((.apply c1 a1, .apply c1 a2) :: rest) := fun x hx => by
                        rw [eqsVars_append] at hx
                        simp only [eqsVars_cons, Term.varIds, Term.lvars, List.mem_append] at hx ⊢
                        rcases hx with hxs | hxr
                        · rcases zipEqs_vars hzip x hxs with h1 | h2
                          · exact .inl (.inl h1)
                          · exact .inl (.inr h2)
                        · exact .inr hxr
                      have hle : distinctVarCount (sub ++ rest) ≤
                          distinctVarCount ((.apply c1 a1, .apply c1 a2) :: rest) :=
                        dedup_length_le_of_subset hsubV
                      by_cases hltv : distinctVarCount (sub ++ rest) <
                          distinctVarCount ((.apply c1 a1, .apply c1 a2) :: rest)
                      · exact Prod.Lex.left _ _ hltv
                      · have heqv : distinctVarCount (sub ++ rest) =
                            distinctVarCount ((.apply c1 a1, .apply c1 a2) :: rest) := by omega
                        rw [heqv]
                        exact Prod.Lex.right _ (by
                          rw [eqsSize_append, zipEqs_size hzip, eqsSize_cons]
                          simp only [Term.size]; omega)
                    exact ih _ hdec (sub ++ rest) s next inv' rfl hu
              · have hstep : unifyWorklist ((.apply c1 a1, .apply c2 a2) :: rest) s next inv = none := by
                  conv => lhs; rw [unifyWorklist.eq_def]; simp [hc]
                rw [hstep] at hu; cases hu
          | eigen _ _ | bvar _ | lam _ =>
              have hstep : unifyWorklist ((.apply c1 a1, _) :: rest) s next inv = none := by
                conv => lhs; rw [unifyWorklist.eq_def]; simp
              rw [hstep] at hu; cases hu

theorem unify_syn [DecidableEq Con] {t1 t2 : Term Con} {s s' : Subst Con} {next next' : Nat}
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (ht1 : t1.AllIdsLt next) (ht2 : t2.AllIdsLt next)
    (hu : unify t1 t2 s next hidem hlt ht1 ht2 = some (s', next')) :
    next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s :=
  unifyWorklist_syn [(applySubst s t1, applySubst s t2)] s next _ hu

theorem unifyTermLists_syn [DecidableEq Con] {ts1 ts2 : List (Term Con)} {s s' : Subst Con}
    {next next' : Nat}
    (hidem : Idempotent s) (hlt : s.AllIdsLt next)
    (ht1 : ∀ t ∈ ts1, t.AllIdsLt next) (ht2 : ∀ t ∈ ts2, t.AllIdsLt next)
    (hu : unifyTermLists ts1 ts2 s next hidem hlt ht1 ht2 = some (s', next')) :
    next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s := by
  unfold unifyTermLists at hu
  split at hu
  · cases hu
  · exact unifyWorklist_syn _ s next _ hu

/-! ## Moded goal readiness, out-of-order selection, and honest 4-valued resolution -/

def AgendaAllIdsLt (next : Nat) (ag : List (ScopedGoal Pred Con)) : Prop :=
  ∀ sg ∈ ag, sg.goal.AllIdsLt next

def AgendaWellLeveled (lvls : Nat → Nat) (ag : List (ScopedGoal Pred Con)) : Prop :=
  ∀ sg ∈ ag, sg.goal.WellLeveled lvls

def AgendaRespectsLevel (ag : List (ScopedGoal Pred Con)) : Prop :=
  ∀ sg ∈ ag, sg.goal.RespectsLevel sg.lvl

def AgendaSatisfied (prog : Program Pred Con) (ρ : Valuation Con)
    (ag : List (ScopedGoal Pred Con)) : Prop :=
  ∀ sg ∈ ag, GroundDerives prog sg.lvl (evalGoal ρ sg.goal)

/-- Readiness of one argument under mode annotation `m` and substitution `s`. -/
def argReady (s : Subst Con) : ArgMode → Term Con → Bool
  | .inMode, t => (applySubst s t).isNonVar
  | .groundMode, t => (applySubst s t).isGround
  | .outMode, _ => true
  | .anyMode, _ => true

/-- Readiness of an argument list against its declared mode vector. -/
def argsReady (s : Subst Con) : List ArgMode → List (Term Con) → Bool
  | [], [] => true
  | m :: ms, t :: ts => argReady s m t && argsReady s ms ts
  | _, _ => false

/-- Readiness of a goal under program mode declarations and current substitution `s`. -/
def goalReady (prog : Program Pred Con) (s : Subst Con) : Goal Pred Con → Bool
  | .atom a =>
      match prog.modeOf a.pred with
      | none => true
      | some ms => argsReady s ms a.args
  | .eq _ _ => true
  | .conj _ _ => true
  | .existsGoal _ => true
  | .forallGoal _ => true

/-- Select the leftmost ready goal from an agenda, suspending unready goals in place
for out-of-order sibling resumption. -/
def selectReady (prog : Program Pred Con) (s : Subst Con) :
    List (ScopedGoal Pred Con) → Option (ScopedGoal Pred Con × List (ScopedGoal Pred Con))
  | [] => none
  | sg :: rest =>
      if goalReady prog s sg.goal then some (sg, rest)
      else
        match selectReady prog s rest with
        | none => none
        | some (picked, rest') => some (picked, sg :: rest')

theorem selectReady_some_spec {prog : Program Pred Con} {s : Subst Con} :
    ∀ {ag : List (ScopedGoal Pred Con)} {picked : ScopedGoal Pred Con}
      {rest : List (ScopedGoal Pred Con)},
      selectReady prog s ag = some (picked, rest) →
      goalReady prog s picked.goal = true ∧ ∀ x, x ∈ ag ↔ x = picked ∨ x ∈ rest
  | [], _, _, h => by simp [selectReady] at h
  | sg :: tl, picked, rest, h => by
      simp only [selectReady] at h
      split at h
      · rename_i hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hr, fun x => List.mem_cons⟩
      · cases hrec : selectReady prog s tl with
        | none => rw [hrec] at h; cases h
        | some pr =>
            rcases pr with ⟨p, r'⟩
            rw [hrec] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hr, hmem⟩ := selectReady_some_spec hrec
            refine ⟨hr, fun x => ?_⟩
            simp only [List.mem_cons, hmem x]
            exact ⟨fun h0 => h0.elim (fun h1 => .inr (.inl h1)) (fun h1 => h1.elim .inl (fun h2 => .inr (.inr h2))),
                   fun h0 => h0.elim (fun h1 => .inr (.inl h1)) (fun h1 => h1.elim .inl (fun h2 => .inr (.inr h2)))⟩

theorem selectReady_none_all_suspended {prog : Program Pred Con} {s : Subst Con} :
    ∀ {ag : List (ScopedGoal Pred Con)},
      selectReady prog s ag = none → ∀ sg ∈ ag, goalReady prog s sg.goal = false
  | [], _, _, h => by cases h
  | sg :: tl, h, x, hx => by
      simp only [selectReady] at h
      split at h
      · cases h
      · rename_i hnr
        have hfalse : goalReady prog s sg.goal = false := Bool.eq_false_iff.mpr hnr
        cases hrec : selectReady prog s tl with
        | some _ => rw [hrec] at h; cases h
        | none =>
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact hfalse
            · exact selectReady_none_all_suspended hrec x hxt

/-- Honest 4-valued resolution verdict distinguishing definite proof, definite
refutation, honest moded floundering (non-empty all-suspended residual), and
fuel exhaustion. -/
inductive Verdict (Pred Con : Type) where
  | proved (s : Subst Con) (next : Nat)
  | refuted
  | floundered (s : Subst Con) (residual : List (ScopedGoal Pred Con))
  | unknown
  deriving DecidableEq, Repr

/-- Disjunctive combination of branch verdicts: `proved` absorbs, `refuted` is the
neutral identity, and `floundered` / `unknown` are never falsely downgraded to `refuted`. -/
def combineDisj : Verdict Pred Con → Verdict Pred Con → Verdict Pred Con
  | .proved s n, _ => .proved s n
  | _, .proved s n => .proved s n
  | .refuted, v2 => v2
  | .floundered s res, _ => .floundered s res
  | .unknown, .floundered s res => .floundered s res
  | .unknown, _ => .unknown

theorem combineDisj_proved_iff {v1 v2 : Verdict Pred Con} {s' : Subst Con} {n' : Nat} :
    combineDisj v1 v2 = .proved s' n' → v1 = .proved s' n' ∨ v2 = .proved s' n' := by
  cases v1 <;> cases v2 <;> intro h <;> simp only [combineDisj] at h <;>
    first | exact .inl h | exact .inr h | cases h

theorem combineDisj_refuted_iff {v1 v2 : Verdict Pred Con} :
    combineDisj v1 v2 = .refuted → v1 = .refuted ∧ v2 = .refuted := by
  cases v1 <;> cases v2 <;> simp [combineDisj]

theorem combineDisj_floundered_iff {v1 v2 : Verdict Pred Con} {sF : Subst Con}
    {resF : List (ScopedGoal Pred Con)} :
    combineDisj v1 v2 = .floundered sF resF →
      v1 = .floundered sF resF ∨ v2 = .floundered sF resF := by
  cases v1 <;> cases v2 <;> intro h <;> simp only [combineDisj] at h <;>
    first | exact .inl h | exact .inr h | cases h

/-- Pure syntactic invariants carried by the moded resolution state. -/
structure SolveInv (s : Subst Con) (next : Nat) (ag : List (ScopedGoal Pred Con)) : Prop where
  idem : Idempotent s
  sLt : s.AllIdsLt next
  agLt : AgendaAllIdsLt next ag

/-- Single valid moded resolution step firing only a ready goal selected by `selectReady`. -/
inductive SolveStep [DecidableEq Pred] [DecidableEq Con] (prog : Program Pred Con) :
    (Subst Con × Nat × Nat × List (ScopedGoal Pred Con)) →
    (Subst Con × Nat × Nat × List (ScopedGoal Pred Con)) → Prop where
  | eq {s s' : Subst Con} {next next' nextEig lvl : Nat} {t1 t2 : Term Con}
      {ag rest : List (ScopedGoal Pred Con)}
      (hsel : selectReady prog s ag = some (⟨lvl, .eq t1 t2⟩, rest))
      (hidem : Idempotent s) (hsLt : s.AllIdsLt next)
      (ht1 : t1.AllIdsLt next) (ht2 : t2.AllIdsLt next)
      (hu : unify t1 t2 s next hidem hsLt ht1 ht2 = some (s', next')) :
      SolveStep prog (s, next, nextEig, ag) (s', next', nextEig, rest)
  | conj {s : Subst Con} {next nextEig lvl : Nat} {g1 g2 : Goal Pred Con}
      {ag rest : List (ScopedGoal Pred Con)}
      (hsel : selectReady prog s ag = some (⟨lvl, .conj g1 g2⟩, rest)) :
      SolveStep prog (s, next, nextEig, ag) (s, next, nextEig, ⟨lvl, g1⟩ :: ⟨lvl, g2⟩ :: rest)
  | existsGoal {s : Subst Con} {next nextEig lvl : Nat} {body : Goal Pred Con}
      {ag rest : List (ScopedGoal Pred Con)}
      (hsel : selectReady prog s ag = some (⟨lvl, .existsGoal body⟩, rest)) :
      SolveStep prog (s, next, nextEig, ag)
        (s, next + 1, nextEig, ⟨lvl, openBVarGoal 0 (.lvar next lvl) body⟩ :: rest)
  | forallGoal {s : Subst Con} {next nextEig lvl : Nat} {body : Goal Pred Con}
      {ag rest : List (ScopedGoal Pred Con)}
      (hsel : selectReady prog s ag = some (⟨lvl, .forallGoal body⟩, rest)) :
      SolveStep prog (s, next, nextEig, ag)
        (s, next, nextEig + 1, ⟨lvl + 1, openBVarGoal 0 (.eigen nextEig (lvl + 1)) body⟩ :: rest)
  | clause {s s' : Subst Con} {next next' nextEig lvl : Nat} {a : Atom Pred Con}
      {ag rest : List (ScopedGoal Pred Con)} (c : Clause Pred Con)
      (hsel : selectReady prog s ag = some (⟨lvl, .atom a⟩, rest))
      (hc : c ∈ prog.clauses) (hpred : a.pred = c.head.pred)
      (hidem : Idempotent s) (hsLt : s.AllIdsLt (next + c.numVars))
      (haLt : ∀ t ∈ a.args, t.AllIdsLt (next + c.numVars))
      (hfhLt : ∀ t ∈ (freshenAtom next lvl c.head).args, t.AllIdsLt (next + c.numVars))
      (hu : unifyTermLists a.args (freshenAtom next lvl c.head).args s (next + c.numVars)
        hidem hsLt haLt hfhLt = some (s', next')) :
      SolveStep prog (s, next, nextEig, ag)
        (s', next', nextEig, c.body.map (fun g => ⟨lvl, freshenGoal next lvl g⟩) ++ rest)

/-- Reflexive-transitive closure of `SolveStep`. -/
inductive SolveReachable [DecidableEq Pred] [DecidableEq Con] (prog : Program Pred Con) :
    (Subst Con × Nat × Nat × List (ScopedGoal Pred Con)) →
    (Subst Con × Nat × Nat × List (ScopedGoal Pred Con)) → Prop where
  | refl (st) : SolveReachable prog st st
  | step {st1 st2 st3} : SolveStep prog st1 st2 → SolveReachable prog st2 st3 →
      SolveReachable prog st1 st3

/-- Try a list of candidate clauses against an atomic goal `a` at depth `lvl`,
freshening each clause's template variables and unifying its head via `unifyTermLists`. -/
def tryClauses [DecidableEq Pred] [DecidableEq Con]
    (lvl : Nat) (a : Atom Pred Con) (rest : List (ScopedGoal Pred Con))
    (s : Subst Con) (next : Nat)
    (hidem : Idempotent s) (hsLt : s.AllIdsLt next)
    (haLt : a.AllIdsLt next) (hrestLt : AgendaAllIdsLt next rest)
    (recSolve : ∀ (s1 : Subst Con) (next1 : Nat) (ag1 : List (ScopedGoal Pred Con)),
      SolveInv s1 next1 ag1 → Verdict Pred Con) :
    ∀ (cs : List (Clause Pred Con)), (∀ c ∈ cs, c.WellFormed) → Verdict Pred Con
  | [], _ => .refuted
  | c :: cs, hcs =>
      let hrestWF : ∀ c' ∈ cs, c'.WellFormed := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
      if _ : a.pred = c.head.pred then
        let hcWF := hcs c (List.mem_cons_self ..)
        let next0 := next + c.numVars
        let freshHead := freshenAtom next lvl c.head
        let freshBody := c.body.map (fun g => ⟨lvl, freshenGoal next lvl g⟩)
        let hsLt0 : s.AllIdsLt next0 := hsLt.mono (Nat.le_add_right next c.numVars)
        let haLt0 : ∀ t ∈ a.args, t.AllIdsLt next0 :=
          fun t ht => (haLt t ht).mono (Nat.le_add_right next c.numVars)
        let hfhLt0 : ∀ t ∈ freshHead.args, t.AllIdsLt next0 := fun t ht => by
          simp only [freshHead, freshenAtom, freshenTermList_eq_map] at ht
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          exact freshenTerm_allIdsLt u (hcWF.1 u hu)
        match hun : unifyTermLists a.args freshHead.args s next0 hidem hsLt0 haLt0 hfhLt0 with
        | none => tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hrestWF
        | some (s1, next1) =>
            let hsyn := unifyTermLists_syn hidem hsLt0 haLt0 hfhLt0 hun
            let hfbLt : AgendaAllIdsLt next1 (freshBody ++ rest) := fun sg hsg => by
              rcases List.mem_append.mp hsg with h1 | h2
              · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
                exact Goal.AllIdsLt.mono hsyn.1 _ (freshenGoal_allIdsLt g (hcWF.2.2 g hg).1)
              · exact Goal.AllIdsLt.mono (Nat.le_trans (Nat.le_add_right next c.numVars) hsyn.1) _
                  (hrestLt sg h2)
            let v1 := recSolve s1 next1 (freshBody ++ rest) ⟨hsyn.2.1, hsyn.2.2.1, hfbLt⟩
            match v1 with
            | .proved s' n' => .proved s' n'
            | _ => combineDisj v1 (tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hrestWF)
      else
        tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hrestWF

/-- Fuel-bounded honest 4-valued scoped moded resolution solver. -/
def solve [DecidableEq Pred] [DecidableEq Con]
    (prog : Program Pred Con) (hprog : prog.WellFormed) :
    Nat → (s : Subst Con) → (next : Nat) → Nat → (ag : List (ScopedGoal Pred Con)) →
      SolveInv s next ag → Verdict Pred Con
  | 0, s, next, _, [], _ => .proved s next
  | 0, _, _, _, _ :: _, _ => .unknown
  | _ + 1, s, next, _, [], _ => .proved s next
  | fuel + 1, s, next, nextEig, sg0 :: sgs0, inv =>
      match hsel : selectReady prog s (sg0 :: sgs0) with
      | none => .floundered s (sg0 :: sgs0)
      | some (⟨lvl, goal⟩, rest) =>
          let hmem := (selectReady_some_spec hsel).2
          let hgLt : goal.AllIdsLt next := inv.agLt ⟨lvl, goal⟩ ((hmem _).mpr (.inl rfl))
          let hrestLt : AgendaAllIdsLt next rest :=
            fun sg hsg => inv.agLt sg ((hmem sg).mpr (.inr hsg))
          match goal, hgLt with
          | .eq t1 t2, ⟨ht1, ht2⟩ =>
              match hun : unify t1 t2 s next inv.idem inv.sLt ht1 ht2 with
              | none => .refuted
              | some (s1, next1) =>
                  let hsyn := unify_syn inv.idem inv.sLt ht1 ht2 hun
                  let hrestLt1 : AgendaAllIdsLt next1 rest :=
                    fun sg hsg => Goal.AllIdsLt.mono hsyn.1 _ (hrestLt sg hsg)
                  solve prog hprog fuel s1 next1 nextEig rest ⟨hsyn.2.1, hsyn.2.2.1, hrestLt1⟩
          | .conj g1 g2, ⟨h1, h2⟩ =>
              let hagLt' : AgendaAllIdsLt next (⟨lvl, g1⟩ :: ⟨lvl, g2⟩ :: rest) := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact h1
                · rcases List.mem_cons.mp hsg' with rfl | hsg''
                  · exact h2
                  · exact hrestLt sg hsg''
              solve prog hprog fuel s next nextEig (⟨lvl, g1⟩ :: ⟨lvl, g2⟩ :: rest)
                ⟨inv.idem, inv.sLt, hagLt'⟩
          | .existsGoal body, hbLt =>
              let hargLt : (Term.lvar next lvl : Term Con).AllIdsLt (next + 1) := by
                intro id hid
                simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil,
                  List.mem_singleton] at hid
                subst hid; omega
              let hopenLt : (openBVarGoal 0 (.lvar next lvl) body).AllIdsLt (next + 1) :=
                openBVarGoal_allIdsLt hargLt 0 body (Goal.AllIdsLt.mono (Nat.le_succ next) body hbLt)
              let hagLt' : AgendaAllIdsLt (next + 1)
                  (⟨lvl, openBVarGoal 0 (.lvar next lvl) body⟩ :: rest) := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact hopenLt
                · exact Goal.AllIdsLt.mono (Nat.le_succ next) _ (hrestLt sg hsg')
              solve prog hprog fuel s (next + 1) nextEig
                (⟨lvl, openBVarGoal 0 (.lvar next lvl) body⟩ :: rest)
                ⟨inv.idem, inv.sLt.mono (Nat.le_succ next), hagLt'⟩
          | .forallGoal body, hbLt =>
              let hargLt : (Term.eigen nextEig (lvl + 1) : Term Con).AllIdsLt next :=
                fun _ h => by simp [Term.varIds, Term.lvars] at h
              let hopenLt : (openBVarGoal 0 (.eigen nextEig (lvl + 1)) body).AllIdsLt next :=
                openBVarGoal_allIdsLt hargLt 0 body hbLt
              let hagLt' : AgendaAllIdsLt next
                  (⟨lvl + 1, openBVarGoal 0 (.eigen nextEig (lvl + 1)) body⟩ :: rest) := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact hopenLt
                · exact hrestLt sg hsg'
              solve prog hprog fuel s next (nextEig + 1)
                (⟨lvl + 1, openBVarGoal 0 (.eigen nextEig (lvl + 1)) body⟩ :: rest)
                ⟨inv.idem, inv.sLt, hagLt'⟩
          | .atom a, haLt =>
              tryClauses lvl a rest s next inv.idem inv.sLt haLt hrestLt
                (fun s1 next1 ag1 inv1 => solve prog hprog fuel s1 next1 nextEig ag1 inv1)
                prog.clauses hprog

/-- Convenience entry point starting from the empty substitution `[]` with `next`
initial query variables. -/
def solveQuery [DecidableEq Pred] [DecidableEq Con]
    (prog : Program Pred Con) (hprog : prog.WellFormed)
    (fuel next : Nat) (ag : List (ScopedGoal Pred Con))
    (hagLt : AgendaAllIdsLt next ag) : Verdict Pred Con :=
  solve prog hprog fuel [] next 0 ag
    ⟨fun _ _ h => by simp [lookupSubst] at h,
     fun _ _ h => by simp [lookupSubst] at h, hagLt⟩

private theorem GroundDerives.eq_inv {prog : Program Pred Con} {lvl : Nat} {t1 t2 : Term Con}
    (h : GroundDerives prog lvl (.eq t1 t2)) : t1 = t2 := by
  cases h; rfl

private theorem tryClauses_spec [DecidableEq Pred] [DecidableEq Con]
    (prog : Program Pred Con)
    (lvl : Nat) (a : Atom Pred Con) (ag rest : List (ScopedGoal Pred Con))
    (s : Subst Con) (next nextEig : Nat) {lvls : Nat → Nat}
    (hsel : selectReady prog s ag = some (⟨lvl, .atom a⟩, rest))
    (hidem : Idempotent s) (hsLt : s.AllIdsLt next)
    (haLt : a.AllIdsLt next) (hrestLt : AgendaAllIdsLt next rest)
    (haWl : a.WellLeveled lvls) (hrestWl : AgendaWellLeveled lvls rest)
    (hrestResp : AgendaRespectsLevel rest)
    (hsv : ScopeValid lvls s)
    (recSolve : ∀ (s1 : Subst Con) (next1 : Nat) (ag1 : List (ScopedGoal Pred Con)),
      SolveInv s1 next1 ag1 → Verdict Pred Con)
    (hrecSpec : ∀ (s1 : Subst Con) (next1 : Nat) (ag1 : List (ScopedGoal Pred Con))
        (inv1 : SolveInv s1 next1 ag1) {lvls1 : Nat → Nat},
        AgendaWellLeveled lvls1 ag1 → AgendaRespectsLevel ag1 → ScopeValid lvls1 s1 →
        (∀ {s' next'}, recSolve s1 next1 ag1 inv1 = .proved s' next' →
          next1 ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s1 ∧
          ∃ lvls' : Nat → Nat, (∀ k < next1, lvls1 k = lvls' k) ∧ ScopeValid lvls' s' ∧
            ∀ ρ : Valuation Con, GroundValuation lvls' ρ → ModelsSubst ρ s' →
              AgendaSatisfied prog ρ ag1) ∧
        (recSolve s1 next1 ag1 inv1 = .refuted →
          ∀ ρ : Valuation Con, GroundValuation lvls1 ρ → ModelsSubst ρ s1 →
            ¬ AgendaSatisfied prog ρ ag1) ∧
        (∀ {sF resF}, recSolve s1 next1 ag1 inv1 = .floundered sF resF →
          ∃ nF eF,
            SolveReachable prog (s1, next1, nextEig, ag1) (sF, nF, eF, resF) ∧
            Idempotent sF ∧ ExtendsSubst sF s1 ∧ resF ≠ [] ∧
            ∀ sg ∈ resF, goalReady prog sF sg.goal = false)) :
    ∀ (cs : List (Clause Pred Con)) (hcs : ∀ c ∈ cs, c.WellFormed),
      (∀ c ∈ cs, c ∈ prog.clauses) →
      (∀ {s' next'}, tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hcs = .proved s' next' →
        next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s ∧
        ∃ lvls' : Nat → Nat, (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' ∧
          ∀ ρ : Valuation Con, GroundValuation lvls' ρ → ModelsSubst ρ s' →
            GroundDerives prog lvl (evalGoal ρ (.atom a)) ∧ AgendaSatisfied prog ρ rest) ∧
      (tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hcs = .refuted →
        ∀ (c : Clause Pred Con) (θ : Valuation Con),
          c ∈ cs →
          (∀ i, (θ i).lvars = [] ∧ (θ i).RespectsLevel lvl ∧ (θ i).ClosedAt 0) →
          ∀ ρ : Valuation Con, GroundValuation lvls ρ → ModelsSubst ρ s →
            evalAtom ρ a = evalAtom θ c.head →
            (∀ g ∈ c.body, GroundDerives prog lvl (evalGoal θ g)) →
            ¬ AgendaSatisfied prog ρ rest) ∧
      (∀ {sF resF}, tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hcs = .floundered sF resF →
        ∃ nF eF,
          SolveReachable prog (s, next, nextEig, ag) (sF, nF, eF, resF) ∧
          Idempotent sF ∧ ExtendsSubst sF s ∧ resF ≠ [] ∧
          ∀ sg ∈ resF, goalReady prog sF sg.goal = false) := by
  intro cs
  induction cs with
  | nil =>
      intro _ _
      exact ⟨(fun h => by cases h), (fun _ _ _ hc => by cases hc), (fun h => by cases h)⟩
  | cons c cs ih =>
      intro hcs hsub
      have hcWF := hcs c (List.mem_cons_self ..)
      have hcMem : c ∈ prog.clauses := hsub c (List.mem_cons_self ..)
      have hrestWF : ∀ c' ∈ cs, c'.WellFormed := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
      have hrestSub : ∀ c' ∈ cs, c' ∈ prog.clauses := fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc')
      obtain ⟨ihP, ihR, ihF⟩ := ih hrestWF hrestSub
      by_cases hpred : a.pred = c.head.pred
      · let next0 := next + c.numVars
        let freshHead := freshenAtom next lvl c.head
        let freshBody : List (ScopedGoal Pred Con) := c.body.map (fun g => ⟨lvl, freshenGoal next lvl g⟩)
        let lvls0 : Nat → Nat := fun k => if k < next then lvls k else lvl
        have hagree0 : ∀ k < next, lvls k = lvls0 k := fun k hk => by simp [lvls0, hk]
        have hlvls0Fresh : ∀ i < c.numVars, lvls0 (next + i) = lvl := fun i _ => by
          have hnot : ¬ (next + i < next) := by omega
          simp [lvls0, hnot]
        have hsLt0 : s.AllIdsLt next0 := hsLt.mono (Nat.le_add_right next c.numVars)
        have hsv0 : ScopeValid lvls0 s := hsv.congr_of_lt hagree0 hsLt
        have haLt0 : ∀ t ∈ a.args, t.AllIdsLt next0 :=
          fun t ht => (haLt t ht).mono (Nat.le_add_right next c.numVars)
        have haWl0 : ∀ t ∈ a.args, t.WellLeveled lvls0 :=
          fun t ht => (haWl t ht).congr_of_lt hagree0 (haLt t ht)
        have hfhLt0 : ∀ t ∈ freshHead.args, t.AllIdsLt next0 := fun t ht => by
          simp only [freshHead, freshenAtom, freshenTermList_eq_map] at ht
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          exact freshenTerm_allIdsLt u (hcWF.1 u hu)
        have hfhWl0 : ∀ t ∈ freshHead.args, t.WellLeveled lvls0 := fun t ht => by
          simp only [freshHead, freshenAtom, freshenTermList_eq_map] at ht
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          exact freshenTerm_wellLeveled hlvls0Fresh u (hcWF.1 u hu)
        have hfbWl0 : AgendaWellLeveled lvls0 freshBody := fun sg hsg => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hsg
          exact freshenGoal_wellLeveled hlvls0Fresh g (hcWF.2.2 g hg).1
        have hfbResp : AgendaRespectsLevel freshBody := fun sg hsg => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hsg
          exact freshenGoal_respectsLevel g (hcWF.2.2 g hg).2
        cases hun : unifyTermLists a.args freshHead.args s next0 hidem hsLt0 haLt0 hfhLt0 with
        | none =>
            have hstep : tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve (c :: cs) hcs =
                tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hrestWF := by
              simp only [tryClauses, hpred, ↓reduceDIte]
              split
              · rfl
              · rename_i hs; rw [hun] at hs; cases hs
            rw [hstep]
            refine ⟨ihP, fun href c' θ hc' hθ ρ hρ hρm heq hbody hrestSat => ?_, ihF⟩
            rcases List.mem_cons.mp hc' with rfl | hcs'
            · let ρ0 : Valuation Con := fun k => if k < next then ρ k else θ (k - next)
              have hρ0agree : ∀ k < next, ρ k = ρ0 k := fun k hk => by simp [ρ0, hk]
              have hρ0gv : GroundValuation lvls0 ρ0 := fun k => by
                by_cases hk : k < next
                · simp only [lvls0, ρ0, hk, ↓reduceIte]; exact hρ k
                · simp only [lvls0, ρ0, hk, ↓reduceIte]; exact hθ (k - next)
              have hρ0m : ModelsSubst ρ0 s := modelsSubst_of_agree_lt hsLt hρ0agree hρm
              have hargEq : evalValList ρ0 a.args = evalValList ρ0 freshHead.args := by
                have h1 : evalValList ρ0 a.args = evalValList ρ a.args := by
                  rw [evalValList_eq_map, evalValList_eq_map]
                  exact List.map_congr_left fun t ht =>
                    evalVal_congr_of_lt (fun k hk => (hρ0agree k hk).symm) (haLt t ht)
                have h2 : evalValList ρ0 freshHead.args = evalValList θ c'.head.args := by
                  simp only [freshHead, freshenAtom]
                  rw [evalValList_freshenTermList]
                  have hf : (fun i => ρ0 (next + i)) = θ := by
                    funext i
                    have hnot : ¬ (next + i < next) := by omega
                    simp [ρ0, hnot]
                  rw [hf]
                rw [h1, h2]
                exact congrArg Atom.args heq
              obtain ⟨_, _, _, _, hsome, _⟩ :=
                unifyTermLists_complete hidem hsLt0 haLt0 hfhLt0 haWl0 hfhWl0 hsv0 hρ0gv hρ0m hargEq
              rw [hun] at hsome; cases hsome
            · exact ihR href c' θ hcs' hθ ρ hρ hρm heq hbody hrestSat
        | some p1 =>
            rcases p1 with ⟨s1, next1⟩
            have hsyn := unifyTermLists_syn hidem hsLt0 haLt0 hfhLt0 hun
            have hfbLt : AgendaAllIdsLt next1 (freshBody ++ rest) := fun sg hsg => by
              rcases List.mem_append.mp hsg with h1 | h2
              · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
                exact Goal.AllIdsLt.mono hsyn.1 _ (freshenGoal_allIdsLt g (hcWF.2.2 g hg).1)
              · exact Goal.AllIdsLt.mono (Nat.le_trans (Nat.le_add_right next c.numVars) hsyn.1) _
                  (hrestLt sg h2)
            let inv1 : SolveInv s1 next1 (freshBody ++ rest) := ⟨hsyn.2.1, hsyn.2.2.1, hfbLt⟩
            let v1 := recSolve s1 next1 (freshBody ++ rest) inv1
            let v2 := tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hrestWF
            have hstep : tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve (c :: cs) hcs =
                combineDisj v1 v2 := by
              simp only [tryClauses, hpred, ↓reduceDIte]
              split
              · rename_i hn; rw [hun] at hn; cases hn
              · rename_i hs
                rw [hun] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                change (match v1 with | .proved s' n' => .proved s' n' | _ => combineDisj v1 v2) = combineDisj v1 v2
                cases v1 <;> rfl
            rw [hstep]
            obtain ⟨hle1, hidem1, hlt1, hext1, heqArgs1, ⟨lvls1, hagree1, hsv1⟩⟩ :=
              unifyTermLists_sound hidem hsLt0 haLt0 hfhLt0 haWl0 hfhWl0 hsv0 hun
            have hagWl1 : AgendaWellLeveled lvls1 (freshBody ++ rest) := fun sg hsg => by
              rcases List.mem_append.mp hsg with h1 | h2
              · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
                exact Goal.WellLeveled.congr_of_lt hagree1 _
                  (freshenGoal_allIdsLt g (hcWF.2.2 g hg).1) (hfbWl0 _ (List.mem_map_of_mem hg))
              · exact Goal.WellLeveled.congr_of_lt
                  (fun k hk => (hagree0 k hk).trans (hagree1 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))))
                  _ (hrestLt sg h2) (hrestWl sg h2)
            have hagResp1 : AgendaRespectsLevel (freshBody ++ rest) := fun sg hsg =>
              (List.mem_append.mp hsg).elim (hfbResp sg) (hrestResp sg)
            obtain ⟨hrecP, _, hrecF⟩ := hrecSpec s1 next1 (freshBody ++ rest) inv1 hagWl1 hagResp1 hsv1
            refine ⟨fun h => ?_, fun href c' θ hc' hθ ρ hρ hρm heq hbody hrestSat => ?_, fun h => ?_⟩
            · rcases combineDisj_proved_iff h with hv1 | hv2
              · obtain ⟨hle2, hidem2, hlt2, hext2, ⟨lvls2, hagree2, hsv2, hsat2⟩⟩ := hrecP hv1
                have hleAll : next ≤ _ :=
                  Nat.le_trans (Nat.le_add_right next c.numVars) (Nat.le_trans hle1 hle2)
                have hagreeAll : ∀ k < next, lvls k = lvls2 k := fun k hk =>
                  (hagree0 k hk).trans
                    ((hagree1 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))).trans
                      (hagree2 k (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) hle1)))
                refine ⟨hleAll, hidem2, hlt2, extendsSubst_trans hext2 hext1,
                  ⟨lvls2, hagreeAll, hsv2, fun ρ hρgv hρms => ?_⟩⟩
                have hsat := hsat2 ρ hρgv hρms
                have hrestOut : AgendaSatisfied prog ρ rest :=
                  fun sg hsg => hsat sg (List.mem_append_right _ hsg)
                refine ⟨?_, hrestOut⟩
                let θ : Valuation Con := fun i =>
                  if i < c.numVars then ρ (next + i) else .lam (.bvar 0)
                have hθgv : ∀ i, (θ i).lvars = [] ∧ (θ i).RespectsLevel lvl ∧ (θ i).ClosedAt 0 := by
                  intro i
                  by_cases hi : i < c.numVars
                  · simp only [θ, hi, ↓reduceIte]
                    have hlti : next + i < next1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi next) hle1
                    have hlvlEq : lvls2 (next + i) = lvl := by
                      rw [← hagree2 (next + i) hlti, ← hagree1 (next + i) (Nat.add_lt_add_left hi next)]
                      exact hlvls0Fresh i hi
                    have hri := hρgv (next + i)
                    rw [hlvlEq] at hri
                    exact hri
                  · simp only [θ, hi, ↓reduceIte]
                    exact ⟨rfl, ⟨fun _ h => by simp [Term.eigenLevels] at h,
                                 fun _ h => by simp [Term.lvars] at h⟩, Nat.zero_lt_one⟩
                have hθAgree : ∀ i < c.numVars, θ i = ρ (next + i) := fun i hi => by simp [θ, hi]
                have hheadEq : evalAtom ρ a = evalAtom θ c.head := by
                  have hms1 : ModelsSubst ρ s1 := modelsSubst_of_extends hext2 hρms
                  have hargsEq : evalValList ρ a.args = evalValList ρ freshHead.args := by
                    rw [← evalValList_applySubstList_of_models hms1 a.args,
                        ← evalValList_applySubstList_of_models hms1 freshHead.args, heqArgs1]
                  have hfhEval : evalValList ρ freshHead.args = evalValList θ c.head.args := by
                    simp only [freshHead, freshenAtom]
                    rw [evalValList_freshenTermList, evalValList_eq_map, evalValList_eq_map]
                    exact List.map_congr_left fun t ht =>
                      evalVal_congr_of_lt (fun i hi => (hθAgree i hi).symm) (hcWF.1 t ht)
                  simp only [evalAtom, hpred, hargsEq, hfhEval]
                refine GroundDerives.clause c θ hcMem hθgv hheadEq fun g hg => ?_
                have hgf : GroundDerives prog lvl (evalGoal ρ (freshenGoal next lvl g)) :=
                  hsat ⟨lvl, freshenGoal next lvl g⟩ (List.mem_append_left _ (List.mem_map_of_mem hg))
                rw [evalGoal_freshenGoal] at hgf
                rwa [evalGoal_congr_of_lt (fun i hi => (hθAgree i hi).symm) g (hcWF.2.2 g hg).1] at hgf
              · exact ihP hv2
            · obtain ⟨hv1ref, hv2ref⟩ := combineDisj_refuted_iff href
              rcases List.mem_cons.mp hc' with rfl | hcs'
              · let ρ0 : Valuation Con := fun k => if k < next then ρ k else θ (k - next)
                have hρ0agree : ∀ k < next, ρ k = ρ0 k := fun k hk => by simp [ρ0, hk]
                have hρ0gv : GroundValuation lvls0 ρ0 := fun k => by
                  by_cases hk : k < next
                  · simp only [lvls0, ρ0, hk, ↓reduceIte]; exact hρ k
                  · simp only [lvls0, ρ0, hk, ↓reduceIte]; exact hθ (k - next)
                have hρ0m : ModelsSubst ρ0 s := modelsSubst_of_agree_lt hsLt hρ0agree hρm
                have hargEq : evalValList ρ0 a.args = evalValList ρ0 freshHead.args := by
                  have h1 : evalValList ρ0 a.args = evalValList ρ a.args := by
                    rw [evalValList_eq_map, evalValList_eq_map]
                    exact List.map_congr_left fun t ht =>
                      evalVal_congr_of_lt (fun k hk => (hρ0agree k hk).symm) (haLt t ht)
                  have h2 : evalValList ρ0 freshHead.args = evalValList θ c'.head.args := by
                    simp only [freshHead, freshenAtom]
                    rw [evalValList_freshenTermList]
                    have hf : (fun i => ρ0 (next + i)) = θ := by
                      funext i
                      have hnot : ¬ (next + i < next) := by omega
                      simp [ρ0, hnot]
                    rw [hf]
                  rw [h1, h2]; exact congrArg Atom.args heq
                obtain ⟨s1', next1', lvls1', ρ1', hsome, hlagree1', hsv1', hρ1'gv, hρ1'm, hρ1'agree⟩ :=
                  unifyTermLists_complete hidem hsLt0 haLt0 hfhLt0 haWl0 hfhWl0 hsv0 hρ0gv hρ0m hargEq
                rw [hun] at hsome
                simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                obtain ⟨rfl, rfl⟩ := hsome
                have hagWl1' : AgendaWellLeveled lvls1' (freshBody ++ rest) := fun sg hsg => by
                  rcases List.mem_append.mp hsg with h1 | h2
                  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
                    exact Goal.WellLeveled.congr_of_lt hlagree1' _
                      (freshenGoal_allIdsLt g (hcWF.2.2 g hg).1) (hfbWl0 _ (List.mem_map_of_mem hg))
                  · exact Goal.WellLeveled.congr_of_lt
                      (fun k hk => (hagree0 k hk).trans (hlagree1' k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))))
                      _ (hrestLt sg h2) (hrestWl sg h2)
                obtain ⟨_, hrecR', _⟩ := hrecSpec s1 next1 (freshBody ++ rest) inv1 hagWl1' hagResp1 hsv1'
                apply hrecR' hv1ref ρ1' hρ1'gv hρ1'm
                intro sg hsg
                rcases List.mem_append.mp hsg with h1 | h2
                · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
                  rw [← evalGoal_congr_of_lt hρ1'agree _ (freshenGoal_allIdsLt g (hcWF.2.2 g hg).1)]
                  rw [evalGoal_freshenGoal]
                  have hf : (fun i => ρ0 (next + i)) = θ := by
                    funext i
                    have hnot : ¬ (next + i < next) := by omega
                    simp [ρ0, hnot]
                  rw [hf]
                  exact hbody g hg
                · rw [← evalGoal_congr_of_lt
                    (fun k hk => (hρ0agree k hk).trans (hρ1'agree k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))))
                    _ (hrestLt sg h2)]
                  exact hrestSat sg h2
              · exact ihR hv2ref c' θ hcs' hθ ρ hρ hρm heq hbody hrestSat
            · rcases combineDisj_floundered_iff h with hv1 | hv2
              · obtain ⟨nF, eF, hreach, hidemF, hextF, hneF, hsuspF⟩ := hrecF hv1
                exact ⟨nF, eF,
                  SolveReachable.step
                    (SolveStep.clause c hsel hcMem hpred hidem hsLt0 haLt0 hfhLt0 hun) hreach,
                  hidemF, extendsSubst_trans hextF hext1, hneF, hsuspF⟩
              · exact ihF hv2
      · have hstep : tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve (c :: cs) hcs =
            tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hrestWF := by
          simp [tryClauses, hpred]
        rw [hstep]
        refine ⟨ihP, fun href c' θ hc' hθ ρ hρ hρm heq hbody hrestSat => ?_, ihF⟩
        rcases List.mem_cons.mp hc' with rfl | hcs'
        · exact absurd (congrArg Atom.pred heq) hpred
        · exact ihR href c' θ hcs' hθ ρ hρ hρm heq hbody hrestSat

/-- Joint soundness theorem for honest 4-valued scoped moded resolution (`solve`):
1. `proved s' next'`: every scope-valid ground valuation modeling `s'` satisfies the agenda.
2. `refuted`: no scope-valid ground valuation modeling `s` satisfies the agenda.
3. `floundered sF resF`: `(sF, resF)` is reachable via ready steps, non-empty, and all-suspended. -/
theorem solve_spec [DecidableEq Pred] [DecidableEq Con]
    (prog : Program Pred Con) (hprog : prog.WellFormed) :
    ∀ (fuel : Nat) (s : Subst Con) (next nextEig : Nat) (ag : List (ScopedGoal Pred Con))
      (inv : SolveInv s next ag) {lvls : Nat → Nat},
      AgendaWellLeveled lvls ag → AgendaRespectsLevel ag → ScopeValid lvls s →
      (∀ {s' next'}, solve prog hprog fuel s next nextEig ag inv = .proved s' next' →
        next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s ∧
        ∃ lvls' : Nat → Nat, (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' ∧
          ∀ ρ : Valuation Con, GroundValuation lvls' ρ → ModelsSubst ρ s' →
            AgendaSatisfied prog ρ ag) ∧
      (solve prog hprog fuel s next nextEig ag inv = .refuted →
        ∀ ρ : Valuation Con, GroundValuation lvls ρ → ModelsSubst ρ s →
          ¬ AgendaSatisfied prog ρ ag) ∧
      (∀ {sF resF}, solve prog hprog fuel s next nextEig ag inv = .floundered sF resF →
        ∃ nF eF,
          SolveReachable prog (s, next, nextEig, ag) (sF, nF, eF, resF) ∧
          Idempotent sF ∧ ExtendsSubst sF s ∧ resF ≠ [] ∧
          ∀ sg ∈ resF, goalReady prog sF sg.goal = false)
  | 0, s, next, _, [], inv, lvls, _, _, hsv => by
      simp only [solve]
      refine ⟨fun h => ?_, (fun h => by cases h), (fun h => by cases h)⟩
      simp only [Verdict.proved.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, inv.idem, inv.sLt, applySubst_idempotent inv.idem,
        ⟨lvls, fun _ _ => rfl, hsv, fun _ _ _ _ hsg => by cases hsg⟩⟩
  | 0, _, _, _, _ :: _, _, _, _, _, _ => by
      simp only [solve]
      exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | fuel + 1, s, next, _, [], inv, lvls, _, _, hsv => by
      simp only [solve]
      refine ⟨fun h => ?_, (fun h => by cases h), (fun h => by cases h)⟩
      simp only [Verdict.proved.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, inv.idem, inv.sLt, applySubst_idempotent inv.idem,
        ⟨lvls, fun _ _ => rfl, hsv, fun _ _ _ _ hsg => by cases hsg⟩⟩
  | fuel + 1, s, next, nextEig, sg0 :: sgs0, inv, lvls, hagWl, hagResp, hsv => by
      cases hsel : selectReady prog s (sg0 :: sgs0) with
      | none =>
          have hstep : solve prog hprog (fuel + 1) s next nextEig (sg0 :: sgs0) inv =
              .floundered s (sg0 :: sgs0) := by
            simp only [solve]
            split
            · rfl
            · rename_i hs; rw [hsel] at hs; cases hs
          rw [hstep]
          refine ⟨(fun h => by cases h), (fun h => by cases h), fun h => ?_⟩
          simp only [Verdict.floundered.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨next, nextEig, SolveReachable.refl _, inv.idem, applySubst_idempotent inv.idem,
            List.cons_ne_nil _ _, selectReady_none_all_suspended hsel⟩
      | some pr =>
          rcases pr with ⟨⟨lvl, goal⟩, rest⟩
          have hmem := (selectReady_some_spec hsel).2
          have hgLt : goal.AllIdsLt next := inv.agLt ⟨lvl, goal⟩ ((hmem _).mpr (.inl rfl))
          have hrestLt : AgendaAllIdsLt next rest := fun sg hsg => inv.agLt sg ((hmem sg).mpr (.inr hsg))
          have hgWl : goal.WellLeveled lvls := hagWl ⟨lvl, goal⟩ ((hmem _).mpr (.inl rfl))
          have hrestWl : AgendaWellLeveled lvls rest := fun sg hsg => hagWl sg ((hmem sg).mpr (.inr hsg))
          have hgResp : goal.RespectsLevel lvl := hagResp ⟨lvl, goal⟩ ((hmem _).mpr (.inl rfl))
          have hrestResp : AgendaRespectsLevel rest := fun sg hsg => hagResp sg ((hmem sg).mpr (.inr hsg))
          have hsatIff : ∀ ρ, AgendaSatisfied prog ρ (sg0 :: sgs0) ↔
              GroundDerives prog lvl (evalGoal ρ goal) ∧ AgendaSatisfied prog ρ rest := fun ρ =>
            ⟨fun h => ⟨h ⟨lvl, goal⟩ ((hmem _).mpr (.inl rfl)),
                       fun sg hsg => h sg ((hmem sg).mpr (.inr hsg))⟩,
             fun ⟨hg, hr⟩ sg hsg => by
               rcases (hmem sg).mp hsg with rfl | h2
               · exact hg
               · exact hr sg h2⟩
          cases goal with
          | eq t1 t2 =>
              cases hun : unify t1 t2 s next inv.idem inv.sLt hgLt.1 hgLt.2 with
              | none =>
                  have hstep : solve prog hprog (fuel + 1) s next nextEig (sg0 :: sgs0) inv = .refuted := by
                    simp only [solve]
                    split
                    · rename_i hn; rw [hsel] at hn; cases hn
                    · rename_i hs; rw [hsel] at hs
                      simp only [Option.some.injEq, Prod.mk.injEq, ScopedGoal.mk.injEq] at hs
                      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
                      dsimp only
                      split
                      · rfl
                      · rename_i hs'; rw [hun] at hs'; cases hs'
                  rw [hstep]
                  refine ⟨(fun h => by cases h), fun _ ρ hρ hρm hsat => ?_, (fun h => by cases h)⟩
                  have hgd := ((hsatIff ρ).mp hsat).1
                  have heqρ := GroundDerives.eq_inv hgd
                  exact no_ground_scopeValid_unifier_of_unify_none inv.idem inv.sLt
                    hgLt.1 hgLt.2 hgWl.1 hgWl.2 hsv hun ρ hρ hρm heqρ
              | some p1 =>
                  rcases p1 with ⟨s1, next1⟩
                  have hsyn := unify_syn inv.idem inv.sLt hgLt.1 hgLt.2 hun
                  let hrestLt1 : AgendaAllIdsLt next1 rest :=
                    fun sg hsg => Goal.AllIdsLt.mono hsyn.1 _ (hrestLt sg hsg)
                  let inv1 : SolveInv s1 next1 rest := ⟨hsyn.2.1, hsyn.2.2.1, hrestLt1⟩
                  have hstep : solve prog hprog (fuel + 1) s next nextEig (sg0 :: sgs0) inv =
                      solve prog hprog fuel s1 next1 nextEig rest inv1 := by
                    simp only [solve]
                    split
                    · rename_i hn; rw [hsel] at hn; cases hn
                    · rename_i hs; rw [hsel] at hs
                      simp only [Option.some.injEq, Prod.mk.injEq, ScopedGoal.mk.injEq] at hs
                      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
                      dsimp only
                      split
                      · rename_i hn; rw [hun] at hn; cases hn
                      · rename_i hs'; rw [hun] at hs'
                        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
                        obtain ⟨rfl, rfl⟩ := hs'; rfl
                  rw [hstep]
                  obtain ⟨hle1, hidem1, hlt1, hext1, heq1, ⟨lvls1, hagree1, hsv1⟩⟩ :=
                    unify_sound inv.idem inv.sLt hgLt.1 hgLt.2 hgWl.1 hgWl.2 hsv hun
                  have hrestWl1 : AgendaWellLeveled lvls1 rest :=
                    fun sg hsg => Goal.WellLeveled.congr_of_lt hagree1 _ (hrestLt sg hsg) (hrestWl sg hsg)
                  obtain ⟨ihP, _, ihF⟩ := solve_spec prog hprog fuel s1 next1 nextEig rest inv1 hrestWl1 hrestResp hsv1
                  refine ⟨fun h => ?_, fun href ρ hρ hρm hsat => ?_, fun h => ?_⟩
                  · obtain ⟨hle2, hidem2, hlt2, hext2, ⟨lvls2, hagree2, hsv2, hsat2⟩⟩ := ihP h
                    refine ⟨Nat.le_trans hle1 hle2, hidem2, hlt2, extendsSubst_trans hext2 hext1,
                      ⟨lvls2, fun k hk => (hagree1 k hk).trans (hagree2 k (Nat.lt_of_lt_of_le hk hle1)), hsv2,
                       fun ρ hρgv hρms => (hsatIff ρ).mpr ⟨?_, hsat2 ρ hρgv hρms⟩⟩⟩
                    have hms1 : ModelsSubst ρ s1 := modelsSubst_of_extends hext2 hρms
                    have heqρ : evalVal ρ t1 = evalVal ρ t2 := by
                      rw [← evalVal_applySubst_of_models hms1 t1, ← evalVal_applySubst_of_models hms1 t2, heq1]
                    simp only [evalGoal, heqρ]
                    exact .eq
                  · obtain ⟨heqg, hrestSat⟩ := (hsatIff ρ).mp hsat
                    have heqρ := GroundDerives.eq_inv heqg
                    obtain ⟨s1', next1', lvls1', ρ1', hsome, hlagree1', hsv1', hρ1'gv, hρ1'm, hρ1'agree⟩ :=
                      unify_complete inv.idem inv.sLt hgLt.1 hgLt.2 hgWl.1 hgWl.2 hsv hρ hρm heqρ
                    rw [hun] at hsome
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                    obtain ⟨rfl, rfl⟩ := hsome
                    have hrestWl1' : AgendaWellLeveled lvls1' rest :=
                      fun sg hsg => Goal.WellLeveled.congr_of_lt hlagree1' _ (hrestLt sg hsg) (hrestWl sg hsg)
                    obtain ⟨_, ihR', _⟩ :=
                      solve_spec prog hprog fuel s1 next1 nextEig rest inv1 hrestWl1' hrestResp hsv1'
                    apply ihR' href ρ1' hρ1'gv hρ1'm
                    intro sg hsg
                    rw [← evalGoal_congr_of_lt hρ1'agree _ (hrestLt sg hsg)]
                    exact hrestSat sg hsg
                  · obtain ⟨nF, eF, hreach, hidemF, hextF, hneF, hsuspF⟩ := ihF h
                    exact ⟨nF, eF,
                      SolveReachable.step (SolveStep.eq hsel inv.idem inv.sLt hgLt.1 hgLt.2 hun) hreach,
                      hidemF, extendsSubst_trans hextF hext1, hneF, hsuspF⟩
          | conj g1 g2 =>
              let ag' := ⟨lvl, g1⟩ :: ⟨lvl, g2⟩ :: rest
              let hagLt' : AgendaAllIdsLt next ag' := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact hgLt.1
                · rcases List.mem_cons.mp hsg' with rfl | hsg''
                  · exact hgLt.2
                  · exact hrestLt sg hsg''
              let inv' : SolveInv s next ag' := ⟨inv.idem, inv.sLt, hagLt'⟩
              have hstep : solve prog hprog (fuel + 1) s next nextEig (sg0 :: sgs0) inv =
                  solve prog hprog fuel s next nextEig ag' inv' := by
                simp only [solve]
                split
                · rename_i hn; rw [hsel] at hn; cases hn
                · rename_i hs; rw [hsel] at hs
                  simp only [Option.some.injEq, Prod.mk.injEq, ScopedGoal.mk.injEq] at hs
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs; rfl
              rw [hstep]
              have hagWl' : AgendaWellLeveled lvls ag' := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact hgWl.1
                · rcases List.mem_cons.mp hsg' with rfl | hsg''
                  · exact hgWl.2
                  · exact hrestWl sg hsg''
              have hagResp' : AgendaRespectsLevel ag' := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact hgResp.1
                · rcases List.mem_cons.mp hsg' with rfl | hsg''
                  · exact hgResp.2
                  · exact hrestResp sg hsg''
              obtain ⟨ihP, ihR, ihF⟩ := solve_spec prog hprog fuel s next nextEig ag' inv' hagWl' hagResp' hsv
              refine ⟨fun h => ?_, fun href ρ hρ hρm hsat => ?_, fun h => ?_⟩
              · obtain ⟨hle, hidem', hlt', hext', ⟨lvls', hagree', hsv', hsat'⟩⟩ := ihP h
                refine ⟨hle, hidem', hlt', hext', ⟨lvls', hagree', hsv', fun ρ hρgv hρms => ?_⟩⟩
                have hs := hsat' ρ hρgv hρms
                refine (hsatIff ρ).mpr ⟨.conj (hs ⟨lvl, g1⟩ (List.mem_cons_self ..))
                  (hs ⟨lvl, g2⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
                  fun sg hsg => hs sg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsg))⟩
              · obtain ⟨hgd, hrestSat⟩ := (hsatIff ρ).mp hsat
                cases hgd with
                | conj hd1 hd2 =>
                    apply ihR href ρ hρ hρm
                    intro sg hsg
                    rcases List.mem_cons.mp hsg with rfl | hsg'
                    · exact hd1
                    · rcases List.mem_cons.mp hsg' with rfl | hsg''
                      · exact hd2
                      · exact hrestSat sg hsg''
              · obtain ⟨nF, eF, hreach, hidemF, hextF, hneF, hsuspF⟩ := ihF h
                exact ⟨nF, eF, SolveReachable.step (SolveStep.conj hsel) hreach,
                  hidemF, hextF, hneF, hsuspF⟩
          | existsGoal body =>
              let ag' := ⟨lvl, openBVarGoal 0 (.lvar next lvl) body⟩ :: rest
              have hargLt : (Term.lvar next lvl : Term Con).AllIdsLt (next + 1) := by
                intro id hid
                simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil,
                  List.mem_singleton] at hid
                subst hid; omega
              let hagLt' : AgendaAllIdsLt (next + 1) ag' := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact openBVarGoal_allIdsLt hargLt 0 body (Goal.AllIdsLt.mono (Nat.le_succ next) body hgLt)
                · exact Goal.AllIdsLt.mono (Nat.le_succ next) _ (hrestLt sg hsg')
              let inv' : SolveInv s (next + 1) ag' := ⟨inv.idem, inv.sLt.mono (Nat.le_succ next), hagLt'⟩
              have hstep : solve prog hprog (fuel + 1) s next nextEig (sg0 :: sgs0) inv =
                  solve prog hprog fuel s (next + 1) nextEig ag' inv' := by
                simp only [solve]
                split
                · rename_i hn; rw [hsel] at hn; cases hn
                · rename_i hs; rw [hsel] at hs
                  simp only [Option.some.injEq, Prod.mk.injEq, ScopedGoal.mk.injEq] at hs
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs; rfl
              rw [hstep]
              let lvls1 : Nat → Nat := updateLvl lvls next lvl
              have hagree1 : ∀ k < next, lvls k = lvls1 k := fun k hk =>
                (updateLvl_of_ne lvls (Nat.ne_of_lt hk)).symm
              have hsv1 : ScopeValid lvls1 s := hsv.congr_of_lt hagree1 inv.sLt
              have hargWl : (Term.lvar next lvl : Term Con).WellLeveled lvls1 := fun p hp => by
                simp only [Term.lvars, List.mem_singleton] at hp; subst hp
                exact (updateLvl_self lvls next lvl).symm
              have hargResp : (Term.lvar next lvl : Term Con).RespectsLevel lvl :=
                ⟨fun _ h => by simp [Term.eigenLevels] at h,
                 fun p hp => by simp only [Term.lvars, List.mem_singleton] at hp; subst hp; exact Nat.le_refl _⟩
              have hagWl' : AgendaWellLeveled lvls1 ag' := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact openBVarGoal_wellLeveled hargWl 0 body
                    (Goal.WellLeveled.congr_of_lt hagree1 body hgLt hgWl)
                · exact Goal.WellLeveled.congr_of_lt hagree1 _ (hrestLt sg hsg') (hrestWl sg hsg')
              have hagResp' : AgendaRespectsLevel ag' := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact openBVarGoal_respectsLevel hargResp 0 body hgResp
                · exact hrestResp sg hsg'
              obtain ⟨ihP, ihR, ihF⟩ :=
                solve_spec prog hprog fuel s (next + 1) nextEig ag' inv' hagWl' hagResp' hsv1
              refine ⟨fun h => ?_, fun href ρ hρ hρm hsat => ?_, fun h => ?_⟩
              · obtain ⟨hle, hidem', hlt', hext', ⟨lvls', hagree', hsv', hsat'⟩⟩ := ihP h
                refine ⟨Nat.le_trans (Nat.le_succ next) hle, hidem', hlt', hext',
                  ⟨lvls', fun k hk => (hagree1 k hk).trans (hagree' k (Nat.lt_succ_of_lt hk)), hsv',
                   fun ρ hρgv hρms => ?_⟩⟩
                have hs := hsat' ρ hρgv hρms
                refine (hsatIff ρ).mpr ⟨?_, fun sg hsg => hs sg (List.mem_cons_of_mem _ hsg)⟩
                have hbodyD := hs ⟨lvl, openBVarGoal 0 (.lvar next lvl) body⟩ (List.mem_cons_self ..)
                rw [evalGoal_openBVarGoal (fun id => (hρgv id).2.2)] at hbodyD
                have hlvlN : lvls' next = lvl := by
                  rw [← hagree' next (Nat.lt_succ_self next)]
                  exact updateLvl_self lvls next lvl
                have hρn := hρgv next
                rw [hlvlN] at hρn
                exact GroundDerives.existsGoal (ρ next) hρn.1 hρn.2.1 hρn.2.2 hbodyD
              · obtain ⟨hgd, hrestSat⟩ := (hsatIff ρ).mp hsat
                cases hgd with
                | existsGoal w hwG hwR hwC hbodyD =>
                    let ρ1 : Valuation Con := fun k => if k == next then w else ρ k
                    have hρ1agree : ∀ k < next, ρ k = ρ1 k := fun k hk => by
                      simp only [ρ1, beq_false_of_ne (Nat.ne_of_lt hk), Bool.false_eq_true, ↓reduceIte]
                    have hρ1gv : GroundValuation lvls1 ρ1 := fun k => by
                      by_cases hk : k = next
                      · subst hk; simp only [ρ1, lvls1, beq_self_eq_true, ↓reduceIte, updateLvl_self]
                        exact ⟨hwG, hwR, hwC⟩
                      · simp only [ρ1, lvls1, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte,
                          updateLvl_of_ne lvls hk]
                        exact hρ k
                    have hρ1m : ModelsSubst ρ1 s := modelsSubst_of_agree_lt inv.sLt hρ1agree hρm
                    apply ihR href ρ1 hρ1gv hρ1m
                    intro sg hsg
                    rcases List.mem_cons.mp hsg with rfl | hsg'
                    · rw [evalGoal_openBVarGoal (fun id => (hρ1gv id).2.2)]
                      have h1 : evalVal ρ1 (.lvar next lvl) = w := by simp [evalVal, ρ1]
                      rw [h1, ← evalGoal_congr_of_lt hρ1agree body hgLt]
                      exact hbodyD
                    · rw [← evalGoal_congr_of_lt hρ1agree _ (hrestLt sg hsg')]
                      exact hrestSat sg hsg'
              · obtain ⟨nF, eF, hreach, hidemF, hextF, hneF, hsuspF⟩ := ihF h
                exact ⟨nF, eF, SolveReachable.step (SolveStep.existsGoal hsel) hreach,
                  hidemF, hextF, hneF, hsuspF⟩
          | forallGoal body =>
              let e := (Term.eigen nextEig (lvl + 1) : Term Con)
              let ag' := ⟨lvl + 1, openBVarGoal 0 e body⟩ :: rest
              have hargLt : e.AllIdsLt next := fun _ h => by simp [e, Term.varIds, Term.lvars] at h
              let hagLt' : AgendaAllIdsLt next ag' := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact openBVarGoal_allIdsLt hargLt 0 body hgLt
                · exact hrestLt sg hsg'
              let inv' : SolveInv s next ag' := ⟨inv.idem, inv.sLt, hagLt'⟩
              have hstep : solve prog hprog (fuel + 1) s next nextEig (sg0 :: sgs0) inv =
                  solve prog hprog fuel s next (nextEig + 1) ag' inv' := by
                simp only [solve]
                split
                · rename_i hn; rw [hsel] at hn; cases hn
                · rename_i hs; rw [hsel] at hs
                  simp only [Option.some.injEq, Prod.mk.injEq, ScopedGoal.mk.injEq] at hs
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs; rfl
              rw [hstep]
              have hargWl : e.WellLeveled lvls := fun _ h => by simp [e, Term.lvars] at h
              have hargResp : e.RespectsLevel (lvl + 1) :=
                ⟨fun el hel => by simp only [e, Term.eigenLevels, List.mem_singleton] at hel; subst hel; exact Nat.le_refl _,
                 fun _ h => by simp [e, Term.lvars] at h⟩
              have hagWl' : AgendaWellLeveled lvls ag' := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact openBVarGoal_wellLeveled hargWl 0 body hgWl
                · exact hrestWl sg hsg'
              have hagResp' : AgendaRespectsLevel ag' := fun sg hsg => by
                rcases List.mem_cons.mp hsg with rfl | hsg'
                · exact openBVarGoal_respectsLevel hargResp 0 body
                    (Goal.RespectsLevel.mono (Nat.le_succ lvl) body hgResp)
                · exact hrestResp sg hsg'
              obtain ⟨ihP, ihR, ihF⟩ :=
                solve_spec prog hprog fuel s next (nextEig + 1) ag' inv' hagWl' hagResp' hsv
              refine ⟨fun h => ?_, fun href ρ hρ hρm hsat => ?_, fun h => ?_⟩
              · obtain ⟨hle, hidem', hlt', hext', ⟨lvls', hagree', hsv', hsat'⟩⟩ := ihP h
                refine ⟨hle, hidem', hlt', hext', ⟨lvls', hagree', hsv', fun ρ hρgv hρms => ?_⟩⟩
                have hs := hsat' ρ hρgv hρms
                refine (hsatIff ρ).mpr ⟨?_, fun sg hsg => hs sg (List.mem_cons_of_mem _ hsg)⟩
                have hbodyD := hs ⟨lvl + 1, openBVarGoal 0 e body⟩ (List.mem_cons_self ..)
                rw [evalGoal_openBVarGoal (fun id => (hρgv id).2.2)] at hbodyD
                refine GroundDerives.forallGoal fun eid' => ?_
                have hrepResp : (Term.eigen eid' (lvl + 1) : Term Con).RespectsLevel (lvl + 1) :=
                  ⟨fun el hel => by simp only [Term.eigenLevels, List.mem_singleton] at hel; subst hel; exact Nat.le_refl _,
                   fun _ h => by simp [Term.lvars] at h⟩
                have hsub := GroundDerives.substEigen hprog (eid := nextEig) (elvl := lvl + 1)
                  (rep := .eigen eid' (lvl + 1)) rfl hrepResp trivial (Nat.le_refl _) hbodyD
                rw [substEigenGoal_openBVarGoal (rep := .eigen eid' (lvl + 1)) trivial] at hsub
                have heSub : ModedLogic.substEigen nextEig (lvl + 1) (.eigen eid' (lvl + 1))
                    (evalVal ρ e) = .eigen eid' (lvl + 1) := by
                  simp [e, evalVal, ModedLogic.substEigen]
                have hbodyWl' : body.WellLeveled lvls' := Goal.WellLeveled.congr_of_lt hagree' body hgLt hgWl
                have hevalResp : (evalGoal ρ body).RespectsLevel lvl :=
                  evalGoal_respectsLevel hρgv body hbodyWl' hgResp
                rw [heSub, substEigenGoal_eq_self_of_respectsLevel (Nat.lt_succ_self lvl) _ hevalResp] at hsub
                exact hsub
              · obtain ⟨hgd, hrestSat⟩ := (hsatIff ρ).mp hsat
                cases hgd with
                | forallGoal hall =>
                    apply ihR href ρ hρ hρm
                    intro sg hsg
                    rcases List.mem_cons.mp hsg with rfl | hsg'
                    · rw [evalGoal_openBVarGoal (fun id => (hρ id).2.2)]
                      exact hall nextEig
                    · exact hrestSat sg hsg'
              · obtain ⟨nF, eF, hreach, hidemF, hextF, hneF, hsuspF⟩ := ihF h
                exact ⟨nF, eF, SolveReachable.step (SolveStep.forallGoal hsel) hreach,
                  hidemF, hextF, hneF, hsuspF⟩
          | atom a =>
              have hstep : solve prog hprog (fuel + 1) s next nextEig (sg0 :: sgs0) inv =
                  tryClauses lvl a rest s next inv.idem inv.sLt hgLt hrestLt
                    (fun s1 next1 ag1 inv1 => solve prog hprog fuel s1 next1 nextEig ag1 inv1)
                    prog.clauses hprog := by
                simp only [solve]
                split
                · rename_i hn; rw [hsel] at hn; cases hn
                · rename_i hs; rw [hsel] at hs
                  simp only [Option.some.injEq, Prod.mk.injEq, ScopedGoal.mk.injEq] at hs
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs; rfl
              rw [hstep]
              obtain ⟨htP, htR, htF⟩ := tryClauses_spec prog lvl a (sg0 :: sgs0) rest
                s next nextEig hsel inv.idem inv.sLt hgLt hrestLt hgWl hrestWl hrestResp hsv
                (fun s1 next1 ag1 inv1 => solve prog hprog fuel s1 next1 nextEig ag1 inv1)
                (fun s1 next1 ag1 inv1 {lvls1} hwl1 hresp1 hsv1 =>
                  solve_spec prog hprog fuel s1 next1 nextEig ag1 inv1 hwl1 hresp1 hsv1)
                prog.clauses hprog (fun _ hc => hc)
              refine ⟨fun h => ?_, fun href ρ hρ hρm hsat => ?_, htF⟩
              · obtain ⟨hle, hidem', hlt', hext', ⟨lvls', hagree', hsv', hsat'⟩⟩ := htP h
                exact ⟨hle, hidem', hlt', hext',
                  ⟨lvls', hagree', hsv', fun ρ hρgv hρms => (hsatIff ρ).mpr (hsat' ρ hρgv hρms)⟩⟩
              · obtain ⟨hgd, hrestSat⟩ := (hsatIff ρ).mp hsat
                cases hgd with
                | clause c θ hc hθ heq hbody =>
                    exact htR href c θ hc hθ ρ hρ hρm heq hbody hrestSat

/-- **Soundness of `proved`**: every scope-valid locally-closed ground valuation
modeling the returned substitution `s'` satisfies every goal in the agenda. -/
theorem solve_proved_sound [DecidableEq Pred] [DecidableEq Con]
    {prog : Program Pred Con} (hprog : prog.WellFormed)
    {fuel next nextEig : Nat} {s s' : Subst Con} {next' : Nat}
    {ag : List (ScopedGoal Pred Con)} {inv : SolveInv s next ag} {lvls : Nat → Nat}
    (hagWl : AgendaWellLeveled lvls ag) (hagResp : AgendaRespectsLevel ag)
    (hsv : ScopeValid lvls s)
    (hproved : solve prog hprog fuel s next nextEig ag inv = .proved s' next') :
    next ≤ next' ∧ Idempotent s' ∧ s'.AllIdsLt next' ∧ ExtendsSubst s' s ∧
    ∃ lvls' : Nat → Nat, (∀ k < next, lvls k = lvls' k) ∧ ScopeValid lvls' s' ∧
      ∀ ρ : Valuation Con, GroundValuation lvls' ρ → ModelsSubst ρ s' →
        AgendaSatisfied prog ρ ag :=
  (solve_spec prog hprog fuel s next nextEig ag inv hagWl hagResp hsv).1 hproved

/-- **Soundness of `refuted`**: no scope-valid locally-closed ground valuation
modeling `s` satisfies the agenda. -/
theorem solve_refuted_sound [DecidableEq Pred] [DecidableEq Con]
    {prog : Program Pred Con} (hprog : prog.WellFormed)
    {fuel next nextEig : Nat} {s : Subst Con}
    {ag : List (ScopedGoal Pred Con)} {inv : SolveInv s next ag} {lvls : Nat → Nat}
    (hagWl : AgendaWellLeveled lvls ag) (hagResp : AgendaRespectsLevel ag)
    (hsv : ScopeValid lvls s)
    (hrefuted : solve prog hprog fuel s next nextEig ag inv = .refuted) :
    ∀ ρ : Valuation Con, GroundValuation lvls ρ → ModelsSubst ρ s →
      ¬ AgendaSatisfied prog ρ ag :=
  (solve_spec prog hprog fuel s next nextEig ag inv hagWl hagResp hsv).2.1 hrefuted

/-- **Soundness of `floundered`**: `(sF, resF)` is reachable via ready moded
resolution steps from `(s, next, nextEig, ag)`, `sF` is an idempotent extension
of `s`, `resF` is non-empty, and every remaining goal in `resF` is suspended. -/
theorem solve_floundered_sound [DecidableEq Pred] [DecidableEq Con]
    {prog : Program Pred Con} (hprog : prog.WellFormed)
    {fuel next nextEig : Nat} {s sF : Subst Con}
    {ag resF : List (ScopedGoal Pred Con)} {inv : SolveInv s next ag} {lvls : Nat → Nat}
    (hagWl : AgendaWellLeveled lvls ag) (hagResp : AgendaRespectsLevel ag)
    (hsv : ScopeValid lvls s)
    (hflound : solve prog hprog fuel s next nextEig ag inv = .floundered sF resF) :
    ∃ nF eF,
      SolveReachable prog (s, next, nextEig, ag) (sF, nF, eF, resF) ∧
      Idempotent sF ∧ ExtendsSubst sF s ∧ resF ≠ [] ∧
      ∀ sg ∈ resF, goalReady prog sF sg.goal = false :=
  (solve_spec prog hprog fuel s next nextEig ag inv hagWl hagResp hsv).2.2 hflound

/-! ## Guarded resolution dispatch (`resolveGuarded`) -/

/-- A guarded dispatch arm: either a query-guarded arm or an `otherwise` fallback. -/
inductive GuardedArm (Pred Con Tag : Type) where
  | guarded (tag : Tag) (next : Nat) (goals : List (ScopedGoal Pred Con))
      (hLt : AgendaAllIdsLt next goals)
  | otherwise (tag : Tag)

/-- Outcome of guarded resolution dispatch: only definite `refuted` advances past
a guarded arm to a later arm or `otherwise`; `floundered` and `unknown` remain pending. -/
inductive DispatchVerdict (Pred Con Tag : Type) where
  | dispatched (tag : Tag) (s : Subst Con) (next : Nat)
  | pendingFloundered (tag : Tag) (s : Subst Con) (residual : List (ScopedGoal Pred Con))
  | pendingUnknown (tag : Tag)
  | exhausted
  deriving DecidableEq, Repr

/-- Evaluate guarded arms in declaration order using honest 4-valued `solveQuery`. -/
def resolveGuarded [DecidableEq Pred] [DecidableEq Con] {Tag : Type}
    (prog : Program Pred Con) (hprog : prog.WellFormed) (fuel : Nat) :
    List (GuardedArm Pred Con Tag) → DispatchVerdict Pred Con Tag
  | [] => .exhausted
  | .otherwise tag :: _ => .dispatched tag [] 0
  | .guarded tag next goals hLt :: rest =>
      match solveQuery prog hprog fuel next goals hLt with
      | .proved s' next' => .dispatched tag s' next'
      | .refuted => resolveGuarded prog hprog fuel rest
      | .floundered sF resF => .pendingFloundered tag sF resF
      | .unknown => .pendingUnknown tag

/-- A guarded arm that flounders never falls through to `otherwise` or later arms. -/
theorem resolveGuarded_floundered_no_premature_otherwise [DecidableEq Pred] [DecidableEq Con]
    {Tag : Type}
    {prog : Program Pred Con} (hprog : prog.WellFormed) {fuel next : Nat}
    {tag : Tag} {goals : List (ScopedGoal Pred Con)} {hLt : AgendaAllIdsLt next goals}
    {rest : List (GuardedArm Pred Con Tag)} {sF : Subst Con} {resF : List (ScopedGoal Pred Con)}
    (hf : solveQuery prog hprog fuel next goals hLt = .floundered sF resF) :
    resolveGuarded prog hprog fuel (.guarded tag next goals hLt :: rest) =
      .pendingFloundered tag sF resF := by
  simp [resolveGuarded, hf]

/-- A guarded arm that exhausts fuel never falls through to `otherwise` or later arms. -/
theorem resolveGuarded_unknown_no_premature_otherwise [DecidableEq Pred] [DecidableEq Con]
    {Tag : Type}
    {prog : Program Pred Con} (hprog : prog.WellFormed) {fuel next : Nat}
    {tag : Tag} {goals : List (ScopedGoal Pred Con)} {hLt : AgendaAllIdsLt next goals}
    {rest : List (GuardedArm Pred Con Tag)}
    (hu : solveQuery prog hprog fuel next goals hLt = .unknown) :
    resolveGuarded prog hprog fuel (.guarded tag next goals hLt :: rest) =
      .pendingUnknown tag := by
  simp [resolveGuarded, hu]

/-- An `otherwise` fallback fires after a guarded arm only when the guarded arm was
definitely refuted (so no scope-valid ground valuation satisfies the guarded query). -/
theorem resolveGuarded_otherwise_requires_refutation [DecidableEq Pred] [DecidableEq Con]
    {Tag : Type}
    {prog : Program Pred Con} (hprog : prog.WellFormed) {fuel next : Nat}
    {tag fallback : Tag} {goals : List (ScopedGoal Pred Con)}
    {hLt : AgendaAllIdsLt next goals} {lvls : Nat → Nat}
    (hWl : AgendaWellLeveled lvls goals) (hResp : AgendaRespectsLevel goals)
    (hdis : resolveGuarded prog hprog fuel
      [.guarded tag next goals hLt, .otherwise fallback] = .dispatched fallback [] 0)
    (hne : tag ≠ fallback) :
    ∀ ρ : Valuation Con, GroundValuation lvls ρ → ¬ AgendaSatisfied prog ρ goals := by
  simp only [resolveGuarded] at hdis
  cases hv : solveQuery prog hprog fuel next goals hLt with
  | proved s' n' =>
      rw [hv] at hdis
      simp only [DispatchVerdict.dispatched.injEq] at hdis
      exact absurd hdis.1 hne
  | floundered _ _ => rw [hv] at hdis; cases hdis
  | unknown => rw [hv] at hdis; cases hdis
  | refuted =>
      intro ρ hρ
      exact solve_refuted_sound hprog hWl hResp (fun _ _ h => by simp [lookupSubst] at h) hv
        ρ hρ (fun _ _ h => by simp [lookupSubst] at h)

/-! ## Kernel-reducible reflection mirror (`unifyWorklistExec`, `solveQueryExec`, `resolveGuardedExec`)

Because `unifyWorklist` is fuel-free via `WellFounded.fix`, Lean's kernel does
not reduce it directly under `rfl`/`decide`. The structurally recursive mirrors
below carry zero `Prop` arguments, reduce directly in the kernel under `rfl`,
and are proved identically equal to the fuel-free definitions whenever the step
budget suffices (`unifyWorklistExec_eq_unifyWorklist`, `solveQueryExec_eq_solveQuery`,
`resolveGuardedExec_eq_resolveGuarded`). -/

/-- Step-bounded kernel-reducible mirror of `unifyWorklist`. Returns `some res`
when unification completes within `k` steps, `none` if `k` is exhausted. -/
def unifyWorklistExec [DecidableEq Con] :
    Nat → EqList Con → Subst Con → Nat → Option (Option (Subst Con × Nat))
  | 0, _, _, _ => none
  | _ + 1, [], s, next => some (some (s, next))
  | k + 1, (u1, u2) :: rest, s, next =>
      match u1, u2 with
      | .lvar i1 l1, .lvar i2 l2 =>
          if i1 == i2 then unifyWorklistExec k rest s next
          else match bindVar i1 l1 (.lvar i2 l2) s next with
            | none => some none
            | some (s', next') => unifyWorklistExec k (applySubstEqs s' rest) s' next'
      | .lvar id lvl, t =>
          match bindVar id lvl t s next with
          | none => some none
          | some (s', next') => unifyWorklistExec k (applySubstEqs s' rest) s' next'
      | t, .lvar id lvl =>
          match bindVar id lvl t s next with
          | none => some none
          | some (s', next') => unifyWorklistExec k (applySubstEqs s' rest) s' next'
      | .eigen i1 l1, .eigen i2 l2 =>
          if i1 == i2 && l1 == l2 then unifyWorklistExec k rest s next else some none
      | .bvar i1, .bvar i2 =>
          if i1 == i2 then unifyWorklistExec k rest s next else some none
      | .lam b1, .lam b2 =>
          unifyWorklistExec k ((b1, b2) :: rest) s next
      | .apply c1 a1, .apply c2 a2 =>
          if c1 = c2 then
            match zipEqs a1 a2 with
            | none => some none
            | some sub => unifyWorklistExec k (sub ++ rest) s next
          else some none
      | _, _ => some none

theorem unifyWorklistExec_eq_unifyWorklist [DecidableEq Con] :
    ∀ (k : Nat) (eqs : EqList Con) (s : Subst Con) (next : Nat)
      (inv : UnifyInv eqs s next) (res : Option (Subst Con × Nat)),
      unifyWorklistExec k eqs s next = some res →
      unifyWorklist eqs s next inv = res
  | 0, _, _, _, _, _, h => by simp [unifyWorklistExec] at h
  | _ + 1, [], s, next, inv, res, h => by
      simp only [unifyWorklistExec, Option.some.injEq] at h
      subst h
      rw [unifyWorklist.eq_def]
  | k + 1, (u1, u2) :: rest, s, next, inv, res, h => by
      conv => lhs; rw [unifyWorklist.eq_def]
      dsimp only
      simp only [unifyWorklistExec] at h
      cases u1 with
      | lvar i1 l1 =>
          cases u2 with
          | lvar i2 l2 =>
              dsimp only at h ⊢
              by_cases heq : (i1 == i2) = true
              · simp only [heq, ↓reduceIte] at h ⊢
                exact unifyWorklistExec_eq_unifyWorklist k rest s next _ res h
              · have hne : (i1 == i2) = false := Bool.eq_false_iff.mpr heq
                simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
                split
                · rename_i hn; rw [hn] at h; simp only [Option.some.injEq] at h; exact h
                · rename_i s' next' hs; rw [hs] at h
                  exact unifyWorklistExec_eq_unifyWorklist k (applySubstEqs s' rest) s' next' _ res h
          | eigen _ _ | bvar _ | apply _ _ | lam _ =>
              dsimp only at h ⊢
              split
              · rename_i hn; rw [hn] at h; simp only [Option.some.injEq] at h; exact h
              · rename_i s' next' hs; rw [hs] at h
                exact unifyWorklistExec_eq_unifyWorklist k (applySubstEqs s' rest) s' next' _ res h
      | eigen i1 l1 =>
          cases u2 with
          | lvar _ _ =>
              dsimp only at h ⊢
              split
              · rename_i hn; rw [hn] at h; simp only [Option.some.injEq] at h; exact h
              · rename_i s' next' hs; rw [hs] at h
                exact unifyWorklistExec_eq_unifyWorklist k (applySubstEqs s' rest) s' next' _ res h
          | eigen i2 l2 =>
              dsimp only at h ⊢
              by_cases heq : ((i1 == i2) && (l1 == l2)) = true
              · simp only [heq, ↓reduceIte] at h ⊢
                exact unifyWorklistExec_eq_unifyWorklist k rest s next _ res h
              · have hne : ((i1 == i2) && (l1 == l2)) = false := Bool.eq_false_iff.mpr heq
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
                exact h
          | bvar _ | apply _ _ | lam _ =>
              dsimp only at h ⊢
              simp only [Option.some.injEq] at h; exact h
      | bvar i1 =>
          cases u2 with
          | lvar _ _ =>
              dsimp only at h ⊢
              split
              · rename_i hn; rw [hn] at h; simp only [Option.some.injEq] at h; exact h
              · rename_i s' next' hs; rw [hs] at h
                exact unifyWorklistExec_eq_unifyWorklist k (applySubstEqs s' rest) s' next' _ res h
          | bvar i2 =>
              dsimp only at h ⊢
              by_cases heq : (i1 == i2) = true
              · simp only [heq, ↓reduceIte] at h ⊢
                exact unifyWorklistExec_eq_unifyWorklist k rest s next _ res h
              · have hne : (i1 == i2) = false := Bool.eq_false_iff.mpr heq
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
                exact h
          | eigen _ _ | apply _ _ | lam _ =>
              dsimp only at h ⊢
              simp only [Option.some.injEq] at h; exact h
      | lam b1 =>
          cases u2 with
          | lvar _ _ =>
              dsimp only at h ⊢
              split
              · rename_i hn; rw [hn] at h; simp only [Option.some.injEq] at h; exact h
              · rename_i s' next' hs; rw [hs] at h
                exact unifyWorklistExec_eq_unifyWorklist k (applySubstEqs s' rest) s' next' _ res h
          | lam b2 =>
              dsimp only at h ⊢
              exact unifyWorklistExec_eq_unifyWorklist k ((b1, b2) :: rest) s next _ res h
          | eigen _ _ | bvar _ | apply _ _ =>
              dsimp only at h ⊢
              simp only [Option.some.injEq] at h; exact h
      | apply c1 a1 =>
          cases u2 with
          | lvar _ _ =>
              dsimp only at h ⊢
              split
              · rename_i hn; rw [hn] at h; simp only [Option.some.injEq] at h; exact h
              · rename_i s' next' hs; rw [hs] at h
                exact unifyWorklistExec_eq_unifyWorklist k (applySubstEqs s' rest) s' next' _ res h
          | apply c2 a2 =>
              dsimp only at h ⊢
              by_cases hc : c1 = c2
              · simp only [hc, ↓reduceIte] at h ⊢
                split
                · rename_i hn; rw [hn] at h; simp only [Option.some.injEq] at h; exact h
                · rename_i sub hs; rw [hs] at h
                  exact unifyWorklistExec_eq_unifyWorklist k (sub ++ rest) s next _ res h
              · simp only [hc, ↓reduceIte, Option.some.injEq] at h ⊢
                exact h
          | eigen _ _ | bvar _ | lam _ =>
              dsimp only at h ⊢
              simp only [Option.some.injEq] at h; exact h

def unifyExec [DecidableEq Con] (k : Nat) (t1 t2 : Term Con) (s : Subst Con) (next : Nat) :
    Option (Option (Subst Con × Nat)) :=
  unifyWorklistExec k [(applySubst s t1, applySubst s t2)] s next

theorem unifyExec_eq_unify [DecidableEq Con] {k next : Nat} {t1 t2 : Term Con} {s : Subst Con}
    {hidem : Idempotent s} {hlt : s.AllIdsLt next}
    {ht1 : t1.AllIdsLt next} {ht2 : t2.AllIdsLt next}
    {res : Option (Subst Con × Nat)}
    (h : unifyExec k t1 t2 s next = some res) :
    unify t1 t2 s next hidem hlt ht1 ht2 = res :=
  unifyWorklistExec_eq_unifyWorklist k _ s next _ res h

def unifyTermListsExec [DecidableEq Con] (k : Nat) (ts1 ts2 : List (Term Con))
    (s : Subst Con) (next : Nat) : Option (Option (Subst Con × Nat)) :=
  match zipEqs (applySubstList s ts1) (applySubstList s ts2) with
  | none => some none
  | some eqs => unifyWorklistExec k eqs s next

theorem unifyTermListsExec_eq_unifyTermLists [DecidableEq Con] {k next : Nat}
    {ts1 ts2 : List (Term Con)} {s : Subst Con}
    {hidem : Idempotent s} {hlt : s.AllIdsLt next}
    {ht1 : ∀ t ∈ ts1, t.AllIdsLt next} {ht2 : ∀ t ∈ ts2, t.AllIdsLt next}
    {res : Option (Subst Con × Nat)}
    (h : unifyTermListsExec k ts1 ts2 s next = some res) :
    unifyTermLists ts1 ts2 s next hidem hlt ht1 ht2 = res := by
  unfold unifyTermListsExec at h
  unfold unifyTermLists
  split
  · rename_i hn; rw [hn] at h; simp only [Option.some.injEq] at h; exact h
  · rename_i eqs hs; rw [hs] at h
    exact unifyWorklistExec_eq_unifyWorklist k eqs s next _ res h

def tryClausesExec [DecidableEq Pred] [DecidableEq Con]
    (unifySteps lvl : Nat) (a : Atom Pred Con) (rest : List (ScopedGoal Pred Con))
    (s : Subst Con) (next : Nat)
    (recExec : Subst Con → Nat → List (ScopedGoal Pred Con) → Option (Verdict Pred Con)) :
    List (Clause Pred Con) → Option (Verdict Pred Con)
  | [] => some .refuted
  | c :: cs =>
      if a.pred = c.head.pred then
        let next0 := next + c.numVars
        let freshHead := freshenAtom next lvl c.head
        let freshBody : List (ScopedGoal Pred Con) :=
          c.body.map (fun g => ⟨lvl, freshenGoal next lvl g⟩)
        match unifyTermListsExec unifySteps a.args freshHead.args s next0 with
        | none => none
        | some none => tryClausesExec unifySteps lvl a rest s next recExec cs
        | some (some (s1, next1)) =>
            match recExec s1 next1 (freshBody ++ rest) with
            | none => none
            | some (.proved s' n') => some (.proved s' n')
            | some v1 =>
                match tryClausesExec unifySteps lvl a rest s next recExec cs with
                | none => none
                | some v2 => some (combineDisj v1 v2)
      else
        tryClausesExec unifySteps lvl a rest s next recExec cs

theorem tryClausesExec_eq_tryClauses [DecidableEq Pred] [DecidableEq Con]
    (unifySteps lvl : Nat) (a : Atom Pred Con) (rest : List (ScopedGoal Pred Con))
    (s : Subst Con) (next : Nat)
    (hidem : Idempotent s) (hsLt : s.AllIdsLt next)
    (haLt : a.AllIdsLt next) (hrestLt : AgendaAllIdsLt next rest)
    (recExec : Subst Con → Nat → List (ScopedGoal Pred Con) → Option (Verdict Pred Con))
    (recSolve : ∀ (s1 : Subst Con) (next1 : Nat) (ag1 : List (ScopedGoal Pred Con)),
      SolveInv s1 next1 ag1 → Verdict Pred Con)
    (hrec : ∀ s1 next1 ag1 inv1 v, recExec s1 next1 ag1 = some v → recSolve s1 next1 ag1 inv1 = v) :
    ∀ (cs : List (Clause Pred Con)) (hcs : ∀ c ∈ cs, c.WellFormed) (v : Verdict Pred Con),
      tryClausesExec unifySteps lvl a rest s next recExec cs = some v →
      tryClauses lvl a rest s next hidem hsLt haLt hrestLt recSolve cs hcs = v
  | [], _, v, h => by
      simp only [tryClausesExec, Option.some.injEq] at h; subst h; rfl
  | c :: cs, hcs, v, h => by
      have hrestWF : ∀ c' ∈ cs, c'.WellFormed := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
      simp only [tryClausesExec] at h
      simp only [tryClauses]
      by_cases hpred : a.pred = c.head.pred
      · simp only [hpred, ↓reduceIte, ↓reduceDIte] at h ⊢
        cases hun : unifyTermListsExec unifySteps a.args (freshenAtom next lvl c.head).args s
            (next + c.numVars) with
        | none => rw [hun] at h; cases h
        | some opt =>
            rw [hun] at h
            have hreal := unifyTermListsExec_eq_unifyTermLists (hidem := hidem)
              (hlt := hsLt.mono (Nat.le_add_right next c.numVars))
              (ht1 := fun t ht => (haLt t ht).mono (Nat.le_add_right next c.numVars))
              (ht2 := fun t ht => by
                simp only [freshenAtom, freshenTermList_eq_map] at ht
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
                exact freshenTerm_allIdsLt u ((hcs c (List.mem_cons_self ..)).1 u hu))
              hun
            cases opt with
            | none =>
                dsimp only at h
                split
                · exact tryClausesExec_eq_tryClauses unifySteps lvl a rest s next hidem hsLt haLt
                    hrestLt recExec recSolve hrec cs hrestWF v h
                · rename_i hs; rw [hreal] at hs; cases hs
            | some p1 =>
                rcases p1 with ⟨s1, next1⟩
                dsimp only at h
                split
                · rename_i hn; rw [hreal] at hn; cases hn
                · rename_i s1' next1' hs
                  rw [hreal] at hs
                  simp only [Option.some.injEq, Prod.mk.injEq] at hs
                  obtain ⟨rfl, rfl⟩ := hs
                  cases hrv : recExec s1 next1
                      (List.map (fun g => { lvl := lvl, goal := freshenGoal next lvl g }) c.body ++ rest) with
                  | none => rw [hrv] at h; cases h
                  | some v1 =>
                      rw [hrv] at h
                      have hv1eq : ∀ inv1, recSolve s1 next1
                          (List.map (fun g => { lvl := lvl, goal := freshenGoal next lvl g }) c.body ++ rest)
                          inv1 = v1 := fun inv1 => hrec s1 next1 _ inv1 v1 hrv
                      rw [hv1eq _]
                      cases v1 with
                      | proved s' n' =>
                          simp only [Option.some.injEq] at h; exact h
                      | refuted | floundered _ _ | unknown =>
                          dsimp only at h ⊢
                          cases hrestv : tryClausesExec unifySteps lvl a rest s next recExec cs with
                          | none => rw [hrestv] at h; cases h
                          | some v2 =>
                              rw [hrestv] at h
                              simp only [Option.some.injEq] at h; subst h
                              rw [tryClausesExec_eq_tryClauses unifySteps lvl a rest s next hidem
                                hsLt haLt hrestLt recExec recSolve hrec cs hrestWF v2 hrestv]
      · simp only [hpred, ↓reduceIte, ↓reduceDIte] at h ⊢
        exact tryClausesExec_eq_tryClauses unifySteps lvl a rest s next hidem hsLt haLt hrestLt
          recExec recSolve hrec cs hrestWF v h

/-- Kernel-reducible mirror of `solve` with explicit unification step budget `unifySteps`. -/
def solveExec [DecidableEq Pred] [DecidableEq Con]
    (prog : Program Pred Con) (unifySteps : Nat) :
    Nat → Subst Con → Nat → Nat → List (ScopedGoal Pred Con) → Option (Verdict Pred Con)
  | 0, s, next, _, [] => some (.proved s next)
  | 0, _, _, _, _ :: _ => some .unknown
  | _ + 1, s, next, _, [] => some (.proved s next)
  | fuel + 1, s, next, nextEig, sg0 :: sgs0 =>
      match selectReady prog s (sg0 :: sgs0) with
      | none => some (.floundered s (sg0 :: sgs0))
      | some (⟨lvl, goal⟩, rest) =>
          match goal with
          | .eq t1 t2 =>
              match unifyExec unifySteps t1 t2 s next with
              | none => none
              | some none => some .refuted
              | some (some (s1, next1)) => solveExec prog unifySteps fuel s1 next1 nextEig rest
          | .conj g1 g2 =>
              solveExec prog unifySteps fuel s next nextEig (⟨lvl, g1⟩ :: ⟨lvl, g2⟩ :: rest)
          | .existsGoal body =>
              solveExec prog unifySteps fuel s (next + 1) nextEig
                (⟨lvl, openBVarGoal 0 (.lvar next lvl) body⟩ :: rest)
          | .forallGoal body =>
              solveExec prog unifySteps fuel s next (nextEig + 1)
                (⟨lvl + 1, openBVarGoal 0 (.eigen nextEig (lvl + 1)) body⟩ :: rest)
          | .atom a =>
              tryClausesExec unifySteps lvl a rest s next
                (fun s1 next1 ag1 => solveExec prog unifySteps fuel s1 next1 nextEig ag1)
                prog.clauses

theorem solveExec_eq_solve [DecidableEq Pred] [DecidableEq Con]
    (prog : Program Pred Con) (hprog : prog.WellFormed) (unifySteps : Nat) :
    ∀ (fuel : Nat) (s : Subst Con) (next nextEig : Nat) (ag : List (ScopedGoal Pred Con))
      (inv : SolveInv s next ag) (v : Verdict Pred Con),
      solveExec prog unifySteps fuel s next nextEig ag = some v →
      solve prog hprog fuel s next nextEig ag inv = v
  | 0, _, _, _, [], _, _, h => by simp only [solveExec, solve, Option.some.injEq] at h ⊢; exact h
  | 0, _, _, _, _ :: _, _, _, h => by simp only [solveExec, solve, Option.some.injEq] at h ⊢; exact h
  | _ + 1, _, _, _, [], _, _, h => by simp only [solveExec, solve, Option.some.injEq] at h ⊢; exact h
  | fuel + 1, s, next, nextEig, sg0 :: sgs0, inv, v, h => by
      simp only [solveExec] at h
      simp only [solve]
      split
      · rename_i hn; rw [hn] at h; simp only [Option.some.injEq] at h; exact h
      · rename_i lvl goal rest hsel
        rw [hsel] at h
        cases goal with
        | eq t1 t2 =>
            dsimp only at h ⊢
            cases hun : unifyExec unifySteps t1 t2 s next with
            | none => rw [hun] at h; cases h
            | some opt =>
                rw [hun] at h
                have hreal := unifyExec_eq_unify (hidem := inv.idem) (hlt := inv.sLt)
                  (ht1 := (inv.agLt ⟨lvl, .eq t1 t2⟩
                    (((selectReady_some_spec hsel).2 _).mpr (.inl rfl))).1)
                  (ht2 := (inv.agLt ⟨lvl, .eq t1 t2⟩
                    (((selectReady_some_spec hsel).2 _).mpr (.inl rfl))).2)
                  hun
                cases opt with
                | none =>
                    simp only [Option.some.injEq] at h; subst h
                    split
                    · rfl
                    · rename_i hs'; rw [hreal] at hs'; cases hs'
                | some p1 =>
                    rcases p1 with ⟨s1, next1⟩
                    split
                    · rename_i hn; rw [hreal] at hn; cases hn
                    · rename_i hs'
                      rw [hreal] at hs'
                      simp only [Option.some.injEq, Prod.mk.injEq] at hs'
                      obtain ⟨rfl, rfl⟩ := hs'
                      exact solveExec_eq_solve prog hprog unifySteps fuel s1 next1 nextEig rest _ v h
        | conj g1 g2 =>
            dsimp only at h ⊢
            exact solveExec_eq_solve prog hprog unifySteps fuel s next nextEig _ _ v h
        | existsGoal body =>
            dsimp only at h ⊢
            exact solveExec_eq_solve prog hprog unifySteps fuel s (next + 1) nextEig _ _ v h
        | forallGoal body =>
            dsimp only at h ⊢
            exact solveExec_eq_solve prog hprog unifySteps fuel s next (nextEig + 1) _ _ v h
        | atom a =>
            dsimp only at h ⊢
            exact tryClausesExec_eq_tryClauses unifySteps lvl a rest s next
              inv.idem inv.sLt _ _ _ _
              (fun s1 next1 ag1 inv1 v' h' =>
                solveExec_eq_solve prog hprog unifySteps fuel s1 next1 nextEig ag1 inv1 v' h')
              prog.clauses hprog v h

def solveQueryExec [DecidableEq Pred] [DecidableEq Con]
    (prog : Program Pred Con) (unifySteps fuel next : Nat)
    (ag : List (ScopedGoal Pred Con)) : Option (Verdict Pred Con) :=
  solveExec prog unifySteps fuel [] next 0 ag

theorem solveQueryExec_eq_solveQuery [DecidableEq Pred] [DecidableEq Con]
    {prog : Program Pred Con} {hprog : prog.WellFormed}
    {unifySteps fuel next : Nat} {ag : List (ScopedGoal Pred Con)}
    {hagLt : AgendaAllIdsLt next ag} {v : Verdict Pred Con}
    (h : solveQueryExec prog unifySteps fuel next ag = some v) :
    solveQuery prog hprog fuel next ag hagLt = v :=
  solveExec_eq_solve prog hprog unifySteps fuel [] next 0 ag _ v h

def resolveGuardedExec [DecidableEq Pred] [DecidableEq Con] {Tag : Type}
    (prog : Program Pred Con) (unifySteps fuel : Nat) :
    List (GuardedArm Pred Con Tag) → Option (DispatchVerdict Pred Con Tag)
  | [] => some .exhausted
  | .otherwise tag :: _ => some (.dispatched tag [] 0)
  | .guarded tag next goals _ :: rest =>
      match solveQueryExec prog unifySteps fuel next goals with
      | none => none
      | some (.proved s' next') => some (.dispatched tag s' next')
      | some .refuted => resolveGuardedExec prog unifySteps fuel rest
      | some (.floundered sF resF) => some (.pendingFloundered tag sF resF)
      | some .unknown => some (.pendingUnknown tag)

theorem resolveGuardedExec_eq_resolveGuarded [DecidableEq Pred] [DecidableEq Con] {Tag : Type}
    {prog : Program Pred Con} {hprog : prog.WellFormed} {unifySteps fuel : Nat} :
    ∀ {arms : List (GuardedArm Pred Con Tag)} {dv : DispatchVerdict Pred Con Tag},
      resolveGuardedExec prog unifySteps fuel arms = some dv →
      resolveGuarded prog hprog fuel arms = dv
  | [], _, h => by simp only [resolveGuardedExec, resolveGuarded, Option.some.injEq] at h ⊢; exact h
  | .otherwise _ :: _, _, h => by
      simp only [resolveGuardedExec, resolveGuarded, Option.some.injEq] at h ⊢; exact h
  | .guarded tag next goals hLt :: rest, dv, h => by
      simp only [resolveGuardedExec] at h
      simp only [resolveGuarded]
      cases hq : solveQueryExec prog unifySteps fuel next goals with
      | none => rw [hq] at h; cases h
      | some v =>
          rw [hq] at h
          rw [solveQueryExec_eq_solveQuery (hprog := hprog) (hagLt := hLt) hq]
          cases v with
          | proved _ _ | floundered _ _ | unknown =>
              dsimp only at h ⊢; simp only [Option.some.injEq] at h; exact h
          | refuted =>
              exact resolveGuardedExec_eq_resolveGuarded h

end ModedResolution
end Mettapedia.GSLT.Control.ModedLogic
