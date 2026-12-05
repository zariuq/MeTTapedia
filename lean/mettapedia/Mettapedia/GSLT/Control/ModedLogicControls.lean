import Mettapedia.GSLT.Control.ModedLogic

/-!
# Positive and negative controls for moded logic variables, Miller scope, and suspension

Kernel-checked positive and negative controls over a concrete relational program
exercising every component of `Mettapedia.GSLT.Control.ModedLogic` via the
proved-equal reflection mirror (`solveQueryExec_eq_solveQuery`,
`resolveGuardedExec_eq_resolveGuarded`) — zero `native_decide`, zero `sorry`,
standard Lean axioms only:

1. Existential shared logic variables and recursive clause freshening:
   - Positive: 3-hop path `Path(A, E)` proved (`A -> B -> C -> E`) and lifted to
     declarative `GroundDerives`.
   - Negative: unreachable `Path(D, E)` refuted and lifted to `¬ GroundDerives`.
2. `in` mode suspension and out-of-order sibling resumption:
   - `Good(?0)` is initially unready (`goalReady = false`), suspends while
     `Path(A, ?0)` binds `?0` (backtracking past `B` and `D`), and resumes on `C`.
3. `ground` mode vs `in` mode separation:
   - Partial term `Wrap(?1)` satisfies `in` mode (`argReady = true`) but stays
     suspended under `ground` mode (`goalReady = false`).
   - `DeepCheck(?0), MakeWrap(?1, ?0), Fill(?1)` keeps `DeepCheck` suspended after
     `MakeWrap` until `Fill` grounds `?1` (backtracking past `B` to `C`), proving
     `?0 = Wrap(C)` and `?1 = C`.
4. Honest floundering (never falsely `proved` or `refuted`):
   - `Good(?0)` with no producer returns `.floundered [] [Good(?0)]`.
   - `DeepCheck(?0), MakeWrap(?1, ?0)` steps through `MakeWrap` and then returns
     `.floundered` with a non-empty, all-suspended residual `DeepCheck(?0)` reachable
     via `SolveReachable`.
5. Occurs check refusal:
   - `∃X. X = Wrap(X)` returns `.refuted` and has no ground derivation.
6. Miller eigenvariable scope (positive, direct negative, indirect compound negative
   via level lowering, constant under `∀`, and nested 3-level `0 < 1 < 2`):
   - `∀a ∃y. y = a` proved (and instantiated at arbitrary ground terms via
     `GroundDerives.forallGoal_inst_ground`).
   - `∃X ∀a. X = a` refuted (direct escape blocked).
   - `∃X ∀a ∃Y. X = Wrap(Y) ∧ Y = a` refuted (indirect compound escape blocked by
     `lowerHighVars`).
   - `∃X ∀a. X = C` proved with witness `C`.
   - `∀a ∃X ∀b. X = a` proved vs `∀a ∃X ∀b. X = b` refuted (3-level `0 < 1 < 2`).
7. Honest fuel exhaustion on cyclic graph `X <-> Y`:
   - `Path(X, C)` under fuel budget `5` returns `.unknown` (never falsely `.refuted`).
8. Guarded transactional dispatch (`resolveGuarded`):
   - Proved guarded arm dispatches `.primary` with witness `C`.
   - Definitely refuted guarded arm (`∃X ∀a ∃Y. X = Wrap(Y) ∧ Y = a`) dispatches `.fallback`.
   - Floundered guarded arm returns `.pendingFloundered .primary ...` (never fires `.fallback`).
   - Fuel-exhausted guarded arm returns `.pendingUnknown .primary` (never fires `.fallback`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ModedLogicControls

open Mettapedia.GSLT.Control.ModedLogic

/-- Constructors for the control program. -/
inductive Con where
  | a | b | c | d | e | xNode | yNode | wrap
  deriving DecidableEq, Repr

/-- Predicates for the control program. -/
inductive Pred where
  | edge | path | good | makeWrap | fill | deepCheck
  deriving DecidableEq, Repr

/-- Dispatch arm tags for guarded resolution controls. -/
inductive Tag where
  | primary | fallback
  deriving DecidableEq, Repr

abbrev T := Term Con
abbrev G := Goal Pred Con
abbrev SG := ScopedGoal Pred Con

abbrev constA : T := .apply .a []
abbrev constB : T := .apply .b []
abbrev constC : T := .apply .c []
abbrev constD : T := .apply .d []
abbrev constE : T := .apply .e []
abbrev constX : T := .apply .xNode []
abbrev constY : T := .apply .yNode []
abbrev wrapT (t : T) : T := .apply .wrap [t]

/-- Mode declarations matching the relational control suite. -/
def relModeOf : Pred → Option (List ArgMode)
  | .edge => some [.inMode, .outMode]
  | .path => some [.inMode, .outMode]
  | .good => some [.inMode]
  | .deepCheck => some [.groundMode]
  | .makeWrap => none
  | .fill => none

/-- Concrete relational program with 3-hop path `A -> B -> C -> E`, branch `A -> D`,
cycle `X <-> Y`, `Good(C)`, `MakeWrap(x, Wrap(x))`, `Fill(B)`, `Fill(C)`, and
`DeepCheck(Wrap(C))`. -/
def relProg : Program Pred Con where
  clauses := [
    ⟨0, ⟨.edge, [constA, constB]⟩, []⟩,
    ⟨0, ⟨.edge, [constB, constC]⟩, []⟩,
    ⟨0, ⟨.edge, [constC, constE]⟩, []⟩,
    ⟨0, ⟨.edge, [constA, constD]⟩, []⟩,
    ⟨0, ⟨.edge, [constX, constY]⟩, []⟩,
    ⟨0, ⟨.edge, [constY, constX]⟩, []⟩,
    ⟨2, ⟨.path, [.lvar 0 0, .lvar 1 0]⟩,
      [.atom ⟨.edge, [.lvar 0 0, .lvar 1 0]⟩]⟩,
    ⟨3, ⟨.path, [.lvar 0 0, .lvar 2 0]⟩,
      [.atom ⟨.edge, [.lvar 0 0, .lvar 1 0]⟩,
       .atom ⟨.path, [.lvar 1 0, .lvar 2 0]⟩]⟩,
    ⟨0, ⟨.good, [constC]⟩, []⟩,
    ⟨1, ⟨.makeWrap, [.lvar 0 0, wrapT (.lvar 0 0)]⟩, []⟩,
    ⟨0, ⟨.fill, [constB]⟩, []⟩,
    ⟨0, ⟨.fill, [constC]⟩, []⟩,
    ⟨0, ⟨.deepCheck, [wrapT constC]⟩, []⟩
  ]
  modeOf := relModeOf

private theorem closedConst_allIdsLt (k : Con) (next : Nat) :
    (Term.apply k [] : T).AllIdsLt next := fun _ h => by
  simp [Term.varIds, Term.lvars, Term.lvarsList] at h

private theorem closedConst_wellLeveled (k : Con) (lvls : Nat → Nat) :
    (Term.apply k [] : T).WellLeveled lvls := fun _ h => by
  simp [Term.lvars, Term.lvarsList] at h

private theorem closedConst_respectsLevel (k : Con) (lvl : Nat) :
    (Term.apply k [] : T).RespectsLevel lvl :=
  ⟨fun _ h => by simp [Term.eigenLevels, Term.eigenLevelsList] at h,
   fun _ h => by simp [Term.lvars, Term.lvarsList] at h⟩

private theorem lvar_allIdsLt {id lvl next : Nat} (h : id < next) :
    (Term.lvar id lvl : T).AllIdsLt next := fun x hx => by
  simp only [Term.varIds, Term.lvars, List.map_cons, List.map_nil, List.mem_singleton] at hx
  subst hx; exact h

private theorem lvar0_wellLeveled (id : Nat) :
    (Term.lvar id 0 : T).WellLeveled (fun _ => 0) := fun p hp => by
  simp only [Term.lvars, List.mem_singleton] at hp; subst hp; rfl

private theorem lvar0_respectsLevel (id lvl : Nat) :
    (Term.lvar id 0 : T).RespectsLevel lvl :=
  ⟨fun _ h => by simp [Term.eigenLevels] at h,
   fun p hp => by simp only [Term.lvars, List.mem_singleton] at hp; subst hp; exact Nat.zero_le _⟩

private theorem bvar_allIdsLt (idx next : Nat) : (Term.bvar idx : T).AllIdsLt next := fun _ h => by
  simp [Term.varIds, Term.lvars] at h

private theorem bvar_wellLeveled (idx : Nat) (lvls : Nat → Nat) :
    (Term.bvar idx : T).WellLeveled lvls := fun _ h => by
  simp [Term.lvars] at h

private theorem bvar_respectsLevel (idx lvl : Nat) :
    (Term.bvar idx : T).RespectsLevel lvl :=
  ⟨fun _ h => by simp [Term.eigenLevels] at h, fun _ h => by simp [Term.lvars] at h⟩

private theorem wrap_allIdsLt {t : T} {next : Nat} (ht : t.AllIdsLt next) :
    (wrapT t).AllIdsLt next := fun id hid => by
  simp only [Term.varIds, Term.lvars, Term.lvarsList, List.append_nil] at hid
  exact ht id hid

private theorem wrap_wellLeveled {t : T} {lvls : Nat → Nat} (ht : t.WellLeveled lvls) :
    (wrapT t).WellLeveled lvls := fun p hp => by
  simp only [Term.lvars, Term.lvarsList, List.append_nil] at hp
  exact ht p hp

private theorem wrap_respectsLevel {t : T} {lvl : Nat} (ht : t.RespectsLevel lvl) :
    (wrapT t).RespectsLevel lvl :=
  ⟨fun e he => by simp only [Term.eigenLevels, Term.eigenLevelsList, List.append_nil] at he; exact ht.1 e he,
   fun p hp => by simp only [Term.lvars, Term.lvarsList, List.append_nil] at hp; exact ht.2 p hp⟩

theorem relProg_wf : relProg.WellFormed := by
  intro cl hcl
  simp only [relProg, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Edge(A, B)
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact closedConst_allIdsLt _ _; simp at h; subst h; exact closedConst_allIdsLt _ _,
            fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl,
            fun _ hg => by cases hg⟩
  · -- Edge(B, C)
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact closedConst_allIdsLt _ _; simp at h; subst h; exact closedConst_allIdsLt _ _,
            fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl,
            fun _ hg => by cases hg⟩
  · -- Edge(C, E)
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact closedConst_allIdsLt _ _; simp at h; subst h; exact closedConst_allIdsLt _ _,
            fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl,
            fun _ hg => by cases hg⟩
  · -- Edge(A, D)
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact closedConst_allIdsLt _ _; simp at h; subst h; exact closedConst_allIdsLt _ _,
            fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl,
            fun _ hg => by cases hg⟩
  · -- Edge(X, Y)
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact closedConst_allIdsLt _ _; simp at h; subst h; exact closedConst_allIdsLt _ _,
            fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl,
            fun _ hg => by cases hg⟩
  · -- Edge(Y, X)
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact closedConst_allIdsLt _ _; simp at h; subst h; exact closedConst_allIdsLt _ _,
            fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl,
            fun _ hg => by cases hg⟩
  · -- Path(x, y) :- Edge(x, y)
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact lvar_allIdsLt (by decide); simp at h; subst h; exact lvar_allIdsLt (by decide),
            fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl,
            fun g hg => by
              simp only [List.mem_singleton] at hg; subst hg
              exact ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact lvar_allIdsLt (by decide); simp at h; subst h; exact lvar_allIdsLt (by decide),
                     fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl⟩⟩
  · -- Path(x, z) :- Edge(x, y), Path(y, z)
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact lvar_allIdsLt (by decide); simp at h; subst h; exact lvar_allIdsLt (by decide),
            fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl,
            fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg2
              · exact ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact lvar_allIdsLt (by decide); simp at h; subst h; exact lvar_allIdsLt (by decide),
                       fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl⟩
              · simp only [List.mem_singleton] at hg2; subst hg2
                exact ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact lvar_allIdsLt (by decide); simp at h; subst h; exact lvar_allIdsLt (by decide),
                       fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl⟩⟩
  · -- Good(C)
    refine ⟨fun t ht => by simp at ht; subst ht; exact closedConst_allIdsLt _ _,
            fun t ht => by simp at ht; subst ht; rfl,
            fun _ hg => by cases hg⟩
  · -- MakeWrap(x, Wrap(x))
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | h; exact lvar_allIdsLt (by decide); simp at h; subst h; exact wrap_allIdsLt (lvar_allIdsLt (by decide)),
            fun t ht => by rcases List.mem_cons.mp ht with rfl | h; rfl; simp at h; subst h; rfl,
            fun _ hg => by cases hg⟩
  · -- Fill(B)
    refine ⟨fun t ht => by simp at ht; subst ht; exact closedConst_allIdsLt _ _,
            fun t ht => by simp at ht; subst ht; rfl,
            fun _ hg => by cases hg⟩
  · -- Fill(C)
    refine ⟨fun t ht => by simp at ht; subst ht; exact closedConst_allIdsLt _ _,
            fun t ht => by simp at ht; subst ht; rfl,
            fun _ hg => by cases hg⟩
  · -- DeepCheck(Wrap(C))
    refine ⟨fun t ht => by simp at ht; subst ht; exact wrap_allIdsLt (closedConst_allIdsLt _ _),
            fun t ht => by simp at ht; subst ht; rfl,
            fun _ hg => by cases hg⟩

/-- Helper valuation assigning `constA` everywhere (zero-level, closed, ground). -/
private def zeroVal : Valuation Con := fun _ => constA

private theorem zeroVal_gv (lvls : Nat → Nat) : GroundValuation lvls zeroVal := fun _ =>
  ⟨rfl, closedConst_respectsLevel .a _, trivial⟩

private theorem modelsSubst_nil (ρ : Valuation Con) : ModelsSubst ρ ([] : Subst Con) :=
  fun _ _ h => by simp [lookupSubst] at h

private theorem scopeValid_nil (lvls : Nat → Nat) : ScopeValid lvls ([] : Subst Con) :=
  fun _ _ h => by simp [lookupSubst] at h

/-! ## Control 1 & 2: Recursive clause freshening (`Path(A, E)` proved; `Path(D, E)` refuted) -/

private def qPathAE : List SG := [⟨0, .atom ⟨.path, [constA, constE]⟩⟩]

private theorem qPathAE_lt : AgendaAllIdsLt 0 qPathAE := fun sg hsg => by
  simp only [qPathAE, List.mem_singleton] at hsg; subst hsg
  intro t ht; rcases List.mem_cons.mp ht with rfl | h
  · exact closedConst_allIdsLt _ _
  · simp at h; subst h; exact closedConst_allIdsLt _ _

private theorem qPathAE_wl : AgendaWellLeveled (fun _ => 0) qPathAE := fun sg hsg => by
  simp only [qPathAE, List.mem_singleton] at hsg; subst hsg
  intro t ht; rcases List.mem_cons.mp ht with rfl | h
  · exact closedConst_wellLeveled _ _
  · simp at h; subst h; exact closedConst_wellLeveled _ _

private theorem qPathAE_resp : AgendaRespectsLevel qPathAE := fun sg hsg => by
  simp only [qPathAE, List.mem_singleton] at hsg; subst hsg
  intro t ht; rcases List.mem_cons.mp ht with rfl | h
  · exact closedConst_respectsLevel _ _
  · simp at h; subst h; exact closedConst_respectsLevel _ _

/-- Positive control: 3-hop recursive path `A -> B -> C -> E` is proved via clause freshening. -/
theorem control_existential_3hop_path_proved :
    ∃ s' next', solveQuery relProg relProg_wf 10 0 qPathAE qPathAE_lt = .proved s' next' := by
  have hexec : ∃ v, solveQueryExec relProg 20 10 0 qPathAE = some v ∧
      (match v with | .proved _ _ => true | _ => false) = true := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hexec with ⟨v, hv, hchk⟩
  cases v with
  | proved s' next' =>
      exact ⟨s', next', solveQueryExec_eq_solveQuery hv⟩
  | refuted | floundered _ _ | unknown => cases hchk

private def qPathDE : List SG := [⟨0, .atom ⟨.path, [constD, constE]⟩⟩]

private theorem qPathDE_lt : AgendaAllIdsLt 0 qPathDE := fun sg hsg => by
  simp only [qPathDE, List.mem_singleton] at hsg; subst hsg
  intro t ht; rcases List.mem_cons.mp ht with rfl | h
  · exact closedConst_allIdsLt _ _
  · simp at h; subst h; exact closedConst_allIdsLt _ _

private theorem qPathDE_wl : AgendaWellLeveled (fun _ => 0) qPathDE := fun sg hsg => by
  simp only [qPathDE, List.mem_singleton] at hsg; subst hsg
  intro t ht; rcases List.mem_cons.mp ht with rfl | h
  · exact closedConst_wellLeveled _ _
  · simp at h; subst h; exact closedConst_wellLeveled _ _

private theorem qPathDE_resp : AgendaRespectsLevel qPathDE := fun sg hsg => by
  simp only [qPathDE, List.mem_singleton] at hsg; subst hsg
  intro t ht; rcases List.mem_cons.mp ht with rfl | h
  · exact closedConst_respectsLevel _ _
  · simp at h; subst h; exact closedConst_respectsLevel _ _

/-- Negative control: unreachable `Path(D, E)` is definitely refuted, proving
`¬ GroundDerives relProg 0 (.atom ⟨.path, [constD, constE]⟩)`. -/
theorem control_existential_unreachable_refuted :
    solveQuery relProg relProg_wf 10 0 qPathDE qPathDE_lt = .refuted ∧
    ¬ GroundDerives relProg 0 (.atom ⟨.path, [constD, constE]⟩) := by
  have href : solveQuery relProg relProg_wf 10 0 qPathDE qPathDE_lt = .refuted :=
    solveQueryExec_eq_solveQuery (by decide : solveQueryExec relProg 20 10 0 qPathDE = some .refuted)
  refine ⟨href, fun hd => ?_⟩
  have hno := solve_refuted_sound relProg_wf qPathDE_wl qPathDE_resp (scopeValid_nil _) href
    zeroVal (zeroVal_gv _) (modelsSubst_nil _)
  exact hno fun sg hsg => by
    simp only [qPathDE, List.mem_singleton] at hsg; subst hsg
    exact hd

/-! ## Control 3: `in` mode suspension and out-of-order sibling resumption -/

private def qGoodPath : List SG :=
  [⟨0, .atom ⟨.good, [.lvar 0 0]⟩⟩,
   ⟨0, .atom ⟨.path, [constA, .lvar 0 0]⟩⟩]

private theorem qGoodPath_lt : AgendaAllIdsLt 1 qGoodPath := fun sg hsg => by
  rcases List.mem_cons.mp hsg with rfl | h2
  · intro t ht; simp at ht; subst ht; exact lvar_allIdsLt (by decide)
  · simp at h2; subst h2
    intro t ht; rcases List.mem_cons.mp ht with rfl | h
    · exact closedConst_allIdsLt _ _
    · simp at h; subst h; exact lvar_allIdsLt (by decide)

/-- Positive control: `Good(?0)` initially suspends under `in` mode, `Path(A, ?0)`
runs out-of-order (backtracking past `B` and `D`), and resumes `Good(?0)` with `?0 = C`. -/
theorem control_suspend_in_mode_resumes_on_sibling :
    goalReady relProg [] (.atom ⟨.good, [.lvar 0 0]⟩) = false ∧
    ∃ s' next',
      solveQuery relProg relProg_wf 15 1 qGoodPath qGoodPath_lt = .proved s' next' ∧
      applySubst s' (.lvar 0 0) = constC := by
  refine ⟨rfl, ?_⟩
  have hexec : ∃ v, solveQueryExec relProg 20 15 1 qGoodPath = some v ∧
      (match v with | .proved s' _ => applySubst s' (.lvar 0 0) == constC | _ => false) = true := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hexec with ⟨v, hv, hchk⟩
  cases v with
  | proved s' next' =>
      exact ⟨s', next', solveQueryExec_eq_solveQuery hv, beq_iff_eq.mp hchk⟩
  | refuted | floundered _ _ | unknown => cases hchk

/-! ## Control 4: `ground` mode vs `in` mode separation & inner-var resumption -/

private def qDeepWrapFill : List SG :=
  [⟨0, .atom ⟨.deepCheck, [.lvar 0 0]⟩⟩,
   ⟨0, .atom ⟨.makeWrap, [.lvar 1 0, .lvar 0 0]⟩⟩,
   ⟨0, .atom ⟨.fill, [.lvar 1 0]⟩⟩]

private theorem qDeepWrapFill_lt : AgendaAllIdsLt 2 qDeepWrapFill := fun sg hsg => by
  rcases List.mem_cons.mp hsg with rfl | h2
  · intro t ht; simp at ht; subst ht; exact lvar_allIdsLt (by decide)
  · rcases List.mem_cons.mp h2 with rfl | h3
    · intro t ht; rcases List.mem_cons.mp ht with rfl | h
      · exact lvar_allIdsLt (by decide)
      · simp at h; subst h; exact lvar_allIdsLt (by decide)
    · simp at h3; subst h3
      intro t ht; simp at ht; subst ht; exact lvar_allIdsLt (by decide)

/-- Positive control: `Wrap(?1)` satisfies `in` mode (`true`) yet stays suspended
under `ground` mode (`false`), then `DeepCheck(?0), MakeWrap(?1, ?0), Fill(?1)`
proves `?0 = Wrap(C)` and `?1 = C` after backtracking past `B`. -/
theorem control_suspend_ground_mode_waits_for_inner :
    argReady [(0, wrapT (.lvar 1 0))] .inMode (.lvar 0 0) = true ∧
    goalReady relProg [(0, wrapT (.lvar 1 0))] (.atom ⟨.deepCheck, [.lvar 0 0]⟩) = false ∧
    ∃ s' next',
      solveQuery relProg relProg_wf 15 2 qDeepWrapFill qDeepWrapFill_lt = .proved s' next' ∧
      applySubst s' (.lvar 0 0) = wrapT constC ∧
      applySubst s' (.lvar 1 0) = constC := by
  refine ⟨rfl, rfl, ?_⟩
  have hexec : ∃ v, solveQueryExec relProg 20 15 2 qDeepWrapFill = some v ∧
      (match v with
       | .proved s' _ => (applySubst s' (.lvar 0 0) == wrapT constC) && (applySubst s' (.lvar 1 0) == constC)
       | _ => false) = true := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hexec with ⟨v, hv, hchk⟩
  cases v with
  | proved s' next' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      exact ⟨s', next', solveQueryExec_eq_solveQuery hv, hchk.1, hchk.2⟩
  | refuted | floundered _ _ | unknown => cases hchk

/-! ## Control 5 & 6: Honest floundering (`in` mode & partial-term `ground` mode) -/

private def qGoodAlone : List SG := [⟨0, .atom ⟨.good, [.lvar 0 0]⟩⟩]

private theorem qGoodAlone_lt : AgendaAllIdsLt 1 qGoodAlone := fun sg hsg => by
  simp only [qGoodAlone, List.mem_singleton] at hsg; subst hsg
  intro t ht; simp at ht; subst ht; exact lvar_allIdsLt (by decide)

/-- Negative control: `Good(?0)` with no producer honestly flounders (never falsely
`proved` or `refuted`). -/
theorem control_flounder_in_mode_no_producer :
    solveQuery relProg relProg_wf 10 1 qGoodAlone qGoodAlone_lt = .floundered [] qGoodAlone :=
  solveQueryExec_eq_solveQuery
    (by decide : solveQueryExec relProg 20 10 1 qGoodAlone = some (.floundered [] qGoodAlone))

private def qDeepPartial : List SG :=
  [⟨0, .atom ⟨.deepCheck, [.lvar 0 0]⟩⟩,
   ⟨0, .atom ⟨.makeWrap, [.lvar 1 0, .lvar 0 0]⟩⟩]

private theorem qDeepPartial_lt : AgendaAllIdsLt 2 qDeepPartial := fun sg hsg => by
  rcases List.mem_cons.mp hsg with rfl | h2
  · intro t ht; simp at ht; subst ht; exact lvar_allIdsLt (by decide)
  · simp at h2; subst h2
    intro t ht; rcases List.mem_cons.mp ht with rfl | h
    · exact lvar_allIdsLt (by decide)
    · simp at h; subst h; exact lvar_allIdsLt (by decide)

private theorem qDeepPartial_wl : AgendaWellLeveled (fun _ => 0) qDeepPartial := fun sg hsg => by
  rcases List.mem_cons.mp hsg with rfl | h2
  · intro t ht; simp at ht; subst ht; exact lvar0_wellLeveled 0
  · simp at h2; subst h2
    intro t ht; rcases List.mem_cons.mp ht with rfl | h
    · exact lvar0_wellLeveled 1
    · simp at h; subst h; exact lvar0_wellLeveled 0

private theorem qDeepPartial_resp : AgendaRespectsLevel qDeepPartial := fun sg hsg => by
  rcases List.mem_cons.mp hsg with rfl | h2
  · intro t ht; simp at ht; subst ht; exact lvar0_respectsLevel 0 0
  · simp at h2; subst h2
    intro t ht; rcases List.mem_cons.mp ht with rfl | h
    · exact lvar0_respectsLevel 1 0
    · simp at h; subst h; exact lvar0_respectsLevel 0 0

/-- Negative control: `DeepCheck(?0), MakeWrap(?1, ?0)` steps through `MakeWrap`
and then honestly flounders with `DeepCheck(?0)` still suspended under `ground` mode. -/
theorem control_flounder_ground_mode_partial_term :
    ∃ sF,
      solveQuery relProg relProg_wf 10 2 qDeepPartial qDeepPartial_lt =
        .floundered sF [⟨0, .atom ⟨.deepCheck, [.lvar 0 0]⟩⟩] ∧
      goalReady relProg sF (.atom ⟨.deepCheck, [.lvar 0 0]⟩) = false := by
  have hexec : ∃ v, solveQueryExec relProg 20 10 2 qDeepPartial = some v ∧
      (match v with
       | .floundered _ res => res == [⟨0, .atom ⟨.deepCheck, [.lvar 0 0]⟩⟩]
       | _ => false) = true := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hexec with ⟨v, hv, hchk⟩
  cases v with
  | floundered sF resF =>
      have hresEq : resF = [⟨0, .atom ⟨.deepCheck, [.lvar 0 0]⟩⟩] := beq_iff_eq.mp hchk
      subst hresEq
      have hsol : solveQuery relProg relProg_wf 10 2 qDeepPartial qDeepPartial_lt =
          .floundered sF [⟨0, .atom ⟨.deepCheck, [.lvar 0 0]⟩⟩] :=
        solveQueryExec_eq_solveQuery hv
      obtain ⟨_, _, _, _, _, _, hsusp⟩ :=
        solve_floundered_sound relProg_wf qDeepPartial_wl qDeepPartial_resp (scopeValid_nil _) hsol
      exact ⟨sF, hsol, hsusp _ (List.mem_cons_self ..)⟩
  | proved _ _ | refuted | unknown => cases hchk

/-! ## Control 7: Occurs check refuses cyclic unification `∃X. X = Wrap(X)` -/

private def qOccurs : List SG :=
  [⟨0, .existsGoal (.eq (.bvar 0) (wrapT (.bvar 0)))⟩]

private theorem qOccurs_lt : AgendaAllIdsLt 0 qOccurs := fun sg hsg => by
  simp only [qOccurs, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_allIdsLt 0 0, wrap_allIdsLt (bvar_allIdsLt 0 0)⟩

private theorem qOccurs_wl : AgendaWellLeveled (fun _ => 0) qOccurs := fun sg hsg => by
  simp only [qOccurs, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_wellLeveled 0 _, wrap_wellLeveled (bvar_wellLeveled 0 _)⟩

private theorem qOccurs_resp : AgendaRespectsLevel qOccurs := fun sg hsg => by
  simp only [qOccurs, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_respectsLevel 0 0, wrap_respectsLevel (bvar_respectsLevel 0 0)⟩

/-- Negative control: `∃X. X = Wrap(X)` is refused by the occurs check, proving
`¬ GroundDerives relProg 0 (.existsGoal (.eq (.bvar 0) (wrapT (.bvar 0))))`. -/
theorem control_occurs_check_rejects_cycle :
    solveQuery relProg relProg_wf 10 0 qOccurs qOccurs_lt = .refuted ∧
    ¬ GroundDerives relProg 0 (.existsGoal (.eq (.bvar 0) (wrapT (.bvar 0)))) := by
  have href : solveQuery relProg relProg_wf 10 0 qOccurs qOccurs_lt = .refuted :=
    solveQueryExec_eq_solveQuery (by decide : solveQueryExec relProg 20 10 0 qOccurs = some .refuted)
  refine ⟨href, fun hd => ?_⟩
  have hno := solve_refuted_sound relProg_wf qOccurs_wl qOccurs_resp (scopeValid_nil _) href
    zeroVal (zeroVal_gv _) (modelsSubst_nil _)
  exact hno fun sg hsg => by
    simp only [qOccurs, List.mem_singleton] at hsg; subst hsg
    exact hd

/-! ## Control 8–12: Miller eigenvariable scope (direct, indirect compound lowering, nested `0 < 1 < 2`) -/

/-- `∀a ∃y. y = a`: positive control (`lvls y = 1 ≥ eigen level 1`). -/
private def qForallExists : List SG :=
  [⟨0, .forallGoal (.existsGoal (.eq (.bvar 0) (.bvar 1)))⟩]

private theorem qForallExists_lt : AgendaAllIdsLt 0 qForallExists := fun sg hsg => by
  simp only [qForallExists, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_allIdsLt 0 0, bvar_allIdsLt 1 0⟩

private theorem qForallExists_wl : AgendaWellLeveled (fun _ => 0) qForallExists := fun sg hsg => by
  simp only [qForallExists, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_wellLeveled 0 _, bvar_wellLeveled 1 _⟩

private theorem qForallExists_resp : AgendaRespectsLevel qForallExists := fun sg hsg => by
  simp only [qForallExists, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_respectsLevel 0 0, bvar_respectsLevel 1 0⟩

theorem control_miller_forall_exists_ok :
    ∃ s' next',
      solveQuery relProg relProg_wf 10 0 qForallExists qForallExists_lt = .proved s' next' := by
  have hexec : ∃ v, solveQueryExec relProg 20 10 0 qForallExists = some v ∧
      (match v with | .proved _ _ => true | _ => false) = true := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hexec with ⟨v, hv, hchk⟩
  cases v with
  | proved s' next' => exact ⟨s', next', solveQueryExec_eq_solveQuery hv⟩
  | refuted | floundered _ _ | unknown => cases hchk

/-- `∃X ∀a. X = a`: negative control (direct eigenvariable escape blocked). -/
private def qExistsForallDirect : List SG :=
  [⟨0, .existsGoal (.forallGoal (.eq (.bvar 1) (.bvar 0)))⟩]

private theorem qExistsForallDirect_lt : AgendaAllIdsLt 0 qExistsForallDirect := fun sg hsg => by
  simp only [qExistsForallDirect, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_allIdsLt 1 0, bvar_allIdsLt 0 0⟩

private theorem qExistsForallDirect_wl : AgendaWellLeveled (fun _ => 0) qExistsForallDirect :=
  fun sg hsg => by
    simp only [qExistsForallDirect, List.mem_singleton] at hsg; subst hsg
    exact ⟨bvar_wellLeveled 1 _, bvar_wellLeveled 0 _⟩

private theorem qExistsForallDirect_resp : AgendaRespectsLevel qExistsForallDirect :=
  fun sg hsg => by
    simp only [qExistsForallDirect, List.mem_singleton] at hsg; subst hsg
    exact ⟨bvar_respectsLevel 1 0, bvar_respectsLevel 0 0⟩

theorem control_miller_exists_forall_direct_blocked :
    solveQuery relProg relProg_wf 10 0 qExistsForallDirect qExistsForallDirect_lt = .refuted ∧
    ¬ GroundDerives relProg 0 (.existsGoal (.forallGoal (.eq (.bvar 1) (.bvar 0)))) := by
  have href : solveQuery relProg relProg_wf 10 0 qExistsForallDirect qExistsForallDirect_lt = .refuted :=
    solveQueryExec_eq_solveQuery
      (by decide : solveQueryExec relProg 20 10 0 qExistsForallDirect = some .refuted)
  refine ⟨href, fun hd => ?_⟩
  have hno := solve_refuted_sound relProg_wf qExistsForallDirect_wl qExistsForallDirect_resp
    (scopeValid_nil _) href zeroVal (zeroVal_gv _) (modelsSubst_nil _)
  exact hno fun sg hsg => by
    simp only [qExistsForallDirect, List.mem_singleton] at hsg; subst hsg
    exact hd

/-- `∃X ∀a ∃Y. X = Wrap(Y) ∧ Y = a`: negative control exercising **compound level lowering**
(`lowerHighVars` lowers `Y@1` to fresh `Y'@0`, which then blocks `Y'@0 = eigen 0 1`). -/
private def qExistsForallIndirect : List SG :=
  [⟨0, .existsGoal (.forallGoal (.existsGoal
    (.conj (.eq (.bvar 2) (wrapT (.bvar 0))) (.eq (.bvar 0) (.bvar 1)))))⟩]

private theorem qExistsForallIndirect_lt : AgendaAllIdsLt 0 qExistsForallIndirect :=
  fun sg hsg => by
    simp only [qExistsForallIndirect, List.mem_singleton] at hsg; subst hsg
    exact ⟨⟨bvar_allIdsLt 2 0, wrap_allIdsLt (bvar_allIdsLt 0 0)⟩,
           ⟨bvar_allIdsLt 0 0, bvar_allIdsLt 1 0⟩⟩

private theorem qExistsForallIndirect_wl : AgendaWellLeveled (fun _ => 0) qExistsForallIndirect :=
  fun sg hsg => by
    simp only [qExistsForallIndirect, List.mem_singleton] at hsg; subst hsg
    exact ⟨⟨bvar_wellLeveled 2 _, wrap_wellLeveled (bvar_wellLeveled 0 _)⟩,
           ⟨bvar_wellLeveled 0 _, bvar_wellLeveled 1 _⟩⟩

private theorem qExistsForallIndirect_resp : AgendaRespectsLevel qExistsForallIndirect :=
  fun sg hsg => by
    simp only [qExistsForallIndirect, List.mem_singleton] at hsg; subst hsg
    exact ⟨⟨bvar_respectsLevel 2 0, wrap_respectsLevel (bvar_respectsLevel 0 0)⟩,
           ⟨bvar_respectsLevel 0 0, bvar_respectsLevel 1 0⟩⟩

theorem control_miller_exists_forall_indirect_compound_blocked :
    solveQuery relProg relProg_wf 15 0 qExistsForallIndirect qExistsForallIndirect_lt = .refuted ∧
    ¬ GroundDerives relProg 0 (.existsGoal (.forallGoal (.existsGoal
        (.conj (.eq (.bvar 2) (wrapT (.bvar 0))) (.eq (.bvar 0) (.bvar 1)))))) := by
  have href : solveQuery relProg relProg_wf 15 0 qExistsForallIndirect qExistsForallIndirect_lt = .refuted :=
    solveQueryExec_eq_solveQuery
      (by decide : solveQueryExec relProg 20 15 0 qExistsForallIndirect = some .refuted)
  refine ⟨href, fun hd => ?_⟩
  have hno := solve_refuted_sound relProg_wf qExistsForallIndirect_wl qExistsForallIndirect_resp
    (scopeValid_nil _) href zeroVal (zeroVal_gv _) (modelsSubst_nil _)
  exact hno fun sg hsg => by
    simp only [qExistsForallIndirect, List.mem_singleton] at hsg; subst hsg
    exact hd

/-- `∃X ∀a. X = C`: positive control (ground constant `C` has level `0 ≤ 0`). -/
private def qConstUnderForall : List SG :=
  [⟨0, .existsGoal (.forallGoal (.eq (.bvar 1) constC))⟩]

private theorem qConstUnderForall_lt : AgendaAllIdsLt 0 qConstUnderForall := fun sg hsg => by
  simp only [qConstUnderForall, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_allIdsLt 1 0, closedConst_allIdsLt _ 0⟩

theorem control_miller_const_under_forall_allowed :
    ∃ s' next',
      solveQuery relProg relProg_wf 10 0 qConstUnderForall qConstUnderForall_lt = .proved s' next' ∧
      applySubst s' (.lvar 0 0) = constC := by
  have hexec : ∃ v, solveQueryExec relProg 20 10 0 qConstUnderForall = some v ∧
      (match v with | .proved s' _ => applySubst s' (.lvar 0 0) == constC | _ => false) = true := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hexec with ⟨v, hv, hchk⟩
  cases v with
  | proved s' next' => exact ⟨s', next', solveQueryExec_eq_solveQuery hv, beq_iff_eq.mp hchk⟩
  | refuted | floundered _ _ | unknown => cases hchk

/-- Nested 3-level positive control `∀a ∃X ∀b. X = a` (`lvls X = 1`, `a` at level `1`). -/
private def qNestedGood : List SG :=
  [⟨0, .forallGoal (.existsGoal (.forallGoal (.eq (.bvar 1) (.bvar 2))))⟩]

private theorem qNestedGood_lt : AgendaAllIdsLt 0 qNestedGood := fun sg hsg => by
  simp only [qNestedGood, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_allIdsLt 1 0, bvar_allIdsLt 2 0⟩

theorem control_miller_nested_outer_ok :
    ∃ s' next', solveQuery relProg relProg_wf 10 0 qNestedGood qNestedGood_lt = .proved s' next' := by
  have hexec : ∃ v, solveQueryExec relProg 20 10 0 qNestedGood = some v ∧
      (match v with | .proved _ _ => true | _ => false) = true := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hexec with ⟨v, hv, hchk⟩
  cases v with
  | proved s' next' => exact ⟨s', next', solveQueryExec_eq_solveQuery hv⟩
  | refuted | floundered _ _ | unknown => cases hchk

/-- Nested 3-level negative control `∀a ∃X ∀b. X = b` (`lvls X = 1 < 2 = level b`). -/
private def qNestedBad : List SG :=
  [⟨0, .forallGoal (.existsGoal (.forallGoal (.eq (.bvar 1) (.bvar 0))))⟩]

private theorem qNestedBad_lt : AgendaAllIdsLt 0 qNestedBad := fun sg hsg => by
  simp only [qNestedBad, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_allIdsLt 1 0, bvar_allIdsLt 0 0⟩

private theorem qNestedBad_wl : AgendaWellLeveled (fun _ => 0) qNestedBad := fun sg hsg => by
  simp only [qNestedBad, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_wellLeveled 1 _, bvar_wellLeveled 0 _⟩

private theorem qNestedBad_resp : AgendaRespectsLevel qNestedBad := fun sg hsg => by
  simp only [qNestedBad, List.mem_singleton] at hsg; subst hsg
  exact ⟨bvar_respectsLevel 1 0, bvar_respectsLevel 0 0⟩

theorem control_miller_nested_inner_blocked :
    solveQuery relProg relProg_wf 10 0 qNestedBad qNestedBad_lt = .refuted ∧
    ¬ GroundDerives relProg 0 (.forallGoal (.existsGoal (.forallGoal (.eq (.bvar 1) (.bvar 0))))) := by
  have href : solveQuery relProg relProg_wf 10 0 qNestedBad qNestedBad_lt = .refuted :=
    solveQueryExec_eq_solveQuery
      (by decide : solveQueryExec relProg 20 10 0 qNestedBad = some .refuted)
  refine ⟨href, fun hd => ?_⟩
  have hno := solve_refuted_sound relProg_wf qNestedBad_wl qNestedBad_resp (scopeValid_nil _) href
    zeroVal (zeroVal_gv _) (modelsSubst_nil _)
  exact hno fun sg hsg => by
    simp only [qNestedBad, List.mem_singleton] at hsg; subst hsg
    exact hd

/-! ## Control 13: Honest fuel exhaustion on cyclic graph `X <-> Y` -/

private def qCycleXC : List SG := [⟨0, .atom ⟨.path, [constX, constC]⟩⟩]

private theorem qCycleXC_lt : AgendaAllIdsLt 0 qCycleXC := fun sg hsg => by
  simp only [qCycleXC, List.mem_singleton] at hsg; subst hsg
  intro t ht; rcases List.mem_cons.mp ht with rfl | h
  · exact closedConst_allIdsLt _ _
  · simp at h; subst h; exact closedConst_allIdsLt _ _

/-- Negative control: searching `Path(X, C)` on cyclic `X <-> Y` with fuel `5`
honestly returns `.unknown` (never falsely `.refuted`). -/
theorem control_fuel_budget_returns_unknown_on_cycle :
    solveQuery relProg relProg_wf 5 0 qCycleXC qCycleXC_lt = .unknown :=
  solveQueryExec_eq_solveQuery
    (by decide : solveQueryExec relProg 20 5 0 qCycleXC = some .unknown)

/-! ## Control 14–17: Guarded transactional dispatch (`resolveGuarded`) -/

theorem control_resolve_proved_commits_primary :
    ∃ s' next',
      resolveGuarded relProg relProg_wf 15
        [.guarded Tag.primary 1 qGoodPath qGoodPath_lt, .otherwise Tag.fallback] =
        .dispatched Tag.primary s' next' ∧
      applySubst s' (.lvar 0 0) = constC := by
  have hexec : ∃ dv, resolveGuardedExec relProg 20 15
        [.guarded Tag.primary 1 qGoodPath qGoodPath_lt, .otherwise Tag.fallback] = some dv ∧
      (match dv with
       | .dispatched Tag.primary s' _ => applySubst s' (.lvar 0 0) == constC
       | _ => false) = true := by
    refine ⟨_, rfl, ?_⟩
    decide
  rcases hexec with ⟨dv, hdv, hchk⟩
  cases dv with
  | dispatched tag s' next' =>
      cases tag with
      | primary => exact ⟨s', next', resolveGuardedExec_eq_resolveGuarded hdv, beq_iff_eq.mp hchk⟩
      | fallback => cases hchk
  | pendingFloundered _ _ _ | pendingUnknown _ | exhausted => cases hchk

theorem control_resolve_definite_refutation_fires_otherwise :
    resolveGuarded relProg relProg_wf 15
      [.guarded Tag.primary 0 qExistsForallIndirect qExistsForallIndirect_lt,
       .otherwise Tag.fallback] = .dispatched Tag.fallback [] 0 :=
  resolveGuardedExec_eq_resolveGuarded (by
    decide : resolveGuardedExec relProg 20 15
      [.guarded Tag.primary 0 qExistsForallIndirect qExistsForallIndirect_lt,
       .otherwise Tag.fallback] = some (.dispatched Tag.fallback [] 0))

theorem control_resolve_floundered_blocks_otherwise :
    resolveGuarded relProg relProg_wf 10
      [.guarded Tag.primary 1 qGoodAlone qGoodAlone_lt, .otherwise Tag.fallback] =
      .pendingFloundered Tag.primary [] qGoodAlone :=
  resolveGuarded_floundered_no_premature_otherwise relProg_wf control_flounder_in_mode_no_producer

theorem control_resolve_unknown_blocks_otherwise :
    resolveGuarded relProg relProg_wf 5
      [.guarded Tag.primary 0 qCycleXC qCycleXC_lt, .otherwise Tag.fallback] =
      .pendingUnknown Tag.primary :=
  resolveGuarded_unknown_no_premature_otherwise relProg_wf control_fuel_budget_returns_unknown_on_cycle

end Mettapedia.GSLT.Control.ModedLogicControls
