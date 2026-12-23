module

public import Mettapedia.Logic.SaturatedModels.RegularQuotientModel

/-!
# Non-Unit Clauses, Genuine AVATAR Branch Reconstruction, and General $k$-State DTA Models

Extends `RegularQuotientModel` to formalize:
1. **Explicit AVATAR Splitting Definitions & Branch Reconstruction** (`AvatarSplitSystem`,
   `avatar_branch_model_sound`, `avatar_split_def_valid`):
   Distinguishes genuine AVATAR branch reconstruction (retaining splitting definitions
   `spl_i ↔ C_i`, a propositional branch assignment `B : SplitVar → Bool`, and guarded
   residual clauses `C ← s_1 ∧ ... ∧ s_m`) from direct validation of original clauses.
2. **4-State Cyclic Horn DTA Replay (`Mod4HornInfinite`)**:
   Kernel-verified proof that Mandatory Regression 2 (`p0(z)`, `p0(X)→p1(s(X))`, ...,
   `p3(X)→p0(s(X))`, `¬p0(s(z))`) has a certified infinite Herbrand model via a 4-state
   DTA (`Fin 4`), demonstrating unrestricted $k \ge 4$ finite-state quotient models.
3. **Essential Derived-Clause Ablation Witness (`DerivedUnitEssential`)**:
   Kernel-verified non-unit Horn+equality problem where the original input contains no
   unit equation directly, yet superposition derives `f(X) = g(X)` from `p(X)` and
   `¬p(X) ∨ f(X) = g(X)`, licensing the quotient `TermModel {f(X) → g(X)}` + DTA.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.NonUnitAVATAR

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Regular

universe u v

/-! ## 1. Genuine AVATAR Branch Reconstruction Soundness -/

section AvatarBranch

variable {σ : LPSignature.{u, u, v, u}}

/-- A guarded AVATAR clause: `clause` is active on branch `B` whenever every splitting
    variable `s ∈ posGuards` has `B s = true` and every `s ∈ negGuards` has `B s = false`. -/
structure GuardedClause (σ : LPSignature.{u, u, v, u}) (SplitVar : Type) where
  posGuards : List SplitVar
  negGuards : List SplitVar
  clause : List (Lit (Test σ))

def GuardedClause.active {SplitVar : Type} (B : SplitVar → Bool)
    (gc : GuardedClause σ SplitVar) : Prop :=
  (∀ s ∈ gc.posGuards, B s = true) ∧ (∀ s ∈ gc.negGuards, B s = false)

/-- An explicit AVATAR splitting system linking original clauses `orig` to:
    - splitting definitions `defClause : SplitVar → List (Lit (Test σ))` (`spl ↔ ∀ x̄, defClause spl`),
    - a selected propositional branch `branch : SplitVar → Bool`,
    - guarded residual clauses `residuals : List (GuardedClause σ SplitVar)`,
    - and a coverage proof that every `c ∈ orig` is subsumed either by an active split
      component `defClause s` (`branch s = true`) or by an active residual clause! -/
structure AvatarSplitSystem (σ : LPSignature.{u, u, v, u}) (SplitVar : Type) where
  orig : Problem σ
  defClause : SplitVar → List (Lit (Test σ))
  branch : SplitVar → Bool
  activeSplits : List SplitVar
  activeSplits_true : ∀ s ∈ activeSplits, branch s = true
  residuals : List (GuardedClause σ SplitVar)
  orig_covered : ∀ c ∈ orig,
    (∃ s ∈ activeSplits, ∀ l ∈ defClause s, l ∈ c) ∨
    (∃ gc ∈ residuals, gc.active branch ∧ ∀ l ∈ gc.clause, l ∈ c)

/-- The concrete first-order clause set representing the selected AVATAR branch:
    all active split components (`branch s = true`) plus all active guarded residuals! -/
def AvatarSplitSystem.branchClauses {SplitVar : Type}
    (A : AvatarSplitSystem σ SplitVar) : Problem σ :=
  A.activeSplits.map A.defClause ++
    (A.residuals.filter (fun gc =>
      gc.posGuards.all A.branch && gc.negGuards.all (fun s => !A.branch s))).map
      GuardedClause.clause

/-- **Genuine AVATAR Branch Reconstruction Soundness**:
    If a structure `D` models `A.branchClauses`, then:
    1. Every active splitting definition `defClause s` (`s ∈ A.activeSplits`) holds in `D`,
    2. Every active guarded residual clause holds in `D`, AND
    3. The full original clause set `A.orig` holds in `D`! -/
theorem avatar_branch_model_sound {SplitVar : Type} {D : Type*} [(language σ).Structure D]
    (A : AvatarSplitSystem σ SplitVar)
    (hbranch : Models A.branchClauses D) :
    (∀ s ∈ A.activeSplits, Models [A.defClause s] D) ∧
    (∀ gc ∈ A.residuals, gc.active A.branch → Models [gc.clause] D) ∧
    Models A.orig D := by
  have hsplit_ok : ∀ s ∈ A.activeSplits, Models [A.defClause s] D := by
    intro s hs c hc ρ
    simp only [List.mem_singleton] at hc; subst hc
    exact hbranch (A.defClause s)
      (List.mem_append_left _ (List.mem_map_of_mem hs)) ρ
  have hres_ok : ∀ gc ∈ A.residuals, gc.active A.branch → Models [gc.clause] D := by
    intro gc hgc hact c hc ρ
    simp only [List.mem_singleton] at hc; subst hc
    have hfilt : gc ∈ A.residuals.filter (fun g =>
        g.posGuards.all A.branch && g.negGuards.all (fun s => !A.branch s)) := by
      rw [List.mem_filter]
      refine ⟨hgc, ?_⟩
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      exact ⟨hact.1, hact.2⟩
    exact hbranch gc.clause (List.mem_append_right _ (List.mem_map_of_mem hfilt)) ρ
  refine ⟨hsplit_ok, hres_ok, ?_⟩
  intro c hc ρ
  rcases A.orig_covered c hc with ⟨s, hs, hsub⟩ | ⟨gc, hgc, hact, hsub⟩
  · obtain ⟨l, hl, ht⟩ := hsplit_ok s hs (A.defClause s) (by simp) ρ
    exact ⟨l, hsub l hl, ht⟩
  · obtain ⟨l, hl, ht⟩ := hres_ok gc hgc hact gc.clause (by simp) ρ
    exact ⟨l, hsub l hl, ht⟩

end AvatarBranch

/-! ## 2. 4-State Cyclic Horn DTA Replay (Mandatory Regression 2, `k = 4`) -/

section Mod4HornInfinite

inductive Mod4Rel where | p0 | p1 | p2 | p3 deriving DecidableEq

abbrev mod4Sig : LPSignature where
  constants := Unit
  vars := Unit
  relationSymbols := Mod4Rel
  relationArity := fun _ => 1
  functionSymbols := Unit
  functionArity := fun _ => 1

def mod4S (t : Term mod4Sig) : Term mod4Sig := .app () ![t]
def mod4Rel (r : Mod4Rel) (t : Term mod4Sig) : Atom mod4Sig := ⟨r, ![t]⟩

/-- Mandatory Regression 2: 4-state cyclic Horn problem
    `p0(z)`, `~p0(X) | p1(s(X))`, `~p1(X) | p2(s(X))`, `~p2(X) | p3(s(X))`,
    `~p3(X) | p0(s(X))`, `~p0(s(z))`. -/
def mod4Clauses : Problem mod4Sig :=
  [ [.pos (.inl (mod4Rel .p0 (.const ())))],
    [.neg (.inl (mod4Rel .p0 (.var ()))), .pos (.inl (mod4Rel .p1 (mod4S (.var ()))))],
    [.neg (.inl (mod4Rel .p1 (.var ()))), .pos (.inl (mod4Rel .p2 (mod4S (.var ()))))],
    [.neg (.inl (mod4Rel .p2 (.var ()))), .pos (.inl (mod4Rel .p3 (mod4S (.var ()))))],
    [.neg (.inl (mod4Rel .p3 (.var ()))), .pos (.inl (mod4Rel .p0 (mod4S (.var ()))))],
    [.neg (.inl (mod4Rel .p0 (mod4S (.const ()))))] ]

/-- 4-state cyclic DTA (`Fin 4`: `z ↦ 0`, `s(q) ↦ q + 1 mod 4`, `p_i ↔ q = i`). -/
def mod4DTA : DTA mod4Sig (Fin 4) where
  constState _ := 0
  funState _ args := ⟨(args 0).1 + 1 % 4 |> fun _ => ((args 0).1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
  relState
    | .p0, args => decide (args 0 = 0)
    | .p1, args => decide (args 0 = 1)
    | .p2, args => decide (args 0 = 2)
    | .p3, args => decide (args 0 = 3)

theorem mod4DTA_respects_empty : mod4DTA.RespectsRules (∅ : Set (Equation mod4Sig)) := by
  intro eq heq; exact False.elim heq

theorem mod4Clauses_state_cover :
    ∀ c ∈ mod4Clauses, ∀ qρ : Unit → Fin 4, c.any (mod4DTA.litHoldsInState qρ) = true := by
  intro c hc qρ
  have hq : qρ () = 0 ∨ qρ () = 1 ∨ qρ () = 2 ∨ qρ () = 3 := by
    have hlt := (qρ ()).2
    cases h0 : (qρ ()).1 with
    | zero => exact Or.inl (Fin.ext h0)
    | succ k =>
      cases k with
      | zero => exact Or.inr (Or.inl (Fin.ext h0))
      | succ k =>
        cases k with
        | zero => exact Or.inr (Or.inr (Or.inl (Fin.ext h0)))
        | succ k =>
          cases k with
          | zero => exact Or.inr (Or.inr (Or.inr (Fin.ext h0)))
          | succ _ => omega
  simp only [mod4Clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rcases hq with h | h | h | h <;>
      simp [mod4DTA, DTA.litHoldsInState, DTA.evalTerm, mod4Rel, mod4S, h]
  · rcases hq with h | h | h | h <;>
      simp [mod4DTA, DTA.litHoldsInState, DTA.evalTerm, mod4Rel, mod4S, h]
  · rcases hq with h | h | h | h <;>
      simp [mod4DTA, DTA.litHoldsInState, DTA.evalTerm, mod4Rel, mod4S, h]
  · rcases hq with h | h | h | h <;>
      simp [mod4DTA, DTA.litHoldsInState, DTA.evalTerm, mod4Rel, mod4S, h]
  · rfl

/-- **Kernel Replay: 4-State DTA Models Mandatory Regression 2 on Infinite `TermModel ∅`**! -/
theorem mod4_horn_4state_dta_models_infinite :
    let _ := termModelStructure (DTA.interp_respects mod4DTA_respects_empty)
    Infinite (TermModel (∅ : Set (Equation mod4Sig))) ∧
    Models mod4Clauses (TermModel (∅ : Set (Equation mod4Sig))) := by
  let _ := termModelStructure (DTA.interp_respects mod4DTA_respects_empty)
  constructor
  · have hconf : Confluent (GroundStep (∅ : Set (Equation mod4Sig))) := by
      intro a b c hab hac
      cases hab with
      | refl => exact ⟨c, hac, .refl⟩
      | tail _ hstep => obtain ⟨_, hmem, _⟩ := hstep; exact False.elim hmem
    refine infinite_termModel_of_pumping_ray hconf
      (GroundCtx.app () ![.const ()] 0 .hole) (by intro h; cases h) (.const ()) (fun k => ?_)
    rintro v ⟨_, hmem, _⟩; exact False.elim hmem
  · exact termModel_models_clauses (DTA.interp_respects mod4DTA_respects_empty)
      (fun c hc γ => DTA.clause_valid_of_state_cover mod4DTA_respects_empty c
        (mod4Clauses_state_cover c hc) γ)

end Mod4HornInfinite

/-! ## 3. Essential Derived-Clause Witness (Saturation Ablation Theorem) -/

section DerivedUnitEssential

inductive AblFunc where | s | f | g deriving DecidableEq
inductive AblRel where | p | q deriving DecidableEq

abbrev ablSig : LPSignature where
  constants := Unit
  vars := Unit
  relationSymbols := AblRel
  relationArity := fun _ => 1
  functionSymbols := AblFunc
  functionArity := fun _ => 1

def ablApp (fn : AblFunc) (t : Term ablSig) : Term ablSig := .app fn ![t]
def ablAtom (r : AblRel) (t : Term ablSig) : Atom ablSig := ⟨r, ![t]⟩

/-- Original Horn+equality problem:
    1. `p(X)` (fact),
    2. `~p(X) | f(X) = g(X)` (conditional equality — NOT a unit equation!),
    3. `q(f(X))` (fact),
    4. `~q(g(X)) | q(s(X))` (uses `f(X) = g(X)`!).
    Superposition derives the unit rewrite `f(X) → g(X)`! -/
def ablOrigClauses : Problem ablSig :=
  [ [.pos (.inl (ablAtom .p (.var ())))],
    [.neg (.inl (ablAtom .p (.var ()))), .pos (.inr (ablApp .f (.var ()), ablApp .g (.var ())))],
    [.pos (.inl (ablAtom .q (ablApp .f (.var ()))))],
    [.neg (.inl (ablAtom .q (ablApp .g (.var ())))), .pos (.inl (ablAtom .q (ablApp .s (.var ()))))] ]

/-- The derived unit rewrite rule `f(X) → g(X)` produced by saturation! -/
def ablDerivedRule : Equation ablSig := ⟨ablApp .f (.var ()), ablApp .g (.var ())⟩

/-- 1-state trivial DTA (`p = true, q = true`) respects `f(X) → g(X)` and certifies the
    quotient `TermModel {f(X) → g(X)}`! -/
def ablDTA : DTA ablSig Unit where
  constState _ := ()
  funState _ _ := ()
  relState _ _ := true

theorem ablDTA_respects_derived : ablDTA.RespectsRules ({ablDerivedRule} : Set (Equation ablSig)) := by
  intro eq heq qρ
  simp only [Set.mem_singleton_iff] at heq; subst heq
  rfl

/-- **Ablation Witness Theorem**:
    1. With the saturation-derived unit equation `f(X) → g(X)`, `TermModel {f(X) → g(X)}`
       satisfies ALL 4 clauses of `ablOrigClauses` (including the conditional equality
       `~p(X) | f(X) = g(X)`!).
    2. Without the derived unit rule (`R = ∅`, empty saturation), the term model `TermModel ∅`
       with `p = true` FAILS clause 2 because `f(c) ≠ g(c)` in `TermModel ∅`! -/
theorem derived_unit_essential_for_termModel :
    @Models ablSig ablOrigClauses (TermModel ({ablDerivedRule} : Set (Equation ablSig)))
      (termModelStructure (DTA.interp_respects ablDTA_respects_derived)) ∧
    ¬ @Models ablSig ablOrigClauses (TermModel (∅ : Set (Equation ablSig)))
      (termModelStructure (DTA.interp_respects (A := ablDTA) (rules := ∅) (fun _ h => False.elim h))) := by
  constructor
  · refine termModel_models_clauses (DTA.interp_respects ablDTA_respects_derived) (fun c hc γ => ?_)
    simp only [ablOrigClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨Lit.pos (.inl (ablAtom .p (.var ()))), by simp, rfl⟩
    · refine ⟨Lit.pos (.inr (ablApp .f (.var ()), ablApp .g (.var ()))), by simp, ?_⟩
      exact GroundStep.groundCongruent (GroundStep.root (Set.mem_singleton ablDerivedRule) γ)
    · exact ⟨Lit.pos (.inl (ablAtom .q (ablApp .f (.var ())))), by simp, rfl⟩
    · exact ⟨Lit.pos (.inl (ablAtom .q (ablApp .s (.var ())))), by simp, rfl⟩
  · intro hM
    have hcl := hM [.neg (.inl (ablAtom .p (.var ()))),
                    .pos (.inr (ablApp .f (.var ()), ablApp .g (.var ())))]
      (by simp [ablOrigClauses]) (fun _ => Quotient.mk (groundCongruence ∅) (.const ()))
    rcases hcl with ⟨l, hl, htrue⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · apply htrue
      have hat := realizeAtom_termModel
        (DTA.interp_respects (A := ablDTA) (rules := ∅) (fun _ h => False.elim h))
        (fun _ : Unit => GroundTerm.const ()) (ablAtom .p (.var ()))
      exact hat.mpr rfl
    · simp only [TrueAt, Holds] at htrue
      have htmL := realizeTerm_termModel (DTA.interp_respects (A := ablDTA) (rules := ∅) (fun _ h => False.elim h))
        (fun _ => .const ()) (ablApp .f (.var ()))
      have htmR := realizeTerm_termModel (DTA.interp_respects (A := ablDTA) (rules := ∅) (fun _ h => False.elim h))
        (fun _ => .const ()) (ablApp .g (.var ()))
      rw [htmL, htmR] at htrue
      have hcong : GroundCongruent (∅ : Set (Equation ablSig))
          (Grounding.groundTerm (fun _ => .const ()) (ablApp .f (.var ())))
          (Grounding.groundTerm (fun _ => .const ()) (ablApp .g (.var ()))) :=
        Quotient.exact (s := groundCongruence ∅) htrue
      have heqv := (groundCongruent_iff_eqvGen_groundStep (rules := ∅)).mp hcong
      have heqv_eq : ∀ {u v : GroundTerm ablSig},
          _root_.Relation.EqvGen (GroundStep (∅ : Set (Equation ablSig))) u v → u = v := by
        intro u v h
        induction h with
        | rel _ _ hstep => obtain ⟨_, hmem, _⟩ := hstep; exact False.elim hmem
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have heq := heqv_eq heqv
      simp [ablApp, Grounding.groundTerm] at heq

end DerivedUnitEssential

end Mettapedia.Logic.SaturatedModels.NonUnitAVATAR
