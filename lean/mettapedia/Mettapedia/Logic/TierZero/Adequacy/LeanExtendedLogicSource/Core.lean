module

public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.CoreInferences
public import Mettapedia.Logic.TierZero.Adequacy.LeanPres

/-!
# The core of the page and lean4lean's typed equality

`SaysCore` states what the eleven inferences of the page's core say, for every kind of terms. `Soundness` and
`Completeness` use it for the terms of the specification. Here it is used for lean4lean's terms, which have no `let`, no
literals and no projections: together with the inferences of an environment (`Added`: levels, constants and equations),
the eleven inferences derive exactly `VEnv.IsDefEq` (`derivable_iff_isDefEq`).

This is the theorem of `LeanHypotheticalAdequacy`, for the reading of patterns that both kinds of terms share.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Core

open Lean4Lean
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.TypeTheory.TelescopeJudgment
open LeanHypothetical (leanDecls leanRows lift_eq rename_closed0)

/-- The judgments of the core over lean4lean's terms. -/
abbrev J := Judgment (model VExpr) (leanDecls ++ [])

/-- **What an environment adds to the core**: levels with the same values are equal, a constant has its declared type at
equal levels, and an equation holds at all levels. -/
inductive Added (env : VEnv) (U : ℕ) : List J → J → Prop
  | level {l m : VLevel} : l.WF U → m.WF U → l ≈ m → Added env U [] (levelJ l m)
  | constant {c : Name} {ci : VConstant} {ls ms : List VLevel} : env.constants c = some ci → ci.type.ClosedN →
      ls.length = ci.uvars → ms.length = ci.uvars →
        Added env U (List.zipWith levelJ ls ms) (eqJ (.const c ls) (.const c ms) (ci.type.instL ls))
  | equation {q : VDefEq} {ls : List VLevel} : env.defeqs q → q.lhs.ClosedN → q.rhs.ClosedN → q.type.ClosedN →
      ls.length = q.uvars →
        Added env U (ls.map fun l => levelJ l l) (eqJ (q.lhs.instL ls) (q.rhs.instL ls) (q.type.instL ls))

variable {env : VEnv} {U : ℕ}

theorem act_equal (f : ℕ → ℕ) (e e' A : VExpr) : actJ (model VExpr) (leanDecls ++ []) f (eqJ e e' A) =
    eqJ (LeanHypothetical.rename f e) (LeanHypothetical.rename f e') (LeanHypothetical.rename f A) := rfl

/-- **Renaming the variables of an inference** gives an inference. -/
theorem Added.move (f : ℕ → ℕ) {ps : List J} {j : J} (h : Added env U ps j) :
    Added env U (ps.map (actJ (model VExpr) (leanDecls ++ []) f)) (actJ (model VExpr) (leanDecls ++ []) f j) := by
  cases h with
  | level wf wf' same => exact .level wf wf' same
  | constant found closed length length' =>
    rw [List.map_zipWith, act_equal, rename_closed0 f closed.instL]
    exact .constant found closed length length'
  | equation holds closed closed' closed'' length =>
    rw [List.map_map, act_equal, rename_closed0 f closed.instL, rename_closed0 f closed'.instL,
      rename_closed0 f closed''.instL]
    exact .equation holds closed closed' closed'' length

variable (env U) in
/-- **The core in an environment.** -/
def theory : TSignature contexts (judgments (model VExpr) (leanDecls ++ [])) :=
  sum (signature (model VExpr) (leanDecls ++ []) leanRows) (ofRelation (Added env U) fun f => Added.move f)

variable (env U) in
abbrev Derives : Sequents (model VExpr) (leanDecls ++ []) := Derivable (theory env U)

/-- **The hypotheses of a context**, the most recent variable first. -/
def hyps : List VExpr → List J
  | [] => []
  | A :: Γ => lookupJ (.bvar 0) A.lift :: past 1 (hyps Γ)

theorem lookup_past (i : ℕ) (A : VExpr) : actJ (model VExpr) (leanDecls ++ []) (· + 1) (lookupJ (.bvar i) A) =
    lookupJ (.bvar (i + 1)) A.lift := by
  rw [lift_eq]
  rfl

theorem lookup_mem {Γ : List VExpr} {i : ℕ} {A : VExpr} (h : Lookup Γ i A) : lookupJ (.bvar i) A ∈ hyps Γ := by
  induction h with
  | zero => exact .head _
  | succ _ ih => exact .tail _ (List.mem_map.mpr ⟨_, ih, lookup_past _ _⟩)

theorem of_mem_hyps : ∀ {Γ : List VExpr} {j : J}, j ∈ hyps Γ → ∃ i A, j = lookupJ (.bvar i) A ∧ Lookup Γ i A
  | A :: Γ, j, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, A.lift, rfl, .zero⟩
    · obtain ⟨k, member, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, B, rfl, found⟩ := of_mem_hyps member
      exact ⟨i + 1, B.lift, lookup_past i B, .succ found⟩

/-! ## What the core derives is typed equality -/

variable (env U) in
/-- **What a judgment says about a context**, by lean4lean. -/
def Means (Γ : List VExpr) : J → Prop
  | (⟨0, _⟩, [.term e, .term e', .term A]) => env.IsDefEq U Γ e e' A
  | (⟨1, _⟩, [.term x, .term A]) => ∃ i, x = .bvar i ∧ Lookup Γ i A
  | (⟨2, _⟩, [.level l, .level m]) => l.WF U ∧ m.WF U ∧ l ≈ m
  | _ => False

theorem levels_mean {Γ : List VExpr} : ∀ {ls ms : List VLevel}, ls.length = ms.length →
    (∀ p ∈ (List.zipWith levelJ ls ms : List J), Means env U Γ p) →
      (∀ l ∈ ls, l.WF U) ∧ (∀ m ∈ ms, m.WF U) ∧ List.Forall₂ (· ≈ ·) ls ms
  | [], [], _, _ => ⟨nofun, nofun, .nil⟩
  | l :: ls, m :: ms, length, h => by
    obtain ⟨wf, wf', same⟩ : l.WF U ∧ m.WF U ∧ l ≈ m := h _ (.head _)
    obtain ⟨wfs, wfs', sames⟩ := levels_mean (by simpa using length) fun p member => h p (.tail _ member)
    exact ⟨List.forall_mem_cons.mpr ⟨wf, wfs⟩, List.forall_mem_cons.mpr ⟨wf', wfs'⟩, .cons same sames⟩

theorem added_mean {Γ : List VExpr} {ps : List J} {j : J} (h : Added env U ps j)
    (premises : ∀ p ∈ ps, Means env U Γ p) : Means env U Γ j := by
  cases h with
  | level wf wf' same => exact ⟨wf, wf', same⟩
  | constant found _ length length' =>
    obtain ⟨wfs, wfs', same⟩ := levels_mean (length.trans length'.symm) premises
    exact .constDF found wfs wfs' length same
  | @equation q ls holds _ _ _ length =>
    exact .extra holds (fun l member =>
      (premises _ (List.mem_map_of_mem member) : l.WF U ∧ l.WF U ∧ l ≈ l).1) length

variable (env U) in
/-- The sequents that hold: every context with these hypotheses makes the judgment true. -/
def Holding : Sequents (model VExpr) (leanDecls ++ []) := fun n H j =>
  ∀ Γ : List VExpr, Γ.length = n → hyps Γ = H → Means env U Γ j

theorem holding_core : SaysCore (Holding env U) where
  var h Γ length same := by
    obtain ⟨i, rfl, found⟩ := h Γ length same
    exact .bvar found
  symm h Γ length same := .symm (h Γ length same)
  trans h h' Γ length same := .trans (h Γ length same) (h' Γ length same)
  sortEq h Γ length same := by
    obtain ⟨wf, wf', equal⟩ := h Γ length same
    exact .sortDF wf wf' equal
  app h h' Γ length same := .appDF (h Γ length same) (h' Γ length same)
  lam {n H A C u b d B} h h' Γ length same :=
    .lamDF (h Γ length same) (h' (A :: Γ) (by simp [length]) (by rw [hyps, same, lift_eq]; rfl))
  pi {n H A C u v b d} h h' Γ length same :=
    .forallEDF (h Γ length same) (h' (A :: Γ) (by simp [length]) (by rw [hyps, same, lift_eq]; rfl))
  conv h h' Γ length same := .defeqDF (h Γ length same) (h' Γ length same)
  beta {n H A e B a} h h' Γ length same :=
    .beta (h (A :: Γ) (by simp [length]) (by rw [hyps, same, lift_eq]; rfl)) (h' Γ length same)
  eta {n H e A B} h Γ length same := by
    show env.IsDefEq U Γ (.lam A (.app (LeanHypothetical.rename (· + 1) e) (.bvar 0))) e (.forallE A B)
    rw [← lift_eq]
    exact .eta (h Γ length same)
  proofIrrel h h' h'' Γ length same := .proofIrrel (h Γ length same) (h' Γ length same) (h'' Γ length same)

theorem means_of_derivable {Γ : List VExpr} {j : J} (h : Derives env U Γ.length (hyps Γ) j) : Means env U Γ j := by
  refine derivable_iff_forall.mp h (Holding env U) ?_ (respects_sum.mpr ⟨?_, ?_⟩) Γ rfl rfl
  · rintro n H j member Γ - rfl
    obtain ⟨i, A, rfl, found⟩ := of_mem_hyps member
    exact ⟨i, rfl, found⟩
  · exact respects_signature.mpr (obeys_core_iff.mpr holding_core)
  · exact respects_ofRelation.mpr fun n H ps j added premises Γ length same =>
      added_mean added fun p member => premises p member Γ length same

/-! ## Typed equality is derived -/

theorem derives_core : SaysCore (Derives env U) :=
  obeys_core_iff.mp (respects_signature.mp (respects_sum.mp derivable_respects).1)

theorem derives_added {n : ℕ} {H ps : List J} {j : J} (h : Added env U ps j)
    (premises : ∀ p ∈ ps, Derives env U n H p) : Derives env U n H j :=
  respects_ofRelation.mp (respects_sum.mp derivable_respects).2 n H ps j h premises

theorem derives_level {n : ℕ} {H : List J} {l m : VLevel} (wf : l.WF U) (wf' : m.WF U) (same : l ≈ m) :
    Derives env U n H (levelJ l m) := derives_added (.level wf wf' same) nofun

theorem derives_zip {n : ℕ} {H : List J} : ∀ {ls ms : List VLevel}, (∀ l ∈ ls, l.WF U) → (∀ m ∈ ms, m.WF U) →
    List.Forall₂ (· ≈ ·) ls ms → ∀ p ∈ (List.zipWith levelJ ls ms : List J), Derives env U n H p
  | [], [], _, _, _ => nofun
  | l :: _, m :: _, wf, wf', .cons same sames => List.forall_mem_cons.mpr
      ⟨derives_level (wf l (.head _)) (wf' m (.head _)) same,
        derives_zip (fun k member => wf k (.tail _ member)) (fun k member => wf' k (.tail _ member)) sames⟩

theorem derivable_of_isDefEq (closed : LeanCore.EnvClosed env) {Γ : List VExpr} {e e' A : VExpr}
    (h : env.IsDefEq U Γ e e' A) : Derives env U Γ.length (hyps Γ) (eqJ e e' A) := by
  induction h with
  | bvar found => exact derives_core.var (derivable_assumes _ _ _ (lookup_mem found))
  | symm _ ih => exact derives_core.symm ih
  | trans _ _ ih ih' => exact derives_core.trans ih ih'
  | sortDF wf wf' same => exact derives_core.sortEq (derives_level wf wf' same)
  | constDF found wfs wfs' length same =>
    exact derives_added (.constant found (closed.constants _ _ found) length (same.length_eq ▸ length))
      (derives_zip wfs wfs' same)
  | appDF _ _ ih ih' => exact derives_core.app ih ih'
  | lamDF _ _ ih ih' =>
    rw [hyps, lift_eq] at ih'
    exact derives_core.lam ih ih'
  | forallEDF _ _ ih ih' =>
    rw [hyps, lift_eq] at ih'
    exact derives_core.pi ih ih'
  | defeqDF _ _ ih ih' => exact derives_core.conv ih ih'
  | beta _ _ ih ih' =>
    rw [hyps, lift_eq] at ih
    exact derives_core.beta ih ih'
  | eta _ ih =>
    rw [lift_eq]
    exact derives_core.eta ih
  | proofIrrel _ _ _ ih ih' ih'' => exact derives_core.proofIrrel ih ih' ih''
  | extra holds wfs length =>
    obtain ⟨closed₁, closed₂, closed₃⟩ := closed.defeqs _ holds
    refine derives_added (.equation holds closed₁ closed₂ closed₃ length) fun p member => ?_
    obtain ⟨l, listed, rfl⟩ := List.mem_map.mp member
    exact derives_level (wfs l listed) (wfs l listed) rfl

/-- **The core of the page derives exactly lean4lean's typed equality.** -/
theorem derivable_iff_isDefEq (closed : LeanCore.EnvClosed env) (Γ : List VExpr) (e e' A : VExpr) :
    Derives env U Γ.length (hyps Γ) (eqJ e e' A) ↔ env.IsDefEq U Γ e e' A :=
  ⟨means_of_derivable, derivable_of_isDefEq closed⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Core
