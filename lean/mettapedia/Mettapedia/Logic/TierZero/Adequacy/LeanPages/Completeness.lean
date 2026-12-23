module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.Soundness

/-!
# What holds in Lean's typed equality, the core page derives

Take any set of sequents that is closed under the page and contains the lines of an environment. It contains every typed
equality of the environment (`equal_mem`), under hypotheses that give each variable its type in the context. Each of
lean4lean's thirteen constructors is an inference of the page, or a line.

The two treatments of variables differ, and `encode_lift` and `encode_inst` connect them: lean4lean lifts and
instantiates terms, and the page weakens an expression below a binder and takes instances.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core

open Lean4Lean (VExpr VLevel VEnv Lookup)
open LeanCore (EnvClosed)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs (Lines)
open Mettapedia.OSLF.Binding
open GuardedPremises (Query Facts)
open FamilyFormation (below Instances)

variable {V : Type} {Γ : List (Ty H V)}

/-- Below a binder the hypotheses still give the variables of the context their types. -/
theorem assuming_mem {Δ : List VExpr} {hs : Facts Judged names Γ} {κ : Choice Γ}
    (all : ∀ i A, Lookup Δ i A → lookup (κ i) (encode κ A) ∈ hs) (A : VExpr) :
    ∀ i C, Lookup (A :: Δ) i C → lookup (κ.bound i) (encode κ.bound C) ∈ assuming (encode κ A) hs := by
  intro i C found
  cases found with
  | zero =>
    rw [encode_lift]
    exact .head _
  | succ found =>
    rw [encode_lift]
    exact .tail _ (List.mem_map.mpr ⟨_, all _ _ found, by kernel_rfl⟩)

section
variable {env : VEnv} {U : Nat} {D : Query Judged (names (V := V)) → Prop}
  (lines : Instances.Holds (Lines (Line env U)) D)
include lines

/-- Levels with the same values are equal in every context. -/
theorem sameLevel_mem {hs : Facts Judged names Γ} {l m : VLevel} (wf : l.WF U) (wf' : m.WF U) (same : l ≈ m) :
    D ⟨Γ, hs, sameLevel (encodeLevel l) (encodeLevel m)⟩ := by
  have h := lines _ _ (.line (Γ := Γ) hs (.level wf wf' same)) fun _ none => absurd none List.not_mem_nil
  rwa [everywhere_sameLevel] at h

variable (closed : Closed D) (env_closed : EnvClosed env)
include closed env_closed

/-- **Every typed equality is in the set**, under hypotheses that give the variables their types. -/
theorem equal_mem {Δ : List VExpr} {e f A : VExpr} (h : env.IsDefEq U Δ e f A) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged names Γ} {κ : Choice Γ},
      (∀ i A, Lookup Δ i A → lookup (κ i) (encode κ A) ∈ hs) →
        D ⟨Γ, hs, equal (encode κ e) (encode κ f) (encode κ A)⟩ := by
  induction h with
  | bvar found => intro Γ hs κ all; exact closed.variable (closed.hypothesis (all _ _ found))
  | symm _ ih => intro Γ hs κ all; exact closed.symmetry (ih all)
  | trans _ _ ih ih' => intro Γ hs κ all; exact closed.transitivity (ih all) (ih' all)
  | sortDF wf wf' same => intro Γ hs κ _; exact closed.universes (sameLevel_mem lines wf wf' same)
  | @constDF c ci ls ms _ found wf wf' length same =>
    intro Γ hs κ _
    have h := lines _ _ (.line (Γ := Γ) hs (.constant found wf wf' length same)) fun _ none =>
      absurd none List.not_mem_nil
    rwa [everywhere_equal κ (closed_const c ls) (closed_const c ms) (env_closed.constants _ _ found).instL] at h
  | appDF _ _ ih ih' =>
    intro Γ hs κ all
    rw [encode_inst]
    exact closed.application (ih all) (ih' all)
  | lamDF _ _ ih ih' => intro Γ hs κ all; exact closed.abstraction (ih all) (ih' (assuming_mem all _))
  | @forallEDF _ _ _ _ _ _ v _ _ ih ih' =>
    intro Γ hs κ all
    refine closed.product (ih all) ?_
    rw [weaken_encodeLevel]
    exact ih' (assuming_mem all _)
  | defeqDF _ _ ih ih' => intro Γ hs κ all; exact closed.conversion (ih all) (ih' all)
  | beta _ _ ih ih' =>
    intro Γ hs κ all
    rw [encode_inst, encode_inst]
    exact closed.beta (ih (assuming_mem all _)) (ih' all)
  | @eta _ e A B _ ih =>
    intro Γ hs κ all
    have h := closed.eta (ih all)
    rwa [← encode_lift] at h
  | proofIrrel _ _ _ ih ih' ih'' => intro Γ hs κ all; exact closed.irrelevance (ih all) (ih' all) (ih'' all)
  | @extra df ls _ found wf length =>
    intro Γ hs κ _
    obtain ⟨left, right, type⟩ := env_closed.defeqs _ found
    have h := lines _ _ (.line (Γ := Γ) hs (.equation found wf length)) fun _ none => absurd none List.not_mem_nil
    rwa [everywhere_equal κ left.instL right.instL type.instL] at h
end

end Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core
