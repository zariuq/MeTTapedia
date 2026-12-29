module

public import Mettapedia.Languages.Lean.Spec.BlockCheck
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# Controls of the block check by inference

The kernel computes the block check by inference (`Block.checkB`) on concrete blocks, reading
each environment through `Env.foldl_extend_empty`.

Positive: `Bool`, `Nat` (a recursive constructor) and `Eq` (a universe parameter, two parameters
and an index) pass the check from the empty environment and are admitted by it
(`admit_bool_checked`, `admit_nat_checked`, `admit_eq_checked`), with no proof of the block check
written by hand.

Negative:
* `inductive Big : Type | mk : Type → Big`: the field lives in `Type 1`, above the block's level
  (`big_refused`);
* `inductive Neg : Type | mk : (Neg → Neg) → Neg`: the block's name occurs in a domain, both as a
  non-recursive field and as a recursive field whose binders mention it (`neg_refused`,
  `neg_rec_refused`);
* `Bool` checked in the empty environment extended by nothing, so its constructors find no type
  former (`bool_without_former_refused`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.BlockCheckControls

open Lean4Lean Block

/-- The fuel of the controls. -/
abbrev fuel : Nat := 8

/-! ## Positive controls -/

theorem bool_checked (ext : Bool) :
    checkB ext Env.empty ((typeInfos boolDecl false).foldl Env.extend Env.empty) .safe fuel
      boolDecl = true := by
  rw [Env.foldl_extend_empty]; cases ext <;> decide +kernel

/-- **`Bool` is admitted by the check by inference.** -/
theorem admit_bool_checked (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False) (boolEnv, boolEqs) :=
  .ofCheckB (bool_checked ext) rfl (fun h => nomatch h) bool_notQuot (fun _ _ => rfl)
    (by rw [twoCtor_names]; exact bool_names_nodup)

theorem nat_checked (ext : Bool) :
    checkB ext Env.empty ((typeInfos natDecl false).foldl Env.extend Env.empty) .safe fuel
      natDecl = true := by
  rw [Env.foldl_extend_empty]; cases ext <;> decide +kernel

/-- **`Nat` is admitted by the check by inference.** -/
theorem admit_nat_checked (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False) (natEnvI, natEqs) :=
  .ofCheckB (nat_checked ext) rfl (fun h => nomatch h)
    (by
      rw [← List.forall_mem_map (f := ConstInfo.name)
        (P := fun n => isQuotFamily n = false), nat_names]
      intro n hn
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;>
        simp [natName, natZeroName, natSuccName, recName, isQuotFamily, quotName, quotMkName,
          quotLiftName, quotIndName])
    (fun _ _ => rfl) nat_nodup

theorem eq_checked (ext : Bool) :
    checkB ext Env.empty ((typeInfos eqDecl false).foldl Env.extend Env.empty) .safe fuel
      eqDecl = true := by
  rw [Env.foldl_extend_empty]; cases ext <;> decide +kernel

/-- **`Eq` is admitted by the check by inference.** -/
theorem admit_eq_checked (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False) (eqEnvI, eqEqs) :=
  .ofCheckB (eq_checked ext) rfl (fun h => nomatch h)
    (by
      rw [← List.forall_mem_map (f := ConstInfo.name)
        (P := fun n => isQuotFamily n = false), eq_names]
      simp [eqName, eqReflName, recName, isQuotFamily, quotName, quotMkName, quotLiftName,
        quotIndName])
    (fun _ _ => rfl) eq_nodup

/-! ## Negative controls -/

/-- `inductive Big : Type | mk : Type → Big`. -/
def bigDecl : InductDecl where
  uvars := 0
  params := []
  types := [{ name := `Big, type := .sort (.succ .zero), indices := [], level := .succ .zero,
              ctors := [⟨`Big.mk, [], [⟨.sort (.succ .zero), .sort (.succ .zero),
                .succ (.succ .zero), .nonrecursive⟩], []⟩] }]

/-- **A field above the block's level is refused.** -/
theorem big_refused (ext : Bool) :
    checkB ext Env.empty ((typeInfos bigDecl false).foldl Env.extend Env.empty) .safe fuel
      bigDecl = false := by
  rw [Env.foldl_extend_empty]; cases ext <;> decide +kernel

/-- `inductive Neg : Type | mk : (Neg → Neg) → Neg`, the field read as non-recursive. -/
def negDecl : InductDecl where
  uvars := 0
  params := []
  types := [{ name := `Neg, type := .sort (.succ .zero), indices := [], level := .succ .zero,
              ctors := [⟨`Neg.mk, [], [⟨.forallE (.const `Neg []) (.const `Neg []),
                .forallE (.const `Neg []) (.const `Neg []), .succ .zero, .nonrecursive⟩], []⟩] }]

/-- `inductive Neg : Type | mk : (Neg → Neg) → Neg`, the field read as recursive. -/
def negRecDecl : InductDecl where
  uvars := 0
  params := []
  types := [{ name := `Neg, type := .sort (.succ .zero), indices := [], level := .succ .zero,
              ctors := [⟨`Neg.mk, [], [⟨.forallE (.const `Neg []) (.const `Neg []),
                .forallE (.const `Neg []) (.const `Neg []), .succ .zero,
                .recursive [.const `Neg []] 0 []⟩], []⟩] }]

/-- **A negative occurrence is refused**, read as a non-recursive field. -/
theorem neg_refused (ext : Bool) :
    checkB ext Env.empty ((typeInfos negDecl false).foldl Env.extend Env.empty) .safe fuel
      negDecl = false := by
  rw [Env.foldl_extend_empty]; cases ext <;> decide +kernel

/-- **A negative occurrence is refused**, read as a recursive field. -/
theorem neg_rec_refused (ext : Bool) :
    checkB ext Env.empty ((typeInfos negRecDecl false).foldl Env.extend Env.empty) .safe fuel
      negRecDecl = false := by
  rw [Env.foldl_extend_empty]; cases ext <;> decide +kernel

/-- **Constructors are checked where the type formers are declared**: with no type former in
scope, `Bool`'s constructors are refused. -/
theorem bool_without_former_refused (ext : Bool) :
    checkB ext Env.empty Env.empty .safe fuel boolDecl = false := by
  cases ext <;> decide +kernel

end Mettapedia.Languages.Lean.Spec.BlockCheckControls
