module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleTold
public import Mettapedia.GSLT.Dedukti.RuleForms
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Files
import all Init.Data.Repr

/-!
# Rewrite rules that Dedukti's kernel accepts

A file writes a rewrite rule with its variables, some of them with a type, and with places `{t}` (`WrittenRule`). The
kernel answers with a rule in which every function has the type of its variable (`WrittenRule.Completes`). It has
accepted the rule if it gives this answer from what the file may tell it (`AcceptedRule`): the signature `Θ`, and which
constants are declared as injective.

What this says of types depends on what is known of the signature.

* `AcceptedRule.keeps_up_to`: if products are injective in a later signature, and so are the constants that are declared
  as injective, then every instance of the right side has the types of the left side. This is so for the typing
  `HasTypeUpTo`, in which types are only compared, and nobody asks whether they are types.
* `AcceptedRule.keepsTypes`: for the typing of the calculus it is asked moreover that the steps of `Θ` keep the types of
  the later signature, and that a variable that does not occur can be left out (`LaterTheory`).

It is not enough for the typing of the calculus that products are injective. In `UncheckedSignature` they are, the
kernel accepts the rule `c x y --> y (x d)`, and an instance of its left side has a type and its right side has none:
the type of `c` is defined with a constant `J` that nobody has declared.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

/-! ## Rewrite rules as a file writes them -/

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst0)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo RewriteRule RuleTypingLaws RuleForm HasTypeUpTo LaterTheory
  WellFormedCtx KeepsTypes HasType upToLaws)
open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation (Instances)
open FamilyFormation.WrittenOut (T noSorts)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {V : Type}

/-- **A rewrite rule as a file writes it**: its variables, some of them with a type, the terms of its places `{t}`, and
its two sides. -/
inductive WrittenRule
  | arrow (l r : Written)
  | «variable» (R : WrittenRule)
  | annotated (A : Written) (R : WrittenRule)
  | guarded (t : Written) (R : WrittenRule)

namespace WrittenRule

/-- A rule in which nothing is left out. -/
def full : RuleForm → WrittenRule
  | .arrow p q => arrow (.full p) (.full q)
  | .variable R => «variable» (full R)
  | .guarded t R => guarded (.full t) (full R)

/-- A rule with free variables below `n`. -/
def WellScoped : Nat → WrittenRule → Prop
  | n, arrow l r => l.WellScoped n ∧ r.WellScoped n
  | n, «variable» R => WellScoped (n + 1) R
  | n, annotated A R => A.WellScoped n ∧ WellScoped (n + 1) R
  | n, guarded t R => t.WellScoped n ∧ WellScoped (n + 1) R

theorem wellScoped_full : ∀ {R : RuleForm} {n : Nat}, R.WellScoped n → (full R).WellScoped n
  | .arrow _ _, _, inside => ⟨Written.wellScoped_full inside.1, Written.wellScoped_full inside.2⟩
  | .variable R, _, inside => wellScoped_full (R := R) inside
  | .guarded _ R, _, inside => ⟨Written.wellScoped_full inside.1, wellScoped_full (R := R) inside.2⟩

/-- **A written rule on the kernel's page.** -/
def instanceAt : {Γ : List (Ty K V)} → Choice Γ → WrittenRule → T (names (V := V)) Γ rule
  | _, κ, arrow l r => Arrow (l.instanceAt κ) (r.instanceAt κ)
  | _, κ, «variable» R => Variable (instanceAt κ.bound R)
  | _, κ, annotated A R => Annotated (A.instanceAt κ) (instanceAt κ.bound R)
  | _, κ, guarded t R => Guarded (t.instanceAt κ) (instanceAt κ.bound R)

theorem instanceAt_full : ∀ (R : RuleForm) {Γ : List (Ty K V)} (κ : Choice Γ), instanceAt κ (full R) = ruleAt κ R
  | .arrow p q, _, κ => congrArg₂ Arrow (DeduktiComputationSource.instanceAt_full p κ)
      (DeduktiComputationSource.instanceAt_full q κ)
  | .variable R, _, κ => congrArg Variable (instanceAt_full R κ.bound)
  | .guarded t R, _, κ => congrArg₂ Guarded (DeduktiComputationSource.instanceAt_full t κ) (instanceAt_full R κ.bound)

/-- **The rule `Q` completes the written rule `R`**: it is `R`, where the functions have got the types of their
variables. The types of the variables of the rule have been left out. -/
inductive Completes : WrittenRule → RuleForm → Prop
  | arrow {l r : Written} {p q : LF.Term} (left : DeduktiComputationSource.Completes l p)
      (right : DeduktiComputationSource.Completes r q) : Completes (.arrow l r) (.arrow p q)
  | «variable» {R : WrittenRule} {Q : RuleForm} (inner : Completes R Q) : Completes (.variable R) (.variable Q)
  | annotated (A : Written) {R : WrittenRule} {Q : RuleForm} (inner : Completes R Q) :
      Completes (.annotated A R) (.variable Q)
  | guarded {t : Written} {u : LF.Term} {R : WrittenRule} {Q : RuleForm}
      (place : DeduktiComputationSource.Completes t u) (inner : Completes R Q) :
      Completes (.guarded t R) (.guarded u Q)

/-- The operation with this name, in numbers. -/
local macro "head% " name:str : term => `(HeadCode.operation (evaluated% (operationNames.idxOf $name)) [])

/-- A written rule in numbers. -/
def tree (m : String → Nat) : WrittenRule → Tree
  | arrow l r => .node (head% "Arrow") (.cons 0 (l.tree m) (.cons 0 (r.tree m) .nil))
  | «variable» R => .node (head% "Variable") (.cons 1 (tree m R) .nil)
  | annotated A R => .node (head% "Annotated") (.cons 0 (A.tree m) (.cons 1 (tree m R) .nil))
  | guarded t R => .node (head% "Guarded") (.cons 0 (t.tree m) (.cons 1 (tree m R) .nil))

theorem treeOf_instanceAt (m : String → Nat) : ∀ (R : WrittenRule) {n : Nat}, R.WellScoped n →
    ∀ {Γ : List (Ty K V)} {κ : Choice Γ}, Variables κ n → treeOf m (R.instanceAt κ) = R.tree m
  | arrow l r, _, inside, Γ, κ, are => by
      rw [tree, ← DeduktiComputationSource.treeOf_instanceAt m l inside.1 are,
        ← DeduktiComputationSource.treeOf_instanceAt m r inside.2 are]
      kernel_rfl
  | «variable» R, _, inside, Γ, κ, are => by
      rw [tree, ← treeOf_instanceAt m R inside are.bound]
      kernel_rfl
  | annotated A R, _, inside, Γ, κ, are => by
      rw [tree, ← DeduktiComputationSource.treeOf_instanceAt m A inside.1 are,
        ← treeOf_instanceAt m R inside.2 are.bound]
      kernel_rfl
  | guarded t R, _, inside, Γ, κ, are => by
      rw [tree, ← DeduktiComputationSource.treeOf_instanceAt m t inside.1 are,
        ← treeOf_instanceAt m R inside.2 are.bound]
      kernel_rfl

/-- **If the tree of a rule completes the tree of a written rule, then the rule completes the written rule.** -/
theorem completes_of_trees {m : String → Nat} (apart : Function.Injective m) : ∀ {R : WrittenRule} {Q : RuleForm},
    Completed (R.tree m) ((full Q).tree m) → Completes R Q := by
  intro R
  induction R with
  | arrow l r =>
    intro Q completed
    cases Q with
    | arrow p q =>
      cases completed with | node _ inner =>
      cases inner with | cons _ first others =>
      cases others with | cons _ second _ =>
      exact .arrow (DeduktiComputationSource.completes_of_trees apart first)
        (DeduktiComputationSource.completes_of_trees apart second)
    | _ => cases completed
  | «variable» R ih =>
    intro Q completed
    cases Q with
    | «variable» Q =>
      cases completed with | node _ inner => cases inner with | cons _ first _ => exact .variable (ih first)
    | _ => cases completed
  | annotated A R ih =>
    intro Q completed
    cases Q with
    | «variable» Q =>
      cases completed with | rule _ inner => cases inner with | cons _ first _ => exact .annotated A (ih first)
    | _ => cases completed
  | guarded t R ih =>
    intro Q completed
    cases Q with
    | guarded u Q =>
      cases completed with | node _ inner =>
      cases inner with | cons _ place others =>
      cases others with | cons _ first _ =>
      exact .guarded (DeduktiComputationSource.completes_of_trees apart place) (ih first)
    | _ => cases completed
end WrittenRule

/-! ## Accepted rules -/

section
variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V))) (Θ : Theory) (static : String → Prop)

set_option smartUnfolding false in
/-- **The kernel has accepted the rule `Q`**: it is what the kernel answers for the rule `w` that the file writes, from
what the file may tell it of the signature `Θ` and of the constants `static`, which it declares as injective. -/
structure AcceptedRule (w : WrittenRule) (Q : RuleForm) : Prop where
  inScope : w.WellScoped 0
  closed : Q.WellScoped 0
  kept : AnswersWith kernel C (TellsForRules Θ static) ⟨[], [],
    keeps (w.instanceAt fun i => expression [] (.var i)) Nothing Nothing (ruleAt (fun i => expression [] (.var i)) Q)⟩
end

section
variable [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))} {Θ used : Theory}
  {static : String → Prop} {w : WrittenRule} {Q : RuleForm}

omit [DecidableEq V] in
set_option smartUnfolding false in
/-- What a file tells is never an answer. -/
theorem rules_tell_no_answer {ps : List (Query Judged (names (V := V)))} {q : Query Judged (names (V := V))}
    (told : TellsForRules Θ static ps q) : ¬ Concerns formers answers q := by
  cases told with
  | signature told here =>
    cases told with
    | claimless nothing => exact absurd here nothing
    | _ => exact Bool.eq_false_iff.mp (by kernel_rfl)
  | _ => exact Bool.eq_false_iff.mp (by kernel_rfl)

/-- **An accepted rule is the one in the file.** -/
theorem AcceptedRule.completes (accepted : AcceptedRule C Θ static w Q) : w.Completes Q := by
  obtain ⟨m, apart⟩ := exists_numbers
  have completed := completed_of_keeps (fun _ _ => rules_tell_no_answer) accepted.kept m
  have are : Variables (fun i => expression (V := V) [] (.var i)) 0 := variables_expression []
  have question := WrittenRule.treeOf_instanceAt m w accepted.inScope are
  have whole := WrittenRule.instanceAt_full Q fun i => expression (V := V) [] (.var i)
  have answer := (congrArg (treeOf m) whole.symm).trans
    (WrittenRule.treeOf_instanceAt m (.full Q) (WrittenRule.wellScoped_full accepted.closed) are)
  exact WrittenRule.completes_of_trees apart (cast (congrArg₂ Completed question answer) completed)

/-- An accepted rule keeps the types of every typing that has the laws. -/
theorem AcceptedRule.keeps (accepted : AcceptedRule C Θ static w Q) (L : RuleTypingLaws Θ used static)
    (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) (Δ : Ctx) (σ : Nat → LF.Term) {T : LF.Term}
    (entries : L.Entries Δ) (typed : L.Ty Δ (Dedukti.inst σ Q.toRule.lhs) T) :
    ∃ B, L.Ty Δ (Dedukti.inst σ Q.toRule.lhs) B ∧ L.Ty Δ (Dedukti.inst σ Q.toRule.rhs) B := by
  obtain ⟨τ, keeps⟩ := RuleValues.keeps_of_answer L bodies types accepted.kept
  exact (keeps Δ).toRule accepted.closed σ entries typed

/-- **A rule that the kernel accepts keeps types, if products and the constants that are declared as injective are
injective.** This is so for the typing in which types are only compared, in every later signature. -/
theorem AcceptedRule.keeps_up_to (accepted : AcceptedRule C Θ static w Q) (contained : Θ.Extends used)
    (bodies : used.ClosedBodies) (types : used.ClosedTypes) (products : used.InjectiveProducts)
    (applications : used.InjectiveApplications static) {Δ : Ctx} {σ : Nat → LF.Term} {T : LF.Term}
    (typed : HasTypeUpTo used Δ (Dedukti.inst σ Q.toRule.lhs) T) :
    HasTypeUpTo used Δ (Dedukti.inst σ Q.toRule.rhs) T := by
  obtain ⟨B, left, right⟩ := accepted.keeps (upToLaws contained bodies types products applications Δ)
    (fun c t found => bodies c t (contained.body c t found))
    (fun c A found => types c A (contained.constType c A found)) [] σ .nil (T := T) typed
  have left : HasTypeUpTo used Δ (Dedukti.inst σ Q.toRule.lhs) B := left
  have right : HasTypeUpTo used Δ (Dedukti.inst σ Q.toRule.rhs) B := right
  exact .conv right (left.unique bodies products typed)

/-- **A rule that the kernel accepts keeps the types of a later signature**, which is `LaterTheory`. -/
theorem AcceptedRule.keepsTypes (accepted : AcceptedRule C Θ static w Q) (bodies : Θ.ClosedBodies)
    (types : Θ.ClosedTypes) (later : LaterTheory Θ used) (applications : used.InjectiveApplications static)
    {c : String} (head : Dedukti.headConst Q.toRule.lhs = some c) :
    KeepsTypes LFProfile.standardLF used Q.toRule := by
  intro σ Δ T formed typed
  obtain ⟨B, ⟨B₁, left, first⟩, ⟨B₂, right, second⟩⟩ := accepted.keeps (later.laws formed applications) bodies types []
    σ .nil (T := T) ⟨T, typed, .refl _⟩
  have same : Conv Θ B₂ B₁ := .trans _ _ _ second (.symm _ _ first)
  obtain ⟨_, sorted⟩ := typed.formed_of_headConst later.bodies later.types later.signature formed
    (Dedukti.headConst_instantiate σ 0 head)
  exact .conv right (.trans _ _ _ (same.mono later.contained) (later.unique left typed)) sorted
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
