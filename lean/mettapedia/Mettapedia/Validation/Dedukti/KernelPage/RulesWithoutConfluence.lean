module

public import Mettapedia.Validation.Dedukti.KernelPage.RewriteRules
public meta import Mettapedia.Validation.Dedukti.KernelPage.RewriteRules
public import Mettapedia.GSLT.Dedukti.LeanMinusExplicit
import all Init.Data.Repr

/-!
# An accepted file that is not confluent

The types of this small language are the terms of `ty`, and `tm a` has the terms of the type `a`. The type `o` can be
computed in two ways.

    ty : Type.
    tm : ty -> Type.
    arr : ty -> ty -> ty.
    n : ty.
    m : ty.
    def o : ty.
    [] o --> arr n n
    [] o --> arr m n.
    lam : a : ty -> b : ty -> (tm a -> tm b) -> tm (arr a b).
    def app : a : ty -> b : ty -> tm (arr a b) -> tm a -> tm b.
    [a, b, c, d, f, x] app a b (lam c d f) x --> f x.

Dedukti's kernel page accepts the ten entries (`begun`) and each rewrite rule (`rules_accepted`). About the last rule it
argues like this: if the left side has a type, then `tm (arr c d)` and `tm (arr a b)` are the same, so `c` is `a` and
`d` is `b`, and `f x` has the type `tm b`. This needs that `arr` is injective, and here it is not: `arr n n` and
`arr m n` are both the same as `o`. For `x : tm m` and `f : tm n -> tm n` the left side `app m n (lam n n f) x` has a
type, and `f x` has none (`right_not_typed`). So the last rule does not keep types (`not_kept`), although every entry
has been checked. By `Accepts.rules_keep_up_to` this can only be because computing is not confluent (`not_confluent`).

With three more entries the page also accepts a term whose type is wrong once it has been computed (`wrong_type`): `t`
has the type `tm n`, it computes to `x`, and `x` does not have this type.

    x : tm m.
    def u : tm o := lam n n (y : tm n => y).
    def t : tm n := app m n u x.

If `o` has only its first rule, computing is confluent and all rules of the file keep types (`kept`). The page accepts
`x` and `u`, and nothing that the file may tell makes it accept `t` (`refused`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Validation.Dedukti.KernelPage

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Logic.TierZero.Adequacy
open DeduktiComputationSource
open DeduktiLogicSource (declare)
open Mettapedia.GSLT.Dedukti (Theory Conv KeepsTypes RuleForm RewriteRule HasType HasTypeUpTo PatternType TypedUnder
  EqualUnder Assumptions LambdaPiModulo WellFormedCtx Interpretation Reduces Step confluent_of_orthogonal
  orthogonal_of_check orthogonal_of_check_closed closedBodies_of_test normal_of_normalTest not_conv_of_normal
  wellScoped_of_test standardLF_rule)
open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open CodedDerivations
open FamilyFormation.WrittenOut (T noSorts)
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace RulesWithoutConfluence
open RewriteRules (told_used constant_told definable_told)
open scoped RewriteRules

/-! ## The file -/

abbrev ty : LF.Term := .con "ty"
abbrev n : LF.Term := .con "n"
abbrev m : LF.Term := .con "m"
abbrev o : LF.Term := .con "o"
/-- The terms of the type `a`. -/
abbrev tm (a : LF.Term) : LF.Term := .app (.con "tm") a
abbrev arr (a b : LF.Term) : LF.Term := .app (.app (.con "arr") a) b
abbrev lam (a b f : LF.Term) : LF.Term := .app (.app (.app (.con "lam") a) b) f
abbrev app (a b f x : LF.Term) : LF.Term := .app (.app (.app (.app (.con "app") a) b) f) x

/-- `a : ty -> b : ty -> (tm a -> tm b) -> tm (arr a b)` -/
abbrev lamType : LF.Term := .pi ty (.pi ty (.pi (.pi (tm (.var 1)) (tm (.var 1))) (tm (arr (.var 2) (.var 1)))))

/-- `a : ty -> b : ty -> tm (arr a b) -> tm a -> tm b` -/
abbrev appType : LF.Term := .pi ty (.pi ty (.pi (tm (arr (.var 1) (.var 0))) (.pi (tm (.var 2)) (tm (.var 2)))))

/-- `o --> arr p n` -/
def stands (p : String) : RuleForm := .arrow o (arr (.con p) n)

/-- `[a, b, c, d, f, x] app a b (lam c d f) x --> f x` -/
def beta : RuleForm := .variable (.variable (.variable (.variable (.variable (.variable (.arrow
  (app (.var 5) (.var 4) (lam (.var 3) (.var 2) (.var 1)) (.var 0)) (.app (.var 1) (.var 0))))))))

/-- The entries of the file, with the last one first. There is a rule for `o` for each of the constants `ps`. -/
def file (ps : List String) : List Entry := [
  .rules [beta.toRule],
  .constant "app" appType,
  .constant "lam" lamType,
  .rules (ps.map fun p => (stands p).toRule),
  .constant "o" ty,
  .constant "m" ty,
  .constant "n" ty,
  .constant "arr" (.pi ty (.pi ty ty)),
  .constant "tm" (.pi ty (.srt .type)),
  .constant "ty" (.srt .type)]

/-- `lam n n (y : tm n => y)` -/
abbrev identity : LF.Term := lam n n (.lam (tm n) (.var 0))

/-- `app m n u x` -/
abbrev applied : LF.Term := app m n (.con "u") (.con "x")

/-- The file with `x` and `u`. -/
def longer (ps : List String) : List Entry :=
  .definition "u" (tm o) identity :: .constant "x" (tm m) :: file ps

/-- The file with `x`, `u` and `t`. -/
def whole (ps : List String) : List Entry := .definition "t" (tm n) applied :: longer ps

/-- The signature of the file with both rules for `o`. -/
abbrev both : Theory := signatureOf (file ["n", "m"])

/-- The same with the three more entries. -/
abbrev bothWhole : Theory := signatureOf (whole ["n", "m"])

/-- The signature of the file with one rule for `o`. -/
abbrev single : Theory := signatureOf (file ["n"])

/-- The constants that the file declares without `def`. -/
abbrev static (c : String) : Prop := c ∈ ["ty", "tm", "arr", "n", "m", "lam"]

/-- Each rule of the file is one for `o`, or the last one. -/
theorem rule_cases {ps : List String} {r : RewriteRule} (member : (signatureOf (file ps)).rule r) :
    (∃ p ∈ ps, (stands p).toRule = r) ∨ r = beta.toRule := by
  rcases member with (impossible | mem) | mem
  · exact False.elim impossible
  · exact .inl (List.mem_map.mp mem)
  · exact .inr (List.mem_singleton.mp mem)

/-! ## The page accepts it -/

section
set_option smartUnfolding false
variable {C : GuardedPremises.Interpretation (names (V := Empty))} {Θ : Theory}

section
variable (τ : Parameter [] → Ty K Empty) {Γ : List (Ty K Empty)}

/-- `tm a` on the page, and the others. -/
abbrev tmAt (a : T (names (V := Empty)) Γ expr) := AppAt τ (constant "tm") a
@[inherit_doc tmAt] abbrev arrAt (a b : T (names (V := Empty)) Γ expr) := AppAt τ (AppAt τ (constant "arr") a) b
@[inherit_doc tmAt] abbrev lamAt (a b f : T (names (V := Empty)) Γ expr) :=
  AppAt τ (AppAt τ (AppAt τ (constant "lam") a) b) f
@[inherit_doc tmAt] abbrev appAt (a b f x : T (names (V := Empty)) Γ expr) :=
  AppAt τ (AppAt τ (AppAt τ (AppAt τ (constant "app") a) b) f) x

/-- The declared types on the page. -/
abbrev familyAt : T (names (V := Empty)) [] expr := PiAt τ (constant "ty") (sortAt τ (typeAt τ))
@[inherit_doc familyAt] abbrev operationAt : T (names (V := Empty)) [] expr :=
  PiAt τ (constant "ty") (PiAt τ (constant "ty") (constant "ty"))
@[inherit_doc familyAt] abbrev lamTypeAt : T (names (V := Empty)) [] expr :=
  PiAt τ (constant "ty") (PiAt τ (constant "ty") (PiAt τ
    (PiAt τ (tmAt τ (.var (.succ .zero))) (tmAt τ (.var (.succ .zero))))
    (tmAt τ (arrAt τ (.var (.succ (.succ .zero))) (.var (.succ .zero))))))
@[inherit_doc familyAt] abbrev appTypeAt : T (names (V := Empty)) [] expr :=
  PiAt τ (constant "ty") (PiAt τ (constant "ty") (PiAt τ (tmAt τ (arrAt τ (.var (.succ .zero)) (.var .zero)))
    (PiAt τ (tmAt τ (.var (.succ (.succ .zero)))) (tmAt τ (.var (.succ (.succ .zero)))))))

/-- The rules on the page. -/
abbrev standsAt (p : String) : T (names (V := Empty)) [] rule :=
  ArrowAt τ (constant "o") (arrAt τ (constant p) (constant "n"))
@[inherit_doc standsAt] abbrev betaAt : T (names (V := Empty)) [] rule :=
  VariableAt τ (VariableAt τ (VariableAt τ (VariableAt τ (VariableAt τ (VariableAt τ (ArrowAt τ
    (appAt τ (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ (.succ .zero)))))
      (lamAt τ (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.var .zero))
    (AppAt τ (.var (.succ .zero)) (.var .zero))))))))

/-- The two terms on the page. -/
abbrev identityAt : T (names (V := Empty)) [] expr :=
  lamAt τ (constant "n") (constant "n") (LamAt τ (tmAt τ (constant "n")) (.var .zero))
@[inherit_doc identityAt] abbrev appliedAt : T (names (V := Empty)) [] expr :=
  appAt τ (constant "m") (constant "n") (constant "u") (constant "x")
end

theorem lamType_written : instanceAt noVariables lamType = lamTypeAt noSorts := by kernel_rfl

theorem appType_written : instanceAt noVariables appType = appTypeAt noSorts := by kernel_rfl

/-- `o --> arr p n` -/
theorem stands_accepted {static : String → Prop} {p : String} (type : Θ.constType "o" = some ty)
    (operation : Θ.constType "arr" = some (.pi ty (.pi ty ty))) (first : Θ.constType p = some ty)
    (second : Θ.constType "n" = some ty) : AcceptedRule C Θ static (.full (stands p)) (stands p) where
  inScope := WrittenRule.wellScoped_full ⟨.con, .app (.app .con .con) .con⟩
  closed := ⟨.con, .app (.app .con .con) .con⟩
  kept := kernel! RewriteRules.answer (C := C) (tellsForRules_stable Θ static) (asked% "Stands") plain
    (kernel! (con "ty", con "arr", con "o", con p, con "n", ()))
    (fun τ => keepsAt τ (standsAt τ p) (NothingAt τ) (NothingAt τ) (standsAt τ p))
    (fun τ => [⟨[], [], definableAt τ (constant "o")⟩, ⟨[], [], declaresAt τ (constant "o") (constant "ty")⟩,
      ⟨[], [], declaresAt τ (constant "arr") (operationAt τ)⟩, ⟨[], [], declaresAt τ (constant p) (constant "ty")⟩,
      ⟨[], [], declaresAt τ (constant "n") (constant "ty")⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (definable_told "o") (forall_cons (constant_told type) (forall_cons (constant_told operation)
      (forall_cons (constant_told first) (forall_cons (constant_told second) forall_none)))))

/-- With this rule `o` is computed to `arr p n`. -/
theorem stands_used {p : String} (rule : Θ.rule (stands p).toRule) :
    Answered C Θ ⟨[], [], fires (constant "o") (arrAt noSorts (constant p) (constant "n"))⟩ :=
  used (.rewrite (premises := []) rule [] noVariables (fun _ mem => (List.not_mem_nil mem).elim)
    (.refl (constant "o")) (kernel! Follows.refl (Θ := .empty) (hs := [])
      (arrAt noSorts (constant p) (constant "n") : T (names (V := Empty)) [] expr))) forall_none

section
variable (family : Θ.constType "tm" = some (.pi ty (.srt .type)))
include family

/-- `tm c` -/
theorem terms_accepted {c : String} (known : Θ.constType c = some ty) :
    AcceptedType C Θ (.full (tm (.con c))) (tm (.con c)) :=
  type_written (.app .con .con) .type (kernel! answer (C := C) (Θ := Θ) (question% "Member") plain
    (kernel! (con "ty", con "tm", con c, ()))
    (fun τ => sortedAt τ (tmAt τ (constant c)) (tmAt τ (constant c)) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant "tm") (familyAt τ)⟩,
      ⟨[], [], declaresAt τ (constant c) (constant "ty")⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used family) (forall_cons (constant_used known) forall_none)))

section
variable (types : Θ.constType "ty" = some (.srt .type)) (operation : Θ.constType "arr" = some (.pi ty (.pi ty ty)))
include types operation

theorem lamType_accepted : AcceptedType C Θ (.full lamType) lamType :=
  type_written (wellScoped_of_test _ 0 (by decide)) .type (kernel! RewriteRules.answer (C := C) (tells_stable Θ)
    (asked% "CheckAbstraction") plain (kernel! (con "ty", con "tm", con "arr", ()))
    (fun τ => sortedAt τ (lamTypeAt τ) (lamTypeAt τ) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant "ty") (sortAt τ (typeAt τ))⟩,
      ⟨[], [], declaresAt τ (constant "tm") (familyAt τ)⟩, ⟨[], [], declaresAt τ (constant "arr") (operationAt τ)⟩])
    (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used types) (forall_cons (constant_used family) (forall_cons (constant_used operation)
      forall_none))))

theorem appType_accepted : AcceptedType C Θ (.full appType) appType :=
  type_written (wellScoped_of_test _ 0 (by decide)) .type (kernel! RewriteRules.answer (C := C) (tells_stable Θ)
    (asked% "CheckApplication") plain (kernel! (con "ty", con "tm", con "arr", ()))
    (fun τ => sortedAt τ (appTypeAt τ) (appTypeAt τ) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant "ty") (sortAt τ (typeAt τ))⟩,
      ⟨[], [], declaresAt τ (constant "tm") (familyAt τ)⟩, ⟨[], [], declaresAt τ (constant "arr") (operationAt τ)⟩])
    (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used types) (forall_cons (constant_used family) (forall_cons (constant_used operation)
      forall_none))))
end

/-- `[a, b, c, d, f, x] app a b (lam c d f) x --> f x` -/
theorem beta_accepted {static : String → Prop} (application : Θ.constType "app" = some appType)
    (abstraction : Θ.constType "lam" = some lamType) (first : static "tm") (second : static "arr") :
    AcceptedRule C Θ static (.full beta) beta where
  inScope := WrittenRule.wellScoped_full
    ⟨wellScoped_of_test _ 6 (by decide), wellScoped_of_test _ 6 (by decide)⟩
  closed := ⟨wellScoped_of_test _ 6 (by decide), wellScoped_of_test _ 6 (by decide)⟩
  kept := kernel! RewriteRules.answer (C := C) (tellsForRules_stable Θ static) (asked% "CheckBeta") plain
    (kernel! (con "ty", con "tm", con "arr", con "lam", con "app", ()))
    (fun τ => keepsAt τ (betaAt τ) (NothingAt τ) (NothingAt τ) (betaAt τ))
    (fun τ => [⟨[], [], definableAt τ (constant "app")⟩, ⟨[], [], declaresAt τ (constant "app") (appTypeAt τ)⟩,
      ⟨[], [], declaresAt τ (constant "lam") (lamTypeAt τ)⟩, ⟨[], [], declaresAt τ (constant "tm") (familyAt τ)⟩,
      ⟨[], [], injectiveAt τ (constant "tm")⟩, ⟨[], [], injectiveAt τ (constant "arr")⟩])
    (by kernel_rfl) (by kernel_rfl)
    (forall_cons (definable_told "app") (forall_cons (appType_written ▸ constant_told application)
      (forall_cons (lamType_written ▸ constant_told abstraction) (forall_cons (constant_told family)
        (forall_cons (told_used (.injective first [])) (forall_cons (told_used (.injective second [])) forall_none))))))

variable (sort : Θ.constType "n" = some ty)
include sort

/-- `lam n n (y : tm n => y) : tm o` -/
theorem identity_accepted (abstraction : Θ.constType "lam" = some lamType) (known : Θ.constType "o" = some ty)
    (rule : Θ.rule (stands "n").toRule) : AcceptedTerm C Θ (tm o) (.full identity) identity :=
  term_written (.app .con .con) (wellScoped_of_test _ 0 (by decide)) (kernel! RewriteRules.answer (C := C)
    (tells_stable Θ) (asked% "Identity") plain
    (kernel! (con "ty", con "tm", con "arr", con "n", con "o", con "lam", ()))
    (fun τ => checksAt τ (identityAt τ) (tmAt τ (constant "o")) (identityAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant "tm") (familyAt τ)⟩,
      ⟨[], [], declaresAt τ (constant "n") (constant "ty")⟩, ⟨[], [], declaresAt τ (constant "o") (constant "ty")⟩,
      ⟨[], [], firesAt τ (constant "o") (arrAt τ (constant "n") (constant "n"))⟩,
      ⟨[], [], declaresAt τ (constant "lam") (lamTypeAt τ)⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used family) (forall_cons (constant_used sort) (forall_cons (constant_used known)
      (forall_cons (stands_used rule) (forall_cons (lamType_written ▸ constant_used abstraction) forall_none))))))

/-- `app m n u x : tm n` -/
theorem applied_accepted (operation : Θ.constType "arr" = some (.pi ty (.pi ty ty)))
    (other : Θ.constType "m" = some ty) (application : Θ.constType "app" = some appType)
    (x : Θ.constType "x" = some (tm m)) (u : Θ.constType "u" = some (tm o)) (rule : Θ.rule (stands "m").toRule) :
    AcceptedTerm C Θ (tm n) (.full applied) applied :=
  term_written (.app .con .con) (wellScoped_of_test _ 0 (by decide)) (kernel! RewriteRules.answer (C := C)
    (tells_stable Θ) (asked% "Applied") plain
    (kernel! (con "ty", con "tm", con "arr", con "n", con "m", con "o", con "app", con "x", con "u", ()))
    (fun τ => checksAt τ (appliedAt τ) (tmAt τ (constant "n")) (appliedAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant "tm") (familyAt τ)⟩,
      ⟨[], [], declaresAt τ (constant "arr") (operationAt τ)⟩,
      ⟨[], [], declaresAt τ (constant "n") (constant "ty")⟩, ⟨[], [], declaresAt τ (constant "m") (constant "ty")⟩,
      ⟨[], [], firesAt τ (constant "o") (arrAt τ (constant "m") (constant "n"))⟩,
      ⟨[], [], declaresAt τ (constant "x") (tmAt τ (constant "m"))⟩,
      ⟨[], [], declaresAt τ (constant "u") (tmAt τ (constant "o"))⟩,
      ⟨[], [], declaresAt τ (constant "app") (appTypeAt τ)⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used family) (forall_cons (constant_used operation) (forall_cons (constant_used sort)
      (forall_cons (constant_used other) (forall_cons (stands_used rule) (forall_cons (constant_used x)
        (forall_cons (constant_used u) (forall_cons (appType_written ▸ constant_used application) forall_none)))))))))
end

/-- **The page accepts the entries of the file**, with one rule for `o` and with two. -/
theorem begun {ps : List String} (either : ps = ["n"] ∨ ps = ["n", "m"]) :
    ∃ Θ₀ I, Accepts C ((file ps).map Entry.written) (file ps) (signatureOf (file ps)) Θ₀ I := by
  have e := Accepts.constant (C := C) .start (Accepts.new (C := C) .start (by decide)) (c := "ty") type_accepted
  have e := e.constant (c := "tm") (e.new (by decide)) (family_accepted (c := "ty") rfl)
  have e := e.constant (c := "arr") (e.new (by decide)) (operation_accepted (c := "ty") rfl)
  have e := e.constant (c := "n") (e.new (by decide)) (known_accepted (c := "ty") rfl)
  have e := e.constant (c := "m") (e.new (by decide)) (known_accepted (c := "ty") rfl)
  have e := e.constant (c := "o") (e.new (by decide)) (known_accepted (c := "ty") rfl)
  rcases either with rfl | rfl
  · have e := e.rules [(stands "n").toRule]
    have e := e.constant (c := "lam") (e.new (by decide)) (lamType_accepted rfl rfl rfl)
    have e := e.constant (c := "app") (e.new (by decide)) (appType_accepted rfl rfl rfl)
    exact ⟨_, _, e.rules [beta.toRule]⟩
  · have e := e.rules [(stands "n").toRule, (stands "m").toRule]
    have e := e.constant (c := "lam") (e.new (by decide)) (lamType_accepted rfl rfl rfl)
    have e := e.constant (c := "app") (e.new (by decide)) (appType_accepted rfl rfl rfl)
    exact ⟨_, _, e.rules [beta.toRule]⟩

/-- **It accepts every rewrite rule**, each one from what stands before it. -/
theorem rules_accepted {ps : List String} (either : ps = ["n"] ∨ ps = ["n", "m"]) :
    AcceptsRules C static (file ps) := by
  have constant {es : List Entry} {c : String} {A : LF.Term} (rules : AcceptsRules C static es) :
      AcceptsRules C static (.constant c A :: es) := rules.cons fun _ same => nomatch same
  unfold file
  refine (constant (constant ((constant (constant (constant (constant (constant
    (constant acceptsRules_nil)))))).cons ?_))).cons ?_
  · intro rs same r mem
    obtain rfl := Entry.rules.inj same
    obtain ⟨p, member, rfl⟩ := List.mem_map.mp mem
    have which : p ∈ ["n", "m"] := by
      rcases either with rfl | rfl
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp member))
      · exact member
    rcases List.mem_cons.mp which with rfl | which
    · exact ⟨_, stands "n", stands_accepted rfl rfl rfl rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp which
      exact ⟨_, stands "m", stands_accepted rfl rfl rfl rfl, rfl⟩
  · intro rs same r mem
    obtain rfl := Entry.rules.inj same
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, beta, beta_accepted rfl rfl rfl (by decide) (by decide), rfl⟩

/-- It also accepts `x` and `u`. For `u` it uses the first rule of `o`. -/
theorem longer_accepted {ps : List String} (either : ps = ["n"] ∨ ps = ["n", "m"]) :
    ∃ Θ₀ I, Accepts C ((longer ps).map Entry.written) (longer ps) (signatureOf (longer ps)) Θ₀ I := by
  obtain ⟨_, _, e⟩ := begun (C := C) either
  have rule : (signatureOf (file ps)).rule (stands "n").toRule :=
    .inl (.inr (List.mem_map.mpr ⟨"n", by rcases either with rfl | rfl <;> decide, rfl⟩))
  have e := e.constant (c := "x") (e.new (by rcases either with rfl | rfl <;> decide))
    (terms_accepted rfl (c := "m") rfl)
  exact ⟨_, _, e.definition (c := "u") (e.new (by rcases either with rfl | rfl <;> decide))
    (terms_accepted rfl (c := "o") rfl) (identity_accepted rfl rfl rfl rfl rule)⟩

/-- **With two rules for `o` it accepts `t`.** Here it uses the second rule. -/
theorem whole_accepted :
    ∃ Θ₀ I, Accepts C ((whole ["n", "m"]).map Entry.written) (whole ["n", "m"]) bothWhole Θ₀ I := by
  obtain ⟨_, _, e⟩ := longer_accepted (C := C) (.inr rfl)
  have rule : (signatureOf (longer ["n", "m"])).rule (stands "m").toRule :=
    .inl (.inr (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ⟨_, _, e.definition (c := "t") (e.new (by decide)) (terms_accepted rfl (c := "n") rfl)
    (applied_accepted rfl rfl rfl rfl rfl rfl rfl rule)⟩
end

/-! ## Two types that are not the same -/

/-- `arr p q --> o` -/
def collapse : RewriteRule := ⟨arr (.var 1) (.var 0), o⟩

/-- A theory with more equations, in which `arr p q` is `o` for all `p` and `q`. There computing is confluent. -/
def wide : Theory := .ofSig [.defn "t" (tm n) applied, .defn "u" (tm o) identity] [collapse, beta.toRule]

theorem wide_orthogonal : wide.Orthogonal :=
  orthogonal_of_check_closed [collapse, beta.toRule] (fun _ member => member)
    (closedBodies_of_test _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)

theorem wide_products : wide.InjectiveProducts :=
  wide.injectiveProducts (confluent_of_orthogonal wide_orthogonal) wide_orthogonal.leftAlgebraic.headed

/-- `tm m` and `tm n` are not the same there. -/
theorem wide_apart : ¬ Conv wide (tm m) (tm n) := by
  let cover : wide.Cover := ⟨fun c => c = "tm" || c = "m" || c = "n", [collapse, beta.toRule], fun c rigid => by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at rigid
    rcases rigid with (rfl | rfl) | rfl <;> rfl, fun _ member => member⟩
  exact not_conv_of_normal (confluent_of_orthogonal wide_orthogonal)
    (normal_of_normalTest cover _ (by decide)) (normal_of_normalTest cover _ (by decide)) (by decide)

/-- **What the file computes is computed there**, up to conversion, also with the definitions of `u` and `t`. -/
theorem conv_wide {Θ : Theory} (rules : ∀ r, Θ.rule r → both.rule r)
    (bodies : ∀ c t, Θ.body c = some t → wide.body c = some t) {a b : LF.Term} (same : Conv Θ a b) : Conv wide a b := by
  have respects : Interpretation.id.Respects Θ wide :=
    { body := fun c t found => by
        rw [Interpretation.id_apply]
        exact .rel _ _ (Step.root (.delta (bodies c t found)))
      rule := fun r member σ => by
        rw [Interpretation.id_apply, Interpretation.id_apply]
        rcases rule_cases (rules r member) with ⟨p, _, rfl⟩ | rfl
        · exact .symm _ _ (Conv.rule (theory := wide) (rule := collapse) List.mem_cons_self
            fun | 0 => n | _ => .con p)
        · exact Conv.rule (theory := wide) (List.mem_cons_of_mem _ List.mem_cons_self) σ }
  have there := respects.conv same
  rwa [Interpretation.id_apply, Interpretation.id_apply] at there

/-- The file has no definitions, and with the three more entries it has the two that are also there. -/
theorem bodies_file (c : String) (t : LF.Term) (found : both.body c = some t) :
    wide.body c = some t := by
  have none : both.body c = none := by
    simp only [both, file, signatureOf, declare, addRules, Theory.empty, ite_self]
  exact nomatch none.symm.trans found

theorem bodies_whole (c : String) (t : LF.Term) (found : bothWhole.body c = some t) :
    wide.body c = some t := by
  have same : bothWhole.body c = wide.body c := by
    simp only [bothWhole, whole, longer, file, signatureOf, declare, addRules, Theory.empty, ite_self]
    rfl
  exact same ▸ found

/-! ## The last rule does not keep types -/

/-- Some terms of a file with these constants. -/
theorem some_typed {Θ : Theory} {Δ : Ctx} (family : Θ.constType "tm" = some (.pi ty (.srt .type)))
    (operation : Θ.constType "arr" = some (.pi ty (.pi ty ty))) {a b : LF.Term} (first : LambdaPiModulo Θ Δ a ty)
    (second : LambdaPiModulo Θ Δ b ty) :
    LambdaPiModulo Θ Δ (tm a) (.srt .type) ∧ LambdaPiModulo Θ Δ (arr a b) ty :=
  ⟨.app (bodyType := .srt .type) (.con family) first,
    .app (bodyType := ty) (.app (bodyType := .pi ty ty) (.con operation) first) second⟩

/-- Two variables: `x : tm m`, and behind it `f : tm n -> tm n`. -/
abbrev context : Ctx := [tm m, .pi (tm n) (tm n)]

/-- `a` is `m`, and `b`, `c` and `d` are `n`. -/
def chosen : Nat → LF.Term
  | 0 => .var 0
  | 1 => .var 1
  | 5 => m
  | _ => n

theorem context_formed : WellFormedCtx LFProfile.standardLF both context := by
  have terms {Δ : Ctx} {c : String} (known : both.constType c = some ty) :=
    (some_typed (Δ := Δ) (Θ := both) rfl rfl (.con known) (.con known)).1
  exact .cons (.cons .nil (.pi (terms (c := "n") rfl) (terms (c := "n") rfl) (standardLF_rule .type)))
    (terms (c := "m") rfl)

/-- **The left side has the type `tm n`**, since `tm (arr n n)` and `tm (arr m n)` are both the same as `tm o`. -/
theorem left_typed : LambdaPiModulo both context (Dedukti.inst chosen beta.toRule.lhs) (tm n) := by
  change LambdaPiModulo both context (app m n (lam n n (.var 1)) (.var 0)) (tm n)
  have known {c : String} (declared : both.constType c = some ty) :
      LambdaPiModulo both context (.con c) ty := .con declared
  have rule {p : String} (mem : p ∈ ["n", "m"]) : Conv both o (arr (.con p) n) :=
    Conv.rule (theory := both) (rule := (stands p).toRule) (.inl (.inr (List.mem_map.mpr ⟨p, mem, rfl⟩))) .var
  have same : Conv both (tm (arr n n)) (tm (arr m n)) :=
    Conv.app (.refl _) (.trans _ _ _ (.symm _ _ (rule (p := "n") (by decide))) (rule (p := "m") (by decide)))
  have formed := (some_typed (Θ := both) (Δ := context) rfl rfl
    (some_typed rfl rfl (known (c := "m") rfl) (known (c := "n") rfl)).2 (known (c := "n") rfl)).1
  have function : LambdaPiModulo both context (lam n n (.var 1)) (tm (arr n n)) :=
    .app (bodyType := tm (arr n n))
      (.app (bodyType := .pi (.pi (tm n) (tm (.var 1))) (tm (arr n (.var 1))))
        (.app (bodyType := .pi ty (.pi (.pi (tm (.var 1)) (tm (.var 1))) (tm (arr (.var 2) (.var 1)))))
          (.con rfl) (known (c := "n") rfl)) (known (c := "n") rfl)) (.var rfl)
  exact .app (bodyType := tm n) (.app (bodyType := .pi (tm m) (tm n))
    (.app (bodyType := .pi (tm (arr m (.var 0))) (.pi (tm m) (tm (.var 2))))
      (.app (bodyType := .pi ty (.pi (tm (arr (.var 1) (.var 0))) (.pi (tm (.var 2)) (tm (.var 2)))))
        (.con rfl) (known (c := "m") rfl)) (known (c := "n") rfl)) (.conv function same formed)) (.var rfl)

/-- **The right side has no type**, not even if types are only compared: the function wants a term of `tm n`, and it
gets one of `tm m`. -/
theorem right_not_typed (A : LF.Term) : ¬ HasTypeUpTo both context (Dedukti.inst chosen beta.toRule.rhs) A := by
  change ¬ HasTypeUpTo both context (.app (.var 1) (.var 0)) A
  intro typed
  obtain ⟨_, _, function, argument, _⟩ := typed.app_inv
  obtain ⟨_, found, first⟩ := function.var_inv
  obtain rfl := Option.some.inj (found.symm.trans (show _ = some (LF.Term.pi (tm n) (tm n)) from rfl))
  obtain ⟨_, found, second⟩ := argument.var_inv
  obtain rfl := Option.some.inj (found.symm.trans (show _ = some (tm m) from rfl))
  have there {a b : LF.Term} := conv_wide (a := a) (b := b) (fun _ => id) bodies_file
  exact wide_apart (.trans _ _ _ (there second) (.symm _ _ (wide_products (there first)).1))

/-- **The last rule does not keep types.** The page accepts it, and every entry before it. -/
theorem not_kept : ¬ KeepsTypes LFProfile.standardLF both beta.toRule := fun keeps =>
  right_not_typed _ (keeps chosen context _ context_formed left_typed).upTo

theorem undefined {ps : List String} (c : String) (declared : static c) : ¬ (signatureOf (file ps)).Defines c := by
  rintro (defined | ⟨r, member, head⟩)
  · refine defined ?_
    simp only [file, signatureOf, declare, addRules, Theory.empty, ite_self]
  · rcases rule_cases member with ⟨p, _, rfl⟩ | rfl
    · obtain rfl : "o" = c := Option.some.inj head
      exact absurd declared (by decide)
    · obtain rfl : "app" = c := Option.some.inj head
      exact absurd declared (by decide)

theorem headed {ps : List String} : (signatureOf (file ps)).Headed := fun r member => by
  rcases rule_cases member with ⟨p, _, rfl⟩ | rfl
  · exact ⟨"o", rfl⟩
  · exact ⟨"app", rfl⟩

/-- **So computing is not confluent in this file**: otherwise its accepted rules would keep types. -/
theorem not_confluent : ¬ Confluent (Step both) := fun confluent => by
  obtain ⟨C⟩ := exists_interpretation (names (V := Empty))
  obtain ⟨_, _, accepts⟩ := begun (C := C) (.inr rfl)
  exact right_not_typed _ (accepts.rules_keep_up_to (rules_accepted (.inr rfl)) confluent headed undefined
    (.inr List.mem_cons_self) left_typed.upTo)

/-! ## A term with a wrong type -/

/-- **The page accepts `t` with the type `tm n`, and `t` computes to `x`, which does not have this type.** -/
theorem wrong_type : LambdaPiModulo bothWhole [] (.con "t") (tm n) ∧ Reduces bothWhole (.con "t") (.con "x") ∧
    ¬ HasTypeUpTo bothWhole [] (.con "x") (tm n) := by
  refine ⟨.con rfl, ?_, fun typed => ?_⟩
  · have first : Step bothWhole (.con "t") applied := Step.root (.delta rfl)
    have second : Step bothWhole (.con "u") identity := Step.root (.delta rfl)
    have third : Step bothWhole (app m n identity (.con "x")) (.app (.lam (tm n) (.var 0)) (.con "x")) :=
      Step.root (.rule (theory := bothWhole) (rule := beta.toRule)
        (fun | 0 => .con "x" | 1 => .lam (tm n) (.var 0) | 5 => m | _ => n) (.inr List.mem_cons_self))
    exact .head first ((Reduces.app (Reduces.app .refl (.single second)) .refl).trans
      (.head third (.single (Step.root (.beta _ _ _)))))
  · obtain ⟨_, found, same⟩ := typed.con_inv
    obtain rfl := Option.some.inj (found.symm.trans (show _ = some (tm m) from rfl))
    exact wide_apart (conv_wide (Θ := bothWhole) (fun _ => id) bodies_whole same)

/-! ## The same file with one rule for `o` -/

theorem one_covered (r : RewriteRule) (member : single.rule r) : r ∈ [(stands "n").toRule, beta.toRule] := by
  rcases rule_cases member with ⟨p, mem, rfl⟩ | rfl
  · obtain rfl := List.mem_singleton.mp mem
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

theorem one_confluent : Confluent (Step single) :=
  confluent_of_orthogonal (orthogonal_of_check [(stands "n").toRule, beta.toRule] one_covered
    (fun c => by simp only [single, file, signatureOf, declare, addRules, Theory.empty, ite_self]) (by decide +kernel))

/-- What the left side of the last rule tells: the types of `x`, `b`, `a`, `f`, `d` and `c`, and an equation. -/
def told : Assumptions :=
  ⟨[(0, tm (.var 5)), (4, ty), (5, ty), (1, .pi (tm (.var 3)) (tm (.var 3))), (2, ty), (3, ty)],
    [(tm (arr (.var 3) (.var 2)), tm (arr (.var 5) (.var 4)))]⟩

theorem left_pattern {ps : List String} :
    PatternType LFProfile.standardLF (signatureOf (file ps)) beta.toRule.lhs (tm (.var 4)) told := by
  have a : PatternType LFProfile.standardLF (signatureOf (file ps)) (.app (.con "app") (.var 5))
      (.pi ty (.pi (tm (arr (.var 6) (.var 0))) (.pi (tm (.var 7)) (tm (.var 2))))) ⟨[(5, ty)], []⟩ :=
    .appVariable (body := .pi ty (.pi (tm (arr (.var 1) (.var 0))) (.pi (tm (.var 2)) (tm (.var 2))))) 5 (.con rfl)
  have b : PatternType LFProfile.standardLF (signatureOf (file ps)) (.app (.app (.con "app") (.var 5)) (.var 4))
      (.pi (tm (arr (.var 5) (.var 4))) (.pi (tm (.var 6)) (tm (.var 6)))) ⟨[(4, ty), (5, ty)], []⟩ :=
    .appVariable (body := .pi (tm (arr (.var 6) (.var 0))) (.pi (tm (.var 7)) (tm (.var 2)))) 4 a
  have c : PatternType LFProfile.standardLF (signatureOf (file ps)) (.app (.con "lam") (.var 3))
      (.pi ty (.pi (.pi (tm (.var 4)) (tm (.var 1))) (tm (arr (.var 5) (.var 1))))) ⟨[(3, ty)], []⟩ :=
    .appVariable (body := .pi ty (.pi (.pi (tm (.var 1)) (tm (.var 1))) (tm (arr (.var 2) (.var 1))))) 3 (.con rfl)
  have d : PatternType LFProfile.standardLF (signatureOf (file ps)) (.app (.app (.con "lam") (.var 3)) (.var 2))
      (.pi (.pi (tm (.var 3)) (tm (.var 3))) (tm (arr (.var 4) (.var 3)))) ⟨[(2, ty), (3, ty)], []⟩ :=
    .appVariable (body := .pi (.pi (tm (.var 4)) (tm (.var 1))) (tm (arr (.var 5) (.var 1)))) 2 c
  have f : PatternType LFProfile.standardLF (signatureOf (file ps)) (lam (.var 3) (.var 2) (.var 1))
      (tm (arr (.var 3) (.var 2))) ⟨[(1, .pi (tm (.var 3)) (tm (.var 3))), (2, ty), (3, ty)], []⟩ :=
    .appVariable (body := tm (arr (.var 4) (.var 3))) 1 d
  exact .appVariable (body := tm (.var 5)) 0 (.appPattern (body := .pi (tm (.var 6)) (tm (.var 6))) b f)

/-- **With one rule for `o` all rules of the file keep types.** The equation gives that `c` is `a` and `d` is `b`, since
`tm` and `arr` are injective. -/
theorem kept : single.RulesPreserveTypes LFProfile.standardLF := by
  obtain ⟨C⟩ := exists_interpretation (names (V := Empty))
  obtain ⟨_, _, accepts⟩ := begun (C := C) (.inl rfl)
  refine Dedukti.Theory.rulesPreserveTypes_of_typed one_confluent headed accepts.rests.bodies accepts.rests.types
    accepts.rests.formed fun r member => ?_
  rcases List.mem_cons.mp (one_covered r member) with rfl | mem
  · exact ⟨ty, _, .con rfl, .app (bodyType := ty) (.app (bodyType := .pi ty ty) (.con rfl) (.con rfl)) (.con rfl)⟩
  obtain rfl := List.mem_singleton.mp mem
  have equation : EqualUnder LFProfile.standardLF single told 0
      (tm (arr (.var 3) (.var 2))) (tm (arr (.var 5) (.var 4))) := .of_mem List.mem_cons_self
  have arrows := (equation.app_inv one_confluent headed rfl (undefined "tm" (by decide)) rfl
    (undefined "tm" (by decide))).2
  have parts := arrows.app_inv one_confluent headed rfl (undefined "arr" (by decide)) rfl
    (undefined "arr" (by decide))
  have first := (parts.1.app_inv one_confluent headed rfl (undefined "arr" (by decide)) rfl
    (undefined "arr" (by decide))).2
  have typed {i : Nat} {A : LF.Term} (mem : (i, A) ∈ told.types) : TypedUnder LFProfile.standardLF
      single told [] (.var (0 + i)) (LFTyping.lift 0 0 A) := .assumed (context := []) mem
  have c : TypedUnder LFProfile.standardLF single told [] (tm (.var 3)) (.srt .type) :=
    .app (bodyType := .srt .type) (.con rfl) (typed (i := 3) (A := ty) (by decide))
  have b : TypedUnder LFProfile.standardLF single told [] (tm (.var 4)) (.srt .type) :=
    .app (bodyType := .srt .type) (.con rfl) (typed (i := 4) (A := ty) (by decide))
  exact ⟨_, _, left_pattern, .conv (.app (bodyType := tm (.var 3))
    (typed (i := 1) (A := .pi (tm (.var 3)) (tm (.var 3))) (by decide))
    (.conv (typed (i := 0) (A := tm (.var 5)) (by decide)) (.app (.refl _) first.symm) c)) (.app (.refl _) parts.2) b⟩

/-- **And the page refuses `t`**, whatever the file tells: `u` has the type `tm o`, so it is a function on the terms of
`n`, and it is applied to `x : tm m`. -/
theorem refused {C : GuardedPremises.Interpretation (names (V := Empty))} (t : T (names (V := Empty)) [] expr) :
    ¬ Answered C (signatureOf (longer ["n"])) ⟨[], [], checks t (expression [] (tm n)) (expression [] applied)⟩ := by
  intro answered
  obtain ⟨_, _, accepts⟩ := longer_accepted (C := C) (.inl rfl)
  have rests := accepts.rests
  have orthogonal : (signatureOf (longer ["n"])).Orthogonal :=
    orthogonal_of_check_closed [(stands "n").toRule, beta.toRule] one_covered rests.bodies (by decide +kernel)
      (by decide +kernel)
  have confluent := confluent_of_orthogonal orthogonal
  have products : (signatureOf (longer ["n"])).InjectiveProducts :=
    Theory.injectiveProducts confluent orthogonal.leftAlgebraic.headed
  have typed := (typed_of_file (C := C) (told := Tells (signatureOf (longer ["n"]))) (Δ := []) (hs := []) (t := t)
    rests.bodies rests.types (fun _ _ => id) hasContext_nil trivial (u := applied) (A := tm n)
    (wellScoped_of_test _ 0 (by decide)) (.app .con .con) (kernel! answered)).upTo
  obtain ⟨_, _, function, _, _⟩ := typed.app_inv
  obtain ⟨_, _, inner, argument, _⟩ := function.app_inv
  obtain ⟨_, found, first⟩ := argument.con_inv
  obtain rfl := Option.some.inj (found.symm.trans (show _ = some (tm o) from rfl))
  have known : HasTypeUpTo (signatureOf (longer ["n"])) [] (.app (.app (.con "app") m) n)
      (.pi (tm (arr m n)) (.pi (tm m) (tm n))) :=
    .app (B := .pi (tm (arr m (.var 0))) (.pi (tm m) (tm (.var 2))))
      (.app (B := .pi ty (.pi (tm (arr (.var 1) (.var 0))) (.pi (tm (.var 2)) (tm (.var 2))))) (.con rfl) (.con rfl))
      (.con rfl)
  have second := (products (inner.unique rests.bodies products known)).1
  have computed : Conv (signatureOf (longer ["n"])) (tm o) (tm (arr n n)) := Conv.app (.refl _)
    (Conv.rule (theory := signatureOf (longer ["n"])) (rule := (stands "n").toRule)
      (.inl (.inr List.mem_cons_self)) .var)
  let cover : (signatureOf (longer ["n"])).Cover :=
    ⟨fun c => c = "tm" || c = "arr" || c = "m" || c = "n", [(stands "n").toRule, beta.toRule], fun c rigid => by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at rigid
      rcases rigid with ((rfl | rfl) | rfl) | rfl <;> rfl, one_covered⟩
  exact not_conv_of_normal confluent (normal_of_normalTest cover (tm (arr n n)) (by decide))
    (normal_of_normalTest cover (tm (arr m n)) (by decide)) (by decide)
    (.trans _ _ _ (.symm _ _ computed) (.trans _ _ _ first second))
end RulesWithoutConfluence

end Mettapedia.Validation.Dedukti.KernelPage
