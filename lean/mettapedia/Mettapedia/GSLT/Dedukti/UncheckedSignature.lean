module

public import Mettapedia.GSLT.Dedukti.LawsOfRuleTyping
public import Mettapedia.GSLT.Dedukti.LeanMinusExplicit
public import Mettapedia.GSLT.Dedukti.ConfluenceApplied

/-!
# A rewrite rule over a signature that was not checked

The constant `c` has the type `T`, and `T` stands for `(D → J) → (J → N) → N`. So in the rule `c x y --> y (x d)` the
variables have the types `D → J` and `J → N`, and both sides have the type `N`.

But nobody has declared `J`. The type `X` stands for `D → J` and the type `Y` for `J → N`. For variables `v : X` and
`w : Y` the left side `c v w` has the type `N` (`left_typed`), since `T` is convertible to the type `X → Y → N`. The
right side `w (v d)` has no type (`right_not_typed`), since the type of `v d` would have to be convertible to `J`, and
no type is (`not_convertible`). So the rule does not keep types (`not_kept`).

Here computing is confluent, products are injective, every declared type is a type, and the constant `c` has neither a
definition nor rules. What fails is that the definitions have their types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.UncheckedSignature

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst0 Ctx Sig lookupType lookupBody)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile)
open Mettapedia.Logic.Relation (Confluent)

/-- The types `D → J` and `J → N`. -/
abbrev first : Term := .pi (.con "D") (.con "J")
@[inherit_doc first] abbrev second : Term := .pi (.con "J") (.con "N")

/-- The declarations. The constant `J` is not among them. -/
def declarations : Sig := [
  .const "D" (.srt .type), .const "N" (.srt .type), .const "d" (.con "D"),
  .defn "X" (.srt .type) first, .defn "Y" (.srt .type) second,
  .defn "T" (.srt .type) (.pi first (.pi second (.con "N"))), .const "c" (.con "T")]

/-- Their signature. -/
def signature : Theory := .ofSig declarations []

/-- The rule `c x y --> y (x d)`. -/
def rule : RewriteRule :=
  ⟨.app (.app (.con "c") (.var 1)) (.var 0), .app (.var 0) (.app (.var 1) (.con "d"))⟩

/-! ## What the signature has -/

theorem closedBodies : signature.ClosedBodies := closedBodies_of_test [] (by decide +kernel)

theorem closedTypes : signature.ClosedTypes := closedTypes_of_test [] (by decide +kernel)

theorem orthogonal : signature.Orthogonal := ofSig_orthogonal closedBodies

theorem confluent : Confluent (Step signature) := confluent_of_orthogonal orthogonal

theorem headed : signature.Headed := fun _ none => absurd none List.not_mem_nil

theorem products : signature.InjectiveProducts := signature.injectiveProducts confluent headed

theorem undefined : ¬ signature.Defines "c" := by
  rintro (found | ⟨_, none, _⟩)
  · exact found rfl
  · exact absurd none List.not_mem_nil

/-- The declared types. -/
theorem declared {c : String} {A : Term} (found : signature.constType c = some A) :
    A = .srt .type ∨ A = .con "D" ∨ A = .con "T" := by
  change lookupType declarations c = some A at found
  simp only [declarations, lookupType] at found
  repeat' split at found
  all_goals first
    | exact .inl (Option.some.inj found).symm
    | exact .inr (.inl (Option.some.inj found).symm)
    | exact .inr (.inr (Option.some.inj found).symm)
    | exact nomatch found

/-- Every declared type is a type. -/
theorem formed : signature.FormedSignature LFProfile.standardLF := fun _ _ found => by
  rcases declared found with rfl | rfl | rfl
  · exact ⟨.kind, .sort rfl⟩
  · exact ⟨.type, .con rfl⟩
  · exact ⟨.type, .con rfl⟩

/-- The definitions stand for products. -/
theorem defined {c : String} {t : Term} (found : signature.body c = some t) : ∃ A B, t = .pi A B := by
  change lookupBody declarations c = some t at found
  simp only [declarations, lookupBody] at found
  repeat' split at found
  all_goals first
    | exact ⟨_, _, (Option.some.inj found).symm⟩
    | exact nomatch found

/-! ## No type is convertible to `J` -/

/-- The constant `J` occurs only inside of products. -/
inductive Hidden : Term → Prop
  | srt (s : Srt) : Hidden (.srt s)
  | var (i : Nat) : Hidden (.var i)
  | con {c : String} (other : c ≠ "J") : Hidden (.con c)
  | pi (A B : Term) : Hidden (.pi A B)
  | lam {A t : Term} (domain : Hidden A) (body : Hidden t) : Hidden (.lam A t)
  | app {f a : Term} (function : Hidden f) (argument : Hidden a) : Hidden (.app f a)

theorem Hidden.lift {t : Term} (hidden : Hidden t) : ∀ d c : Nat, Hidden (LFTyping.lift d c t) := by
  induction hidden with
  | srt s => exact fun _ _ => .srt s
  | var i => exact fun _ _ => .var _
  | con other => exact fun _ _ => .con other
  | pi A B => exact fun _ _ => .pi _ _
  | lam _ _ first second => exact fun d c => .lam (first d c) (second d (c + 1))
  | app _ _ first second => exact fun d c => .app (first d c) (second d c)

theorem Hidden.inst {t : Term} (hidden : Hidden t) :
    ∀ {σ : Nat → Term}, (∀ i, Hidden (σ i)) → Hidden (Dedukti.inst σ t) := by
  induction hidden with
  | srt s => exact fun _ => .srt s
  | var i => exact fun all => (inst_var _ i).symm ▸ all i
  | con other => exact fun _ => .con other
  | pi A B => exact fun _ => (inst_pi ..).symm ▸ .pi _ _
  | lam _ _ first second => exact fun all => (inst_lam ..).symm ▸ .lam (first all) (second fun
      | 0 => .var 0
      | i + 1 => (all i).lift 1 0)
  | app _ _ first second => exact fun all => (inst_app ..).symm ▸ .app (first all) (second all)

theorem Hidden.root {t u : Term} (hidden : Hidden t) (step : RootStep signature t u) : Hidden u := by
  cases step with
  | beta D b a =>
    cases hidden with
    | app function argument =>
      cases function with
      | lam _ body => exact subst0_eq_inst a b ▸ body.inst fun
          | 0 => argument
          | i + 1 => .var i
  | delta found =>
    obtain ⟨A, B, rfl⟩ := defined found
    exact .pi A B
  | rule _ none => exact absurd none List.not_mem_nil

/-- Computing does not bring it out. -/
theorem Hidden.step {t : Term} (hidden : Hidden t) : ∀ {u : Term}, Step signature t u → Hidden u := by
  induction hidden with
  | srt s => exact fun step => (Hidden.srt s).root step.srt_inv
  | var i => exact fun step => (Hidden.var i).root step.var_inv
  | con other => exact fun step => (Hidden.con other).root step.con_inv
  | pi A B =>
    intro _ step
    rcases step.pi_inv with here | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact (Hidden.pi A B).root here
    · exact .pi _ _
    · exact .pi _ _
  | lam domain body first second =>
    intro _ step
    rcases step.lam_inv with here | ⟨_, inner, rfl⟩ | ⟨_, inner, rfl⟩
    · exact (Hidden.lam domain body).root here
    · exact .lam (first inner) body
    · exact .lam domain (second inner)
  | app function argument first second =>
    intro _ step
    rcases step.app_inv with here | ⟨_, inner, rfl⟩ | ⟨_, inner, rfl⟩
    · exact (Hidden.app function argument).root here
    · exact .app (first inner) argument
    · exact .app function (second inner)

/-- It does not occur in a term that has a type. -/
theorem hidden_of_typed {Δ : Ctx} {t A : Term} (typed : LambdaPiModulo signature Δ t A) : Hidden t := by
  induction typed with
  | sort _ => exact .srt _
  | var _ => exact .var _
  | con found =>
    refine .con fun same => ?_
    subst same
    cases (show signature.constType "J" = none from rfl).symm.trans found
  | pi _ _ _ _ _ => exact .pi _ _
  | lam _ _ _ _ first _ third => exact .lam first third
  | app _ _ first second => exact .app first second
  | conv _ _ _ first _ => exact first

/-- **No type is convertible to `J`.** -/
theorem not_convertible {Δ : Ctx} {A B : Term} (typed : LambdaPiModulo signature Δ A B) :
    ¬ Conv signature A (.con "J") := by
  have stays {u : Term} (steps : Reduces signature (.con "J") u) : u = .con "J" := by
    induction steps with
    | refl => rfl
    | tail _ step ih =>
      subst ih
      rcases step.con_inv.con_inv with found | ⟨_, _, none, _⟩
      · cases (show signature.body "J" = none from rfl).symm.trans found
      · exact absurd none List.not_mem_nil
  have hidden {u : Term} (steps : Reduces signature A u) : Hidden u := by
    induction steps with
    | refl => exact hidden_of_typed typed
    | tail _ step ih => exact ih.step step
  intro same
  obtain ⟨u, left, right⟩ := (conv_iff_joinable_of_orthogonal orthogonal).mp same
  cases stays right ▸ hidden left with
  | con other => exact other rfl

/-! ## The rule -/

/-- Two variables of the types `X` and `Y`. -/
def context : Ctx := [.con "Y", .con "X"]

theorem context_formed : WellFormedCtx LFProfile.standardLF signature context :=
  .cons (.cons .nil (.con (type := .srt .type) rfl)) (.con (type := .srt .type) rfl)

/-- **The left side has the type `N`.** -/
theorem left_typed : LambdaPiModulo signature context rule.lhs (.con "N") := by
  have unfolds {c : String} {t : Term} (found : signature.body c = some t) : Conv signature (.con c) t :=
    .rel _ _ (.root (.delta found))
  have type {c : String} (known : signature.constType c = some (.srt .type)) (Δ : Ctx) :
      LambdaPiModulo signature Δ (.con c) (.srt .type) := .con known
  have same : Conv signature (.con "T") (.pi (.con "X") (.pi (.con "Y") (.con "N"))) :=
    .trans _ _ _ (unfolds (t := .pi first (.pi second (.con "N"))) rfl) (.symm _ _
      (Conv.pi (unfolds rfl) (Conv.pi (unfolds rfl) (.refl _))))
  have function : LambdaPiModulo signature context (.con "c") (.pi (.con "X") (.pi (.con "Y") (.con "N"))) :=
    .conv (.con rfl) same (.pi (type rfl _) (.pi (type rfl _) (type rfl _) (standardLF_rule .type))
      (standardLF_rule .type))
  have x : LambdaPiModulo signature context (.var 1) (.con "X") := .var rfl
  have y : LambdaPiModulo signature context (.var 0) (.con "Y") := .var rfl
  exact .app (.app function x) y

/-- **The right side has no type.** -/
theorem right_not_typed (A : Term) : ¬ LambdaPiModulo signature context rule.rhs A := by
  intro typed
  obtain ⟨A₁, B₁, function, argument, _⟩ := HasType.app_inv typed
  obtain ⟨_, found, same⟩ := function.var_inv
  obtain rfl := Option.some.inj (found.symm.trans (show _ = some (Term.con "Y") from rfl))
  have unfolded : Conv signature second (.pi A₁ B₁) :=
    .trans _ _ _ (.symm _ _ (.rel _ _ (.root (.delta rfl)))) same
  obtain ⟨_, sorted⟩ := argument.app_correct closedBodies closedTypes formed context_formed
  exact not_convertible sorted (.symm _ _ (products unfolded).1)

/-- **The rule does not keep types.** -/
theorem not_kept : ¬ KeepsTypes LFProfile.standardLF signature rule := fun keeps =>
  right_not_typed (.con "N") (by
    have typed := keeps .var context (.con "N") context_formed
    rw [inst_self, inst_self] at typed
    exact typed left_typed)

end Mettapedia.GSLT.Dedukti.UncheckedSignature
