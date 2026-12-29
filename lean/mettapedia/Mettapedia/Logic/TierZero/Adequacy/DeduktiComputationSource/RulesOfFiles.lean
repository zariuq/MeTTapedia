module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.AcceptedRules
public import Mettapedia.GSLT.Dedukti.Strengthening
import all Init.Data.Repr

/-!
# Files whose rewrite rules the kernel has accepted

`Files.lean` says what the logic derives from the entries that the kernel has accepted, and it asks nothing of the
rewrite rules. This module says what the answers about the rules mean. The logic has no judgment for them: 93 of the 149
clauses of the page are theorems of the logic, and the 56 of `Rules` decide whether a rewrite rule may be taken. What
these 56 claim is said about the terms of the λΠ-calculus (`RuleValues`), and is proved there (`RuleInferences`).

* `Accepts.rules_keep_up_to`: if the kernel has accepted every rewrite rule of a file, each one from what the entries
  before it have told, and computing is confluent, then the rules keep the types of the typing `HasTypeUpTo`, in which
  types are only compared.
* `Accepts.rulesPreserveTypes`: they keep the types of the calculus if computing is confluent after every entry
  (`Computes`) and a variable that does not occur can be left out.
* `Accepts.rulesPreserveTypes_iff`: the last condition cannot be spared. It holds exactly if the rules keep types.

The kernel does not show that computing is confluent, and it does not say so. Without this a rule need not keep types,
even if the kernel has accepted every entry and every rule of the file. An example is a file with two rules for one
constant, `o --> arr n n` and `o --> arr m n`. The kernel takes `arr` as injective, because the file declares it without
`def`, and yet `arr n n` and `arr m n` are the same there. So it accepts the rule `app a b (lam c d f) x --> f x`. For
some variables `f` and `x` the term `app m n (lam n n f) x` has a type, and `f x` has none.

Nor is it enough that computing is confluent, if nobody has checked what stands before the rule. In the signature of
`UncheckedSignature` the type of `c` is defined as `(D → J) → (J → N) → N`, and `J` is not declared. Computing is
confluent there and products are injective. The kernel accepts the rule `c x y --> y (x d)`, and yet it does not keep
types: for some variables `v` and `w` the term `c v w` has the type `N`, and `w (v d)` has no type. This signature does
not come from a file that is accepted entry by entry. There the definition is refused, because `J` has no type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory LambdaPiModulo RewriteRule RuleForm StepsKeepTypes LaterTheory WellFormedCtx
  KeepsTypes HasType HasTypeUpTo Interpretation Reduces applications_of_undefined typePreservation)
open Mettapedia.Logic.Relation (Confluent)
open DeduktiLogicSource (declare New declare_extends)

variable {V : Type} [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))} {static : String → Prop}
  {ws : List WrittenEntry} {es : List Entry} {Θ Θ₀ : Theory} {I : Interpretation}

/-- **The signature that the entries of a file declare.** The last entry stands first. -/
def signatureOf : List Entry → Theory
  | [] => .empty
  | .constant c A :: es => declare (signatureOf es) c A none
  | .definition c A t :: es => declare (signatureOf es) c A (some t)
  | .statement c A _ :: es => declare (signatureOf es) c A none
  | .rules rs :: es => addRules (signatureOf es) rs

theorem Accepts.signature (accepts : Accepts C ws es Θ Θ₀ I) : signatureOf es = Θ := by
  induction accepts with
  | start => rfl
  | constant _ _ _ same => exact congrArg (declare · _ _ _) same
  | definition _ _ _ _ same => exact congrArg (declare · _ _ _) same
  | statement _ _ _ _ same => exact congrArg (declare · _ _ _) same
  | rules rs _ same => exact congrArg (addRules · rs) same

/-- The signature of an earlier part of a file is contained in the one of the file. -/
theorem Accepts.contains (accepts : Accepts C ws es Θ Θ₀ I) {es' : List Entry} (earlier : es' <:+ es) :
    (signatureOf es').Extends Θ := by
  have step {Θ' Θ'' : Theory} {e : Entry} {rest : List Entry} (whole : signatureOf (e :: rest) = Θ'')
      (larger : Θ'.Extends Θ'') (before : es' <:+ rest → (signatureOf es').Extends Θ') (earlier : es' <:+ e :: rest) :
      (signatureOf es').Extends Θ'' := by
    rcases List.suffix_cons_iff.mp earlier with rfl | earlier
    · exact whole ▸ .refl _
    · exact (before earlier).trans larger
  induction accepts with
  | start =>
    obtain rfl := List.suffix_nil.mp earlier
    exact .refl _
  | constant before new type ih =>
    exact step (Accepts.constant before new type).signature (declare_extends new) ih earlier
  | definition before new type term ih =>
    exact step (Accepts.definition before new type term).signature (declare_extends new) ih earlier
  | statement before new type term ih =>
    exact step (Accepts.statement before new type term).signature (declare_extends new) ih earlier
  | rules rs before ih =>
    exact step (Accepts.rules rs before).signature (addRules_extends _ rs) ih earlier

/-- Every rule of the signature stands in an entry of the file. -/
theorem entry_of_rule : ∀ {es : List Entry} {r : RewriteRule}, (signatureOf es).rule r →
    ∃ rs before, Entry.rules rs :: before <:+ es ∧ r ∈ rs := by
  intro es
  induction es with
  | nil => exact fun impossible => False.elim impossible
  | cons e es ih =>
    intro r member
    have further : (signatureOf es).rule r → ∃ rs before, Entry.rules rs :: before <:+ e :: es ∧ r ∈ rs := by
      intro member
      obtain ⟨rs, before, earlier, mem⟩ := ih member
      exact ⟨rs, before, earlier.trans (List.suffix_cons _ _), mem⟩
    cases e with
    | constant | definition | statement => exact further member
    | rules rs => exact member.elim further fun mem => ⟨rs, es, List.suffix_refl _, mem⟩

variable (C static es) in
/-- **The kernel has accepted every rewrite rule of a file**, each one from what the entries before it have told. -/
def AcceptsRules : Prop :=
  ∀ (rs : List RewriteRule) (before : List Entry), .rules rs :: before <:+ es → ∀ r ∈ rs,
    ∃ (w : WrittenRule) (Q : RuleForm), AcceptedRule C (signatureOf before) static w Q ∧ Q.toRule = r

theorem acceptsRules_nil : AcceptsRules C static [] := fun _ _ earlier => nomatch List.suffix_nil.mp earlier

/-- If the kernel has accepted the rules of a file, and the ones of one more entry, then it has accepted all of them. -/
theorem AcceptsRules.cons {e : Entry} (rules : AcceptsRules C static es)
    (here : ∀ rs, e = .rules rs → ∀ r ∈ rs, ∃ (w : WrittenRule) (Q : RuleForm),
      AcceptedRule C (signatureOf es) static w Q ∧ Q.toRule = r) : AcceptsRules C static (e :: es) := by
  intro rs before earlier r mem
  rcases List.suffix_cons_iff.mp earlier with same | earlier
  · obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact here rs rfl r mem
  · exact rules rs before earlier r mem

/-- **What is asked of a file whose rewrite rules are accepted.** The kernel does not show it. -/
structure Computes (static : String → Prop) (es : List Entry) : Prop where
  /-- At the head of every rule stands a constant. -/
  headed : (signatureOf es).Headed
  /-- The right side of a rule uses only variables of its left side. -/
  determined : (signatureOf es).Determined
  /-- The constants that the file declares as injective have no definition and no rules. -/
  undefined : ∀ c, static c → ¬ (signatureOf es).Defines c
  /-- After every entry computing is confluent. -/
  confluent : ∀ before, before <:+ es → Confluent (Dedukti.Step (signatureOf before))

/-- **The rewrite rules of a file keep the types that are only compared**, if the kernel has accepted each of them and
computing is confluent. -/
theorem Accepts.rules_keep_up_to (accepts : Accepts C ws es Θ Θ₀ I) (rules : AcceptsRules C static es)
    (confluent : Confluent (Dedukti.Step Θ)) (headed : Θ.Headed) (undefined : ∀ c, static c → ¬ Θ.Defines c)
    {r : RewriteRule} (member : Θ.rule r) {Δ : Ctx} {σ : Nat → LF.Term} {T : LF.Term}
    (typed : HasTypeUpTo Θ Δ (Dedukti.inst σ r.lhs) T) : HasTypeUpTo Θ Δ (Dedukti.inst σ r.rhs) T := by
  obtain ⟨rs, before, earlier, mem⟩ := entry_of_rule (es := es) (r := r) (accepts.signature ▸ member)
  obtain ⟨w, Q, accepted, rfl⟩ := rules rs before earlier r mem
  exact accepted.keeps_up_to (accepts.contains ((List.suffix_cons _ before).trans earlier)) accepts.rests.bodies
    accepts.rests.types (Θ.injectiveProducts confluent headed) (applications_of_undefined confluent headed undefined)
    typed

section
variable (accepts : Accepts C ws es Θ Θ₀ I) (computes : Computes static es)
include accepts computes

/-- **The rewrite rules of a file keep types if the kernel has accepted each of them**, and a variable that does not
occur can be left out in the signature of the file. -/
theorem Accepts.rulesPreserveTypes (rules : AcceptsRules C static es)
    (strengthens : Θ.Strengthens LFProfile.standardLF) : Θ.RulesPreserveTypes LFProfile.standardLF := by
  obtain rfl := accepts.signature
  have rests := accepts.rests
  have confluent := computes.confluent es (List.suffix_refl es)
  have kept : ∀ before, before <:+ es → ∀ r, (signatureOf before).rule r →
      KeepsTypes LFProfile.standardLF (signatureOf es) r := by
    intro before
    induction before with
    | nil => exact fun _ _ impossible => False.elim impossible
    | cons e before ih =>
      intro earlier r member
      have shorter : before <:+ es := (List.suffix_cons e before).trans earlier
      have ih := ih shorter
      cases e with
      | constant _ _ => exact ih r member
      | definition _ _ _ => exact ih r member
      | statement _ _ _ => exact ih r member
      | rules rs =>
        rcases member with member | member
        · exact ih r member
        obtain ⟨w, Q, accepted, rfl⟩ := rules rs before earlier r member
        have contained := accepts.contains shorter
        have later : LaterTheory (signatureOf before) (signatureOf es) :=
          { contained
            toldConfluent := computes.confluent before shorter
            determined := fun r member => computes.determined r (contained.rule r member)
            keeps := fun formed typed step => HasType.of_step contained confluent computes.headed rests.bodies
              rests.types rests.formed rests.defined ih formed typed step
            confluent
            headed := computes.headed
            bodies := rests.bodies
            types := rests.types
            signature := rests.formed
            strengthens }
        obtain ⟨c, head⟩ := computes.headed Q.toRule ((accepts.contains earlier).rule _ (.inr member))
        exact accepted.keepsTypes later.toldBodies (fun c A found => rests.types c A (contained.constType c A found))
          later (applications_of_undefined confluent computes.headed computes.undefined) head
  exact fun r σ Δ T member => kept es (List.suffix_refl es) r member σ Δ T

/-- **They keep types exactly if a variable that does not occur can be left out.** -/
theorem Accepts.rulesPreserveTypes_iff (rules : AcceptsRules C static es) :
    Θ.RulesPreserveTypes LFProfile.standardLF ↔ Θ.Strengthens LFProfile.standardLF := by
  refine ⟨fun keeps => ?_, accepts.rulesPreserveTypes computes rules⟩
  obtain rfl := accepts.signature
  have rests := accepts.rests
  have confluent := computes.confluent es (List.suffix_refl es)
  have steps : StepsKeepTypes (signatureOf es) (signatureOf es) :=
    { contained := .refl _
      toldConfluent := confluent
      determined := computes.determined
      keeps := fun formed typed step => typePreservation confluent computes.headed rests.bodies rests.types
        rests.formed rests.defined keeps formed typed step
      confluent
      headed := computes.headed
      bodies := rests.bodies
      types := rests.types
      signature := rests.formed }
  intro _ _ _ _ _ inserted formed typed
  exact steps.strengthens inserted formed typed

/-- **So a term keeps its type when it is computed.** -/
theorem Accepts.computed (rules : AcceptsRules C static es) (strengthens : Θ.Strengthens LFProfile.standardLF)
    {Δ : Ctx} {t u A : LF.Term} (formed : WellFormedCtx LFProfile.standardLF Θ Δ) (typed : LambdaPiModulo Θ Δ t A)
    (reduces : Reduces Θ t u) : LambdaPiModulo Θ Δ u A := by
  have same := accepts.signature
  exact (checked_of_accepts accepts).computed (same ▸ computes.headed)
    (same ▸ computes.confluent es (List.suffix_refl es)) (accepts.rulesPreserveTypes computes rules strengthens)
    formed typed reduces
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
