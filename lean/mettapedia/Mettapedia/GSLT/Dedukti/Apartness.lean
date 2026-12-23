module

public import Mettapedia.GSLT.Dedukti.ConfluenceExamples
public import Mettapedia.Logic.Relation.NormalFormDecision

/-!
# Evidence that two terms are not convertible

A comparison of two terms modulo the rules of a theory answers "yes" with a common reduct.  This
module is about the answer "no".

A term is *root-stable* (`RootStable`) when none of its reducts is a redex at its root.  A
root-stable term keeps its outermost former under every reduction, and what remains is the reduction
of its parts.  Sorts, variables, products and abstractions are root-stable, and so is an undefined
constant or a variable with any number of arguments (`Neutral.rootStable`).

* `conv_app_iff`: two root-stable applications are convertible exactly when their functions and
  their arguments are.
* `Apart`: evidence that two terms are not convertible.  Reduce both to root-stable terms and find a
  difference at the root, or evidence for one pair of corresponding parts.
* `Apart.not_conv`: with confluence the evidence is right.
* `apart_iff_not_conv`: **for terms with normal forms the evidence always exists**, so a comparison
  that reduces far enough can justify each of its answers.

Root-stability is what makes the comparison of parts exact.  Below a defined constant a difference
between the arguments says nothing: with the rule `F x ⟶ c` the terms `F P` and `F Q` are
convertible, and `P` and `Q` are apart (`arguments_of_defined_head`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Sig lookupBody lift subst subst0)
open Mettapedia.GSLT.LanguageDef.LFContextualBetaEta (Context)
open Mettapedia.Logic.Relation (Confluent IsNormal IsNormalFormOf)

variable {theory : Theory}

/-! ## Root-stable terms -/

/-- **No reduct of the term is a redex at its root.** -/
def RootStable (theory : Theory) (term : Term) : Prop :=
  ∀ reduct, Reduces theory term reduct → ∀ next, ¬ RootStep theory reduct next

theorem RootStable.reduces {term reduct : Term} (stable : RootStable theory term)
    (steps : Reduces theory term reduct) : RootStable theory reduct :=
  fun further more => stable further (steps.trans more)

/-- A normal term is root-stable. -/
theorem rootStable_of_isNormal {term : Term} (normal : IsNormal (Step theory) term) :
    RootStable theory term := by
  intro reduct steps next root
  cases normal.reflTransGen_eq steps
  exact normal _ (Step.root root)

theorem rootStable_pi (headed : theory.Headed) (domain body : Term) :
    RootStable theory (.pi domain body) := by
  intro reduct steps next root
  obtain ⟨_, _, rfl, _, _⟩ := steps.pi_inv headed
  exact RootStep.not_pi headed root

/-- An abstraction reduces only to an abstraction, componentwise. -/
theorem Reduces.lam_inv (headed : theory.Headed) {domain body target : Term}
    (reduces : Reduces theory (.lam domain body) target) :
    ∃ domain' body', target = .lam domain' body' ∧ Reduces theory domain domain' ∧
      Reduces theory body body' := by
  induction reduces with
  | refl => exact ⟨domain, body, rfl, .refl, .refl⟩
  | tail _ step ih =>
      obtain ⟨domain', body', rfl, domains, bodies⟩ := ih
      rcases step.lam_inv with root | ⟨next, inner, rfl⟩ | ⟨next, inner, rfl⟩
      · exact (RootStep.not_lam headed root).elim
      · exact ⟨next, body', rfl, domains.tail inner, bodies⟩
      · exact ⟨domain', next, rfl, domains, bodies.tail inner⟩

theorem rootStable_lam (headed : theory.Headed) (domain body : Term) :
    RootStable theory (.lam domain body) := by
  intro reduct steps next root
  obtain ⟨_, _, rfl, _, _⟩ := Reduces.lam_inv headed steps
  exact RootStep.not_lam headed root

/-- A root-stable application reduces only to an application, componentwise. -/
theorem RootStable.app_inv {function argument target : Term}
    (stable : RootStable theory (.app function argument))
    (reduces : Reduces theory (.app function argument) target) :
    ∃ function' argument', target = .app function' argument' ∧ Reduces theory function function' ∧
      Reduces theory argument argument' := by
  induction reduces with
  | refl => exact ⟨function, argument, rfl, .refl, .refl⟩
  | tail before step ih =>
      obtain ⟨function', argument', rfl, functions, arguments⟩ := ih
      rcases step.app_inv with root | ⟨next, inner, rfl⟩ | ⟨next, inner, rfl⟩
      · exact (stable _ before _ root).elim
      · exact ⟨next, argument', rfl, functions.tail inner, arguments⟩
      · exact ⟨function', next, rfl, functions, arguments.tail inner⟩

/-- **A variable or an undefined constant with any number of arguments.** -/
inductive Neutral (theory : Theory) : Term → Prop where
  | var (index : Nat) : Neutral theory (.var index)
  | con {name : String} : ¬ theory.Defines name → Neutral theory (.con name)
  | app {function : Term} (argument : Term) :
      Neutral theory function → Neutral theory (.app function argument)

namespace Neutral

theorem not_rootStep (headed : theory.Headed) {term next : Term} (neutral : Neutral theory term) :
    ¬ RootStep theory term next := by
  intro step
  have undefined : ∀ {term : Term}, Neutral theory term →
      ∀ name, headConst term = some name → ¬ theory.Defines name := by
    intro term neutral
    induction neutral with
    | var _ => intro _ head; cases head
    | con undefined => intro _ head; cases head; exact undefined
    | app _ _ ih => exact ih
  rcases step.defines headed with ⟨domain, body, argument, rfl⟩ | ⟨name, head, defines⟩
  · cases neutral with
    | app _ function => cases function
  · exact undefined neutral name head defines

theorem step (headed : theory.Headed) {term next : Term} (neutral : Neutral theory term) :
    Step theory term next → Neutral theory next := by
  induction neutral generalizing next with
  | var index => intro step; exact (var_normal headed index _ step).elim
  | con undefined =>
      intro step
      exact ((Neutral.con undefined).not_rootStep headed step.con_inv).elim
  | app argument function ih =>
      intro step
      rcases step.app_inv with root | ⟨_, inner, rfl⟩ | ⟨_, _, rfl⟩
      · exact ((Neutral.app argument function).not_rootStep headed root).elim
      · exact .app _ (ih inner)
      · exact .app _ function

theorem rootStable (headed : theory.Headed) {term : Term} (neutral : Neutral theory term) :
    RootStable theory term := by
  intro reduct steps next
  have reached : Neutral theory reduct := by
    induction steps with
    | refl => exact neutral
    | tail _ step ih => exact ih.step headed step
  exact reached.not_rootStep headed

end Neutral

/-- **Two root-stable applications are convertible exactly when their parts are.** -/
theorem conv_app_iff (confluent : Confluent (Step theory))
    {function function' argument argument' : Term}
    (left : RootStable theory (.app function argument))
    (right : RootStable theory (.app function' argument')) :
    Conv theory (.app function argument) (.app function' argument') ↔
      Conv theory function function' ∧ Conv theory argument argument' := by
  refine ⟨fun convertible => ?_, fun parts => Conv.app parts.1 parts.2⟩
  obtain ⟨common, toCommon, toCommon'⟩ := (conv_iff_joinable confluent).mp convertible
  obtain ⟨_, _, rfl, functions, arguments⟩ := left.app_inv toCommon
  obtain ⟨_, _, same, functions', arguments'⟩ := right.app_inv toCommon'
  cases same
  exact ⟨.trans _ _ _ functions.conv (.symm _ _ functions'.conv),
    .trans _ _ _ arguments.conv (.symm _ _ arguments'.conv)⟩

/-- Under confluence, convertible abstractions have convertible parts. -/
theorem Conv.lam_injective (confluent : Confluent (Step theory)) (headed : theory.Headed)
    {domain domain' body body' : Term}
    (convertible : Conv theory (.lam domain body) (.lam domain' body')) :
    Conv theory domain domain' ∧ Conv theory body body' := by
  obtain ⟨common, toCommon, toCommon'⟩ := (conv_iff_joinable confluent).mp convertible
  obtain ⟨_, _, rfl, domains, bodies⟩ := Reduces.lam_inv headed toCommon
  obtain ⟨_, _, same, domains', bodies'⟩ := Reduces.lam_inv headed toCommon'
  cases same
  exact ⟨.trans _ _ _ domains.conv (.symm _ _ domains'.conv),
    .trans _ _ _ bodies.conv (.symm _ _ bodies'.conv)⟩

/-! ## The evidence -/

/-- The outermost former of a term. -/
inductive Former where
  | var (index : Nat)
  | srt (sort : Srt)
  | con (name : String)
  | pi
  | lam
  | app
  deriving DecidableEq, Repr

/-- The outermost former of a term. -/
def former : Term → Former
  | .var index => .var index
  | .srt sort => .srt sort
  | .con name => .con name
  | .pi _ _ => .pi
  | .lam _ _ => .lam
  | .app _ _ => .app

/-- A root-stable term keeps its outermost former. -/
theorem RootStable.former_eq (headed : theory.Headed) {term reduct : Term}
    (stable : RootStable theory term) (steps : Reduces theory term reduct) :
    former reduct = former term := by
  cases term with
  | var index => rw [(var_normal headed index).reflTransGen_eq steps]
  | srt sort => rw [(srt_normal headed sort).reflTransGen_eq steps]
  | con name =>
      have normal : IsNormal (Step theory) (.con name) := fun next step =>
        stable _ .refl next step.con_inv
      rw [normal.reflTransGen_eq steps]
  | pi _ _ => obtain ⟨_, _, rfl, _, _⟩ := steps.pi_inv headed; rfl
  | lam _ _ => obtain ⟨_, _, rfl, _, _⟩ := Reduces.lam_inv headed steps; rfl
  | app _ _ => obtain ⟨_, _, rfl, _, _⟩ := stable.app_inv steps; rfl

/-- **Evidence that two terms are not convertible.** -/
inductive Apart (theory : Theory) : Term → Term → Prop where
  /-- Reduce both terms. -/
  | reduce {first first' second second' : Term} : Reduces theory first first' →
      Reduces theory second second' → Apart theory first' second' → Apart theory first second
  /-- Two root-stable terms have different outermost formers. -/
  | root {first second : Term} : RootStable theory first → RootStable theory second →
      former first ≠ former second → Apart theory first second
  /-- Two root-stable applications differ in their functions. -/
  | function {function function' argument argument' : Term} :
      RootStable theory (.app function argument) → RootStable theory (.app function' argument') →
        Apart theory function function' →
          Apart theory (.app function argument) (.app function' argument')
  /-- Two root-stable applications differ in their arguments. -/
  | argument {function function' argument argument' : Term} :
      RootStable theory (.app function argument) → RootStable theory (.app function' argument') →
        Apart theory argument argument' →
          Apart theory (.app function argument) (.app function' argument')
  | piDomain {domain domain' body body' : Term} : Apart theory domain domain' →
      Apart theory (.pi domain body) (.pi domain' body')
  | piBody {domain domain' body body' : Term} : Apart theory body body' →
      Apart theory (.pi domain body) (.pi domain' body')
  | lamDomain {domain domain' body body' : Term} : Apart theory domain domain' →
      Apart theory (.lam domain body) (.lam domain' body')
  | lamBody {domain domain' body body' : Term} : Apart theory body body' →
      Apart theory (.lam domain body) (.lam domain' body')

/-- **With confluence, the evidence is right.** -/
theorem Apart.not_conv (confluent : Confluent (Step theory)) (headed : theory.Headed)
    {first second : Term} (apart : Apart theory first second) : ¬ Conv theory first second := by
  induction apart with
  | reduce toFirst toSecond _ ih =>
      exact fun convertible =>
        ih (.trans _ _ _ (.symm _ _ toFirst.conv) (.trans _ _ _ convertible toSecond.conv))
  | root left right distinct =>
      intro convertible
      obtain ⟨common, toCommon, toCommon'⟩ := (conv_iff_joinable confluent).mp convertible
      exact distinct
        ((left.former_eq headed toCommon).symm.trans (right.former_eq headed toCommon'))
  | function left right _ ih =>
      exact fun convertible => ih ((conv_app_iff confluent left right).mp convertible).1
  | argument left right _ ih =>
      exact fun convertible => ih ((conv_app_iff confluent left right).mp convertible).2
  | piDomain _ ih => exact fun same => ih (Conv.pi_injective confluent headed same).1
  | piBody _ ih => exact fun same => ih (Conv.pi_injective confluent headed same).2
  | lamDomain _ ih => exact fun same => ih (Conv.lam_injective confluent headed same).1
  | lamBody _ ih => exact fun same => ih (Conv.lam_injective confluent headed same).2

/-- Two different normal terms are apart. -/
theorem apart_of_isNormal {first : Term} : ∀ {second : Term}, IsNormal (Step theory) first →
    IsNormal (Step theory) second → first ≠ second → Apart theory first second := by
  have part : ∀ {term : Term} (context : Context), IsNormal (Step theory) (context.plug term) →
      IsNormal (Step theory) term := fun context normal next step => normal _ (step.plug context)
  have roots : ∀ {first second : Term}, IsNormal (Step theory) first →
      IsNormal (Step theory) second → former first ≠ former second → Apart theory first second :=
    fun left right => .root (rootStable_of_isNormal left) (rootStable_of_isNormal right)
  induction first with
  | var _ | srt _ | con _ =>
      intro second normal normal' distinct
      refine roots normal normal' fun same => distinct ?_
      cases second <;> simp_all [former]
  | pi domain body ihDomain ihBody =>
      intro second normal normal' distinct
      cases second with
      | pi domain' body' =>
          have bodies := ihBody (part (.piBody domain .hole) normal)
            (part (.piBody domain' .hole) normal')
          have domains := ihDomain (part (.piDomain .hole body) normal)
            (part (.piDomain .hole body') normal')
          by_cases same : domain = domain'
          · exact .piBody (bodies fun equal => distinct (by rw [same, equal]))
          · exact .piDomain (domains same)
      | _ => exact roots normal normal' (by simp [former])
  | lam domain body ihDomain ihBody =>
      intro second normal normal' distinct
      cases second with
      | lam domain' body' =>
          have bodies := ihBody (part (.lamBody domain .hole) normal)
            (part (.lamBody domain' .hole) normal')
          have domains := ihDomain (part (.lamDomain .hole body) normal)
            (part (.lamDomain .hole body') normal')
          by_cases same : domain = domain'
          · exact .lamBody (bodies fun equal => distinct (by rw [same, equal]))
          · exact .lamDomain (domains same)
      | _ => exact roots normal normal' (by simp [former])
  | app function argument ihFunction ihArgument =>
      intro second normal normal' distinct
      cases second with
      | app function' argument' =>
          have left := rootStable_of_isNormal normal
          have right := rootStable_of_isNormal normal'
          have arguments := ihArgument (part (.appArgument function .hole) normal)
            (part (.appArgument function' .hole) normal')
          have functions := ihFunction (part (.appFunction .hole argument) normal)
            (part (.appFunction .hole argument') normal')
          by_cases same : function = function'
          · exact .argument left right (arguments fun equal => distinct (by rw [same, equal]))
          · exact .function left right (functions same)
      | _ => exact roots normal normal' (by simp [former])

/-- **For terms with normal forms the evidence always exists**: they are apart exactly when they are
not convertible. -/
theorem apart_iff_not_conv (confluent : Confluent (Step theory)) (headed : theory.Headed)
    {first second : Term} (left : ∃ normal, IsNormalFormOf (Step theory) first normal)
    (right : ∃ normal, IsNormalFormOf (Step theory) second normal) :
    Apart theory first second ↔ ¬ Conv theory first second := by
  refine ⟨Apart.not_conv confluent headed, fun distinct => ?_⟩
  obtain ⟨normal, toNormal, isNormal⟩ := left
  obtain ⟨normal', toNormal', isNormal'⟩ := right
  refine .reduce toNormal toNormal' (apart_of_isNormal isNormal isNormal' ?_)
  rintro rfl
  exact distinct (.trans _ _ _ (Reduces.conv toNormal) (.symm _ _ (Reduces.conv toNormal')))

/-! ## Controls -/

namespace ApartnessControls

open Example ConfluenceExamples

/-- Without the rule `P ⟶ Q → Q`, the type `P` is apart from the product `Q → Q`. -/
theorem apart_without_rule : Apart withoutRule (.con "P") (.pi (.con "Q") (.con "Q")) :=
  .root (rootStable_of_isNormal P_normal) (rootStable_pi withoutRule_headed _ _) (by decide)

theorem not_conv_without_rule : ¬ Conv withoutRule (.con "P") (.pi (.con "Q") (.con "Q")) :=
  apart_without_rule.not_conv (confluent_of_orthogonal withoutRule_orthogonal) withoutRule_headed

/-- With the rule there is no evidence. -/
theorem not_apart_with_rule : ¬ Apart withRule (.con "P") (.pi (.con "Q") (.con "Q")) :=
  fun apart => apart.not_conv (confluent_of_orthogonal withRule_orthogonal)
    withRule_orthogonal.leftAlgebraic.headed conv_P

/-- `F x ⟶ c`. -/
def constantRule : RewriteRule := ⟨.app (.con "F") (.var 0), .con "c"⟩

/-- The theory with this rule alone. -/
def constantFunction : Theory := Theory.ofSig [] [constantRule]

theorem constantFunction_orthogonal : constantFunction.Orthogonal :=
  orthogonal_of_check [constantRule] (fun _ member => member) (fun _ => rfl) (by decide)

/-- **Below a defined constant a difference between the arguments says nothing**: `P` and `Q` are
apart, and `F P` and `F Q` are convertible. -/
theorem arguments_of_defined_head : Apart constantFunction (.con "P") (.con "Q") ∧
    Conv constantFunction (.app (.con "F") (.con "P")) (.app (.con "F") (.con "Q")) := by
  have reduce : ∀ term, Conv constantFunction (.app (.con "F") term) (.con "c") := fun term =>
    .rel _ _ (step_of_rule (rule := constantRule) (List.mem_singleton.mpr rfl) (fun _ => term)
      (by simp [constantRule]) (by simp [constantRule]))
  refine ⟨?_, .trans _ _ _ (reduce _) (.symm _ _ (reduce _))⟩
  have headed := constantFunction_orthogonal.leftAlgebraic.headed
  have undefined : ∀ name, name ≠ "F" → ¬ constantFunction.Defines name := by
    rintro name distinct (defined | ⟨rule, member, head⟩)
    · exact defined rfl
    · cases List.mem_singleton.mp member
      exact distinct (Option.some.inj head).symm
  exact .root ((Neutral.con (undefined "P" (by decide))).rootStable headed)
    ((Neutral.con (undefined "Q" (by decide))).rootStable headed) (by decide)

end ApartnessControls

end Mettapedia.GSLT.Dedukti
