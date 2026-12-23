module

public import Mettapedia.GSLT.Dedukti.Apartness
public import Mettapedia.GSLT.Dedukti.TypePreservation

/-!
# When a rewrite rule keeps types

Type preservation of the λΠ-calculus modulo rewriting rests on one obligation for each declared
rule: whenever an instance of the left side has a type, the same instance of the right side has that
type (`Theory.RulesPreserveTypes`). There are infinitely many instances. The criterion of this
module looks at the two sides once.

* **The left side** (`PatternType`). The declared types of the constants give a type to a pattern.
  On the way they tell what every instance with a type satisfies: a variable in an argument place
  has the domain of the function as its type, and where the argument is a pattern itself, its type
  and the domain are convertible. These facts are the `Assumptions`, and they hold at every
  instance that has a type (`PatternType.sound`). The pattern itself need not have a type: in
  `tail n (cons m x l)` the argument has the type `vec (s m)` where `vec (s n)` is expected, and the
  equation between the two is an assumption.
* **The right side** (`TypedUnder`) is typed in the usual way, except that a variable of the pattern
  has the type that is assumed for it, and that types may be exchanged when they are equal under the
  assumptions (`EqualUnder`). Every instance that satisfies the assumptions has the instance of the
  type (`TypedUnder.instantiate`).

**The criterion** (`keepsTypes_of_typed`): if the left side has a type under some assumptions, and
the right side has the same type under them, then the rule keeps types.

An assumed equation is between types, and what is needed is often an equation between their parts,
here `m = n`. It follows when both sides are headed by constants without a definition or a rule
(`EqualUnder.app_inv`). The controls use the rule `tail n (cons m x l) ⟶ l`: it keeps types while
`s` is such a constant, and with the additional rule `s n ⟶ z` it does not.

The first section completes the laws of simultaneous instantiation: it commutes with lifting, with
substitution, with a second instantiation and with reduction, and replacing one more variable gives
one instantiation again (`subst0_instantiate`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Sig sigT lift subst subst0 Ctx ctxLookup)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile ProductRule)
open Mettapedia.Logic.Relation (Confluent)

variable {profile : Profile} {theory : Theory}

/-! ## Laws of instantiation -/

theorem instantiate_lift (assignment : Nat → Term) (term : Term) :
    ∀ amount cutoff depth : Nat, cutoff ≤ depth →
      instantiate assignment (depth + amount) (lift amount cutoff term) =
        lift amount cutoff (instantiate assignment depth term) := by
  induction term with
  | var index =>
      intro amount cutoff depth ordered
      by_cases below : index < depth
      · by_cases first : index < cutoff
        · simp [lift, instantiate, below, first, show index < depth + amount by omega]
        · simp [lift, instantiate, below, first]
      · have merged := lift_lift_merge (assignment (index - depth)) amount depth cutoff 0 ordered
        rw [Nat.add_zero, Nat.add_comm amount] at merged
        simp [lift, instantiate, below, show ¬ index < cutoff by omega, merged,
          Nat.add_sub_add_right]
  | srt _ | con _ => intro _ _ _ _; rfl
  | pi _ _ ihDomain ihBody | lam _ _ ihDomain ihBody =>
      intro amount cutoff depth ordered
      have under := ihBody amount (cutoff + 1) (depth + 1) (by omega)
      rw [Nat.add_right_comm] at under
      simp [lift, instantiate, ihDomain amount cutoff depth ordered, under]
  | app _ _ ihFunction ihArgument =>
      intro amount cutoff depth ordered
      simp [lift, instantiate, ihFunction amount cutoff depth ordered,
        ihArgument amount cutoff depth ordered]

theorem instantiate_subst (assignment : Nat → Term) (term : Term) :
    ∀ (target depth : Nat) (replacement : Term), target ≤ depth →
      instantiate assignment depth (subst target replacement term) =
        subst target (instantiate assignment depth replacement)
          (instantiate assignment (depth + 1) term) := by
  induction term with
  | var index =>
      intro target depth replacement ordered
      by_cases same : index = target
      · simp [subst, instantiate, same, show target < depth + 1 by omega]
      · by_cases above : target < index
        · by_cases below : index < depth + 1
          · simp [subst, instantiate, same, above, below, show index - 1 < depth by omega]
          · have skipped := subst_lift_above (assignment (index - (depth + 1))) target (depth + 1) 0
              (instantiate assignment depth replacement) (by omega)
            rw [Nat.add_zero, Nat.add_sub_cancel] at skipped
            simp [subst, instantiate, same, above, below, skipped,
              show ¬ index - 1 < depth by omega,
              show index - 1 - depth = index - (depth + 1) by omega]
        · simp [subst, instantiate, same, above, show index < depth by omega,
            show index < depth + 1 by omega]
  | srt _ | con _ => intro _ _ _ _; rfl
  | pi _ _ ihDomain ihBody | lam _ _ ihDomain ihBody =>
      intro target depth replacement ordered
      have under := ihBody (target + 1) (depth + 1) (lift 1 0 replacement) (by omega)
      rw [instantiate_lift assignment replacement 1 0 depth (Nat.zero_le _)] at under
      simp [subst, instantiate, ihDomain target depth replacement ordered, under]
  | app _ _ ihFunction ihArgument =>
      intro target depth replacement ordered
      simp [subst, instantiate, ihFunction target depth replacement ordered,
        ihArgument target depth replacement ordered]

theorem instantiate_subst0 (assignment : Nat → Term) (depth : Nat) (argument body : Term) :
    instantiate assignment depth (subst0 argument body) =
      subst0 (instantiate assignment depth argument) (instantiate assignment (depth + 1) body) :=
  instantiate_subst assignment body 0 depth argument (Nat.zero_le _)

/-- Two successive instantiations are one. -/
theorem instantiate_instantiate (outer inner : Nat → Term) (term : Term) : ∀ depth under : Nat,
    instantiate outer (depth + under) (instantiate inner under term) =
      instantiate (fun index => instantiate outer depth (inner index)) under term := by
  induction term with
  | var index =>
      intro depth under
      by_cases below : index < under
      · simp [instantiate, below, show index < depth + under by omega]
      · simp only [instantiate, below, ite_false]
        exact instantiate_lift outer (inner (index - under)) under 0 depth (Nat.zero_le _)
  | srt _ | con _ => intro _ _; rfl
  | pi _ _ ihDomain ihBody | lam _ _ ihDomain ihBody =>
      intro depth under
      simp only [instantiate, ihDomain depth under, ← ihBody depth (under + 1), Nat.add_assoc]
  | app _ _ ihFunction ihArgument =>
      intro depth under
      simp only [instantiate, ihFunction depth under, ihArgument depth under]

/-- An assignment with a new first value. -/
def consAssignment (first : Term) (rest : Nat → Term) : Nat → Term
  | 0 => first
  | index + 1 => rest index

theorem subst_instantiate_succ (first : Term) (rest : Nat → Term) (term : Term) : ∀ depth : Nat,
    subst depth (lift depth 0 first) (instantiate rest (depth + 1) term) =
      instantiate (consAssignment first rest) depth term := by
  induction term with
  | var index =>
    intro depth
    rcases Nat.lt_trichotomy index depth with below | rfl | above
    · simp [instantiate, subst, below, show index < depth + 1 by omega, show index ≠ depth by omega,
        show ¬ depth < index by omega]
    · simp [instantiate, subst, consAssignment]
    · obtain ⟨more, rfl⟩ : ∃ more, index = depth + 1 + more := ⟨index - (depth + 1), by omega⟩
      have skipped := subst_lift_above (rest more) depth (depth + 1) 0 (lift depth 0 first) (Nat.lt_succ_self _)
      rw [Nat.add_zero, Nat.add_sub_cancel] at skipped
      simp [instantiate, show ¬ depth + 1 + more < depth by omega, skipped,
        show depth + 1 + more - depth = more + 1 by omega, consAssignment]
  | srt _ => exact fun _ => rfl
  | con _ => exact fun _ => rfl
  | pi _ _ domain body | lam _ _ domain body =>
    intro depth
    have under := body (depth + 1)
    simp only [instantiate, subst, domain depth, lift_lift_same, Nat.add_comm 1 depth, under]
  | app _ _ function argument => exact fun depth => congrArg₂ Term.app (function depth) (argument depth)

/-- Instantiating below a binder and then replacing the bound variable is one instantiation. -/
theorem subst0_instantiate (first : Term) (rest : Nat → Term) (term : Term) :
    subst0 first (instantiate rest 1 term) = inst (consAssignment first rest) term := by
  have h := subst_instantiate_succ first rest term 0
  rwa [lift_zero] at h

/-- The new first value is not used by a term that does not mention the first variable. -/
theorem inst_cons_lift (first : Term) (rest : Nat → Term) (term : Term) :
    inst (consAssignment first rest) (lift 1 0 term) = inst rest term := by
  rw [← subst0_instantiate]
  exact (congrArg (subst0 first) (instantiate_lift rest term 1 0 0 (Nat.le_refl 0))).trans (subst_lift_cancel _ 0 first)

theorem instantiate_self (term : Term) : ∀ depth : Nat, instantiate Term.var depth term = term := by
  induction term with
  | var index =>
    intro depth
    by_cases below : index < depth
    · simp [instantiate, below]
    · simp [instantiate, below, lift, show index - depth + depth = index by omega]
  | srt _ => exact fun _ => rfl
  | con _ => exact fun _ => rfl
  | pi _ _ domain body => exact fun depth => congrArg₂ Term.pi (domain depth) (body (depth + 1))
  | lam _ _ domain body => exact fun depth => congrArg₂ Term.lam (domain depth) (body (depth + 1))
  | app _ _ function argument => exact fun depth => congrArg₂ Term.app (function depth) (argument depth)

theorem RootStep.instantiate (closed : theory.ClosedBodies) {source target : Term}
    (step : RootStep theory source target) (assignment : Nat → Term) (depth : Nat) :
    RootStep theory (Dedukti.instantiate assignment depth source)
      (Dedukti.instantiate assignment depth target) := by
  cases step with
  | beta => rw [instantiate_subst0]; exact .beta _ _ _
  | delta defined =>
      rw [instantiate_of_wellScoped (closed _ _ defined) _ (Nat.zero_le _)]
      exact .delta defined
  | rule inner member =>
      rw [← Nat.add_zero depth, instantiate_instantiate, instantiate_instantiate]
      exact .rule _ member

/-- **A step is stable under instantiation.** -/
theorem Step.instantiate (closed : theory.ClosedBodies) (assignment : Nat → Term)
    {source target : Term} (step : Step theory source target) : ∀ depth : Nat,
      Step theory (Dedukti.instantiate assignment depth source)
        (Dedukti.instantiate assignment depth target) := by
  cases step with
  | @inContext context _ _ root =>
      induction context with
      | hole => intro depth; exact Step.root (root.instantiate closed assignment depth)
      | piDomain _ _ ih => intro depth; exact (ih depth).plug (.piDomain .hole _)
      | piBody _ _ ih => intro depth; exact (ih (depth + 1)).plug (.piBody _ .hole)
      | lamDomain _ _ ih => intro depth; exact (ih depth).plug (.lamDomain .hole _)
      | lamBody _ _ ih => intro depth; exact (ih (depth + 1)).plug (.lamBody _ .hole)
      | appFunction _ _ ih => intro depth; exact (ih depth).plug (.appFunction .hole _)
      | appArgument _ _ ih => intro depth; exact (ih depth).plug (.appArgument _ .hole)

/-- **Conversion is stable under instantiation.** -/
theorem Conv.instantiate (closed : theory.ClosedBodies) (assignment : Nat → Term) (depth : Nat)
    {source target : Term} (convertible : Conv theory source target) :
    Conv theory (Dedukti.instantiate assignment depth source)
      (Dedukti.instantiate assignment depth target) := by
  induction convertible with
  | rel _ _ step => exact .rel _ _ (step.instantiate closed assignment depth)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ihFirst ihSecond => exact .trans _ _ _ ihFirst ihSecond

/-! ## Assumptions about the variables of a pattern -/

/-- Types for some of the variables of a pattern, and equations between terms over them. -/
structure Assumptions where
  types : List (Nat × Term) := []
  equations : List (Term × Term) := []

/-- The terms assigned to the variables satisfy the assumptions. -/
structure Assumptions.Holds (profile : Profile) (theory : Theory) (assumed : Assumptions)
    (context : Ctx) (assignment : Nat → Term) : Prop where
  types : ∀ entry ∈ assumed.types,
    HasType profile theory context (assignment entry.1) (inst assignment entry.2)
  equations : ∀ entry ∈ assumed.equations,
    Conv theory (inst assignment entry.1) (inst assignment entry.2)

/-- **Equal under the assumptions**, below `depth` further binders: convertible at every assignment
that satisfies them. -/
def EqualUnder (profile : Profile) (theory : Theory) (assumed : Assumptions) (depth : Nat)
    (first second : Term) : Prop :=
  ∀ (context : Ctx) (assignment : Nat → Term), assumed.Holds profile theory context assignment →
    Conv theory (instantiate assignment depth first) (instantiate assignment depth second)

namespace EqualUnder

variable {assumed : Assumptions} {depth : Nat}

theorem of_conv (closed : theory.ClosedBodies) {first second : Term}
    (convertible : Conv theory first second) :
    EqualUnder profile theory assumed depth first second :=
  fun _ assignment _ => convertible.instantiate closed assignment depth

theorem of_mem {first second : Term} (member : (first, second) ∈ assumed.equations) :
    EqualUnder profile theory assumed 0 first second :=
  fun _ _ holds => holds.equations _ member

theorem refl (term : Term) : EqualUnder profile theory assumed depth term term :=
  fun _ _ _ => .refl _

theorem symm {first second : Term} (same : EqualUnder profile theory assumed depth first second) :
    EqualUnder profile theory assumed depth second first :=
  fun context assignment holds => .symm _ _ (same context assignment holds)

theorem trans {first second third : Term}
    (left : EqualUnder profile theory assumed depth first second)
    (right : EqualUnder profile theory assumed depth second third) :
    EqualUnder profile theory assumed depth first third :=
  fun context assignment holds =>
    .trans _ _ _ (left context assignment holds) (right context assignment holds)

theorem pi {domain domain' body body' : Term}
    (domains : EqualUnder profile theory assumed depth domain domain')
    (bodies : EqualUnder profile theory assumed (depth + 1) body body') :
    EqualUnder profile theory assumed depth (.pi domain body) (.pi domain' body') :=
  fun context assignment holds =>
    Conv.pi (domains context assignment holds) (bodies context assignment holds)

theorem lam {domain domain' body body' : Term}
    (domains : EqualUnder profile theory assumed depth domain domain')
    (bodies : EqualUnder profile theory assumed (depth + 1) body body') :
    EqualUnder profile theory assumed depth (.lam domain body) (.lam domain' body') :=
  fun context assignment holds =>
    Conv.lam (domains context assignment holds) (bodies context assignment holds)

theorem app {function function' argument argument' : Term}
    (functions : EqualUnder profile theory assumed depth function function')
    (arguments : EqualUnder profile theory assumed depth argument argument') :
    EqualUnder profile theory assumed depth (.app function argument) (.app function' argument') :=
  fun context assignment holds =>
    Conv.app (functions context assignment holds) (arguments context assignment holds)

/-- **Equal applications have equal parts** when both are headed by constants without a definition
or a rule. -/
theorem app_inv (confluent : Confluent (Step theory)) (headed : theory.Headed)
    {function function' argument argument' : Term} {name name' : String}
    (same : EqualUnder profile theory assumed depth (.app function argument)
      (.app function' argument'))
    (left : headConst function = some name) (undefined : ¬ theory.Defines name)
    (right : headConst function' = some name') (undefined' : ¬ theory.Defines name') :
    EqualUnder profile theory assumed depth function function' ∧
      EqualUnder profile theory assumed depth argument argument' := by
  have neutral : ∀ {name : String}, ¬ theory.Defines name → ∀ {term : Term},
      headConst term = some name → Neutral theory term := by
    intro name undefined term
    induction term with
    | con _ => intro head; cases head; exact .con undefined
    | app _ argument ih _ => intro head; exact .app argument (ih head)
    | _ => intro head; cases head
  have parts (context : Ctx) (assignment : Nat → Term)
      (holds : assumed.Holds profile theory context assignment) :=
    (conv_app_iff confluent
      ((neutral undefined (headConst_instantiate assignment depth left)).app _ |>.rootStable headed)
      ((neutral undefined' (headConst_instantiate assignment depth right)).app _
        |>.rootStable headed)).mp (same context assignment holds)
  exact ⟨fun context assignment holds => (parts context assignment holds).1,
    fun context assignment holds => (parts context assignment holds).2⟩

end EqualUnder

/-! ## Typing under the assumptions -/

/-- **Typing under assumptions.** The variables beyond the local context are the variables of the
pattern. -/
inductive TypedUnder (profile : Profile) (theory : Theory) (assumed : Assumptions) :
    Ctx → Term → Term → Prop where
  | assumed {context : Ctx} {index : Nat} {type : Term} : (index, type) ∈ assumed.types →
      TypedUnder profile theory assumed context (.var (context.length + index))
        (lift context.length 0 type)
  | sort {context : Ctx} {source target : Srt} : profile.sortAxiom source = some target →
      TypedUnder profile theory assumed context (.srt source) (.srt target)
  | var {context : Ctx} {index : Nat} {type : Term} : ctxLookup context index = some type →
      TypedUnder profile theory assumed context (.var index) type
  | con {context : Ctx} {name : String} {type : Term} : theory.constType name = some type →
      TypedUnder profile theory assumed context (.con name) type
  | pi {context : Ctx} {domain body : Term} {domainSort codomainSort resultSort : Srt} :
      TypedUnder profile theory assumed context domain (.srt domainSort) →
      TypedUnder profile theory assumed (domain :: context) body (.srt codomainSort) →
      (⟨domainSort, codomainSort, resultSort⟩ : ProductRule) ∈ profile.products →
      TypedUnder profile theory assumed context (.pi domain body) (.srt resultSort)
  | lam {context : Ctx} {domain body bodyType : Term} {domainSort codomainSort resultSort : Srt} :
      TypedUnder profile theory assumed context domain (.srt domainSort) →
      TypedUnder profile theory assumed (domain :: context) bodyType (.srt codomainSort) →
      (⟨domainSort, codomainSort, resultSort⟩ : ProductRule) ∈ profile.products →
      TypedUnder profile theory assumed (domain :: context) body bodyType →
      TypedUnder profile theory assumed context (.lam domain body) (.pi domain bodyType)
  | app {context : Ctx} {function argument domain bodyType : Term} :
      TypedUnder profile theory assumed context function (.pi domain bodyType) →
      TypedUnder profile theory assumed context argument domain →
      TypedUnder profile theory assumed context (.app function argument) (subst0 argument bodyType)
  | conv {context : Ctx} {term source target : Term} {sort : Srt} :
      TypedUnder profile theory assumed context term source →
      EqualUnder profile theory assumed context.length source target →
      TypedUnder profile theory assumed context target (.srt sort) →
      TypedUnder profile theory assumed context term target

/-- Instantiate the entries of a local context, each below the entries behind it. -/
def instCtx (assignment : Nat → Term) : Ctx → Ctx
  | [] => []
  | head :: tail => instantiate assignment tail.length head :: instCtx assignment tail

@[simp] theorem instCtx_length (assignment : Nat → Term) (context : Ctx) :
    (instCtx assignment context).length = context.length := by
  induction context with
  | nil => rfl
  | cons _ _ ih => simp [instCtx, ih]

theorem ctxLookup_instCtx (assignment : Nat → Term) (back : Ctx) {front : Ctx} :
    ∀ {index : Nat} {type : Term}, ctxLookup front index = some type →
      index < front.length ∧ ctxLookup (instCtx assignment front ++ back) index =
        some (instantiate assignment front.length type) := by
  induction front with
  | nil => intro _ _ found; simp [ctxLookup, LFTyping.ctxLookupAux] at found
  | cons head tail ih =>
      intro index type found
      cases index with
      | zero =>
          have same : lift 1 0 head = type := by
            simpa [ctxLookup, LFTyping.ctxLookupAux] using found
          subst same
          rw [List.length_cons, instantiate_lift assignment head 1 0 _ (Nat.zero_le _)]
          simp [instCtx, ctxLookup, LFTyping.ctxLookupAux]
      | succ index =>
          rw [ctxLookup_cons_succ] at found
          obtain ⟨inner, foundInner, rfl⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨below, looked⟩ := ih foundInner
          refine ⟨Nat.succ_lt_succ below, ?_⟩
          rw [instCtx, List.cons_append, ctxLookup_cons_succ, looked, List.length_cons,
            instantiate_lift assignment inner 1 0 _ (Nat.zero_le _), Option.map_some]

/-- **Instances of a term typed under assumptions are typed**, for every assignment that satisfies
the assumptions. -/
theorem TypedUnder.instantiate (closedBodies : theory.ClosedBodies)
    (closedTypes : theory.ClosedTypes) {assumed : Assumptions} {back : Ctx}
    {assignment : Nat → Term} (holds : assumed.Holds profile theory back assignment) {context : Ctx}
    {term type : Term} (typed : TypedUnder profile theory assumed context term type) :
    HasType profile theory (instCtx assignment context ++ back)
      (Dedukti.instantiate assignment context.length term)
      (Dedukti.instantiate assignment context.length type) := by
  induction typed with
  | @assumed context index type member =>
      have weakened := (holds.types _ member).weaken_many closedBodies closedTypes
        (instCtx assignment context)
      have moved := instantiate_lift assignment type context.length 0 0 (Nat.le_refl _)
      rw [instCtx_length, ← moved, Nat.zero_add] at weakened
      simpa [Dedukti.instantiate] using weakened
  | sort axiomHolds => exact .sort axiomHolds
  | var found =>
      obtain ⟨below, looked⟩ := ctxLookup_instCtx assignment back found
      simp only [Dedukti.instantiate, below, ite_true]
      exact .var looked
  | con declared =>
      rw [instantiate_of_wellScoped (closedTypes _ _ declared) _ (Nat.zero_le _)]
      exact .con declared
  | pi _ _ rule ihDomain ihBody => exact .pi ihDomain ihBody rule
  | lam _ _ rule _ ihDomain ihBodyType ihBody => exact .lam ihDomain ihBodyType rule ihBody
  | app _ _ ihFunction ihArgument =>
      rw [instantiate_subst0]
      exact .app ihFunction ihArgument
  | conv _ same _ ihTerm ihTarget => exact .conv ihTerm (same back assignment holds) ihTarget

/-! ## The type of a pattern -/

/-- **The type of a pattern, and what an instance with a type tells about its variables.** The
patterns are the constants, the sorts, and applications to a variable or to a pattern. -/
inductive PatternType (profile : Profile) (theory : Theory) : Term → Term → Assumptions → Prop where
  | con {name : String} {type : Term} : theory.constType name = some type →
      PatternType profile theory (.con name) type {}
  | sort {source target : Srt} : profile.sortAxiom source = some target →
      PatternType profile theory (.srt source) (.srt target) {}
  | appVariable {function domain body : Term} {assumed : Assumptions} (index : Nat) :
      PatternType profile theory function (.pi domain body) assumed →
      PatternType profile theory (.app function (.var index)) (subst0 (.var index) body)
        ⟨(index, domain) :: assumed.types, assumed.equations⟩
  | appPattern {function domain body argument type : Term} {assumed assumed' : Assumptions} :
      PatternType profile theory function (.pi domain body) assumed →
      PatternType profile theory argument type assumed' →
      PatternType profile theory (.app function argument) (subst0 argument body)
        ⟨assumed.types ++ assumed'.types,
          (type, domain) :: (assumed.equations ++ assumed'.equations)⟩
  | conv {pattern source target : Term} {assumed : Assumptions} {sort : Srt} :
      PatternType profile theory pattern source assumed →
      EqualUnder profile theory assumed 0 source target →
      TypedUnder profile theory assumed [] target (.srt sort) →
      PatternType profile theory pattern target assumed

/-- **Every instance of the pattern that has a type satisfies the assumptions**, and it has the
instance of the type of the pattern. -/
theorem PatternType.sound (confluent : Confluent (Step theory)) (headed : theory.Headed)
    (closedBodies : theory.ClosedBodies) (closedTypes : theory.ClosedTypes)
    (signature : theory.FormedSignature profile) {pattern type : Term} {assumed : Assumptions}
    (inferred : PatternType profile theory pattern type assumed) {context : Ctx}
    (wellFormed : WellFormedCtx profile theory context) {assignment : Nat → Term} :
    ∀ {actual : Term}, HasType profile theory context (inst assignment pattern) actual →
      assumed.Holds profile theory context assignment ∧
        HasType profile theory context (inst assignment pattern) (inst assignment type) ∧
          Conv theory (inst assignment type) actual := by
  have nothing : Assumptions.Holds profile theory {} context assignment :=
    ⟨fun _ member => (nomatch member), fun _ member => (nomatch member)⟩
  have formed {function domain body : Term} (typed : HasType profile theory context function
      (.pi domain body)) : ∃ sort, HasType profile theory context domain (.srt sort) := by
    rcases typed.correct closedBodies closedTypes signature wellFormed with
      ⟨_, same, _⟩ | ⟨_, above⟩
    · cases same
    · obtain ⟨sort, _, _, domainTyped, _⟩ := above.pi_inv
      exact ⟨sort, domainTyped⟩
  induction inferred with
  | con declared =>
      intro actual typed
      obtain ⟨_, found, convertible⟩ := typed.con_inv
      cases found.symm.trans declared
      rw [Closed.inst (closedTypes _ _ declared)]
      exact ⟨nothing, .con declared, convertible⟩
  | sort axiomHolds =>
      intro actual typed
      obtain ⟨_, found, convertible⟩ := typed.sort_inv
      cases found.symm.trans axiomHolds
      exact ⟨nothing, .sort axiomHolds, convertible⟩
  | @appVariable function domain body assumed index _ ih =>
      intro actual typed
      obtain ⟨_, _, functionTyped, argumentTyped, result⟩ := typed.app_inv
      obtain ⟨holds, function', products⟩ := ih functionTyped
      obtain ⟨domains, bodies⟩ := Conv.pi_injective confluent headed products
      obtain ⟨_, domainTyped⟩ := formed function'
      have argument' : HasType profile theory context (inst assignment (.var index))
          (inst assignment domain) := .conv argumentTyped (.symm _ _ domains) domainTyped
      rw [show inst assignment (subst0 (.var index) body) = _ from instantiate_subst0 _ _ _ _]
      refine ⟨⟨fun entry member => ?_, holds.equations⟩, .app function' argument',
        .trans _ _ _ (bodies.subst closedBodies 0 _) result⟩
      rcases List.mem_cons.mp member with rfl | member
      · simpa using argument'
      · exact holds.types _ member
  | @appPattern function domain body argument type assumed assumed' _ _ ihFunction ihArgument =>
      intro actual typed
      obtain ⟨_, _, functionTyped, argumentTyped, result⟩ := typed.app_inv
      obtain ⟨holds, function', products⟩ := ihFunction functionTyped
      obtain ⟨holds', argument', types⟩ := ihArgument argumentTyped
      obtain ⟨domains, bodies⟩ := Conv.pi_injective confluent headed products
      obtain ⟨_, domainTyped⟩ := formed function'
      have equal := Relation.EqvGen.trans _ _ _ types (.symm _ _ domains)
      rw [show inst assignment (subst0 argument body) = _ from instantiate_subst0 _ _ _ _]
      refine ⟨⟨fun entry member => ?_, fun entry member => ?_⟩,
        .app function' (.conv argument' equal domainTyped),
        .trans _ _ _ (bodies.subst closedBodies 0 _) result⟩
      · exact (List.mem_append.mp member).elim (holds.types _) (holds'.types _)
      · rcases List.mem_cons.mp member with rfl | member
        · exact equal
        · exact (List.mem_append.mp member).elim (holds.equations _) (holds'.equations _)
  | conv _ same target ih =>
      intro actual typed
      obtain ⟨holds, typed', convertible⟩ := ih typed
      have equal := same context assignment holds
      exact ⟨holds, .conv typed' equal (target.instantiate closedBodies closedTypes holds),
        .trans _ _ _ (.symm _ _ equal) convertible⟩

/-! ## The criterion -/

/-- Every type of a term that is headed by a constant is a type itself, never a top sort. -/
theorem HasType.formed_of_headConst (closedBodies : theory.ClosedBodies)
    (closedTypes : theory.ClosedTypes) (signature : theory.FormedSignature profile) {context : Ctx}
    (wellFormed : WellFormedCtx profile theory context) {term type : Term} {name : String}
    (head : headConst term = some name) (typed : HasType profile theory context term type) :
    ∃ sort, HasType profile theory context type (.srt sort) := by
  cases term with
  | con _ =>
      rcases typed.con_cases with declared | formed
      · obtain ⟨sort, formed⟩ := signature _ _ declared
        have weakened := formed.weaken_many closedBodies closedTypes context
        rw [List.append_nil, (closedTypes _ _ declared).lift] at weakened
        exact ⟨sort, weakened⟩
      · exact formed
  | app _ _ => exact typed.app_correct closedBodies closedTypes signature wellFormed
  | _ => cases head

/-- Whenever an instance of the left side has a type, the instance of the right side has it. -/
def KeepsTypes (profile : Profile) (theory : Theory) (rule : RewriteRule) : Prop :=
  ∀ (assignment : Nat → Term) (context : Ctx) (type : Term), WellFormedCtx profile theory context →
    HasType profile theory context (inst assignment rule.lhs) type →
      HasType profile theory context (inst assignment rule.rhs) type

/-- **A rule keeps types if its right side has the type of its left side**, under the assumptions
that the left side gives. -/
theorem keepsTypes_of_typed (confluent : Confluent (Step theory)) (headed : theory.Headed)
    (closedBodies : theory.ClosedBodies) (closedTypes : theory.ClosedTypes)
    (signature : theory.FormedSignature profile) {rule : RewriteRule} {name : String}
    (head : headConst rule.lhs = some name) {type : Term} {assumed : Assumptions}
    (left : PatternType profile theory rule.lhs type assumed)
    (right : TypedUnder profile theory assumed [] rule.rhs type) :
    KeepsTypes profile theory rule := by
  intro assignment context actual wellFormed typed
  obtain ⟨holds, typed', convertible⟩ :=
    left.sound confluent headed closedBodies closedTypes signature wellFormed typed
  obtain ⟨_, formed⟩ := typed.formed_of_headConst closedBodies closedTypes signature wellFormed
    (headConst_instantiate assignment 0 head)
  exact .conv (right.instantiate closedBodies closedTypes holds) convertible formed

/-- **The rules of a theory keep types** if each of them passes the criterion. -/
theorem Theory.rulesPreserveTypes_of_typed (confluent : Confluent (Step theory))
    (headed : theory.Headed) (closedBodies : theory.ClosedBodies)
    (closedTypes : theory.ClosedTypes) (signature : theory.FormedSignature profile)
    (each : ∀ rule, theory.rule rule → ∃ type assumed,
      PatternType profile theory rule.lhs type assumed ∧
        TypedUnder profile theory assumed [] rule.rhs type) :
    theory.RulesPreserveTypes profile := by
  intro rule assignment context type member wellFormed typed
  obtain ⟨_, _, left, right⟩ := each rule member
  obtain ⟨_, head⟩ := headed rule member
  exact keepsTypes_of_typed confluent headed closedBodies closedTypes signature head left right
    assignment context type wellFormed typed

/-! ## Controls: the tail of a vector -/

namespace VectorControls

abbrev nat : Term := .con "nat"
abbrev elt : Term := .con "elt"
abbrev zero : Term := .con "z"
abbrev succ (number : Term) : Term := .app (.con "s") number
abbrev vec (number : Term) : Term := .app (.con "vec") number
abbrev cons (number first rest : Term) : Term :=
  .app (.app (.app (.con "cons") number) first) rest
abbrev tail (number vector : Term) : Term := .app (.app (.con "tail") number) vector

/-- Vectors over the type `elt`, indexed by their length: `cons : Π m. elt → vec m → vec (s m)` and
`tail : Π n. vec (s n) → vec n`. -/
def signature : Sig :=
  [.const "nat" (.srt .type), .const "elt" (.srt .type), .const "z" nat, .const "s" (.pi nat nat),
    .const "vec" (.pi nat (.srt .type)), .const "nil" (vec zero),
    .const "cons" (.pi nat (.pi elt (.pi (vec (.var 1)) (vec (succ (.var 2)))))),
    .const "tail" (.pi nat (.pi (vec (succ (.var 0))) (vec (.var 1))))]

def vectors (rules : List RewriteRule) : Theory := Theory.ofSig signature rules

/-- `tail n (cons m x l) ⟶ l`. -/
def tailRule : RewriteRule := ⟨tail (.var 0) (cons (.var 1) (.var 2) (.var 3)), .var 3⟩

/-- `s n ⟶ z`. -/
def collapse : RewriteRule := ⟨succ (.var 0), zero⟩

abbrev Typed (rules : List RewriteRule) : Ctx → Term → Term → Prop :=
  HasType LFProfile.standardLF (vectors rules)

variable {rules : List RewriteRule} {context : Ctx}

theorem succ_typed {number : Term} (typed : Typed rules context number nat) :
    Typed rules context (succ number) nat :=
  .app (bodyType := nat) (.con rfl) typed

theorem vec_typed {number : Term} (typed : Typed rules context number nat) :
    Typed rules context (vec number) (.srt .type) :=
  .app (bodyType := .srt .type) (.con rfl) typed

theorem closedTypes : (vectors rules).ClosedTypes := by
  intro name type declared
  simp only [vectors, Theory.ofSig, signature, sigT, LFTyping.lookupType] at declared
  split_ifs at declared <;> cases declared <;> exact wellScoped_of_test _ 0 (by decide)

theorem formedSignature : (vectors rules).FormedSignature LFProfile.standardLF := by
  have number {context : Ctx} : Typed rules context nat (.srt .type) := .con rfl
  have element {context : Ctx} : Typed rules context elt (.srt .type) := .con rfl
  have small : (⟨.type, .type, .type⟩ : ProductRule) ∈ LFProfile.standardLF.products := by decide
  have large : (⟨.type, .kind, .kind⟩ : ProductRule) ∈ LFProfile.standardLF.products := by decide
  intro name type declared
  simp only [vectors, Theory.ofSig, signature, sigT, LFTyping.lookupType] at declared
  split_ifs at declared <;> cases declared
  · exact ⟨.kind, .sort rfl⟩
  · exact ⟨.kind, .sort rfl⟩
  · exact ⟨.type, number⟩
  · exact ⟨.type, .pi number number small⟩
  · exact ⟨.kind, .pi number (.sort rfl) large⟩
  · exact ⟨.type, vec_typed (.con rfl)⟩
  · exact ⟨.type, .pi number (.pi element (.pi (vec_typed (.var rfl))
      (vec_typed (succ_typed (.var rfl))) small) small) small⟩
  · exact ⟨.type, .pi number (.pi (vec_typed (succ_typed (.var rfl)))
      (vec_typed (.var rfl)) small) small⟩

/-- What an instance of `tail n (cons m x l)` with a type satisfies. -/
def tailAssumptions : Assumptions :=
  ⟨[(0, nat), (3, vec (.var 1)), (2, elt), (1, nat)],
    [(vec (succ (.var 1)), vec (succ (.var 0)))]⟩

/-- **What the left side gives**: its type, a type for each variable, and one equation. -/
theorem tail_pattern : PatternType LFProfile.standardLF (vectors rules) tailRule.lhs (vec (.var 0))
    tailAssumptions := by
  have function : PatternType LFProfile.standardLF (vectors rules) (.app (.con "tail") (.var 0))
      (.pi (vec (succ (.var 0))) (vec (.var 1))) ⟨[(0, nat)], []⟩ :=
    .appVariable (body := .pi (vec (succ (.var 0))) (vec (.var 1))) 0 (.con rfl)
  have first : PatternType LFProfile.standardLF (vectors rules) (.app (.con "cons") (.var 1))
      (.pi elt (.pi (vec (.var 2)) (vec (succ (.var 3))))) ⟨[(1, nat)], []⟩ :=
    .appVariable (body := .pi elt (.pi (vec (.var 1)) (vec (succ (.var 2))))) 1 (.con rfl)
  have second : PatternType LFProfile.standardLF (vectors rules)
      (.app (.app (.con "cons") (.var 1)) (.var 2))
      (.pi (vec (.var 1)) (vec (succ (.var 2)))) ⟨[(2, elt), (1, nat)], []⟩ :=
    .appVariable (body := .pi (vec (.var 2)) (vec (succ (.var 3)))) 2 first
  exact .appPattern (body := vec (.var 1)) function
    (.appVariable (body := vec (succ (.var 2))) 3 second)

theorem tail_orthogonal : (vectors [tailRule]).Orthogonal :=
  orthogonal_of_check [tailRule] (fun _ member => member) (fun _ => rfl) (by decide)

theorem collapse_orthogonal : (vectors [tailRule, collapse]).Orthogonal :=
  orthogonal_of_check [tailRule, collapse] (fun _ member => member) (fun _ => rfl) (by decide)

theorem not_defines {name : String} (other : ∀ rule ∈ rules, headConst rule.lhs ≠ some name) :
    ¬ (vectors rules).Defines name := by
  rintro (defined | ⟨rule, member, head⟩)
  · exact defined rfl
  · exact other rule member head

/-- **The rule `tail n (cons m x l) ⟶ l` keeps types.** The right side has the type `vec m`, the
left side has the type `vec n`, and from `vec (s m) = vec (s n)` follows `m = n`, because `vec` and
`s` are constants without a rule. -/
theorem tail_keepsTypes : (vectors [tailRule]).RulesPreserveTypes LFProfile.standardLF := by
  have confluent := confluent_of_orthogonal tail_orthogonal
  have headed := tail_orthogonal.leftAlgebraic.headed
  refine Theory.rulesPreserveTypes_of_typed confluent headed tail_orthogonal.closedBodies
    closedTypes formedSignature fun rule member => ?_
  cases List.mem_singleton.mp member
  have equation : EqualUnder LFProfile.standardLF (vectors [tailRule]) tailAssumptions 0
      (vec (succ (.var 1))) (vec (succ (.var 0))) := .of_mem List.mem_cons_self
  have successors := equation.app_inv confluent headed rfl (not_defines (by decide)) rfl
    (not_defines (by decide))
  have numbers := successors.2.app_inv confluent headed rfl (not_defines (by decide)) rfl
    (not_defines (by decide))
  have vector : TypedUnder LFProfile.standardLF (vectors [tailRule]) tailAssumptions []
      (.var 3) (vec (.var 1)) :=
    .assumed (index := 3) (type := vec (.var 1)) (List.mem_cons_of_mem _ List.mem_cons_self)
  have number : TypedUnder LFProfile.standardLF (vectors [tailRule]) tailAssumptions []
      (.var 0) nat := .assumed (index := 0) (type := nat) List.mem_cons_self
  exact ⟨_, _, tail_pattern, .conv vector (.app (.refl _) numbers.2)
    (.app (bodyType := .srt .type) (.con rfl) number)⟩

theorem apart_argument {name : String} (undefined : ¬ (vectors rules).Defines name)
    (headed : (vectors rules).Headed) {first second : Term}
    (apart : Apart (vectors rules) first second) :
    Apart (vectors rules) (.app (.con name) first) (.app (.con name) second) :=
  .argument (((Neutral.con undefined).app _).rootStable headed)
    (((Neutral.con undefined).app _).rootStable headed) apart

/-- **With the additional rule `s n ⟶ z` the same rule does not keep types**: for a variable `n`
the term `tail n (cons z x nil)` has the type `vec n`, and `nil` does not. -/
theorem collapse_breaks :
    ¬ KeepsTypes LFProfile.standardLF (vectors [tailRule, collapse]) tailRule := by
  intro keeps
  have headed := collapse_orthogonal.leftAlgebraic.headed
  have collapses (term : Term) : Conv (vectors [tailRule, collapse]) (succ term) zero := by
    have member : (vectors [tailRule, collapse]).rule collapse :=
      List.mem_cons_of_mem _ List.mem_cons_self
    simpa [collapse] using Conv.rule member fun _ => term
  have wellFormed : WellFormedCtx LFProfile.standardLF (vectors [tailRule, collapse])
      [elt, nat] := .cons (.cons .nil (.con rfl)) (.con rfl)
  have number : Typed [tailRule, collapse] [elt, nat] (.var 1) nat := .var rfl
  have vector : Typed [tailRule, collapse] [elt, nat] (cons zero (.var 0) (.con "nil"))
      (vec (succ zero)) :=
    .app (bodyType := vec (succ zero)) (.app (bodyType := .pi (vec zero) (vec (succ zero)))
      (.app (bodyType := .pi elt (.pi (vec (.var 1)) (vec (succ (.var 2))))) (.con rfl) (.con rfl))
      (.var rfl)) (.con rfl)
  have source : Typed [tailRule, collapse] [elt, nat]
      (tail (.var 1) (cons zero (.var 0) (.con "nil"))) (vec (.var 1)) :=
    .app (bodyType := vec (.var 2)) (.app (bodyType := .pi (vec (succ (.var 0))) (vec (.var 1)))
      (.con rfl) number) (.conv vector (Conv.app (.refl _) (.trans _ _ _ (collapses _)
        (.symm _ _ (collapses _)))) (vec_typed (succ_typed number)))
  have target := keeps (fun index => match index with
    | 0 => .var 1 | 1 => zero | 2 => .var 0 | _ => .con "nil") _ _ wellFormed
      (by simpa [tailRule] using source)
  obtain ⟨_, found, convertible⟩ := HasType.con_inv (by simpa [tailRule] using target)
  cases found
  exact (apart_argument (not_defines (by decide)) headed
    (.root ((Neutral.con (not_defines (by decide))).rootStable headed)
      ((Neutral.var 1).rootStable headed) (by decide))).not_conv
        (confluent_of_orthogonal collapse_orthogonal) headed convertible

/-- **The left side need not have a type**: for four different variables the term
`tail n (cons m x l)` has none, because its type would give `vec (s m) = vec (s n)`. -/
theorem tail_variables_untyped (type : Term) : ¬ Typed [tailRule] [vec (.var 0), nat, elt, nat]
    (tail (.var 3) (cons (.var 1) (.var 2) (.var 0))) type := by
  intro typed
  have confluent := confluent_of_orthogonal tail_orthogonal
  have headed := tail_orthogonal.leftAlgebraic.headed
  have number {context : Ctx} : Typed [tailRule] context nat (.srt .type) := .con rfl
  have wellFormed : WellFormedCtx LFProfile.standardLF (vectors [tailRule])
      [vec (.var 0), nat, elt, nat] :=
    .cons (.cons (.cons (.cons .nil number) (.con rfl)) number) (vec_typed (.var rfl))
  have holds := (tail_pattern.sound confluent headed tail_orthogonal.closedBodies closedTypes
    formedSignature wellFormed (assignment := fun index => match index with
      | 0 => .var 3 | 1 => .var 1 | 2 => .var 2 | _ => .var 0)
    (by simpa [tailRule] using typed)).1
  have equation := holds.equations _ List.mem_cons_self
  exact (apart_argument (name := "vec") (not_defines (by decide)) headed
    (apart_argument (name := "s") (not_defines (by decide)) headed
      (.root ((Neutral.var 1).rootStable headed) ((Neutral.var 3).rootStable headed)
        (by decide)))).not_conv confluent headed (by simpa using equation)

end VectorControls

end Mettapedia.GSLT.Dedukti
