module

public import Mettapedia.GSLT.Dedukti.FactsOfPatterns
public import Mettapedia.GSLT.Dedukti.Apartness

/-!
# Two typings in which the facts of a left side are true

* `upToLaws`: the typing that only compares types (`HasTypeUpTo`). It has the laws in every theory in which products
  and applications of static constants are injective.
* `LaterTheory.laws`: the typing of the λΠ-calculus. Here a type has to be a type itself, and more is needed: what has
  been said so far keeps the types of the later theory, and a variable that does not occur can be left out.

A constant without a definition and without rules is static (`applications_of_undefined`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0 Ctx ctxLookup)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile ProductRule)
open Mettapedia.Logic.Relation (Confluent IsNormal)

/-! ## Static constants -/

/-- **Two applications of static constants are convertible only if their parts are.** -/
def Theory.InjectiveApplications (theory : Theory) (static : String → Prop) : Prop :=
  ∀ {f g a b : Term}, RigidHead static f → RigidHead static g → Conv theory (.app f a) (.app g b) →
    Conv theory f g ∧ Conv theory a b

/-- This is so for constants without a definition and without rules. -/
theorem applications_of_undefined {theory : Theory} {static : String → Prop} (confluent : Confluent (Step theory))
    (headed : theory.Headed) (undefined : ∀ c, static c → ¬ theory.Defines c) :
    theory.InjectiveApplications static := by
  have neutral {f : Term} (rigid : RigidHead static f) : Neutral theory f := by
    induction rigid with
    | con known => exact .con (undefined _ known)
    | var i => exact .var i
    | app a _ ih => exact .app a ih
  exact fun {_ _ _ _} first second same => (conv_app_iff confluent ((Neutral.app _ (neutral first)).rootStable headed)
    ((Neutral.app _ (neutral second)).rootStable headed)).mp same

/-! ## The typing that compares types -/

/-- **Typing up to conversion has the laws**, in front of every context. -/
def upToLaws {told used : Theory} {static : String → Prop} (contained : told.Extends used) (bodies : used.ClosedBodies)
    (types : used.ClosedTypes) (products : used.InjectiveProducts) (applications : used.InjectiveApplications static)
    (back : Ctx) : RuleTypingLaws told used static where
  Ty Δ t A := HasTypeUpTo used (Δ ++ back) t A
  contained := contained
  closed := bodies
  products := products
  applications := applications
  type _ := .type
  first _ _ := .var rfl
  constant _ found := .con (contained.constType _ _ found)
  pi _ hA hB := .pi hA hB
  lam _ hA ht _ := .lam hA ht
  app _ hf ha := .app hf ha
  conv _ ht same _ := .conv ht same
  convert ht same := .conv ht (same.mono contained)
  rename moved ht := ht.rename bodies types (moved.append back)
  strengthen inserted _ ht := ht.of_inserted bodies types products (inserted.append back)
  app_inv _ typed :=
    have ⟨A, B, hf, ha, _⟩ := typed.app_inv
    ⟨A, B, hf, ha⟩
  argument _ _ ha same := .conv ha same
  lam_inv _ typed :=
    have ⟨_, hD, ht, same⟩ := typed.lam_inv
    ⟨hD, .conv ht (products same).2⟩
  unique _ first second := first.unique bodies products second
  applied _ typed := typed.of_applied bodies types products

/-! ## Steps and insertions -/

/-- **The right side of a rule is determined by its left side**: two instances with the same left side have the same
right side. This is so if every variable of the right side occurs in the left one. -/
def Theory.Determined (theory : Theory) : Prop :=
  ∀ rule, theory.rule rule → ∀ σ τ : Nat → Term, inst σ rule.lhs = inst τ rule.lhs → inst σ rule.rhs = inst τ rule.rhs

section Steps
variable {theory : Theory} (bodies : theory.ClosedBodies) (determined : theory.Determined)
include bodies determined

theorem RootStep.of_renamed {σ κ : Nat → Term} (renames : Renames σ) (undone : ∀ i, inst κ (σ i) = .var i) {t u : Term}
    (step : RootStep theory (inst σ t) u) : ∃ u', u = inst σ u' ∧ RootStep theory t u' := by
  generalize same : inst σ t = source at step
  cases step with
  | beta D b a =>
      obtain ⟨f', a', rfl, function, rfl⟩ := renames.app_of same.symm
      obtain ⟨D', b', rfl, rfl, rfl⟩ := renames.lam_of function.symm
      exact ⟨subst0 a' b', (inst_subst0 σ a' b').symm, .beta D' b' a'⟩
  | delta defined =>
      obtain rfl := renames.con_of same.symm
      exact ⟨_, ((bodies _ _ defined).inst σ).symm, .delta defined⟩
  | @rule rule θ known =>
      have back : t = inst (fun i => inst κ (θ i)) rule.lhs :=
        (inst_undone undone t).symm.trans ((congrArg (inst κ) same).trans (inst_inst κ θ rule.lhs))
      refine ⟨inst (fun i => inst κ (θ i)) rule.rhs, ?_, back ▸ .rule _ known⟩
      rw [inst_inst]
      refine determined rule known _ _ ?_
      rw [← inst_inst, ← back, same]

/-- **A step after an insertion is a step before it.** -/
theorem Step.of_renamed (t : Term) : ∀ {σ κ : Nat → Term} {u : Term}, Renames σ → (∀ i, inst κ (σ i) = .var i) →
    Step theory (inst σ t) u → ∃ u', u = inst σ u' ∧ Step theory t u' := by
  have root {σ κ : Nat → Term} {t u : Term} (renames : Renames σ) (undone : ∀ i, inst κ (σ i) = .var i)
      (step : RootStep theory (inst σ t) u) : ∃ u', u = inst σ u' ∧ Step theory t u' :=
    have ⟨u', same, before⟩ := step.of_renamed bodies determined renames undone
    ⟨u', same, before |> .root⟩
  induction t with
  | srt s => exact fun renames undone step => root (t := .srt s) renames undone step.srt_inv
  | con c => exact fun renames undone step => root (t := .con c) renames undone step.con_inv
  | var i =>
      intro σ κ u renames undone step
      obtain ⟨j, same⟩ := renames i
      refine root renames undone ?_
      rw [inst_var, same] at step ⊢
      exact step.var_inv
  | pi A B iA iB =>
      intro σ κ u renames undone step
      rw [inst_pi] at step
      rcases step.pi_inv with here | ⟨A', first, rfl⟩ | ⟨B', second, rfl⟩
      · exact root renames undone (inst_pi σ A B ▸ here)
      · obtain ⟨A₀, rfl, before⟩ := iA renames undone first
        exact ⟨.pi A₀ B, (inst_pi σ A₀ B).symm, before.plug (.piDomain .hole B)⟩
      · obtain ⟨B₀, rfl, before⟩ := iB renames.underBinder (undone_underBinder undone) second
        exact ⟨.pi A B₀, (inst_pi σ A B₀).symm, before.plug (.piBody A .hole)⟩
  | lam A b iA ib =>
      intro σ κ u renames undone step
      rw [inst_lam] at step
      rcases step.lam_inv with here | ⟨A', first, rfl⟩ | ⟨b', second, rfl⟩
      · exact root renames undone (inst_lam σ A b ▸ here)
      · obtain ⟨A₀, rfl, before⟩ := iA renames undone first
        exact ⟨.lam A₀ b, (inst_lam σ A₀ b).symm, before.plug (.lamDomain .hole b)⟩
      · obtain ⟨b₀, rfl, before⟩ := ib renames.underBinder (undone_underBinder undone) second
        exact ⟨.lam A b₀, (inst_lam σ A b₀).symm, before.plug (.lamBody A .hole)⟩
  | app f a iF ia =>
      intro σ κ u renames undone step
      rcases Step.app_inv step with here | ⟨f', first, rfl⟩ | ⟨a', second, rfl⟩
      · exact root (t := .app f a) renames undone here
      · obtain ⟨f₀, rfl, before⟩ := iF renames undone first
        exact ⟨.app f₀ a, rfl, before.plug (.appFunction .hole a)⟩
      · obtain ⟨a₀, rfl, before⟩ := ia renames undone second
        exact ⟨.app f a₀, rfl, before.plug (.appArgument f .hole)⟩

/-- What a term reduces to after an insertion, it reduced to before. -/
theorem Reduces.of_inserted {σ : Nat → Term} {Δ Δ' : Ctx} (inserted : Inserted σ Δ Δ') {t u : Term}
    (reduces : Reduces theory (inst σ t) u) : ∃ u', u = inst σ u' ∧ Reduces theory t u' := by
  obtain ⟨κ, undone⟩ := inserted.undone
  induction reduces with
  | refl => exact ⟨t, rfl, .refl⟩
  | tail _ step ih =>
      obtain ⟨u₀, rfl, before⟩ := ih
      obtain ⟨u₁, rfl, last⟩ := step.of_renamed bodies determined u₀ inserted.renames undone
      exact ⟨u₁, rfl, before.tail last⟩
end Steps

/-! ## The typing of the λΠ-calculus -/

/-- **Variables can be renamed.** -/
theorem HasType.rename {profile : Profile} {theory : Theory} (bodies : theory.ClosedBodies) (types : theory.ClosedTypes)
    {Δ : Ctx} {t A : Term} (typed : HasType profile theory Δ t A) :
    ∀ {σ : Nat → Term} {Δ' : Ctx}, Moved σ Δ Δ' → HasType profile theory Δ' (inst σ t) (inst σ A) := by
  induction typed with
  | sort sorted => exact fun _ => .sort sorted
  | @var _ i _ found =>
      intro σ Δ' moved
      obtain ⟨j, same, there⟩ := moved.lookup i
      rw [inst_var, same]
      exact .var (there.trans (congrArg _ found))
  | con found =>
      intro σ Δ' _
      rw [(types _ _ found).inst]
      exact .con found
  | pi _ _ rule iA iB =>
      intro σ Δ' moved
      rw [inst_pi]
      exact .pi (iA moved) (iB (moved.under _)) rule
  | lam _ _ rule _ iA iB it =>
      intro σ Δ' moved
      rw [inst_lam, inst_pi]
      exact .lam (iA moved) (iB (moved.under _)) rule (it (moved.under _))
  | app _ _ iF ia =>
      intro σ Δ' moved
      rw [inst_subst0]
      have function := iF moved
      rw [inst_pi] at function
      exact .app function (ia moved)
  | conv _ same _ it iB =>
      intro σ Δ' moved
      exact .conv (it moved) (same.instantiate bodies σ 0) (iB moved)

theorem standardLF_rule (s : Srt) : (⟨.type, s, s⟩ : ProductRule) ∈ LFProfile.standardLF.products := by
  cases s <;> decide

/-- **A variable that does not occur can be left out.** -/
def Theory.Strengthens (profile : Profile) (theory : Theory) : Prop :=
  ∀ {σ : Nat → Term} {Δ Δ' : Ctx} {t A : Term}, Inserted σ Δ Δ' → WellFormedCtx profile theory Δ' →
    HasType profile theory Δ' (inst σ t) (inst σ A) → HasType profile theory Δ t A

/-- **The steps of the theory `told` keep the types of the theory `used`, which contains it**, for the typing of the
λΠ-calculus. Both are confluent, and the rest is asked of every signature. -/
structure StepsKeepTypes (told used : Theory) : Prop where
  contained : told.Extends used
  toldConfluent : Confluent (Step told)
  determined : told.Determined
  keeps {Δ : Ctx} {t u A : Term} : WellFormedCtx LFProfile.standardLF used Δ → LambdaPiModulo used Δ t A →
    Step told t u → LambdaPiModulo used Δ u A
  confluent : Confluent (Step used)
  headed : used.Headed
  bodies : used.ClosedBodies
  types : used.ClosedTypes
  signature : used.FormedSignature LFProfile.standardLF

namespace StepsKeepTypes
variable {told used : Theory} (T : StepsKeepTypes told used) {Δ : Ctx}
include T

theorem toldHeaded : told.Headed := fun rule known => T.headed rule (T.contained.rule rule known)

theorem toldBodies : told.ClosedBodies := fun c t found => T.bodies c t (T.contained.body c t found)

theorem products : used.InjectiveProducts := Theory.injectiveProducts T.confluent T.headed

theorem reduces (formed : WellFormedCtx LFProfile.standardLF used Δ) {t u A : Term} (typed : LambdaPiModulo used Δ t A)
    (steps : Reduces told t u) : LambdaPiModulo used Δ u A := by
  induction steps with
  | refl => exact typed
  | tail _ step ih => exact T.keeps formed ih step

theorem unique {t A B : Term} (first : LambdaPiModulo used Δ t A) (second : LambdaPiModulo used Δ t B) :
    Conv used A B := HasType.unique Example.standardLF_functional T.confluent T.headed T.bodies t first second

/-- What has a type is not convertible with the sort of all kinds. -/
theorem not_kind (formed : WellFormedCtx LFProfile.standardLF used Δ) {A B : Term} (typed : LambdaPiModulo used Δ A B) :
    ¬ Conv told A (.srt .kind) := by
  intro same
  obtain ⟨c, left, right⟩ := (conv_iff_joinable T.toldConfluent).mp same
  obtain rfl := (srt_normal T.toldHeaded _).reflTransGen_eq right
  obtain ⟨_, sorted, _⟩ := (T.reduces formed typed left).sort_inv
  cases sorted

/-- A type that is convertible with a sort can be replaced by the sort. -/
theorem of_sort (formed : WellFormedCtx LFProfile.standardLF used Δ) {t A : Term} {s : Srt}
    (typed : LambdaPiModulo used Δ t A) (same : Conv told A (.srt s)) : LambdaPiModulo used Δ t (.srt s) := by
  cases s with
  | type => exact .conv typed (same.mono T.contained) (.sort (target := .kind) rfl)
  | kind =>
      rcases typed.correct T.bodies T.types T.signature formed with ⟨s, rfl, top⟩ | ⟨_, sorted⟩
      · cases s with
        | type => cases top
        | kind => exact typed
      · exact (T.not_kind formed sorted same).elim

/-- A type that is convertible with a product can be replaced by a product that is a type, with convertible parts. -/
theorem of_product (formed : WellFormedCtx LFProfile.standardLF used Δ) {t P A B : Term}
    (typed : LambdaPiModulo used Δ t P) (same : Conv told P (.pi A B)) :
    ∃ A' B', LambdaPiModulo used Δ t (.pi A' B') ∧ (∃ s, LambdaPiModulo used Δ (.pi A' B') (.srt s)) ∧
      Conv told A' A ∧ Conv told B' B := by
  obtain ⟨c, left, right⟩ := (conv_iff_joinable T.toldConfluent).mp same
  obtain ⟨A', B', rfl, domains, codomains⟩ := right.pi_inv T.toldHeaded
  rcases typed.correct T.bodies T.types T.signature formed with ⟨s, rfl, _⟩ | ⟨s, sorted⟩
  · cases (srt_normal T.toldHeaded s).reflTransGen_eq left
  · have sorted' := T.reduces formed sorted left
    exact ⟨A', B', .conv typed (left.conv.mono T.contained) sorted', ⟨s, sorted'⟩, .symm _ _ domains.conv,
      .symm _ _ codomains.conv⟩

end StepsKeepTypes

/-- **What is asked of a later theory `used`, which contains `told`**: the steps of `told` keep its types, and a
variable that does not occur can be left out. -/
structure LaterTheory (told used : Theory) : Prop extends StepsKeepTypes told used where
  strengthens : used.Strengthens LFProfile.standardLF

namespace LaterTheory
variable {told used : Theory} (T : LaterTheory told used) {Δ : Ctx}
include T

omit T in
/-- If a type does not change when a variable is inserted before or behind the first one, it does not mention it. -/
theorem conv_unused {theory : Theory} (closed : theory.ClosedBodies) {B : Term}
    (same : Conv theory (lift 1 1 B) (lift 1 2 B)) : Conv theory B (lift 1 1 (subst0 (.var 0) B)) := by
  have merged := same.instantiate closed (consAssignment (.var 0) (consAssignment (.var 0) raised)) 0
  have first : lift 1 1 B = inst (underBinder raised) B := (inst_underBinder_raised B).symm
  have second : lift 1 2 B = inst (underBinder (underBinder raised)) B := by
    rw [inst, instantiate_underBinder, instantiate_underBinder, instantiate_raised]
  rw [first, second] at merged
  rw [← inst_underBinder_raised, subst0_eq_inst, inst_inst]
  refine .trans _ _ _ (Conv.of_eq ?_) (.trans _ _ _ merged (Conv.of_eq ?_))
  · refine Eq.trans ?_ (inst_inst _ _ B).symm
    refine (inst_self B).symm.trans (congrArg (inst · B) (funext fun i => ?_))
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => rfl
  · refine (inst_inst _ _ B).trans (congrArg (inst · B) (funext fun i => ?_))
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => rfl

/-- **A term whose application to a new variable has a type has a product as its type.** -/
theorem of_applied {D f A : Term} (formed : WellFormedCtx LFProfile.standardLF used (D :: Δ))
    (sorted : LambdaPiModulo used Δ D (.srt .type))
    (typed : LambdaPiModulo used (D :: Δ) (.app (lift 1 0 f) (.var 0)) A) : LambdaPiModulo used Δ f (.pi D A) := by
  obtain ⟨s, target⟩ := typed.app_correct T.bodies T.types T.signature formed
  obtain ⟨A₁, B₁, function, argument, result⟩ := typed.app_inv
  obtain ⟨_, found, domain⟩ := argument.var_inv
  cases found
  have before := function.rename T.bodies T.types (.insert (lift 1 0 D) (D :: Δ))
  have behind := function.rename T.bodies T.types (.under D (.insert D Δ))
  rw [inst_raised, inst_raised, lift_lift_same] at before
  rw [inst_raised, inst_underBinder_raised, inst_underBinder_raised,
    lift_lift_merge f 1 1 1 0 (Nat.le_refl 1)] at behind
  have codomain : Conv used B₁ (lift 1 1 A) :=
    .trans _ _ _ (conv_unused T.bodies (T.products (T.unique before behind)).2) (result.lift T.bodies 1 1)
  have product : LambdaPiModulo used Δ (.pi D A) (.srt s) := .pi sorted target (standardLF_rule s)
  refine T.strengthens (.here D Δ) formed ?_
  rw [inst_raised, inst_raised]
  exact .conv function (Conv.pi (.symm _ _ domain) codomain) (product.weaken T.bodies T.types D)

/-- **In this context the term has the type, up to the conversion of `told`**: it has a type of the λΠ-calculus that
is convertible with it. -/
def Ty (_ : LaterTheory told used) (back Δ : Ctx) (t A : Term) : Prop :=
  ∃ B, LambdaPiModulo used (Δ ++ back) t B ∧ Conv told B A

variable {T} {back : Ctx} (formed : WellFormedCtx LFProfile.standardLF used back)
include formed

theorem formed_append : ∀ {Δ : Ctx}, TypedEntries (T.Ty back) Δ → WellFormedCtx LFProfile.standardLF used (Δ ++ back)
  | _, .nil => formed
  | _, .cons entries ⟨_, typed, same⟩ =>
      have behind := formed_append entries
      .cons behind (T.of_sort behind typed same)

theorem sorted_of {t : Term} {s : Srt} (entries : TypedEntries (T.Ty back) Δ) :
    T.Ty back Δ t (.srt s) → LambdaPiModulo used (Δ ++ back) t (.srt s)
  | ⟨_, typed, same⟩ => T.of_sort (formed_append formed entries) typed same

/-- **The typing of the λΠ-calculus has the laws**, in front of every well-formed context. -/
def laws {static : String → Prop} (applications : used.InjectiveApplications static) :
    RuleTypingLaws told used static where
  Ty := T.Ty back
  contained := T.contained
  closed := T.bodies
  products := T.products
  applications := applications
  type _ := ⟨_, .sort rfl, .refl _⟩
  first _ _ := ⟨_, .var rfl, .refl _⟩
  constant _ found := ⟨_, .con (T.contained.constType _ _ found), .refl _⟩
  pi {Δ A B s} entries hA hB :=
    ⟨_, .pi (sorted_of formed entries hA) (sorted_of formed (.cons entries hA) hB) (standardLF_rule s), .refl _⟩
  lam {Δ A t B s} entries hA ht hB :=
    have sorted := sorted_of formed (.cons entries hA) hB
    have ⟨_, typed, same⟩ := ht
    ⟨_, .lam (sorted_of formed entries hA) sorted (standardLF_rule s) (.conv typed (same.mono T.contained) sorted),
      .refl _⟩
  app {Δ f a A B} entries hf ha := by
    obtain ⟨P, function, same⟩ := hf
    obtain ⟨A', argument, same'⟩ := ha
    obtain ⟨A₀, B₀, function, ⟨_, sorted⟩, domains, codomains⟩ :=
      T.of_product (formed_append formed entries) function same
    obtain ⟨_, _, _, domain, _⟩ := sorted.pi_inv
    have fits : Conv told A' A₀ := .trans _ _ _ same' (.symm _ _ domains)
    exact ⟨_, .app function (.conv argument (fits.mono T.contained) domain), codomains.subst T.toldBodies 0 a⟩
  conv entries ht same hB :=
    have ⟨_, typed, first⟩ := ht
    ⟨_, .conv typed (.trans _ _ _ (first.mono T.contained) same) (sorted_of formed entries hB), .refl _⟩
  convert ht same :=
    have ⟨_, typed, first⟩ := ht
    ⟨_, typed, .trans _ _ _ first same⟩
  rename moved ht :=
    have ⟨_, typed, same⟩ := ht
    ⟨_, typed.rename T.bodies T.types (moved.append back), same.instantiate T.toldBodies _ 0⟩
  strengthen {σ Δ Δ' t A} inserted entries ht := by
    obtain ⟨B, typed, same⟩ := ht
    have formed' := formed_append formed entries
    obtain ⟨c, left, right⟩ := (conv_iff_joinable T.toldConfluent).mp same
    obtain ⟨A₀, rfl, before⟩ := Reduces.of_inserted T.toldBodies T.determined inserted right
    refine ⟨A₀, T.strengthens (inserted.append back) formed' ?_, .symm _ _ before.conv⟩
    rcases typed.correct T.bodies T.types T.signature formed' with ⟨s, rfl, _⟩ | ⟨s, sorted⟩
    · rw [(srt_normal T.toldHeaded s).reflTransGen_eq left]
      exact typed
    · exact .conv typed (left.conv.mono T.contained) (T.reduces formed' sorted left)
  app_inv _ typed :=
    have ⟨_, typed, _⟩ := typed
    have ⟨A, B, hf, ha, _⟩ := typed.app_inv
    ⟨A, B, ⟨_, hf, .refl _⟩, ⟨_, ha, .refl _⟩⟩
  argument entries hf ha same := by
    obtain ⟨P, function, first⟩ := hf
    obtain ⟨A₁, argument, second⟩ := ha
    obtain ⟨A₀, B₀, _, ⟨_, sorted⟩, domains, _⟩ := T.of_product (formed_append formed entries) function first
    obtain ⟨_, _, _, domain, _⟩ := sorted.pi_inv
    exact ⟨A₀, .conv argument (.trans _ _ _ (second.mono T.contained)
      (.trans _ _ _ same (.symm _ _ (domains.mono T.contained)))) domain, domains⟩
  lam_inv {Δ D t B} entries typed := by
    obtain ⟨P, typed, same⟩ := typed
    obtain ⟨A₀, B₀, function, ⟨_, sorted⟩, domains, codomains⟩ :=
      T.of_product (formed_append formed entries) typed same
    obtain ⟨B₁, _, _, _, domain, _, rule, body, same'⟩ := function.lam_inv
    obtain ⟨rfl, -⟩ := standardLF_product rule
    obtain ⟨_, _, _, first, second, _⟩ := sorted.pi_inv
    exact ⟨⟨_, domain, .refl _⟩, B₀, .conv body (T.products same').2
      (second.convertHead T.bodies T.types (domains.mono T.contained) first), codomains⟩
  unique _ first second :=
    have ⟨_, one, same⟩ := first
    have ⟨_, two, same'⟩ := second
    .trans _ _ _ (.symm _ _ (same.mono T.contained)) (.trans _ _ _ (T.unique one two) (same'.mono T.contained))
  applied {Δ D f A} entries typed := by
    obtain ⟨A', typed, same⟩ := typed
    refine ⟨.pi D A', T.of_applied (formed_append formed entries) ?_ typed, Conv.pi (.refl _) same⟩
    obtain _ | ⟨behind, domain⟩ := entries
    exact sorted_of formed behind domain
end LaterTheory

end Mettapedia.GSLT.Dedukti
