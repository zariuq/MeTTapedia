module

public import Mettapedia.GSLT.Control.DeclaredFramesControls
public import Mettapedia.GSLT.Control.AddressedFrames
public import Mettapedia.Logic.Relation.StrategyNeed

/-!
# Controls: when an evaluation declaration is needed

Each declaration below is a strategy of the unrestricted step of its rules (`lowered_isStrategy_framed`).
The controls compare it with that step, one observer at a time. Terms are patterns whose binders stay
binders: `λ. b` is FullLambda's `Lam(^.b)`, and the unrestricted step of `Beta` is FullLambda's framed
step (`full`), which contracts at the root, inside either argument of an application, and inside a
`λ`'s body through its port, opened at every fresh name.

* **Call by value against the unrestricted step.** From `(λ. I) Ω` the unrestricted step reaches
  the normal form `I`, and call by value reaches no normal form: the only call-by-value successor of
  `(λ. I) Ω` is itself (`cbv_needed`). Call by name reaches `I` as well
  (`cbn_results_dropOmega`), yet it is needed for termination: every call-by-name run from
  `(λ. I) Ω` ends, and the unrestricted step can contract `Ω` forever
  (`cbn_needed_for_termination`). On `I I` call by value and the unrestricted step agree on both
  observers (`cbv_agrees_on_values`).
* **A strategy can also create a normal form.** In `(λ. 0) (0 0)` no rule rewrites the argument
  `0 0`. Call by value stops there and reports it, while the unrestricted step contracts the root
  and reaches `0` (`cbv_creates_normal_form`). Call by name agrees with the unrestricted step
  (`cbn_results_unmatched`).
* **Laziness of `if`.** In `if True then 0 else Loop`, where `Loop` steps to itself, the lazy
  declaration evaluates only the condition. Every lazy run ends in `0`, and the unrestricted step can
  rewrite the discarded branch forever (`lazyIf_needed`). Both reach the normal form `0` and no other
  (`lazyIf_results_agree`), so the need here is a must-observation. Declaring all three arguments
  strict evaluates both branches and reaches no normal form (`strictIf_needed`). On
  `if True then 0 else False` all three agree on both observers (`if_values_agree`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.Controls.Need

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar)
open Mettapedia.Logic.Relation (IsNormal)
open Mettapedia.Logic.Relation.StrategyNeed
open Mettapedia.GSLT.Control.DeclaredFramesControls (beta)
open Mettapedia.GSLT.Corpus (fullLambda)

/-! ## λ-terms with native binders -/

/-- `λ. b`: FullLambda's abstraction, whose body is a binder body. -/
abbrev lam (b : Pattern) : Pattern := .apply "Lam" [.lambda none b]

/-- `f a`. -/
abbrev app (f a : Pattern) : Pattern := .apply "App" [f, a]

/-- A constant. -/
abbrev con (c : String) : Pattern := .apply c []

/-- The constant `0`. -/
abbrev zero : Pattern := con "Zero"

/-- `I = λx. x`. -/
def identity : Pattern := lam (.bvar 0)

/-- `λx. x x`. -/
def selfApply : Pattern := lam (app (.bvar 0) (.bvar 0))

/-- `Ω = (λx. x x) (λx. x x)`. -/
def omega : Pattern := app selfApply selfApply

/-- `(λ. I) Ω`. -/
def dropOmega : Pattern := app (lam identity) omega

/-- **The unrestricted step**: FullLambda's framed step of `Beta`. -/
abbrev full : Pattern → Pattern → Prop := Framed (FrameSet.declared fullLambda) beta

/-! ## The unrestricted step, one term at a time -/

theorem lam_argument_none (p : Pattern) (i : Nat) :
    (FrameSet.declared fullLambda).argument () "Lam" [p] i = none := by
  rcases i with _ | _ | i <;> rfl

theorem app_port_none (f a : Pattern) (i : Nat) :
    (FrameSet.declared fullLambda).port () "App" [f, a] i = none := by
  rcases i with _ | _ | _ | i <;> rfl

theorem beta_app {f a u : Pattern} (contracts : beta (app f a) u) :
    ∃ b, f = lam b ∧ u = openBVar 0 a b := by
  obtain ⟨b, a', same, rfl⟩ := contracts
  simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨b, rfl, rfl⟩

/-- A free name does not move. -/
theorem fvar_normal (x : String) : IsNormal full (.fvar x) := by
  intro u step
  cases step with
  | root contracts =>
      obtain ⟨_, _, same, -⟩ := contracts
      cases same

/-- A constant does not move: no rule rewrites it. -/
theorem con_normal (c : String) : IsNormal full (con c) := by
  intro u step
  obtain ⟨_, _, same, -⟩ := framed_constant.mp step
  simp at same

/-- **A `λ` moves only inside its body**, through its port: no rule rewrites it, and its argument
is no argument frame. So it is normal when its body, opened at any name, is. -/
theorem lam_normal {b : Pattern} (body : ∀ x, IsNormal full (openBVar 0 (.fvar x) b)) :
    IsNormal full (lam b) := by
  intro u step
  rcases framed_apply_cases step with ⟨_, _, same, -⟩ | ⟨i, _, _, frame, -⟩ |
    ⟨i, bnd, n, b', b'', avoid, _, _, at', binder, steps, -⟩
  · simp at same
  · rw [lam_argument_none] at frame
    cases frame
  · rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      simp only [binderOf_lambda, Option.some.injEq, Prod.mk.injEq] at binder
      obtain ⟨rfl, rfl⟩ := binder
      obtain ⟨x, fresh⟩ := exists_fresh avoid
      exact body x _ (steps [x] rfl (List.nodup_singleton x) (by simpa using fresh))
    · simp at at'

/-- An application moves at the root or inside one of its two arguments. -/
theorem app_cases {f a u : Pattern} (step : full (app f a) u) :
    beta (app f a) u ∨ (∃ f', full f f' ∧ u = app f' a) ∨ (∃ a', full a a' ∧ u = app f a') := by
  rcases framed_apply_cases step with rooted | ⟨i, x, y, -, at', inner, rfl⟩ |
    ⟨i, _, _, _, _, _, _, frame, -⟩
  · exact .inl rooted
  · rcases i with _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      exact .inr (.inl ⟨y, inner, rfl⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      exact .inr (.inr ⟨y, inner, rfl⟩)
    · simp at at'
  · rw [app_port_none] at frame
    cases frame

theorem identity_normal : IsNormal full identity :=
  lam_normal fun x => by simpa [openBVar] using fvar_normal x

theorem open_identity (x : String) : openBVar 0 (.fvar x) identity = identity := by
  simp [identity, openBVar]

theorem lam_identity_normal : IsNormal full (lam identity) :=
  lam_normal fun x => by rw [open_identity]; exact identity_normal

theorem app_fvar_normal (x : String) : IsNormal full (app (.fvar x) (.fvar x)) := by
  intro u step
  rcases app_cases step with rooted | ⟨f', inner, -⟩ | ⟨a', inner, -⟩
  · obtain ⟨b, same, -⟩ := beta_app rooted
    cases same
  · exact fvar_normal x f' inner
  · exact fvar_normal x a' inner

theorem selfApply_normal : IsNormal full selfApply :=
  lam_normal fun x => by simpa [openBVar] using app_fvar_normal x

/-- `Ω` steps only to itself, at the root. -/
theorem omega_next {u : Pattern} : full omega u ↔ u = omega := by
  constructor
  · intro step
    rcases app_cases step with rooted | ⟨f', inner, -⟩ | ⟨a', inner, -⟩
    · obtain ⟨b, same, rfl⟩ := beta_app rooted
      simp only [selfApply, Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, true_and,
        and_true] at same
      subst same
      simp [omega, selfApply, openBVar]
    · exact (selfApply_normal f' inner).elim
    · exact (selfApply_normal a' inner).elim
  · rintro rfl
    exact .root ⟨app (.bvar 0) (.bvar 0), selfApply, rfl, by simp [omega, selfApply, openBVar]⟩

/-- `(λ. I) Ω` contracts at the root to `I`, or contracts `Ω` to itself. -/
theorem dropOmega_next {u : Pattern} : full dropOmega u ↔ u = identity ∨ u = dropOmega := by
  constructor
  · intro step
    rcases app_cases step with rooted | ⟨f', inner, -⟩ | ⟨a', inner, rfl⟩
    · obtain ⟨b, same, rfl⟩ := beta_app rooted
      simp only [Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, true_and,
        and_true] at same
      subst same
      exact .inl (by simp [identity, openBVar])
    · exact (lam_identity_normal f' inner).elim
    · obtain rfl := omega_next.mp inner
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact .root ⟨identity, omega, rfl, by simp [identity, openBVar]⟩
    · exact .argument (i := 1) (x := omega) rfl rfl (omega_next.mpr rfl)

/-- **The unrestricted step reaches exactly the normal form `I` from `(λ. I) Ω`.** -/
theorem results_full_dropOmega : results full dropOmega = {identity} :=
  results_of_moves dropOmega_next identity_normal

/-- The unrestricted step can contract `Ω` forever. -/
theorem not_terminates_full_dropOmega : ¬ Terminates full dropOmega :=
  not_terminates_of_moves dropOmega_next

/-! ## Call by value and call by name -/

/-- Call by value: an application evaluates its function, then its argument; `λ` is the value. -/
def cbv : Declaration TermView.ofPattern := ⟨["Lam"], fun c => if c = "App" then [0, 1] else []⟩

/-- Call by name: an application evaluates its function only. -/
def cbn : Declaration TermView.ofPattern := ⟨["Lam"], fun c => if c = "App" then [0] else []⟩

/-- Call by value. -/
abbrev cbvStep : Pattern → Pattern → Prop := cbv.Lowered beta

/-- Call by name. -/
abbrev cbnStep : Pattern → Pattern → Prop := cbn.Lowered beta

/-- **A step of a declaration from an application**: a contraction at a ready root, or a step inside
an argument the declaration reaches. -/
theorem lowered_apply_cases {d : Declaration TermView.ofPattern} {root : Pattern → Pattern → Prop}
    {c : String} {args : List Pattern} {u : Pattern} (step : d.Lowered root (.apply c args) u) :
    (d.Ready (.apply c args) ∧ root (.apply c args) u) ∨
      (∃ i x y, FrameSet.reached d args i (d.strict c) = true ∧ args[i]? = some x ∧
        d.Lowered root x y ∧ u = .apply c (args.set i y)) := by
  rcases framed_apply_cases ((lowered_iff_framed d).mp step) with rooted | ⟨i, x, y, frame, at', inner, rfl⟩ |
    ⟨_, _, _, _, _, _, _, frame, -⟩
  · exact .inl rooted
  · exact .inr ⟨i, x, y, frameIf_eq_some.mp frame, at', (lowered_iff_framed d).mpr inner, rfl⟩
  · cases frame

/-- A declaration's step inside an argument it reaches. -/
theorem lowered_argument {d : Declaration TermView.ofPattern} {root : Pattern → Pattern → Prop}
    {c : String} {args : List Pattern} {i : Nat} {x y : Pattern}
    (reached : FrameSet.reached d args i (d.strict c) = true) (at' : args[i]? = some x)
    (inner : d.Lowered root x y) : d.Lowered root (.apply c args) (.apply c (args.set i y)) :=
  (lowered_iff_framed d).mpr (.argument (frameIf_eq_some.mpr reached) at' ((lowered_iff_framed d).mp inner))

/-- A declaration's contraction at a ready root. -/
theorem lowered_root {d : Declaration TermView.ofPattern} {root : Pattern → Pattern → Prop} {t u : Pattern}
    (ready : d.Ready t) (rooted : root t u) : d.Lowered root t u :=
  (lowered_iff_framed d).mpr (.root ⟨ready, rooted⟩)

/-- A `λ` is a value, so neither order moves it. -/
theorem lowered_lam_normal {d : Declaration TermView.ofPattern} (lazy : d.strict "Lam" = []) (b : Pattern) :
    IsNormal (d.Lowered beta) (lam b) := by
  intro u step
  rcases lowered_apply_cases step with ⟨-, contracts⟩ | ⟨i, _, _, reached, -⟩
  · obtain ⟨_, _, same, -⟩ := contracts
    simp at same
  · rw [lazy] at reached
    cases reached

/-- A constant that no rule rewrites does not move under a declaration. -/
theorem lowered_con_normal {d : Declaration TermView.ofPattern} {root : Pattern → Pattern → Prop}
    {c : String} (none : ∀ u, ¬ root (con c) u) : IsNormal (d.Lowered root) (con c) := by
  intro u step
  exact none u (framed_constant.mp ((lowered_iff_framed d).mp step)).2

theorem beta_con (c : String) (u : Pattern) : ¬ beta (con c) u := by
  rintro ⟨_, _, same, -⟩
  simp at same

theorem cbv_lam_normal (b : Pattern) : IsNormal cbvStep (lam b) := lowered_lam_normal (by rfl) b
theorem cbn_lam_normal (b : Pattern) : IsNormal cbnStep (lam b) := lowered_lam_normal (by rfl) b

theorem lam_value {d : Declaration TermView.ofPattern} (lamValue : "Lam" ∈ d.values) (b : Pattern) :
    d.isValue (lam b) = true := by
  simp [Declaration.isValue, TermView.ofPattern, lamValue]

theorem cbv_ready_app_lam {b c : Pattern} : cbv.Ready (app (lam b) (lam c)) := by
  intro c' args viewed q member
  simp only [TermView.ofPattern, Option.some.injEq, Prod.mk.injEq] at viewed
  obtain ⟨rfl, rfl⟩ := viewed
  simp only [cbv, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨lam b, rfl, lam_value (by decide) b⟩
  · exact ⟨lam c, rfl, lam_value (by decide) c⟩

/-- Under call by value `Ω` steps only to itself. -/
theorem cbv_omega_next {u : Pattern} : cbvStep omega u ↔ u = omega := by
  constructor
  · intro step
    rcases lowered_apply_cases step with ⟨-, contracts⟩ | ⟨i, x, y, -, at', inner, rfl⟩
    · obtain ⟨b, same, rfl⟩ := beta_app contracts
      simp only [selfApply, Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, true_and,
        and_true] at same
      subst same
      simp [omega, selfApply, openBVar]
    · have member := List.mem_of_getElem? at'
      simp only [selfApply, List.mem_cons, List.not_mem_nil, or_false, or_self] at member
      subst member
      exact (cbv_lam_normal _ y inner).elim
  · rintro rfl
    exact lowered_root cbv_ready_app_lam
      ⟨app (.bvar 0) (.bvar 0), selfApply, rfl, by simp [omega, selfApply, openBVar]⟩

/-- Call by value steps `(λ. I) Ω` only to itself: `Ω` is no value, so the root waits for it. -/
theorem cbv_dropOmega_next {u : Pattern} : cbvStep dropOmega u ↔ u = dropOmega := by
  constructor
  · intro step
    rcases lowered_apply_cases step with ⟨ready, -⟩ | ⟨i, x, y, -, at', inner, rfl⟩
    · obtain ⟨v, at', value⟩ := ready "App" [lam identity, omega] rfl 1 (by simp [cbv])
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      simp [Declaration.isValue, TermView.ofPattern, cbv, omega] at value
    · rcases i with _ | _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
        subst at'
        exact (cbv_lam_normal _ y inner).elim
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
        subst at'
        obtain rfl := cbv_omega_next.mp inner
        rfl
      · simp at at'
  · rintro rfl
    exact lowered_argument (i := 1) (x := omega) rfl rfl (cbv_omega_next.mpr rfl)

/-- **Call by value reaches no normal form from `(λ. I) Ω`.** -/
theorem results_cbv_dropOmega : results cbvStep dropOmega = ∅ :=
  results_of_stuck cbv_dropOmega_next

/-- **Call by value is needed**: from `(λ. I) Ω` the unrestricted step reaches the normal form `I`,
and call by value reaches none. -/
theorem cbv_needed : Needed results cbvStep full :=
  needed_of_stuck cbv_dropOmega_next dropOmega_next identity_normal

theorem cbn_ready {f a : Pattern} (value : cbn.isValue f = true) : cbn.Ready (app f a) := by
  intro c' args viewed q member
  simp only [TermView.ofPattern, Option.some.injEq, Prod.mk.injEq] at viewed
  obtain ⟨rfl, rfl⟩ := viewed
  simp only [cbn, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  exact ⟨f, rfl, value⟩

/-- Call by name steps `(λ. I) Ω` only to `I`. -/
theorem cbn_dropOmega_next {u : Pattern} : cbnStep dropOmega u ↔ u = identity := by
  constructor
  · intro step
    rcases lowered_apply_cases step with ⟨-, contracts⟩ | ⟨i, x, y, reached, at', inner, rfl⟩
    · obtain ⟨b, same, rfl⟩ := beta_app contracts
      simp only [Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, true_and,
        and_true] at same
      subst same
      simp [identity, openBVar]
    · rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
        subst at'
        exact (cbn_lam_normal _ y inner).elim
      · rcases i with _ | i <;> simp [FrameSet.reached, cbn] at reached
  · rintro rfl
    exact lowered_root (cbn_ready (lam_value (by decide) _)) ⟨identity, omega, rfl, by simp [identity, openBVar]⟩

theorem cbn_identity_normal : IsNormal cbnStep identity := cbn_lam_normal _

/-- Call by name reaches the normal form `I` from `(λ. I) Ω`, as the unrestricted step does. -/
theorem cbn_results_dropOmega : results cbnStep dropOmega = results full dropOmega :=
  results_agree_of_move cbn_dropOmega_next cbn_identity_normal dropOmega_next identity_normal

/-- **Call by name is needed for termination**: every call-by-name run from `(λ. I) Ω` ends, and
the unrestricted step can contract `Ω` forever. -/
theorem cbn_needed_for_termination : Needed Terminates cbnStep full :=
  needed_for_termination_of_move cbn_dropOmega_next cbn_identity_normal dropOmega_next

/-- `I I`. -/
def selfApplied : Pattern := app identity identity

theorem selfApplied_next {u : Pattern} : full selfApplied u ↔ u = identity := by
  constructor
  · intro step
    rcases app_cases step with rooted | ⟨f', inner, -⟩ | ⟨a', inner, -⟩
    · obtain ⟨b, same, rfl⟩ := beta_app rooted
      simp only [identity, Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, true_and,
        and_true] at same
      subst same
      simp [identity, openBVar]
    · exact (identity_normal f' inner).elim
    · exact (identity_normal a' inner).elim
  · rintro rfl
    exact .root ⟨.bvar 0, identity, rfl, by simp [openBVar]⟩

theorem cbv_selfApplied_next {u : Pattern} : cbvStep selfApplied u ↔ u = identity := by
  constructor
  · intro step
    rcases lowered_apply_cases step with ⟨-, contracts⟩ | ⟨i, x, y, -, at', inner, rfl⟩
    · obtain ⟨b, same, rfl⟩ := beta_app contracts
      simp only [identity, Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, true_and,
        and_true] at same
      subst same
      simp [identity, openBVar]
    · have member := List.mem_of_getElem? at'
      simp only [identity, List.mem_cons, List.not_mem_nil, or_false, or_self] at member
      subst member
      exact (cbv_lam_normal _ y inner).elim
  · rintro rfl
    exact lowered_root cbv_ready_app_lam ⟨.bvar 0, identity, rfl, by simp [openBVar]⟩

theorem cbv_identity_normal : IsNormal cbvStep identity := cbv_lam_normal _

/-- **Negative example: on `I I` call by value is not needed.** It reaches the same normal form as
the unrestricted step, and both terminate. -/
theorem cbv_agrees_on_values :
    results cbvStep selfApplied = results full selfApplied ∧
      Terminates cbvStep selfApplied ∧ Terminates full selfApplied :=
  ⟨by rw [results_of_move cbv_selfApplied_next cbv_identity_normal,
      results_of_move selfApplied_next identity_normal],
    terminates_of_move cbv_selfApplied_next cbv_identity_normal,
    terminates_of_move selfApplied_next identity_normal⟩

/-! ## A strategy can create a normal form -/

/-- `(λ. 0) (0 0)`: the argument is an application of a constant, which no rule rewrites. -/
def unmatched : Pattern := app (lam zero) (app zero zero)

theorem zero_normal : IsNormal full zero := con_normal "Zero"

theorem lam_zero_normal : IsNormal full (lam zero) :=
  lam_normal fun x => by simpa [openBVar] using zero_normal

theorem app_zero_normal : IsNormal full (app zero zero) := by
  intro u step
  rcases app_cases step with rooted | ⟨f', inner, -⟩ | ⟨a', inner, -⟩
  · obtain ⟨b, same, -⟩ := beta_app rooted
    simp at same
  · exact zero_normal f' inner
  · exact zero_normal a' inner

/-- The unrestricted step contracts `(λ. 0) (0 0)` only at the root. -/
theorem unmatched_next {u : Pattern} : full unmatched u ↔ u = zero := by
  constructor
  · intro step
    rcases app_cases step with rooted | ⟨f', inner, -⟩ | ⟨a', inner, -⟩
    · obtain ⟨b, same, rfl⟩ := beta_app rooted
      simp only [Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, true_and,
        and_true] at same
      subst same
      simp [openBVar]
    · exact (lam_zero_normal f' inner).elim
    · exact (app_zero_normal a' inner).elim
  · rintro rfl
    exact .root ⟨zero, app zero zero, rfl, by simp [openBVar]⟩

theorem cbv_zero_normal : IsNormal cbvStep zero := lowered_con_normal (beta_con "Zero")

theorem zero_not_cbvValue : cbv.isValue zero = false := by
  simp [Declaration.isValue, TermView.ofPattern, cbv]

/-- Under call by value `0 0` does not move: `0` is no value, and no rule rewrites it. -/
theorem cbv_app_zero_normal : IsNormal cbvStep (app zero zero) := by
  intro u step
  rcases lowered_apply_cases step with ⟨ready, -⟩ | ⟨i, x, y, reached, at', inner, -⟩
  · obtain ⟨v, at', value⟩ := ready "App" [zero, zero] rfl 0 (by simp [cbv])
    simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
    subst at'
    rw [zero_not_cbvValue] at value
    cases value
  · rcases i with _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      exact cbv_zero_normal y inner
    · simp [FrameSet.reached, cbv, Declaration.isValue, TermView.ofPattern] at reached
    · simp at at'

/-- Call by value evaluates the argument `0 0`, and inside it the constant `0`, which is no value
and which no rule rewrites: the term has no call-by-value successor. -/
theorem cbv_unmatched_normal : IsNormal cbvStep unmatched := by
  intro u step
  rcases lowered_apply_cases step with ⟨ready, -⟩ | ⟨i, x, y, -, at', inner, -⟩
  · obtain ⟨v, at', value⟩ := ready "App" [lam zero, app zero zero] rfl 1 (by simp [cbv])
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
    subst at'
    simp [Declaration.isValue, TermView.ofPattern, cbv] at value
  · rcases i with _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      exact cbv_lam_normal _ y inner
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      exact cbv_app_zero_normal y inner
    · simp at at'

/-- **A strategy can create a normal form.** Call by value stops at `(λ. 0) (0 0)`, reporting the
unmatched `0 0`, where the unrestricted step still contracts the root and reaches `0`. -/
theorem cbv_creates_normal_form :
    results cbvStep unmatched = {unmatched} ∧ results full unmatched = {zero} ∧
      unmatched ∉ results full unmatched :=
  ⟨results_of_normal cbv_unmatched_normal, results_of_move unmatched_next zero_normal,
    fun reached => reached.2 zero (unmatched_next.mpr rfl)⟩

theorem cbn_zero_normal : IsNormal cbnStep zero := lowered_con_normal (beta_con "Zero")

/-- Call by name contracts `(λ. 0) (0 0)` at the root, as the unrestricted step does. -/
theorem cbn_unmatched_next {u : Pattern} : cbnStep unmatched u ↔ u = zero := by
  constructor
  · intro step
    rcases lowered_apply_cases step with ⟨-, contracts⟩ | ⟨i, x, y, reached, at', inner, rfl⟩
    · obtain ⟨b, same, rfl⟩ := beta_app contracts
      simp only [Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, true_and,
        and_true] at same
      subst same
      simp [openBVar]
    · rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
        subst at'
        exact (cbn_lam_normal _ y inner).elim
      · rcases i with _ | i <;> simp [FrameSet.reached, cbn] at reached
  · rintro rfl
    exact lowered_root (cbn_ready (lam_value (by decide) _)) ⟨zero, app zero zero, rfl, by simp [openBVar]⟩

/-- On `(λ. 0) (0 0)` call by name observes what the unrestricted step observes. -/
theorem cbn_results_unmatched : results cbnStep unmatched = results full unmatched := by
  rw [results_of_move cbn_unmatched_next cbn_zero_normal, results_of_move unmatched_next zero_normal]

/-! ## Laziness of `if` -/

/-- `if c then t else e`. -/
abbrev ifThen (c t e : Pattern) : Pattern := .apply "If" [c, t, e]

/-- Selecting a branch of `If`, and a `Loop` that steps to itself. -/
def ifRoot (t u : Pattern) : Prop :=
  (∃ x y, t = ifThen (con "True") x y ∧ u = x) ∨ (∃ x y, t = ifThen (con "False") x y ∧ u = y) ∨
    (t = con "Loop" ∧ u = con "Loop")

/-- **The unrestricted step of `if`**: a selection or `Loop` inside any argument. -/
abbrev fullIf : Pattern → Pattern → Prop := Framed FrameSet.arguments ifRoot

/-- `If` evaluates its condition only. -/
def lazyIf : Declaration TermView.ofPattern := ⟨["True", "False", "Zero"], fun c => if c = "If" then [0] else []⟩

/-- `If` evaluates its condition and both branches. -/
def strictIf : Declaration TermView.ofPattern :=
  ⟨["True", "False", "Zero"], fun c => if c = "If" then [0, 1, 2] else []⟩

/-- Lazy `if`. -/
abbrev lazyStep : Pattern → Pattern → Prop := lazyIf.Lowered ifRoot

/-- Strict `if`, evaluating both branches. -/
abbrev strictStep : Pattern → Pattern → Prop := strictIf.Lowered ifRoot

/-- `if True then 0 else Loop`. -/
def ifLoop : Pattern := ifThen (con "True") zero (con "Loop")

/-- `if True then 0 else False`. -/
def ifDone : Pattern := ifThen (con "True") zero (con "False")

theorem ifRoot_con {c : String} {u : Pattern} (rooted : ifRoot (con c) u) : c = "Loop" ∧ u = con "Loop" := by
  rcases rooted with ⟨_, _, same, -⟩ | ⟨_, _, same, -⟩ | ⟨same, rfl⟩
  · simp at same
  · simp at same
  · simp only [Pattern.apply.injEq, and_true] at same
    exact ⟨same, rfl⟩

theorem con_normal_if {c : String} (notLoop : c ≠ "Loop") : IsNormal fullIf (con c) := by
  intro u step
  exact notLoop (ifRoot_con (framed_constant.mp step)).1

theorem true_normal : IsNormal fullIf (con "True") := con_normal_if (by decide)
theorem false_normal : IsNormal fullIf (con "False") := con_normal_if (by decide)
theorem zero_normal_if : IsNormal fullIf zero := con_normal_if (by decide)

/-- `Loop` steps only to itself. -/
theorem loop_next {u : Pattern} : fullIf (con "Loop") u ↔ u = con "Loop" :=
  ⟨fun step => (ifRoot_con (framed_constant.mp step)).2, by rintro rfl; exact .root (.inr (.inr ⟨rfl, rfl⟩))⟩

/-- An `If` moves at the root or inside one of its three arguments. -/
theorem if_cases {c t e u : Pattern} (step : fullIf (ifThen c t e) u) :
    ifRoot (ifThen c t e) u ∨ (∃ c', fullIf c c' ∧ u = ifThen c' t e) ∨
      (∃ t', fullIf t t' ∧ u = ifThen c t' e) ∨ (∃ e', fullIf e e' ∧ u = ifThen c t e') := by
  rcases framed_apply_cases step with rooted | ⟨i, x, y, -, at', inner, rfl⟩ |
    ⟨i, _, _, _, _, _, _, frame, -⟩
  · exact .inl rooted
  · rcases i with _ | _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      exact .inr (.inl ⟨y, inner, rfl⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      exact .inr (.inr (.inl ⟨y, inner, rfl⟩))
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      exact .inr (.inr (.inr ⟨y, inner, rfl⟩))
    · simp at at'
  · cases frame

theorem ifRoot_true {t e u : Pattern} (rooted : ifRoot (ifThen (con "True") t e) u) : u = t := by
  rcases rooted with ⟨_, _, same, rfl⟩ | ⟨_, _, same, -⟩ | ⟨same, -⟩
  · simp only [Pattern.apply.injEq, List.cons.injEq, true_and, and_true] at same
    exact same.1.symm
  · simp at same
  · simp at same

/-- `if True then 0 else Loop` selects `0` at the root, or rewrites `Loop` to itself. -/
theorem ifLoop_next {u : Pattern} : fullIf ifLoop u ↔ u = zero ∨ u = ifLoop := by
  constructor
  · intro step
    rcases if_cases step with rooted | ⟨c', inner, -⟩ | ⟨t', inner, -⟩ | ⟨e', inner, rfl⟩
    · exact .inl (ifRoot_true rooted)
    · exact (true_normal c' inner).elim
    · exact (zero_normal_if t' inner).elim
    · obtain rfl := loop_next.mp inner
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact .root (.inl ⟨zero, con "Loop", rfl, rfl⟩)
    · exact .argument (i := 2) (x := con "Loop") rfl rfl (loop_next.mpr rfl)

/-- `if True then 0 else False` selects `0` at the root, and nothing else moves. -/
theorem ifDone_next {u : Pattern} : fullIf ifDone u ↔ u = zero := by
  constructor
  · intro step
    rcases if_cases step with rooted | ⟨c', inner, -⟩ | ⟨t', inner, -⟩ | ⟨e', inner, -⟩
    · exact ifRoot_true rooted
    · exact (true_normal c' inner).elim
    · exact (zero_normal_if t' inner).elim
    · exact (false_normal e' inner).elim
  · rintro rfl
    exact .root (.inl ⟨zero, con "False", rfl, rfl⟩)

theorem ifRoot_none {c : String} (notLoop : c ≠ "Loop") (u : Pattern) : ¬ ifRoot (con c) u :=
  fun rooted => notLoop (ifRoot_con rooted).1

theorem lazy_zero_normal : IsNormal lazyStep zero := lowered_con_normal (ifRoot_none (by decide))
theorem strict_zero_normal : IsNormal strictStep zero := lowered_con_normal (ifRoot_none (by decide))
theorem lazy_true_normal : IsNormal lazyStep (con "True") := lowered_con_normal (ifRoot_none (by decide))

theorem if_ready {d : Declaration TermView.ofPattern} {c t e : Pattern}
    (values : ∀ q ∈ d.strict "If", ∃ v, [c, t, e][q]? = some v ∧ d.isValue v = true) :
    d.Ready (ifThen c t e) := by
  intro c' args viewed q member
  simp only [TermView.ofPattern, Option.some.injEq, Prod.mk.injEq] at viewed
  obtain ⟨rfl, rfl⟩ := viewed
  exact values q member

theorem con_value {d : Declaration TermView.ofPattern} {c : String} (value : c ∈ d.values) :
    d.isValue (con c) = true := by
  simp [Declaration.isValue, TermView.ofPattern, value]

/-- The lazy declaration selects the branch at once. -/
theorem lazy_true_next {t e u : Pattern} : lazyStep (ifThen (con "True") t e) u ↔ u = t := by
  constructor
  · intro step
    rcases lowered_apply_cases step with ⟨-, rooted⟩ | ⟨i, x, y, reached, at', inner, -⟩
    · exact ifRoot_true rooted
    · rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
        subst at'
        exact (lazy_true_normal y inner).elim
      · rcases i with _ | _ | i <;> simp [FrameSet.reached, lazyIf] at reached
  · rintro rfl
    refine lowered_root (if_ready fun q member => ?_) (.inl ⟨_, _, rfl, rfl⟩)
    simp only [lazyIf, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact ⟨con "True", rfl, con_value (by decide)⟩

theorem lazy_ifLoop_next {u : Pattern} : lazyStep ifLoop u ↔ u = zero := lazy_true_next
theorem lazy_ifDone_next {u : Pattern} : lazyStep ifDone u ↔ u = zero := lazy_true_next

theorem strict_con_normal {c : String} (notLoop : c ≠ "Loop") : IsNormal strictStep (con c) :=
  lowered_con_normal (ifRoot_none notLoop)

/-- `Loop` steps only to itself under the strict declaration too. -/
theorem strict_loop_next {u : Pattern} : strictStep (con "Loop") u ↔ u = con "Loop" := by
  constructor
  · intro step
    exact (ifRoot_con (framed_constant.mp ((lowered_iff_framed strictIf).mp step)).2).2
  · rintro rfl
    exact lowered_root (fun c args viewed q member => by
      simp only [TermView.ofPattern, Option.some.injEq, Prod.mk.injEq] at viewed
      obtain ⟨rfl, rfl⟩ := viewed
      simp [strictIf] at member) (.inr (.inr ⟨rfl, rfl⟩))

/-- Strict `if` steps `if True then 0 else Loop` only to itself: it evaluates the discarded `Loop`. -/
theorem strict_ifLoop_next {u : Pattern} : strictStep ifLoop u ↔ u = ifLoop := by
  constructor
  · intro step
    rcases lowered_apply_cases step with ⟨ready, -⟩ | ⟨i, x, y, -, at', inner, rfl⟩
    · obtain ⟨v, at', value⟩ := ready "If" [con "True", zero, con "Loop"] rfl 2 (by simp [strictIf])
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      simp [Declaration.isValue, TermView.ofPattern, strictIf] at value
    · rcases i with _ | _ | _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
        subst at'
        exact (strict_con_normal (by decide) y inner).elim
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
        subst at'
        exact (strict_con_normal (by decide) y inner).elim
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
        subst at'
        obtain rfl := strict_loop_next.mp inner
        rfl
      · simp at at'
  · rintro rfl
    exact lowered_argument (i := 2) (x := con "Loop") rfl rfl (strict_loop_next.mpr rfl)

/-- Strict `if` selects `0` from `if True then 0 else False`, whose branches are values. -/
theorem strict_ifDone_next {u : Pattern} : strictStep ifDone u ↔ u = zero := by
  constructor
  · intro step
    rcases lowered_apply_cases step with ⟨-, rooted⟩ | ⟨i, x, y, -, at', inner, -⟩
    · exact ifRoot_true rooted
    · have member := List.mem_of_getElem? at'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact (strict_con_normal (by decide) y inner).elim
      · exact (strict_con_normal (by decide) y inner).elim
      · exact (strict_con_normal (by decide) y inner).elim
  · rintro rfl
    refine lowered_root (if_ready fun q member => ?_) (.inl ⟨_, _, rfl, rfl⟩)
    simp only [strictIf, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨con "True", rfl, con_value (by decide)⟩
    · exact ⟨zero, rfl, con_value (by decide)⟩
    · exact ⟨con "False", rfl, con_value (by decide)⟩

/-- **Lazy `if` is needed for termination**: every lazy run from `if True then 0 else Loop` ends,
and the unrestricted step can rewrite the discarded branch forever. -/
theorem lazyIf_needed : Needed Terminates lazyStep fullIf :=
  needed_for_termination_of_move lazy_ifLoop_next lazy_zero_normal ifLoop_next

/-- The lazy declaration and the unrestricted step reach the same normal forms there: the need is a
must-observation. -/
theorem lazyIf_results_agree : results lazyStep ifLoop = results fullIf ifLoop :=
  results_agree_of_move lazy_ifLoop_next lazy_zero_normal ifLoop_next zero_normal_if

/-- **Evaluating both branches strictly reaches no normal form**, where the unrestricted step
reaches `0`. -/
theorem strictIf_needed : Needed results strictStep fullIf :=
  needed_of_stuck strict_ifLoop_next ifLoop_next zero_normal_if

/-- **Negative example: on `if True then 0 else False` neither declaration is needed.** All three
reach the normal form `0` and nothing else, and every run ends. -/
theorem if_values_agree :
    results lazyStep ifDone = results fullIf ifDone ∧
      results strictStep ifDone = results fullIf ifDone ∧
      Terminates lazyStep ifDone ∧ Terminates strictStep ifDone ∧ Terminates fullIf ifDone :=
  ⟨by rw [results_of_move lazy_ifDone_next lazy_zero_normal, results_of_move ifDone_next zero_normal_if],
    by rw [results_of_move strict_ifDone_next strict_zero_normal, results_of_move ifDone_next zero_normal_if],
    terminates_of_move lazy_ifDone_next lazy_zero_normal,
    terminates_of_move strict_ifDone_next strict_zero_normal,
    terminates_of_move ifDone_next zero_normal_if⟩

/-! ## Axiom audit -/

#print axioms cbv_needed
#print axioms cbn_results_dropOmega
#print axioms cbn_needed_for_termination
#print axioms cbv_agrees_on_values
#print axioms cbv_creates_normal_form
#print axioms cbn_results_unmatched
#print axioms lazyIf_needed
#print axioms lazyIf_results_agree
#print axioms strictIf_needed
#print axioms if_values_agree

end Mettapedia.GSLT.Control.Controls.Need
