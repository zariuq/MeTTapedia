module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Clock
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Replay

/-! # Work bounds for metered actions

The meter observes a clock, a trace and an admissible-state predicate. The bound is preserved
by sequential composition and ordered traversal of the supplied actions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseWork

open PrivateCalls.Schedule (Clock Event)

structure Meter (S : Type) where
  clock : S → Clock
  trace : S → List Event
  admitted : S → Prop

structure Spends {S : Type} (meter : Meter S) (cost : Nat) (before after : S) : Prop where
  admitted : meter.admitted before
  appended : meter.trace before <+: meter.trace after
  limit : (meter.clock after).limit = (meter.clock before).limit
  spent : (meter.clock after).spent ≤ (meter.clock before).spent + cost
  clear : (meter.clock before).denied = false →
    (meter.clock before).spent + cost ≤ (meter.clock before).limit →
    (meter.clock after).denied = false

/-- Every returned state within the support bound respects the shared
clock, with no work denial if the initial state has the declared credit.
The support condition runs backwards through the body, since a
publication in the same table can only enlarge the reply prefix. -/
def Within {S A : Type} (meter : Meter S) (cost : Nat)
    (action : StateT S (Except String) A) (post : A → Prop := fun _ => True) : Prop :=
  ∀ ⦃before after value⦄, meter.admitted after → action.run before = .ok (value,after) →
    Spends meter cost before after ∧ post value

namespace Within

variable {S A B : Type} {meter : Meter S} {c d : Nat}

theorem weaken {action : StateT S (Except String) A} {post next : A → Prop}
    (within : Within meter c action post) (le : c ≤ d) (transfer : ∀ a, post a → next a) :
    Within meter d action next := by
  intro before after value admitted ran
  obtain ⟨step,result⟩ := within admitted ran
  exact ⟨⟨step.admitted, step.appended, step.limit, Nat.le_trans step.spent (Nat.add_le_add_left le _),
    fun openClock ample => step.clear openClock (Nat.le_trans (Nat.add_le_add_left le _) ample)⟩,
    transfer value result⟩

theorem widen {action : StateT S (Except String) A} {post : A → Prop}
    (within : Within meter c action post) (le : c ≤ d) : Within meter d action post :=
  within.weaken le fun _ h => h

theorem pure {post : A → Prop} (value : A) (accepted : post value) :
    Within meter c (pure value) post := by
  intro before after actual admitted ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
  exact ⟨⟨admitted,List.prefix_refl _,rfl,Nat.le_add_right _ _,fun h _ => h⟩,accepted⟩

theorem run_bind_ok {first : StateT S (Except String) A} {next : A → StateT S (Except String) B}
    {before after : S} {out : B} (ran : (first >>= next).run before = .ok (out,after)) :
    ∃ value middle, first.run before = .ok (value,middle) ∧ (next value).run middle = .ok (out,after) := by
  rw [StateT.run_bind] at ran
  change (first.run before).bind (fun pair => (next pair.1).run pair.2) = _ at ran
  cases entered : first.run before with
  | error reason => rw [entered] at ran; cases ran
  | ok pair =>
    rcases pair with ⟨value,middle⟩
    exact ⟨value,middle,rfl,by simpa [entered,Except.bind] using ran⟩

theorem bindCost {first : StateT S (Except String) A} {next : A → StateT S (Except String) B}
    {post : A → Prop} {result : B → Prop} {cost : A → Nat}
    (left : Within meter c first post) (right : ∀ a, Within meter (cost a) (next a) result)
    (bound : ∀ a, post a → cost a ≤ d) :
    Within meter (c + d) (first >>= next) result := by
  intro before after value admitted ran
  obtain ⟨a,middle,entered,continued⟩ := run_bind_ok ran
  obtain ⟨two,result⟩ := right a admitted continued
  obtain ⟨one,good⟩ := left two.admitted entered
  have costLe := bound a good
  refine ⟨⟨one.admitted,one.appended.trans two.appended,two.limit.trans one.limit,?_,?_⟩,result⟩
  · have h₁ := one.spent
    have h₂ := two.spent
    omega
  · intro clear ample
    refine two.clear (one.clear clear (by omega)) ?_
    have h := one.spent
    rw [one.limit]
    omega

theorem bind {first : StateT S (Except String) A} {next : A → StateT S (Except String) B}
    {post : A → Prop} {result : B → Prop}
    (left : Within meter c first post) (right : ∀ a, Within meter d (next a) result) :
    Within meter (c + d) (first >>= next) result :=
  bindCost left right fun _ _ => Nat.le_refl _

theorem mapResult {action : StateT S (Except String) A} {post : A → Prop} {result : B → Prop}
    (within : Within meter c action post) (f : A → B) (transfer : ∀ a, post a → result (f a)) :
    Within meter c (action >>= fun a => Pure.pure (f a)) result := by
  intro before after value admitted ran
  obtain ⟨a,middle,entered,last⟩ := run_bind_ok ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj last)
  obtain ⟨spent,accepted⟩ := within admitted entered
  exact ⟨spent,transfer a accepted⟩

theorem liftBind {first : Except String A} {next : A → StateT S (Except String) B}
    {post : B → Prop} (rest : ∀ a, first = .ok a → Within meter c (next a) post) :
    Within meter c (monadLift first >>= next) post := by
  intro before after value admitted ran
  rw [StateT.run_bind] at ran
  change ((StateT.lift first).run before).bind (fun pair => (next pair.1).run pair.2) = _ at ran
  rw [StateT.run_lift] at ran
  cases first with
  | error reason => cases ran
  | ok a => exact rest a rfl admitted ran

theorem error (reason : String) {post : A → Prop} :
    Within meter c (throw reason) post := by
  intro before after value admitted ran
  cases ran

theorem forM {step : A → StateT S (Except String) Unit} (values : List A) (cost : A → Nat)
    (body : ∀ a ∈ values, Within meter (cost a) (step a)) :
    Within meter (values.map cost).sum (values.forM step) := by
  induction values with
  | nil => exact pure () trivial
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons]
    exact bind (body a (by simp)) fun _ => ih fun x hx => body x (by simp [hx])

theorem findSome {step : A → StateT S (Except String) (Option B)} (values : List A)
    (cost : A → Nat) (body : ∀ a ∈ values, Within meter (cost a) (step a)) :
    Within meter (values.map cost).sum (values.findSomeM? step) := by
  induction values with
  | nil =>
    simp only [List.findSomeM?_nil]
    exact pure none trivial
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.findSomeM?_cons]
    apply bind (body a (by simp))
    intro result
    cases result with
    | none => exact ih fun x hx => body x (by simp [hx])
    | some value => exact pure (some value) trivial

end Within

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseWork
