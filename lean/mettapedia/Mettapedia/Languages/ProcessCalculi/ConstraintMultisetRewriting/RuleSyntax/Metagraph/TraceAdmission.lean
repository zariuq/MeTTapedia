module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers

/-! # Admission for pruning a prefix
The observer must predict its next successful observation or refusal, and
licensed adjacent actions must commute for this observer throughout the
admitted region. The whole concrete state need not have decidable equality
or be used as a key. An equality test on two final states supplies neither
of these conditions. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers
open TraceProjections JointRound
variable {I S V : Type} {d : Independence I} {fire : S → I → Option S} {obs : S → V} {region : S → Prop}

structure Observation (fire : S → I → Option S) (obs : S → V) (region : S → Prop) : Prop where
  closed : ∀ {s i t}, region s → fire s i = some t → region t
  predicts : ∀ {s t}, region s → region t → obs s = obs t → ∀ i, (fire s i).map obs = (fire t i).map obs
structure Licence (d : Independence I) (fire : S → I → Option S) (obs : S → V) (region : S → Prop) : Prop
    extends Observation fire obs region where
  square : ∀ {s}, region s → ∀ a b, d.swap a b = true →
    (run fire s [a,b]).map obs = (run fire s [b,a]).map obs

variable (law : Observation fire obs region)

include law in
theorem inside {s t : S} (rs : region s) (w : List I) (step : run fire s w = some t) : region t := by
  induction w generalizing s with
  | nil => cases step; exact rs
  | cons i w ih =>
    obtain ⟨mid,h,tail⟩ := Option.bind_eq_some_iff.mp step
    exact ih (law.closed rs h) tail

private theorem agrees_bind {l r : Option S} (same : l.map obs = r.map obs)
    (f : S → Option S) (lift_ : ∀ a b, l = some a → r = some b → obs a = obs b → (f a).map obs = (f b).map obs) :
    (l.bind f).map obs = (r.bind f).map obs := by
  cases l <;> cases r <;> simp_all

include law in
theorem same_future {s t : S} (ls : region s) (rs : region t) (same : obs s = obs t) (w : List I) :
    (run fire s w).map obs = (run fire t w).map obs := by
  induction w generalizing s t with
  | nil => simpa [run] using same
  | cons i w ih =>
    apply agrees_bind (law.predicts ls rs same i)
    intro a b left right eq
    exact ih (law.closed ls left) (law.closed rs right) eq

theorem swap_observation (cert : Licence d fire obs region) {xs ys : List I} (p : Related d xs ys) (s : S) (inScope : region s) :
    (run fire s xs).map obs = (run fire s ys).map obs := by
  induction p generalizing s with
  | refl => rfl
  | head i _ ih =>
    cases h : fire s i with
    | none => simp [run,h]
    | some t => simpa [run,h] using ih t (cert.closed inScope h)
  | exchange a b w ok =>
    change ((run fire s ([a,b]++w)).map obs) = ((run fire s ([b,a]++w)).map obs)
    rw [run_append,run_append]
    apply agrees_bind (cert.square inScope a b ok)
    intro x y hx hy eq
    exact same_future cert.toObservation (inside cert.toObservation inScope [a,b] hx) (inside cert.toObservation inScope [b,a] hy) eq w
  | trans _ _ l r => exact (l _ inScope).trans (r _ inScope)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers
