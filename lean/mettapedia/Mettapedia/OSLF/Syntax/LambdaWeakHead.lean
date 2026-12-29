module

public import Mettapedia.OSLF.Syntax.LambdaContextualRung

/-!
# Call by name on intrinsic lambda terms

Separate a neutral head from an abstraction and a head redex. The
context may be open, and beta instantiates a binding argument in
that very context. A finite observation reports the residual term
when another step is possible.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.LambdaContextualRung.WeakHead

abbrev Exp (Γ : Ctx sig) := Term sig Γ .term

variable {Γ Δ : Ctx sig} {t u v : Exp Γ}

inductive Neutral : Exp Γ → Prop where
  | var (i : Var Γ .term) : Neutral (.var i)
  | app {f : Exp Γ} (x : Exp Γ) : Neutral f → Neutral (appT f x)

inductive Normal : Exp Γ → Prop where
  | lam (body : Exp (.term :: Γ)) : Normal (lamT body)
  | free {f : Exp Γ} : Neutral f → Normal f

inductive Move : Exp Γ → Exp Γ → Prop where
  | beta (body : Exp (.term :: Γ)) (a : Exp Γ) :
      Move (appT (lamT body) a) (inst body a)
  | head {f g : Exp Γ} (x : Exp Γ) : Move f g → Move (appT f x) (appT g x)

theorem Move.contextual (m : Move t u) : Step Γ t u := by
  induction m with
  | beta b a => exact .beta b a
  | head a _ ih => exact .appCongL a ih

theorem Move.substitute (m : Move t u) (σ : Sub sig Γ Δ) : Move (bind σ t) (bind σ u) := by
  induction m with
  | beta b a =>
    have commute : bind σ (inst b a) = inst (bind (liftSub σ [.term]) b) (bind σ a) :=
      ContextualLinearSubstitution.bind_inst σ b a
    rw [bind_appT, bind_lamT, commute]
    exact .beta _ _
  | head a _ ih => exact .head (bind σ a) ih

inductive View (Γ : Ctx sig) where
  | neutral
  | binder (body : Exp (.term :: Γ))
  | next (target : Exp Γ)

def inspect : Exp Γ → View Γ
  | .var _ => .neutral
  | .op Op.lam (.cons b .nil) => .binder b
  | .op Op.app (.cons f (.cons a .nil)) =>
    match inspect f with
    | .neutral => .neutral
    | .binder b => .next (inst b a)
    | .next g => .next (appT g a)
termination_by source => termSize source
decreasing_by simp only [termSize, argsSize]; omega

theorem inspect_app (f a : Exp Γ) : inspect (appT f a) =
    match inspect f with
    | .neutral => View.neutral
    | .binder b => .next (inst b a)
    | .next g => .next (appT g a) := by
  rw [appT, inspect]

def Describes (source : Exp Γ) : View Γ → Prop
  | .neutral => Neutral source
  | .binder b => source = lamT b
  | .next target => Move source target

theorem describes : ∀ a : Exp Γ, Describes a (inspect a)
  | .var i => by rw [inspect]; exact Neutral.var i
  | .op Op.lam (.cons b .nil) => by rw [inspect]; rfl
  | .op Op.app (.cons f (.cons a .nil)) => by
    have ih := describes f
    change Describes (appT f a) (inspect (appT f a))
    rw [inspect_app]
    cases h : inspect f <;> rw [h] at ih
    · exact Neutral.app a ih
    · unfold Describes at ih
      subst f
      exact Move.beta _ _
    · exact Move.head a ih
termination_by source => termSize source
decreasing_by simp only [termSize, argsSize]; omega

theorem Neutral.inspect_eq (h : Neutral t) : inspect t = .neutral := by
  induction h with
  | var => rw [inspect]
  | app _ _ ih => rw [inspect_app, ih]

theorem move_iff : Move t u ↔ inspect t = .next u := by
  constructor
  · intro step
    induction step with
    | beta => rw [inspect_app, lamT, inspect]
    | head _ _ ih => rw [inspect_app, ih]
  · intro eq
    have d := describes t
    rw [eq] at d
    exact d

theorem Move.unique (m : Move t u) (other : Move t v) : u = v :=
  View.next.inj ((move_iff.mp m).symm.trans (move_iff.mp other))

theorem normal_iff : Normal t ↔ ¬ ∃ u, Move t u := by
  constructor
  · rintro norm ⟨_,m⟩
    have eq := move_iff.mp m
    cases norm with
    | lam => rw [lamT, inspect] at eq; contradiction
    | free h => rw [h.inspect_eq] at eq; contradiction
  · intro blocked
    have d := describes t
    cases h : inspect t <;> rw [h] at d
    · exact .free d
    · unfold Describes at d
      exact d.symm ▸ Normal.lam _
    · exact (blocked ⟨_,d⟩).elim

inductive Steps : Nat → Exp Γ → Exp Γ → Prop where
  | zero (a : Exp Γ) : Steps 0 a a
  | succ {n : Nat} {a b c : Exp Γ} : Move a b → Steps n b c → Steps (n+1) a c

inductive Eval : Exp Γ → Exp Γ → Prop where
  | done {a : Exp Γ} : Normal a → Eval a a
  | step {a b c : Exp Γ} : Move a b → Eval b c → Eval a c

inductive Outcome (Γ : Ctx sig) where
  | value (result : Exp Γ)
  | pending (rest : Exp Γ)

def observe : Nat → Exp Γ → Outcome Γ
  | 0, a => match inspect a with
    | .next _ => .pending a
    | _ => .value a
  | n+1, a => match inspect a with
    | .next b => observe n b
    | _ => .value a

variable {n m : Nat}

theorem Normal.observe_eq (h : Normal t) (k : Nat) : observe k t = .value t := by
  cases k <;> rw [observe] <;> cases eq : inspect t <;> try rfl
  all_goals exact (normal_iff.mp h ⟨_,move_iff.mpr eq⟩).elim

theorem Move.observe_eq (h : Move t u) : observe (n+1) t = observe n u := by
  rw [observe, move_iff.mp h]

theorem Steps.substitute (h : Steps n t u) (σ : Sub sig Γ Δ) :
    Steps n (bind σ t) (bind σ u) := by
  induction h with
  | zero => exact .zero _
  | succ step _ ih => exact .succ (step.substitute σ) ih

theorem Steps.observe_add (h : Steps n t u) (k : Nat) :
    observe (n+k) t = observe k u := by
  induction h with
  | zero => rw [Nat.zero_add]
  | succ step _ ih => rw [Nat.succ_add, step.observe_eq, ih]

theorem Steps.reaches (h : Steps n t u) (normal : Normal u) (enough : n ≤ m) :
    observe m t = .value u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le enough
  rw [h.observe_add, normal.observe_eq]

theorem Steps.blocked (h : Steps n t u) (more : Move u v) :
    observe n t = .pending u := by
  rw [← Nat.add_zero n, h.observe_add, observe, move_iff.mp more]

/-- Every value comes with a bound on the number of head steps. A
pending answer comes with an exact prefix and one further redex. -/
theorem exact_result (n : Nat) (t : Exp Γ) :
    match observe n t with
    | .value a => ∃ k ≤ n, Steps k t a ∧ Normal a
    | .pending a => Steps n t a ∧ ∃ b, Move a b := by
  induction n generalizing t with
  | zero =>
    by_cases h : ∃ a, Move t a
    · obtain ⟨a,step⟩ := h
      rw [observe, move_iff.mp step]
      exact ⟨.zero _,a,step⟩
    · rw [(normal_iff.mpr h).observe_eq]
      exact ⟨0, le_rfl, .zero _, normal_iff.mpr h⟩
  | succ n ih =>
    by_cases h : ∃ a, Move t a
    · obtain ⟨a,step⟩ := h
      rw [step.observe_eq]
      specialize ih a
      cases eq : observe n a <;> rw [eq] at ih
      · obtain ⟨k,bound,steps,normal⟩ := ih
        exact ⟨k+1, Nat.succ_le_succ bound, .succ step steps, normal⟩
      · exact ⟨.succ step ih.1, ih.2⟩
    · rw [(normal_iff.mpr h).observe_eq]
      exact ⟨0, Nat.zero_le _, .zero _, normal_iff.mpr h⟩

theorem value_iff : observe n t = .value u ↔ ∃ k ≤ n, Steps k t u ∧ Normal u := by
  constructor
  · intro eq
    have spec := exact_result n t
    rw [eq] at spec
    exact spec
  · rintro ⟨_,le,h,norm⟩
    exact h.reaches norm le

theorem pending_iff : observe n t = .pending u ↔ Steps n t u ∧ ∃ v, Move u v := by
  constructor
  · intro eq
    have spec := exact_result n t
    rw [eq] at spec
    exact spec
  · rintro ⟨h,_,step⟩
    exact h.blocked step

theorem eval_iff : Eval t u ↔ ∃ n, observe n t = .value u := by
  constructor
  · intro eval
    induction eval with
    | done h => exact ⟨0,h.observe_eq _⟩
    | step h _ ih =>
      obtain ⟨n,eq⟩ := ih
      exact ⟨n+1,h.observe_eq.trans eq⟩
  · rintro ⟨n,eq⟩
    obtain ⟨k,bound,steps,norm⟩ := value_iff.mp eq
    clear eq bound
    induction steps with
    | zero => exact .done norm
    | succ step _ ih => exact .step step (ih norm)

theorem Eval.unique (h : Eval t u) (other : Eval t v) : u = v := by
  obtain ⟨_,a⟩ := eval_iff.mp h
  obtain ⟨_,b⟩ := eval_iff.mp other
  obtain ⟨k,_,l,nu⟩ := value_iff.mp a
  obtain ⟨j,_,r,nv⟩ := value_iff.mp b
  exact Outcome.value.inj ((l.reaches nu (Nat.le_max_left k j)).symm.trans
    (r.reaches nv (Nat.le_max_right k j)))

/-- A substitution can expose a new redex under a formerly neutral
head. It cannot change the length or endpoint of a pending prefix
except by substituting into that endpoint. -/
theorem pending_substitute (h : observe n t = .pending u) (σ : Sub sig Γ Δ) :
    observe n (bind σ t) = .pending (bind σ u) := by
  obtain ⟨steps,_,step⟩ := pending_iff.mp h
  exact (steps.substitute σ).blocked (step.substitute σ)

theorem resume (h : observe n t = .pending u) (k : Nat) :
    observe (n+k) t = observe k u := (pending_iff.mp h).1.observe_add k

def self : Exp [.term] := appT (.var .zero) (.var .zero)
def delta : Exp [] := lamT self
def loop : Exp [] := appT delta delta

theorem loop_step : Move loop loop := by
  have same : inst self delta = loop := by
    have plug : inst (Term.var (Var.zero : Var [Srt.term] Srt.term)) delta = delta :=
      inst_hole delta
    exact congrArg₂ (appT (Γ := [])) plug plug
  exact same ▸ Move.beta self delta

theorem endless (n : Nat) : observe n loop = .pending loop := by
  induction n with
  | zero => exact (Steps.zero loop).blocked loop_step
  | succ n ih => exact loop_step.observe_eq.trans ih

theorem neutral_can_change (n : Nat) :
    observe n self = .value self ∧ observe n (inst self delta) = .pending loop := by
  have norm : Normal self := .free (.app _ (.var _))
  have same : inst self delta = loop := (Move.beta self delta).unique loop_step
  exact ⟨norm.observe_eq n, same.symm ▸ endless n⟩

theorem no_value (t : Exp []) : ¬ Eval loop t := by
  intro eval
  obtain ⟨n,eq⟩ := eval_iff.mp eval
  rw [endless] at eq
  contradiction

end Mettapedia.OSLF.Binding.LambdaContextualRung.WeakHead
