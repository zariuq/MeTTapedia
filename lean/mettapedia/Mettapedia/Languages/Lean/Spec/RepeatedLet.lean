module

public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Sharing runs of let bindings

In a run of bindings of a common closed type, the same open term can
take its argument from the preceding binding. The last body is allowed
to use the most recent binding and the surrounding context. A reference
to an intermediate result prevents the transformation.

The endomorphism is checked once at an arbitrary variable. A closed
example of its behaviour at the initial value would not suffice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RepeatedLet

open Lean4Lean

/-- Drop a gap between the inner variables and the surrounding context.
An index in the gap has no image. -/
def thin (gap : Nat) : Expr → Nat → Option Expr
  | .bvar i, k =>
    if i < k then some (.bvar i) else if i < k + gap then none else some (.bvar (i - gap))
  | .sort u, _ => some (.sort u)
  | .const c us, _ => some (.const c us)
  | .lit l, _ => some (.lit l)
  | .app f x, k => return .app (← thin gap f k) (← thin gap x k)
  | .lam A b, k => return .lam (← thin gap A k) (← thin gap b (k+1))
  | .forallE A b, k => return .forallE (← thin gap A k) (← thin gap b (k+1))
  | .letE A v b, k => return .letE (← thin gap A k) (← thin gap v k) (← thin gap b (k+1))
  | .proj t i x, k => return .proj t i (← thin gap x k)

theorem thin_lift (gap k : Nat) (e : Expr) : thin gap (e.liftN gap k) k = some e := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.liftN_bvar, thin]
    by_cases h : i < k
    · simp [h]
    · simp [h, show ¬ i + gap < k by omega, show ¬ i + gap < k + gap by omega]
  | _ => simp_all [Expr.liftN, thin]

theorem lift_thin {gap k : Nat} {e r : Expr} (hit : thin gap e k = some r) :
    r.liftN gap k = e := by
  induction e generalizing k r with
  | bvar i =>
    simp only [thin] at hit
    split at hit
    · next h =>
      cases hit
      exact Expr.liftN_bvar_lt h gap
    · split at hit
      · contradiction
      · cases hit
        rw [Expr.liftN_bvar, ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
  | sort | lit | const => cases hit; rfl
  | app f a ihf iha =>
    simp only [thin, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hit
    obtain ⟨_, hf, _, ha, rfl⟩ := hit
    rw [Expr.liftN, ihf hf, iha ha]
  | lam A b iha ihb | forallE A b iha ihb =>
    simp only [thin, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hit
    obtain ⟨_, ha, _, hb, rfl⟩ := hit
    rw [Expr.liftN, iha ha, ihb hb]
  | letE A v b iha ihv ihb =>
    simp only [thin, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hit
    obtain ⟨_, ha, _, hv, _, hb, rfl⟩ := hit
    rw [Expr.liftN, iha ha, ihv hv, ihb hb]
  | proj _ _ x ih =>
    simp only [thin, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hit
    obtain ⟨_, h, rfl⟩ := hit
    rw [Expr.liftN, ih h]

theorem thin_iff {gap k : Nat} {e r : Expr} :
    thin gap e k = some r ↔ e = r.liftN gap k :=
  ⟨fun h => (lift_thin h).symm, fun h => h ▸ thin_lift gap k r⟩

/-- Substitute the newly inserted variable for the one just above it. -/
theorem move (e : Expr) (k : Nat) :
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.liftN_bvar, Expr.inst_bvar, Expr.liftN_bvar]
    by_cases before : i < k
    · rw [ite_eq_left (by omega : i < k + 1), ite_eq_left before]
    by_cases same : i = k
    · subst i
      simp
    rw [ite_eq_right (by omega : ¬ i < k+1), ite_eq_right (by omega : ¬ i+1 < k),
      ite_eq_right (by omega : i+1 ≠ k), Nat.add_sub_cancel]
  | _ => simp_all only [Expr.liftN, Expr.inst]

theorem self_inst {e : Expr} (h : e.ClosedN 1) : e.inst (.bvar 0) = e := by
  have eq := move e 0
  rwa [h.liftN_eq (Nat.le_refl 1)] at eq

def iterate (f : Expr) : Nat → Expr → Expr
  | 0, x => x
  | n+1, x => iterate f n (.app f x)

theorem iterate_add (f : Expr) (n m : Nat) (x : Expr) :
    iterate f (n + m) x = iterate f m (iterate f n x) := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add, iterate]
  | succ n ih => simp only [Nat.succ_add, iterate, ih]

theorem iterate_inst {f : Expr} (hc : f.ClosedN 0) (n : Nat) (x v : Expr) :
    (iterate f n x).inst v = iterate f n (x.inst v) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate, ih, Expr.inst, hc.inst_eq', iterate]

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
  {s : Lean.DefinitionSafety} {Γ : List LocalDecl} {A v b R f : Expr}

local notation "J" => TypedDefEq true pg E eqs U s

/-- A typing under an arbitrary argument remains valid if that
argument is also given a local definition. -/
theorem as_value (closed : EnvClosed E eqs) (a : A.ClosedN 0) (r : R.ClosedN 0)
    (under : J (.cdecl A :: Γ) b b R) (v : Expr) : J (.ldecl A v :: Γ) b b R := by
  have x : J (.ldecl A v :: Γ) (.bvar 0) (.bvar 0) A := by
    simpa only [Expr.lift, a.liftN_eq (Nat.zero_le _)] using
      (TypedDefEq.bvar .zeroL : J (.ldecl A v :: Γ) (.bvar 0) (.bvar 0) A.lift)
  have inserted := under.weakN closed (LiftCtx.succ (LiftCtx.one (d := .ldecl A v)))
  simp only [LocalDecl.liftN, a.liftN_eq (Nat.zero_le _), r.liftN_eq (Nat.zero_le _)] at inserted
  simpa only [move, r.inst_eq'] using inserted.inst_cdecl closed x

theorem under_context (closed : EnvClosed E eqs) (a : A.ClosedN 0) (term : v.ClosedN 1)
    (step : J [.cdecl A] v v A) (Γ : List LocalDecl) : J (.cdecl A :: Γ) v v A := by
  have h := step.weakN closed (LiftCtx.succ (LiftCtx.zero Γ rfl))
  simpa only [LocalDecl.liftN, a.liftN_eq (Nat.zero_le _), term.liftN_eq (Nat.le_refl 1),
    List.append_nil] using h

/-- A function of closed domain and constant codomain may transport
an equation with no conversion of its result type. -/
theorem map {x y : Expr} (r : R.ClosedN 0) (fn : J Γ f f (.forallE A R)) (arg : J Γ x y A) :
    J Γ (.app f x) (.app f y) R := by
  simpa only [r.inst_eq'] using TypedDefEq.appDF fn arg

theorem iterate_congr {x y : Expr} (a : A.ClosedN 0)
    (fn : J Γ f f (.forallE A A)) (arg : J Γ x y A) (n : Nat) :
    J Γ (iterate f n x) (iterate f n y) A := by
  induction n generalizing x y with
  | zero => exact arg
  | succ n ih => exact ih (map a fn arg)

/-- A nonempty sequence of applications. A composition introduces its
own binder. Its two closed subterms may be the very same expression. -/
inductive Power (A f : Expr) : Nat → Expr → Prop
  | one : Power A f 1 f
  | compose {n m : Nat} {left right : Expr} :
      Power A f n left → Power A f m right →
      Power A f (m+n) (.lam A (.app left (.app right (.bvar 0))))

/-- Composition as a term, with the innermost application on the right. -/
def compose (A left right : Expr) := Expr.lam A (.app left (.app right (.bvar 0)))

/-- Binary powering. Only one subproblem is needed at each division by
two, including when the count is odd. The zero case is unused. -/
def powered (A f : Expr) (n : Nat) : Expr :=
  if n ≤ 1 then f else
    let half := powered A f (n / 2)
    let twice := compose A half half
    if n % 2 = 0 then twice else compose A f twice
termination_by n

theorem powered_correct (A f : Expr) (n : Nat) (positive : 0 < n) :
    Power A f n (powered A f n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [powered]
    split
    · have h : n = 1 := by omega
      exact h ▸ Power.one
    · have half := ih (n/2) (by omega) (by omega)
      have twice := Power.compose half half
      dsimp only
      split
      · rw [show n / 2 + n / 2 = n by omega] at twice
        exact twice
      · have result := Power.compose Power.one twice
        rw [show n / 2 + n / 2 + 1 = n by omega] at result
        exact result

structure Endomorphism (A f : Expr) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (s : Lean.DefinitionSafety) : Prop where
  domain : A.ClosedN 0
  scope : f.ClosedN 0
  type : ∀ Γ, ∃ u, TypedDefEq true pg E eqs U s Γ A A (.sort u)
  typed : ∀ Γ, TypedDefEq true pg E eqs U s Γ f f (.forallE A A)

variable {n : Nat} {p : Expr}

theorem newest (a : A.ClosedN 0) : J (.cdecl A :: Γ) (.bvar 0) (.bvar 0) A := by
  simpa only [Expr.lift, a.liftN_eq (Nat.zero_le _)] using
    (TypedDefEq.bvar .zeroC : J (.cdecl A :: Γ) (.bvar 0) (.bvar 0) A.lift)

theorem Endomorphism.compose {g : Expr} (left : Endomorphism A f pg E eqs U s)
    (right : Endomorphism A g pg E eqs U s) :
    Endomorphism A (RepeatedLet.compose A f g) pg E eqs U s := by
  refine ⟨left.domain, ⟨left.domain, left.scope.mono (by decide), right.scope.mono (by decide), Nat.zero_lt_succ _⟩,
    left.type, fun Γ => ?_⟩
  obtain ⟨_, formed⟩ := left.type Γ
  exact .lamDF formed (map left.domain (left.typed _) (map right.domain (right.typed _) (newest left.domain)))

theorem Power.endomorphism (op : Endomorphism A f pg E eqs U s)
    (shape : Power A f n p) : Endomorphism A p pg E eqs U s := by
  induction shape with
  | one => exact op
  | compose _ _ first second => exact first.compose second

theorem compose_at {g x : Expr} (left : Endomorphism A f pg E eqs U s)
    (right : Endomorphism A g pg E eqs U s) (arg : J Γ x x A) :
    J Γ (.app (compose A f g) x) (.app f (.app g x)) A := by
  have body : J (.cdecl A :: Γ) (.app f (.app g (.bvar 0))) (.app f (.app g (.bvar 0))) A :=
    map left.domain (left.typed _) (map right.domain (right.typed _) (newest left.domain))
  simpa only [compose, Expr.inst, left.scope.inst_eq', right.scope.inst_eq', left.domain.inst_eq',
    Expr.instVar, Nat.lt_irrefl, ite_false, ite_true, Expr.liftN_zero] using TypedDefEq.beta body arg

/-- The balanced call and every single application in the unrolled
call have a common type. The result is a typed equation. -/
theorem Power.application (op : Endomorphism A f pg E eqs U s) (shape : Power A f n p)
    {x : Expr} (arg : J Γ x x A) : J Γ (.app p x) (iterate f n x) A := by
  induction shape generalizing x with
  | one => exact map op.domain (op.typed _) arg
  | @compose n m l r first second left right =>
    rw [iterate_add]
    have L := first.endomorphism op
    have R := second.endomorphism op
    have inner := right arg
    exact .trans (compose_at L R arg) (.trans (map op.domain (L.typed _) inner)
      (left (.trans (.symm inner) inner)))

/-- The uncompressed suffix has `n+1` remaining bindings. At each
additional binding the last variable stays at zero. Only the captured
environment of the final body moves. -/
def tower (A v : Expr) : Nat → Expr → Expr
  | 0, tail => .letE A v tail
  | n+1, tail => .letE A v (tower A v n (tail.liftN 1 1))

/-- The spelling actually encountered before thinning. -/
def bindings (A v : Expr) : Nat → Expr → Expr
  | 0, tail => tail
  | n+1, tail => .letE A v (bindings A v n tail)

theorem tower_eq (A v : Expr) (n : Nat) (tail : Expr) :
    tower A v n tail = bindings A v (n+1) (tail.liftN n 1) := by
  induction n generalizing tail with
  | zero => rw [Expr.liftN_zero]; rfl
  | succ n ih =>
    rw [tower, bindings, ih, Expr.liftN_liftN_merge _ 1 n 1 1 (by decide) (by decide)]
    rw [Nat.add_comm 1]

structure Step (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat)
    (s : Lean.DefinitionSafety) (A v : Expr) : Prop where
  closed : EnvClosed E eqs
  kind : ∃ u, TypedDefEq true pg E eqs U s [] A A (.sort u)
  body : TypedDefEq true pg E eqs U s [.cdecl A] v v A

namespace Step

variable (op : Step pg E eqs U s A v)

include op

theorem domain : A.ClosedN 0 := by
  obtain ⟨_, h⟩ := op.kind
  exact (h.closedN op.closed trivial).1

theorem scope : v.ClosedN 1 :=
  (op.body.closedN op.closed ⟨trivial, op.domain⟩).1

theorem function : Endomorphism A (.lam A v) pg E eqs U s := by
  obtain ⟨u, h⟩ := op.kind
  exact ⟨op.domain, ⟨op.domain, op.scope⟩, fun Γ => ⟨u, h.weak0 op.closed Γ⟩,
    fun Γ => (TypedDefEq.lamDF h op.body).weak0 op.closed Γ⟩

theorem value (arg : J Γ (.bvar 0) (.bvar 0) A) : J Γ v v A := by
  have result := (under_context op.closed op.domain op.scope op.body Γ).inst_cdecl op.closed arg
  rwa [self_inst op.scope, op.domain.inst_eq'] at result

theorem start (arg : J Γ (.bvar 0) (.bvar 0) A) :
    J Γ (.app (.lam A v) (.bvar 0)) v A := by
  have result := TypedDefEq.beta (under_context op.closed op.domain op.scope op.body Γ) arg
  rwa [self_inst op.scope, op.domain.inst_eq'] at result

theorem next_arg : J (.ldecl A v :: Γ) (.bvar 0) (.bvar 0) A := by
  simpa only [Expr.lift, op.domain.liftN_eq (Nat.zero_le _)] using
    (TypedDefEq.bvar .zeroL : J (.ldecl A v :: Γ) (.bvar 0) (.bvar 0) A.lift)

theorem through (result : R.ClosedN 0) (good : J (.cdecl A :: Γ) b b R) :
    J (.cdecl A :: .ldecl A v :: Γ) (b.liftN 1 1) (b.liftN 1 1) R := by
  have h := good.weakN op.closed (LiftCtx.succ (LiftCtx.one (d := .ldecl A v)))
  simpa only [LocalDecl.liftN, op.domain.liftN_eq (Nat.zero_le _), result.liftN_eq (Nat.zero_le _)] using h

/-- Each original binding is typed. The argument in the shorter term is
the result of the same sequence of steps. Intermediate values may
depend on the first variable of the original context. -/
theorem expand (n : Nat) (result : R.ClosedN 0) (arg : J Γ (.bvar 0) (.bvar 0) A)
    (good : J (.cdecl A :: Γ) b b R) :
    J Γ (tower A v n b) (.app (.lam A b) (iterate (.lam A v) (n+1) (.bvar 0))) R := by
  induction n generalizing Γ b with
  | zero =>
    have hv := op.value arg
    have reduce := TypedDefEq.zeta rfl hv (as_value op.closed op.domain result good v)
    have beta := TypedDefEq.beta good hv
    rw [result.inst_eq'] at reduce beta
    obtain ⟨_, form⟩ := op.function.type Γ
    exact .trans reduce (.trans (.symm beta) (map result (.lamDF form good) (.symm (op.start arg))))
  | succ n ih =>
    have hv := op.value arg
    have next := ih op.next_arg (op.through result good)
    have reduce := TypedDefEq.zeta rfl hv (.trans next (.symm next))
    have moved := next.inst_ldecl op.closed hv
    rw [result.inst_eq'] at reduce moved
    rw [Expr.inst, Expr.inst, op.domain.inst_eq', Expr.inst_lift_self,
      iterate_inst op.function.scope, Expr.inst_bvar_self, Expr.liftN_zero] at moved
    obtain ⟨_, form⟩ := op.function.type Γ
    have along := iterate_congr op.domain (op.function.typed Γ) (.symm (op.start arg)) (n+1)
    exact .trans reduce (.trans moved (map result (.lamDF form good) along))

end Step

/-- A local ascription asks for the body at the fixed result type in
the context of an arbitrary argument. It does not expose a premise
about a particular value of that argument. -/
def ascribe (R b : Expr) := Expr.letE R b (.bvar 0)

theorem ascribe_eq (r : R.ClosedN 0) (good : J Γ b b R) : J Γ (ascribe R b) b R := by
  have x : J (.ldecl R b :: Γ) (.bvar 0) (.bvar 0) R := by
    simpa only [Expr.lift, r.liftN_eq (Nat.zero_le _)] using
      (TypedDefEq.bvar .zeroL : J (.ldecl R b :: Γ) (.bvar 0) (.bvar 0) R.lift)
  have reduced := TypedDefEq.zeta rfl good x
  rwa [Expr.inst_bvar_self, Expr.liftN_zero, r.inst_eq'] at reduced

/-- Only the last result of the run and the outer variables survive.
The first binding remains, so its value is checked where it occurred. -/
def compact (A v R : Expr) (count : Nat) (tail : Expr) :=
  Expr.letE A v (.app (.lam A (ascribe R tail)) (.app (powered A (.lam A v) count) (.bvar 0)))

/-- The suffix after the first binding contains `n+1` copies. The
test on the original final body checks the absence of all `n` omitted
intermediate variables, including below further binders. -/
theorem Step.compact_eq (op : Step pg E eqs U s A v) (result : R.ClosedN 0)
    (seed : J Γ v v A) {tail : Expr} {n : Nat}
    (read : thin n tail 1 = some b)
    (good : J (.cdecl A :: .ldecl A v :: Γ) b b R) :
    J Γ (bindings A v (n+2) tail) (compact A v R (n+1) b) R := by
  have shape := powered_correct A (.lam A v) (n+1) (Nat.succ_pos n)
  have prepared := shape.application op.function (op.next_arg (Γ := Γ))
  have before := op.expand n result op.next_arg good
  obtain ⟨_, formed⟩ := op.function.type (.ldecl A v :: Γ)
  have together := TypedDefEq.appDF (.lamDF formed (.symm (ascribe_eq result good))) (.symm prepared)
  rw [result.inst_eq'] at together
  obtain ⟨_, kind⟩ := op.function.type Γ
  have full := TypedDefEq.letDF rfl kind seed (.trans before together)
  rw [result.inst_eq', tower_eq, lift_thin read] at full
  exact full

/-- A proof of the shorter presentation is reusable in either
direction wherever equality at this result type is respected. -/
theorem Step.replace (op : Step pg E eqs U s A v) (result : R.ClosedN 0)
    (seed : J Γ v v A) {tail target : Expr} {n : Nat}
    (read : thin n tail 1 = some b)
    (good : J (.cdecl A :: .ldecl A v :: Γ) b b R) :
    J Γ (bindings A v (n+2) tail) target R ↔ J Γ (compact A v R (n+1) b) target R := by
  have eq := op.compact_eq result seed read good
  exact ⟨fun h => .trans (.symm eq) h, fun h => .trans eq h⟩

/-- A captured outer variable moves down, a reference to the last
value stays put, and an intermediate under a lambda is refused. -/
theorem scope_controls :
    thin 65532 (.app (.bvar 65535) (.bvar 0)) 1 = some (.app (.bvar 3) (.bvar 0)) ∧
    thin 65532 (.lam (.sort .zero) (.app (.bvar 1) (.bvar 0))) 1 =
      some (.lam (.sort .zero) (.app (.bvar 1) (.bvar 0))) ∧
    thin 65532 (.lam (.sort .zero) (.bvar 2)) 1 = none ∧
    thin 65532 (.bvar 65533) 1 = some (.bvar 1) := by
  constructor
  · rfl
  · exact ⟨rfl, rfl, rfl⟩

/-- A reader may instead substitute the open body directly and
share the result. The open typing, not a sample at the seed, is used
at each substitution. -/
def substituted (v : Expr) : Nat → Expr → Expr
  | 0, x => x
  | n+1, x => substituted v n (v.inst x)

theorem Step.substitution (op : Step pg E eqs U s A v) (n : Nat) {x : Expr} (seed : J Γ x x A) :
    J Γ (iterate (.lam A v) n x) (substituted v n x) A := by
  induction n generalizing x with
  | zero => exact seed
  | succ n ih =>
    have step := TypedDefEq.beta (under_context op.closed op.domain op.scope op.body Γ) seed
    rw [op.domain.inst_eq'] at step
    exact .trans (iterate_congr op.domain (op.function.typed Γ) step n)
      (ih (.trans (.symm step) step))

/-- The two ways of evaluating a nonempty run agree at the checked
domain, regardless of how the chain of compositions was split. -/
theorem Step.agreement (op : Step pg E eqs U s A v) {x p : Expr}
    (seed : J Γ x x A) (plan : Power A (.lam A v) n p) :
    J Γ (.app p x) (substituted v n x) A :=
  .trans (plan.application op.function seed) (op.substitution n seed)

/-- Prefixes are written from the outermost binding inward. -/
def surround : List (Expr × Expr) → Expr → Expr
  | [], t => t
  | (T, e) :: rest, t => .letE T e (surround rest t)

inductive Prefix (guard : ProjGuardPolicy) (env : Env) (equations : Equation → Prop) (arity : Nat)
    (safety : Lean.DefinitionSafety) :
    List LocalDecl → List (Expr × Expr) → List LocalDecl → Prop where
  | done {ctx : List LocalDecl} : Prefix guard env equations arity safety ctx [] ctx
  | more {ctx last : List LocalDecl} {T e : Expr} {u : VLevel} {rest : List (Expr × Expr)} :
    TypedDefEq true guard env equations arity safety ctx T T (.sort u) →
    TypedDefEq true guard env equations arity safety ctx e e T →
    Prefix guard env equations arity safety (.ldecl T e :: ctx) rest last →
    Prefix guard env equations arity safety ctx ((T, e) :: rest) last

theorem Prefix.wrap {Δ : List LocalDecl} {pairs : List (Expr × Expr)} {x y : Expr}
    (prefixOK : Prefix pg E eqs U s Γ pairs Δ) (closed : R.ClosedN 0)
    (inside : J Δ x y R) : J Γ (surround pairs x) (surround pairs y) R := by
  induction prefixOK with
  | done => exact inside
  | more formed typed _ ih =>
    have proof := TypedDefEq.letDF rfl formed typed (ih inside)
    rwa [closed.inst_eq'] at proof

end Mettapedia.Languages.Lean.Spec.RepeatedLet
