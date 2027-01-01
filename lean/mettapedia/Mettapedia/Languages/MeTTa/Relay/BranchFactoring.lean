module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationCheckedTelescopePrograms
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.EmptyRootConversion

/-!
# Extracting a local proof under a dependent continuation

A method is abstracted over its own telescope, then called with an
assignment into the caller's context. A continuation can use the result
zero or more times, including under further binders. Its displayed type
can use the result independently of the term.

We count a particular directed expansion of the transparent call.
Each occurrence can discharge the telescope before other computations.
This counts contractions in the syntax tree. A machine sharing a result
can have a different cost.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.BranchFactoring

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TelescopeAbstraction FormationSensitive

variable {H : Type} {n m k i j : Nat}

abbrev Reduction (s t : Tm H n) :=
  StepCore RootComputation.empty (fun _ _ => False) s t

inductive Steps : Nat → Tm H n → Tm H n → Prop where
  | done {t} : Steps 0 t t
  | next {u v w d} : Reduction u v → Steps d v w → Steps (d + 1) u w

namespace Steps

variable {s t u : Tm H n}

theorem append (p : Steps i s t) (q : Steps j t u) : Steps (i + j) s u := by
  induction p with
  | done => simpa only [Nat.zero_add] using q
  | next step _ ih => rw [Nat.succ_add]; exact .next step (ih q)

theorem split (p : Steps (i + j) s t) : ∃ w, Steps i s w ∧ Steps j w t := by
  induction i generalizing s with
  | zero => exact ⟨s, .done, by simpa only [Nat.zero_add] using p⟩
  | succ i ih =>
    rw [Nat.succ_add] at p
    cases p with
    | next step rest =>
      obtain ⟨w, a, b⟩ := ih rest
      exact ⟨w, .next step a, b⟩

theorem map (p : Steps i s t) (f : Tm H n → Tm H m)
    (cong : ∀ {x y}, Reduction x y → Reduction (f x) (f y)) :
    Steps i (f s) (f t) := by
  induction p with
  | done => exact .done
  | next step _ ih => exact .next (cong step) ih

theorem substitute (p : Steps i s t) (τ : Sub H n m) :
    Steps i (subst τ s) (subst τ t) :=
  p.map _ (fun h => h.substitute τ)

theorem erase (p : Steps i s t) : BetaSteps s t := by
  induction p with
  | done => exact .refl
  | next step _ ih => exact .head step ih

end Steps

/-- Each slot has a cost. A new bound variable has no outstanding work. -/
def work : {n : Nat} → (Fin n → Nat) → Tm H n → Nat
  | _, w, .var x => w x
  | _, _, .head _ | _, _, .const _ => 0
  | _, w, .pi A B | _, w, .sigma A B => work w A + work (Fin.cases 0 w) B
  | _, w, .lam t => work (Fin.cases 0 w) t
  | _, w, .id A a b => work w A + work w a + work w b
  | _, w, .app f a | _, w, .pair f a => work w f + work w a
  | _, w, .fst a | _, w, .snd a | _, w, .refl a => work w a

theorem lifted {w : Fin n → Nat} {ρ σ : Sub H n m}
    (h : ∀ x, Steps (w x) (ρ x) (σ x)) (x : Fin (n+1)) :
    Steps (Fin.cases 0 w x) (liftSub ρ x) (liftSub σ x) := by
  refine Fin.cases ?_ (fun y => ?_) x
  · exact .done
  · exact (h y).map (rename wk) (fun step => step.renameTerms wk)

/-- Open both sides with their own substitutions. Independent copies
of an argument occurrence can reduce in succession. -/
theorem inside (t : Tm H n) (w : Fin n → Nat) (ρ σ : Sub H n m)
    (h : ∀ x, Steps (w x) (ρ x) (σ x)) :
    Steps (work w t) (subst ρ t) (subst σ t) := by
  induction t generalizing m with
  | var x => exact h x
  | head _ | const _ => exact .done
  | lam b ih => exact (ih _ _ _ (lifted h)).map Tm.lam (fun e => .congLam e)
  | pi a b ha hb =>
    exact ((ha _ _ _ h).map (fun x => .pi x (subst (liftSub ρ) b)) (fun e => .congPiDom e)).append
      ((hb _ _ _ (lifted h)).map (Tm.pi (subst σ a)) (fun e => .congPiCod e))
  | sigma a b ha hb =>
    exact ((ha _ _ _ h).map (fun x => .sigma x (subst (liftSub ρ) b)) (fun e => .congSigmaDom e)).append
      ((hb _ _ _ (lifted h)).map (Tm.sigma (subst σ a)) (fun e => .congSigmaCod e))
  | id A a b hA ha hb =>
    have p := (hA _ _ _ h).map (fun x => Tm.id x (subst ρ a) (subst ρ b)) (fun e => .congIdTy e)
    have q := (ha _ _ _ h).map (fun x => Tm.id (subst σ A) x (subst ρ b)) (fun e => .congIdLeft e)
    have r := (hb _ _ _ h).map (Tm.id (subst σ A) (subst σ a)) (fun e => .congIdRight e)
    exact (p.append q).append r
  | app f a hf ha =>
    exact ((hf _ _ _ h).map (fun x => .app x (subst ρ a)) (fun e => .congAppFun e)).append
      ((ha _ _ _ h).map (Tm.app (subst σ f)) (fun e => .congAppArg e))
  | pair a b ha hb =>
    exact ((ha _ _ _ h).map (fun x => .pair x (subst ρ b)) (fun e => .congPairFst e)).append
      ((hb _ _ _ h).map (Tm.pair (subst σ a)) (fun e => .congPairSnd e))
  | fst _ ih => exact (ih _ _ _ h).map Tm.fst (fun e => .congFst e)
  | snd _ ih => exact (ih _ _ _ h).map Tm.snd (fun e => .congSnd e)
  | refl _ ih => exact (ih _ _ _ h).map Tm.refl (fun e => .congRefl e)

def call (Γ : Ctx H n) (σ : Sub H n m) (t : Tm H n) :=
  applyClosed Γ σ (liftClosed (closeTerm Γ t))

theorem discharge (Γ : Ctx H n) (σ : Sub H n m) (t : Tm H n) :
    Steps n (call Γ σ t) (subst σ t) := by
  induction Γ with
  | nil => rw [call, closeTerm, applyClosed, subst_empty]; exact .done
  | snoc prior domain ih =>
    have p := (ih (fun x => σ x.succ) (.lam t)).map (fun f => Tm.app f (σ 0))
      (fun e => .congAppFun e)
    apply p.append (j := 1)
    refine .next (.betaPi _ _) ?_
    rw [subst_open]
    exact .done

theorem scale (t : Tm H n) (w : Fin n → Nat) (d : Nat) :
    work (fun x => w x * d) t = work w t * d := by
  have extW {k : Nat} (v : Fin k → Nat) :
      Fin.cases 0 (fun x => v x * d) = (fun x => Fin.cases 0 v x * d) := by
    funext x
    refine Fin.cases ?_ (fun _ => ?_) x <;> simp
  induction t with
  | var _ | head _ | const _ => simp [work]
  | lam _ ih => simp only [work, extW, ih]
  | pi _ _ ih jh | sigma _ _ ih jh => simp only [work, ih, extW, jh, Nat.add_mul]
  | id _ _ _ a b c => simp only [work, a, b, c, Nat.add_mul]
  | pair _ _ a b | app _ _ a b => simp only [work, a, b, Nat.add_mul]
  | fst _ ih | snd _ ih | refl _ ih => exact ih w

/-- Count only the slot for the supplied proof. A binder introduced
inside the consumer does not count towards this total. -/
def uses (body : Tm H (m+1)) : Nat := work (Fin.cases 1 (fun _ => 0)) body

theorem under {s t : Tm H m} (path : Steps n s t) (body : Tm H (m+1)) :
    Steps (uses body * n) (inst0 s body) (inst0 t body) := by
  rw [uses, ← scale]
  apply inside
  intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simpa only [Fin.cases_zero, Nat.one_mul, subst0] using path
  · simp only [Fin.cases_succ, Nat.zero_mul, subst0]
    exact .done

/-- A typed continuation can demand the method in the term, the
displayed type, or both. Unfolding the transparent lemma independently
at each use takes the indicated numbers of directed contractions. -/
theorem factor {R : Rules H} (universes : UniverseRegularity R)
    (joins : ∀ {u v}, R.isUniverse u → R.isUniverse v →
      ∃ w, R.isUniverse w ∧ R.join u v w)
    {Γ : Ctx H n} {Δ : Ctx H m} {t A : Tm H n} {σ : Sub H n m}
    (method : Judgment R Γ t A) (target : ContextFormation R Δ)
    (args : FormationSensitive.CtxMor R Γ Δ σ)
    {body B : Tm H (m+1)}
    (consumer : Typing R (.snoc Δ (subst σ A)) body B) :
    Judgment R Δ (inst0 (call Γ σ t) body) (inst0 (call Γ σ t) B) ∧
    Judgment R Δ (inst0 (subst σ t) body) (inst0 (subst σ t) B) ∧
    Steps (uses body * n) (inst0 (call Γ σ t) body) (inst0 (subst σ t) body) ∧
    Steps (uses B * n) (inst0 (call Γ σ t) B) (inst0 (subst σ t) B) := by
  have applied : Typing R Δ (call Γ σ t) (subst σ A) :=
    FormationCheckedTelescopePrograms.apply_typed args
      (FormationCheckedTelescopePrograms.close_into_target universes joins method)
  have old := method.typing.substitute args
  exact ⟨⟨target, consumer.instantiate applied⟩, ⟨target, consumer.instantiate old⟩,
    under (discharge Γ σ t) body, under (discharge Γ σ t) B⟩

/-- A pause can come between any two contractions. An edit represented
by a substitution on the outer context acts on the unspent suffix. -/
theorem resume (Γ : Ctx H n) (σ : Sub H n m) (t : Tm H n)
    (body : Tm H (m+1)) (spent : Nat) (within : spent ≤ uses body * n) :
    ∃ middle, Steps spent (inst0 (call Γ σ t) body) middle ∧
      ∀ {k} (τ : Sub H m k), Steps (uses body * n - spent) (subst τ middle)
        (subst τ (inst0 (subst σ t) body)) := by
  have trace := under (discharge Γ σ t) body
  rw [← Nat.add_sub_of_le within] at trace
  obtain ⟨middle, earlier, later⟩ := trace.split
  exact ⟨middle, earlier, fun τ => later.substitute τ⟩

/-- Raw equality records which coordinates were used even when a
subsequent conversion would discard the difference. -/
theorem observe_iff (body : Tm H (m+1)) (s t : Tm H m) :
    inst0 s body = inst0 t body ↔ (0 : Fin (m+1)) ∈ body.freeVariables → s = t := by
  rw [inst0, inst0, subst_eq_iff_agree_freeVariables]
  constructor
  · exact fun h used => h 0 used
  · intro h x
    exact Fin.cases h (fun _ _ => rfl) x

theorem reuse_iff (body B : Tm H (m+1)) (t : Tm H n) (ρ σ : Sub H n m) :
    (inst0 (subst ρ t) body = inst0 (subst σ t) body ∧
     inst0 (subst ρ t) B = inst0 (subst σ t) B) ↔
      (0 : Fin (m+1)) ∈ body.freeVariables ∪ B.freeVariables →
        ∀ x ∈ t.freeVariables, ρ x = σ x := by
  rw [observe_iff, observe_iff, Set.mem_union, or_imp, subst_eq_iff_agree_freeVariables]

section Examples

/-- The selected variable occurs underneath a binder. Substituting
without weakening would capture both occurrences as the new argument. -/
def twice : Tm Empty 2 := .lam (.pair (.var 1) (.var 1))

theorem duplicate : uses twice = 2 ∧
    inst0 (.var 0) twice ≠ .lam (.pair (.var 0) (.var 0)) := by decide

/-- A function that ignores its argument can inhabit a product whose
domain mentions the argument of the enclosing continuation. -/
theorem changed_domain :
    let ignore : Tm Empty 3 := .lam (.var 2)
    let goal : Tm Empty 3 := .pi (.var 0) (.var 3)
    inst0 (.var 0) ignore = inst0 (.var 1) ignore ∧
    inst0 (.var 0) goal ≠ inst0 (.var 1) goal := by decide

end Examples


section Definition

/-- An author can use a local value definitionally. Keep the operand
as a separate typing obligation even if the body uses it zero times. -/
def specialize (value : Tm H n) (body : Tm H (n+1)) : Tm H n :=
  .app (.lam (rename wk (inst0 value body))) value

theorem specialize_subst (value : Tm H n) (body : Tm H (n+1)) (σ : Sub H n m) :
    subst σ (specialize value body) =
      specialize (subst σ value) (subst (liftSub σ) body) := by
  simp only [specialize, subst, subst_liftSub_wk, subst_inst0]

/-- Abstracting the value and specializing before abstraction join
after one contraction apiece. Typability is a separate question. -/
theorem join_let (value : Tm H n) (body : Tm H (n+1)) :
    Steps 1 (.app (.lam body) value) (inst0 value body) ∧
    Steps 1 (specialize value body) (inst0 value body) := by
  refine ⟨.next (.betaPi _ _) .done, .next (.betaPi _ _) ?_⟩
  rw [inst0_rename_wk]
  exact .done

/-- The extra operand prevents a dead local definition from smuggling
an untypable term through the substitution. Neither direction assumes
that the body checks under an arbitrary value of the same type. -/
theorem specialize_iff {R : Rules H} (universes : UniverseRegularity R)
    (joins : ∀ {u v}, R.isUniverse u → R.isUniverse v →
      ∃ w, R.isUniverse w ∧ R.join u v w)
    (boundary : PiConversionBoundary R) {Γ : Ctx H n}
    (value : Tm H n) (body : Tm H (n+1)) (T : Tm H n) :
    Judgment R Γ (specialize value body) T ↔
      (∃ A, Judgment R Γ value A) ∧ Judgment R Γ (inst0 value body) T := by
  constructor
  · intro h
    obtain ⟨A, _, _, valid, _, _⟩ := h.typing.appGeneration
    have result := h.betaPi universes boundary
    rw [inst0_rename_wk] at result
    exact ⟨⟨A, h.context, valid⟩, result⟩
  · rintro ⟨⟨A, arg⟩, result⟩
    obtain ⟨u, hu, dom⟩ := arg.regularity universes
    obtain ⟨v, hv, cod⟩ := result.regularity universes
    obtain ⟨w, hw, join⟩ := joins hu hv
    have pi : Typing R Γ (.pi A (rename wk T)) (.head w) :=
      .piForm dom.typing hu cod.typing.weaken hv join
    have lam := Typing.lamIntro pi hw result.typing.weaken
    exact ⟨arg.context, by
      simpa only [specialize, inst0_rename_wk] using Typing.appElim lam arg.typing⟩

end Definition

section Observation

open ConversionCoherence

variable {R : Rules H} {s t : Tm H n}

/-- Pure contractions are admitted independently of declared equations. -/
theorem included (R : Rules H) (p : Steps i s t) : StepStar R s t := by
  induction p with
  | done => exact .refl
  | next step _ ih =>
    refine .head ?_ ih
    simpa only [Tm.mapHead_id] using
      step.mapHead (targetEq := R.headEq) (targetRoot := R.computation)
        (fun x => x) (fun h => False.elim h) (fun h => False.elim h)

/-- Even when the result type uses the selected method, the factored
term checks at the original result type by formation and conversion. -/
theorem at_original {Γ : Ctx H n} {Δ : Ctx H m} {t A : Tm H n} {σ : Sub H n m}
    (universes : UniverseRegularity R)
    (joins : ∀ {u v}, R.isUniverse u → R.isUniverse v →
      ∃ w, R.isUniverse w ∧ R.join u v w)
    (method : Judgment R Γ t A) (target : ContextFormation R Δ)
    (args : FormationSensitive.CtxMor R Γ Δ σ)
    {body B : Tm H (m+1)}
    (consumer : Typing R (.snoc Δ (subst σ A)) body B) :
    Judgment R Δ (inst0 (call Γ σ t) body) (inst0 (subst σ t) B) := by
  obtain ⟨after, before, _, onType⟩ := factor universes joins method target args consumer
  obtain ⟨_, level, formed⟩ := before.typing.regularity universes target
  exact ⟨target, after.typing.conv formed level (stepStar_implies_conv (included R onType))⟩

/-- All terminal outcomes of arbitrary forward reductions. This set
can be empty. No decision procedure for termination is required. -/
def outcomes (R : Rules H) (source : Tm H n) : Set (Tm H n) :=
  {z | StepStar R source z ∧ ∀ y, ¬ StepCore R.computation R.headEq z y}

private theorem terminal {z : Tm H n}
    (stuck : ∀ y, ¬ StepCore R.computation R.headEq z y) (p : StepStar R z t) :
    z = t := by
  induction p with
  | refl => rfl
  | tail earlier step ih => exact (stuck _ (ih.symm ▸ step)).elim

theorem outcomes_eq (coherent : ChurchRosser R) (p : StepStar R s t) :
    outcomes R s = outcomes R t := by
  ext z
  constructor
  · rintro ⟨path, last⟩
    obtain ⟨w, reach, stops⟩ := coherent
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (stepStar_implies_conv p))
        (stepStar_implies_conv path))
    have same := terminal (R := R) last stops
    subst w
    exact ⟨reach, last⟩
  · exact fun ⟨path, last⟩ => ⟨p.trans path, last⟩

/-- Even a different reduction order after a pause has the same
terminal answer set in a coherent presentation. -/
theorem resume_outcomes (coherent : ChurchRosser R)
    (Γ : Ctx H n) (σ : Sub H n m) (t : Tm H n)
    (body : Tm H (m+1)) (spent : Nat) (within : spent ≤ uses body * n) :
    ∃ middle, Steps spent (inst0 (call Γ σ t) body) middle ∧
      ∀ {k} (τ : Sub H m k), outcomes R (subst τ middle) =
        outcomes R (subst τ (inst0 (subst σ t) body)) := by
  obtain ⟨u, initial, suffix⟩ := resume Γ σ t body spent within
  exact ⟨u, initial, fun τ => outcomes_eq coherent (included R (suffix τ))⟩

theorem pure_outcomes (empty : R.computation = RootComputation.empty)
    (symm : Std.Symm R.headEq) (Γ : Ctx H n) (σ : Sub H n m) (t : Tm H n)
    (body : Tm H (m+1)) :
    outcomes R (inst0 (call Γ σ t) body) = outcomes R (inst0 (subst σ t) body) :=
  outcomes_eq (EmptyRootConversion.churchRosser R empty symm)
    (included R (under (discharge Γ σ t) body))

/-- Two variables can have the same type and be distinguished by
a term reader. Projecting the other component hides the difference
even though both raw calls still contain the selected slot. -/
theorem forgotten (R : Rules H) (empty : R.computation = RootComputation.empty)
    (symm : Std.Symm R.headEq) (Γ : Ctx H n) (A : Tm H n) :
    let Δ := Ctx.snoc (Ctx.snoc Γ A) (rename wk A)
    let T := rename wk (rename wk A)
    let view : Tm H (n+2+1) := .fst (.pair (.var 1) (.var 0))
    let l := inst0 (.var 0) view
    let r := inst0 (.var (Fin.succ 0)) view
    Typing R Δ (.var 0) T ∧ Typing R Δ (.var (Fin.succ 0)) T ∧
      l ≠ r ∧ outcomes R l = outcomes R r ∧ (.var 0) ∈ outcomes R l := by
  intro Δ T view l r
  have first : Typing R Δ (.var 0) T := by
    simpa only [Δ, T, Ctx.lookup_snoc_zero] using
      Typing.var (R := R) (Γ := Δ) (0 : Fin (n+2))
  have second : Typing R Δ (.var (Fin.succ 0)) T := by
    simpa only [Δ, T, Ctx.lookup_snoc_succ, Ctx.lookup_snoc_zero] using
      Typing.var (R := R) (Γ := Δ) (Fin.succ (0 : Fin (n+1)))
  have left : StepStar R l (.var 0) := .single (.betaSigmaFst _ _)
  have right : StepStar R r (.var 0) := .single (.betaSigmaFst _ _)
  have sound : ChurchRosser R := EmptyRootConversion.churchRosser R empty symm
  refine ⟨first, second, ?_, (outcomes_eq sound left).trans (outcomes_eq sound right).symm,
    left, ?_⟩
  · intro h
    have impossible := (observe_iff view (.var 0) (.var (Fin.succ 0))).mp h (by simp [view, Tm.freeVariables])
    have := congrArg Fin.val (Tm.var.inj impossible)
    simp at this
  · intro y step
    cases step with
    | root step => rw [empty] at step; exact step

end Observation

end Mettapedia.Languages.MeTTa.Relay.BranchFactoring

