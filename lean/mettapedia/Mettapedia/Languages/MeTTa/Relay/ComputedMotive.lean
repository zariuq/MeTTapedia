module

public import Mettapedia.Languages.MeTTa.Relay.BranchFactoring
public import Mettapedia.Languages.MeTTa.Relay.GroundedCases
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.NativeSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenTransport

/-!
# Splitting a goal on a computed subject

The subject and the question are open in the same telescope. Pull
occurrences of the subject into one more slot. Under a binder a match
has to account for the intervening binders, including the domains of
annotated lambdas.

We distinguish changing that slot, changing the parameters of the
question and computing a fresh abstraction after a change. The last two
can give different methods even when they agree at the current subject.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ComputedMotive

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open NativeSyntax

variable {H : Type} {n m : Nat}

theorem shift_injective (d : Nat) : Function.Injective (shift (Head := H) d 0) := by
  let undo : ℕ → ℕ := fun i => i - d
  have inv : Function.LeftInverse (renameRaw (Head := H) undo) (shift d 0) := by
    intro t
    rw [shift_eq_renameRaw, renameRaw_comp]
    have same : (fun i => undo (shiftIndex d 0 i)) = id := by
      funext i
      simp [undo,shiftIndex]
    rw [same, renameRaw_id]
  exact inv.injective

/-- An independent occurrence test. The cut is the number of binders
introduced inside the original question on the way to this position. -/
def Occurs (key : Raw H) (d : Nat) (t : Raw H) : Prop :=
  t = shift d 0 key ∨
    match t with
    | .var _ | .const _ | .head _ => False
    | .pi a b | .sigma a b | .lamTyped a b => Occurs key d a ∨ Occurs key (d+1) b
    | .id a x y => Occurs key d a ∨ Occurs key d x ∨ Occurs key d y
    | .lamBare b => Occurs key (d+1) b
    | .app a b | .pair a b => Occurs key d a ∨ Occurs key d b
    | .fst p | .snd p | .refl p => Occurs key d p
termination_by structural t

variable [DecidableEq H]

theorem replace_iff (key x y t : Raw H) (d : Nat) :
    substituteZero x d (abstractAt key d t) = substituteZero y d (abstractAt key d t) ↔
      (Occurs key d t → x = y) := by
  induction t generalizing d <;> rw [Occurs, abstractAt] <;> split
  all_goals
    rename_i hit
    simp only [hit, true_or, true_implies, substituteZero, lt_self_iff_false,
      ↓reduceIte, (shift_injective d).eq_iff]
  all_goals simp only [*, false_or, false_implies, or_imp,
    Raw.pi.injEq, Raw.sigma.injEq, Raw.lamTyped.injEq, Raw.lamBare.injEq, Raw.id.injEq,
    Raw.app.injEq, Raw.pair.injEq, Raw.fst.injEq, Raw.snd.injEq, Raw.refl.injEq]
  simp only [shiftIndex, iff_true]
  split_ifs <;> first | rfl | omega

def Mentions (subject goal : ATm H n) : Prop := Occurs (encode subject) 0 (encode goal)

theorem instances (subject goal x y : ATm H n) :
    ATm.inst0 x (abstractOperand subject goal) = ATm.inst0 y (abstractOperand subject goal) ↔
      (Mentions subject goal → x = y) := by
  rw [← encode_injective.eq_iff, ← substituteZero_encode, ← substituteZero_encode,
      abstractOperand_encode, replace_iff, encode_injective.eq_iff]
  rfl

open TypedEquality TypedEquality.Normalization
open Mettapedia.TypeTheory.UniverseLevel

/-- Transport the old motive along any simultaneous substitution, or
abstract again after substituting. Reopening at the actual subject
gives the same written question, including lambda domains. -/
theorem square (σ : ATm.ASub H n m) (subject goal : ATm H n) :
    ATm.inst0 (ATm.subst σ subject) (ATm.subst (ATm.liftSub σ) (abstractOperand subject goal)) =
      ATm.inst0 (ATm.subst σ subject) (abstractOperand (ATm.subst σ subject) (ATm.subst σ goal)) := by
  rw [← ATm.subst_inst0, abstractOperand_inst, abstractOperand_inst]

/-- At another method, agreement can fail. The substitution identifies
two different variables. Only the new abstraction matches both. -/
theorem collision :
    let a : ATm Empty 2 := .var 0
    let b : ATm Empty 2 := .var 1
    let goal := ATm.pair a b
    let σ : ATm.ASub Empty 2 2 := fun _ => a
    let old := ATm.subst (ATm.liftSub σ) (abstractOperand a goal)
    let fresh := abstractOperand (ATm.subst σ a) (ATm.subst σ goal)
    ATm.inst0 a old = ATm.inst0 a fresh ∧
    ATm.inst0 b old ≠ ATm.inst0 b fresh := by
  intro a b goal σ old fresh
  refine ⟨square σ a goal, ?_⟩
  change ATm.pair b a ≠ ATm.pair b b
  simp [a,b]

/-- The syntax may still mention a chosen expression in a place that
the ordinary term no longer sees. -/
theorem erased_domain :
    let a : ATm Empty 2 := .var 0
    let b : ATm Empty 2 := .var 1
    let goal : ATm Empty 2 := .lamTyped a (.var 0)
    let body := abstractOperand a goal
    ATm.inst0 a body ≠ ATm.inst0 b body ∧
    (ATm.inst0 a body).erase = (ATm.inst0 b body).erase := by
  intro a b goal body
  constructor
  · intro h
    have hit : Mentions a goal := by
      simp [Mentions, goal, a, encode, Occurs, shift, shiftIndex]
    have same := (instances a goal a b).mp h hit
    simp [a,b] at same
  · rw [ATm.erase_inst0, ATm.erase_inst0, BranchFactoring.observe_iff]
    change (0 : Fin 3) ∈ (Tm.lam (.var 0) : Tm Empty 3).freeVariables → _
    simp [Tm.freeVariables]

variable {L : Type} [LevelOrder L] {S : Setting H L}
  {Γ : Ctx H n} {D : Tm H n} {P t a : ATm H n} {w : H}

/-- Abstract a dependent conclusion and an entire proposed method.
Checking in the extended context is a real additional obligation.
Specialization then establishes the original judgment. -/
theorem recovered (arg : ATyped S.R Γ a D)
    (form : ATyped S.R (.snoc Γ D) (abstractOperand a P) (.head w))
    (use : ATyped S.R (.snoc Γ D) (abstractOperand a t) (abstractOperand a P).erase) :
    ATyped S.R Γ P (.head w) ∧ ATyped S.R Γ t P.erase := by
  let c : WrittenTransport.Client H n := ⟨abstractOperand a t, abstractOperand a P⟩
  have pair := WrittenTransport.Client.fill_typed (c := c) arg form use
  simpa only [WrittenTransport.Client.fill, c, abstractOperand_inst] using pair

/-- Reopen the branch target at an equal representative. -/
theorem reopen_equal {key goal : ATm H n}
    (arg : ATyped S.R Γ a D) (moves : Equal S.R Γ a.erase key.erase D)
    (level : S.R.isUniverse w)
    (family : ATyped S.R (.snoc Γ D) (abstractOperand key goal) (.head w)) :
    TypeEq S.R Γ (inst0 a.erase (abstractOperand key goal).erase) goal.erase := by
  have move := family.erase.instantiateEq arg.erase moves
  have reopen : inst0 key.erase (abstractOperand key goal).erase = goal.erase := by
    rw [← ATm.erase_inst0, abstractOperand_inst]
  rw [reopen] at move
  exact ⟨w, level, move⟩

/-- The neutral subject in the motive and the written one need only
be judgmentally equal. The method is a section over the recovered
motive. Apply it to the original input, then convert back to the
original question. Both equalities are typed, with no normalization
or search procedure in the assumptions. -/
theorem apply_at_source {key goal : ATm H n}
    (arg : ATyped S.R Γ a D) (moves : Equal S.R Γ a.erase key.erase D)
    (level : S.R.isUniverse w)
    (family : ATyped S.R (.snoc Γ D) (abstractOperand key goal) (.head w))
    (methods : ATyped S.R Γ t (.pi D (abstractOperand key goal).erase))
    (target : TypeEq S.R Γ goal.erase P.erase) :
    ATyped S.R Γ (.app t a) P.erase := by
  exact ATyped.convTypeEq (ATyped.convTypeEq (.appElim methods arg)
    (reopen_equal arg moves level family)) target

/-- The extra premise remembers the computation of the subject. In
the outer slot sits a possible result. The inner slot is the proof
that this result is the value of the original expression. -/
def remembering (D a : Tm H n) (body : Tm H (n+1)) : Tm H n :=
  .pi D (.pi (.id (rename wk D) (rename wk a) (.var 0)) (rename wk body))

omit [DecidableEq H] in
theorem open_remembering (D a b : Tm H n) (body : Tm H (n+1)) :
    inst0 b (.pi (.id (rename wk D) (rename wk a) (.var 0)) (rename wk body)) =
      .pi (.id D a b) (rename wk (inst0 b body)) := by
  simp only [inst0, subst, subst_liftSub_wk]
  rw [show subst (subst0 b) (rename wk D) = D from inst0_rename_wk b D,
      show subst (subst0 b) (rename wk a) = a from inst0_rename_wk b a]
  rfl

/-- For an arbitrary method the equation is a genuine obligation.
For the actual question reflexivity discharges just that obligation.
The answer still has to come from the supplied methods. -/
theorem apply_remembering {key goal : ATm H n}
    (arg : ATyped S.R Γ a D) (moves : Equal S.R Γ a.erase key.erase D)
    (level : S.R.isUniverse w)
    (family : ATyped S.R (.snoc Γ D) (abstractOperand key goal) (.head w))
    (methods : ATyped S.R Γ t (remembering D a.erase (abstractOperand key goal).erase))
    (target : TypeEq S.R Γ goal.erase P.erase) :
    ATyped S.R Γ (.app (.app t a) (.refl a)) P.erase := by
  have branch := ATyped.appElim methods arg
  rw [open_remembering] at branch
  have out := ATyped.appElim branch (.reflIntro arg)
  rw [inst0_rename_wk] at out
  exact ATyped.convTypeEq (ATyped.convTypeEq out (reopen_equal arg moves level family)) target

section Methods

variable {Γ₀ Tag Value : Type} (e : Tag ≃ Value) (test : Γ₀ → Value)
  (P : Γ₀ → Value → Type)

/-- A case can also retain the equation explaining why it was chosen.
The method is then needed only on the graph of the tested function. -/
abbrev OnGraph := ∀ γ i, test γ = e i → P γ (e i)

def toMethods (answer : ∀ γ, P γ (test γ)) : OnGraph e test P :=
  fun γ _ h => h ▸ answer γ

def applyMethods (methods : OnGraph e test P) (γ : Γ₀) : P γ (test γ) :=
  GroundedCases.eliminate e (fun v => test γ = v → P γ v)
    (methods γ) (test γ) rfl

theorem at_method (methods : OnGraph e test P) (γ : Γ₀) (i : Tag)
    (hit : test γ = e i) :
    toMethods e test P (applyMethods e test P methods) γ i hit = methods γ i hit := by
  let f := GroundedCases.eliminate e (fun v => test γ = v → P γ v) (methods γ)
  have changeAt (v : Value) (h : test γ = v) :
      (h ▸ f (test γ) rfl : P γ v) = f v h := by
    subst v
    rfl
  change (hit ▸ f (test γ) rfl : P γ (e i)) = _
  rw [changeAt]
  exact congrFun (GroundedCases.at_constructor e (fun v => test γ = v → P γ v) (methods γ) i) hit

def graphEquiv : (∀ γ, P γ (test γ)) ≃ OnGraph e test P where
  toFun := toMethods e test P
  invFun := applyMethods e test P
  left_inv answer := by
    funext γ
    have eq := at_method e test P (toMethods e test P answer) γ
      (e.symm (test γ)) (e.apply_symm_apply _).symm
    unfold toMethods at eq
    exact (transport_injective (P γ) (e.apply_symm_apply _).symm) eq
  right_inv methods := funext fun γ => funext fun i => funext (at_method e test P methods γ i)
where
  transport_injective {a b : Value} (Q : Value → Type) (h : a = b) :
      Function.Injective (fun t : Q a => (h ▸ t : Q b)) := by
    subst b
    exact Function.injective_id

/-- Two total families of methods give identical answers exactly when
they agree on the selected branches, at the *same* environment. -/
theorem relevant (f g : ∀ γ i, P γ (e i)) :
    applyMethods e test P (fun γ i _ => f γ i) = applyMethods e test P (fun γ i _ => g γ i) ↔
      ∀ γ i, test γ = e i → f γ i = g γ i := by
  rw [show applyMethods e test P = (graphEquiv e test P).symm from rfl,
      (graphEquiv e test P).symm.injective.eq_iff]
  exact ⟨fun h γ i hit => congrFun (congrFun (congrFun h γ) i) hit,
    fun h => funext fun γ => funext fun i => funext (h γ i)⟩

/-- Even a surjective test can lose information if methods must work
at inputs incompatible with their branch. -/
theorem missing_equation (x : Γ₀) (y : Value) (different : test x ≠ y) :
    let Q (γ : Γ₀) (v : Value) := PLift (test γ = v)
    Nonempty (OnGraph e test Q) ∧ IsEmpty (∀ γ i, Q γ (e i)) := by
  intro Q
  obtain ⟨i,rfl⟩ := e.surjective y
  exact ⟨⟨fun _ _ hit => ⟨hit⟩⟩, ⟨fun all => different (all x i).down⟩⟩

end Methods

end Mettapedia.Languages.MeTTa.Relay.ComputedMotive
