module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Terms

/-!
# Terms of the λΠ-calculus as expressions of the page

A term is written on the page once expressions are chosen for its indices (`encode`). Below a binder index `0`
is the new variable and the others are weakened (`bound`). Writing commutes with everything the calculus does
to terms: lifting is a change of the choice (`encode_lift`), substituting is taking an instance
(`encode_subst0`), and an instance of a pattern is the pattern written at the instance (`encode_instantiate`).

Reading undoes writing: a term whose variables are read as themselves is read back unchanged
(`read_encode_scoped`), and a pattern is read as its instance (`read_encode`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (instantiate lift_zero lift_lift_same)
open Mettapedia.OSLF.Binding hiding instantiate
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

variable {V : Type}

/-- The constants of a signature, as names of the frame. -/
abbrev names : Frame (Constructor.signature Terms V) := ⟨String, fun _ => ([], expr)⟩

variable {Γ Δ : List (Ty H V)}

/-- A constant as an expression of the page. -/
def constant (c : String) : T (names (V := V)) Γ expr := .op (.inr (.mk c)) .nil

/-- A sort of the calculus as a universe of the page. -/
def universeOf : LF.Srt → T (names (V := V)) Γ univ
  | .type => type
  | .kind => kind

/-- An expression for each index. -/
abbrev Choice (Γ : List (Ty H V)) := Nat → T (names (V := V)) Γ expr

/-- Below a binder: the new variable, and the earlier expressions weakened. -/
def Choice.bound (κ : Choice Γ) : Choice (expr :: Γ)
  | 0 => .var .zero
  | i + 1 => weaken (S := ParametricSource.ParameterTerms Terms names) (κ i)

/-- A term as an expression of the page. -/
def encode : {Γ : List (Ty H V)} → Choice Γ → LF.Term → T (names (V := V)) Γ expr
  | _, κ, .var i => κ i
  | _, _, .con c => constant c
  | _, _, .srt s => sort (universeOf s)
  | _, κ, .pi A P => Pi (encode κ A) (encode κ.bound P)
  | _, κ, .lam A t => Lam (encode κ A) (encode κ.bound t)
  | _, κ, .app f a => App (encode κ f) (encode κ a)

/-! ### Substituting in the expressions chosen -/

theorem bind_universeOf (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) (s : LF.Srt) :
    bind σ (universeOf s) = universeOf s := by cases s <;> kernel_rfl

theorem weaken_universeOf (c : Ty H V) (s : LF.Srt) :
    weaken (S := ParametricSource.ParameterTerms Terms (names (V := V))) (t := c) (universeOf (Γ := Γ) s) =
      universeOf s := by cases s <;> kernel_rfl

theorem weaken_bind (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) (c : Ty H V) {s : Ty H V}
    (t : T names Γ s) :
    weaken (S := ParametricSource.ParameterTerms Terms names) (t := c) (bind σ t) =
      bind (liftSub σ [c]) (weaken (S := ParametricSource.ParameterTerms Terms names) t) := by
  let lifted : Sub (ParametricSource.ParameterTerms Terms names) (c :: Γ) (c :: Δ) := liftSub σ [c]
  have h : bind lifted (weaken (S := ParametricSource.ParameterTerms Terms names) t) =
      bind (fun s x => lifted s (.succ x)) t := bind_rename _ lifted t
  exact (rename_bind σ (fun _ x => .succ x) t).trans h.symm

theorem bound_bind (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) (κ : Choice Γ) :
    (fun i => bind (liftSub σ [expr]) (κ.bound i)) = Choice.bound fun i => bind σ (κ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (weaken_bind σ expr (κ i)).symm

theorem bind_encode : (t : LF.Term) → {Γ Δ : List (Ty H V)} →
    (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) → (κ : Choice Γ) →
      bind σ (encode κ t) = encode (fun i => bind σ (κ i)) t
  | .var _, _, _, _, _ => rfl
  | .con _, _, _, _, _ => rfl
  | .srt s, _, _, σ, _ => congrArg sort (bind_universeOf σ s)
  | .pi A P, _, _, σ, κ => congrArg₂ Pi (bind_encode A σ κ)
      ((bind_encode P (liftSub σ [expr]) κ.bound).trans (congrArg (encode · P) (bound_bind σ κ)))
  | .lam A t, _, _, σ, κ => congrArg₂ Lam (bind_encode A σ κ)
      ((bind_encode t (liftSub σ [expr]) κ.bound).trans (congrArg (encode · t) (bound_bind σ κ)))
  | .app f a, _, _, σ, κ => congrArg₂ App (bind_encode f σ κ) (bind_encode a σ κ)

theorem weaken_eq_bind (c : Ty H V) {s : Ty H V} (t : T (names (V := V)) Γ s) :
    weaken (S := ParametricSource.ParameterTerms Terms names) (t := c) t = bind (fun _ x => .var (.succ x)) t :=
  (bind_var_eq_rename _ t).symm

theorem weaken_encode (κ : Choice Γ) (t : LF.Term) (c : Ty H V) :
    weaken (S := ParametricSource.ParameterTerms Terms names) (t := c) (encode κ t) =
      encode (fun i => weaken (S := ParametricSource.ParameterTerms Terms names) (κ i)) t :=
  (weaken_eq_bind c _).trans ((bind_encode t _ κ).trans
    (congrArg (encode · t) (funext fun _ => (weaken_eq_bind c _).symm)))

/-! ### Lifting and substitution -/

theorem encode_lift (d : Nat) : (t : LF.Term) → (c : Nat) → {Γ : List (Ty H V)} → (κ : Choice Γ) →
    encode κ (lift d c t) = encode (fun i => if i < c then κ i else κ (i + d)) t
  | .var i, c, _, κ => apply_ite κ (i < c) i (i + d)
  | .con _, _, _, _ => rfl
  | .srt _, _, _, _ => rfl
  | .pi A P, c, _, κ => congrArg₂ Pi (encode_lift d A c κ)
      ((encode_lift d P (c + 1) κ.bound).trans (congrArg (encode · P) (below c κ)))
  | .lam A t, c, _, κ => congrArg₂ Lam (encode_lift d A c κ)
      ((encode_lift d t (c + 1) κ.bound).trans (congrArg (encode · t) (below c κ)))
  | .app f a, c, _, κ => congrArg₂ App (encode_lift d f c κ) (encode_lift d a c κ)
where
  below (c : Nat) {Γ : List (Ty H V)} (κ : Choice Γ) :
      (fun i => if i < c + 1 then κ.bound i else κ.bound (i + d)) =
        Choice.bound fun i => if i < c then κ i else κ (i + d) := by
    funext i
    cases i with
    | zero => exact ite_eq_left (Nat.succ_pos c)
    | succ i =>
      rw [Nat.add_right_comm]
      by_cases h : i < c
      · simp only [h, Nat.succ_lt_succ h, ite_true, Choice.bound]
      · simp only [h, show ¬ i + 1 < c + 1 by omega, ite_false, Choice.bound]

theorem encode_lift_bound (κ : Choice Γ) (t : LF.Term) :
    encode κ.bound (lift 1 0 t) = weaken (S := ParametricSource.ParameterTerms Terms names) (encode κ t) :=
  (encode_lift 1 t 0 κ.bound).trans (weaken_encode κ t expr).symm

theorem encode_subst : (t : LF.Term) → (n : Nat) → (s : LF.Term) → {Γ : List (Ty H V)} → (κ : Choice Γ) →
    encode κ (subst n s t) = encode (fun i => if i = n then encode κ s else if n < i then κ (i - 1) else κ i) t
  | .var i, n, s, _, κ => by
    simp only [subst, encode]
    split
    · rfl
    · split <;> rfl
  | .con _, _, _, _, _ => rfl
  | .srt _, _, _, _, _ => rfl
  | .pi A P, n, s, _, κ => congrArg₂ Pi (encode_subst A n s κ)
      ((encode_subst P (n + 1) (lift 1 0 s) κ.bound).trans (congrArg (encode · P) (below n s κ)))
  | .lam A t, n, s, _, κ => congrArg₂ Lam (encode_subst A n s κ)
      ((encode_subst t (n + 1) (lift 1 0 s) κ.bound).trans (congrArg (encode · t) (below n s κ)))
  | .app f a, n, s, _, κ => congrArg₂ App (encode_subst f n s κ) (encode_subst a n s κ)
where
  below (n : Nat) (s : LF.Term) {Γ : List (Ty H V)} (κ : Choice Γ) :
      (fun i => if i = n + 1 then encode κ.bound (lift 1 0 s) else
        if n + 1 < i then κ.bound (i - 1) else κ.bound i) =
      Choice.bound fun i => if i = n then encode κ s else if n < i then κ (i - 1) else κ i := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      by_cases same : i = n
      · subst same
        simp only [ite_true, Choice.bound]
        exact encode_lift_bound κ s
      · by_cases above : n < i
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [show ¬ j + 1 + 1 = n + 1 by omega, show n + 1 < j + 1 + 1 by omega, same, above, ite_true,
            ite_false, Nat.add_sub_cancel, Choice.bound]
        · simp only [show ¬ i + 1 = n + 1 by omega, show ¬ n + 1 < i + 1 by omega, same, above, ite_false,
            Choice.bound]

/-- **A substitution is written as an instance.** -/
theorem encode_subst0 (κ : Choice Γ) (a t : LF.Term) :
    encode κ (subst0 a t) =
      inst (S := ParametricSource.ParameterTerms Terms names) (encode κ.bound t) (encode κ a) := by
  refine (encode_subst t 0 a κ).trans (.trans (congrArg (encode · t) ?_) (bind_encode t _ κ.bound).symm)
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (inst_weaken (κ i) (encode κ a)).symm

/-- **An instance of a pattern is the pattern, written at the terms of the instance.** -/
theorem encode_instantiate (σ : Nat → LF.Term) : (p : LF.Term) → (n : Nat) → {Γ : List (Ty H V)} →
    (κ : Choice Γ) → encode κ (instantiate σ n p) =
      encode (fun i => if i < n then κ i else encode (fun j => κ (j + n)) (σ (i - n))) p
  | .var i, n, _, κ => by
    simp only [instantiate]
    split
    · next h => simp only [encode, h, ite_true]
    · next h =>
      refine (encode_lift n _ 0 κ).trans ?_
      simp only [encode, h, ite_false, Nat.not_lt_zero]
  | .con _, _, _, _ => rfl
  | .srt _, _, _, _ => rfl
  | .pi A P, n, _, κ => congrArg₂ Pi (encode_instantiate σ A n κ)
      ((encode_instantiate σ P (n + 1) κ.bound).trans (congrArg (encode · P) (below n κ)))
  | .lam A t, n, _, κ => congrArg₂ Lam (encode_instantiate σ A n κ)
      ((encode_instantiate σ t (n + 1) κ.bound).trans (congrArg (encode · t) (below n κ)))
  | .app f a, n, _, κ => congrArg₂ App (encode_instantiate σ f n κ) (encode_instantiate σ a n κ)
where
  below (n : Nat) {Γ : List (Ty H V)} (κ : Choice Γ) :
      (fun i => if i < n + 1 then κ.bound i else
        encode (fun j => κ.bound (j + (n + 1))) (σ (i - (n + 1)))) =
      Choice.bound fun i => if i < n then κ i else encode (fun j => κ (j + n)) (σ (i - n)) := by
    funext i
    cases i with
    | zero => exact ite_eq_left (Nat.succ_pos n)
    | succ i =>
      by_cases h : i < n
      · simp only [h, Nat.succ_lt_succ h, ite_true, Choice.bound]
      · simp only [h, show ¬ i + 1 < n + 1 by omega, ite_false, Choice.bound, Nat.add_sub_add_right]
        exact (weaken_encode _ _ expr).symm

/-- An instance of a rule's side is that side, written at the terms of the instance. -/
theorem encode_inst (σ : Nat → LF.Term) (p : LF.Term) (κ : Choice Γ) :
    encode κ (Mettapedia.GSLT.Dedukti.inst σ p) = encode (fun i => encode κ (σ i)) p :=
  (encode_instantiate σ p 0 κ).trans (congrArg (encode · p) (funext fun i => by simp))

/-- Only the expressions for the indices that occur matter. -/
theorem encode_congr {d : Nat} {t : LF.Term} (inScope : LF.WellScoped d t) :
    ∀ {Γ : List (Ty H V)} {κ κ' : Choice Γ}, (∀ i < d, κ i = κ' i) → encode κ t = encode κ' t := by
  induction inScope with
  | srt => intro _ _ _ _; rfl
  | con => intro _ _ _ _; rfl
  | var h => intro _ _ _ same; exact same _ h
  | pi _ _ iA iP =>
    intro _ κ κ' same
    refine congrArg₂ Pi (iA same) (iP fun i h => ?_)
    cases i with
    | zero => rfl
    | succ i => exact congrArg weaken (same i (Nat.lt_of_succ_lt_succ h))
  | lam _ _ iA it =>
    intro _ κ κ' same
    refine congrArg₂ Lam (iA same) (it fun i h => ?_)
    cases i with
    | zero => rfl
    | succ i => exact congrArg weaken (same i (Nat.lt_of_succ_lt_succ h))
  | app _ _ iF ia => intro _ _ _ same; exact congrArg₂ App (iF same) (ia same)

/-! ### Reading what was written -/

/-- The constants of a signature stand for themselves. -/
abbrev self : (names (V := V)).Names → String := fun c => c

theorem read_universeOf (ν : Env Γ) (s : LF.Srt) : read self ν (sort (universeOf s)) = .srt s := by
  cases s <;> kernel_rfl

/-- **A pattern, written at any expressions, is read as its instance** at what those expressions are read as. -/
theorem read_encode (σ : Nat → LF.Term) : (p : LF.Term) → (n : Nat) → {Γ : List (Ty H V)} → (κ : Choice Γ) →
    (ν : Env Γ) → (∀ i, read self ν (κ i) = instantiate σ n (.var i)) →
      read self ν (encode κ p) = instantiate σ n p
  | .var i, _, _, _, _, same => same i
  | .con _, _, _, _, _, _ => rfl
  | .srt s, _, _, _, ν, _ => read_universeOf ν s
  | .pi A P, n, _, κ, ν, same => (read_Pi self ν _ _).trans (congrArg₂ LF.Term.pi (read_encode σ A n κ ν same)
      (read_encode σ P (n + 1) κ.bound (ν.push [expr]) (below n κ ν same)))
  | .lam A t, n, _, κ, ν, same => (read_Lam self ν _ _).trans (congrArg₂ LF.Term.lam (read_encode σ A n κ ν same)
      (read_encode σ t (n + 1) κ.bound (ν.push [expr]) (below n κ ν same)))
  | .app f a, n, _, κ, ν, same => (read_App self ν _ _).trans
      (congrArg₂ LF.Term.app (read_encode σ f n κ ν same) (read_encode σ a n κ ν same))
where
  below (n : Nat) {Γ : List (Ty H V)} (κ : Choice Γ) (ν : Env Γ)
      (same : ∀ i, read self ν (κ i) = instantiate σ n (.var i)) (i : Nat) :
      read self (ν.push [expr]) (κ.bound i) = instantiate σ (n + 1) (.var i) := by
    cases i with
    | zero => simp only [instantiate, Nat.succ_pos, ite_true]; rfl
    | succ i =>
      refine (read_weaken self ν expr (κ i)).trans ((congrArg (lift 1 0) (same i)).trans ?_)
      by_cases h : i < n
      · simp [instantiate, h, lift]
      · simp only [instantiate, h, show ¬ i + 1 < n + 1 by omega, ite_false, Nat.add_sub_add_right, lift_lift_same,
          Nat.add_comm 1 n]

/-- Below a binder the expressions chosen are still read as the variables. -/
theorem read_bound {d : Nat} {κ : Choice Γ} {ν : Env Γ} (same : ∀ i < d, read self ν (κ i) = .var i) :
    ∀ i < d + 1, read self (ν.push [expr]) (κ.bound i) = .var i := by
  intro i h
  cases i with
  | zero => rfl
  | succ i =>
    refine (read_weaken self ν expr (κ i)).trans
      ((congrArg (lift 1 0) (same i (Nat.lt_of_succ_lt_succ h))).trans ?_)
    simp [lift]

/-- **A term is read back from what is written**, if the expressions for its variables are read as these
variables. -/
theorem read_encode_scoped {d : Nat} {t : LF.Term} (inScope : LF.WellScoped d t) :
    ∀ {Γ : List (Ty H V)} {κ : Choice Γ} {ν : Env Γ}, (∀ i < d, read self ν (κ i) = .var i) →
      read self ν (encode κ t) = t := by
  induction inScope with
  | srt => intro _ _ ν _; exact read_universeOf ν _
  | con => intro _ _ _ _; rfl
  | var h => intro _ _ _ same; exact same _ h
  | pi _ _ iA iP =>
    intro _ _ ν same
    exact (read_Pi self ν _ _).trans (congrArg₂ LF.Term.pi (iA same) (iP (read_bound same)))
  | lam _ _ iA it =>
    intro _ _ ν same
    exact (read_Lam self ν _ _).trans (congrArg₂ LF.Term.lam (iA same) (it (read_bound same)))
  | app _ _ iF ia =>
    intro _ _ ν same
    exact (read_App self ν _ _).trans (congrArg₂ LF.Term.app (iF same) (ia same))

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
