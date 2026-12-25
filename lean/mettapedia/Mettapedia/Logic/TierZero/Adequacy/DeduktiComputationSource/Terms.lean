module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Answers
import all Init.Data.Repr

/-!
# Terms of the λΠ-calculus at expressions of Dedukti's kernel page

`expression Δ t` is a term `t` of the calculus as an expression of the kernel's page, with the variables of the context
`Δ`. Here `instanceAt κ t` is the term `t` where its variables stand for any expressions `κ` of this page, which need
not be terms of the calculus: the kernel compares and computes with them in all contexts of its own.

* `bind_read_encode`: a substitution into a term of the logic, written on the kernel's page, gives such an instance.
* `bind_instanceAt`: a substitution into an instance goes into the expressions.
* `bind_atChoice`: the variables of a context can be given any expressions at once.
* `expression_eq`: `expression Δ t` is the instance at the variables of `Δ`, and `expression_closed`: a closed term is
  the same at all choices.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Local unit)
open FamilyFormation.WrittenOut (T noSorts sorts_none)
open DeduktiLogicSource (variableAt encode)

/-! ## Operations with any sort arguments -/

section
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty K U)} (τ : Parameter [] → Ty K U)

theorem typeAt_eq : typeAt (F := F) (Γ := Γ) τ = type := by rw [sorts_none τ]
theorem kindAt_eq : kindAt (F := F) (Γ := Γ) τ = kind := by rw [sorts_none τ]

theorem sort_eq {s s' : T F Γ univ} (hs : s = s') : sortAt τ s = sort s' := by rw [sorts_none τ, hs]

theorem Pi_eq {A A' : T F Γ expr} {B B' : T F (expr :: Γ) expr} (hA : A = A') (hB : B = B') :
    PiAt τ A B = Pi A' B' := by
  rw [sorts_none τ, hA, hB]

theorem Lam_eq {A A' : T F Γ expr} {t t' : T F (expr :: Γ) expr} (hA : A = A') (ht : t = t') :
    LamAt τ A t = Lam A' t' := by
  rw [sorts_none τ, hA, ht]

theorem App_eq {f f' a a' : T F Γ expr} (hf : f = f') (ha : a = a') : AppAt τ f a = App f' a' := by
  rw [sorts_none τ, hf, ha]
end

/-! ## Terms of the calculus at any expressions -/

variable {V : Type} {Γ Δ : List (Ty K V)}

/-- A constant of the signature on the kernel's page. -/
def constant (c : String) : T (names (V := V)) Γ expr := .op (.inr (.mk c)) .nil

/-- A sort of the calculus on the kernel's page. -/
def universeOf : LF.Srt → T (names (V := V)) Γ univ
  | .type => type
  | .kind => kind

/-- An expression of the kernel's page for each variable. -/
abbrev Choice (Γ : List (Ty K V)) := Nat → T (names (V := V)) Γ expr

/-- Below a binder: the new variable, and the earlier expressions weakened. -/
def Choice.bound (κ : Choice Γ) : Choice (expr :: Γ)
  | 0 => .var .zero
  | i + 1 => weaken (S := ParametricSource.ParameterTerms Terms names) (κ i)

/-- **The term `P` where its variables stand for the expressions `κ`.** -/
def instanceAt : {Γ : List (Ty K V)} → Choice Γ → LF.Term → T (names (V := V)) Γ expr
  | _, κ, .var i => κ i
  | _, _, .con c => constant c
  | _, _, .srt s => sort (universeOf s)
  | _, κ, .pi A P => Pi (instanceAt κ A) (instanceAt κ.bound P)
  | _, κ, .lam A t => Lam (instanceAt κ A) (instanceAt κ.bound t)
  | _, κ, .app f a => App (instanceAt κ f) (instanceAt κ a)

/-! ### Terms of the logic -/

section Read
variable {Γ : List (Ty DeduktiLogicSource.H V)}

theorem read_below {a : Ty DeduktiLogicSource.H V}
    (t : DeduktiLogicSource.T DeduktiLogicSource.names (DeduktiLogicSource.expr :: Γ) a) :
    mapTerm ((logic.withSplices.morphism V).withFamily DeduktiLogicSource.names.arity)
      (liftVarMap (Ty.weaken extends_logic) (fun s x => mapVar (Ty.weaken extends_logic) s x)
        [DeduktiLogicSource.expr]) t = read t := by
  refine mapTerm_congr _ _ _ (fun s x => ?_) t
  cases x with
  | zero => rfl
  | succ y => rfl

theorem read_Pi (A : DeduktiLogicSource.T DeduktiLogicSource.names Γ DeduktiLogicSource.expr)
    (P : DeduktiLogicSource.T DeduktiLogicSource.names (DeduktiLogicSource.expr :: Γ) DeduktiLogicSource.expr) :
    read (DeduktiLogicSource.Pi A P) = Pi (read A) (read P) :=
  .trans (by kernel_rfl) (Pi_eq (fun x => (DeduktiLogicSource.noSorts x).weaken extends_logic) rfl (read_below P))

theorem read_Lam (A : DeduktiLogicSource.T DeduktiLogicSource.names Γ DeduktiLogicSource.expr)
    (t : DeduktiLogicSource.T DeduktiLogicSource.names (DeduktiLogicSource.expr :: Γ) DeduktiLogicSource.expr) :
    read (DeduktiLogicSource.Lam A t) = Lam (read A) (read t) :=
  .trans (by kernel_rfl) (Lam_eq (fun x => (DeduktiLogicSource.noSorts x).weaken extends_logic) rfl (read_below t))

theorem read_App (f a : DeduktiLogicSource.T DeduktiLogicSource.names Γ DeduktiLogicSource.expr) :
    read (DeduktiLogicSource.App f a) = App (read f) (read a) :=
  .trans (by kernel_rfl) (App_eq (fun x => (DeduktiLogicSource.noSorts x).weaken extends_logic) rfl rfl)

theorem read_sort (s : LF.Srt) :
    read (Γ := Γ) (DeduktiLogicSource.sort (DeduktiLogicSource.universeOf s)) = sort (universeOf (V := V) s) := by
  let τ : Parameter [] → Ty K V := fun x => (DeduktiLogicSource.noSorts x).weaken extends_logic
  cases s with
  | type => exact .trans (by kernel_rfl) (sort_eq τ (typeAt_eq τ))
  | kind => exact .trans (by kernel_rfl) (sort_eq τ (kindAt_eq τ))

theorem read_weaken {a c : Ty DeduktiLogicSource.H V} (t : DeduktiLogicSource.T DeduktiLogicSource.names Γ a) :
    read (weaken (S := ParametricSource.ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names) (t := c) t) =
      weaken (S := ParametricSource.ParameterTerms Terms names) (t := c.weaken extends_logic) (read t) :=
  let F := (logic.withSplices.morphism V).withFamily DeduktiLogicSource.names.arity
  (mapTerm_rename F (fun s x => mapVar (Ty.weaken extends_logic) s x) (fun _ x => .succ x) t).trans
    (rename_mapTerm F (fun s x => mapVar (Ty.weaken extends_logic) s x) (fun _ x => .succ x) t).symm
end Read

theorem bind_universeOf (δ : Local (names (V := V)) Γ Δ) (s : LF.Srt) : bind δ (universeOf s) = universeOf s := by
  cases s <;> kernel_rfl

theorem weaken_bind (δ : Local (names (V := V)) Γ Δ) (c : Ty K V) {s : Ty K V} (t : T names Γ s) :
    weaken (S := ParametricSource.ParameterTerms Terms names) (t := c) (bind δ t) =
      bind (liftSub δ [c]) (weaken (S := ParametricSource.ParameterTerms Terms names) t) := by
  let lifted : Sub (ParametricSource.ParameterTerms Terms names) (c :: Γ) (c :: Δ) := liftSub δ [c]
  have h : bind lifted (weaken (S := ParametricSource.ParameterTerms Terms names) t) =
      bind (fun s x => lifted s (.succ x)) t := bind_rename _ lifted t
  exact (rename_bind δ (fun _ x => .succ x) t).trans h.symm

/-- **A term of the logic, at any expressions of the kernel's page for its variables.** -/
theorem bind_read_encode : (P : LF.Term) → {Γ : List (Ty DeduktiLogicSource.H V)} → {Δ : List (Ty K V)} →
    (δ : Local (names (V := V)) (Γ.map (Ty.weaken extends_logic)) Δ) → (κ : DeduktiLogicSource.Choice Γ) →
      bind δ (read (encode κ P)) = instanceAt (fun i => bind δ (read (κ i))) P
  | .var _, _, _, _, _ => rfl
  | .con _, _, _, _, _ => by kernel_rfl
  | .srt s, _, _, δ, _ => (congrArg (bind δ) (read_sort s)).trans (congrArg sort (bind_universeOf δ s))
  | .pi A P, _, _, δ, κ => (congrArg (bind δ) (read_Pi _ _)).trans (congrArg₂ Pi (bind_read_encode A δ κ)
      ((bind_read_encode P (Γ := DeduktiLogicSource.expr :: _) (Δ := expr :: _) (liftSub δ [expr]) κ.bound).trans
        (congrArg (instanceAt · P) (bound δ κ))))
  | .lam A t, _, _, δ, κ => (congrArg (bind δ) (read_Lam _ _)).trans (congrArg₂ Lam (bind_read_encode A δ κ)
      ((bind_read_encode t (Γ := DeduktiLogicSource.expr :: _) (Δ := expr :: _) (liftSub δ [expr]) κ.bound).trans
        (congrArg (instanceAt · t) (bound δ κ))))
  | .app f a, _, _, δ, κ => (congrArg (bind δ) (read_App _ _)).trans
      (congrArg₂ App (bind_read_encode f δ κ) (bind_read_encode a δ κ))
where
  bound {Γ : List (Ty DeduktiLogicSource.H V)} {Δ : List (Ty K V)}
      (δ : Local (names (V := V)) (Γ.map (Ty.weaken extends_logic)) Δ) (κ : DeduktiLogicSource.Choice Γ) :
      (fun i => bind (liftSub δ [expr]) (read (κ.bound i))) = Choice.bound fun i => bind δ (read (κ i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact (congrArg (bind (liftSub δ [expr])) (read_weaken (κ i))).trans (weaken_bind δ expr _).symm

/-- **A substitution into an instance** goes into the expressions for the variables. -/
theorem bind_instanceAt : {Γ Δ : List (Ty K V)} → (δ : Local (names (V := V)) Γ Δ) → (κ : Choice Γ) → (P : LF.Term) →
    bind δ (instanceAt κ P) = instanceAt (fun i => bind δ (κ i)) P
  | _, _, _, _, .var _ => rfl
  | _, _, _, _, .con _ => by kernel_rfl
  | _, _, δ, _, .srt s => congrArg sort (bind_universeOf δ s)
  | _, _, δ, κ, .pi A P => congrArg₂ Pi (bind_instanceAt δ κ A)
      ((bind_instanceAt (liftSub δ [expr]) κ.bound P).trans (congrArg (instanceAt · P) (bound δ κ)))
  | _, _, δ, κ, .lam A t => congrArg₂ Lam (bind_instanceAt δ κ A)
      ((bind_instanceAt (liftSub δ [expr]) κ.bound t).trans (congrArg (instanceAt · t) (bound δ κ)))
  | _, _, δ, κ, .app f a => congrArg₂ App (bind_instanceAt δ κ f) (bind_instanceAt δ κ a)
where
  bound {Γ Δ : List (Ty K V)} (δ : Local (names (V := V)) Γ Δ) (κ : Choice Γ) :
      (fun i => bind (liftSub δ [expr]) (κ.bound i)) = Choice.bound fun i => bind δ (κ i) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact (weaken_bind δ expr (κ i)).symm

/-- Only the expressions for the variables that occur matter. -/
theorem instanceAt_congr {d : Nat} {P : LF.Term} (inScope : LF.WellScoped d P) :
    ∀ {Γ : List (Ty K V)} {κ κ' : Choice Γ}, (∀ i < d, κ i = κ' i) → instanceAt κ P = instanceAt κ' P := by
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

/-! ### All variables of a context at once -/

/-- The first expressions stand for the variables of a context. -/
def atChoice : (Δ : Ctx) → Choice Γ → Local (names (V := V)) (scopeIn Δ) Γ
  | [], _ => fun _ v => nomatch v
  | _ :: _, κ => fun
    | _, .zero => κ 0
    | _, .succ v => atChoice _ (fun i => κ (i + 1)) _ v

theorem bind_atChoice : (Δ : Ctx) → (κ : Choice Γ) → ∀ i < Δ.length, bind (atChoice Δ κ) (read (variableAt Δ i)) = κ i
  | [], _, _, short => (Nat.not_lt_zero _ short).elim
  | _ :: _, _, 0, _ => rfl
  | C :: Δ, κ, i + 1, short => by
      refine (congrArg (bind (atChoice (C :: Δ) κ)) (read_weaken (variableAt Δ i))).trans ?_
      refine Eq.trans ?_ (bind_atChoice Δ (fun i => κ (i + 1)) i (Nat.lt_of_succ_lt_succ short))
      exact bind_rename (fun _ v => .succ v) (atChoice (C :: Δ) κ) (read (variableAt Δ i))

/-- A closed term, written on the kernel's page and moved to any place. -/
theorem bind_closed {P : LF.Term} (closed : LF.WellScoped 0 P) (κ : Choice Γ) :
    bind (atChoice [] κ) (expression (V := V) [] P) = instanceAt κ P :=
  (bind_read_encode P _ _).trans (instanceAt_congr closed fun _ impossible => absurd impossible (Nat.not_lt_zero _))

/-- A closed term is the same below a binder. -/
theorem instanceAt_weaken {P : LF.Term} (closed : LF.WellScoped 0 P) (κ : Choice Γ) : instanceAt κ.bound P =
    weaken (S := ParametricSource.ParameterTerms Terms (names (V := V))) (t := expr) (instanceAt κ P) := by
  rw [← bind_closed closed κ, ← bind_closed closed κ.bound]
  refine Eq.trans ?_ (rename_bind (atChoice [] κ) (fun _ x => .succ x) (expression [] P)).symm
  exact congrArg (bind · (expression [] P)) (funext fun _ => funext fun v => nomatch v)

/-- The term `t`, closed or not, as an expression of the kernel's page: its variables are those of the context. -/
theorem expression_eq (Δ : Ctx) (t : LF.Term) :
    expression (V := V) Δ t = instanceAt (fun i => expression Δ (.var i)) t :=
  (bind_id (expression Δ t)).symm.trans ((bind_read_encode t (unit names) (variableAt Δ)).trans
    (congrArg (instanceAt · t) (funext fun i => bind_id (read (variableAt Δ i)))))

/-- A closed term as an expression. -/
theorem expression_closed {t : LF.Term} (closed : LF.WellScoped 0 t) (κ : Choice (V := V) []) :
    expression (V := V) [] t = instanceAt κ t :=
  (expression_eq [] t).trans (instanceAt_congr closed fun _ impossible => absurd impossible (Nat.not_lt_zero _))

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
