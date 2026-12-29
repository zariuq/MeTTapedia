module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueWords
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening a binder with a number read by value

The input argument may contain noncanonical digits. Raising and
instantiating preserve their meaning, including beneath lambdas,
dependent products and local definitions. The same induction works
for the two operations because only their action on variables differs.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open Articles (Terms)
open UnseenValues (expr head level const sortAt)
open CodedDerivations (Places)
open Files (Names)
open RecursorSubstitution (Map apply)
open Arithmetic (digits numeral)
open ParametricSource (ParameterTerms)
open SelectedSpine (TermAt)
open FamilyIndices (R move)
open FieldIndices (Scope)
open ScopeReflection (Slots Separates Rendered)
open Spec (Expr)
open AppliedFamily (field appAt)
open Elimination (under)
open LiteralSyntax (number written seqBytes)
open _root_.Lean (Name)

namespace ValueWords

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {M : Places N} {U other : Nat}
    {P Q : Name → Prop} {src dst : Scope (Names N) Γ} {a : TermAt N Γ}
    {x y : Expr} {σ : Map (Names N) Γ Δ} {target : Scope (Names N) Δ} {k : Nat}

open DigitSubstitution (Preserves)
open RecursorSubstitution (under_apply)
open ContainerInstance (substitute)

inductive Action where
  | insert (n : Nat)
  | openAt (value : Expr)

def Action.on : Action → Nat → Expr → Expr
  | .insert n, k, e => e.liftN n k
  | .openAt v, k, e => e.inst v k

variable {op : Action}

/-- Only variables require a choice of interpretation. -/
structure Fits (M : Places N) (other U : Nat) (P : Name → Prop) (op : Action) (k : Nat)
    (σ : Map (Names N) Γ Δ) (src : Scope (Names N) Γ) (dst : Scope (Names N) Δ) : Prop where
  digits : Preserves σ
  localAt : ∀ i v, src.localAt i = some (.var v) → Word M other U P dst (apply σ (.var v)) (op.on k (.bvar i))
  levelAt : ∀ u, apply σ (src.universeAt u) = dst.universeAt u
  constant : ∀ c us, apply σ (src.constantAt c us) = dst.constantAt c us
  record : ∀ c, (apply σ (src.recordAt c).1, apply σ (src.recordAt c).2) = dst.recordAt c
  literal : ∀ l, apply σ (src.literalAt l) = dst.literalAt l

def Beneath (M : Places N) (other U : Nat) (P : Name → Prop) (op : Action) :=
  ∀ {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {b : TermAt N Ω} {k i : Nat},
    Word M other U P env b (op.on k (.bvar i)) →
      Word M other U P env.push (under b) (op.on (k+1) (.bvar (i+1)))

private theorem variable_before {S : Signature} {δ γ : Ctx S} {s : S.Srt}
    {ρ : Ren S δ γ} {z : Term S δ s} {v : Var γ s} (eq : rename ρ z = .var v) :
    ∃ x, z = .var x := by
  cases z with
  | var x => exact ⟨x,rfl⟩
  | op => cases eq

theorem Fits.push (ok : Fits M other U P op k σ src target) (beneath : Beneath M other U P op) :
    Fits M other U P op (k+1) (RecursorSubstitution.push σ) src.push target.push where
  digits := ok.digits.push
  localAt := by
    intro i w seen
    cases i with
    | zero =>
      cases seen
      cases op with
      | insert n => rw [Action.on,Expr.liftN_bvar_lt (Nat.zero_lt_succ k)]; exact .slot rfl
      | openAt v => rw [Action.on,Expr.inst_bvar_lt (Nat.zero_lt_succ k)]; exact .slot rfl
    | succ i =>
      obtain ⟨z,read,eq⟩ := Option.map_eq_some_iff.mp seen
      rw [← eq,under_apply]
      obtain ⟨v,rfl⟩ := variable_before eq
      exact beneath (ok.localAt i _ read)
  levelAt := by intro u; simp only [Scope.push, under_apply, ok.levelAt]
  constant := by intro c us; simp only [Scope.push, under_apply, ok.constant]
  record := by intro c; simp only [Scope.push, under_apply, ← ok.record c]
  literal := by intro l; simp only [Scope.push, under_apply, ok.literal]

theorem Word.carry (read : Word M other U P src a x) (ok : Fits M other U P op k σ src target)
    (beneath : Beneath M other U P op) : Word M other U P target (apply σ a) (op.on k x) := by
  induction read generalizing Δ k with
  | slot seen => exact ok.localAt _ _ seen
  | sortLevel wf eq =>
    have e := (ok.levelAt _).symm.trans (congrArg (apply σ) eq)
    cases op <;> exact .sortLevel wf e
  | name active wf eq =>
    have e := eq.move σ ok.levelAt ok.constant
    cases op <;> exact .name active wf e
  | @numeric _ _ h n d value eq =>
    have v := (DigitSubstitution.stable M other ok.digits d).trans value
    have e := (ok.literal _).symm.trans ((congrArg (apply σ) eq).trans
      (congrArg (number (apply σ h)) (RecordVocabulary.numeral_fixed σ n)))
    cases op <;> exact .numeric v e
  | @text _ _ s h bytes eq =>
    have e := (ok.literal _).symm.trans (congrArg (apply σ) eq)
    cases op <;> exact .text (h := apply σ h) (bytes := apply σ bytes) e
  | app _ _ l r => cases op <;> exact .app (l ok) (r ok)
  | abstraction _ _ l r => cases op <;> exact .abstraction (l ok) (r (ok.push beneath))
  | product _ _ l r => cases op <;> exact .product (l ok) (r (ok.push beneath))
  | shared _ _ _ l m r => cases op <;> exact .shared (l ok) (m ok) (r (ok.push beneath))
  | fieldAt live recd pos _ ih =>
    have e := (ok.record _).symm.trans
      (congrArg (fun t => (apply σ t.1,apply σ t.2)) recd)
    have index := (RecursorSubstitution.position σ _).symm.trans (congrArg (apply σ) pos)
    cases op <;> exact .fieldAt live e index (ih ok)

theorem inserting (M : Places N) (other U : Nat) (P : Name → Prop) (n : Nat) :
    Beneath M other U P (.insert n) := by
  intro Ω env b k i read
  rw [Action.on,Expr.liftN_bvar] at read ⊢
  rw [show (if i+1 < k+1 then i+1 else i+1+n) = (if i < k then i else i+n) + 1
    by split <;> split <;> omega]
  cases read with
  | slot seen => exact .slot (congrArg (Option.map under) seen)

theorem Word.raise (read : Word M other U P src a x) (ρ : R (Names N) Γ Δ) {n : Nat}
    (gap : ScopeShift.Gap (move ρ src) target n k) :
    Word M other U P target (rename ρ a) (x.liftN n k) := by
  rw [← bind_var_eq_rename]
  refine read.carry (σ := fun _ v => .var (ρ _ v)) (op := .insert n) (k := k)
    ?_ (inserting M other U P n)
  refine ⟨.rename ρ,?_,?_,?_,?_,?_⟩
  · intro i w seen
    rw [Action.on, Expr.liftN_bvar]
    exact .slot ((gap.position i).trans (congrArg (Option.map (rename ρ)) seen))
  · intro l; rw [gap.universes]; exact bind_var_eq_rename _ _
  · intro c us; rw [gap.constants]; exact bind_var_eq_rename _ _
  · intro c; rw [gap.records]; exact congrArg₂ Prod.mk (bind_var_eq_rename _ _) (bind_var_eq_rename _ _)
  · intro l; rw [gap.literals]; exact bind_var_eq_rename _ _

theorem Word.lift (read : Word M other U P src a x) :
    Word M other U P src.push (under a) x.lift :=
  read.raise (fun _ v => .succ v) (ScopeShift.one src)

theorem opening (M : Places N) (other U : Nat) (P : Name → Prop) (v : Expr) :
    Beneath M other U P (.openAt v) := by
  intro Ω env b k i read
  have next : (Expr.bvar (i+1)).inst v (k+1) = ((Expr.bvar i).inst v k).liftN 1 :=
    by rw [Expr.liftN_inst_lo _ _ _ _ _ (Nat.zero_le k), Expr.liftN_bvar,ite_eq_right (Nat.not_lt_zero i)]
  rw [Action.on,next]
  exact read.lift

theorem Fits.supply (arg : Word M other U P src a y) :
    Fits M other U P (.openAt y) 0 (extend (S := ParameterTerms Terms (Names N)) a) src.push src := by
  refine ⟨.open a,?_,?_,?_,?_,?_⟩
  · intro i w seen
    cases i with
    | zero =>
      cases seen
      rw [Action.on,Expr.inst_bvar_self,Expr.liftN_zero]
      exact arg
    | succ i =>
      obtain ⟨z,read,eq⟩ := Option.map_eq_some_iff.mp seen
      obtain ⟨v,rfl⟩ := variable_before eq
      cases eq
      rw [Action.on,Expr.inst_bvar_succ]
      exact .slot read
  · exact fun _ => inst_weaken (S := ParameterTerms Terms (Names N)) _ a
  · exact fun _ _ => inst_weaken (S := ParameterTerms Terms (Names N)) _ a
  · exact fun _ => congrArg₂ Prod.mk
      (inst_weaken (S := ParameterTerms Terms (Names N)) _ a)
      (inst_weaken (S := ParameterTerms Terms (Names N)) _ a)
  · exact fun _ => inst_weaken (S := ParameterTerms Terms (Names N)) _ a

theorem Word.plug {w : TermAt N (expr :: Γ)}
    (body : Word M other U P src.push w x) (arg : Word M other U P src a y) :
    Word M other U P src (substitute w a) (x.inst y) :=
  body.carry (Fits.supply arg) (opening M other U P y)

/-- A noncanonical zero survives passage through an inner binder. -/
theorem raised_zero {h : T (Names N) Γ head}
    (owner : src.literalAt (.natVal 0) = number h (numeral 0)) :
    let a := Scope.literal (number h (Arithmetic.evenTerm Arithmetic.zeroTerm))
    let body : TermAt N (expr :: Γ) := Scope.lam (.var .zero) (.var (.succ .zero))
    Word M other U P src (substitute body a)
      (.lam (.lit (.natVal 0)) (.lit (.natVal 0))) := by
  intro a body
  have zero : Word M other U P src a (.lit (.natVal 0)) :=
    .numeric (DigitSubstitution.definite _ _ Arithmetic.even_zero_term.1) owner
  have read : Word M other U P src.push body (.lam (.bvar 0) (.bvar 1)) :=
    .abstraction (.slot rfl) (.slot rfl)
  exact read.plug zero

/-- Replacing a digit variable itself may change the reading. -/
theorem digit_change (M : Places N) (Γ : List (Ty H Empty)) :
    let v : T (Names N) (digits :: Γ) digits := .var .zero
    let a : T (Names N) Γ digits := numeral 1
    DigitSubstitution.number M 0 (substitute v a) ≠ DigitSubstitution.number M 0 v := by
  intro v a
  let r : DigitInterpretation.Atoms N (digits :: Γ) :=
    ⟨v,(by intro eq; unfold v at eq; cases eq),(by intro n eq; unfold v at eq; cases eq),
      (by intro n eq; unfold v at eq; cases eq)⟩
  have same : DigitSubstitution.number M 0 v = 0 := DigitInterpretation.atom M (fun _ => 0) r
  change DigitSubstitution.number M 0 (numeral 1 : T (Names N) Γ digits) ≠ _
  rw [same,DigitSubstitution.printed]
  decide

end
end ValueWords
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource


