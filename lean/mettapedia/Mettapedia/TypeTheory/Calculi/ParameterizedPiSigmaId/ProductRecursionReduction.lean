module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.IotaComputation
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TelescopeAbstraction

/-!
# Realization of product recursion by ordinary reduction

Two beta rules for pairs, beta for functions, and the existing
induction rule for natural numbers suffice. In particular a result
at a numerical input is justified by steps on the written terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion

open TypedEquality.Normalization

variable {n : Nat} {Γ : Scope n} {a b : SortKey}

def root : RootComputation Nat :=
  iotaComputation `IndG [(`zero,[]),(`succ,[.recursive])]

abbrev Reduces (x y : Tm Nat 0) :=
  Relation.ReflTransGen (StepCore root (fun _ _ => False)) x y

abbrev Plain := Tm Nat 0

def numeral : Nat → Plain
  | 0 => .const `zero
  | n+1 => .app (.const `succ) (numeral n)

def value : (a : SortKey) → a.Value → Plain
  | .number,n => numeral n
  | .pair a b,p => .pair (value a p.1) (value b p.2)

def assigned (e : Env Γ) : Sub Nat n 0 := fun i => value (Γ i) (e i)

theorem under (e : Env Γ) (x : a.Value) (t : Tm Nat (n+1)) :
    inst0 (value a x) (subst (liftSub (assigned e)) t) = subst (assigned (extend e x)) t := by
  rw [inst0,subst_comp]
  apply subst_ext
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [liftSub_succ]
    exact inst0_rename_wk _ (assigned e i)

theorem apply_body (e : Env Γ) (x : a.Value) (t : Tm Nat (n+1)) :
    Reduces (.app (.lam (subst (liftSub (assigned e)) t)) (value a x))
      (subst (assigned (extend e x)) t) := by
  rw [← under]
  exact .single (.betaPi ..)

theorem argument (f : Plain) {x y : Plain} (h : Reduces x y) :
    Reduces (.app f x) (.app f y) :=
  Relation.ReflTransGen.lift (Tm.app f) (fun _ _ h => StepCore.congAppArg h) _ _ h

theorem pair_steps {x x' y y' : Plain} (p : Reduces x x') (q : Reduces y y') :
    Reduces (.pair x y) (.pair x' y') :=
  Relation.ReflTransGen.trans (b := .pair x' y)
    (Relation.ReflTransGen.lift (fun t => Tm.pair t y) (fun _ _ e => StepCore.congPairFst e) _ _ p)
    (Relation.ReflTransGen.lift (Tm.pair x') (fun _ _ e => StepCore.congPairSnd e) _ _ q)

def iter (m z s t : Plain) : Plain :=
  .app (.app (.app (.app (.const `IndG) m) z) s) t

theorem at_zero (m z s : Plain) : Reduces (iter m z s (numeral 0)) z :=
  .single (.root ⟨m,[z,s],0,`zero,[],[],z,rfl,rfl,rfl,rfl,rfl,rfl⟩)

theorem at_next (m z s : Plain) (n : Nat) :
    Reduces (iter m z s (numeral (n+1)))
      (.app (.app s (numeral n)) (iter m z s (numeral n))) :=
  .single (.root ⟨m,[z,s],1,`succ,[.recursive],[numeral n],s,rfl,rfl,rfl,rfl,rfl,rfl⟩)

theorem operator {x y : Plain} (t : Plain) (h : Reduces x y) :
    Reduces (.app x t) (.app y t) :=
  Relation.ReflTransGen.lift (fun q => Tm.app q t) (fun _ _ h => StepCore.congAppFun h) _ _ h

theorem iterate (m : Plain) (e : Env Γ) (z : Expr Γ a)
    (step : Expr (push (push Γ .number) a) a)
    (base : Reduces (subst (assigned e) z.raw) (value a (z.eval e)))
    (more : ∀ s, Reduces (subst (assigned s) step.raw) (value a (step.eval s))) (i : Nat) :
    Reduces (iter m (subst (assigned e) z.raw)
      (subst (assigned e) (.lam (.lam step.raw))) (numeral i))
      (value a (Nat.rec (motive := fun _ => a.Value) (z.eval e)
        (fun j r => step.eval (extend (extend (a := .number) e j) r)) i)) := by
  induction i with
  | zero => exact (at_zero ..).trans base
  | succ i ih =>
    let r := Nat.rec (motive := fun _ => a.Value) (z.eval e)
      (fun j v => step.eval (extend (extend (a := .number) e j) v)) i
    let ctx := extend (a := .number) e i
    refine (at_next ..).trans ((argument _ ih).trans ?_)
    have apply_i := apply_body (a := .number) e i (.lam step.raw)
    exact (operator (value a r) apply_i).trans
      ((apply_body ctx r step.raw).trans (more (extend ctx r)))

/-- The arithmetic evaluation is realized on the source, not a
second copy of its equations on an assumed numerical interpretation. -/
theorem realization (t : Expr Γ a) (e : Env Γ) :
    Reduces (subst (assigned e) t.raw) (value a (t.eval e)) := by
  induction t with
  | var | zero => exact .refl
  | succ x h => exact argument (.const `succ) (h e)
  | pair x y h k => exact pair_steps (h e) (k e)
  | left v h =>
    exact (Relation.ReflTransGen.lift Tm.fst
      (p := StepCore root (fun _ _ => False)) (fun _ _ r => StepCore.congFst r) _ _ (h e)).tail
      (.betaSigmaFst ..)
  | right v h =>
    exact (Relation.ReflTransGen.lift Tm.snd
      (p := StepCore root (fun _ _ => False)) (fun _ _ r => StepCore.congSnd r) _ _ (h e)).tail
      (.betaSigmaSnd ..)
  | bind x body l r =>
    exact (argument _ (l e)).trans
      ((apply_body e (x.eval e) body.raw).trans (r (extend e (x.eval e))))
  | @fold k Γ a z step size start next arg =>
    let m := subst (assigned e) (.lam (a.typeAt (k+1)))
    exact (argument _ (arg e)).trans (iterate m e z step (start e) next (size.eval e))

theorem call (f : Unary) (x : Nat) :
    Reduces (.app (functionAt f 0) (numeral x)) (numeral (apply f x)) := by
  rw [functionAt,TelescopeAbstraction.liftClosed_zero]
  have env : subst0 (numeral x) = assigned (Γ := fun _ : Fin 1 => .number) (fun _ => x) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  exact (Relation.ReflTransGen.single (r := StepCore root (fun _ _ => False))
    (.betaPi f.raw (numeral x))).trans (by rw [inst0,env]; exact realization f _)

theorem read_sound {t : Tm Nat n} {f : Unary} (h : read t = some f)
    (σ : Sub Nat n 0) {arg : Plain} {x : Nat} (value : Reduces arg (numeral x)) :
    Reduces (.app (subst σ t) arg) (numeral (apply f x)) := by
  obtain rfl := read_iff.mp h
  rw [functionAt,subst_liftClosed]
  exact (argument _ value).trans (call f x)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion
