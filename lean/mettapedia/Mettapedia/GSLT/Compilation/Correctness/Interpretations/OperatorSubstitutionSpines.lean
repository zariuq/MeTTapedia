module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionMeaning
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AlgebraicParallel
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveSubjectReduction

/-!
# Reduction of open operator applications

Each consumed argument is either appended to a neutral spine or
substituted through a binder. The whole simplification is a directed
sequence of ordinary higher-order reductions. The theorem does not
require confluence, normalization or a rule identifying a source
constructor with its image.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open ConversionCoherence (StepStar)
open CoreReduction (wrapBinders)

variable {e : Entry} {n k : Nat} {ρ : Names n} {R : Rules Tower.Head}
  {p q : Pattern} {f x : Term n} {xs : List Pattern} {ys zs : List (Term n)}

private theorem advanceApplication {g y : Term n} (fn : StepStar R f g)
    (arg : StepStar R x y) : StepStar R (.app f x) (.app g y) :=
  .trans (fn.lift (fun t => Tm.app t x) (fun _ _ h => .congAppFun h))
    (arg.lift (Tm.app g) (fun _ _ h => .congAppArg h))

theorem advanceSpine {g : Term n} (fn : StepStar R f g)
    (args : List.Forall₂ (StepStar R) ys zs) :
    StepStar R (ys.foldl Tm.app f) (zs.foldl Tm.app g) := by
  induction args generalizing f g with
  | nil => exact fn
  | cons step _ ih => exact ih (advanceApplication fn step)

theorem advanceEntries {σ τ : Assignment k n}
    (args : List.Forall₂ (StepStar R) (forward σ) (forward τ)) :
    ∀ i, StepStar R (σ i) (τ i) := by
  intro i
  have item := args.get (i := i.rev.val) (by simp only [forward,List.length_ofFn]; exact i.rev.isLt)
    (by simp only [forward,List.length_ofFn]; exact i.rev.isLt)
  simp only [forward,List.get_eq_getElem,List.getElem_ofFn] at item
  change StepStar R (σ i.rev.rev) (τ i.rev.rev) at item
  simpa only [Fin.rev_rev] using item

theorem advanceHead {label : String} (args : List.Forall₂ (StepStar R) ys zs)
    (read : readHead e label ys = some x) :
    ∃ y, readHead e label zs = some y ∧ StepStar R x y := by
  cases found : constructor e label with
  | some d =>
    obtain ⟨σ,rfl,rfl⟩ := (readHead_iff found _ _).mp read
    have length : zs.length = d.before.arity := by rw [← args.length_eq]; simp [forward]
    obtain ⟨τ,rfl⟩ : ∃ τ : Assignment d.before.arity n, zs = forward τ := by
      exact ⟨_,(vector_iff ..).mp (by unfold vector; rw [dite_eq_left length])⟩
    refine ⟨_,(readHead_iff found _ _).mpr ⟨τ,rfl,rfl⟩,?_⟩
    have steps := AlgebraicParallel.stepStar_substitute (advanceEntries args)
      (ConstructorNames.apply d ids)
    simpa only [ConstructorNames.apply,LanguageDef.DependentSignatures.ConstructorImage.natural,
      subComp_ids_right] using steps
  | none =>
    simp only [readHead,found,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at read ⊢
    obtain ⟨head,seen,rfl⟩ := read
    exact ⟨_,⟨head,seen,rfl⟩,advanceSpine .refl args⟩

private theorem argumentSnoc (args : List.Forall₂ (Denotes e ρ) xs ys)
    (last : Denotes e ρ p x) : List.Forall₂ (Denotes e ρ) (xs ++ [p]) (ys ++ [x]) := by
  induction args with
  | nil => exact .cons last .nil
  | cons a _ ih => exact .cons a ih

/-- Extending an already neutral application is associative in the
spine, whereas applying a lambda is beta reduction. -/
theorem Denotes.consume (R : Rules Tower.Head) (fn : Denotes e ρ p f) (arg : Denotes e ρ q x) :
    ∃ t, Denotes e ρ (OperatorSubstitution.consume p q) t ∧ StepStar R (.app f x) t := by
  have neutral : ∀ {p f}, Denotes e ρ p f →
      ∃ t, Denotes e ρ (.apply Pattern.evalHead [p,q]) t ∧ StepStar R (.app f x) t :=
    fun d => ⟨_,.spine d (.cons arg .nil),.refl⟩
  cases fn with
  | bind body => exact ⟨_,.instantiate body arg,.single (.betaPi _ _)⟩
  | @eval _ _ p f xs ys d size each =>
    have args : List.Forall₂ (Denotes e ρ) xs ys := List.forall₂_iff_get.mpr ⟨size,each⟩
    refine ⟨_,.spine d (argumentSnoc args arg),?_⟩
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact .refl
  | @head _ _ raw _ _ _ size each read =>
    simp only [OperatorSubstitution.consume,beq_iff_eq,(Pattern.literalHead_ordinary raw).2.2,
      ite_false]
    exact neutral (.head size each read)
  | index i => exact neutral (.index i)
  | leaf seen => exact neutral (.leaf seen)
  | replace body value => exact neutral (.replace body value)
  | block body => exact neutral (.block body)

theorem Denotes.consumed (R : Rules Tower.Head) (fn : Denotes e ρ p f)
    (args : List.Forall₂ (Denotes e ρ) xs ys) :
    ∃ t, Denotes e ρ (xs.foldl OperatorSubstitution.consume p) t ∧ StepStar R (ys.foldl Tm.app f) t := by
  induction args generalizing p f with
  | nil => exact ⟨f,fn,.refl⟩
  | @cons a b xs ys first _ ih =>
    obtain ⟨u,next,step⟩ := fn.consume R first
    obtain ⟨t,whole,steps⟩ := ih next
    have fixed : List.Forall₂ (StepStar R) ys ys :=
      List.forall₂_iff_get.mpr ⟨rfl,fun _ _ _ => .refl⟩
    exact ⟨t,whole,(advanceSpine step fixed).trans steps⟩

private theorem advanceReplacement {t u : Term (n+1)} {y : Term n}
    (body : StepStar R t u) (arg : StepStar R x y) : StepStar R (inst0 x t) (inst0 y u) := by
  have changed : ∀ i, StepStar R (subst0 x i) (subst0 y i) :=
    fun i => Fin.cases arg (fun _ => .refl) i
  exact .trans (body.lift (subst (subst0 x)) (fun _ _ h => h.substitute _))
    (AlgebraicParallel.stepStar_substitute changed u)

private theorem advanceFields (size : xs.length = ys.length)
    (each : ∀ i (a : i < xs.length) (b : i < ys.length),
      ∃ t, Denotes e ρ (applySpines xs[i]) t ∧ StepStar R ys[i] t) :
    ∃ zs, List.Forall₂ (Denotes e ρ) (allSpines xs) zs ∧ List.Forall₂ (StepStar R) ys zs := by
  have pairs : List.Forall₂
      (fun p y => ∃ t, Denotes e ρ (applySpines p) t ∧ StepStar R y t) xs ys :=
    List.forall₂_iff_get.mpr ⟨size,each⟩
  clear size each
  induction pairs with
  | nil => exact ⟨[],.nil,.nil⟩
  | cons pair _ ih =>
    obtain ⟨t,d,step⟩ := pair
    obtain ⟨zs,ds,steps⟩ := ih
    exact ⟨t :: zs,.cons d ds,.cons step steps⟩

theorem spinesHead (raw : String) (xs : List Pattern) :
    applySpines (.apply (Pattern.literalHead raw) xs) =
      .apply (Pattern.literalHead raw) (allSpines xs) := by
  rw [applySpines]
  cases allSpines xs <;> simp [(Pattern.literalHead_ordinary raw).2.2]

theorem spinesWrap (count : Nat) (p : Pattern) :
    applySpines (wrapBinders count p) = wrapBinders count (applySpines p) := by
  induction count with
  | zero => rfl
  | succ k ih => simp only [wrapBinders,applySpines,ih]

theorem Denotes.spines (R : Rules Tower.Head) (d : Denotes e ρ p x) :
    ∃ t, Denotes e ρ (applySpines p) t ∧ StepStar R x t := by
  induction d with
  | index i => exact ⟨_,.index i,.refl⟩
  | leaf seen => exact ⟨_,.leaf seen,.refl⟩
  | head size _ read ih =>
    obtain ⟨zs,ds,steps⟩ := advanceFields size ih
    obtain ⟨t,action,sequence⟩ := advanceHead steps read
    rw [spinesHead]
    exact ⟨t,.operation ds action,sequence⟩
  | eval _ size _ ihFn ih =>
    obtain ⟨g,dg,fn⟩ := ihFn
    obtain ⟨zs,ds,steps⟩ := advanceFields size ih
    obtain ⟨t,dt,path⟩ := dg.consumed R ds
    simp only [applySpines,allSpines,beq_self_eq_true,ite_true]
    exact ⟨t,dt,.trans (advanceSpine fn steps) path⟩
  | bind _ ih =>
    obtain ⟨t,d,steps⟩ := ih
    exact ⟨_,.bind d,steps.lift Tm.lam (fun _ _ h => .congLam h)⟩
  | replace _ _ left right =>
    obtain ⟨t,d,body⟩ := left
    obtain ⟨y,a,arg⟩ := right
    exact ⟨_,.instantiate d a,advanceReplacement body arg⟩
  | block _ ih =>
    obtain ⟨t,d,steps⟩ := ih
    rw [spinesWrap] at d
    exact ⟨_,.block d,steps⟩

/-- The reduction itself needs no equations of the receiving stage.
The calculation only uses built-in computation. -/
theorem Denotes.beta (d : Denotes e ρ p x) :
    ∃ t, Denotes e ρ (applySpines p) t ∧ BetaSteps x t :=
  d.spines { rules e with headEq := fun _ _ => False, computation := .empty }

#print axioms Denotes.spines
#print axioms Denotes.beta

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
