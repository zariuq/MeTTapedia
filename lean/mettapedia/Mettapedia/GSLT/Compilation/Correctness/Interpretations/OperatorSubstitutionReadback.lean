module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionOperands
public import Mettapedia.GSLT.Compilation.Correctness.DependentSeparation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseHeadTransport

/-!
# Readback of instantiated dependent operators

The result of substituting an authored operator in an ambient
telescope reads as its ordinary open interpretation followed by
directed higher-order reduction. Local binders, copied fields and
dependent result indices are handled by the same substitution.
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

open SourceOperands (value values)
open LanguageDef.ModuleSource.LbnfDecode (Decode)
open Pattern (literalHead)
open ConversionCoherence (StepStar)
open FormationSensitive (ContextFormation Judgment Typing)

variable {T : Motion.Theory} {n : Nat} {names : Binders} {a : Atom} {v : Term n}
  {saved : Leaves} {p : Pattern} {xs : List Pattern} {ys : List (Term n)}

def ReadsBack (T : Motion.Theory) (names : Binders) (saved : Leaves) (p : Pattern) (v : Term n) :
    Prop :=
  ∃ a q, emit saved p = .ok a ∧ value T n names a = .ok (q,v) ∧
    Lambdas (fun _ => none) p q ∧ Operand T a

private theorem emitFields (pairs : List.Forall₂ (ReadsBack T names saved) xs ys) :
    ∃ args fields, emitAll saved xs = .ok args ∧ values T n names args = .ok fields ∧
      fields.map Prod.snd = ys ∧ ∀ a ∈ args, Operand T a := by
  induction pairs with
  | nil => exact ⟨[],[],rfl,rfl,rfl,by simp⟩
  | @cons p v xs ys first _ ih =>
    obtain ⟨a,q,emitted,seen,_,aOk⟩ := first
    obtain ⟨args,fields,printed,read,rfl,rest⟩ := ih
    refine ⟨a :: args,(q,v) :: fields,?_,?_,rfl,List.forall_mem_cons.mpr ⟨aOk,rest⟩⟩
    · simp only [emitAll,emitted,printed,bind,pure,Except.bind,Except.pure]
    · simp only [values,seen,read,bind,pure,Except.bind,Except.pure]

private theorem emitHead {raw : String} (ok : Direct T (literalHead raw))
    (pairs : List.Forall₂ (ReadsBack T names saved) xs ys)
    (read : readHead T.entry (literalHead raw) ys = some v) :
    ReadsBack T names saved (.apply (literalHead raw) xs) v := by
  obtain ⟨args,fields,printed,seen,rfl,ready⟩ := emitFields pairs
  refine ⟨.expression (.grounded (.string raw) :: args),
    .apply (literalHead raw) (fields.map Prod.fst),?_,?_,.other (by simp),.head ok ready⟩
  · rw [emit,printed]
    simp only [bind,pure,Except.bind,Except.pure,beq_iff_eq,tuple_distinct,ite_false,
      Pattern.Head.read_literalHead]
  · rw [ok.read,seen]
    simp only [bind,pure,Except.bind,Except.pure,read]

private theorem emitEval (fn : ReadsBack T names saved p v)
    (pairs : List.Forall₂ (ReadsBack T names saved) xs ys) :
    ReadsBack T names saved (.apply Pattern.evalHead (p :: xs)) (ys.foldl Tm.app v) := by
  obtain ⟨f,q,emitted,seen,_,function⟩ := fn
  obtain ⟨args,fields,printed,rest,rfl,ready⟩ := emitFields pairs
  refine ⟨.expression (.symbol "@apply" :: f :: args),
    .apply Pattern.evalHead (q :: fields.map Prod.fst),?_,?_,.other (by simp),.apply function ready⟩
  · rw [emit,emitAll,emitted,printed]
    rfl
  · rw [value,seen]
    simp only [bind,pure,Except.bind,Except.pure,rest]

private theorem readBlock (k : Nat) (hints : List String)
    (body : ReadsBack T names saved (CoreReduction.wrapBinders k p) v) :
    ReadsBack T names saved (.multiLambda k hints p) v := by
  obtain ⟨a,q,printed,read,same,insideTerm⟩ := body
  obtain ⟨u,rfl⟩ := same.wrapped
  refine ⟨_,.multiLambda k [] u,emit_group _ _ _ printed,?_,.other (by simp),.group insideTerm⟩
  have count : SourceOperands.natural (.grounded (.int k)) = .ok k := by
    simp [SourceOperands.natural]; rfl
  rw [value,read]
  simp only [bind,pure,Except.bind,Except.pure,count,group_wrap]

theorem emitted (meaning : Denotes T.entry (table T n names saved) p v)
    (shown : Display T false p) : ReadsBack T names saved p v := by
  generalize eq : table T n names saved = ρ at meaning
  induction meaning generalizing names with
  | index i => exact ⟨_,_,rfl,indexValue T names i,.other (by simp),.reference _⟩
  | leaf seen =>
    rw [← eq] at seen
    obtain ⟨a,q,printed,read,lit⟩ := table_value seen
    exact ⟨a,q,printed,read,.other (by simp),.literal lit⟩
  | @head _ _ raw xs ys t size _ read ih =>
    cases shown with
    | head ordinary each =>
      have direct := ordinary.resolve_left (Pattern.literalHead_ordinary raw).2.2
      refine emitHead direct (List.forall₂_iff_get.mpr ⟨size,?_⟩) read
      exact fun i a b => ih i a b (each _ (List.getElem_mem a)) eq
  | eval _ size _ ihFn ih =>
    cases shown with
    | head _ each =>
      obtain ⟨fn,args⟩ := List.forall_mem_cons.mp each
      refine emitEval (ihFn fn eq) (List.forall₂_iff_get.mpr ⟨size,?_⟩)
      exact fun i a b => ih i a b (args _ (List.getElem_mem a)) eq
  | bind _ ih =>
    cases shown with
    | bind inside =>
      obtain ⟨a,q,printed,read,same,insideTerm⟩ := ih (names := none :: names) inside
        (by rw [table_under _ _ (Local.anonymous T),eq])
      have lam : SourceOperands.binder "lam" = .ok none := by simp [SourceOperands.binder]; rfl
      refine ⟨.expression [.symbol "lam",a],.lambda none q,?_,?_,same.bind _,
        .bind lam (Local.anonymous T) insideTerm⟩
      · rw [emit,printed]; rfl
      · rw [value.eq_8 _ _ _ _ _ (by decide),lam]
        simp only [bind,pure,Except.bind,Except.pure,read]
  | replace =>
    cases shown with
    | replace no => contradiction
  | @block _ _ k hints _ _ _ ih =>
    cases shown with
    | block inside => exact readBlock k hints (ih (inside.wrap k) eq)

variable {op : Rule} {body : Term op.arity} {args : List Atom}
  {fields : List (SourceOperands.Member n)} {σ : Assignment op.arity n}

/-- Read the declared image in the same scope as its arguments. The
calculation is valid with arbitrary head relations and root equations
in the ambient reduction, including none at all. -/
theorem OpenBody.operandImage (R : Rules Tower.Head) (d : OpenBody T.entry op body)
    (supported : Display T true op.image)
    (written : ∀ a ∈ args, Operand T a)
    (actual : values T n names args = .ok fields)
    (assigned : fields.map Prod.snd = forward σ) :
    ∃ a p t, OperatorSubstitution.imageAt names op args = .ok a ∧
      value T n names a = .ok (p,t) ∧ StepStar R (subst σ body) t ∧ Operand T a := by
  obtain ⟨xs,saved,seen,surface,meaning⟩ := storeOperands written actual
  rw [assigned] at meaning
  have arity : xs.length = op.arity := by simpa [forward] using meaning.length_eq
  have count : op.arity = args.length := by
    have length : ∀ {xs : List Atom} {fields : List (SourceOperands.Member n)},
        values T n names xs = .ok fields → xs.length = fields.length := by
      intro xs fields read
      induction xs generalizing fields with
      | nil => cases read; rfl
      | cons a xs ih =>
        rw [values] at read
        obtain ⟨_,_,tail⟩ := LanguageDef.ModuleSource.SortReadback.bind_ok read
        obtain ⟨_,rest,eq⟩ := LanguageDef.ModuleSource.SortReadback.bind_ok tail
        cases Except.ok.inj eq
        exact congrArg Nat.succ (ih rest)
    rw [length actual]
    simpa [forward] using (congrArg List.length assigned).symm
  obtain ⟨t,reduced,steps⟩ := (d.specialize meaning).spines R
  obtain ⟨a,p,printed,read,_,operand⟩ := emitted reduced (supported.built arity surface)
  refine ⟨a,p,t,?_,read,steps,operand⟩
  simp only [OperatorSubstitution.imageAt,count,beq_self_eq_true,ite_true,seen,
    bind,Except.bind,printed]

theorem OpenBody.imageAt (R : Rules Tower.Head) (d : OpenBody T.entry op body)
    (supported : Display T true op.image)
    (written : ∀ a ∈ args, Operand T a)
    (actual : values T n names args = .ok fields)
    (assigned : fields.map Prod.snd = forward σ) :
    ∃ a p t, OperatorSubstitution.imageAt names op args = .ok a ∧
      value T n names a = .ok (p,t) ∧ StepStar R (subst σ body) t := by
  obtain ⟨a,p,t,produced,read,steps,_⟩ := d.operandImage R supported written actual assigned
  exact ⟨a,p,t,produced,read,steps⟩

/-- Every successful image has the semantics of the declared body.
There is no choice of a second term at the receiving end. -/
theorem OpenBody.imageAt_sound (R : Rules Tower.Head) (d : OpenBody T.entry op body)
    (supported : Display T true op.image)
    (written : ∀ a ∈ args, Operand T a)
    (actual : values T n names args = .ok fields)
    (assigned : fields.map Prod.snd = forward σ)
    (made : OperatorSubstitution.imageAt names op args = .ok a)
    (read : value T n names a = .ok (p,v)) :
    StepStar R (subst σ body) v := by
  obtain ⟨_,_,_,printed,seen,steps⟩ := d.imageAt R supported written actual assigned
  cases Except.ok.inj (made.symm.trans printed)
  cases Except.ok.inj (read.symm.trans seen)
  exact steps

/-- Registration changes declaration lookup, retaining the level
tower's universe policy and empty computational root. -/
theorem preserves {e : Entry} {Γ : Context n} {source target A : Term n}
    (generic : Judgment (rules e) Γ source A) (steps : StepStar (rules e) source target) :
    Judgment (rules e) Γ target A := by
  have heads : FormationSensitive.HeadPreservation (rules e) := by
    intro k Ξ h h' u valid same
    obtain ⟨_,target,_,le⟩ := LevelTower.HeadTyping.transport valid same
    exact .cumul (.headType target) le
  have roots : FormationSensitive.RootPreservation (rules e) := by
    intro k Ξ x y t _ _ impossible
    exact impossible.elim
  exact generic.steps_preserve
    (DependentFormation.regular e.registration)
    (EmptyRootConversion.piConversionBoundary _ rfl LevelTower.headEq_symmetric)
    (EmptyRootConversion.sigmaConversionBoundary _ rfl LevelTower.headEq_symmetric)
    heads roots steps

/-- A checked open body is typed once in the entire dependent argument
telescope. Substitution changes the result type along with the term.
Subject reduction is only used to pass from the unreduced application
to the displayed answer. -/
theorem OpenBody.typedImage {Δ : Context op.arity} {Γ : Context n} {result : Term op.arity}
    (d : OpenBody T.entry op body) (supported : Display T true op.image)
    (written : ∀ a ∈ args, Operand T a)
    (actual : values T n names args = .ok fields)
    (assigned : fields.map Prod.snd = forward σ)
    (typed : Typing (rules T.entry) Δ body result)
    (formed : ContextFormation (rules T.entry) Γ)
    (fits : FormationSensitive.CtxMor (rules T.entry) Δ Γ σ) :
    ∃ a p t, OperatorSubstitution.imageAt names op args = .ok a ∧
      value T n names a = .ok (p,t) ∧ StepStar (rules T.entry) (subst σ body) t ∧
      Judgment (rules T.entry) Γ t (subst σ result) := by
  obtain ⟨a,p,t,printed,seen,steps⟩ := d.imageAt (rules T.entry) supported written actual assigned
  have generic : Judgment (rules T.entry) Γ (subst σ body) (subst σ result) :=
    ⟨formed,typed.substitute fits⟩
  exact ⟨a,p,t,printed,seen,steps,preserves generic steps⟩

#print axioms emitted
#print axioms OpenBody.imageAt
#print axioms OpenBody.typedImage

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
