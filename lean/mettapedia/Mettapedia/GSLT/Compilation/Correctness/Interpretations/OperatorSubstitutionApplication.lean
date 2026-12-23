module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionRegistryLaws
public import Mettapedia.GSLT.Compilation.Correctness.Families.RouteReading
import Mettapedia.GSLT.Control.OperationSupport

/-!
# Application of the computed action

Forwarding an unchanged lexical spelling between presentations can
involve two different permutations. Applying the receiving declaration
recovers its lexical argument order by beta reduction. This is the
implicit case of the same interpretation law as a written template.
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

open FamilyReading.Receiving (Hop)
open IndCompiler.Contextual (Program)
open ConstantExpansion (Bodies expand expandCtx)
open Pattern (literalHead)
open SourceOperands (value values)
open LanguageDef.DependentSignatures.ConstructorImage (abstractAll applyAll invoke sectionTerm)
open TelescopeAbstraction (applyClosed applyClosed_beta)
open FormationSensitive (ContextFormation Judgment)
open Mettapedia.GSLT.FamilyInterpretation (hopApplication)

variable {src dst : Entry} {h : Hop} {images : Bodies Tower.Head} {op : Rule}
  {d f : ConstructorNames.Interpretation} {name : DeclName} {raw : String}
  {k m n : Nat} {σ : Assignment d.before.arity n}

private theorem permuted (Γ : Context k) (Δ : Context m) (name : DeclName)
    (positions : Fin k ≃ Fin m) (args : Assignment k n) :
    BetaSteps (applyClosed Γ args
      (liftClosed (ConstructorNames.Image.mk name k m positions).term))
      (invoke name positions args) := by
  unfold ConstructorNames.Image.term
  dsimp only
  split
  · rename_i same
    have size : k = m := by simpa using Fintype.card_congr positions
    subst m
    have fixed : positions = Equiv.refl _ := Equiv.ext fun i => Fin.ext (same i)
    subst positions
    rw [invoke,LanguageDef.DependentSignatures.ConstructorImage.application Γ]
    exact .refl
  · rw [sectionTerm,LanguageDef.DependentSignatures.ConstructorImage.close Γ]
    have β := applyClosed_beta Γ args (invoke name positions ids)
    simp only [invoke,LanguageDef.DependentSignatures.ConstructorImage.application Δ,
      TelescopeAbstraction.applyClosed_subst,ids] at β ⊢
    exact β

/-- A forwarded declaration accepts exactly the source fields, in
their displayed order, irrespective of replacement order on either side. -/
theorem forwardHead_beta (selected : forwardHead d f = some (images d.name))
    (σ : Assignment d.before.arity n) :
    ∃ width : d.before.arity = f.before.arity,
      BetaSteps (expand images (ConstructorNames.apply d σ))
        (ConstructorNames.apply f (fun i => expand images (σ (i.cast width.symm)))) := by
  unfold forwardHead at selected
  split at selected <;> try contradiction
  rename_i width
  refine ⟨width,?_⟩
  have eq := (Option.some.inj selected).symm
  rw [ConstructorNames.apply,LanguageDef.DependentSignatures.ConstructorImage.interpreted,
    LanguageDef.DependentSignatures.Profile.apply,
    BindingSignatureEmbedding.ClosedOperators.expand_applyClosed images _ d.after.arguments,expand,eq]
  let move := d.change.slots.symm.trans ((finCongr width).trans f.change.slots)
  let args := d.change.move (fun i => expand images (σ i))
  have β := permuted d.after.arguments f.after.arguments f.name move args
  simp only [invoke,move,args,LanguageDef.DependentSignatures.TelescopePermutation.move,
    Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply] at β
  exact β

/-- Carrying a reduced field through a default application does
not add any new equations of the source object language. -/
theorem forwardHead_read {fields : List (Term n)}
    (selected : forwardHead d f = some (images d.name))
    (target : constructor dst raw = some f)
    (matched : List.Forall₂ BetaSteps (forward (fun i => expand images (σ i))) fields) :
    ∃ t, readHead dst raw fields = some t ∧
      BetaSteps (expand images (ConstructorNames.apply d σ)) t := by
  obtain ⟨width,base⟩ := forwardHead_beta selected σ
  let fields' : Assignment f.before.arity n := fun i => expand images (σ (i.cast width.symm))
  have order : forward fields' = forward (fun i => expand images (σ i)) := by
    have same : ∀ {k m : Nat} (w : k = m) (xs : Assignment k n),
        forward (fun i : Fin m => xs (i.cast w.symm)) = forward xs := by
      intro k m w xs
      subst m; rfl
    exact same width (fun i => expand images (σ i))
  rw [← order] at matched
  have read : readHead dst raw (forward fields') = some (ConstructorNames.apply f fields') :=
    (readHead_iff target ..).mpr ⟨_,rfl,rfl⟩
  let pureBeta := { rules dst with headEq := fun _ _ => False, computation := .empty }
  obtain ⟨t,seen,steps⟩ := advanceHead (R := pureBeta) matched read
  exact ⟨t,seen,base.trans steps⟩

variable {A B : Program}
  {names : Binders} {args : List Atom} {fields : List (SourceOperands.Member n)} {Γ : Context n}

/-- Direct syntax uses the receiving declaration at the same spelling
or an explicit operation body. Neither obligation mentions an answer. -/
def Applicable (A B : Program) (h : Hop) (raw : String) : Prop :=
  match h.ops.lookup raw with
  | none => Direct B.root (literalHead raw) ∧
      ∃ f, ConstructorNames.lookup B.root.entry.view .operation (literalHead raw) = some f ∧
        ∀ key, inheritedSort A.root.entry h .operation (literalHead raw) = some key →
          sortEntry B.root.entry key = some f
  | some op => directImage B.root op.image

private theorem operandCount (seen : values B.root n names args = .ok fields) :
    args.length = fields.length := by
  induction args generalizing fields with
  | nil => cases seen; rfl
  | cons a args ih =>
    rw [values] at seen
    obtain ⟨_,_,later⟩ := LanguageDef.ModuleSource.SortReadback.bind_ok seen
    obtain ⟨_,rest,eq⟩ := LanguageDef.ModuleSource.SortReadback.bind_ok later
    cases Except.ok.inj eq
    exact congrArg Nat.succ (ih rest)

/-- An induced template uses the same canonical registered value as
its implicit counterpart. Its printed application substitutes the
displayed vector at the original formal positions. -/
private theorem induced_operand {key : String}
    (route : forwardHead d f = some (images d.name))
    (target : constructor B.root.entry (literalHead key) = some f)
    (arity : op.arity = d.before.arity)
    (pattern : op.image = .apply (literalHead key) ((List.range op.arity).map Pattern.bvar))
    (allowed : directImage B.root op.image)
    (displayed : ∀ a ∈ args, Operand B.root a)
    (seen : values B.root n names args = .ok fields)
    (matched : List.Forall₂ BetaSteps (forward (fun i => expand images (σ i)))
      (fields.map Prod.snd)) :
    ∃ a p t, imageAt names op args = .ok a ∧ value B.root n names a = .ok (p,t) ∧
      BetaSteps (expand images (ConstructorNames.apply d σ)) t ∧ Operand B.root a := by
  obtain ⟨xs,saved,stored,surface,meaning⟩ := storeOperands displayed seen
  have length : op.arity = fields.length := by
    rw [arity]
    simpa [forward] using matched.length_eq
  have size : xs.length = op.arity := by simpa [length] using meaning.length_eq
  have count := length.trans (operandCount seen).symm
  have positional : build [op] op.symbol xs = .apply (literalHead key) xs := by
    simp only [build,Control.OperatorTemplates.lookup,List.find?_cons,size,beq_self_eq_true,
      Bool.and_true,pattern]
    rw [← size]
    exact Control.SyntaxAction.instantiate _ _
  obtain ⟨result,call,path⟩ := forwardHead_read route target matched
  have actual : Denotes B.root.entry (table B.root n names saved)
      (build [op] op.symbol xs) result := by
    rw [positional]
    exact .operation meaning call
  obtain ⟨u,reduced,steps⟩ := actual.beta
  obtain ⟨a,p,printed,read,_,operand⟩ :=
    emitted reduced ((directImage_display allowed).built size surface)
  refine ⟨a,p,u,?_,read,path.trans steps,operand⟩
  simp only [imageAt,count,beq_self_eq_true,ite_true,stored,bind,Except.bind,printed]

/-- The images of earlier subterms may already have reduced. The
result can itself be stored by a surrounding operator. -/
theorem application_operand
    (found : ConstructorNames.lookup A.root.entry.view .operation (literalHead raw) = some d)
    (read : registry A.root.entry B.root.entry h = some images)
    (allowed : Applicable A B h raw)
    (displayed : ∀ a ∈ args, Operand B.root a)
    (seen : values B.root n names args = .ok fields)
    (matched : List.Forall₂ BetaSteps (forward (fun i => expand images (σ i)))
      (fields.map Prod.snd)) :
    ∃ a p t, hopApplication h names raw args = .ok a ∧ value B.root n names a = .ok (p,t) ∧
      BetaSteps (expand images (ConstructorNames.apply d σ)) t ∧ Operand B.root a := by
  unfold Applicable at allowed
  unfold hopApplication
  cases selected : h.ops.lookup raw with
  | none =>
    rw [selected] at allowed
    obtain ⟨direct,f,target,agrees⟩ := allowed
    have route : forwardHead d f = some (images d.name) := by
      cases borrowed : inheritedSort A.root.entry h .operation (literalHead raw) with
      | none => exact registry_implicit read found selected borrowed target
      | some key =>
        have ok := registry_lookup read found
        obtain ⟨_,_,role,spelling⟩ := ConstructorNames.available found
        simpa only [operatorImage,role,spelling,borrowed,agrees _ borrowed,
          Option.bind_some] using ok
    have selectedTarget : constructor B.root.entry (literalHead raw) = some f := by
      simp [constructor,target]
    obtain ⟨t,head,path⟩ :=
      forwardHead_read route selectedTarget matched
    refine ⟨.expression (.grounded (.string raw) :: args),
      .apply (literalHead raw) (fields.map Prod.fst),t,rfl,?_,path,.head direct displayed⟩
    rw [direct.read,seen]
    simp only [bind,pure,Except.bind,Except.pure,head]
  | some op =>
    rw [selected] at allowed
    cases inherited : inheritedSort A.root.entry h .operation (literalHead raw) with
    | some label =>
      obtain ⟨f,key,route,target,arity,pattern⟩ := registry_induced read found selected inherited
      exact induced_operand route target arity pattern allowed displayed seen matched
    | none =>
      rcases registry_declared read found selected inherited with
        ⟨f,key,route,target,arity,pattern⟩ | ⟨arity,t,opened,chosen⟩
      · exact induced_operand route target arity pattern allowed displayed seen matched
      obtain ⟨symbol,k,image,scope⟩ := op
      change k = d.before.arity at arity
      subst k
      let op : Rule := ⟨symbol,d.before.arity,image,scope⟩
      have generic : OpenBody B.root.entry op (rename Fin.rev t) :=
        ⟨t,directImage_denotes allowed opened,rfl⟩
      have length : (fields.map Prod.snd).length = d.before.arity := by
        rw [← matched.length_eq]
        simp [forward]
      obtain ⟨τ,assigned⟩ : ∃ τ : Assignment d.before.arity n, fields.map Prod.snd = forward τ := by
        exact ⟨_,(vector_iff ..).mp (by unfold vector; rw [dite_eq_left length])⟩
      rw [assigned] at matched
      let pureBeta := { rules B.root.entry with headEq := fun _ _ => False, computation := .empty }
      have inner := AlgebraicParallel.stepStar_substitute (rules := pureBeta)
        (advanceEntries (R := pureBeta) matched) (rename Fin.rev t)
      obtain ⟨a,p,u,made,readValue,steps,item⟩ :=
        generic.operandImage pureBeta (directImage_display allowed) displayed seen assigned
      exact ⟨a,p,u,made,readValue,(closeImage_beta chosen σ).trans (inner.trans steps),item⟩

theorem application
    (formed : A.root.Formed)
    (found : ConstructorNames.lookup A.root.entry.view .operation (literalHead raw) = some d)
    (read : registry A.root.entry B.root.entry h = some images)
    (checked : Valid B.root.entry (signatureChecks A.root.entry images))
    (allowed : Applicable A B h raw)
    (context : ContextFormation (rules A.root.entry) Γ)
    (input : FormationSensitive.CtxMor (rules A.root.entry) d.before.arguments Γ σ)
    (displayed : args.all (directOperand B.root))
    (seen : values B.root n names args = .ok fields)
    (matched : List.Forall₂ BetaSteps (forward (fun i => expand images (σ i)))
      (fields.map Prod.snd)) :
    ∃ a p t, hopApplication h names raw args = .ok a ∧ value B.root n names a = .ok (p,t) ∧
      BetaSteps (expand images (ConstructorNames.apply d σ)) t ∧
      Judgment (rules B.root.entry) (expandCtx images Γ) t
        (expand images (subst σ d.before.result)) := by
  obtain ⟨a,p,t,made,readValue,path,_⟩ := application_operand (σ := σ) (A := A) found read
    allowed (fun a mem => directOperand_sound (List.all_eq_true.mp displayed a mem)) seen matched
  have selectedSource : constructor A.root.entry (literalHead raw) = some d := by
    simp [constructor,found]
  have known := declared_head formed.constants (position := none) (current := A.root.entry)
    rfl selectedSource Γ
  have typed : Judgment (rules A.root.entry) Γ (ConstructorNames.apply d σ)
      (subst σ d.before.result) :=
    ⟨context,(ConstructorNames.typed d known input).typing⟩
  exact ⟨a,p,t,made,readValue,path,preserves ((signature_iff.mp checked).judgment typed)
    (beta_in_entry _ path)⟩

#print axioms forwardHead_beta
#print axioms forwardHead_read
#print axioms application_operand
#print axioms application

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
