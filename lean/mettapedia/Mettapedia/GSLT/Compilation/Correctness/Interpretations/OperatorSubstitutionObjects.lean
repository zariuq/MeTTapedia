module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionTransport

/-!
# Recursive action on open object expressions

An interpreted subexpression can reduce beta redexes before it is
copied, discarded, passed to another operation or placed under a binder.
The composed reduction starts at the expansion of the original term.
Typing is required for the outer object only.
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
open IndCompiler.Contextual
open ConstantExpansion (Bodies expand expandCtx)
open Pattern (literalHead)
open SourceOperands (value values freeText nominal scalar)
open LanguageDef.ModuleSource.SortReadback (bind_ok)
open Mettapedia.GSLT.FamilyInterpretation (hopApplication hopObjectAt hopSortName)
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open FormationSensitive (ContextFormation Judgment)

variable {A B : Program} {h : Hop} {images : Bodies Tower.Head}
  {d f : ConstructorNames.Interpretation} {n : Nat} {raw : String}
  {names : Binders} {a b : Atom} {p q : Pattern} {v u : Term n}
  {xs ys : List Atom} {fields : List (SourceOperands.Member n)}

def TransportedFields (B : Program) (h : Hop) (images : Bodies Tower.Head) (names : Binders)
    (xs : List Atom) (fields : List (SourceOperands.Member n)) : Prop :=
  ∃ ys ts, xs.mapM (hopObjectAt h names) = .ok ys ∧ values B.root n names ys = .ok ts ∧
    List.Forall₂ BetaSteps ((fields.map Prod.snd).map (expand images)) (ts.map Prod.snd) ∧
    (∀ y ∈ ys, Operand B.root y) ∧
    ((∀ x ∈ xs, FixedWidth h x) →
      fields.map (fun x => Blocks.width x.1) = ts.map (fun x => Blocks.width x.1))

theorem transportFields
    (each : ∀ a ∈ xs, ∀ {p : Pattern} {v : Term n}, value A.root n names a = .ok (p,v) →
      Transported B h images names a p v)
    (seen : values A.root n names xs = .ok fields) : TransportedFields B h images names xs fields := by
  induction xs generalizing fields with
  | nil =>
    cases seen
    exact ⟨[],[],rfl,rfl,.nil,by simp,fun _ => rfl⟩
  | cons a xs ih =>
    rw [values] at seen
    obtain ⟨⟨p,v⟩,first,tail⟩ := bind_ok seen
    obtain ⟨fs,rest,eq⟩ := bind_ok tail
    cases Except.ok.inj eq
    obtain ⟨b,q,u,hb,hq,β,legal,_,shape⟩ := each a List.mem_cons_self first
    obtain ⟨ys,ts,mapped,read,steps,valid,preserved⟩ :=
      ih (fun x mem => each x (List.mem_cons_of_mem _ mem)) rest
    refine ⟨b :: ys,(q,u) :: ts,?_,?_,.cons β steps,List.forall_mem_cons.mpr ⟨legal,valid⟩,?_⟩
    · simp only [List.mapM_cons,hb,mapped,Bind.bind,pure,Except.bind,Except.pure]
    · simp only [values,hq,read,Bind.bind,pure,Except.bind,Except.pure]
    · intro fixed
      obtain ⟨one,more⟩ := List.forall_mem_cons.mp fixed
      simp only [List.map_cons,shape one,preserved more]

theorem forward_expanded {k : Nat} (images : Bodies Tower.Head) (σ : Assignment k n) :
    (forward σ).map (expand images) = forward (fun i => expand images (σ i)) := by
  simp [forward,List.map_ofFn,Function.comp_def]

private theorem implicitWidth
    (allowed : Applicable A B h raw)
    (made : hopApplication h names raw ys = .ok b) (plain : h.ops.lookup raw = none)
    (read : values B.root n names ys = .ok fields)
    (result : value B.root n names b = .ok (q,u)) : Blocks.width q = none := by
  rw [Applicable,plain] at allowed
  rw [hopApplication,plain] at made
  cases Except.ok.inj made
  unfold FamilyReading.text at result
  rw [allowed.1.read,read] at result
  simp only [bind,Except.bind] at result
  split at result <;> try contradiction
  cases Except.ok.inj result
  rfl

theorem Object.transported (object : Object A B h a)
    (table : registry A.root.entry B.root.entry h = some images)
    (seen : value A.root n names a = .ok (p,v)) :
    Transported B h images names a p v := by
  induction object generalizing n names p with
  | reference x =>
    rw [value] at seen
    obtain ⟨i,rfl,rfl,_⟩ := storeReference seen
    exact ⟨.symbol x,_,_,hopSymbol ..,by rw [value]; exact seen,.refl,.reference _,.other (by simp),
      fun _ => rfl⟩
  | scalar same => exact moveScalar same seen
  | nominal typeName name source target => exact moveNominal table typeName name source target seen
  | @operation raw xs d direct source allowed _ ih =>
    rw [direct.read] at seen
    obtain ⟨fields,read,last⟩ := bind_ok seen
    split at last <;> try contradiction
    rename_i t selected
    cases Except.ok.inj last
    have head : constructor A.root.entry (literalHead raw) = some d := by
      simp [constructor,source]
    obtain ⟨σ,ordered,rfl⟩ := (readHead_iff head _ _).mp selected
    obtain ⟨ys,ts,mapped,ready,steps,valid,_⟩ := transportFields (fun x mem => ih x mem) read
    rw [ordered,forward_expanded] at steps
    obtain ⟨b,q,u,made,result,path,operand⟩ :=
      application_operand source table allowed valid ready steps
    refine ⟨b,q,u,?_,result,path,operand,.other (by simp),?_⟩
    · rw [hopObjectAt,mapped]
      exact made
    · intro fixed
      exact (implicitWidth allowed made (fixed raw xs rfl) ready result).symm
  | @bind tag hint x bound fresh _ ih =>
    have tagNe : tag ≠ "@apply" := by
      rintro rfl
      rw [binder_notApply] at bound
      contradiction
    rw [value.eq_8 _ _ _ _ _ tagNe] at seen
    obtain ⟨name,nameOk,tail⟩ := bind_ok seen
    cases Except.ok.inj (bound.symm.trans nameOk)
    obtain ⟨⟨r,t⟩,inside,eq⟩ := bind_ok tail
    cases Except.ok.inj eq
    obtain ⟨b,q,u,mapped,read,steps,legal,outer,_⟩ := ih inside
    refine ⟨.expression [.symbol tag,b],.lambda hint q,.lam u,?_,?_,
      steps.lift Tm.lam (fun _ _ h => .congLam h),.bind bound fresh legal,outer.bind hint,fun _ => rfl⟩
    · rw [hopObjectAt,bound]
      simp only [mapped,Bind.bind,pure,Except.bind,Except.pure]
    · rw [value.eq_8 _ _ _ _ _ tagNe,bound]
      simp only [read,Bind.bind,pure,Except.bind,Except.pure]
  | eval _ _ fn ih =>
    rw [value] at seen
    obtain ⟨⟨r,t⟩,first,tail⟩ := bind_ok seen
    obtain ⟨fields,read,eq⟩ := bind_ok tail
    cases Except.ok.inj eq
    obtain ⟨b,q,u,hb,hq,head,legal,_,_⟩ := fn first
    obtain ⟨ys,ts,mapped,ready,steps,valid,_⟩ := transportFields (fun x mem => ih x mem) read
    let pureBeta := { rules B.root.entry with headEq := fun _ _ => False, computation := .empty }
    refine ⟨_,.apply Pattern.evalHead (q :: ts.map Prod.fst),(ts.map Prod.snd).foldl Tm.app u,
      hopEval hb mapped,?_,?_,.apply legal valid,.other (by simp),fun _ => rfl⟩
    · rw [value,hq]
      simp only [ready,Bind.bind,pure,Except.bind,Except.pure]
    · rw [expandSpine]
      exact advanceSpine (R := pureBeta) head steps
  | @group i x _ ih =>
    rw [value] at seen
    obtain ⟨⟨r,t⟩,first,tail⟩ := bind_ok seen
    obtain ⟨k,width,last⟩ := bind_ok tail
    obtain ⟨z,block,eq⟩ := bind_ok last
    cases Except.ok.inj eq
    obtain ⟨b,q,u,hb,hq,steps,legal,same,_⟩ := ih first
    obtain ⟨z',rebuilt,prefixes,left,right⟩ := same.transfer block
    refine ⟨_,z',u,hopGroup i hb,?_,steps,.group legal,prefixes,fun _ => left.trans right.symm⟩
    rw [value,hq]
    simp only [width,rebuilt,Bind.bind,pure,Except.bind,Except.pure]

/-- Every typing of the displayed source object is preserved at the
expanded type, even if the body and its arguments simplify first. -/
theorem Object.typed {Γ : Context n} {U : Term n} (object : Object A B h a)
    (table : registry A.root.entry B.root.entry h = some images)
    (checked : Valid B.root.entry (signatureChecks A.root.entry images))
    (seen : value A.root n names a = .ok (p,v))
    (typed : Judgment (rules A.root.entry) Γ v U) :
    ∃ b q u, hopObjectAt h names a = .ok b ∧ value B.root n names b = .ok (q,u) ∧
      BetaSteps (expand images v) u ∧ Judgment (rules B.root.entry) (expandCtx images Γ)
        u (expand images U) := by
  obtain ⟨b,q,u,made,read,path,_⟩ := object.transported table seen
  exact ⟨b,q,u,made,read,path,
    preserves ((signature_iff.mp checked).judgment typed) (beta_in_entry _ path)⟩

#print axioms Object.transported
#print axioms Object.typed

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
