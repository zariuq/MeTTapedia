module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionDeclarations
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Generators
public import Mettapedia.GSLT.Compilation.Correctness.DependentMapCheck

/-!
# Application of a declared operator image

The formal context comes from the source declaration. Reading the
template supplies its arity and body. A single generic judgment checks
that body at the receiving result type, and an ordinary context
morphism checks an occurrence. Every substitution at that occurrence
is handled by the same theorem.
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

open LanguageDef.ModuleSource
open FamilyReading.Receiving (templates visible)
open IndCompiler.Contextual (Program)
open FormationSensitive (Judgment ContextFormation)
open ConversionCoherence (StepStar)
open SourceOperands (value values)
open SortReadback (bind_ok)

variable {r : ModuleGrammar.Reader} {P : Program} {params : List String} {label : String}
  {term : Atom} {op : Rule} {e : Entry} {n k : Nat} {Δ : Context k} {Γ : Context n}
  {body result : Term k} {σ : Assignment k n}

/-- The checked rule was read from the unique embedded body at the
actual source formals. The head and arity do not come from a caller. -/
theorem template_source (seen : templates r P params label term = .ok op) :
    op.symbol = Pattern.literalHead label ∧ op.arity = params.length ∧
    op.image.freeFvarNames = [] ∧
    ∃ text, term = .grounded (.string text) ∧
      EmbeddedPatterns.operation r (visible P) params label text = .ok op ∧
      EmbeddedPatterns.body r (visible P) params text = .ok op.image := by
  unfold templates at seen
  split at seen <;> try contradiction
  rename_i text
  obtain ⟨selected,read,tail⟩ := bind_ok seen
  obtain ⟨_,_,eq⟩ := bind_ok tail
  cases Except.ok.inj eq
  have parsed := read
  unfold EmbeddedPatterns.operation at parsed
  obtain ⟨p,image,checked⟩ := bind_ok parsed
  split at checked <;> try contradiction
  rename_i closed
  split at checked <;> try contradiction
  rename_i made
  cases checked
  obtain ⟨head,count,syntaxEq⟩ := Control.OperatorTemplates.rule_read.mp made
  rw [syntaxEq]
  exact ⟨head,count,List.isEmpty_iff.mp closed,text,rfl,read,image⟩

/-- All obligations are ordinary dependent judgments. Each argument
sees exactly the earlier fields through the same substitution. -/
def obligations (Δ : Context k) (body result : Term k) (Γ : Context n)
    (σ : Assignment k n) : List Check :=
  .field Δ body result :: slots Δ Γ σ

theorem obligations_iff :
    Valid e (obligations Δ body result Γ σ) ↔
      Judgment (rules e) Δ body result ∧ ContextFormation (rules e) Γ ∧
        FormationSensitive.CtxMor (rules e) Δ Γ σ := by
  rw [← slots_iff]
  change (∀ q ∈ Check.field Δ body result :: slots Δ Γ σ,
    DependentFormation.Answers (program e) q.answer) ↔ _
  rw [List.forall_mem_cons,DependentFormation.answers_iff]
  rfl

/-- Any valid body and instance eventually pass the general formation
search. Only success at a finite rank supplies a judgment. -/
theorem eventually_formed :
    (∃ limit, ∀ rank ≥ limit,
      (resolveChecks e (obligations Δ body result Γ σ) rank).isSome) ↔
      Judgment (rules e) Δ body result ∧ ContextFormation (rules e) Γ ∧
        FormationSensitive.CtxMor (rules e) Δ Γ σ := by
  rw [← obligations_iff,resolves_iff]
  simp only [Option.isSome_iff_exists]

theorem formed_at {rank : Nat}
    (seen : (resolveChecks e (obligations Δ body result Γ σ) rank).isSome) :
    Judgment (rules e) Δ body result ∧ ContextFormation (rules e) Γ ∧
      FormationSensitive.CtxMor (rules e) Δ Γ σ := by
  obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp seen
  exact obligations_iff.mp ((replay_iff ..).mp ⟨w,resolves _ _ ok⟩)

variable {names : Binders} {args : List Atom} {fields : List (SourceOperands.Member n)}
  {raw B : Term params.length} {formal : Context params.length}
  {actual : Assignment params.length n}

/-- A successful reading of the displayed arguments identifies the
same substitution used in the open dependent judgment. -/
theorem declared_image (parsed : templates r P params label term = .ok op)
    (direct : directImage P.root op.image)
    (opened : expression P.root.entry (fun _ => none) op.image = some raw)
    (displayed : args.all (directOperand P.root))
    (seen : values P.root n names args = .ok fields)
    (checked : vector params.length (fields.map Prod.snd) = some actual)
    (formed : Valid P.root.entry (obligations formal (rename Fin.rev raw) B Γ actual)) :
    ∃ a p t, imageAt names op args = .ok a ∧ value P.root n names a = .ok (p,t) ∧
      StepStar (rules P.root.entry) (subst actual (rename Fin.rev raw)) t ∧
      Judgment (rules P.root.entry) Γ t (subst actual B) := by
  obtain ⟨_,width,_⟩ := template_source parsed
  obtain ⟨generic,context,fits⟩ := obligations_iff.mp formed
  obtain ⟨symbol,k,image,scope⟩ := op
  change k = params.length at width
  subst k
  let op : Rule := ⟨symbol,params.length,image,scope⟩
  have meaning : OpenBody P.root.entry op (rename Fin.rev raw) :=
    ⟨raw,directImage_denotes direct opened,rfl⟩
  exact meaning.typedImage (directImage_display direct)
    (fun a mem => directOperand_sound (List.all_eq_true.mp displayed a mem)) seen
    ((vector_iff ..).mp checked) generic.typing context fits

/-- The neutral-scope spelling is the same operation as a scoped
application in an empty list of binder names. -/
theorem image_correct (parsed : templates r P params label term = .ok op)
    (direct : directImage P.root op.image)
    (opened : expression P.root.entry (fun _ => none) op.image = some raw)
    (displayed : args.all (directOperand P.root))
    (seen : values P.root n [] args = .ok fields)
    (checked : vector params.length (fields.map Prod.snd) = some actual)
    {rank : Nat}
    (accepted : (resolveChecks P.root.entry
      (obligations formal (rename Fin.rev raw) B Γ actual) rank).isSome) :
    ∃ a p t, image op args = .ok a ∧ value P.root n [] a = .ok (p,t) ∧
      StepStar (rules P.root.entry) (subst actual (rename Fin.rev raw)) t ∧
      Judgment (rules P.root.entry) Γ t (subst actual B) :=
  declared_image parsed direct opened displayed seen checked
    (obligations_iff.mpr (formed_at accepted))

#print axioms template_source
#print axioms eventually_formed
#print axioms declared_image
#print axioms image_correct

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
