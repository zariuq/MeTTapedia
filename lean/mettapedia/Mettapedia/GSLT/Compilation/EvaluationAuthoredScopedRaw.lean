module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedObjects
public import Mettapedia.OSLF.MeTTaIL.ScopedInstantiationAlpha

/-! # The raw contextual matcher and produced instance of an authored schema

The output assembly records every raw occurrence it must resolve. Coverage
compares its names and declaration indices with the matched occurrences.
The raw law uses the supplied ambient context at its actual length.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF
open Binding MeTTaIL
open Syntax ScopedRuleMatching
open LanguageDef.BindingSyntax
open ScopedElaboration ScopedElaboration.SchemaElaboration
open ScopedElaboration.AmbientCorrespondence ScopedElaboration.AmbientMatching
open ScopedElaboration.RawInstantiation (inputName inputIndex)
open EvaluationScopedSchemaTerms (Bodies)
variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty : TypeExpr}

theorem input_from_derive {c : Program l n ty} (hit : derive? l n ty = some c) :
    elaborateAuthoredSchema? l n .left ty = some c.input := by
  unfold derive? prepare at hit
  split at hit
  · cases a : elaborateAuthoredSchema? l n .left ty with
    | none => rw [a] at hit; contradiction
    | some left =>
      cases b : elaborateAuthoredOutput? l n .right ty with
      | none => rw [a,b] at hit; contradiction
      | some right =>
        rw [a,b] at hit
        change (fromSides left right).toOption = some c at hit
        unfold fromSides at hit
        split at hit
        · contradiction
        · exact congrArg (fun q : Program l n ty => some q.input) (Option.some.inj hit)
  · contradiction


def Program.coveredOutputs (c : Program l n ty) : Bool :=
  c.output.compiled.occurrences.all fun o => c.input.compiled.inputOccurrences.any fun a =>
    inputName a == outputName o && (inputIndex a).val == (outputIndex o).val

def alignBodies {r : RewriteRule} {s t : RuleBindingSpec} {Γ : List TypeExpr} (eq : s = t)
    (bodies : AmbientBodies l r s Γ) : AmbientBodies l r t Γ := eq ▸ bodies

private theorem aligned_value {r : RewriteRule} {s t : RuleBindingSpec} {Γ : List TypeExpr}
    (eq : s = t) (bodies : AmbientBodies l r s Γ) (a : Fin (metaArities (language := l) r s).length)
    (o : Fin (metaArities (language := l) r t).length) (same : a.val = o.val) :
    contextualValue (bodies a) = contextualValue ((alignBodies eq bodies) o) := by
  subst t
  obtain rfl : a = o := Fin.ext same
  rfl

def Program.outputBodies (c : Program l n ty) {Γ : List TypeExpr} (bodies : AmbientBodies l (l.rewrites.get n) c.input.spec Γ) :
    AmbientBodies l (l.rewrites.get n) c.output.spec Γ :=
  alignBodies (Option.some.inj (c.input.attached.symm.trans c.output.attached)) bodies

private theorem covers {c : Program l n ty} {Γ : List TypeExpr} (covered : c.coveredOutputs = true)
    (bodies : AmbientBodies l (l.rewrites.get n) c.input.spec Γ) (raw : ScopedRuleMatching.Assignment)
    (matched : ContextualCapturesInputs c.input.compiled.inputOccurrences raw bodies) :
    CapturesOutputs c.output.compiled.occurrences raw (c.outputBodies bodies) := by
  intro o inside
  obtain ⟨a,found,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered o inside)
  obtain ⟨name,index⟩ := Bool.and_eq_true_iff.mp yes
  rw [←beq_iff_eq.mp name,matched a found]
  exact congrArg some (aligned_value _ bodies _ _ (beq_iff_eq.mp index))

/-- Every typed input instance has a raw match. Its outputs agree after
binder-label erasure, with literal agreement for a canonical contractum. -/
theorem Program.raw_instances (c : Program l n ty) (derived : derive? l n ty = some c)
    (covered : c.coveredOutputs = true) {Γ : List TypeExpr}
    (σ : AmbientBodies l (l.rewrites.get n) c.input.spec Γ) :
    let r := l.rewrites.get n
    let s := erase (scopedInstantiation σ c.input.compiled.term)
    let t := erase (outputInstantiation (c.outputBodies σ) c.output.compiled.term)
    (matchRuleAt r c.input.spec Γ.length s) ≠ [] ∧
      ∀ raw ∈ matchRuleAt r c.input.spec Γ.length s,
        (reduct? r c.input.spec Γ.length raw).map Pattern.eraseBinderMetadata = some t ∧
        (r.right.hasCanonicalBinderMetadata = true → reduct? r c.input.spec Γ.length raw = some t) := by
  have observed := (elaborateAuthoredSchema?_matching (ambient := Γ) c.input (input_from_derive derived)).1 [] σ
  have src := c.input.comparison_eq (authored := (l.rewrites.get n).left) rfl
  obtain ⟨raw,hit⟩ := observed.complete (contextualAgreesInputs_empty _ σ)
  have hits (a : ScopedRuleMatching.Assignment) :
      a ∈ matchRuleAt (l.rewrites.get n) c.input.spec Γ.length (erase (scopedInstantiation σ c.input.compiled.term)) ↔
      a ∈ matchAt (l.rewrites.get n) c.input.spec Γ.length .left [] 0 [] c.input.source.eraseBinderMetadata
        (erase (scopedInstantiation σ c.input.compiled.term)) := by
    let subject := erase (scopedInstantiation σ c.input.compiled.term)
    let readMatches := fun pattern => matchAt (l.rewrites.get n) c.input.spec Γ.length .left [] 0 [] pattern subject
    change a ∈ readMatches (l.rewrites.get n).left ↔ a ∈ readMatches c.input.source.eraseBinderMetadata
    have labels := RawMatching.matchAt_eraseBinderMetadata
      (l.rewrites.get n) c.input.spec Γ.length .left [] 0 [] (l.rewrites.get n).left subject
    exact (congrArg (fun results => a ∈ results)
      (labels.symm.trans (congrArg readMatches src.symm))).to_iff
  refine ⟨List.ne_nil_of_mem ((hits raw).mpr hit),?_⟩
  intro a actual
  have captured := covers covered σ a (observed.captures a ((hits a).mp actual))
  have eq := Option.some.inj (c.input.attached.symm.trans c.output.attached)
  have read := c.output.instantiates a (c.outputBodies σ) captured
  have locals : c.output.locals = [] := Option.some.inj c.output.atBinders.symm
  refine ⟨?_, fun canonical => ?_⟩
  · rw [eq, reduct?, instantiateAt?_eraseBinderMetadata, ← c.output.comparison_eq rfl]
    rw [show (instantiateAt? (l.rewrites.get n) c.output.spec Γ.length .right [] 0 a c.output.source.eraseBinderMetadata) =
      some (erase (outputInstantiation (c.outputBodies σ) c.output.compiled.term)) by
        simpa only [locals, List.length_nil] using read]
    exact congrArg some (Pattern.eraseBinderMetadata_eq_self_of_canonical
      (erase_hasCanonicalBinderMetadata _))
  · exact (congrArg (fun spec => reduct? (l.rewrites.get n) spec Γ.length a) eq).trans
      (c.output.reduct canonical a (c.outputBodies σ) captured)

private def moveTerm {r : RewriteRule} {s t : RuleBindingSpec} {loc : List TypeExpr}
    (term : Term (SchemaSignature l r s) loc ty) (same : s = t) (empty : loc = []) :
    Term (SchemaSignature l r t) [] ty := by
  rw [same,empty] at term
  exact term

private theorem closed_output {r : RewriteRule} {s t : RuleBindingSpec} {loc : List TypeExpr}
    (term : Term (SchemaSignature l r s) loc ty) (same : s = t) (empty : loc = [])
    (σ : Bodies (signatureOf l) (metaArities (language := l) r t)) :
    erase (outputInstantiation (alignBodies same.symm (ContextualAssignment.ofClosed σ [])) term) =
      erase (Binding.instantiate σ (moveTerm term same empty)) := by
  subst t loc
  have substitution : (fun k (v : Var [] k) => Term.var (S := signatureOf l) (injPrefix (S := signatureOf l) (Γ := []) [] v)) =
      (fun _ v => Term.var v) := by funext k v; exact nomatch v
  change erase (ContextualAssignment.instantiate (ContextualAssignment.ofClosed σ []) _ _ term) = _
  rw [ContextualAssignment.instantiate_ofClosed,substitution,bind_id]
  rfl

/-- On a closed typed instance, raw matching has a witness and its outputs
agree with the runner after binder-label erasure. Canonical contracta also
give literal agreement. -/
theorem Program.raw_run_objects (c : Program l n ty) (derived : derive? l n ty = some c)
    (covered : c.coveredOutputs = true)
    (σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec))
    (canonical : TargetReification.CanonicalObject (Binding.instantiate σ c.input.compiled.term)) :
    let r := l.rewrites.get n
    let s := erase (Binding.instantiate σ c.input.compiled.term)
    let t := erase (Binding.instantiate σ (outputTerm c.input c.output))
    c.run? s = some t ∧ matchRuleAt r c.input.spec 0 s ≠ [] ∧
      ∀ raw ∈ matchRuleAt r c.input.spec 0 s,
        (reduct? r c.input.spec 0 raw).map Pattern.eraseBinderMetadata = c.run? s ∧
        (r.right.hasCanonicalBinderMetadata = true → reduct? r c.input.spec 0 raw = c.run? s) := by
  have run := c.run_objects σ canonical
  obtain ⟨hit,sound⟩ := c.raw_instances derived covered (ContextualAssignment.ofClosed σ [])
  have left := scopedInstantiation_ofClosed_empty (language := l) (rule := l.rewrites.get n) (spec := c.input.spec)
    (locals := []) σ c.input.compiled.term
  rw [left] at hit sound
  simp only [List.length_nil] at hit sound
  refine ⟨run,hit,?_⟩
  intro raw member
  have same := closed_output c.output.compiled.term
    (Option.some.inj (c.output.attached.symm.trans c.input.attached))
    (Option.some.inj c.output.atBinders.symm) σ
  have ends := (congrArg some same).trans run.symm
  exact ⟨(sound raw member).1.trans ends,
    fun canonicalRight => ((sound raw member).2 canonicalRight).trans ends⟩

/-- Canonical contracta have the same literal results in raw and scoped execution. -/
theorem Program.raw_run_objects_canonical (c : Program l n ty) (derived : derive? l n ty = some c)
    (covered : c.coveredOutputs = true)
    (σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec))
    (canonical : TargetReification.CanonicalObject (Binding.instantiate σ c.input.compiled.term))
    (canonicalRight : (l.rewrites.get n).right.hasCanonicalBinderMetadata = true) :
    let r := l.rewrites.get n
    let s := erase (Binding.instantiate σ c.input.compiled.term)
    ∀ raw ∈ matchRuleAt r c.input.spec 0 s, reduct? r c.input.spec 0 raw = c.run? s :=
  fun raw member => ((c.raw_run_objects derived covered σ canonical).2.2 raw member).2 canonicalRight

/-- For an independently queried canonical object and a specified typed
body assignment, the original raw capture and reduct together characterize
both the matching whole input and the actual public answer. -/
theorem Program.raw_closed_iff (c : Program l n ty) (derived : derive? l n ty = some c)
    (covered : c.coveredOutputs = true)
    (σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec))
    (canonical : TargetReification.CanonicalObject (Binding.instantiate σ c.input.compiled.term))
    (target : Term (signatureOf l) [] ty) (typed : TargetReification.CanonicalObject target) (out : Pattern) :
    let r := l.rewrites.get n
    (Binding.instantiate σ c.input.compiled.term = target ∧ c.run? (erase target) = some out) ↔
      ∃ raw ∈ matchRuleAt r c.input.spec 0 (erase target),
        ContextualCapturesInputs c.input.compiled.inputOccurrences raw (ContextualAssignment.ofClosed σ []) ∧
        (reduct? r c.input.spec 0 raw).map Pattern.eraseBinderMetadata = some out := by
  let bodies := ContextualAssignment.ofClosed σ []
  have left := scopedInstantiation_ofClosed_empty (language := l) (rule := l.rewrites.get n)
    (spec := c.input.spec) (locals := []) σ c.input.compiled.term
  have matchEq := authored_left_match_canonical_iff c.input (input_from_derive derived) bodies target
    (left.symm ▸ canonical) typed
  change _ ↔ scopedInstantiation bodies c.input.compiled.term = target at matchEq
  rw [show scopedInstantiation bodies c.input.compiled.term = Binding.instantiate σ c.input.compiled.term from left] at matchEq
  have run := (c.raw_run_objects derived covered σ canonical).2.2
  constructor
  · rintro ⟨rfl,returns⟩
    obtain ⟨raw,mem,captured⟩ := matchEq.mpr rfl
    exact ⟨raw,mem,captured,(run raw mem).1.trans returns⟩
  · rintro ⟨raw,mem,captured,returns⟩
    obtain rfl := matchEq.mp ⟨raw,mem,captured⟩
    exact ⟨rfl,(run raw mem).1.symm.trans returns⟩

#print axioms Program.raw_closed_iff
#print axioms Program.raw_run_objects
#print axioms Program.raw_run_objects_canonical
#print axioms Program.raw_instances
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
