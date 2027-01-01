module

public import Mettapedia.GSLT.Compilation.Correctness.InterpretationCertificates
public import Mettapedia.GSLT.Compilation.Correctness.CoreRewrites

/-!
# Substitution in a certified image of a rule

Each source premise is a hypothesis at the original parameters. First
specialize those parameters, then interpret the judgment and specialize
the target parameters. The same substitutions act on every premise
and on the conclusion. Conversely, testing all such uses includes the
generic one in the rule's own frame.

The specialization to authored rewrites is for the fragment read by
`ScopedStepInference.Authored.read`, with a step at each premise port.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment generator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Hosting.Premises (ContextualInference)
open IndCompilation (Under OpenProof open_iff)

namespace TheoryMaps.JudgmentMap

variable {S T : Signature} {X Y : Type}
  {a : X → List (MetaArity S)} {b : Y → List (MetaArity T)}
  (φ : JudgmentMap a b) {H : Presentation b}

/-- One composite assignment computes both ways of interpreting the instance. -/
theorem specialize {A C : Frame S} {D : Frame T}
    (σ : Assignment A.arity C.arity) (τ : Assignment (φ.frame C).arity D.arity)
    (q : Judgment a A) :
    (φ.judgment (q.instantiate σ)).instantiate τ =
      (φ.judgment q).instantiate (Assignment.compose τ (φ.assignment σ)) := by
  rw [φ.judgment_instantiate,ContextualBaseChange.composite]

/-- Every source instance, including proofs in an arbitrary target
context. The converse uses the contextual generators at their declared
arities and keeps exactly the interpreted source premises available. -/
theorem open_image_iff (r : ContextualInference a) :
    OpenProof H (φ.inference r) ↔
      ∀ (C : Frame S) (D : Frame T) (σ : Assignment r.frame.arity C.arity)
        (τ : Assignment (φ.frame C).arity D.arity) (Γ : Judgment b D × Unit → Prop),
        (∀ p ∈ r.premises, Under H Γ ((φ.judgment (p.instantiate σ)).instantiate τ)) →
        Under H Γ ((φ.judgment (r.conclusion.instantiate σ)).instantiate τ) := by
  constructor
  · intro proof C D σ τ Γ supplied
    rw [φ.specialize]
    apply open_iff.mp proof D _ Γ
    intro q member
    obtain ⟨p,atSource,rfl⟩ := List.mem_map.mp member
    have used := supplied p atSource
    rw [φ.specialize] at used
    exact used
  · intro all
    apply open_iff.mpr
    intro D τ Γ supplied
    have result := all r.frame D (generator r.frame.arity) τ Γ (by
      intro p member
      rw [ContextualBaseChange.identity]
      exact supplied _ (List.mem_map_of_mem member))
    rw [ContextualBaseChange.identity] at result
    exact result

end TheoryMaps.JudgmentMap

namespace ContextualPresentation.Candidate

variable {A B : ContextualPresentation} (f : Candidate A B)
  (enumerate : ∀ i, Enumeration (f.localTheory i))

/-- A finite certificate exists at a site exactly when the rule image
works uniformly in source and target assignments. -/
theorem checkAt_instances (i : A.rules.Site) :
    (∃ n, f.checkAt enumerate i n = true) ↔
      ∀ (C : Frame A.binding) (D : Frame B.binding)
        (σ : Assignment (A.rules.rule i).frame.arity C.arity)
        (τ : Assignment (f.forms.frame C).arity D.arity) (Γ : Judgment B.arity D × Unit → Prop),
        (∀ p ∈ (A.rules.rule i).premises,
          Under B.rules Γ ((f.forms.judgment (p.instantiate σ)).instantiate τ)) →
        Under B.rules Γ
          ((f.forms.judgment ((A.rules.rule i).conclusion.instantiate σ)).instantiate τ) :=
  (f.checkAt_iff enumerate i).trans (f.forms.open_image_iff (A.rules.rule i))

/-- The candidate's own choice of target parameters. -/
abbrev translate (q : A.Fact) : B.Fact := (f.forms.judgment q).instantiate f.assign

theorem at_instance {i : A.rules.Site} {n : Nat}
    (ok : f.checkAt enumerate i n = true)
    (σ : Assignment (A.rules.rule i).frame.arity A.frame.arity) (Γ : B.Fact × Unit → Prop)
    (supplied : ∀ p ∈ (A.rules.rule i).premises, Under B.rules Γ (f.translate (p.instantiate σ))) :
    Under B.rules Γ (f.translate ((A.rules.rule i).conclusion.instantiate σ)) :=
  (f.checkAt_instances enumerate i).mp ⟨n,ok⟩ A.frame B.frame σ f.assign Γ supplied

end ContextualPresentation.Candidate

namespace CoreRewrites

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (signatureOf)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaArities)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open ScopedStepInference (Authored Claims claim premiseOperand)
open EvaluationScopedSchemaTerms (toListSchema)
open EvaluationAuthoredScopedRule (outputTerm)
open ContextualPresentation (ofTheory Candidate Enumeration)

/-- Supply the formal bodies with the local variables in front of the
caller variables. The argument spine is the one read at each occurrence. -/
abbrev opened {S : Signature} {M : List (MetaArity S)} {Δ Ξ : Ctx S} {t : S.Srt}
    (C : Frame S) (bodies : ContextualAssignment S M Δ)
    (left right : Term (withMetas S M) Ξ t) : Claims S C :=
  let entry := fun x => includeTerm C.arity (bodies.instantiate
    (fun _ v => .var (weakenVar Ξ v)) (fun _ v => .var (injPrefix Ξ v)) x)
  claim (entry left) (entry right)

variable {L : LanguageDef.Source} {C : Frame (signatureOf L)} {B : ContextualPresentation}

abbrev authored (i : ReadRule L) := (Authored.read L i.val.1 i.val.2).get i.property

/-- Substitution at a site admitted by the scoped-step reader. A premise
can open its own telescope, independently of the other premises. Both
sides of every step use the very same assignment of the source formals. -/
theorem open_image (f : Candidate (ofTheory (presentation L) C) B)
    (i : ReadRule L) (Δ : Ctx (signatureOf L))
    (ok : OpenProof B.rules (f.image (i,Δ)))
    (bodies : ContextualAssignment (signatureOf L)
      (metaArities (language := L) (L.rewrites.get i.val.1) (authored i).left.spec) Δ)
    (Γ : B.Fact × Unit → Prop)
    (supplied : ∀ k, let p := (authored i).premises k
      Under B.rules Γ (f.translate (opened C bodies
        (toListSchema (premiseOperand (authored i).left p.found (by decide) p.source))
        (toListSchema (premiseOperand (authored i).left p.found (by decide) p.target))))) :
    Under B.rules Γ (f.translate (opened C bodies (authored i).left.compiled.term
      (outputTerm (authored i).left (authored i).right))) := by
  have proof := (f.forms.open_image_iff ((presentation L).rule (i,Δ))).mp ok C B.frame
    (liftBodies C.arity bodies) f.assign Γ
  change (∀ p ∈ ((authored i).inferenceAt Δ).premises,
    Under B.rules Γ (f.translate (p.instantiate (liftBodies C.arity bodies)))) →
    Under B.rules Γ (f.translate (((authored i).inferenceAt Δ).conclusion.instantiate
      (liftBodies C.arity bodies))) at proof
  rw [premisesAt_eq,conclusionAt_instance] at proof
  apply proof
  intro p mem
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
  erw [premiseAt_instance C.arity (authored i) Δ bodies k]
  exact supplied k

/-- A successful code supplies the open proof at its selected occurrence. -/
theorem checked_image (f : Candidate (ofTheory (presentation L) C) B)
    (enumerate : ∀ i, Enumeration (f.localTheory i)) (i : ReadRule L)
    (Δ : Ctx (signatureOf L)) {n : Nat} (ok : f.checkAt enumerate (i,Δ) n = true)
    (bodies : ContextualAssignment (signatureOf L)
      (metaArities (language := L) (L.rewrites.get i.val.1) (authored i).left.spec) Δ)
    (Γ : B.Fact × Unit → Prop)
    (supplied : ∀ k, let p := (authored i).premises k
      Under B.rules Γ (f.translate (opened C bodies
        (toListSchema (premiseOperand (authored i).left p.found (by decide) p.source))
        (toListSchema (premiseOperand (authored i).left p.found (by decide) p.target))))) :
    Under B.rules Γ (f.translate (opened C bodies (authored i).left.compiled.term
      (outputTerm (authored i).left (authored i).right))) := by
  exact open_image f i Δ ((f.checkAt_iff enumerate (i,Δ)).mp ⟨n,ok⟩) bodies Γ supplied

end CoreRewrites

#print axioms TheoryMaps.JudgmentMap.specialize
#print axioms TheoryMaps.JudgmentMap.open_image_iff
#print axioms ContextualPresentation.Candidate.checkAt_instances
#print axioms ContextualPresentation.Candidate.at_instance
#print axioms CoreRewrites.open_image
#print axioms CoreRewrites.checked_image

end Mettapedia.GSLT.Compilation.Correctness
