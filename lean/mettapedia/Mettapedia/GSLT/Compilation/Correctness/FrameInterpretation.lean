module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualDiagram
public import Mettapedia.GSLT.Compilation.Correctness.FrameDeclarations
public import Mettapedia.GSLT.Compilation.Correctness.OpenPresentationSearch

/-!
# Interpreting a declared reduction position by an open proof

After a change of constructors a position can become a premise of
a rule. The receiving theory needs only an open derivation under the
image of the child step. Checking one such derivation in the generic
frame is necessary and sufficient for all choices of siblings, child
terms, caller substitutions and ambient hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FrameDeclarations

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding (Signature Ctx Term Args MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator Judgment)
open Mettapedia.GSLT.Compilation.ScopedStepInference (stepArity Claims claim Inference)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open TheoryMaps (JudgmentMap)
open IndCompilation (Under OpenProof open_iff)

variable {S T U : Signature} {X Y : Type}
  {a : X → List (MetaArity T)} {b : Y → List (MetaArity U)}
  (H : Presentation a) (f : JudgmentMap (stepArity (S := S)) a)

/-- What a mapped frame can do at any particular call. All arguments
and the child proof see the same specialization of the caller. -/
def PreservesPort (p : Port S) (Γ : Ctx S) : Prop :=
  ∀ (B : Frame S) (D : Frame T) (σ : Assignment (f.frame B).arity D.arity)
    (args : Args (signature S B.arity) (S.arity p.op) Γ)
    (x y : Term (signature S B.arity) (p.binders ++ Γ) p.holeSort)
    (Δ : Judgment a D × Unit → Prop),
    Under H Δ ((f.judgment (claim x y)).instantiate σ) →
    Under H Δ ((f.judgment (claim (plug p args x) (plug p args y))).instantiate σ)

theorem port_iff (p : Port S) (Γ : Ctx S) :
    PreservesPort H f p Γ ↔ OpenProof H (f.inference (congruence p Γ)) := by
  constructor
  · intro lift
    apply open_iff.mpr
    intro D σ Δ proof
    have result := lift (unknownFrame p Γ) D σ (unknownArgs p Γ)
      (holeUnknown p Γ) (resultUnknown p Γ) Δ
      (proof _ (List.mem_singleton_self _))
    exact result
  · intro generic B D σ args x y Δ child
    obtain ⟨τ,pre,post⟩ := (congruence_congruenceAt p Γ B).complete args x y
    have rule := open_iff.mp generic D (Assignment.compose σ (f.assignment τ)) Δ
    have apply_at (j : Claims S (congruence p Γ).frame) :
        (f.judgment j).instantiate (Assignment.compose σ (f.assignment τ)) =
          (f.judgment (j.instantiate τ)).instantiate σ := by
      rw [f.judgment_instantiate,ContextualBaseChange.composite]
    rw [← post, ← apply_at]
    apply rule
    intro z mem
    obtain ⟨w,member,rfl⟩ := List.mem_map.mp mem
    erw [apply_at w,pre w member]
    exact child


/-- The receiving checker can use a finite proof graph. The single
hypothesis is the hole step in its own scope, even under a binder. -/
theorem certificate_iff (p : Port S) (Γ : Ctx S)
    (listing : ContextualPresentation.Enumeration
      (ContextualPresentation.ofTheory H (f.frame (unknownFrame p Γ)))) :
    PreservesPort H f p Γ ↔
      ∃ code, listing.check (f.inference (congruence p Γ)).premises
        (f.inference (congruence p Γ)).conclusion code = true := by
  erw [port_iff,ContextualPresentation.Enumeration.certificate_iff,
    ContextualPresentation.Open.witness_iff]
  let r := f.inference (congruence p Γ)
  have hypotheses :
      (fun z : Judgment a r.frame × Unit => z.1 ∈ r.premises) =
      (fun z => z ∈ r.premises.map fun x => (x,())) := by
    funext z
    obtain ⟨x,⟨⟩⟩ := z
    simp
  unfold OpenProof
  erw [hypotheses]
  rfl


section Discovery

open Mettapedia.Machines.LevinSearch (explain explain_finds)
open PresentationSearch (Guide proposal fallback)

variable (p : Port S) (Γ : Ctx S) (listing : ContextualPresentation.Enumeration
  (ContextualPresentation.ofTheory H (f.frame (unknownFrame p Γ))))
  (guide : Guide)

/-- Look for the generic image once. A successful code supplies a law
for all instances. The guide may suggest a proof at any time. -/
def discover (rounds : ℕ) :=
  let r := f.inference (congruence p Γ)
  explain (proposal guide) PresentationSearch.size
    (listing.check r.premises r.conclusion) rounds

theorem discover_iff :
    (∃ rounds, (discover H f p Γ listing guide rounds).isSome) ↔ PreservesPort H f p Γ := by
  refine Iff.trans ?_ (certificate_iff H f p Γ listing).symm
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨code,_⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨code.val,code.property⟩
  · rintro ⟨code,checked⟩
    exact ⟨_,(explain_finds (proposal guide) PresentationSearch.size _
      (fallback guide code) checked).1⟩

#print axioms discover_iff
end Discovery

variable (G : Presentation (stepArity (S := S))) (D : Port S → Ctx S → Prop)

/-- Root rules and frames have independent obligations. A frame need
not map to a frame, or even to a single inference. -/
theorem interpretation_iff :
    (∀ i, OpenProof H (f.inference ((withFrames G D).rule i))) ↔
      (∀ i, OpenProof H (f.inference (G.rule i))) ∧
        ∀ p Γ, D p Γ → PreservesPort H f p Γ := by
  constructor
  · intro all
    exact ⟨fun i => all (.inl i),
      fun p Γ h => (port_iff H f p Γ).mpr (all (.inr ⟨(p,Γ),h⟩))⟩
  · rintro ⟨roots,ports⟩ (i | ⟨⟨p,Γ⟩,h⟩)
    · exact roots i
    · exact (port_iff H f p Γ).mp (ports p Γ h)

variable {H f G D}

theorem PreservesPort.comp {p : Port S} {Γ : Ctx S} (first : PreservesPort H f p Γ)
    {K : Presentation b} (g : JudgmentMap a b)
    (second : ∀ i, OpenProof K (g.inference (H.rule i))) :
    PreservesPort K (f.comp g) p Γ := by
  rw [port_iff, ← f.inference_comp g]
  exact IndCompilation.carried g second ((port_iff H f p Γ).mp first)

def interpretation {B : Frame S} {E : Frame T}
    (root : ∀ i, OpenProof H (f.inference (G.rule i)))
    (ports : ∀ p Γ, D p Γ → PreservesPort H f p Γ)
    (σ : Assignment (f.frame B).arity E.arity) :
    ContextualPresentation.ofTheory (withFrames G D) B ⟶ ContextualPresentation.ofTheory H E :=
  ⟨f,(interpretation_iff H f G D).mpr ⟨root,ports⟩,σ⟩

/-- All the contractions in the declared context stack are realizable by
calls of the target program after specialization in the new frame. -/
theorem compiled {B : Frame S} {E : Frame T}
    (root : ∀ i, OpenProof H (f.inference (G.rule i)))
    (ports : ∀ p Γ, D p Γ → PreservesPort H f p Γ)
    (σ : Assignment (f.frame B).arity E.arity)
    {j : Claims S B} (step : FramedHolds G D j) :
    ContextualBaseChange.Answer H ((f.judgment j).instantiate σ) := by
  apply ContextualBaseChange.specialize H (B := f.frame B) (C := E) σ
  apply (ContextualBaseChange.answer_iff H _).mpr
  exact (IndCompilation.forgetHypotheses f
    ((interpretation_iff H f G D).mpr ⟨root,ports⟩)).holds
      ((withFrames_holds_iff G D j).mpr step)


namespace Controls

/-- Reclassifying the abstraction context as its ordinary unary
inference is sufficient. There is no need to change the operator. -/
theorem body_as_rule :
    PreservesPort (withFrames roots bodyAndLeft) (JudgmentMap.ident _) lamBody [] := by
  rw [port_iff,JudgmentMap.inference_ident]
  exact IndCompilation.at_site (withFrames roots bodyAndLeft)
    (.inr ⟨(lamBody,[]),Or.inl rfl⟩)

/-- The root c → d still fires, but it does not license a step through
a lambda in a theory that opens only the left port of application. -/
theorem no_body_proof :
    ¬ PreservesPort (withFrames roots leftOnly) (JudgmentMap.ident _) lamBody [] := by
  rw [port_iff,JudgmentMap.inference_ident]
  intro proof
  have rule := IndCompilation.DerivedRule.admissible (open_iff.mp proof)
  obtain ⟨σ,pre,post⟩ := (congruence_congruenceAt lamBody [] closed).complete
    (.cons cT .nil) cT dT
  have child := fires leftOnly [()] .here
  have parent := rule closed σ (fun j mem =>
    (withFrames_holds_iff roots leftOnly _).mpr (by rw [pre j mem]; exact child))
  rw [post] at parent
  exact binder_refused ((withFrames_holds_iff roots leftOnly _).mp parent)

#print axioms body_as_rule
#print axioms no_body_proof

end Controls

#print axioms port_iff
#print axioms certificate_iff
#print axioms interpretation_iff
#print axioms PreservesPort.comp
#print axioms compiled

end Mettapedia.GSLT.Compilation.Correctness.FrameDeclarations
