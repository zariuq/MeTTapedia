module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestOrigins
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestReplay
-- `guarded` unfolds StateT.failure (a refused build step is `none`); its body is not exposed upstream
import all Init.Control.State

/-! # A source-authorized HOL certificate licenses its real prepared receiver

Formation refers exclusively to source types, constants, requests, signed
theorems, and declared schema lists. All physical-row origins and native
matching witnesses are recovered along the ordinary compiler execution.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.OSLF.Binding.WireCodec.Binary HOLNativeTermGraph HOLNativeCompleteness
open HOLNativeInference Compiler SignatureFormation

def ClaimAnnotations (sig : Signature) (t : Theorem) : Prop :=
  AnnotationsFormed sig t.sequent.concl.term ∧ ∀ h ∈ t.sequent.hyp, AnnotationsFormed sig h.term

def RequestAnnotations (sig : Signature) : RuleRequest → Prop
  | .axiom _ => True
  | .inference req =>
    match req with
    | .refl t | .assume t => AnnotationsFormed sig t.term
    | .abs b _ => TypeFormed sig b.ty
    | .beta t => NamedAnnotations sig t.source
    | .inst es _ => ∀ e ∈ es, AnnotationsFormed sig e.1.canonical.term ∧
        ∀ k, e.2.check = some k → AnnotationsFormed sig k.term
    | .instType es _ => ∀ e ∈ es, TypeFormed sig e.1 ∧ TypeFormed sig e.2
    | .trans .. | .mkComb .. | .eqMp .. | .deductAntisym .. => True

structure SourceOccurrences (sig : Signature) (m : Manifest) (claim : Theorem) (cert : ProofSystem.Certificate) : Prop where
  grants : ∀ q ∈ m.grants.toList, AnnotationsFormed sig q.concl.term
  claim : ClaimAnnotations sig claim
  journal : ∀ r ∈ cert.1, RequestAnnotations sig r.witness ∧ ClaimAnnotations sig r.conclusion
  schemas : ∀ t ∈ m.constants.toList.map Prod.snd, TypeFormed sig t

private def Preserves (sig : Signature) (m : Manifest) (action : Build α) :=
  ∀ {g h x}, Origins sig m g → action.run g = some (x,h) → Origins sig m h

private theorem fixed (x : α) : Preserves sig m (pure x) := by
  intro g h i bank ran; cases Option.some.inj ran; exact bank

private theorem fetched (x : Option α) : Preserves sig m (fetch x) := by
  intro g h i bank ran
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ran
  cases eq; exact bank

private theorem returns (aa : Preserves sig m action) (bb : ∀ x, Preserves sig m (k x)) :
    Preserves sig m (action >>= k) := by
  intro g h x bank ran
  obtain ⟨⟨a,mid⟩,one,two⟩ := Option.bind_eq_some_iff.mp ran
  exact bb a (aa bank one) two

private theorem guarded (test : Prop) [Decidable test] : Preserves sig m (guard test : Build Unit) := by
  intro g h i bank run
  by_cases ok : test
  · have eq : ((),g) = (i,h) := by simpa [guard,ok,StateT.run,pure,StateT.pure] using run
    cases eq; exact bank
  · simp [guard,ok,StateT.run,failure,StateT.failure] at run

private theorem current : Preserves sig m (get : Build Graph) := by
  intro g h i bank run; cases Option.some.inj run; exact bank

private theorem list (xs : List α) (one : ∀ x ∈ xs, Preserves sig m (action x)) :
    Preserves sig m (xs.mapM action) := by
  induction xs with
  | nil => exact fixed []
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact returns (one _ List.mem_cons_self) (fun _ =>
      returns (ih (fun t m => one t (List.mem_cons_of_mem _ m))) (fun _ => fixed _))

private theorem grant {m : Manifest} (sync : Agreement sig m) (formed : AnnotationsFormed sig q.concl.term) :
    Preserves sig m (emitGrant m.vocabulary q) := by
  unfold emitGrant
  refine returns (guarded _) (fun _ => returns (emit_term sync formed) (fun i => ?_))
  exact returns current (fun _ => returns (guarded _) (fun _ => fixed i))

private theorem type_entry {m : Manifest} (sync : Agreement sig m) {e : Ty × Ty}
    (formed : TypeFormed sig e.1 ∧ TypeFormed sig e.2) : Preserves sig m (typeEntry m.vocabulary e) :=
  returns (fun b r => (emit_type sync _ formed.1 _ _ _ b r).1) (fun _ =>
    returns (fun b r => (emit_type sync _ formed.2 _ _ _ b r).1) (fun _ => fixed _))

private theorem term_entry {m : Manifest} (sync : Agreement sig m) {e : SourceSubstitution.TermMaplet}
    (formed : AnnotationsFormed sig e.1.canonical.term ∧ ∀ k, e.2.check = some k → AnnotationsFormed sig k.term) :
    Preserves sig m (termEntry m.vocabulary e) := by
  intro g h pair bank run
  obtain ⟨⟨value,mid⟩,head,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨key,before⟩,found,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨checked,read,eq⟩ := Option.map_eq_some_iff.mp found; cases eq
  obtain ⟨⟨r,out⟩,endp,ret⟩ := Option.bind_eq_some_iff.mp tail; cases Option.some.inj ret
  exact emit_term sync (formed.2 _ read) (emit_term sync formed.1 bank head) endp

private theorem request {m : Manifest} (sync : Agreement sig m) (formed : RequestAnnotations sig req) :
    Preserves sig m (primitive m.vocabulary m.grants req) := by
  cases req with
  | «axiom» => exact returns (fetched _) (fun _ => fixed _)
  | inference r =>
    cases r with
    | refl | assume => exact returns (emit_term sync formed) (fun _ => fixed _)
    | beta => exact returns (emit_named sync formed) (fun _ => fixed _)
    | abs => exact returns (fun b r => (emit_type sync _ formed _ _ _ b r).1) (fun _ => fixed _)
    | trans | eqMp | mkComb | deductAntisym => exact fixed _
    | inst es _ => exact returns (list es (fun x mem => term_entry sync (formed x mem))) (fun _ => fixed _)
    | instType es _ => exact returns (list es (fun x mem => type_entry sync (formed x mem))) (fun _ => fixed _)

private theorem observe_source {m : Manifest} (sync : Agreement sig m) (formed : ClaimAnnotations sig t) :
    Preserves sig m (observe m.vocabulary m.grants t) := by
  unfold observe
  apply returns (emit_term sync formed.1)
  intro _
  apply returns (list _ (fun x mem => emit_term sync (formed.2 x (by simpa using mem))))
  intro _
  exact returns (list _ (fun _ _ => fetched _)) (fun _ => fixed _)

private theorem program {m : Manifest} (sync : Agreement sig m) (rs : List ProofExecution.Receipt)
    (formed : ∀ r ∈ rs, RequestAnnotations sig r.witness ∧ ClaimAnnotations sig r.conclusion) (before : Array Theorem) :
    Preserves sig m (events m.vocabulary m.grants before rs) := by
  induction rs generalizing before with
  | nil => exact fixed _
  | cons r rs ih =>
    unfold events
    apply returns (fetched _)
    intro _
    apply returns (guarded _)
    intro _
    apply returns (request sync (formed _ List.mem_cons_self).1)
    intro _
    apply returns (observe_source sync (formed _ List.mem_cons_self).2)
    intro _
    exact returns (ih (fun s mem => formed _ (List.mem_cons_of_mem _ mem)) _) (fun _ => fixed _)

theorem compile_origins {m : Manifest} (sync : Agreement sig m) (formed : SourceOccurrences sig m claim cert)
    (built : Compiler.compile m.vocabulary m.grants claim cert = some img) : Origins sig m img.graph := by
  unfold Compiler.compile at built
  obtain ⟨ops,roles,r⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
  let body : Build (Array Id × List Event × Parts) := do
    let gs ← m.grants.toList.mapM (emitGrant m.vocabulary)
    let es ← events m.vocabulary m.grants #[] cert.1
    let q ← observe m.vocabulary m.grants claim
    return (gs.toArray,es,q)
  have posts : Preserves sig m body := returns (list _ (fun g mem => grant sync (formed.grants g mem))) (fun _ =>
    returns (program sync _ formed.journal _) (fun _ => returns (observe_source sync formed.claim) (fun _ => fixed _)))
  obtain ⟨⟨⟨gs,es,q⟩,g⟩,run,last⟩ := Option.bind_eq_some_iff.mp r
  cases Option.some.inj last
  have found := Roles.of_vocabulary roles
  exact posts (Origins.empty sig m ops (arity sync found.fn sync.function)) run

/-- The receiving registry and its complete type-schema table are recovered
from the actual manifest compiler. Inputs to the theorem contain no target
typed row, graph admission or compiled matcher test. -/
theorem prepared_licensed {m : Manifest} (sync : Agreement sig m) (formed : SourceOccurrences sig m claim cert)
    (domain : SourceDomain m.vocabulary m.grants claim cert ops)
    {policy : AxiomPolicy} [DecidablePred policy] (accepted : (ProofSystem.checker policy).check claim cert = true)
    (opNames : m.vocabulary.operators.toList.Pairwise fun a b => a.same b = false)
    (constNames : m.vocabulary.constants.toList.Pairwise fun a b => a.same b = false)
    (schemas : SourceTypes m.vocabulary ops (m.constants.toList.map Prod.snd))
    (prepared : m.prepare claim cert = some (w,img)) :
    HOLNativeHosted.licensedGraph w.registry w.initial = true := by
  obtain ⟨reg,x,prep⟩ := HOLNativeManifestReplay.prepared domain accepted opNames constNames schemas
  cases Option.some.inj (prep.symm.trans prepared)
  unfold Manifest.prepare at prep
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp prep
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨old,built,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨ids,g⟩,schemaBuild,last⟩ := Option.bind_eq_some_iff.mp rest
  have reconstructed : (⟨⟨m.operators.map Prod.snd,ids.toArray⟩,g,old.grants⟩,
      ({old with graph := g} : Image)) =
    ((⟨reg,x.linked.image.graph,x.linked.image.grants⟩ : HOLNativeHosted.World),x.linked.image) := Option.some.inj last
  have wEq := Prod.mk.inj reconstructed
  have graphEq := congrArg HOLNativeHosted.World.initial wEq.1
  have regEq := congrArg HOLNativeHosted.World.registry wEq.1
  have initialOrigins := compile_origins sync formed built
  obtain ⟨origin,align⟩ := emit_types sync _ formed.schemas old.graph g ids initialOrigins schemaBuild
  rw [←graphEq,←regEq]
  exact licensed sync opNames (graphEq.symm ▸ x.author) origin align

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature
