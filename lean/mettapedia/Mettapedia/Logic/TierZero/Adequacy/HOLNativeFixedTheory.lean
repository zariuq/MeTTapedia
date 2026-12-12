module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSource

/-! The public manifest-directed LCF receiver, from source-side premises.
Compilation, graph admission and licensing of every fresh row appear in the
proof. A user of the theorem supplies only facts about the source domain. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeFixedTheory
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeInference HOLNativeCompleteness Compiler HOLNativeManifestSignature

theorem fixed_theory_triangle {m : Manifest} (agreement : Agreement sig m)
    (formed : SourceOccurrences sig m claim cert)
    (domain : SourceDomain m.vocabulary m.grants claim cert ops)
    {policy : AxiomPolicy} [DecidablePred policy] (accepted : (ProofSystem.checker policy).check claim cert = true)
    (operators : m.vocabulary.operators.toList.Pairwise fun a b => a.same b = false)
    (constants : m.vocabulary.constants.toList.Pairwise fun a b => a.same b = false)
    (schemas : SourceTypes m.vocabulary ops (m.constants.toList.map Prod.snd)) :
    ∃ world img out p, m.prepare claim cert = some (world,img) ∧
      (∀ route, fixedReplay route m claim cert = some out) ∧ view out img.root = some p ∧
      Exact m.vocabulary out.graph m.grants p claim ∧ identityOf out = img.events.map Event.code := by
  obtain ⟨w,img,prepared,routes⟩ :=
    HOLNativeManifestReplay.three_receivers domain accepted operators constants schemas
  obtain ⟨out,p,run,root,meaning,log⟩ := routes
    (prepared_licensed agreement formed domain accepted operators constants schemas prepared)
  exact ⟨w,img,out,p,prepared,run,root,meaning,log⟩

#print axioms fixed_theory_triangle
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeFixedTheory
