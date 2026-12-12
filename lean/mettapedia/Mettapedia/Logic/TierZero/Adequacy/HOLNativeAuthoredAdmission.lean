module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessSource

/-! # Cold syntax admission follows from independent source formation -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph Compiler

theorem AuthoredImage.admitted (x : AuthoredImage v ms claim cert) :
    (admitSyntax x.linked.image.graph).isSome = true := x.author.admitted

/-- Independently accepted written source constructs and admits the full
initial physical graph, including named witnesses and all uncited receipts. -/
theorem compile_admitted {policy : AxiomPolicy} [DecidablePred policy] (domain : SourceDomain v ms claim cert ops)
    (source : (ProofSystem.checker policy).check claim cert = true) :
    ∃ (x : AuthoredImage v ms claim cert) (rows : Array Summary),
      Compiler.compile v ms claim cert = some x.linked.image ∧ admitSyntax x.linked.image.graph = some rows := by
  obtain ⟨x,run⟩ := compile_complete domain source
  obtain ⟨rows,accepted⟩ := Option.isSome_iff_exists.mp x.admitted
  exact ⟨x,rows,run,accepted⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
