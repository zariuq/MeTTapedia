module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference

/-! Address and provenance laws shared by primitive inference and conservative
declarations. One sequent can have distinct issuance events. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open HOLNativeTermGraph

theorem view_published {cause : Type} (s : TheoremStore cause) (g : Graph)
    (p : Parts) (r : cause) (ps : List Id) (src : Origin) :
    view (publishOccurrence s g p r ps src) s.proofs.size =
      some ⟨canonicalSet p.hypotheses,p.conclusion,canonicalSet p.grants⟩ := by
  let row : SequentNode := ⟨canonicalSet p.hypotheses,p.conclusion⟩
  have found : (intern s.sequents row).1[(intern s.sequents row).2]? = some row := by
    simpa [intern] using internBy_key id s.sequents row
  dsimp only [row] at found
  simp [view,found]

theorem view_before_publish {cause : Type} {s : TheoremStore cause} {atId : Parts}
    (seen : view s i = some atId) (g : Graph) (p : Parts) (r : cause) (ps : List Id) (src : Origin) :
    view (publishOccurrence s g p r ps src) i = some atId := by
  obtain ⟨node,n,rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨statement,row,done⟩ := Option.bind_eq_some_iff.mp rest
  have early := (Array.getElem?_eq_some_iff.mp n).1
  let k : SequentNode := ⟨canonicalSet p.hypotheses,p.conclusion⟩
  have preserved := internBy_retains id s.sequents k row
  dsimp only [k] at preserved
  unfold view publishOccurrence
  rw [Array.getElem?_push_lt early,(Array.getElem?_eq_some_iff.mp n).2]
  simpa only [bind,Option.bind_some,intern,preserved] using done

theorem published_provenance {cause : Type} (s : TheoremStore cause) (g : Graph)
    (p : Parts) (r : cause) (ps : List Id) (src : Origin) :
    ((publishOccurrence s g p r ps src).proofs[s.proofs.size]?).map
      (fun row => (row.rule,row.parents,row.origin)) = some (r,ps,src) := by
  simp

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
