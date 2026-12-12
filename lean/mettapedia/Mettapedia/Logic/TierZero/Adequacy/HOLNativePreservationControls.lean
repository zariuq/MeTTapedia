module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceCrosscheck
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphControls

/-! Regression controls for warm validation on physical HOL inference histories. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation.Controls
open HOLNativeTermGraph HOLNativeInference

/-- Two genuine intern operations propose bad data. Previous rows remain
usable; the failed extension produces no certificate for either proposal. -/
def proposals : Option (Bool × Bool × Bool) := do
  let (g,ty) := boolTy {}
  let c ← start g
  let malformed : TermNode := ⟨.bound 0 ty,ty,0⟩
  let bad := putNode g malformed
  let forward := TyKey.op g.ops.fnOp [g.types.size,ty]
  let badType := putType g forward
  let valid : TermNode := ⟨.bound 0 ty,ty,1⟩
  let ok := putNode g valid
  return ((closedB bad.1 bad.2) && (c.extend bad.1 (.termRow .refl malformed)).isNone,
    ((c.buildType forward).isNone && (start badType.1).isNone),(c.extend ok.1 (.termRow .refl valid)).isSome)

theorem bad_metadata_and_forward_type_refused :
    proposals = some (true,true,true) := by decide +kernel

/-- All ten rule kinds run through a single retained array. A cold validation
at the end observes exactly the same summary entries. -/
def fixtureAgreement : Option (Nat × Nat × Nat × Bool) := do
  let f ← Crosscheck.fixture
  let s ← Resident.start f.initial.graph
  let out ← s.run f.allowed f.code
  let direct ← runDAG f.allowed f.initial f.code
  let cold ← checkTerms direct.graph
  return (f.code.length,s.cache.rows.size,out.cache.rows.size,
    out.store.proofs == direct.proofs && out.store.sequents == direct.sequents &&
    out.store.graph.terms == direct.graph.terms && out.cache.rows == cold)

def interleaved : Option Bool := do
  let g : Graph := {}
  let c ← start g
  let type ← c.buildType (.op g.ops.boolOp [])
  let x ← type.cache.buildNamed (.var (.global "x") type.id)
  let lam ← x.cache.buildNamed (.abs (.global "x") type.id x.id)
  let redex ← lam.cache.buildNamed (.app lam.id x.id)
  let issued ← issue redex.cache #[] (.beta redex.id) []
  let same ← issue issued.cache #[] (.beta redex.id) []
  let cold ← checkTerms same.graph
  return same.parts.conclusion == issued.parts.conclusion && same.graph.terms.size == issued.graph.terms.size &&
    same.cache.rows == cold && (redex.cache.buildNamed (.app x.id x.id)).isNone

theorem interleaved_checked_builds_beta_and_reuse : interleaved = some true := by decide +kernel

/-- The measured counts use the same subtraction that supplies the summary
validator's fuel. Repeating REFL on the same input needs zero further checks. -/
def diamond (depth : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let (g,_,root) ← HOLNativeTermGraph.Controls.diamondGraph depth
  let cache ← start g
  let first ← issue cache #[] (.refl root) []
  let second ← issue first.cache #[] (.refl root) []
  guard (first.parts.conclusion = second.parts.conclusion)
  let sums ← checkTerms second.graph
  guard (sums = second.cache.rows)
  return (g.terms.size,first.graph.terms.size-g.terms.size,
    second.graph.terms.size-first.graph.terms.size,second.graph.terms.size)

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation.Controls
