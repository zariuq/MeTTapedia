module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredHistory
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationCompleteness

/-! Source-first declaration steps enter the public theorem store. Named
addresses identify the authored body or predicate. A type's existence theorem
is retrieved from the actual aligned cache. The receiving context and both
new theorem slots are determined by independent registered admission. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredStore
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight DefinitionAdapters
open HOLNativeDeclarations HOLNativeDeclarationCompleteness HOLNativeInference HOLNativeTermGraph ProofExecution
open HOLNativeDeclarationSession (Cause)

theorem constant_from_source {s : HOLNativeDeclarationSession.Session gs} (policy : AxiomPolicy)
    [DecidablePred policy] (before : Aligned policy s src ops cs) (core : CoreBuiltins s.table.registry s.store.graph)
    (source : admitConstantInTheory src.context ws name body = some result)
    (operand : NamedAt (s.cache.symbols ops cs).type cs s.store.graph bodyId body) (origin : HOLNativeInference.Origin) :
    ∃ next after cs' ws', s.define name bodyId origin = some next ∧
      Registered.apply policy src (.constant origin name body ws') = some after ∧
      after.context = result.context ∧ after.cache = src.cache.push result.output.definitionTheorem ∧
      CoreBuiltins next.table.registry next.store.graph ∧ Aligned policy next after ops cs' := by
  obtain ⟨r,ws',ran,builtins,_,checked,_,rep,sync,dec,license,prior⟩ :=
    installConstant_complete (grants := gs) source operand before.decode before.sync before.license core origin policy src.cache
  let next : HOLNativeDeclarationSession.Session gs :=
    ⟨r.declTable,publishOccurrence s.store r.graph r.parts (.constant r.event) [] origin,r.cache,s.frames⟩
  let cmd : Registered.Command := .constant origin name body ws'
  let after : Registered.State := ⟨result.context,src.cache.push result.output.definitionTheorem,
                                    src.receipts.push ⟨cmd,[result.output.definitionTheorem]⟩⟩
  have closed : HOLNativeHistory.closedParts r.graph gs r.parts = true := by
    have concl := closedB_of_canonical r.cache.checked rep.conclusion
    rw [r.parts_eq] at concl ⊢
    simpa [HOLNativeHistory.closedParts] using concl
  have issued : s.define name bodyId origin = some next := by
    simp [HOLNativeDeclarationSession.Session.define,ran,closed,guard,next]
  have step : Registered.apply policy src cmd = some after := by simp [Registered.apply,cmd,after,checked]
  have moved p th (inp : Input _ _ _ p th) :=
    prior p th inp.conclusionClosed inp.hypothesesClosed inp.grantsClosed inp.live inp.represents
  have old := before.rows.move r.grows.grows r.cache dec moved
  exact ⟨next,after,_,ws',issued,step,rfl,rfl,builtins,dec,sync,license,
    old.publish r.cache dec r.parts (.constant r.event) [] origin rep closed,
    before.grants.move r.grows.grows moved,Registered.apply_preserves_derivations policy before.legal step⟩

theorem typedef_from_source {s : HOLNativeDeclarationSession.Session gs} (policy : AxiomPolicy)
    [DecidablePred policy] (before : Aligned policy s src ops cs) (core : CoreBuiltins s.table.registry s.store.graph)
    (source : admitSourceTypeInTheory src.context ws req = some result)
    (parameters : ∀ v ∈ req.typeVariables, v.namespaceComponents = [])
    (pred : NamedAt (s.cache.symbols ops cs).type cs s.store.graph predicate req.predicateSource)
    (witness : src.cache[wi]? = some req.existence) (origin : HOLNativeInference.Origin) :
    ∃ next after ops' cs' ws',
      s.defineType req.typeName req.abstractionName req.representationName req.typeVariables predicate wi origin = some next ∧
      Registered.apply policy src (.typeDefinition origin req wi ws') = some after ∧
      after.context = result.context ∧ after.cache =
        (src.cache.push result.output.abstractionRepresentationTheorem).push result.output.representationAbstractionTheorem ∧
      CoreBuiltins next.table.registry next.store.graph ∧ Aligned policy next after ops' cs' := by
  obtain ⟨p,seen,inp⟩ := before.rows.row wi req.existence witness
  obtain ⟨r,ws',ran,builtins,_,checked,_,_,left,right,sync,dec,license,prior⟩ :=
    installType_complete source parameters pred inp.represents inp.live inp.grantsClosed before.decode before.sync before.license
      core origin policy src.cache witness (before.legal _ (Array.mem_of_getElem? witness))
  let fst := publishOccurrence s.store r.graph r.absRepParts (.absRep r.event) [wi] origin
  let next : HOLNativeDeclarationSession.Session gs :=
    ⟨r.declTable,publishOccurrence fst r.graph r.repAbsParts (.repAbs r.event) [wi] origin,r.cache,s.frames⟩
  let l := result.output.abstractionRepresentationTheorem
  let b := result.output.representationAbstractionTheorem
  let cmd : Registered.Command := .typeDefinition origin req wi ws'
  let after : Registered.State := ⟨result.context,(src.cache.push l).push b,src.receipts.push ⟨cmd,[l,b]⟩⟩
  have grantsOK : p.grants.all (fun k => (gs[k]?).any (closedB r.graph)) = true := by
    apply List.all_eq_true.mpr
    intro k mem
    obtain ⟨_,_,j,slot,_⟩ := inp.live.support k mem
    exact (Option.any_eq_true ..).mpr ⟨j,slot,HOLNativeHistory.closed_later r.grows.grows (inp.grantsClosed k mem j slot)⟩
  have leftClosed : HOLNativeHistory.closedParts r.graph gs r.absRepParts = true := by
    have ok := closedB_of_canonical r.cache.checked left.conclusion
    rw [r.absRep_eq] at ok ⊢
    simp [HOLNativeHistory.closedParts,ok,grantsOK]
  have rightClosed : HOLNativeHistory.closedParts r.graph gs r.repAbsParts = true := by
    have ok := closedB_of_canonical r.cache.checked right.conclusion
    rw [r.repAbs_eq] at ok ⊢
    simp [HOLNativeHistory.closedParts,ok,grantsOK]
  have issued : s.defineType req.typeName req.abstractionName req.representationName req.typeVariables predicate wi origin =
      some next := by simp [HOLNativeDeclarationSession.Session.defineType,seen,ran,leftClosed,rightClosed,guard,next,fst]
  have step : Registered.apply policy src cmd = some after := by
    simp [Registered.apply,cmd,after,l,b,checked]
    change src.cache ++ (#[l].push b) = (src.cache.push l).push b
    rw [Array.append_push,Array.append_singleton]
  have moved p th (input : Input _ _ _ p th) :=
    prior p th input.conclusionClosed input.hypothesesClosed input.grantsClosed input.live input.represents
  have old := before.rows.move r.grows.grows r.cache dec moved
  have first := old.publish r.cache dec r.absRepParts (.absRep r.event) [wi] origin left leftClosed
  exact ⟨next,after,_,_,ws',issued,step,rfl,rfl,builtins,dec,sync,license,
    first.publish r.cache dec r.repAbsParts (.repAbs r.event) [wi] origin right rightClosed,
    before.grants.move r.grows.grows moved,Registered.apply_preserves_derivations policy before.legal step⟩

#print axioms constant_from_source
#print axioms typedef_from_source
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredStore
