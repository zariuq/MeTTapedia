module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations

/-! Synchronizing live theorem handles with an evolving registered HOL theory.
A declaration changes the interpretation of fresh numeric symbol addresses.
Previously issued occurrences keep their theorems under that interpretation. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredStore
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight DefinitionAdapters
open HOLNativeTermGraph HOLNativeInference HOLNativePreservation HOLNativeDeclarations
open HOLNativeDeclarationSession (Cause)
open ProofExecution
open HOLNativeHistory (closedParts input_of_checked)

structure Rows (w : Symbols) (gs : Array Id) (store : TheoremStore Cause) (cache : Array Theorem) : Prop where
  size : store.proofs.size = cache.size
  row : ∀ i th, cache[i]? = some th → ∃ p, view store i = some p ∧ Input w store.graph gs p th

theorem Rows.witness {store : TheoremStore Cause} (rows : Rows w gs store cache) (seen : view store i = some p) :
    ∃ th, cache[i]? = some th ∧ Input w store.graph gs p th := by
  obtain ⟨_,node,_⟩ := Option.bind_eq_some_iff.mp seen
  have bound : i < cache.size := rows.size ▸ (Array.getElem?_eq_some_iff.mp node).1
  have atI := Array.getElem?_eq_getElem (xs := cache) bound
  obtain ⟨q,read,inp⟩ := rows.row _ _ atI
  cases Option.some.inj (read.symm.trans seen)
  exact ⟨_,atI,inp⟩

private theorem inputClosed (i : Input w g gs p th) : closedParts g gs p = true := by
  simp only [closedParts,Bool.and_eq_true,List.all_eq_true,Option.any_eq_true]
  refine ⟨⟨i.conclusionClosed,i.hypothesesClosed⟩,?_⟩
  intro k mem
  obtain ⟨_,_,j,slot,_⟩ := i.live.support k mem
  exact ⟨j,slot,i.grantsClosed k mem j slot⟩

theorem closedLater (e : Extends g h) (old : closedParts g gs p = true) : closedParts h gs p = true := by
  simp only [closedParts,Bool.and_eq_true,List.all_eq_true,Option.any_eq_true] at old ⊢
  obtain ⟨⟨c,hs⟩,grants⟩ := old
  refine ⟨⟨HOLNativeHistory.closed_later e c,fun j m => HOLNativeHistory.closed_later e (hs j m)⟩,?_⟩
  intro k m
  obtain ⟨j,slot,ok⟩ := grants k m
  exact ⟨j,slot,HOLNativeHistory.closed_later e ok⟩

def Transport (before after : Graph) (gs : Array Id) (old new : Symbols) :=
  ∀ (p : Parts) (th : Theorem), Input old before gs p th → Represents new after gs p th

/-- The receiving policy assigns each grant a fixed, closed proposition. -/
def Grants (policy : AxiomPolicy) (w : Symbols) (g : Graph) (gs : Array Id) :=
  ∀ (k j : Id), gs[k]? = some j → ∃ t, HasTerm w g j t ∧ closedB g j = true ∧ policy ⟨∅,t⟩

theorem Grants.permitted (p : Grants policy w g gs) (access : GrantAt w g gs k q) : policy q := by
  obtain ⟨empty,j,atJ,meaning⟩ := access
  obtain ⟨t,old,_,licensed⟩ := p k j atJ
  cases q with | mk hyp concl =>
    cases empty
    cases term_unique old meaning
    exact licensed

theorem Grants.move (p : Grants policy w before gs) (ext : Extends before after)
    (move : Transport before after gs w w') : Grants policy w' after gs := by
  intro k j rd
  obtain ⟨t,old,closed,licensed⟩ := p k j rd
  let th : Theorem := ⟨∅,by simp,⟨∅,t⟩⟩
  let row : Parts := ⟨[],j,[]⟩
  have one : Input w before gs row th :=
    ⟨⟨old,by simp [row,th],by simp [row,th]⟩,⟨by simp [row],by simp [row]⟩,closed,
      by simp [row],by simp [row]⟩
  exact ⟨t,(move row th one).conclusion,HOLNativeHistory.closed_later ext closed,licensed⟩

theorem Rows.move (rows : Rows w gs store cache) (e : Extends store.graph after) (c : Cache after)
    (dec : DecodesTypes w' after) (transport : Transport store.graph after gs w w') :
    Rows w' gs {store with graph := after} cache := by
  refine ⟨rows.size,?_⟩
  intro i th found
  obtain ⟨p,seen,inp⟩ := rows.row i th found
  exact ⟨p,seen,input_of_checked c.checked dec (transport p th inp) (closedLater e (inputClosed inp))⟩

theorem Rows.publish (rows : Rows w gs store cache) (c : Cache store.graph) (dec : DecodesTypes w store.graph)
    (p : Parts) (r : Cause) (ps : List Id) (origin : HOLNativeInference.Origin)
    (means : Represents w store.graph gs p th) (closed : closedParts store.graph gs p = true) :
    Rows w gs (publishOccurrence store store.graph p r ps origin) (cache.push th) := by
  refine ⟨by simp [rows.size],?_⟩
  intro i t found
  by_cases last : i = cache.size
  · subst i
    cases Option.some.inj (Array.getElem?_push_size.symm.trans found)
    let q : Parts := ⟨canonicalSet p.hypotheses,p.conclusion,canonicalSet p.grants⟩
    have qMeans : Represents w store.graph gs q th := ⟨means.conclusion,fun x => by simpa [q] using means.hypotheses x,
      fun x => by simpa [q] using means.support x⟩
    have ok : closedParts store.graph gs q = true := by
      simpa only [closedParts,q,Bool.and_eq_true,List.all_eq_true,canonicalSet_mem] using closed
    exact ⟨q,rows.size ▸ view_published store store.graph p r ps origin,input_of_checked c.checked dec qMeans ok⟩
  · have old : cache[i]? = some t := by simpa [Array.getElem?_push,last] using found
    obtain ⟨q,seen,inp⟩ := rows.row i t old
    exact ⟨q,view_before_publish seen ..,inp⟩

/-- All four facts are about the independently chosen receiving theory.
The cache stores only addresses at runtime. -/
structure Aligned (policy : AxiomPolicy) (s : HOLNativeDeclarationSession.Session gs) (source : Registered.State)
    (ops : Id → TypeOp) (consts : Id → Const) : Prop where
  decode : DecodesTypes (s.cache.symbols ops consts) s.store.graph
  sync : TableSync s.table source.context s.store.graph ops consts (s.cache.symbols ops consts).type
  license : GraphLicensed s.table.registry source.context.signature s.store.graph ops consts (s.cache.symbols ops consts).type
  rows : Rows (s.cache.symbols ops consts) gs s.store source.cache
  grants : Grants policy (s.cache.symbols ops consts) s.store.graph gs
  legal : Registered.Valid policy source

/-- Issuance and syntax construction can grow the graph inside one unchanged
theory. Previously assigned type addresses retain their interpretation. -/
theorem grow {s : HOLNativeDeclarationSession.Session gs} (aligned : Aligned policy s src ops cs)
    {h : Graph} (c : Cache h) (e : Extends s.store.graph h)
    (licensed : HOLNativeHosted.licensedSince s.table.registry s.store.graph.types.size s.store.graph.terms.size h = true) :
    Aligned policy (⟨s.table,{s.store with graph := h},c,s.frames⟩ : HOLNativeDeclarationSession.Session gs) src ops cs := by
  let old := s.cache.symbols ops cs
  let new := c.symbols ops cs
  have world : DecodesTypes new h := c.decodes ops cs aligned.sync.opInjective
    (e.ops ▸ aligned.decode.boolName) (e.ops ▸ aligned.decode.fnName) (e.ops ▸ aligned.decode.equality)
  have order := (checkTerms_spec s.cache.checked).2.1
  have same i (bound : i < s.store.graph.types.size) : new.type i = old.type i :=
    (type_agreement e order aligned.decode.model world.model i bound).symm
  have updated : TableSync s.table src.context h ops cs new.type :=
    { aligned.sync with
      schemesLive := fun i j found => lt_of_lt_of_le (aligned.sync.schemesLive i j found) e.types_size_le
      interprets := ⟨aligned.sync.interprets.arity,fun i j found =>
        (aligned.sync.interprets.schema i j found).trans (congrArg some (same j (aligned.sync.schemesLive i j found)).symm)⟩ }
  have here := aligned.license.extend e order ⟨_,s.cache.checked⟩ aligned.decode.model world.model
    updated.interprets (SignatureFormation.Signature.Includes.refl _) (by rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ ok => ok) licensed
  have move : Transport s.store.graph h gs old new := fun p th inp =>
    represents_transport (w := old) (w' := new) e ⟨_,s.cache.checked⟩ aligned.license (fun _ _ => rfl) (fun _ _ => rfl)
      aligned.decode world inp.conclusionClosed inp.hypothesesClosed inp.grantsClosed inp.live inp.represents
  exact ⟨world,updated,here,aligned.rows.move e c world move,aligned.grants.move e move,aligned.legal⟩

theorem build_registered {s next : HOLNativeDeclarationSession.Session gs}
    (aligned : Aligned policy s src ops cs) (success : s.build b = some (next,i)) :
    Aligned policy next src ops cs := by
  cases b <;> unfold HOLNativeDeclarationSession.Session.build at success <;>
    obtain ⟨built,_,tail⟩ := Option.bind_eq_some_iff.mp success <;>
    obtain ⟨_,lic,ret⟩ := Option.bind_eq_some_iff.mp tail <;>
    cases Option.some.inj ret <;> exact grow aligned built.cache built.grows (SummaryChecker.guard_true lic)

theorem define_registered {s next : HOLNativeDeclarationSession.Session gs} (policy : AxiomPolicy) [DecidablePred policy]
    (before : Aligned policy s src ops cs) (success : s.define name body origin = some next) :
    ∃ cmd after cs', Registered.apply policy src cmd = some after ∧ cmd.origin = origin ∧
      cmd.parents = [] ∧ Aligned policy next after ops cs' := by
  obtain ⟨r,ran,tail⟩ := Option.bind_eq_some_iff.mp success
  obtain ⟨_,cl,ret⟩ := Option.bind_eq_some_iff.mp tail
  have closed := SummaryChecker.guard_true cl
  cases Option.some.inj ret
  obtain ⟨ws,t,res,_,_,checked,_,rep,sync,dec,license,prior⟩ :=
    installConstant_sound (grants := gs) ran before.decode before.sync before.license policy src.cache
  let cmd : Registered.Command := .constant origin name t ws
  let after : Registered.State := ⟨res.context,src.cache.push res.output.definitionTheorem,
                                    src.receipts.push ⟨cmd,[res.output.definitionTheorem]⟩⟩
  have step : Registered.apply policy src cmd = some after := by
    simp [Registered.apply,cmd,after,checked]
  have moved p th (inp : Input _ _ _ p th) :=
    prior p th inp.conclusionClosed inp.hypothesesClosed inp.grantsClosed inp.live inp.represents
  have old := before.rows.move r.grows.grows r.cache dec moved
  refine ⟨cmd,after,_,step,rfl,rfl,⟨dec,sync,license,?_,before.grants.move r.grows.grows moved,Registered.apply_preserves_derivations policy before.legal step⟩⟩
  exact old.publish r.cache dec r.parts (.constant r.event) [] origin rep closed

theorem typedef_registered {s next : HOLNativeDeclarationSession.Session gs} (policy : AxiomPolicy) [DecidablePred policy]
    (before : Aligned policy s src ops cs) (success : s.defineType n a b ts pred wi origin = some next) :
    ∃ cmd after ops' cs', Registered.apply policy src cmd = some after ∧ cmd.origin = origin ∧
      cmd.parents = [wi] ∧ Aligned policy next after ops' cs' := by
  obtain ⟨p,seen,tail⟩ := Option.bind_eq_some_iff.mp success
  obtain ⟨r,ran,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,cl,ret⟩ := Option.bind_eq_some_iff.mp tail
  have closed := Bool.and_eq_true_iff.mp (SummaryChecker.guard_true cl)
  cases Option.some.inj ret
  obtain ⟨th,atTh,input⟩ := before.rows.witness seen
  have deriv := before.legal th (Array.mem_of_getElem? atTh)
  obtain ⟨ws,t,res,_,_,checked,_,_,left,right,sync,dec,license,prior⟩ :=
    installType_sound ran before.decode before.sync before.license policy src.cache atTh deriv
      input.represents input.live input.grantsClosed
  let req := TypeOperatorDefinitionRequest.mk n a b ts t th
  let cmd : Registered.Command := .typeDefinition origin req wi ws
  let l := res.output.abstractionRepresentationTheorem
  let rth := res.output.representationAbstractionTheorem
  let after : Registered.State := ⟨res.context,(src.cache.push l).push rth,src.receipts.push ⟨cmd,[l,rth]⟩⟩
  have step : Registered.apply policy src cmd = some after := by
    simp [Registered.apply,cmd,after,l,rth,req,checked]
    change src.cache ++ (#[l].push rth) = (src.cache.push l).push rth
    rw [Array.append_push,Array.append_singleton]
  have moved p th (inp : Input _ _ _ p th) :=
    prior p th inp.conclusionClosed inp.hypothesesClosed inp.grantsClosed inp.live inp.represents
  have old := before.rows.move r.grows.grows r.cache dec moved
  have first := old.publish r.cache dec r.absRepParts (.absRep r.event) [wi] origin left closed.1
  refine ⟨cmd,after,_,_,step,rfl,rfl,⟨dec,sync,license,?_,before.grants.move r.grows.grows moved,Registered.apply_preserves_derivations policy before.legal step⟩⟩
  exact first.publish r.cache dec r.repAbsParts (.repAbs r.event) [wi] origin right closed.2

#print axioms define_registered
#print axioms typedef_registered
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredStore
