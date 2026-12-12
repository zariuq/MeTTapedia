module

public import Batteries.Tactic.OpenPrivate
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredStore
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredPrimitive
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceRefinement

/-! Whole histories with interleaved primitive calls and conservative
declarations. Source executions and interpretations erase from the live store. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredStore
open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight DefinitionAdapters
open HOLNativeTermGraph HOLNativeInference HOLNativePreservation HOLNativeDeclarations ProofExecution
open HOLNativeRegisteredPrimitive (Bank registered_issued matchingWitnesses)
open HOLNativeDeclarationSession (Cause)
open private boolean_closed from Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceRefinement

theorem start_registered (policy : AxiomPolicy) (dt : DeclTable) (g : Graph) (gs : Array Id)
    (ctx : TheoryContext) (ops : Id → TypeOp) (cs : Id → Const)
    (startup : admitSyntax g = some summaries)
    (licensed : HOLNativeHosted.licensedGraph dt.registry g = true)
    (boolean : ops g.ops.boolOp = TypeOp.bool) (fn : ops g.ops.fnOp = TypeOp.function)
    (eq : cs g.ops.eqConst = Const.equality) (sealedRows : gs.all (isBoolean g) = true)
    (sync : TableSync dt ctx g ops cs ((Cache.admitted startup).symbols ops cs).type)
    (permits : ∀ i q, GrantAt ((Cache.admitted startup).symbols ops cs) g gs i q → policy q) :
    ∃ s, HOLNativeDeclarationSession.start dt g gs = some s ∧ Aligned policy s (Registered.empty ctx) ops cs := by
  let c := Cache.admitted startup
  let s : HOLNativeDeclarationSession.Session gs := ⟨dt,⟨g,#[],#[]⟩,c,[]⟩
  have world := c.decodes ops cs sync.opInjective boolean fn eq
  have st : HOLNativePreservation.start g = some c := by
    unfold HOLNativePreservation.start; split
    · rename_i no; rw [startup] at no; contradiction
    · rename_i yes; cases Option.some.inj (yes.symm.trans startup); rfl
  have ok : HOLNativeDeclarationSession.start dt g gs = some s := by
    simp [HOLNativeDeclarationSession.start,st,sync.aligned,licensed,sealedRows,s,guard]
  refine ⟨s,ok,world,sync,GraphLicensed.of_licensedSince sync.interprets world.model
    (Bool.and_eq_true_iff.mp licensed).2,⟨rfl,by simp [Registered.empty]⟩,?_,Registered.empty_valid policy ctx⟩
  intro k j rd
  have cl := boolean_closed (List.all_eq_true.mp (by simpa using sealedRows : gs.toList.all (isBoolean g) = true)
    j (by simpa using Array.mem_of_getElem? rd))
  obtain ⟨t,operand,_⟩ := checked_operand c.checked world j cl
  exact ⟨t,operand.term,cl,permits k ⟨∅,t⟩ ⟨rfl,j,rd,operand.term⟩⟩

private theorem parent_inputs (rows : Rows w gs store cache) (ids : List Id)
    (looked : ids.mapM (view store) = some parts) :
    ∃ logical, DerivationGraph.lookupPremises cache ids = some logical ∧
      List.Forall₂ (Input w store.graph gs) parts logical := by
  induction ids generalizing parts with
  | nil => cases Option.some.inj looked; exact ⟨[],rfl,.nil⟩
  | cons i rest ih =>
    obtain ⟨p,seen,ps,more,rfl⟩ := (by simpa [List.mapM_cons,Option.bind_eq_some_iff] using looked)
    obtain ⟨th,hit,inp⟩ := rows.witness seen
    obtain ⟨ts,tail,good⟩ := ih more
    exact ⟨th::ts,by simp [DerivationGraph.lookupPremises,hit,tail],.cons inp good⟩

theorem dag_registered {s next : HOLNativeDeclarationSession.Session gs} (policy : AxiomPolicy) [DecidablePred policy]
    (before : Aligned policy s src ops cs) (ran : s.dag i = some next) :
    ∃ cmd after, Registered.apply policy src cmd = some after ∧ cmd.origin = i.origin ∧
      cmd.parents = i.parents ∧ Aligned policy next after ops cs := by
  obtain ⟨ps,look,tail⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨native,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,license,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,closed,ret⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj ret
  let old := s.cache.symbols ops cs
  let new := native.cache.symbols ops cs
  have move := grow before native.cache native.evolution.grows (SummaryChecker.guard_true license)
  have oldWorld : DecodesTypes new s.store.graph := move.decode.earlier native.evolution.grows
  have oldSync : TableSync s.table src.context s.store.graph ops cs new.type :=
    { move.sync with schemesLive := before.sync.schemesLive }
  have oldLicense : GraphLicensed s.table.registry src.context.signature s.store.graph ops cs new.type :=
    ⟨fun i k rd => move.license.types i k (native.evolution.grows.types rd),
     fun i r x t rd key => move.license.consts i r x t (native.evolution.grows.terms rd) key⟩
  have transfer : Transport s.store.graph s.store.graph gs old new := fun p th inp =>
    represents_transport (w := old) (w' := new) (.refl _) ⟨_,s.cache.checked⟩ before.license
      (fun _ _ => rfl) (fun _ _ => rfl) before.decode oldWorld inp.conclusionClosed inp.hypothesesClosed
      inp.grantsClosed inp.live inp.represents
  have oldRows := before.rows.move (.refl _) s.cache oldWorld transfer
  obtain ⟨ts,lookup,inputs⟩ := parent_inputs oldRows i.parents look
  have inputBank : Bank s.table src.context new s.store.graph := ⟨oldSync,oldLicense,oldWorld.model,_,s.cache.checked⟩
  have outBank : Bank s.table src.context new native.graph := ⟨move.sync,move.license,move.decode.model,_,native.cache.checked⟩
  have stages := native.stagesFor new move.decode before.sync.opInjective before.sync.constInjective
  obtain ⟨req,th,_,_,rep,_,_,checked⟩ :=
    registered_issued policy inputBank outBank stages (fun _ _ q => (before.grants.move (.refl _) transfer).permitted q)
      inputs native.native src.cache i.parents i.origin lookup before.legal
  let receipt : Receipt := ⟨th,req,i.parents,i.origin⟩
  let cmd : Registered.Command := .proof receipt (matchingWitnesses src.context.signature)
  let after : Registered.State := ⟨src.context,src.cache.push th,src.receipts.push ⟨cmd,[th]⟩⟩
  have step : Registered.apply policy src cmd = some after := by simp [Registered.apply,cmd,after,receipt,checked]
  exact ⟨cmd,after,step,rfl,rfl,move.decode,move.sync,move.license,
    move.rows.publish native.cache move.decode native.parts (.inference i.rule) i.parents i.origin
      rep (SummaryChecker.guard_true closed),move.grants,Registered.apply_preserves_derivations policy before.legal step⟩

inductive Call where
  | build (syntaxRow : HOLNativeHosted.Build)
  | dag (i : Instruction)
  | flat (keys : Array Primitive) (i : FlatOp)
  | frame (f : HOLNativeInference.Command)
  | constant (name : Name) (body : Id) (origin : HOLNativeInference.Origin)
  | typeDefinition (name absName repName : Name) (params : List Name)
      (predicate witness : Id) (origin : HOLNativeInference.Origin)

def call (s : HOLNativeDeclarationSession.Session gs) : Call → Option (HOLNativeDeclarationSession.Session gs)
  | .build b => (s.build b).map Prod.fst
  | .dag i => s.dag i
  | .flat keys i => s.flat keys i
  | .frame f => s.frame f
  | .constant n b o => s.define n b o
  | .typeDefinition n a b ts pred wi o => s.defineType n a b ts pred wi o

abbrev SourceStep (p : AxiomPolicy) [DecidablePred p] (x y : Registered.State) :=
  ∃ command, Registered.apply p x command = some y

private theorem frames_only {s : HOLNativeDeclarationSession.Session gs} (before : Aligned policy s src ops cs) (fs : List Frame) :
    Aligned (gs := gs) policy {s with frames := fs} src ops cs :=
  ⟨before.decode,before.sync,before.license,before.rows,before.grants,before.legal⟩

theorem advance {s out : HOLNativeDeclarationSession.Session gs} {policy : AxiomPolicy} [DecidablePred policy]
    (before : Aligned policy s src ops cs) (c : Call) (ok : call s c = some out) :
    ∃ after ops' cs', Relation.ReflTransGen (SourceStep policy) src after ∧ Aligned policy out after ops' cs' := by
  cases c with
  | build b =>
    obtain ⟨⟨t,i⟩,built,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨src,ops,cs,.refl,build_registered before built⟩
  | dag i =>
    obtain ⟨cmd,t,step,_,_,rel⟩ := dag_registered policy before ok
    exact ⟨t,ops,cs,.single ⟨cmd,step⟩,rel⟩
  | flat keys i =>
    obtain ⟨op,_,done⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cmd,t,step,_,_,rel⟩ := dag_registered policy before done
    exact ⟨t,ops,cs,.single ⟨cmd,step⟩,rel⟩
  | constant n b o =>
    obtain ⟨cmd,t,cs',step,_,_,rel⟩ := define_registered policy before ok
    exact ⟨t,ops,cs',.single ⟨cmd,step⟩,rel⟩
  | typeDefinition n a b ts p wi o =>
    obtain ⟨cmd,t,ops',cs',step,_,_,rel⟩ := typedef_registered policy before ok
    exact ⟨t,ops',cs',.single ⟨cmd,step⟩,rel⟩
  | frame f =>
    cases f with
    | enter op o => cases Option.some.inj ok; exact ⟨src,ops,cs,.refl,frames_only before _⟩
    | cite id =>
      simp only [call,HOLNativeDeclarationSession.Session.frame] at ok
      split at ok <;> try contradiction
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj done
      exact ⟨src,ops,cs,.refl,frames_only before _⟩
    | ret =>
      simp only [call,HOLNativeDeclarationSession.Session.frame] at ok
      split at ok <;> try contradiction
      obtain ⟨issued,issue,done⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj done
      obtain ⟨cmd,t,step,_,_,rel⟩ := dag_registered policy before issue
      exact ⟨t,ops,cs,.single ⟨cmd,step⟩,frames_only rel _⟩

theorem run_registered {s out : HOLNativeDeclarationSession.Session gs} (policy : AxiomPolicy) [DecidablePred policy]
    (before : Aligned policy s src ops cs) (program : List Call) (accepted : program.foldlM call s = some out) :
    ∃ after ops' cs', Relation.ReflTransGen (SourceStep policy) src after ∧ Aligned policy out after ops' cs' := by
  induction program generalizing s src ops cs with
  | nil => cases Option.some.inj accepted; exact ⟨src,ops,cs,.refl,before⟩
  | cons c rest ih =>
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨t,ops',cs',step,rel⟩ := advance before c head
    obtain ⟨after,p,q,path,fin⟩ := ih rel tail
    exact ⟨after,p,q,step.trans path,fin⟩

theorem observed_handle {s out : HOLNativeDeclarationSession.Session gs} (policy : AxiomPolicy)
    [DecidablePred policy] (before : Aligned policy s src ops cs) (program : List Call)
    (accepted : program.foldlM call s = some out) (read : view out.store i = some p) :
    ∃ after ops' cs' th, Relation.ReflTransGen (SourceStep policy) src after ∧
      after.cache[i]? = some th ∧ Represents (out.cache.symbols ops' cs') out.store.graph gs p th ∧
      TheoryDerives policy after.context th := by
  obtain ⟨after,p',q',steps,rel⟩ := run_registered policy before program accepted
  obtain ⟨th,atI,input⟩ := rel.rows.witness read
  exact ⟨after,p',q',th,steps,atI,input.represents,rel.legal th (Array.mem_of_getElem? atI)⟩

private theorem replay_snoc (p : AxiomPolicy) [DecidablePred p] {x y z : Registered.State}
    {cmds : List Registered.Command} (run : Registered.replayFrom p x cmds = some y)
    (last : Registered.apply p y cmd = some z) : Registered.replayFrom p x (cmds ++ [cmd]) = some z := by
  induction cmds generalizing x with
  | nil => cases Option.some.inj run; simp [Registered.replayFrom,last]
  | cons c cs ih =>
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp run
    simpa [Registered.replayFrom,head] using ih tail

/-- A completed public computation in an evolving theory has a replayable
source journal. The journal includes both declarations and primitive calls. -/
theorem source_journal {s out : HOLNativeDeclarationSession.Session gs} (policy : AxiomPolicy) [DecidablePred policy]
    (before : Aligned policy s src ops cs) (program : List Call) (accepted : program.foldlM call s = some out) :
    ∃ after ops' cs' cmds, Aligned policy out after ops' cs' ∧ Registered.replayFrom policy src cmds = some after ∧
      after.receipts.toList.map Registered.CommandReceipt.command =
        src.receipts.toList.map Registered.CommandReceipt.command ++ cmds := by
  obtain ⟨after,p,q,path,fin⟩ := run_registered policy before program accepted
  suffices journal : ∃ cmds, Registered.replayFrom policy src cmds = some after ∧
      after.receipts.toList.map Registered.CommandReceipt.command =
      src.receipts.toList.map Registered.CommandReceipt.command ++ cmds by
    obtain ⟨cmds,ran,log⟩ := journal
    exact ⟨after,p,q,cmds,fin,ran,log⟩
  clear fin
  induction path with
  | refl => exact ⟨[],rfl,by simp⟩
  | tail _ step ih =>
    obtain ⟨cmd,done⟩ := step
    obtain ⟨xs,ran,log⟩ := ih
    obtain ⟨_,_,_,_,events⟩ := Registered.apply_result policy done
    exact ⟨xs ++ [cmd],replay_snoc policy ran done,by simp [events,log,List.append_assoc]⟩

#print axioms source_journal
#print axioms observed_handle
#print axioms start_registered
#print axioms run_registered
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredStore
