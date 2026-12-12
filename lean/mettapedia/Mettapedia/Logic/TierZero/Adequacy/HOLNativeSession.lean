module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHistory
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeWorld
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation

/-! A resident fixed-world LCF session. The source journal and its reachability
proof are erased. The runtime keeps the native store, its incremental syntax
summaries and the outstanding frames. All three views publish at one gate. -/

public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession
open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeInference
open HOLNativeHistory (Related)
open HOLNativeHosted (World)

def Sound (v : World) (n : State) : Prop :=
  ∀ (w : Symbols) (policy : AxiomPolicy) [DecidablePred policy],
    DecodesTypes w n.graph → Function.Injective w.operator → Function.Injective w.constant →
    (∀ i q, GrantAt w v.initial v.grants i q → policy q) →
    ∃ src, Relation.ReflTransGen (ProofExecution.Step policy) ProofExecution.empty src ∧
      ProofExecution.Valid policy src ∧ Related w v.grants n src

structure Session (v : World) where
  mk ::
  machine : HOLNativePreservation.Resident
  frames : List Frame
  initialBank : ∃ cs, checkTerms v.initial = some cs
  ancestry : Extends v.initial machine.store.graph
  sealedGrants : v.grants.all (isBoolean v.initial) = true
  sound : Sound v machine.store

@[expose] def start (v : World) : Option (Session v) := do
  guard (HOLNativeHosted.licensedGraph v.registry v.initial)
  if authorized : v.grants.all (isBoolean v.initial) = true then
    let c ← HOLNativePreservation.start v.initial
    return ⟨⟨⟨v.initial,#[],#[]⟩,c⟩,[],⟨_,c.checked⟩,.refl _,authorized,by
      intro w pol _ _ _ _ _
      exact ⟨ProofExecution.empty,.refl,ProofExecution.empty_valid _,HOLNativeHistory.initial ..⟩⟩
  else none

theorem start_iff (v : World) : (start v).isSome = true ↔ HOLNativeHosted.licensedGraph v.registry v.initial = true ∧
    (admitSyntax v.initial).isSome = true ∧ v.grants.all (isBoolean v.initial) = true := by
  rw [← HOLNativePreservation.start_iff]
  unfold start
  by_cases license : HOLNativeHosted.licensedGraph v.registry v.initial = true <;>
    by_cases grants : v.grants.all (isBoolean v.initial) = true <;>
      cases c : HOLNativePreservation.start v.initial <;> simp [license,grants]

abbrev Session.store (s : Session v) := s.machine.store

private theorem grants_later {policy : AxiomPolicy} {k : Id} {statement : Sequent} (s : Session v) (w : Symbols) (world : DecodesTypes w s.machine.store.graph)
    (licensed : ∀ i q, GrantAt w v.initial v.grants i q → policy q)
    (requested : GrantAt w s.machine.store.graph v.grants k statement) : policy statement := by
  obtain ⟨hyp,i,root,term⟩ := requested
  have inside := (Array.getElem?_eq_some_iff.mp root).1
  have boolean : isBoolean v.initial i = true := Array.all_eq_true_iff_forall_mem.mp s.sealedGrants i
    (Array.mem_of_getElem? root)
  have closed : closedB v.initial i = true := by
    revert boolean
    cases atI : v.initial.terms[i]? with
    | none => simp [closedB,isBoolean,atI]
    | some row =>
      obtain ⟨key,ty,need⟩ := row
      cases need <;> simp [closedB,isBoolean,atI]
  obtain ⟨summary,checked⟩ := s.initialBank
  obtain ⟨t,operand,_⟩ := checked_operand checked (world.earlier s.ancestry) i closed
  have same := term_unique (operand.term.later s.ancestry) term
  exact licensed k statement ⟨hyp,i,root,same ▸ operand.term⟩

private theorem silent (link : Related w gs before src) (e : Extends before.graph g)
    (names : ∀ (i : Id) (row : NamedNode), before.graph.named[i]? = some row → g.named[i]? = some row) :
    Related w gs {before with graph := g} src := by
  refine ⟨link.size,link.logSize,?_,?_⟩
  · intro i th read
    obtain ⟨p,seen,inp⟩ := link.slot i th read
    exact ⟨p,seen,HOLNativeHistory.input_later inp e⟩
  · intro i bound
    obtain ⟨row,r,atN,atR,parents,origin,kind⟩ := link.event i bound
    exact ⟨row,r,atN,atR,parents,origin,HOLNativeHistory.source_later kind e names⟩

@[expose] def Session.build (s : Session v) (b : HOLNativeHosted.Build) : Option (Session v × Id) := do
  let built ← match b with
    | .typeRow k => s.machine.cache.buildType k
    | .namedRow k => s.machine.cache.buildNamed k
  let old := s.machine.store
  guard (HOLNativeHosted.licensedSince v.registry old.graph.types.size old.graph.terms.size built.graph)
  return (⟨⟨{old with graph := built.graph},built.cache⟩,s.frames,s.initialBank,s.ancestry.trans built.grows,
    s.sealedGrants,by
      intro w policy _ world inj kinj permitted
      obtain ⟨src,steps,valid,link⟩ := s.sound w policy (world.earlier built.grows) inj kinj permitted
      exact ⟨src,steps,valid,silent link built.grows built.keepsNames⟩⟩,built.id)

@[expose] def Session.issue (s : Session v) (cmd : Instruction) : Option (Session v) := do
  let tx ← HOLNativePreservation.prepare s.machine v.grants cmd
  let old := s.machine.store
  let next := tx.next
  guard (HOLNativeHosted.licensedSince v.registry old.graph.types.size old.graph.terms.size next.store.graph)
  if usable : (view next.store old.proofs.size).any (HOLNativeHistory.closedParts next.store.graph v.grants) then
    return ⟨next,s.frames,s.initialBank,s.ancestry.trans tx.issued.evolution.grows,s.sealedGrants,by
      intro w policy _ world identity constIdentity permitted
      have oldWorld := world.earlier tx.issued.evolution.grows
      obtain ⟨src,path,legal,link⟩ := s.sound w policy oldWorld identity constIdentity permitted
      have stages := tx.issued.stagesFor w world identity constIdentity
      obtain ⟨out,transition,related⟩ := HOLNativeHistory.forward policy link cmd tx.parents tx.found tx.native stages
        (fun _ _ h => grants_later s w oldWorld permitted h) ⟨_,tx.next.cache.checked⟩ usable
      exact ⟨out,path.tail transition,ProofExecution.step_preserves_derivations policy transition legal,related⟩⟩
  else none

inductive Command where
  | dag (i : Instruction)
  | flat (keys : Array Primitive) (i : FlatOp)
  | frame (c : HOLNativeInference.Command)
  | syntaxRow (b : HOLNativeHosted.Build)

@[expose] def Session.exec (s : Session v) : Command → Option (Session v)
  | .syntaxRow b => (s.build b).map Prod.fst
  | .dag i => s.issue i
  | .flat keys i => do s.issue ⟨← keys[i.key]?,i.parents,i.origin⟩
  | .frame (.enter op origin) => some {s with frames := ⟨op,[],origin⟩ :: s.frames}
  | .frame (.cite i) => do
    let f :: fs := s.frames | none
    guard (i < s.machine.store.proofs.size)
    return {s with frames := {f with revParents := i::f.revParents}::fs}
  | .frame .ret => do
    let f :: fs := s.frames | none
    let out ← s.issue ⟨f.rule,f.revParents.reverse,f.origin⟩
    let pending := match fs with
      | [] => []
      | parent::more => {parent with revParents := s.machine.store.proofs.size::parent.revParents}::more
    return {out with frames := pending}

/-- A tactic may replace pending goals. Their citations are checked by the
ordinary issuer before any theorem is published. -/
@[expose] def Session.withFrames (s : Session v) (fs : List Frame) : Session v := {s with frames := fs}

theorem issue_withFrames (s : Session v) (fs : List Frame) (i : Instruction) :
    (s.withFrames fs).issue i = (s.issue i).map (fun out => out.withFrames fs) := by
  unfold Session.issue Session.withFrames
  cases h : HOLNativePreservation.prepare s.machine v.grants i with
  | none => rfl
  | some tx =>
    simp only [bind,Option.bind_some]
    split <;> simp_all [guard]

abbrev Session.dag (s : Session v) (i : Instruction) := s.exec (.dag i)
abbrev Session.flat (s : Session v) (keys : Array Primitive) (i : FlatOp) := s.exec (.flat keys i)
abbrev Session.frame (s : Session v) (cmd : HOLNativeInference.Command) := s.exec (.frame cmd)

theorem issue_licensed (s : Session v) (cmd : Instruction) {out : Session v} (h : s.dag cmd = some out) :
    HOLNativeHosted.licensedSince v.registry s.store.graph.types.size s.store.graph.terms.size out.store.graph = true := by
  obtain ⟨tx,_,more⟩ := Option.bind_eq_some_iff.mp h
  by_cases license : HOLNativeHosted.licensedSince v.registry s.store.graph.types.size s.store.graph.terms.size tx.next.store.graph = true
  · simp [guard,license] at more
    obtain ⟨_,rfl⟩ := more
    exact license
  · simp [guard,license] at more

/-- On logical refusal the public interface retains the entire prior session,
including any pending parent frame. -/
def Session.attempt (s : Session v) (cmd : Command) :=
  match s.exec cmd with
  | none => (false,s)
  | some out => (true,out)

theorem refused (s : Session v) (cmd : Command) (h : s.exec cmd = none) :
    s.attempt cmd = (false,s) := by simp [Session.attempt,h]

theorem flat_dag (s : Session v) (keys : Array Primitive) (i : FlatOp) (op : Primitive)
    (selected : keys[i.key]? = some op) :
    s.exec (.flat keys i) = s.exec (.dag ⟨op,i.parents,i.origin⟩) := by simp [Session.exec,selected]

/-- Every public session carries an actual independently legal HOL history. No
client needs to establish the stage/operand hypotheses of a primitive step. -/
theorem source_history (s : Session v) (w : Symbols) (policy : AxiomPolicy) [DecidablePred policy]
    (world : DecodesTypes w s.machine.store.graph) (identity : Function.Injective w.operator)
    (constIdentity : Function.Injective w.constant) (permitted : ∀ i q, GrantAt w v.initial v.grants i q → policy q) :
    ∃ src, Relation.ReflTransGen (ProofExecution.Step policy) ProofExecution.empty src ∧
      ProofExecution.Valid policy src ∧ Related w v.grants s.machine.store src :=
  s.sound w policy world identity constIdentity permitted

theorem issued_derives (s : Session v) (w : Symbols) (policy : AxiomPolicy) [DecidablePred policy]
    (world : DecodesTypes w s.machine.store.graph) (identity : Function.Injective w.operator)
    (constIdentity : Function.Injective w.constant) (permitted : ∀ i q, GrantAt w v.initial v.grants i q → policy q)
    (found : view s.machine.store i = some p) :
    ∃ th, Represents w s.machine.store.graph v.grants p th ∧ Derives (Rule policy) th := by
  obtain ⟨src,_,valid,rel⟩ := source_history s w policy world identity constIdentity permitted
  obtain ⟨node,seen,_⟩ := Option.bind_eq_some_iff.mp found
  have bound : i < src.cache.size := rel.size ▸ (Array.getElem?_eq_some_iff.mp seen).1
  have read : src.cache[i]? = some src.cache[i] := Array.getElem?_eq_getElem bound
  obtain ⟨q,atQ,inp⟩ := rel.slot i _ read
  cases Option.some.inj (atQ.symm.trans found)
  exact ⟨_,inp.represents,valid _ (Array.mem_of_getElem? read)⟩

/-- The receiving theory identifies its symbols. The finite type interpretation
and the entire source derivation are recovered from the reachable native state. -/
theorem handle_sound (s : Session v) (operators : Id → TypeOp) (constants : Id → Const)
    (policy : AxiomPolicy) [DecidablePred policy]
    (opId : Function.Injective operators) (constId : Function.Injective constants)
    (boolean : operators v.initial.ops.boolOp = TypeOp.bool)
    (fn : operators v.initial.ops.fnOp = TypeOp.function) (eq : constants v.initial.ops.eqConst = Const.equality)
    (grants : ∀ k q, GrantAt (s.machine.cache.symbols operators constants) v.initial v.grants k q → policy q)
    (read : view s.store i = some p) :
    ∃ th, Represents (s.machine.cache.symbols operators constants) s.store.graph v.grants p th ∧ Derives (Rule policy) th := by
  have ops := s.ancestry.ops
  exact issued_derives s _ policy (s.machine.cache.decodes operators constants opId
    (ops ▸ boolean) (ops ▸ fn) (ops ▸ eq)) opId constId grants read

#print axioms handle_sound
#print axioms source_history
#print axioms issued_derives
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession
