module

public import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightNativeReplay

/-! # HOL Light inference using addresses in shared syntax and proof tables

The submitted graph carries names, addresses and an origin per inference.
A sequent cites canonical terms; a theorem cites its sequent and its complete
list of axiom-tag sequents. Primitive operations cite prior proof results by
occurrence. Named syntax is retained separately for the source-sensitive
BETA test and the ordered, unnormalized INST maplets. The registered gate
selects its signature from the current receiving state.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference

open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Logic
open ProofExecution (Origin Receipt)
open SourceSubstitution (TermMaplet)

/-- Named source syntax shares constants and type annotations with the canonical arena. -/
inductive NamedRow where
  | var (name : Name) (ty : Nat)
  | const (symbol ty : Nat)
  | app (fn arg : Nat)
  | abs (name : Name) (ty body : Nat)
  deriving DecidableEq, Repr

structure SequentRow where
  hypotheses : List Nat
  conclusion : Nat
  deriving DecidableEq, Repr

structure TheoremRow where
  sequent : Nat
  axioms : List Nat
  deriving DecidableEq, Repr

/-- Receiving caches of decoded addressed rows. A theorem-table row is a
candidate assertion. A proof parent is always looked up in the proof cache. -/
structure Tables where
  named : Array SourceTerm := #[]
  sequents : Array Sequent := #[]
  theorems : Array Theorem := #[]

def readNamed (atoms : HOLSyntaxArena.Cache) (prior : Array SourceTerm) : NamedRow → Option SourceTerm
  | .var n ty => return .var n (← HOLSyntaxArena.readTy atoms ty)
  | .const c ty => return .const (← HOLSyntaxArena.readConst atoms c) (← HOLSyntaxArena.readTy atoms ty)
  | .app f x => return .app (← prior[f]?) (← prior[x]?)
  | .abs n ty body => return .abs n (← HOLSyntaxArena.readTy atoms ty) (← prior[body]?)

def pushNamed (atoms : HOLSyntaxArena.Cache) (db : Tables) (r : NamedRow) : Option Tables := do
  let t ← readNamed atoms db.named r
  return {db with named := db.named.push t}

def readSequent (atoms : HOLSyntaxArena.Cache) (r : SequentRow) : Option Sequent := do
  let hs ← r.hypotheses.mapM (HOLSyntaxArena.readClosed atoms)
  let c ← HOLSyntaxArena.readClosed atoms r.conclusion
  Sequent.ofObjectTerms? hs c

def pushSequent (atoms : HOLSyntaxArena.Cache) (db : Tables) (r : SequentRow) : Option Tables := do
  let s ← readSequent atoms r
  return {db with sequents := db.sequents.push s}

def readTheorem (sequents : Array Sequent) (r : TheoremRow) : Option Theorem := do
  let main ← sequents[r.sequent]?
  let deps ← r.axioms.mapM (fun i => sequents[i]?)
  guard deps.Nodup
  if valid : deps.all Sequent.isBoolB = true then
    return ⟨deps.toFinset, fun s m => (Sequent.isBoolB_eq_true_iff s).mp
      (List.all_eq_true.mp valid s (List.mem_toFinset.mp m)), main⟩
  else none

def pushTheorem (db : Tables) (r : TheoremRow) : Option Tables := do
  let th ← readTheorem db.sequents r
  return {db with theorems := db.theorems.push th}

theorem readSequent_iff (atoms : HOLSyntaxArena.Cache) (r : SequentRow) (s : Sequent) :
    readSequent atoms r = some s ↔ ∃ hs c,
      r.hypotheses.mapM (HOLSyntaxArena.readClosed atoms) = some hs ∧
      HOLSyntaxArena.readClosed atoms r.conclusion = some c ∧
      hs.Nodup ∧ s.hyp = hs.toFinset ∧ s.concl = c := by
  constructor
  · intro ok
    obtain ⟨hs, a, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨c, b, good⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨hs,c,a,b,(Sequent.ofObjectTerms?_eq_some_iff ..).mp good⟩
  · rintro ⟨hs,c,a,b,good⟩
    exact Option.bind_eq_some_iff.mpr ⟨hs,a,Option.bind_eq_some_iff.mpr ⟨c,b,(Sequent.ofObjectTerms?_eq_some_iff ..).mpr good⟩⟩

theorem readTheorem_iff (sequents : Array Sequent) (r : TheoremRow) (th : Theorem) :
    readTheorem sequents r = some th ↔ ∃ main deps,
      sequents[r.sequent]? = some main ∧ r.axioms.mapM (fun i => sequents[i]?) = some deps ∧
      deps.Nodup ∧ (∀ s ∈ deps, s.IsBool) ∧ th.sequent = main ∧ th.axioms = deps.toFinset := by
  constructor
  · intro h
    obtain ⟨main, getMain, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨deps, getDeps, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, unique, tail⟩ := Option.bind_eq_some_iff.mp tail
    have nd : deps.Nodup := by simpa [guard] using congrArg Option.isSome unique
    split at tail
    · rename_i good
      cases Option.some.inj tail
      exact ⟨main,deps,getMain,getDeps,nd, by simpa [List.all_eq_true] using good,rfl,rfl⟩
    · contradiction
  · rintro ⟨main,deps,getMain,getDeps,uniq,valid,concl,ax⟩
    have yes : deps.all Sequent.isBoolB = true := by simpa [List.all_eq_true] using valid
    simp [readTheorem, getMain, getDeps, uniq, yes, Theorem.ext_iff, concl, ax]

/-- Every natural number in a primitive is either a syntax address, a sequent
address, or an earlier proof address as specified by its constructor. -/
inductive Op where
  | refl (term : Nat)
  | trans (left right : Nat)
  | mkComb (fn arg : Nat)
  | abs (binder : Name) (ty parent : Nat)
  | beta (named : Nat)
  | assume (term : Nat)
  | eqMp (equality premise : Nat)
  | deductAntisym (left right : Nat)
  | instType (entries : List (Nat × Nat)) (parent : Nat)
  | inst (entries : List (Nat × Nat)) (parent : Nat)
  | axiom (sequent : Nat)
  deriving DecidableEq, Repr

def Op.parents : Op → List Nat
  | .refl _ | .beta _ | .assume _ | .axiom _ => []
  | .abs _ _ i | .instType _ i | .inst _ i => [i]
  | .trans i j | .mkComb i j | .eqMp i j | .deductAntisym i j => [i,j]

def readTypeMaplet (atoms : HOLSyntaxArena.Cache) (m : Nat × Nat) : Option (Ty × Ty) := do
  return (← HOLSyntaxArena.readTy atoms m.1, ← HOLSyntaxArena.readTy atoms m.2)

def readTermMaplet (db : Tables) (m : Nat × Nat) : Option TermMaplet := do
  let replacement ← db.named[m.1]? >>= ExportReplay.checkedSource?
  return (replacement, ← db.named[m.2]?)

/-- A resolved request takes precisely the ordered proof occurrences of the
constructor. Maplet order, repeated keys, and non-variable keys survive
projection to the HOL Light source rule. -/
def Op.withPremises (atoms : HOLSyntaxArena.Cache) (db : Tables) :
    Op → (ps : List Theorem) → Option {rq : RuleRequest // rq.premises = ps}
  | .refl t, [] => return ⟨.inference (.refl (← HOLSyntaxArena.readClosed atoms t)),rfl⟩
  | .trans .., [p,q] => some ⟨.inference (.trans p q),rfl⟩
  | .mkComb .., [p,q] => some ⟨.inference (.mkComb p q),rfl⟩
  | .abs n ty _, [p] => return ⟨.inference (.abs ⟨n, ← HOLSyntaxArena.readTy atoms ty⟩ p),rfl⟩
  | .beta t, [] => do
    let s ← db.named[t]? >>= ExportReplay.checkedSource?
    return ⟨.inference (.beta s),rfl⟩
  | .assume t, [] => return ⟨.inference (.assume (← HOLSyntaxArena.readClosed atoms t)),rfl⟩
  | .eqMp .., [p,q] => some ⟨.inference (.eqMp p q),rfl⟩
  | .deductAntisym .., [p,q] => some ⟨.inference (.deductAntisym p q),rfl⟩
  | .instType es _, [p] => return ⟨.inference (.instType (← es.mapM (readTypeMaplet atoms)) p),rfl⟩
  | .inst es _, [p] => return ⟨.inference (.inst (← es.mapM (readTermMaplet db)) p),rfl⟩
  | .axiom i, [] => return ⟨.axiom (← db.sequents[i]?),rfl⟩
  | _, _ => none

structure Node where
  op : Op
  result : Nat
  origin : Origin
  deriving DecidableEq, Repr

def Node.read (atoms : HOLSyntaxArena.Cache) (db : Tables) (prior : Array Theorem) (n : Node) : Option Receipt := do
  let ps ← DerivationGraph.lookupPremises prior n.op.parents
  let req ← n.op.withPremises atoms db ps
  let expected ← db.theorems[n.result]?
  return ⟨expected,req.val,n.op.parents,n.origin⟩

theorem Node.observations {atoms : HOLSyntaxArena.Cache} {db : Tables} {prior : Array Theorem}
    {n : Node} {r : Receipt} (got : n.read atoms db prior = some r) :
    r.parents = n.op.parents ∧ r.origin = n.origin ∧ db.theorems[n.result]? = some r.conclusion ∧
      DerivationGraph.lookupPremises prior r.parents = some r.witness.premises := by
  obtain ⟨ps, found, tail⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨req, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨expected, out, built⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj built
  exact ⟨rfl,rfl,out,found.trans (congrArg some req.property.symm)⟩

def Node.command? (atoms : HOLSyntaxArena.Cache) (db : Tables) (before : ProofExecution.Registered.State)
    (n : Node) : Option ProofExecution.Registered.Command := do
  let r ← n.read atoms db before.cache
  return .proof r (ExportReplay.instanceCertificates before.context.signature)

/-- One backend step on the current theory, its proof cache and its journal. -/
def stepRegistered (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    (atoms : HOLSyntaxArena.Cache) (db : Tables) (before : ProofExecution.Registered.State)
    (n : Node) : Option ProofExecution.Registered.State := do
  let cmd ← n.command? atoms db before
  HOLLightTransport.replayRegistered policy b before [cmd]

theorem stepRegistered_eq (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    (atoms : HOLSyntaxArena.Cache) (db : Tables) (before : ProofExecution.Registered.State) (n : Node) :
    stepRegistered policy b atoms db before n =
      (n.command? atoms db before).bind (ProofExecution.Registered.apply policy before) := by
  unfold stepRegistered
  cases h : n.command? atoms db before with
  | none => rfl
  | some cmd => simp [HOLLightTransport.replayRegistered_eq, ProofExecution.Registered.replayFrom]

inductive TableRow where
  | named (row : NamedRow)
  | sequent (row : SequentRow)
  | theoremRow (row : TheoremRow)
  deriving DecidableEq, Repr

def TableRow.apply (atoms : HOLSyntaxArena.Cache) (db : Tables) : TableRow → Option Tables
  | .named r => pushNamed atoms db r
  | .sequent r => pushSequent atoms db r
  | .theoremRow r => pushTheorem db r

def readTables (atoms : HOLSyntaxArena.Cache) (rs : List TableRow) : Option Tables :=
  rs.foldlM (fun db row => row.apply atoms db) {}

/-- Execute the actual primitive and compare its full theorem result, including support. -/
def certifyRead (policy : AxiomPolicy) [DecidablePred policy] (prior : Array Theorem)
    (r : Receipt) : Option (Array Theorem) := do
  let actual ← r.witness.check policy
  if actual.structuralSame r.conclusion then return prior.push actual else none

private theorem certifyRead_iff (policy : AxiomPolicy) [DecidablePred policy] (prior : Array Theorem)
    (r : Receipt) (after : Array Theorem) :
    certifyRead policy prior r = some after ↔ r.witness.check policy = some r.conclusion ∧
      after = prior.push r.conclusion := by
  cases h : r.witness.check policy with
  | none => simp [certifyRead,h]
  | some th =>
    by_cases same : th = r.conclusion
    · subst th; simp [certifyRead,h]; exact eq_comm
    · simp [certifyRead,h,same]

theorem certifyRead_eq (policy : AxiomPolicy) [DecidablePred policy] {atoms : HOLSyntaxArena.Cache} {db : Tables}
    {prior : Array Theorem} {n : Node} {r : Receipt} (got : n.read atoms db prior = some r) :
    certifyRead policy prior r = r.replay (ruleWitness policy) prior := by
  apply Option.ext
  intro out
  rw [certifyRead_iff, ProofSystem.node_replay_iff]
  simp [(Node.observations got).2.2.2]

/-- Projection resolves proof addresses against earlier *submitted* theorems.
It transports labels and edges and leaves validity to the receiving HOL checker. -/
def projectFrom (atoms : HOLSyntaxArena.Cache) (db : Tables) : Array Theorem → List Node → Option (List Receipt)
  | _, [] => some []
  | prior, n :: ns => do
    let r ← n.read atoms db prior
    let rest ← projectFrom atoms db (prior.push r.conclusion) ns
    return r :: rest

/-- Execution instead uses only prior results actually computed by the primitive checker. -/
def runFrom (policy : AxiomPolicy) [DecidablePred policy] (atoms : HOLSyntaxArena.Cache) (db : Tables) :
    Array Theorem → List Node → Option (Array Theorem)
  | prior, [] => some prior
  | prior, n :: ns => do
    let r ← n.read atoms db prior
    let after ← certifyRead policy prior r
    runFrom policy atoms db after ns

theorem run_project (policy : AxiomPolicy) [DecidablePred policy] (atoms : HOLSyntaxArena.Cache)
    (db : Tables) (prior : Array Theorem) (ns : List Node) :
    runFrom policy atoms db prior ns =
      (projectFrom atoms db prior ns).bind (DerivationGraph.replayFrom (ruleWitness policy) prior) := by
  induction ns generalizing prior with
  | nil => rfl
  | cons n ns ih =>
    cases get : n.read atoms db prior with
    | none => simp [runFrom, projectFrom, get, Option.bind]
    | some r =>
      have step := certifyRead_eq policy get
      cases h : r.replay (ruleWitness policy) prior with
      | none =>
        cases t : projectFrom atoms db (prior.push r.conclusion) ns <;>
          simp [runFrom, projectFrom, get, step, h, t, DerivationGraph.replayFrom, Option.bind]
      | some after =>
        obtain rfl := DerivationGraph.Node.replay_eq_push _ h
        cases t : projectFrom atoms db (prior.push r.conclusion) ns <;>
          simp [runFrom, projectFrom, get, step, h, t, ih _, DerivationGraph.replayFrom, Option.bind]

/-- Standalone authored graph. All type, term, sequent, support and proof
references in the input are physical addresses. -/
structure Certificate where
  tables : List TableRow
  nodes : List Node
  root : Nat
  claim : Nat
  deriving DecidableEq, Repr

def project (atoms : HOLSyntaxArena.Cache) (g : Certificate) : Option (Theorem × ProofSystem.Certificate) := do
  let db ← readTables atoms g.tables
  let claim ← db.theorems[g.claim]?
  let rs ← projectFrom atoms db #[] g.nodes
  return (claim, rs, g.root)

def check (policy : AxiomPolicy) [DecidablePred policy] (atoms : HOLSyntaxArena.Cache) (g : Certificate) : Bool :=
  ((do
    let db ← readTables atoms g.tables
    let claim ← db.theorems[g.claim]?
    let cache ← runFrom policy atoms db #[] g.nodes
    return decide (cache[g.root]? = some claim)) : Option Bool).getD false

theorem check_project (policy : AxiomPolicy) [DecidablePred policy] (atoms : HOLSyntaxArena.Cache) (g : Certificate) :
    check policy atoms g = ((project atoms g).map (fun p => (ProofSystem.checker policy).check p.1 p.2)).getD false := by
  cases data : readTables atoms g.tables with
  | none => simp [check, project, data]
  | some db =>
    cases claim : db.theorems[g.claim]? with
    | none => simp [check, project, data, claim]
    | some th =>
      cases rows : projectFrom atoms db #[] g.nodes with
      | none => simp [check, project, data, claim, run_project, rows, Option.bind]
      | some rs =>
        cases ran : DerivationGraph.replayFrom (ruleWitness policy) #[] rs <;>
          simp [check, project, data, claim, run_project, rows, ran, ProofSystem.checker, DerivationGraph.replay, Option.bind]

theorem check_iff (policy : AxiomPolicy) [DecidablePred policy] (atoms : HOLSyntaxArena.Cache) (g : Certificate) :
    check policy atoms g = true ↔ ∃ claim cert, project atoms g = some (claim,cert) ∧
      (ProofSystem.checker policy).check claim cert = true := by
  rw [check_project]
  cases p : project atoms g with
  | none => simp
  | some pair => obtain ⟨th,rs,k⟩ := pair; simp

/-- A proof graph cannot spend a future occurrence, even if its claimed
theorem already appears in the assertion table. -/
theorem Node.future_refused (atoms : HOLSyntaxArena.Cache) (db : Tables) (prior : Array Theorem)
    (n : Node) {i : Nat} (member : i ∈ n.op.parents) (future : prior.size ≤ i) :
    n.read atoms db prior = none := by
  simp [Node.read, DerivationGraph.lookupPremises_none_of_future member future]


end Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference
