module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMachine
public import Mettapedia.Languages.HOLLight.ProofSystem
public import Mettapedia.Languages.OpenTheory.SyntaxEncoding
public import Mettapedia.OSLF.Syntax.BindingWireBinary

/-! # Compiling source HOL receipts to the native sharing graph

The compiler uses physical symbol positions in a receiving vocabulary. It
installs input syntax and independent observations before proof execution;
the proof bank starts empty. A submitted axiom can select only a pinned
closed grant. Compiling a statement never publishes an instance of it.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Compiler
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.OSLF.Binding.WireCodec.Binary
open HOLNativeTermGraph HOLNativeInference

structure Vocabulary where
  operators : Array TypeOp := #[TypeOp.function,TypeOp.bool]
  constants : Array Const := #[Const.equality]

def Vocabulary.builtins (v : Vocabulary) : Option Builtins := do
  let f ← v.operators.findIdx? (TypeOp.same · TypeOp.function)
  let b ← v.operators.findIdx? (TypeOp.same · TypeOp.bool)
  let e ← v.constants.findIdx? (Const.same · Const.equality)
  return ⟨f,b,e⟩

abbrev Build := StateT Graph Option
def fetch {α : Type} (x : Option α) : Build α := fun g => x.map (·,g)
def issue (op : Graph → Option (Graph × Id)) : Build Id := fun g =>
  (op g).map fun (h,i) => (i,h)

mutual
  def emitType (v : Vocabulary) : Ty → Build Id
    | .var n => issue (mkType · (.var n))
    | .op op args => do
      let k ← fetch (v.operators.findIdx? (TypeOp.same · op))
      let xs ← emitTypes v args
      issue (mkType · (.op k xs))
  def emitTypes (v : Vocabulary) : List Ty → Build (List Id)
    | [] => pure []
    | x :: xs => do
      let i ← emitType v x
      return i :: (← emitTypes v xs)
end

/-- Under a lambda the source index is resolved against the physical list of
domain handles. Open terms occur only as private templates in this emitter. -/
def emitTerm (v : Vocabulary) (scope : List Id) : DBTerm → Build Id
  | .const c ty => do
    let k ← fetch (v.constants.findIdx? (Const.same · c))
    let t ← emitType v ty
    issue (mkConst · k t)
  | .free x => do
    let t ← emitType v x.ty
    issue (mkFree · x.name t)
  | .bound n => do
    let t ← fetch scope[n]?
    issue fun g => some (putNode g ⟨.bound n t,t,n+1⟩)
  | .app f x => do
    let i ← emitTerm v scope f
    let j ← emitTerm v scope x
    issue (appCode · i j)
  | .abs ty body => do
    let t ← emitType v ty
    let b ← emitTerm v (t :: scope) body
    issue (lambdaCode · t b)

def emitNamed (v : Vocabulary) : SourceTerm → Build Id
  | .const c ty => do
    let k ← fetch (v.constants.findIdx? (Const.same · c))
    let t ← emitType v ty
    issue (pushNamed · (.const k t))
  | .var n ty => do
    let t ← emitType v ty
    issue (pushNamed · (.var n t))
  | .app f a => do
    let i ← emitNamed v f
    let j ← emitNamed v a
    issue (pushNamed · (.app i j))
  | .abs n ty b => do
    let t ← emitType v ty
    let i ← emitNamed v b
    issue (pushNamed · (.abs n t i))

def emitGrant (v : Vocabulary) (q : Sequent) : Build Id := do
  guard (q.hyp = ∅)
  let i ← emitTerm v [] q.concl.term
  guard (isBoolean (← get) i)
  return i

def typeEntry (v : Vocabulary) (entry : Ty × Ty) : Build (Id × Id) := do
  let l ← emitType v entry.1
  return (l,← emitType v entry.2)

def termEntry (v : Vocabulary) (entry : SourceSubstitution.TermMaplet) : Build (Id × Id) := do
  let l ← emitTerm v [] entry.1.canonical.term
  let k ← fetch entry.2.check
  return (l,← emitTerm v [] k.term)

def primitive (v : Vocabulary) (grants : Array Sequent) : RuleRequest → Build Primitive
  | .axiom q => return .axiom (← fetch (grants.findIdx? (· == q)))
  | .inference req =>
    match req with
    | .refl t => return .refl (← emitTerm v [] t.term)
    | .assume t => return .assume (← emitTerm v [] t.term)
    | .abs b _ => return .abs b.name (← emitType v b.ty)
    | .beta t => return .beta (← emitNamed v t.source)
    | .trans .. => pure .trans
    | .mkComb .. => pure .mkComb
    | .eqMp .. => pure .eqMp
    | .deductAntisym .. => pure .deductAntisym
    | .instType es _ => return .instType (← es.mapM (typeEntry v))
    | .inst es _ => return .inst (← es.mapM (termEntry v))

def observe (v : Vocabulary) (grants : Array Sequent) (t : Theorem) : Build Parts := do
  let c ← emitTerm v [] t.sequent.concl.term
  let hs ← (t.sequent.hyp.sort (encodedLe SyntaxEncoding.canonicalCodec)).mapM
    fun h => emitTerm v [] h.term
  let ax ← (t.axioms.sort (encodedLe SyntaxEncoding.sequentCodec)).mapM
    fun q => fetch (grants.findIdx? (· == q))
  return ⟨canonicalSet hs,c,canonicalSet ax⟩

structure Event where
  code : Instruction
  expected : Parts

/-- Ordered parents and origin are copied verbatim; source premise objects
must be the exact objects available at those earlier positions. -/
def events (v : Vocabulary) (grants : Array Sequent) (before : Array Theorem) :
    List ProofExecution.Receipt → Build (List Event)
  | [] => pure []
  | r :: rs => do
    let ps ← fetch (r.parents.mapM fun i => before[i]?)
    guard (ps = r.witness.premises)
    let op ← primitive v grants r.witness
    let expected ← observe v grants r.conclusion
    let rest ← events v grants (before.push r.conclusion) rs
    return ⟨⟨op,r.parents,r.origin⟩,expected⟩ :: rest

structure Image where
  graph : Graph
  grants : Array Id
  events : List Event
  root : Id
  expected : Parts

def compile (v : Vocabulary) (grants : Array Sequent) (claim : Theorem) (c : ProofSystem.Certificate) :
    Option Image := do
  let builtins ← v.builtins
  guard grants.toList.Nodup
  let ((gs,es,q),g) ← (do
    let gs ← grants.toList.mapM (emitGrant v)
    let es ← events v grants #[] c.1
    let q ← observe v grants claim
    return (gs.toArray,es,q)).run { ops := builtins }
  return ⟨g,gs,es,c.2,q⟩

/-- The receiving machine issues every row itself, including rows unreachable
from the chosen root. The asserted statements only check those results. -/
def replay (i : Image) : Option State := do
  let s ← runDAG i.grants ⟨i.graph,#[],#[]⟩ (i.events.map Event.code)
  guard (i.events.zipIdx.all fun (event,k) => accepts s k event.expected)
  guard (accepts s i.root i.expected)
  return s

theorem replay_observations {i : Image} {s : State} (ok : replay i = some s) :
    runDAG i.grants ⟨i.graph,#[],#[]⟩ (i.events.map Event.code) = some s ∧
    (∀ e ∈ i.events.zipIdx, accepts s e.2 e.1.expected = true) ∧ accepts s i.root i.expected = true := by
  simpa [replay,Option.bind_eq_some_iff,guard, List.all_eq_true] using ok

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Compiler
