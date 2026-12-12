module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMachine
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMachine
public import Mettapedia.Languages.HOLLight.PrimitiveTransport
public meta import Mettapedia.Languages.HOLLight.PrimitiveTransport
public import Mettapedia.Languages.HOLLight.ExportReplay
public meta import Mettapedia.Languages.HOLLight.ExportReplay

/-! Independent executable regression of graph-issued theorems against the
HOL Light source primitives. The tree observations below belong solely to
this comparison. They are never called by the native machine. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.Crosscheck
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph

structure Trees where
  types : Array Ty
  terms : Array DBTerm
  named : Array SourceTerm

/-- This fixture's external signature contains precisely the primitive type
constructors and equality. Unknown symbol tokens refuse here. -/
def expand (g : Graph) : Option Trees := do
  let mut tys := #[]
  for k in g.types do
    let ty ← (do match k with
      | .var n => pure (.var n)
      | .op op args =>
        let symbol ← if op = g.ops.fnOp then some TypeOp.function else if op = g.ops.boolOp then some TypeOp.bool else none
        return (.op symbol (← args.mapM (fun i => tys[i]?)))) 
    tys := tys.push ty
  let mut ts := #[]
  for n in g.terms do
    let t ← (do match n.key with
      | .const c ty => do guard (c = g.ops.eqConst); return DBTerm.const Const.equality (← tys[ty]?)
      | .free x ty => return .free ⟨x,← tys[ty]?⟩
      | .bound i _ => return .bound i
      | .app f x => return .app (← ts[f]?) (← ts[x]?)
      | .lam ty b => return .abs (← tys[ty]?) (← ts[b]?))
    ts := ts.push t
  let mut ns := #[]
  for n in g.named do
    let t ← (do match n.key with
      | .const c ty => do guard (c = g.ops.eqConst); return SourceTerm.const Const.equality (← tys[ty]?)
      | .var x ty => return .var x (← tys[ty]?)
      | .app f x => return .app (← ns[f]?) (← ns[x]?)
      | .abs x ty b => return .abs x (← tys[ty]?) (← ns[b]?))
    ns := ns.push t
  return ⟨tys,ts,ns⟩

def term (d : Trees) (i : Id) : Option CanonicalTerm := d.terms[i]? >>= CanonicalTerm.ofDB?

def observe (d : Trees) (grants : Array Id) (p : Parts) : Option Theorem := do
  let seq := ⟨(← p.hypotheses.mapM (term d)).toFinset,← term d p.conclusion⟩
  let support ← p.grants.mapM fun i => do return (⟨∅,← term d (← grants[i]?)⟩ : Sequent)
  if ok : support.all Sequent.isBoolB = true then
    return ⟨support.toFinset,fun s m => (Sequent.isBoolB_eq_true_iff s).mp
      (List.all_eq_true.mp ok s (List.mem_toFinset.mp m)),seq⟩
  else none

def source (d : Trees) (grants : Array Id) : Primitive → List Theorem → Option RuleRequest
  | .refl i, [] => return .inference (.refl (← term d i))
  | .assume i, [] => return .inference (.assume (← term d i))
  | .axiom i, [] => return .axiom ⟨∅,← term d (← grants[i]?)⟩
  | .trans,[p,q] => some (.inference (.trans p q))
  | .mkComb,[p,q] => some (.inference (.mkComb p q))
  | .deductAntisym,[p,q] => some (.inference (.deductAntisym p q))
  | .eqMp,[p,q] => some (.inference (.eqMp p q))
  | .abs n t,[p] => return .inference (.abs ⟨n,← d.types[t]?⟩ p)
  | .beta id,[] => return .inference (.beta (← ExportReplay.checkedSource? (← d.named[id]?)))
  | .inst es,[p] => do
    let ms ← es.mapM fun (v,k) => do
      return (PrimitiveTransport.checkedSource (← term d v), (PrimitiveTransport.checkedSource (← term d k)).source)
    return .inference (.inst ms p)
  | .instType es,[p] => do
    let ms ← es.mapM fun (v,k) => do return (← d.types[v]?, ← d.types[k]?)
    return .inference (.instType ms p)
  | _,_ => none

structure Run where
  actual : State
  reference : Array Theorem := #[]

def audit (grants : Array Id) (s : Run) (i : Instruction) : Option Run := do
  let before ← expand s.actual.graph
  let rq ← source before grants i.rule (← i.parents.mapM fun k => s.reference[k]?)
  let ax ← grants.toList.mapM fun t => do return (⟨∅,← term before t⟩ : Sequent)
  let th ← rq.check (fun proposition => proposition ∈ ax)
  let after ← step grants s.actual i
  let output ← view after s.actual.proofs.size
  let got ← observe (← expand after.graph) grants output
  guard (got.structuralSame th)
  return ⟨after,s.reference.push th⟩

structure Fixture where
  initial : State
  allowed : Array Id
  code : List Instruction
  grantTerm : Id
  premise : Id
  p : Id
  q : Id
  tyBool : Id
  fnType : Id
  varA : Id
  x : Id
  alternateRedex : Id

abbrev Build := StateT Graph Option

def issue (op : Graph → Option (Graph × Id)) : Build Id :=
  fun g => (op g).map fun (out,id) => (id,out)

def inputs : Build (Id × Id × Id × Id × Id × Id × Id × Id × Id × Id) := do
  let b ← issue fun g => some (boolTy g)
  let a ← issue fun g => mkType g (.var (.global "A"))
  let fty ← issue fun g => mkArrow g b b
  let e ← issue fun g => mkFree g (.global "E") fty
  let f ← issue fun g => mkFree g (.global "F") fty
  let h ← issue fun g => mkFree g (.global "G") fty
  let p ← issue fun g => mkFree g (.global "p") b
  let q ← issue fun g => mkFree g (.global "q") b
  let x ← issue fun g => mkFree g (.global "x") a
  let grant ← issue fun g => mkEq g e f
  let premise ← issue fun g => mkEq g f h
  let np ← issue fun g => pushNamed g (.var (.global "p") b)
  let nq ← issue fun g => pushNamed g (.var (.global "q") b)
  let lp ← issue fun g => pushNamed g (.abs (.global "p") b np)
  let lq ← issue fun g => pushNamed g (.abs (.global "q") b nq)
  let beta ← issue fun g => pushNamed g (.app lp np)
  let alpha ← issue fun g => pushNamed g (.app lq np)
  return (b,a,fty,p,q,x,grant,premise,beta,alpha)

def fixture : Option Fixture := do
  let ((b,a,fty,p,q,x,grant,premise,beta,alpha),g) ← inputs.run {}
  let program : List (Primitive × List Id) :=
    [(.axiom 0,[]),(.assume premise,[]),(.trans,[0,1]),(.refl p,[]),(.trans,[3,3]),
     (.mkComb,[2,4]),(.abs (.global "p") b,[5]),(.assume p,[]),(.inst [(q,p),(p,p)],[7]),
     (.deductAntisym,[7,8]),(.eqMp,[3,7]),(.refl x,[]),(.instType [(a,b),(b,a),(a,a)],[11]),(.beta beta,[])]
  let code := program.zipIdx.map fun ((op,ps),i) => Instruction.mk op ps ("native.hol",i)
  return ⟨⟨g,#[],#[]⟩,#[grant],code,grant,premise,p,q,b,fty,a,x,alpha⟩

def allSourceAgreement : Bool := (do
  let f : Fixture ← fixture
  let out : Run ← f.code.foldlM (audit f.allowed) ⟨f.initial,#[]⟩
  let binder ← view out.actual 6
  let repeated : ProofNode ← out.actual.proofs[4]?
  return out.reference.size == 14 && binder.hypotheses == [f.premise] && binder.grants == [0] &&
    repeated.parents == [3,3] && out.actual.graph.terms.size > f.initial.graph.terms.size).getD false

def threeRoutes : Bool := (do
  let f : Fixture ← fixture
  let d ← runDAG f.allowed f.initial f.code
  let keys := (f.code.map Instruction.rule).toArray
  let tape := f.code.zipIdx.map fun e : Instruction × Nat => FlatOp.mk e.2 e.1.parents e.1.origin
  let flat ← runFlat f.allowed keys f.initial tape
  let frames ← runFrames f.allowed f.initial (f.code.flatMap frameBlock)
  return d.proofs == flat.proofs && flat.proofs == frames.proofs &&
    d.sequents == frames.sequents && d.graph.terms == frames.graph.terms).getD false

def refusals : Bool := (do
  let f : Fixture ← fixture
  let out : Run ← f.code.foldlM (audit f.allowed) ⟨f.initial,#[]⟩
  let d ← expand out.actual.graph
  let axioms ← f.allowed.toList.mapM fun t => do return (⟨∅,← term d t⟩ : Sequent)
  let fails (op : Primitive) (ps : List Id) :=
    (step f.allowed out.actual ⟨op,ps,("reject",0)⟩).isNone &&
    (do let issued ← ps.mapM (fun i => out.reference[i]?)
        let rq ← source d f.allowed op issued
        rq.check (fun proposition => proposition ∈ axioms)).isNone
  return fails (.axiom 1) [] && fails .trans [0,0] && fails .eqMp [7,3] &&
    fails (.inst [(f.q,f.p),(f.x,f.p)]) [7] && fails (.inst [(f.q,f.grantTerm)]) [7] &&
    fails (.beta f.alternateRedex) [] && fails (.abs (.global "F") f.fnType) [2] &&
    fails .mkComb [3,3] && fails .trans [999,3] &&
    (runFlat f.allowed #[] out.actual [⟨0,[],("unknown",0)⟩]).isNone &&
    (runFrames f.allowed out.actual [.enter (.refl f.p) ("open",0)]).isNone).getD false

/-- Two grants of precisely the same equation are distinct physical
authorities. A nested child frame supplies its result directly to its caller. -/
def grantAndFrameControls : Bool := (do
  let f : Fixture ← fixture
  let grants := #[f.p,f.p]
  let parent := ("frame",2)
  let a := ("frame",0)
  let b := ("frame",1)
  let tape := [Command.enter .deductAntisym parent, .enter (.axiom 0) a, .ret, .enter (.axiom 1) b, .ret, .ret]
  let got ← runFrames grants f.initial tape
  let flat ← runDAG grants f.initial [⟨.axiom 0,[],a⟩,⟨.axiom 1,[],b⟩,⟨.deductAntisym,[0,1],parent⟩]
  let root ← view got 2
  let origins : ProofNode ← got.proofs[2]?
  let readback ← observe (← expand got.graph) grants root
  return got.proofs == flat.proofs && origins.parents == [0,1] && root.grants == [0,1] &&
    readback.axioms.card == 1 && !accepts got 2 {root with grants := [0]}).getD false

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.Crosscheck

open Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.Crosscheck in
#eval show IO Unit from do
  for (label,ok) in [("14 complete source results",allSourceAgreement),("three issuing machines",threeRoutes),
      ("native and source refusals",refusals),("nested frames and physical grants",grantAndFrameControls)] do
    unless ok do throw (IO.userError ("native HOL control failed: " ++ label))
    IO.println ("checked " ++ label)

