module

public import Mettapedia.Validation.GSLT.ContextualMovement
public import Mettapedia.Validation.GSLT.SharedReceipt
public import Mettapedia.GSLT.Compilation.Correctness.Presentations.ProviderTables

/-!
# Rigid names in a movement receipt

An authored free object comes with its sort. Open the request over a
telescope containing exactly those objects, once per distinct typed name.
The witness uses the same telescope. Its own binders extend that context.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MovementParameters

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DependentJudgments
open IndCompiler.Contextual
open LbnfDecode (Decode)
open ContextualMovement (Piece Verified)
open MovementReceipt (natural endpoint)
export ProviderTables (Key free scalars sameKey freshNames openAt opened Parameters parameters
  query fact row isTable closedOperand installedProvider registered validateTables relation Basis)

variable (P : Program)

def premise (env : Parameters) (x : Atom) : Decode P.Claim := do
  let ⟨n,Γ,ns,body⟩ ← match x with
    | .expression [.symbol "scope",.expression (.symbol "sorts" :: sorts),p] =>
      MovementReceipt.enter P.root sorts env.context env.names p
    | _ => pure ⟨env.size,env.context,env.names,x⟩
  let localEnv : Parameters := ⟨n,Γ,ns⟩
  if let .expression (.symbol "relation" :: .grounded (.string name) :: sorts :: values) := body then
    return ← fact P localEnv name sorts (.expression (.symbol "tuple" :: values))
  let q ← match body with
    | .expression [.symbol "step",ss,l,r] => query P localEnv ss l (.symbol "~>") r
    | .expression [.symbol "prove",ss,l,op,r] => query P localEnv ss l op r
    | _ => throw "expected a local movement hypothesis"
  MovementReceipt.form P.root q

/-- The caller supplies the rows of each table. A local extension may
weaken a supplied fact but cannot supply another tuple. -/
def weakenAt (env : Parameters) (supplied : P.Claim) : Decode P.Claim := do
  let ⟨n,_,[],.judgment c⟩ := supplied.val | throw "expected a relation fact"
  if h : n ≤ env.size then
    let shift : Assignment n env.size := fun i =>
      .var ⟨i.val + (env.size-n),by omega⟩
    MovementReceipt.form P.root ⟨env.size,env.context,[],.judgment (c.atSub shift)⟩
  else throw "fact used outside its context"

def enterAt (env : Parameters) (sorts : List Atom) (body : Atom) :
    Decode (Parameters × Atom) := do
  let ⟨n,Γ,ns,x⟩ ← MovementReceipt.enter P.root sorts env.context env.names body
  return (⟨n,Γ,ns⟩,x)

def tableScopes : Atom → List (List Atom × Atom)
  | .expression [.symbol "scope",.expression (.symbol "sorts" :: sorts),body] =>
    (sorts,body) :: tableScopes body
  | .expression xs => xs.flatMap tableScopes
  | _ => []

def underBinders (env : Parameters) (facts : Basis P) (proof : Atom) : Decode (Basis P) := do
  if facts.isEmpty then return []
  let scopes ← (tableScopes proof).mapM fun (sorts,body) => do
    let (here,_) ← enterAt P env sorts body
    facts.mapM fun (k,h) => do return (k,← weakenAt P here h)
  return scopes.flatten

/-- The caller, or the weakening of a supplied table row under
new binders, is the only source of assumption lines. The final rule
checker receives the same list of permissions. -/
def supplied (basis : Basis P) (here : Parameters) (p : Atom) :
    Decode (Option (Piece P)) := do
  if let .expression [.symbol "fact",.grounded (.string name),t,xs] := p then
    let f ← fact P here name t xs
    unless basis.any (fun (_,r) => decide (r = f) ||
        (r.val.depth < here.size && ContextualMovement.factUnder P r.val f.val)) do
      throw "tuple absent from the input table"
    return some (f,[(f,none)])
  return (basis.lookup p).map fun h => (h,[(h,none)])

def descend (env : Parameters) (basis : Basis P) : Nat → Parameters → Atom → Decode (Piece P)
  | 0,_,_ => throw "incomplete movement"
  | fuel+1,_,.expression [.symbol "scope",.expression (.symbol "sorts" :: sorts),body] => do
    let (here,p) ← enterAt P env sorts body
    ContextualMovement.atScope P (descend env basis fuel here) here.context here.names p
  | fuel+1,here,p => do
    if let some permission ← supplied P basis here p then return permission
    ContextualMovement.atScope P (descend env basis fuel here) here.context here.names p

def prepare (env : Parameters) (request proof : Atom) (basis : Basis P) :
    Decode (Motion.Query P.root × Piece P) := do
  let .expression [.symbol "prove",sorts,x,op,y] := request
    | throw "expected a movement request"
  let expected ← query P env sorts x op y
  let run := fun term => descend P env basis (MovementReceipt.height term) env term
  let piece ← match proof with
    | .expression [.symbol "derivation",.expression [.symbol "computed",s,i,body]] =>
      MovementReceipt.computed P.root run s i body
    | .expression (.symbol "witness" :: _) =>
      run (.expression [.symbol "prove",sorts,x,op,y,proof])
    | _ => throw "expected a movement certificate"
  return (expected,piece)

def proposal (request evidence : Atom) : Decode (Motion.Query P.root × Piece P) := do
  let keys := freshNames P.root request
  let env ← parameters P keys
  prepare P env (← opened P.root keys 0 request) (← opened P.root keys 0 evidence) []

structure OpenProof where
  hypotheses : List P.Claim
  claim : P.Claim
  lines : List (ContextualMovement.Line P)
  accepted : RuleExecution.accepts P.system P.read hypotheses claim lines

/- The wire table gives each term a number. In an unscoped graph,
a step referenced by several parents can be checked once. Keep its
typed claim, not a copy of every line beneath it. The integer below
is introduced here alone. SharedReceipt.expand reads integer references
as addresses and never decodes one into an integer-valued atom. -/
def priorStep (env : Parameters) (basis : Basis P)
    (steps : Array (Atom × P.Claim)) (a : Atom) : Decode (Piece P) := do
  let row := match a with
    | .expression [.symbol "prove",s,x,.symbol "~>",y,v] =>
      Atom.expression [.symbol "step",s,x,y,v]
    | use => use
  if let .expression [.symbol "step",_,_,_,.grounded (.int i)] := row then
    let some (wire,claim) := steps[i.toNat]? | throw "no preceding step"
    unless row == wire do throw "the shared step has other fields"
    return (claim,[])
  descend P env basis (MovementReceipt.height a) env a

/-- Only use the single-scope pass where every step sees the same
parameters. A scope row requires the ordinary recursive scope reader. -/
def oneScope : Atom → Bool
  | .expression (.symbol "terms" :: nodes) =>
    nodes.all fun
      | .expression (.symbol "app" :: .grounded (.string hd) :: _) =>
        [",","step","rewrite","premises","witness","at","sorts"].contains hd
      | .grounded (.string _) => true
      | _ => false
  | _ => false

def sharedSteps (keys : List Key) (env : Parameters) (goal : Atom)
    (basis : Basis P) (entries root : Atom) : Decode (Motion.Query P.root × Piece P) := do
  let .expression (.symbol "terms" :: nodes) := entries | throw "expected a term table"
  let .expression [.symbol "prove",sorts,x,.symbol "~>",y] := goal
    | throw "expected a single firing"
  let expected ← query P env sorts x (.symbol "~>") y
  let mut terms : SharedReceipt.Terms := #[]
  let mut steps : Array (Atom × P.Claim) := #[]
  let mut reverse := []
  for node in nodes do
    let raw ← SharedReceipt.expand terms node
    if let .expression [.symbol "step",s,u,v,.expression (.symbol "witness" :: _)] := raw then
      let here ← opened P.root keys 0 raw
      let (claim,lines) ← ContextualMovement.atScope P (priorStep P env basis steps)
        env.context env.names here
      let ref := Atom.expression [.symbol "step",s,u,v,.grounded (.int steps.size)]
      steps := steps.push (← opened P.root keys 0 ref,claim)
      terms := terms.push ref
      reverse := lines.reverse ++ reverse
    else
      terms := terms.push raw
  unless (← natural root) == terms.size do throw "the shared proof must finish at its root"
  let body ← opened P.root keys 0 (← SharedReceipt.resolve terms root)
  let .expression (.symbol "witness" :: _) := body | throw "missing root witness"
  let (claim,lines) ← ContextualMovement.atScope P (priorStep P env basis steps)
    env.context env.names (.expression [.symbol "step",sorts,x,y,body])
  return (expected,claim,reverse.reverse ++ lines)

abbrev DerivationReader :=
  List Key → Parameters → Atom → Basis P → List Atom → Decode (Motion.Query P.root × Piece P)

/-- All permissions come from the question or its input tables. Writing
a fact into the proof alone cannot add an assumption. -/
def checkWith (reader : Option (DerivationReader P)) (tables : List Atom)
    (request evidence : Atom) : Decode (OpenProof P) := do
  let keys := freshNames P.root (.expression (request :: tables))
  let env ← parameters P keys
  let (locals,rootGoal) ← match ← opened P.root keys 0 request with
    | .expression [.symbol "under",.expression (.symbol "premises" :: ps),body] =>
      pure (ps,body)
    | .expression [.symbol "under",.expression [.symbol "schematic",
          .expression (.symbol "parameters" :: params),.expression (.symbol "premises" :: ps)],body] => do
      -- These names restrict the substitutions available to a rule image.
      -- They grant no assumption lines, and never shift premise positions.
      unless params.all (fun v => (MovementReceipt.freeText v).isSome) do
        throw "expected a schematic parameter name"
      pure (ps,body)
    | .expression (.symbol "under" :: _) => throw "malformed premise context"
    | body => pure ([],body)
  let (here,goal) ← match rootGoal with
    | .expression [.symbol "scope",.expression (.symbol "sorts" :: sorts),body] =>
      enterAt P env sorts body
    | body => pure (env,body)
  let hyps ← locals.zipIdx.mapM fun (v,i) => do
    let label := Atom.expression [.symbol "hypothesis",.grounded (.int (i+1))]
    return (label,← premise P env v)
  let openedTables ← tables.mapM (opened P.root keys 0)
  validateTables P openedTables
  let facts ← openedTables.mapM (relation P env)
  let read := fun wire => do
    let proof ← opened P.root keys (here.size - env.size) wire
    let basis := hyps ++ facts.flatten ++ (← underBinders P here facts.flatten proof)
    prepare P here goal proof basis
  let (q,w) ← match evidence with
    | .expression [.symbol "derivation",.expression [.symbol "computed",_,_,_]] => read evidence
    | .expression (.symbol "derivation" :: nodes) =>
      let some run := reader | throw "this proof needs the ordered judgment reader"
      run keys here goal (hyps ++ facts.flatten) nodes
    | .expression [.symbol "shared",entries,root] => do
      let step := match goal with
        | .expression [.symbol "prove",_,_,.symbol "~>",_] => true
        | _ => false
      if here.size == env.size && step && oneScope entries then
        sharedSteps P keys here goal (hyps ++ facts.flatten) entries root
      else
        let ts ← SharedReceipt.table entries
        unless (← natural root) == ts.size do throw "the shared proof must finish at its root"
        read (← SharedReceipt.resolve ts root)
    | _ => read evidence
  unless q = w.1.val do throw "the certificate proves another conditional question"
  -- An implicit hole can enter a binding field before its first
  -- explicit scoped premise. Authorize only lifts of the input rows.
  let extra := w.2.filterMap fun (claim,line) =>
    if line.isNone && env.size < claim.val.depth &&
        facts.flatten.any (fun (_,f) => ContextualMovement.factUnder P f.val claim.val) then
      some claim
    else none
  let assumptions := (hyps ++ facts.flatten).map Prod.snd ++ extra.eraseDups
  if ok : ContextualMovement.indexed P assumptions w.1 w.2 then
    return ⟨assumptions,w.1,w.2,(ContextualMovement.indexed_eq P assumptions w.1 w.2) ▸ ok⟩
  else throw "local premises do not support this result"

def checkUnder (tables : List Atom) (request evidence : Atom) : Decode (OpenProof P) :=
  checkWith P none tables request evidence

def check (request evidence : Atom) : Decode (Verified P) := do
  let (q,w) ← proposal P request evidence
  ContextualMovement.check P q w

/-- Check the displayed canonical object at the requested type. This
case admits changes of binder spelling. Conversion by a law requires
its own certificate. -/
def canonical (request answer : Atom) : Decode Unit := do
  let keys := freshNames P.root request
  let env ← parameters P keys
  let .expression [.symbol "canonical",sort,subject] ← opened P.root keys 0 request
    | throw "expected a canonical object request"
  let .expression [.symbol "canonical-value",result] ← opened P.root keys 0 answer
    | throw "expected the canonical value"
  let a ← MovementReceipt.typeOf P.root env.size env.names sort
  let (_,u) ← endpoint P.root env.context env.names a subject
  let (_,v) ← endpoint P.root env.context env.names a result
  unless u = v do throw "the canonical object changed"

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

theorem executes {request evidence : Atom} {v : Verified P} (ok : check P request evidence = .ok v) :
    proposal P request evidence = .ok (ContextualMovement.entry P v) ∧
    (∃ n, P.code.issue ([],v.claim) n = some v.lines) ∧
    RuleExecution.proves P.system X a prior [] v.claim ∧
    P.consequence (fun _ => False) v.claim.val := by
  unfold check at ok
  obtain ⟨⟨q,w⟩,seen,verified⟩ := SortReadback.bind_ok ok
  have same := ContextualMovement.checked_entry P (q := q) (p := w) verified
  have run := (P.executes X a prior [] v.claim).mp ⟨v.lines,v.accepted⟩
  exact ⟨seen.trans (congrArg Except.ok same),(P.code.issued _ _).mpr v.accepted,run,
    (P.derives_iff _ _).mp ((RuleExecution.closed _ X a prior _).mp run)⟩

theorem under_executes (p : OpenProof P) :
    (∃ n, P.code.issue (p.hypotheses,p.claim) n = some p.lines) ∧
    RuleExecution.proves P.system X a prior p.hypotheses p.claim ∧
    P.consequence (· ∈ p.hypotheses) p.claim.val := by
  have runs := (P.executes X a prior p.hypotheses p.claim).mp ⟨p.lines,p.accepted⟩
  exact ⟨(P.code.issued _ _).mpr p.accepted,runs,
    (P.run_iff X a prior p.hypotheses p.claim).mp runs⟩

#print axioms under_executes
#print axioms executes

end Mettapedia.Validation.GSLT.MovementParameters
