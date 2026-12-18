module

public import Mettapedia.GSLT.Compilation.Correctness.DependentBranches
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes

/-!
# Reading movement claims in dependent inference rules

An unannotated endpoint needs a type. The reader can synthesize one
from the declared operations or use a proposal supplied at this site.
The formation check verifies the proposal after opening the rule in its
own telescope. Every application checks the instantiated types again.

An equation or an inequality has one type. Both operands must check
at that type, including whatever conversion the second operand needs.
A step or a path has two types, one for each endpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open ParametricDecode (Hypothesis)
open MovementTelescopes (Site Statement)

abbrev Suggestions := {n : Nat} → Context n → Term n → Option (Term n)

def synthesize (e : Entry) (fuel : Nat) : Suggestions := fun Γ t =>
  (FormationSensitiveElaboration.synth (rules e)
    DependentFormation.Standard.choices fuel Γ t).map (·.type)

structure Scope (n : Nat) where
  context : Context n
  names : Names n
  types : Names n

def Scope.bind (s : Scope n) (x : Option String) (a : Term n) : Scope (n+1) :=
  ⟨s.context.snoc a,DependentBinders.push s.names x,DependentBinders.push s.types x⟩

def Scope.sort (s : Scope n) (a : TypeExpr) : Option (Term n) := do
  let term ← (JudgmentTelescopes.simple a).toOption
  DependentSignatures.read DependentFormation.Standard.defaults.projections s.types term

/-- A quantified collection is a scoped parameter of the clause. Its
element type is fixed by that slot, including any earlier indices. -/
def Scope.collection (s : Scope n) (x : String) :
    Option (Term n × Mettapedia.OSLF.MeTTaIL.Syntax.CollType × Term n) := do
  let some (.var i) := s.names x | none
  let (k,a) ← collElement? (s.context.lookup i)
  return (.var i,k,a)

variable (e : Entry) (sig : Signature) (guess : Suggestions)

def comparison (s : Scope n) (k : Judgments.Claim) (ends : Option (TypeExpr × TypeExpr))
    (x y : Term n) : Option (Goal sig n) := do
  match k with
  | .holds .equation | .apart =>
    let a ← match ends with
      | none => guess s.context x <|> guess s.context y
      | some (a,b) => do
        let l ← s.sort a
        let r ← s.sort b
        guard (l = r)
        pure l
    return if k = .apart then .apart a x y else .equation a x y
  | .holds .step | .path =>
    let (a,b) ← match ends with
      | none => do pure (← guess s.context x,← guess s.context y)
      | some (a,b) => do pure (← s.sort a,← s.sort b)
    return if k = .path then .path ⟨a,x⟩ ⟨b,y⟩ else .step ⟨a,x⟩ ⟨b,y⟩

/-- Anonymous slots are written nearest first. The outermost one
is introduced first, just as when the inner scopes have names. -/
def below (k : Judgments.Claim) (ends : Option (TypeExpr × TypeExpr))
    (x y : Pattern) : List TypeExpr → {n : Nat} → Scope n → Option (Branch sig n)
  | [],_,s => do
    let a ← comparison sig guess s k ends (← expression e s.names x) (← expression e s.names y)
    return one a
  | a :: rest,_,s => do
    let domain ← s.sort a
    return fresh domain (← below k ends x y rest (s.bind none domain))

mutual
def premise {n : Nat} (s : Scope n) : Hypothesis TypeExpr → Option (Branch sig n)
  | .call fact => return one (.judgment (← readCall e sig s.names fact))
  | .assuming h body => do
    let fact ← readCall e sig s.names h
    return assuming fact (← premises s body)
  | .fresh x a body => do
    let domain ← s.sort a
    return fresh domain (← premises (s.bind (some x) domain) body)
  | .proving k bs ends x y => below e sig guess k ends x y bs.reverse s
  | .absent x term => do
    let v ← s.names x
    let t ← expression e s.names term
    return one (.absent ⟨← guess s.context v,v⟩ ⟨← guess s.context t,t⟩)
  | .each c x p => do
    let (xs,k,a) ← s.collection c
    return each k a xs (← premise (s.bind (some x) a) p)
termination_by structural p => p

def premises {n : Nat} (s : Scope n) : List (Hypothesis TypeExpr) → Option (Branch sig n)
  | [] => some (together [])
  | p :: ps => return together [← premise s p,← premises s ps]
termination_by structural ps => ps
end

structure Clause where
  arguments : List ContextualOperationDeclarations.Argument
  premises : List (Hypothesis TypeExpr)
  outcome : ParametricDecode.Goal

def clause : Statement → Option Clause
  | .inference r =>
    some ⟨r.arguments,r.premises.map JudgmentFormation.premise,.judgment r.conclusion⟩
  | .movement m => do
    let args ← m.context.mapM fun (x,t) => (JudgmentTelescopes.ordinary x t).toOption
    return ⟨args,m.premises,m.rule.goal⟩

def result (s : Scope n) : ParametricDecode.Goal → Option (Goal sig n)
  | .judgment c => return .judgment (← readCall e sig s.names c)
  | .rewriting x y => do
    comparison sig guess s (.holds .step) none
      (← expression e s.names x) (← expression e s.names y)
  | .equation x y => do
    comparison sig guess s (.holds .equation) none
      (← expression e s.names x) (← expression e s.names y)

def openClause (r : Site) : Option (Scheme sig) := do
  let c ← clause r.statement
  let p ← parameters e c.arguments
  let s : Scope p.size := ⟨p.context,p.names,p.sorts⟩
  return ⟨p.size,p.context,← premises e sig guess s c.premises,← result e sig guess s c.outcome⟩

def lower (r : Site) : Option (Scheme sig) := do
  let current ← e.atPosition (some r.afterObjects)
  openClause current sig guess r

theorem written {site : Site} {r : Scheme sig} (ok : lower e sig guess site = some r) :
    ∃ current, e.atPosition (some site.afterObjects) = some current ∧
    ∃ c p, clause site.statement = some c ∧ parameters current c.arguments = some p ∧
      ∃ ps g, premises current sig guess ⟨p.context,p.names,p.sorts⟩ c.premises = some ps ∧
        result current sig guess ⟨p.context,p.names,p.sorts⟩ c.outcome = some g ∧
        r = ⟨p.size,p.context,ps,g⟩ := by
  simp only [lower,openClause,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨current,active,c,src,p,scope,ps,hps,g,hg,rfl⟩ := ok
  exact ⟨current,active,c,p,src,scope,ps,g,hps,hg,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.written
