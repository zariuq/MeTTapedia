module

public import Mettapedia.GSLT.Compilation.Correctness.LocalReplies
public import Mettapedia.GSLT.Compilation.Correctness.GuardOperands
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation

/-!
# Reading movement claims in dependent inference rules

An unannotated endpoint needs a type. The reader can synthesize one
from the declared operations or use a proposal supplied at this site.
The formation check verifies the proposal after opening the rule in its
own telescope. Every application checks the instantiated types again.

An equation or an inequality has one type. Both operands must check
at that type, including whatever conversion the second operand needs.
A step or a path has two types, one for each endpoint.

A parameter that stands only inside a test on a collection is a vector in
the telescope of the rule. The body of the test is read with one more
variable for it, whose value is the entry for the current member.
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

/-- The names in scope. Around some places of a parameter there are tests
that still have to be opened before it denotes one value. -/
structure Scope (n : Nat) where
  context : Context n
  names : Names n
  types : Names n
  tests : String → Nat

def Scope.bind (s : Scope n) (x : Option String) (a : Term n) : Scope (n+1) :=
  ⟨s.context.snoc a,DependentBinders.push s.names x,DependentBinders.push s.types x,
    fun y => if x = some y then 0 else s.tests y⟩

/-- Inside a test, `y` is the value that belongs to the member. -/
def Scope.value (s : Scope n) (y : String) (a : Term n) : Scope (n+1) :=
  {s.bind (some y) a with tests := fun z => if z = y then s.tests y - 1 else s.tests z}

def Scope.sort (s : Scope n) (a : TypeExpr) : Option (Term n) := do
  let term ← (JudgmentTelescopes.simple a).toOption
  DependentSignatures.read DependentFormation.Standard.defaults.projections s.types term

/-- A captured collection is applied to the slots of its own premise, or
to those slots of the test around it that its name carries. Other variables
of the same type do not supply a slot. For a dependent body the remaining
sort is instantiated at each visit. -/
def Scope.atCollection (s : Scope n) (slots : List Nat) : Nat → Nat → Term n → Term n →
    Option (Term n × Mettapedia.OSLF.MeTTaIL.Syntax.CollType × Term n)
  | fuel+1,j,x,.pi domain body => do
    let some (.var i) := s.names (scopeSlot (slots[j]?.getD j)) | none
    guard (s.context.lookup i = domain)
    s.atCollection slots fuel (j+1) (.app x (.var i)) (inst0 (.var i) body)
  | _,_,x,t => do
    let (k,a) ← collElement? t
    return (x,k,a)

/-- A quantified collection is a scoped parameter of the clause. Its
element type is fixed by that slot, including any earlier indices. -/
def Scope.collection (s : Scope n) (x : String) :
    Option (Term n × Mettapedia.OSLF.MeTTaIL.Syntax.CollType × Term n) := do
  let (y,slots) := LocalReplies.slotsOf x
  let some (.var i) := s.names y | none
  s.atCollection slots n 0 (.var i) (s.context.lookup i)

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

/-- When both endpoints are literal collections there is no enclosing
constructor to supply the element type. A typed rest or a member of
either side can supply it. Formation still checks every member. -/
def collectionHint (s : Scope n) : Pattern → Option (Term n)
  | .collection k xs rest => do
    if let some tail := rest then
      if let some (_,j,a) := s.collection tail then
        if k == j then return ConstructorNames.collTy k a
    let x ← xs.findSome? (expression e s.names)
    return ConstructorNames.collTy k (← guess s.context x)
  | _ => none

/-- A collection literal at a root has no enclosing field to supply
its element type. Prefer each endpoint's own reading, then try the
other endpoint's type as a hint. Formation still checks both terms. -/
def operands (s : Scope n) (x y : Pattern) : Option (Term n × Term n) :=
  match expression e s.names x, expression e s.names y with
  | some l,some r => some (l,r)
  | some l,none => return (l,← expressionAt e (guess s.context l) s.names y)
  | none,some r => return (← expressionAt e (guess s.context r) s.names x,r)
  | none,none => do
    let ty ← collectionHint e guess s x <|> collectionHint e guess s y
    return (← expressionAt e (some ty) s.names x, ← expressionAt e (some ty) s.names y)

theorem operands_preserved (s : Scope n) {x y : Pattern} {l r : Term n}
    (left : expression e s.names x = some l) (right : expression e s.names y = some r) :
    operands e guess s x y = some (l,r) := by
  rw [operands,left,right]

/-- A collection literal, in particular one ending in a rest, obtains
its element type from the corresponding side of the comparison. -/
def comparedTerm (s : Scope n) (ty : Option TypeExpr) (p : Pattern) : Option (Term n) :=
  expressionAt e (ty.bind s.sort) s.names p

/-- Read the same pair of endpoints in a premise and in a conclusion.
An annotated step can have a different type on each side. In the
absence of annotations an empty collection can obtain its type from
the other side, or from the declared type of its rest. -/
def comparePatterns (s : Scope n) (k : Judgments.Claim) (ends : Option (TypeExpr × TypeExpr))
    (x y : Pattern) : Option (Goal sig n) := do
  match ends with
  | none =>
    let (a,b) ← operands e guess s x y
    comparison sig guess s k none a b
  | some (a,b) =>
    comparison sig guess s k (some (a,b))
      (← comparedTerm e s (some a) x) (← comparedTerm e s (some b) y)

/-- Anonymous slots are written nearest first. The outermost one
is introduced first, just as when the inner scopes have names. -/
def below (k : Judgments.Claim) (ends : Option (TypeExpr × TypeExpr))
    (x y : Pattern) : List TypeExpr → {n : Nat} → Scope n → Option (Branch sig n)
  | [],_,s => do
    let a ← comparePatterns e sig guess s k ends x y
    return Guard.ask a
  | a :: rest,_,s => do
    let domain ← s.sort a
    return fresh domain (← below k ends x y rest (s.bind none domain))

/-- Read the body of a test with one more variable for each of these
parameters. At a member each of them is its entry at the same place. -/
def perMember : List String → {n : Nat} → Scope n →
    ({k : Nat} → Scope k → Option (Branch sig k)) → Option (Nat → Branch sig n)
  | [],_,s,read => do
    let b ← read s
    return fun _ => b
  | y :: ys,_,s,read => do
    let some (.var i) := s.names y | none
    let (.vec,a) ← collElement? (s.context.lookup i) | none
    let b ← perMember ys (s.value y a) read
    return fun j => entry a (.var i) j (b j)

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
    return Guard.ask (.absent ⟨← guess s.context v,v⟩ ⟨← guess s.context t,t⟩)
  | .each c x p => do
    let (xs,k,a) ← s.collection c
    let ys := (LocalReplies.inside c x p).filter (0 < s.tests ·)
    return eachApplied k a xs (← perMember sig ys (s.bind (some x) a) fun s => premise s p)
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
  localSorts : JudgmentTelescopes.LocalSorts := []

/-- The parameters of a clause, each with the number of tests around it. -/
def Clause.scope (c : Clause) (p : Environment) : Scope p.size :=
  ⟨p.context,p.names,localTypes p.sorts c.localSorts,fun y =>
    if c.arguments.any (·.name == y) then LocalReplies.level c.outcome c.premises y else 0⟩

def outcome (m : MovementTelescopes.Movement) : ParametricDecode.Goal :=
  (if m.producesEquation then ParametricDecode.Goal.equation else .rewriting) m.left m.right

/-- The type of a parameter as the context gives it. -/
def domain (t : TypeExpr ⊕ InductiveSyntax.Term) : Option InductiveSyntax.Term :=
  t.elim (fun a => (JudgmentTelescopes.valueType a).toOption) some

/-- A parameter with a value for each member of a test is a vector in the
telescope of the rule. -/
def argument (m : MovementTelescopes.Movement) (x : String)
    (t : TypeExpr ⊕ InductiveSyntax.Term) : Option ContextualOperationDeclarations.Argument := do
  return ⟨x,[],LocalReplies.vectors (LocalReplies.level (outcome m) m.premises x) (← domain t)⟩

@[simp] def Clause.ofInference (r : JudgmentTelescopes.Rule) : Clause :=
  ⟨r.arguments,r.premises.map JudgmentFormation.premise,.judgment r.conclusion,r.localSorts⟩

def clause : Statement → Option Clause
  | .inference r => some (.ofInference r)
  | .movement m => do
    return ⟨← m.context.mapM fun (x,t) => argument m x t,m.premises,outcome m,m.localSorts⟩

def result (s : Scope n) : ParametricDecode.Goal → Option (Goal sig n)
  | .judgment c => return .judgment (← readCall e sig s.names c)
  | .rewriting x y => comparePatterns e sig guess s (.holds .step) none x y
  | .equation x y => comparePatterns e sig guess s (.holds .equation) none x y

def openClause (r : Site) : Option (Scheme sig) := do
  let c ← clause r.statement
  let p ← parameters e c.arguments
  let s := c.scope p
  return ⟨p.size,p.context,← premises e sig guess s c.premises,← result e sig guess s c.outcome⟩

def lower (r : Site) : Option (Scheme sig) := do
  let current ← e.atPosition (some r.afterObjects)
  openClause current sig guess r

theorem written {site : Site} {r : Scheme sig} (ok : lower e sig guess site = some r) :
    ∃ current, e.atPosition (some site.afterObjects) = some current ∧
    ∃ c p, clause site.statement = some c ∧ parameters current c.arguments = some p ∧
      ∃ ps g, premises current sig guess (c.scope p) c.premises = some ps ∧
        result current sig guess (c.scope p) c.outcome = some g ∧
        ⟨p.size,p.context,ps,g⟩ = r := by
  simp only [lower,openClause,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨current,active,c,src,p,scope,ps,hps,g,hg,made⟩ := ok
  exact ⟨current,active,c,p,src,scope,ps,g,hps,hg,made⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
