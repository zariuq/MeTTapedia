module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode
public import Mettapedia.GSLT.LanguageDef.SortUnification
public import Mettapedia.GSLT.LanguageDef.SortExtension

/-!
# Inferring the sort arguments of occurrences

The parameters bound at a declaration are rigid in its body. A use of a
constructor or judgment introduces fresh sort variables local to that use.
A rule contributes one finite conjunction of sort equations, so information
from its conclusion or surrounding context can also determine a nullary
constructor's type.

The relative order of declarations has no bearing on the answer. Names
must identify a single declaration. Binders are resolved before inference,
and their argument positions require actual abstractions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern CollType)
open ParametricDecode (Declarations Hypothesis Goal)
open Parametric.Unification

/-- The inferred arguments are attached to a particular use, so two
applications of the same constructor can carry unrelated instances. -/
structure Use (S : Type) where
  label : String
  arguments : List (String × S)
  deriving DecidableEq

structure Problem (H : Sorts) (V : Type) where
  next : Nat := 0
  constraints : System H V := []
  uses : List (Use (Open H V)) := []
  transitions : System H V := []
  operations : List (Use (Open H V)) := []
  occurrences : List (String × List (Open H V)) := []
  objectScopes : List (String × List (Open H V)) := []
  sourceScopes : List (String × List (Open H V)) := []
  openings : List (String × List (Open H V)) := []
  tails : ParametricDecode.Remainders := none

abbrev Check (H : Sorts) (V : Type) := StateT (Problem H V) (Except String)

variable {H : Sorts} {V : Type}

def assignment (ts : List (Ty H V)) : Assignment H V :=
  fun i => (ts[i]?).elim (Ty.param (.inr i)) rigid

def fresh : Check H V (Open H V) := do
  let i := (← get).next
  modify fun s => {s with next := i + 1}
  return .param (.inr i)

def require (x y : Open H V) : Check H V Unit :=
  modify fun s => {s with constraints := (x,y) :: s.constraints}

/-- A root transition may change sort. Replacing the contents of a fixed
hole requires both terms to inhabit its sort. -/
inductive Position where
  | root
  | sameSort
  deriving DecidableEq

def transition (x y : Open H V) : Check H V Unit :=
  modify fun s => {s with transitions := (x,y) :: s.transitions}

/-- Only unresolved endpoints can draw information from their opposite
endpoint. This decision uses the full set of compulsory constraints. -/
def needsSort (σ : Assignment H V) (p : Open H V × Open H V) : Bool :=
  (close? (apply σ p.1)).isNone || (close? (apply σ p.2)).isNone

def Problem.atPosition [DecidableEq V] (p : Problem H V) (where_ : Position) : Problem H V :=
  let same := match where_ with
    | .sameSort => p.transitions
    | .root =>
      if p.transitions.isEmpty then [] else
        match solve p.constraints with
        | none => []
        | some σ => p.transitions.filter (needsSort σ)
  {p with constraints := same ++ p.constraints}

theorem no_transitions [DecidableEq V] (p : Problem H V) (empty : p.transitions = [])
    (where_ : Position) : p.atPosition where_ = p := by
  cases p
  simp only at empty
  subst_vars
  cases where_ <;> rfl

theorem determined_endpoints {σ : Assignment H V} {p q : Open H V} {a b : Ty H V}
    (left : close? (apply σ p) = some a) (right : close? (apply σ q) = some b) :
    needsSort σ (p,q) = false := by simp [needsSort,left,right]

def arguments {F : Type → Type} (label : String) (s : Scheme H F) (operation := false) :
    Check H V (Parameter s.names → Open H V) := do
  let base := (← get).next
  let assignment : Parameter s.names → Open H V :=
    fun x => .param (.inr (base + s.names.idxOf x.val))
  let record := Use.mk label (s.names.attach.map (fun x => (x.val, assignment x)))
  modify fun st => {st with
    next := base + s.names.length
    uses := record :: st.uses
    operations := if operation then record :: st.operations else st.operations}
  return assignment

/-- The free context is indexed by names. The bound context is indexed by
distance to the binder. -/
structure Context (H : Sorts) (V : Type) where
  declarations : Declarations H
  free : List (String × Open H V)
  bound : List (Open H V) := []
  objectDepth : Nat := 0
  localNames : List String := []

def lookup (Γ : Context H V) (x : String) : Option (Open H V) :=
  (Γ.free.find? (fun p => p.1 == x)).map Prod.snd

/- Local hypotheses, members and fresh parameters are fenced off
from implicit dependencies. Only actual object binders can supply a
dependency of an unannotated formal. -/
def noteScope (Γ : Context H V) (x : String) : Check H V Unit := do
  unless Γ.localNames.contains x do
    modify fun p => {p with objectScopes := (x,Γ.bound.take Γ.objectDepth) :: p.objectScopes}

def visit (Γ : Context H V) (x : String) : Check H V Unit := do
  noteScope Γ x
  modify fun p => {p with occurrences := (x,Γ.bound) :: p.occurrences}

def unique {S : Type} (label : String) (entries : List S) : Check H V S :=
  match entries with
  | [d] => pure d
  | [] => throw s!"undeclared symbol {label}"
  | _ => throw s!"ambiguous declaration {label}"

/-- Binders in the telescope are listed innermost first. -/
def fieldSort (p : Field (Open H V)) : Open H V :=
  p.binders.foldl (fun tail slot => Ty.arrow slot.2 tail) p.body

def hasBinders : Nat → Pattern → Bool
  | 0, _ => true
  | n+1, .lambda _ b => hasBinders n b
  | _, _ => false

def checkFields (label : String) (ps : List (Field (Open H V)))
    (args : List Pattern) (types : List (Open H V)) : Check H V Unit := do
  unless ps.length = args.length && ps.length = types.length do
    throw s!"{label} expects {ps.length} arguments"
  for p in ps, a in args, t in types do
    unless hasBinders p.binders.length a do throw s!"{label} requires a binder in {p.name}"
    require (fieldSort p) t

def constructor (Γ : Context H V) (label : String) (operation := false) : Check H V (Constructor (Open H V)) := do
  let s ← unique label (Γ.declarations.constructors.filter (fun c => c.body.label == label))
  let σ ← arguments label s operation
  return s.body.map (Ty.subst σ)

def application (ts : List (Open H V)) : Check H V (Open H V) := do
  let fn :: args := ts | throw "missing formal"
  let result ← fresh
  require fn (args.foldr Ty.arrow result)
  return result

/-- A supplied argument opens the indicated body, so disagreement
between its sort and the captured binder must not silently shorten the
implicit telescope. Ordinary, unapplied variables still admit weakening. -/
def bodyName : Pattern → Option String
  | .fvar x => some x
  | .lambda _ t | .multiLambda _ _ t | .subst t _ => bodyName t
  | .apply op (f :: _) => if op == Pattern.evalHead then bodyName f else none
  | _ => none
termination_by structural t => t

def noteOpening (start : Nat) (body : Pattern) : Check H V Unit := do
  if let some x := bodyName body then
    let recent := (← get).objectScopes.reverse.drop start
    if let some scope := recent.lookup x then
      modify fun p => {p with openings := (x,scope) :: p.openings}

/-- The declaration fixes a positional binder telescope. Where a
formal also appears below more binders, its outer binders occupy the
common suffix. No comparison depends on their display names. -/
def Problem.openingEquations (p : Problem H V) : System H V :=
  p.openings.flatMap fun input =>
    p.objectScopes.flatMap fun site =>
      if input.1 = site.1 && input.2.length ≤ site.2.length
      then input.2.reverse.zip site.2.reverse
      else []

theorem Problem.opening_at {p : Problem H V} {x : String} {actual declared : List (Open H V)}
    (arg : (x,actual) ∈ p.openings) (site : (x,declared) ∈ p.objectScopes)
    (long : actual.length ≤ declared.length) :
    actual.reverse.zip declared.reverse ⊆ p.openingEquations := by
  intro pair h
  exact List.mem_flatMap.mpr ⟨_,arg,List.mem_flatMap.mpr ⟨_,site,by simpa [long] using h⟩⟩

mutual
/-- Inference for a pattern with its bound names resolved. Distinct
occurrences of one variable share the same sort. -/
def descend (tail : Context H V → String → Open H V → Check H V Unit)
    (Γ : Context H V) : Pattern → Check H V (Open H V)
  | .bvar i => do
    let some t := Γ.bound[i]? | throw s!"unbound index #{i}"
    return t
  | .fvar x =>
    match lookup Γ x with
    | some t => do visit Γ x; pure t
    | none => do
      let c ← constructor Γ x
      checkFields x c.fields [] []
      return c.result
  | .apply f args => do
    if f = Pattern.evalHead then
      let start := (← get).objectScopes.length
      let ts ← descendList tail Γ args
      match args with
      | .lambda _ body :: _ | .multiLambda _ _ body :: _ => noteOpening start body
      | _ => pure ()
      return ← application ts
    let c ← constructor Γ f true
    checkFields f c.fields args (← descendList tail Γ args)
    return c.result
  | .lambda _ body => do
    let a ← fresh
    let b ← descend tail {Γ with bound := a :: Γ.bound, objectDepth := Γ.objectDepth + 1} body
    return .arrow a b
  | .multiLambda n _ body => do
    let a ← fresh
    let b ← descend tail {Γ with bound := List.replicate n a ++ Γ.bound, objectDepth := Γ.objectDepth + n} body
    return .arrow a.multiBinder b
  | .subst body replacement => do
    let start := (← get).objectScopes.length
    let a ← fresh
    let result ← descend tail {Γ with bound := a :: Γ.bound, objectDepth := Γ.objectDepth + 1} body
    noteOpening start body
    require a (← descend tail Γ replacement)
    return result
  | .collection k elems rest => do
    let a ← fresh
    let ts ← descendList tail Γ elems
    for t in ts do require a t
    let result := Ty.collection k a
    if let some x := rest then tail Γ x result
    return result

termination_by structural p => p

def descendList (tail : Context H V → String → Open H V → Check H V Unit)
    (Γ : Context H V) : List Pattern → Check H V (List (Open H V))
  | [] => pure []
  | x :: xs => return (← descend tail Γ x) :: (← descendList tail Γ xs)
termination_by structural xs => xs
end

theorem descendList_mapM (tail : Context H V → String → Open H V → Check H V Unit)
    (Γ : Context H V) (xs : List Pattern) :
    descendList tail Γ xs = xs.mapM (descend tail Γ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [descendList,List.mapM_cons,ih]

/-- The arguments of a declared remainder are ordinary ground terms
at this position. They cannot introduce a second remainder. -/
def remainder (Γ : Context H V) (x : String) (result : Open H V) : Check H V Unit := do
  let some t := lookup Γ x | throw s!"undeclared collection remainder {x}"
  visit Γ x
  let (args,rest) ← ParametricDecode.Remainders.take x (← get).tails
  modify fun p => {p with tails := rest}
  let sorts ← args.mapM (descend (fun _ _ _ => throw "open argument of a remainder") Γ)
  require t (sorts.foldr Ty.arrow result)

def infer (Γ : Context H V) : Pattern → Check H V (Open H V) :=
  descend remainder Γ

def term (Γ : Context H V) (p : Pattern) : Check H V (Open H V) :=
  infer Γ (CoreReduction.bindNames [] p)

def call (Γ : Context H V) (j : Judgments.Call) : Check H V Unit := do
  let s ← unique j.head (Γ.declarations.judgments.filter (fun c => c.body.form.label == j.head))
  let σ ← arguments j.head s
  let fields := s.body.form.fields.map (Field.map (Ty.subst σ))
  checkFields j.head fields j.args (← j.args.mapM (term Γ))

def element? : Open H V → Option (Open H V)
  | ⟨.collection _ t, h⟩ => some ⟨t, by simpa only [SortExpr.formed] using h⟩
  | _ => none

mutual

def hypothesis (Γ : Context H V) : Hypothesis (Ty H V) → Check H V Unit
  | .call fact => call Γ fact
  | .fresh x a body => do
    let Γ' := { Γ with
      free := (x,rigid a) :: Γ.free
      bound := rigid a :: Γ.bound
      localNames := x :: Γ.localNames }
    hypotheses Γ' body
  | .assuming fact body => do
    call Γ fact
    hypotheses Γ body
  | .proving claim bs ends l r => do
    let localΓ := { Γ with bound := bs.map rigid ++ Γ.bound }
    let left ← term localΓ l
    let right ← term localΓ r
    match ends with
    | some (a,b) => require left (rigid a); require right (rigid b)
    | none => match claim with
      | .holds .step | .path => transition left right
      | .holds .equation | .apart => require left right
  | .absent x t => do
    -- An unbound left operand of # is a fixed name from the object language.
    if (lookup Γ x).isSome then noteScope Γ x
    let _ ← term Γ t
  | .each xs x p => do
    let some a := (lookup Γ xs).bind element? | throw s!"expected a collection named {xs}"
    noteScope Γ xs
    hypothesis { Γ with free := (x,a) :: Γ.free, localNames := x :: Γ.localNames } p
termination_by structural p => p

def hypotheses (Γ : Context H V) : List (Hypothesis (Ty H V)) → Check H V Unit
  | [] => pure ()
  | p :: ps => do hypothesis Γ p; hypotheses Γ ps
termination_by structural ps => ps

end

/-- A written argument is a rigid equation on a particular occurrence.
It never specializes another application of the same symbol. -/
def specialize (a : ParametricDecode.InstanceAt (Ty H V)) : Check H V Unit := do
  let ops := (← get).operations.reverse.filter (·.label == a.head)
  let some op := ops[a.occurrence]? | throw s!"missing occurrence of {a.head}"
  unless op.arguments.length = a.arguments.length do
    throw s!"{a.head} expects {op.arguments.length} sort arguments"
  for actual in op.arguments, declared in a.arguments do
    require actual.2 (rigid declared)

def ruleContext (d : Declarations H) (r : ParametricDecode.Rule (Ty H V)) : Context H V :=
  { declarations := d.signatureOnly, free := r.context.map (Prod.map id rigid) }

/-- Record the left-to-right binding occurrences of the matched side
alone. An equation has no privileged side. Its two sides contribute
to the same object scopes. -/
def initialIn (Γ : Context H V) (r : ParametricDecode.Rule (Ty H V)) : Check H V Unit := do
  hypotheses Γ r.hypotheses
  match r.goal with
  | .judgment goal => call Γ goal
  | .rewriting l r =>
    let before := (← get).objectScopes.length
    let left ← term Γ l
    modify fun p => {p with sourceScopes := p.objectScopes.reverse.drop before}
    transition left (← term Γ r)
  | .equation l r => require (← term Γ l) (← term Γ r)

def initial (d : Declarations H) (r : ParametricDecode.Rule (Ty H V)) : Check H V Unit :=
  initialIn (ruleContext d r) r

/-- The first variables of the problem stand for the missing context
entries in order. All occurrences of a name read the same variable,
including occurrences on opposite sides of a transition. Variables
allocated by the term and premise reader follow this prefix. -/
def collectWith (d : Declarations H) (r : ParametricDecode.Rule (Ty H V))
    (unknowns : List String) : Except String (Problem H V) := do
  let base := ruleContext d r
  let slots := unknowns.zipIdx.map fun (name,i) => (name,Ty.param (.inr i))
  let action : Check H V Unit := do
    if unknowns.isEmpty then initial d r
    else initialIn {base with free := base.free ++ slots} r
    for a in r.instances do specialize a
  let (_,p) ← action.run {next := unknowns.length, tails := r.tails}
  unless p.tails.consumed do throw "unused collection remainder"
  return {p with constraints := p.openingEquations ++ p.constraints}

def collect (d : Declarations H) (r : ParametricDecode.Rule (Ty H V)) :
    Except String (Problem H V) := collectWith d r []

def constraints [DecidableEq V] (d : Declarations H) (r : ParametricDecode.Rule (Ty H V))
    (position : Position := .root) : Except String (Problem H V) :=
  (collect d r).map (fun p => p.atPosition position)

/-- Inconsistent equations and a consistent but underdetermined instance
require different diagnostics. -/
inductive Result (H : Sorts) (V : Type) where
  | inconsistent
  | residual (holes : List Nat)
  | determined (uses : List (Use (Ty H V)))

def readUse (σ : Assignment H V) (u : Use (Open H V)) : Option (Use (Ty H V)) := do
  let fields ← u.arguments.mapM fun pair => do
    return (pair.1, ← close? (apply σ pair.2))
  return ⟨u.label,fields⟩

def Problem.resolve [DecidableEq V] (p : Problem H V) : Result H V :=
  match solve p.constraints with
  | none => .inconsistent
  | some σ =>
    let pending := (List.range p.next).filter (fun i => (close? (σ i)).isNone)
    match pending, p.uses.reverse.mapM (readUse σ) with
    | [], some uses => .determined uses
    | _, _ => .residual pending

theorem inconsistent_iff [DecidableEq V] (p : Problem H V) :
    p.resolve = .inconsistent ↔ ¬ ∃ σ, Solves σ p.constraints := by
  rw [← solve_iff]
  unfold Problem.resolve
  cases h : solve p.constraints with
  | none => simp
  | some σ =>
    simp only [Option.isSome_some]
    split <;> simp

/-- A reported complete instance has a solution fixing each allocated
parameter uniquely. -/
theorem determined_arguments [DecidableEq V] {p : Problem H V} {uses}
    (result : p.resolve = .determined uses) :
    ∃ σ, Solves σ p.constraints ∧ p.uses.reverse.mapM (readUse σ) = some uses ∧
      ∀ i < p.next, ∃ t, ∀ τ, Solves τ p.constraints → τ i = rigid t := by
  unfold Problem.resolve at result
  cases h : solve p.constraints with
  | none => simp [h] at result
  | some σ =>
    simp only [h] at result
    split at result
    · rename_i us empty found
      cases result
      refine ⟨σ, (solve_most_general h).1, found, ?_⟩
      intro i hi
      have present : (close? (σ i)).isSome := by
        by_contra absent
        have mem : i ∈ (List.range p.next).filter (fun j => (close? (σ j)).isNone) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using absent⟩
        simp [empty] at mem
      obtain ⟨t,fixes⟩ := Option.isSome_iff_exists.mp present
      exact ⟨t,fun _ valid => determined h fixes valid⟩
    · contradiction

/-- Check the sort instances of a single source schema. -/
def check (d : Declarations H) (r : Scheme H ParametricDecode.Rule)
    (position : Position := .root) :
    Except String (Result H (Parameter r.names)) :=
  (constraints d r.body position).map Problem.resolve

end Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference
