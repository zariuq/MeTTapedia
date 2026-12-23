module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RulePlans
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OpenSearch

/-!
# Rule interpretations written as paths

In an authored path the initial endpoint is written once. An action
names its result, its rule and the positions of its premises in the
source declaration. In particular two equal hypotheses retain separate
positions. Read the entire path in one telescope before specializing
any of its variables.

Named parameters refer to the outside of any local binders in the
image. A parameter with the same spelling as such a binder retains its
original slot. Both its declared type and the bound index are checked.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments IndCompiler.Contextual
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (Goal Endpoint RuleTree RulePath)
open LbnfDecode (Decode)

namespace WrittenPath

variable {m : Nat} {B : Program} {Δ : Context m}

def parameter (B : Program) (Δ : Context m) (names : List String)
    (under : Nat) (sort word : Atom) : Decode Atom := do
  let some x := SourceOperands.freeText word | throw "expected a formal name"
  let some j := names.idxOf? x | throw s!"no parameter {x} in the interpreted rule"
  if h : j < m then
    let a ← SourceOperands.typeOf B.root m (names.map some) sort
    unless Δ.lookup ⟨j,h⟩ = a do throw s!"wrong sort on the parameter {x}"
    return .symbol s!"^{under+j}"
  else throw "parameter outside the rule telescope"

mutual
def openParameter (B : Program) (Δ : Context m) (names : List String) (under : Nat) :
    Atom → Decode Atom
  | .expression [.expression [.symbol "Free",sort],word] =>
    parameter B Δ names under sort word
  | .expression [.symbol tag,x] => do
    let k := if (SourceOperands.binder tag).isOk then under+1 else under
    return .expression [.symbol tag,← openParameter B Δ names k x]
  | .expression xs => return .expression (← arguments B Δ names under xs)
  | x => return x
termination_by structural x => x

def arguments (B : Program) (Δ : Context m) (names : List String) (under : Nat) :
    List Atom → Decode (List Atom)
  | [] => return []
  | x :: xs => return (← openParameter B Δ names under x) :: (← arguments B Δ names under xs)
termination_by structural xs => xs
end

def readPoint (B : Program) (Δ : Context m) (names : List String) (sort value : Atom) :
    Decode (Endpoint m) := do
  let x ← openParameter B Δ names 0 value
  let s ← openParameter B Δ names 0 sort
  let a ← SourceOperands.typeOf B.root m (names.map some) (← SourceOperands.specialize s x)
  return ⟨a,(← SourceOperands.value B.root m (names.map some) x).2⟩

structure Instruction (m : Nat) where
  label : String
  finish : Endpoint m
  positions : List Nat

def position (row : Atom) : Decode Nat := do
  let [n] ← fields "hypothesis" row | throw "expected a single source premise"
  let i+1 ← SourceOperands.natural n | throw "source positions begin at one"
  return i

def instruction (B : Program) (Δ : Context m) (names : List String) (sort : Atom)
    (row : Atom) : Decode (Instruction m) := do
  let .grounded (.string label) :: finish :: parents ← fields "step" row
    | throw "expected a declaration and its receiving endpoint"
  return ⟨label,← readPoint B Δ names sort finish,← parents.mapM position⟩

def read (B : Program) (Δ : Context m) (names : List String) (body : Atom) :
    Decode (Endpoint m × List (Instruction m)) := do
  let [.symbol "~>*",path] ← fields "by" body | throw "expected a path interpretation"
  let sort :: start :: steps ← fields "path" path | throw "missing sort or initial point"
  return (← readPoint B Δ names sort start,← steps.mapM (instruction B Δ names sort))

/-- Two further ways to write a root action in a generator declaration.
A single named action has the target sort of the declared rule. The
reflexive equation is a path of length zero only when its two open
terms coincide. All forms produce the same list of formal positions. -/
def fromDeclaration (B : Program) (Δ : Context m) (names : List String) (x y : Endpoint m) :
    Atom → Decode (Endpoint m × List (Instruction m))
  | .expression [.symbol "by", .symbol "~>", .expression [.symbol "witness",
      .expression [.symbol "rewrite", .grounded (.string name), .expression [.symbol "at"], stop]]] =>
    do
      let value ← scopedValue B Δ names stop
      return (x,[⟨name,⟨y.type,value⟩,[]⟩])
  | .expression [.symbol "by", .symbol "~>*", .expression [.symbol "witness",
      .expression [.symbol "prove",sort,first,.symbol "=",last,.expression [.symbol "witness"]]]] =>
    do
      let p ← readPoint B Δ names sort first
      let q ← readPoint B Δ names sort last
      unless p = q do throw "the written equation needs a justification"
      return (p,[])
  | body => read B Δ names body
where
  scopedValue (B : Program) (Δ : Context m) (names : List String) (x : Atom) :
      Decode (Term m) := do
    let field ← openParameter B Δ names 0 x
    return (← SourceOperands.value B.root m (names.map some) field).2

/-- Images of available premises, before filtering or reordering. -/
abbrev Positions (B : Program) (m : Nat) := List (Option (Goal B.root.judgments m))

def cites (ps : Positions B m) (indices : List Nat) : Option (List (Goal B.root.judgments m)) :=
  indices.mapM fun i => ps[i]?.join

theorem cited {ps : Positions B m} {is : List Nat} {qs : List (Goal B.root.judgments m)}
    (found : cites ps is = some qs) {p : Goal B.root.judgments m} (mem : p ∈ qs) :
    p ∈ ps.filterMap id := by
  induction is generalizing qs with
  | nil => cases found; cases mem
  | cons i rest ih =>
    rw [cites,List.mapM_cons] at found
    obtain ⟨g,head,tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨more,next,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨s,h,eq⟩ := Option.bind_eq_some_iff.mp (show ps[i]?.bind id = _ from head)
      exact List.mem_filterMap.mpr ⟨s,List.mem_of_getElem? h,eq⟩
    · exact ih next later

/-- Try the receiving rule at its own declaration index. Arity, argument
types and the exact list of the declared parents must all agree. -/
def matching (B : Program) (Δ : Context m) (known : Positions B m)
    (start : Endpoint m) (item : Instruction m) (rank : Nat)
    (u : Motion.Listing.RuleAt B.root m) : Bool :=
  let named := (B.root.original u.1).statement.name
  decide (named = item.label) &&
    (cites known item.positions).any fun ps =>
      (Motion.rootRequests B.root u.1).any fun requirements =>
        decide (requirements.map (fun q => q.atSub u.2) = ps) &&
          Motion.OpenSearch.fits B Δ rank (fun q => decide (q ∈ ps)) (.step start item.finish) u

theorem matching_tree {ps : Positions B m} {start : Endpoint m} {item : Instruction m}
    {rank : Nat} {u : Motion.Listing.RuleAt B.root m}
    (ok : matching B Δ ps start item rank u) :
    RuleTree B Δ (ps.filterMap id) (.step start item.finish) := by
  obtain ⟨_,used⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨qs,picked,request⟩ := (Option.any_eq_true _ _).mp used
  obtain ⟨_,_,accepted⟩ := (Option.any_eq_true _ _).mp request
  refine Motion.OpenSearch.fits_tree (Bool.and_eq_true_iff.mp accepted).2 ?_
  intro p h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (cited picked (of_decide_eq_true h))
  exact .input i

open Motion.OpenSearch (choices)

def connects (B : Program) (Δ : Context m) (known : Positions B m) (rank : Nat)
    (finish : Endpoint m) : Endpoint m → List (Instruction m) → Bool
  | x, [] => decide (x = finish)
  | x, item :: rest => (choices B m rank).any (matching B Δ known x item rank) &&
    connects B Δ known rank finish item.finish rest

theorem chain {ps : Positions B m} {x y z : Endpoint m} {rank : Nat}
    {items : List (Instruction m)}
    (before : RulePath B Δ (ps.filterMap id) x y)
    (after : connects B Δ ps rank z y items) :
    RulePath B Δ (ps.filterMap id) x z := by
  induction items generalizing y with
  | nil =>
    have eq : y = z := of_decide_eq_true after
    exact eq ▸ before
  | cons item rest ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp after
    obtain ⟨_,_,hit⟩ := List.any_eq_true.mp first
    exact ih (.step before (matching_tree hit)) last

#print axioms chain

end WrittenPath
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
