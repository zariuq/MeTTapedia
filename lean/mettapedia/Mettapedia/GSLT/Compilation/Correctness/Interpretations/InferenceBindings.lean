module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CollectionViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.NegativeCalls

/-!
# Where an inference obtains the inputs to a test

A negative premise asks about the values supplied so far, including
the parameters in any local assumptions. A collection rest used as an
input must come from an input of the conclusion or an earlier reply.
A fresh name is local to its enclosing test, even if a parameter of the
outer inference has the same spelling.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.InferenceBindings

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule Pattern)
open DependentJudgments
open Motion.LocalReplies (free)
open JudgmentTelescopes (Header Rule)
open LbnfDecode (Decode)

structure Vocabulary where
  headers : List Header
  bare : List String

def vocabulary (T : Motion.Theory) : Vocabulary where
  headers := T.judgments.map (·.header)
  bare := T.source.parts.flatMap fun
    | .objects (.terms gs _) => (gs.filter fun g => (CollectionViews.kind g).isSome).map GrammarRule.label
    | _ => []

/-- A bare collection former applied to a parameter splices the
whole parameter. Wrapping a literal leaves its explicit rest intact. -/
def splices (bare : List String) : Pattern → List String
  | .collection _ xs rest => rest.toList ++ xs.flatMap (splices bare)
  | .apply f xs =>
    let nested := xs.flatMap (splices bare)
    match xs with
    | [.collection ..] => nested
    | [a] => if bare.contains f then free a ++ nested else nested
    | _ => nested
  | .lambda _ t | .multiLambda _ _ t => splices bare t
  | .subst t u => splices bare t ++ splices bare u
  | .fvar _ | .bvar _ => []

def ports (v : Vocabulary) (q : Judgments.Call) : Decode (List Pattern × List Pattern) := do
  let some h := v.headers.find? (·.name == q.head)
    | throw s!"unknown judgment {q.head}"
  unless q.args.length = h.fields.length do
    if (Judgments.Notation.denied? q.head).isSome then
      throw (if q.args.length < h.inputs.length then "a judgment after not needs all its inputs"
             else "the outputs of a judgment are left out after not")
    throw s!"wrong number of arguments to {q.head}"
  return (q.args.take h.inputs.length, q.args.drop h.inputs.length)

structure Scope where
  formals : List String
  assumed : List String := []

structure Known where
  values : List String
  rests : List String

def Scope.names (s : Scope) (xs : List Pattern) : List String :=
  (xs.flatMap free).filter s.formals.contains

def checkRests (v : Vocabulary) (known : Known) (xs : List Pattern) : Decode Unit := do
  if let some x := (xs.flatMap (splices v.bare)).find? (!known.rests.contains ·) then
    throw s!"a collection rest must come from a conclusion input or a premise output: {x}"

mutual

def advance (v : Vocabulary) (s : Scope) (known : Known) : Judgments.Premise → Decode Known
  | .fresh x _ body => through v {s with formals := s.formals.filter (· != x)} known body
  | .assuming h body => do
    checkRests v known h.args
    through v {s with assumed := s.names h.args ++ s.assumed} known body
  | .call c => do
    let (ins,outs) ← ports v c
    checkRests v known ins
    let used := s.names c.args ++ s.assumed
    if (Judgments.Notation.denied? c.head).isSome then
      if let some x := used.find? (!known.values.contains ·) then
        throw s!"what is asked after not has no value there: {x}"
      return known
    return ⟨used ++ known.values,s.names outs ++ known.rests⟩
  | .proving test _ _ a b => do
    if test = .apart then checkRests v known [a,b]
    else unless (splices v.bare a ++ splices v.bare b).isEmpty do
      throw "a collection rest cannot appear in a proof premise"
    return {known with values := s.names [a,b] ++ s.assumed ++ known.values}
termination_by structural p => p

def through (v : Vocabulary) (s : Scope) (known : Known) : List Judgments.Premise → Decode Known
  | [] => .ok known
  | p :: ps => do through v s (← advance v s known p) ps
termination_by structural ps => ps

end

def check (v : Vocabulary) (r : Rule) : Decode Unit := do
  let s : Scope := ⟨r.arguments.map (·.name),[]⟩
  let (inputs,outputs) ← ports v r.conclusion
  let start := s.names inputs
  let last ← through v s ⟨start,start⟩ r.premises
  checkRests v last outputs

def checkTheory (T : Motion.Theory) : Decode Unit := do
  let v := vocabulary T
  for site in T.source.sites do
    if let .inference r := site.statement then check v r

end Mettapedia.GSLT.Compilation.Correctness.InferenceBindings
