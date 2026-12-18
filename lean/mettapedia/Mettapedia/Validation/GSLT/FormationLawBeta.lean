module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawTyping
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawApplications

/-!
# Typed beta and proof irrelevance on the assembled Lean logic
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationLaws.Beta

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Patterns.Closed

def zero : Pattern := .apply "lean:zero" []
def next (u : Pattern) : Pattern := .apply "lean:succ" [u]
def sortAt (u : Pattern) : Pattern := .apply "lean:sort" [u]
def prop := sortAt zero
def one := next zero
def ty := sortAt one
def uni := sortAt (next one)
def lam (a : Pattern) : Pattern := .apply "lean:lam" [a,.lambda none (.bvar 0)]
def app (f x : Pattern) : Pattern := .apply "lean:app" [f,x]
def pi (x y : Pattern) : Pattern := .apply "lean:pi" [x,.lambda none y]

variable (p : Program)
def level (u : Pattern) : Proposal :=
  byName p (if u = zero then "LevelZero" else "LevelOne")
def sortEqAt (u : Pattern) : Proposal :=
  byName p "SortEq" [u,u] [level p u]
def variableAt (a : Pattern) : Proposal :=
  byName p "Var" [.bvar 0,a] [.hyp 0]
def identityAt (u : Pattern) : Proposal :=
  let a := sortAt u
  byName p "Lam" [a,a,next u,.bvar 0,.bvar 0,a]
    [sortEqAt p u,variableAt p a]
def applied (u v : Pattern) : Proposal :=
  let a := sortAt u
  let x := sortAt v
  byName p "App" [lam a,lam a,x,x,a,a] [identityAt p u,sortEqAt p v]
def beta (position : Nat) (u v index : Pattern) : Proposal :=
  .apply position [sortAt u,sortAt v,.bvar 0,index] [applied p u v,sortEqAt p v]
def query (u v index : Pattern) := [app (lam (sortAt u)) (sortAt v),sortAt v,index]


def abstraction (A body : Pattern) : Pattern := .apply "lean:lam" [A,.lambda none body]
def suffix (b : Nat) := abstraction (.bvar 1) (.bvar b)
def inner (b : Nat) := abstraction (.bvar 0) (suffix b)
def choice (b : Nat) := abstraction prop (inner b)
def innerType := pi (.bvar 1) (.bvar 2)
def midType := pi (.bvar 0) innerType
def scheme := pi prop midType

def variableProof (p : Program) (i : Nat) (type : Pattern) : Proposal :=
  byName p "Var" [.bvar i,type] [.hyp i]
def choiceInner (p : Program) (b : Nat) : Proposal :=
  byName p "Lam" [.bvar 1,.bvar 1,zero,.bvar b,.bvar b,.bvar 2]
    [variableProof p 1 prop,variableProof p b (.bvar 2)]
def choiceMiddle (p : Program) (b : Nat) : Proposal :=
  byName p "Lam" [.bvar 0,.bvar 0,zero,suffix b,suffix b,innerType]
    [variableProof p 0 prop,choiceInner p b]
def proofAt (p : Program) (b : Nat) : Proposal :=
  byName p "Lam" [prop,prop,one,inner b,inner b,midType]
    [sortEqAt p zero,choiceMiddle p b]
def irrel (p : Program) (idx : Pattern) : Proposal :=
  .apply (p.original.length+1) [idx] [proofAt p 1,proofAt p 0]

def useChoice (p : Program) (b : Nat) : Proposal :=
  byName p "App" [choice b,choice b,prop,prop,prop,midType] [proofAt p b,sortEqAt p zero]
def firstUse (b : Nat) :=
  [app (choice b) prop,app (choice b) prop,pi prop (pi prop prop)]

namespace Inversion

open Patterns (model Guards)
open Patterns.Fields (direct uses hierarchy)
open InferenceSearch (Goal Tests)

variable {g : Guards} {test : Tests (model g)} {p : Program}
  {q : Goal (model g) p.declarations} {c : Receipt (model g)}
  {a : Judgments.Meaning.Assign (model g).Val}
  {rest : List Pattern}

/-- Regardless of the requested index, a direct application proof
would force the domain to be the successor sort of the argument. -/
theorem ill_typed
    (args : q.concl.2 = app (lam prop) ty :: rest)
    (shape : direct "lean:sort" "lean:succ" p.inferences c) :
    ¬ Replay.verify test p.declarations p.inferences c q := by
  intro seen
  have req := Patterns.Fields.required seen shape
  rw [args] at req
  have nope : prop = uni := Option.some.inj req
  exact (by decide : prop ≠ uni) nope

theorem misuse (b : Nat)
    (args : q.concl.2 = app (choice b) prop :: rest)
    (shape : direct "lean:sort" "lean:succ" p.inferences c) :
    ¬ Replay.verify test p.declarations p.inferences c q := by
  intro seen
  have req := Patterns.Fields.required seen shape
  rw [args] at req
  have nope : prop = ty := Option.some.inj req
  exact (by decide : prop ≠ ty) nope

/-- In a generated beta receipt the left proof constrains the displayed
domain, and the right proof constrains the common result index. This
uses no bound on deeper proofs or on the choice of assignments. -/
theorem forced {law : Record} {i n : Nat} {cs : List (Receipt (model g))}
    {f x : Receipt (model g)} {u v index : Pattern}
    (seen : Replay.verify test p.declarations p.inferences (.rule i a n cs) q)
    (included : law ∈ p.conversions) (origin : p.inferences[i]? = some law.inference)
    (args : q.concl.2 = query u v index)
    (lhs : cs[Replay.guardCount law]? = some f)
    (rhs : cs[Replay.guardCount law + 1]? = some x)
    (applyForm : direct "lean:sort" "lean:succ" p.inferences f)
    (sortForm : uses p.inferences (hierarchy "lean:sort" "lean:succ") x) :
    u = next v ∧ index = sortAt (next v) := by
  obtain ⟨eq,idx⟩ := Patterns.Fields.beta seen included origin
    (redex := app (lam (sortAt u)) (sortAt v)) (result := sortAt v) (is := [index])
    args lhs rhs applyForm sortForm
  have domains : sortAt u = sortAt (next v) := Option.some.inj eq
  exact ⟨(List.cons.inj (Pattern.apply.inj domains).2).1,Option.some.inj idx⟩

#print axioms ill_typed
#print axioms misuse
#print axioms forced

end Inversion

def matching (c : Proposal) : Bool :=
  match issue p .empty 1 [] c with
  | some (.rule i _ _ [f,x]) =>
    i == p.original.length &&
      Patterns.Fields.direct "lean:sort" "lean:succ" p.inferences f &&
      Patterns.Fields.uses p.inferences (Patterns.Fields.hierarchy "lean:sort" "lean:succ") x
  | _ => false

def checkBeta : Except String Unit := do
  let row ← match p.conversions.head? with
    | none => throw "missing beta inference"
    | some row => pure row
  unless row.position == 0 && row.declaration.name == "eq" &&
      row.indices.map Prod.snd == [.base "Expr"] && row.guards.isEmpty do
    throw "unexpected first equation or formation judgment"
  let tests := [(one,zero,ty,true),(one,zero,uni,false),(zero,one,uni,false),(zero,one,prop,false)]
  for (u,v,idx,expected) in tests do
    let proof := beta p p.original.length u v idx
    unless matching p proof do throw "missing sorted App, Lam or SortEq subproofs"
    unless run p .empty 1 "eq" (query u v idx) proof == expected do
      throw "unexpected beta judgment"
  let broken : Proposal := .apply p.original.length [ty,prop,.bvar 0,ty]
    [applied p one zero]
  if run p .empty 1 "eq" (query one zero ty) broken then throw "missing right diagonal"
  if run p .empty 1 "eq" (query one zero ty)
      (.apply p.original.length [ty,prop,.bvar 1,ty] [applied p one zero,sortEqAt p zero]) then
    throw "an out-of-scope body was accepted"

def checkIrrelevance : Except String Unit := do
  unless p.conversions.map (·.position) == [0,1] do throw "equation order changed"
  let ask := run p .empty 1 "eq"
  unless ask [choice 1,choice 0,scheme] (irrel p scheme) do throw "nested choice proof"
  if ask [choice 1,choice 0,prop] (irrel p prop) then throw "changed proof index"
  for b in [0,1] do
    let proof := useChoice p b
    let some r := issue p .empty 1 [] proof | throw "ill-sorted test proposal"
    unless Patterns.Fields.direct "lean:sort" "lean:succ" p.inferences r do
      throw "missing application producer"
    if ask (firstUse b) proof then throw "unlicensed congruence at the first application"

end Mettapedia.Validation.GSLT.FormationLaws.Beta
