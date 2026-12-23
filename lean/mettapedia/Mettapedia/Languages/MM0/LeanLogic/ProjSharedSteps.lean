module

public import Mettapedia.Languages.MM0.LeanLogic.ProjDAGEmitter
public import Mettapedia.Languages.MM0.LeanLogic.ProjReconstruct

/-!
# Steps of a graph as local MM0 theorems

A derivation read from a graph shares its steps, also across scopes: a weakening cites a step
proved in an outer part of the scope. No rule of the MM0 theory leads from a scope to a larger
one, so inside one proof a step used in two scopes is derived in each of them. A theorem, however,
is general in its scope. Here a step that would be derived at two places becomes a local theorem
about a scope variable `G`, with a `lookup` hypothesis for every variable that the step reads, and
every place cites it once.

* `statedSteps`: which steps would be derived at two places, in two theorems or in two scopes of
  one, or are lines of an earlier graph.
* `Reads`: the variables and the world facts a step's derivation uses. Facts are collected by
  step, so a theorem's hypotheses are those that its own proof cites.
* `stepSpec?`: the theorem of a step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ProjSharedSteps

open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.LeanLogic.ProjDerive
open Mettapedia.Languages.MM0.LeanLogic.ProjReconstruct
open Mettapedia.Languages.MM0.LeanLogic.ProjSharedFacts
open Mettapedia.Languages.MM0.LeanLogic.ProjDAGEmitter
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON (LitMode)

/-- The addresses of the steps that a derivation rests on directly. -/
partial def citations (d : ProjDeriv) : List Nat :=
  match d with
  | .step j _ => [j]
  | d => d.premises.flatMap fun p => citations p.2

/-! ## Where steps are derived -/

/-- A place where a step is derived: a theorem, and the weakening step passed last on the way there,
since the scope changes with it. No weakening has address 0, which stands for none. -/
structure Site where
  theoremAt : Nat
  weakening : Nat := 0
  deriving BEq

/-- The places of a step. Two are as good as many. -/
inductive Sites where
  | none
  | one (site : Site)
  | many

def Sites.add (s : Sites) (t : Sites) : Sites :=
  match s, t with
  | .none, t => t
  | s, .none => s
  | .one a, .one b => if a == b then .one a else .many
  | _, _ => .many

/-- Whether more than `limit` steps lie below the step at `i`, itself included. -/
def largerThan (steps : Array (List ProjDeriv)) (limit i : Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {i}
  let mut todo := [i]
  for _ in [:limit + 1] do
    let j :: rest := todo | return false
    todo := rest
    for d in steps.getD j [] do
      for c in citations d do
        unless seen.contains c do
          seen := seen.insert c
          todo := c :: todo
    if seen.size > limit then return true
  return seen.size > limit

/-- The steps that are stated as theorems: those that would be derived at two places, or that `shared`
marks because other claims use them too, if they have more than `limit` steps below them. `steps`
gives by address the derivations of a step, and `root` marks the steps that are written as theorems
anyway: a claim, or the certificate of a family. A step is cited by later ones only, so one pass from
the last step down decides each step after everything that cites it. -/
def statedSteps (steps : Array (List ProjDeriv)) (root shared : Nat → Bool) (limit : Nat) :
    Array Bool := Id.run do
  let n := steps.size
  let mut places : Array Sites := Array.replicate n .none
  let mut stated : Array Bool := Array.replicate n false
  for back in [:n] do
    let i := n - 1 - back
    let mut here := if root i then .one { theoremAt := i } else places.getD i .none
    let isWeak := match steps.getD i [] with | [.weak _ _] => true | _ => false
    if (here matches .many || shared i) && !isWeak && largerThan steps limit i then
      stated := stated.set! i true
      here := .one { theoremAt := i }
    if isWeak then
      if let .one s := here then here := .one { s with weakening := i }
    for d in steps.getD i [] do
      for j in citations d do
        places := places.set! j ((places.getD j .none).add here)
  return stated

/-! ## What a step reads -/

/-- The variables a derivation reads, as a bit mask over the indices of its scope, and the world
facts it cites, as sorted numbers. -/
structure Read where
  vars : Nat := 0
  facts : Array Nat := #[]
  deriving Inhabited

/-- Does `a` contain `b`, both sorted? -/
def containsSorted (a b : Array Nat) : Bool := Id.run do
  let mut i := 0
  for x in b do
    while i < a.size && a[i]! < x do i := i + 1
    if !(i < a.size && a[i]! == x) then return false
  return true

def Read.union (r s : Read) : Read :=
  { vars := r.vars ||| s.vars
    facts :=
      if containsSorted r.facts s.facts then r.facts
      else if containsSorted s.facts r.facts then s.facts
      else mergeSortedIds r.facts s.facts }

/-- The reads of the steps of one graph so far, by address, and the facts by number. -/
structure Reads where
  steps : Array Read := #[]
  facts : Array Preterm := #[]
  numbers : Std.HashMap HashedWF Nat := {}
  deriving Inhabited

def Reads.number (r : Reads) (fact : Preterm) : Nat × Reads :=
  let key := mkHashedWF fact
  match r.numbers[key]? with
  | some i => (i, r)
  | none => (r.facts.size,
      { r with facts := r.facts.push fact, numbers := r.numbers.insert key r.facts.size })

/-- What a derivation reads. `own` gives the facts that a single step cites. A premise's reads
are those of its step, recorded before. -/
partial def Reads.ofDeriv (own : ProjDeriv → List Preterm) (d : ProjDeriv) (r : Reads) :
    Read × Reads :=
  match d with
  | .step j _ => (r.steps.getD j {}, r)
  | .weak k d =>
      let (a, r) := r.ofDeriv own d
      ({ a with vars := a.vars <<< k }, r)
  | d => Id.run do
      let mut r := r
      let mut ids : Array Nat := #[]
      for fact in own d do
        let (i, r') := r.number fact
        r := r'
        ids := ids.push i
      let vars := match d with | .bvar i _ => 1 <<< i | _ => 0
      let mut a : Read := { vars, facts := dedupIds ids }
      for (bound, p) in d.premises do
        let (b, r') := Reads.ofDeriv own p r
        r := r'
        a := a.union { b with vars := b.vars >>> bound }
      return (a, r)

/-- The facts with the given numbers. -/
def Reads.factsOf (r : Reads) (a : Read) : List Preterm :=
  a.facts.toList.map fun i => r.facts.getD i (.term 0)

/-! ## The theorem of a step -/

/-- The theorem stating the step `address` of the scope `Γ`: its variables are the entries that
the derivation or its conclusion reads, its hypotheses the facts that the derivation cites.
`none` if it has too many hypotheses or bound variables for the format. -/
def stepSpec? (mode : LitMode) (U address : Nat) (Γ : List Spec.Expr) (d : ProjDeriv)
    (vars : Nat) (facts : List Preterm) : Option (Array Nat × LocalLemmaSpec) := do
  let (kept, key) := computeCallKey U Γ d vars
  let spec ← buildLocalLemmaSpec? address key d Γ kept facts 0 0 mode
  return (kept, spec)

/-- The theorem of `spec`, written as rule `ruleIdx`, for citation. -/
def emitted (spec : LocalLemmaSpec) (ruleIdx : Nat) : EmittedLemma where
  ruleIdx := ruleIdx
  U := spec.key.U
  worldFacts := spec.worldFacts
  worldBound := spec.worldBound
  k := spec.key.ctx.length
  hasBinders := spec.hasBinders
  canonArgTys := spec.canonArgTys
  gIdx := spec.gIdx
  yStart := spec.yStart
  m := spec.m
  tL := spec.tL
  tR := spec.tR
  tT := spec.tT

/-- The theorems that the derivations `ds` cite when they are written: those of the steps met
first on every way down. -/
def cited (steps : Array (List ProjDeriv)) (table : StepTheorems) (ds : List ProjDeriv) :
    StepTheorems := Id.run do
  let mut out : StepTheorems := ∅
  let mut seen : Std.HashSet Nat := {}
  let mut todo := ds.flatMap citations
  repeat
    let j :: rest := todo | break
    todo := rest
    unless seen.contains j do
      seen := seen.insert j
      match table[j]? with
      | some t => out := out.insert j t
      | none => todo := (steps.getD j []).flatMap citations ++ todo
  return out

/-! ## Controls -/

namespace Controls

/-- A definition unfolds: directly, and behind the reflexivity of its constant. -/
def unfolds (c : Lean.Name) (value type : Spec.Expr) : ProjDeriv :=
  .equation 0 (.const c []) value type []

def unfoldsBehindRefl (c : Lean.Name) (value type : Spec.Expr) : ProjDeriv :=
  .trans (.const c []) (.const c []) value type (.constDF c 0 type [] []) (unfolds c value type)

/-- The outer step concludes what its premise concludes, and the premise alone cites the equation.
So a step that is skipped because its conclusion was met before may take a fact with it. Here the
facts of both stay. -/
theorem unfolds_behind_refl (own : ProjDeriv → List Preterm) (c : Lean.Name)
    (value type : Spec.Expr) :
    let facts := own (.constDF c 0 type [] []) ++ own (unfolds c value type)
    citedWorldFacts own [unfoldsBehindRefl c value type] facts = facts := by
  intro facts
  refine List.filter_eq_self.mpr fun f hf => ?_
  have premises : (unfoldsBehindRefl c value type).premises =
      [(0, .constDF c 0 type [] []), (0, unfolds c value type)] := rfl
  have cites : (unfoldsBehindRefl c value type).Cites own f := by
    rcases List.mem_append.mp hf with h | h
    · exact .premise (p := (0, .constDF c 0 type [] [])) (by simp [premises]) (.last h)
    · exact .premise (p := (0, unfolds c value type)) (by simp [premises]) (.last h)
  simpa using ProjDeriv.mem_worldFacts.mpr cites

end Controls

end Mettapedia.Languages.MM0.LeanLogic.ProjSharedSteps
