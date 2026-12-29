module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualMovement
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PremiseForms
public import Mettapedia.Logic.Relation.FiniteReachability

/-!
# Negative premises in a finite presentation

A declaration for `not J` has the input telescope of `J`. Its input
positions refer to the first fields of the complete call in written order.
In the internal telescope the last field has index zero.

The dependencies are read from the premises at the declaration site,
including those that lie under binders, assumptions or collection tests.
All providers of a judgment must be considered when checking for cycles.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open DependentJudgments
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments.Notation (denialName denied?)
open LbnfDecode (Decode)

/-- The judgment standing for `not J(a)`, the judgment `J` that it denies,
and the places of its inputs among the fields of `J`. -/
structure Denial (ds : Signature) where
  denial : Fin ds.length
  judgment : Fin ds.length
  input : Fin (ds.get denial).count → Fin (ds.get judgment).count

/-- A judgment, movement by steps or equations, or a comparison. -/
inductive Name (count : ℕ) where
  | judgment (index : Fin count)
  | movement
  | comparison
  deriving DecidableEq

instance (count : ℕ) : Fintype (Name count) where
  elems := insert .movement (insert .comparison (Finset.univ.image Name.judgment))
  complete := by rintro (_|_|_) <;> simp

namespace Denial

variable {ds : Signature}

def indices (ds : Signature) : List (Fin ds.length) :=
  (List.finRange ds.length).filter fun i => (denied? (ds.get i).header.name).isSome

/-- Look up the positive judgment by name. Its input slots, including
the sort arguments of a scheme, must have their original dependencies. -/
def atIndex (ds : Signature) (i : Fin ds.length) : Option (Denial ds) := do
  let d := ds.get i
  let j ← (List.finRange ds.length).find? fun j =>
    d.header.name == denialName (ds.get j).header.name
  let source := ds.get j
  guard (d.header.inputs = source.header.inputs ∧ d.header.outputs = [] ∧
    d.header.observation = .ordinary ∧ d.count = source.header.inputs.length ∧
    source.count = source.header.fields.length)
  if fits : d.count ≤ source.count then
    return ⟨i, j, fun k => (k.rev.castLE fits).rev⟩
  else none

/-- In written order the `k`-th field of the denial is exactly the
`k`-th field of the positive judgment. -/
structure Matches (d : Denial ds) : Prop where
  named : (ds.get d.denial).header.name = denialName (ds.get d.judgment).header.name
  same : (ds.get d.denial).header.inputs = (ds.get d.judgment).header.inputs
  noResults : (ds.get d.denial).header.outputs = []
  ordinary : (ds.get d.denial).header.observation = .ordinary
  width : (ds.get d.denial).count = (ds.get d.judgment).header.inputs.length
  arity : (ds.get d.judgment).count = (ds.get d.judgment).header.fields.length
  order : ∀ k : Fin (ds.get d.denial).count, (d.input k.rev).rev.val = k.val

theorem atIndex_ok {i : Fin ds.length} {d : Denial ds} (read : atIndex ds i = some d) :
    d.denial = i ∧ d.Matches := by
  unfold atIndex at read
  dsimp only at read
  obtain ⟨j, named, read⟩ := Option.bind_eq_some_iff.mp read
  have name := List.find?_some named
  rw [beq_iff_eq] at name
  obtain ⟨_,passed,read⟩ := Option.bind_eq_some_iff.mp read
  unfold guard at passed
  split at passed
  · rename_i fields
    split at read
    · obtain rfl := Option.some.inj read
      exact ⟨rfl, name, fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1,
        fields.2.2.2.2, fun k => by simp⟩
    · contradiction
  · contradiction

end Denial

namespace Name

variable {ds : Signature}

/-- Substitution changes the arguments of a goal, leaving its name in place. -/
def goal {m : Nat} : Motion.Goal ds m → Name ds.length
  | .judgment c => .judgment c.index
  | .step _ _ | .path _ _ | .equation _ _ _ => .movement
  | .apart _ _ _ | .absent _ _ => .comparison

open Motion (PremiseForm)

def requested : {m : Nat} → PremiseForm ds m → List (Name ds.length)
  | _, .empty => []
  | _, .both p q => requested p ++ requested q
  | _, .goal g => [goal g]
  | _, .fresh _ p | _, .assuming _ p | _, .each _ _ _ p | _, .entry _ _ p => requested p

abbrev Edges (n : Nat) := List (Name n × Name n)

def rules (T : Motion.Theory) : Edges T.judgments.length :=
  (List.finRange T.source.sites.length).flatMap fun i =>
    (requested ((Motion.rootForm T i).get (Motion.rootForm_isSome T i))).map
      fun asked => (goal (T.atIndex i).conclusion, asked)

def dependencies (T : Motion.Theory) (providers : List String) (table : List (Denial T.judgments)) :
    Edges T.judgments.length :=
  rules T ++
    ((List.finRange T.judgments.length).filter (fun i => providers.contains (T.judgments.get i).header.name)).map
      (fun i => (.judgment i,.movement)) ++
    table.map fun d => (.judgment d.denial,.judgment d.judgment)

def outgoing {count : Nat} (edges : Edges count) (x : Name count) : Finset (Name count) :=
  ((edges.filter (·.1 == x)).map Prod.snd).toFinset

theorem outgoing_iff {count : Nat} {edges : Edges count} {x y : Name count} :
    y ∈ outgoing edges x ↔ (x,y) ∈ edges := by
  simp [outgoing, Prod.exists]

def separate {count : Nat} (edges : Edges count) (x y : Name count) : Bool :=
  decide (y ∉ Mettapedia.Logic.Relation.reachSet (outgoing edges) {x})

theorem separate_iff {count : Nat} {edges : Edges count} {x y : Name count} :
    separate edges x y ↔ ¬ Relation.ReflTransGen (fun a b => (a,b) ∈ edges) x y := by
  simp only [separate, decide_eq_true_eq, Mettapedia.Logic.Relation.mem_reachSet_iff,
    Finset.mem_singleton, exists_eq_left, outgoing_iff]

end Name

namespace Program

variable (P : Program)

/-- No inference or external service may assert the denial itself.
Its positive counterpart may have any of these sources. -/
def independentDenial (T : Motion.Theory) (providers : List String) (d : Denial T.judgments) : Bool :=
  !providers.contains (T.judgments.get d.denial).header.name &&
    (List.finRange T.source.sites.length).all fun i =>
      Name.goal (T.atIndex i).conclusion != .judgment d.denial

def checkDenials (T : Motion.Theory) (providers : List String) :
    Decode (List (Denial T.judgments)) := do
  let indices := Denial.indices T.judgments
  let rows := indices.filterMap (Denial.atIndex T.judgments)
  unless indices.all (fun i => (Denial.atIndex T.judgments i).isSome) do
    throw "a negative judgment needs the input telescope of its declaration"
  unless rows.all (independentDenial T providers) do
    throw "a negative judgment cannot be supplied by an inference or provider"
  if rows.isEmpty then return []
  let edges := Name.dependencies T providers rows
  unless rows.all (fun d => Name.separate edges (.judgment d.judgment) (.judgment d.denial)) do
    throw "a judgment depends on itself through not"
  return rows

def readDenials : Decode (List (Denial P.root.judgments)) :=
  checkDenials P.root (P.services.map Service.name)

theorem without_denials (no : Denial.indices P.root.judgments = []) :
    P.readDenials = .ok [] := by simp [readDenials, checkDenials, no]; rfl

end Program

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
