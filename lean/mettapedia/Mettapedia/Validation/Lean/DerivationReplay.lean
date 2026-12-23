module

public import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
public import Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
public import Mettapedia.Validation.Lean.ClosedTelescopes

/-!
# Graphs of proof steps in the core calculus

The evidence for a judgment is an array of steps, each of which cites steps before it. Here are the
steps of the core calculus, the reading of such a graph with the results that a consumer gives to its
steps, and the history that fixes what the constants and equations mean: the steps name them, and the
export supplies them.

The steps are the rules of lean4lean's typed equality, weakening (`ClosedTelescopes.weakened`), and beta for a
function of several arguments (`ClosedTelescopes.betas`).
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.DerivationReplay

open Lean4Lean
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge (AdmittedEntryClosed)
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit (checkAdmittedEntryClosed
  checkAdmittedEntryClosed_sound)
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission (BlockMap)

/-- A step cites earlier ones by their addresses, which start at zero. A variable is read at its
de Bruijn position. The level comparison of `sortEq` carries both levels. -/
inductive Step where
  | var (index : Nat)
  | sortEq (left right : VLevel)
  | const (name : Lean.Name) (left right : List VLevel)
  | defeq (declaration index : Nat) (levels : List VLevel)
  | symm (p : Nat)
  | trans (p q : Nat)
  | app (fn arg : Nat)
  | lam (domain body : Nat)
  | pi (domain body : Nat)
  | conv (types term : Nat)
  | beta (body arg : Nat)
  | eta (fn : Nat)
  | proofIrrel (prop first second : Nat)
  /-- The judgment of `step`, read at the scope without its `k` innermost entries, at the whole
  scope: both sides and the type are lifted by `k`. -/
  | weak (k step : Nat)
  /-- `(fun (x₁ : A₁) .. (xₙ : Aₙ) => b) a₁ .. aₙ ≡ b[a₁ .. aₙ]`. The function is read at the scope
  without its `k` innermost entries: each domain below the earlier ones, then the body. The arguments
  are read at the whole scope. -/
  | betas (k : Nat) (domains : List Nat) (body : Nat) (args : List Nat)

/-- The evidence for one declaration: a graph for its value, a graph that the type of a theorem is a
proposition, and those for its `let`s. For an axiom `axiomLevel?` is the sort of its type. -/
structure Evidence (Node : Type) where
  formation : Array Node := #[]
  value : Array Node := #[]
  lets : Array (Array Node) := #[]
  axiomLevel? : Option VLevel := none

/-! ## Reading a graph -/

/-- Reading a graph: the results so far, by address, and what else the steps keep in `σ`. -/
abbrev ReadGraphWith {C : Type} (Result : C → Type) (σ : Type) :=
  StateT (Array (Option (Σ Γ : C, Result Γ))) (StateT σ Option)

abbrev ReadGraph {C : Type} (Result : C → Type) := ReadGraphWith Result Unit

/-- Each address denotes one result at one exact telescope. Only the
last node can be the root. Reject forward links and unreachable nodes.
The supplied operation determines the context of each child. `agrees` decides whether two
contexts are the same for a result. -/
def readGraphCache {C S σ : Type} (Result : C → Type)
    (agrees : (Δ Γ : C) → Option (PLift (Result Δ = Result Γ)))
    (step : (Γ : C) → ((Δ : C) → Nat → ReadGraphWith Result σ (Result Δ)) →
      S → ReadGraphWith Result σ (Result Γ))
    (root : C) (dag : Array S) :
    StateT σ Option (Result root × Array (Option (Σ Γ : C, Result Γ))) := do
  let (d, cache) ← (visit dag.size root (dag.size - 1)).run (Array.replicate dag.size none)
  guard (cache.all Option.isSome)
  return (d, cache)
where
  visit : Nat → (Γ : C) → Nat → ReadGraphWith Result σ (Result Γ)
    | 0, _, _ => failure
    | k+1, Γ, i => do
      let some node := dag[i]? | failure
      let some prior := (← get)[i]? | failure
      if let some ⟨Δ,d⟩ := prior then
        let some ⟨same⟩ := agrees Δ Γ | failure
        return cast same d
      let d ← step Γ (fun Δ j => do
        guard (j < i)
        visit k Δ j) node
      modify fun cache => cache.setIfInBounds i (some ⟨Γ,d⟩)
      return d

/-- The result at the root. -/
def readGraph {C S : Type} [DecidableEq C] (Result : C → Type)
    (step : (Γ : C) → ((Δ : C) → Nat → ReadGraph Result (Result Δ)) →
      S → ReadGraph Result (Result Γ))
    (root : C) (dag : Array S) : Option (Result root) :=
  ((readGraphCache Result (fun Δ Γ => if eq : Δ = Γ then some ⟨eq ▸ rfl⟩ else none) step root
    dag).run ()).map (·.1.1)

/-! ## The history -/

/-- The packet carries an address. Only the environment supplies the equation. -/
abbrev EquationLookup (env : VEnv) := Nat → Nat → Option {df : VDefEq // env.defeqs df}

/-- The declarations read so far, in their order. The terms of their records are closed. -/
structure Prefix where
  history : Array AdmittedEntry
  closed : ∀ e ∈ history.toList, AdmittedEntryClosed e

def Prefix.empty : Prefix := ⟨#[], by simp⟩

def Prefix.environment (p : Prefix) : VEnv := envOfDeclHistory p.history.toList

theorem Prefix.envClosed (p : Prefix) : LeanCore.EnvClosed p.environment :=
  envClosed_of_declHistory p.closed

/-- Equation addresses use the ordinal of the declaration and then the
position within it. Adding auxiliary equations to one block cannot shift
the addresses of equations from another declaration. -/
def Prefix.equation? (p : Prefix) (i j : Nat) : Option VDefEq :=
  p.history[i]?.bind fun e => e.defEqs[j]?

theorem Prefix.licensed (p : Prefix) {i j : Nat} {df : VDefEq}
    (h : p.equation? i j = some df) : p.environment.defeqs df := by
  obtain ⟨e,he,hd⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨e,Array.mem_toList_iff.mpr (Array.mem_of_getElem? he),List.mem_of_getElem? hd⟩

def Prefix.lookup (p : Prefix) : EquationLookup p.environment := fun i j =>
  match h : p.equation? i j with
  | none => none
  | some df => some ⟨df,p.licensed h⟩

/-- The history with one declaration more, if its names are new. `blocks` are the inductive blocks that
were admitted. -/
def Prefix.extend (p : Prefix) (blocks : BlockMap) (d : ArenaDecl) : Except String Prefix := do
  let some e := AdmittedEntry.ofDeclWithBlocks blocks d | throw "missing installed record"
  let old := p.history.toList.flatMap AdmittedEntry.names
  if !e.names.Nodup || e.names.any old.contains then throw "duplicate constant name"
  if ok : checkAdmittedEntryClosed e then
    return {
      history := p.history.push e
      closed := by
        intro x h
        simp only [Array.toList_push,List.mem_append,List.mem_singleton] at h
        rcases h with old | rfl
        · exact p.closed x old
        · exact checkAdmittedEntryClosed_sound ok }
  throw "unclosed declaration or equation"

end Mettapedia.Validation.Lean.DerivationReplay
