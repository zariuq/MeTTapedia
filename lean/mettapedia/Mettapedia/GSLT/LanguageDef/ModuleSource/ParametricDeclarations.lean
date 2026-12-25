module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly

/-!
# Schemes in the common module syntax

A scheme binds its sort parameters lexically. Its head arities are checked
against the actual linked signature when the enclosing theory is applied.
This separates the data written in a file from its checked interpretation,
including the case where a head is supplied by another module.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

open Parametric
open ParametricDecode (Context Family Declarations Judgment Hypothesis Rule heads)
open ParametricImports (link vocabulary labels checkNames)
open ParametricAssembly (Entry Dependency)
open LbnfDecode (Decode)

/-- Keep each section with its original owner. In particular a declaration
that adds an equation is visibly different from one that adds a rewrite. -/
inductive Section where
  | types (sorts : List Family)
  | terms (decls : List (Written Constructor)) (bare : List String := []) (tokens : ParametricDecode.Tokens := [])
      (priorities : List (PriorityOrder.Line String) := [])
  | judgments (decls : List (Written Judgment))
  | equations (rules : List (Written Rule))
  | rewrites (rules : List (Written Rule))
  | inferences (rules : List (Written Rule))
  | exports (rows : List ModuleSource.Export)
  | replacements (rows : List Replacement)

abbrev Source := ParametricAssembly.Source Section

abbrev IndexedSection := Sum (List InductiveSyntax.Family) Section
abbrev IndexedSource := ParametricAssembly.Source IndexedSection

def Section.rules : Section → List (Written Rule)
  | .equations es => es
  | .rewrites rs => rs
  | .inferences js => js
  | _ => []

/-- Collect the declarations of a single lexical scope, preserving their
relative order inside each judgment class. -/
def collect (sections : List Section) : Block where
  sorts := ParametricDecode.addTokens
    (sections.flatMap fun | .types xs => xs | _ => [])
    (sections.flatMap fun | .terms _ _ ts _ => ts | _ => [])
  constructors := sections.flatMap fun
    | .terms xs _ _ _ => xs
    | _ => []
  judgments := sections.flatMap fun
    | .judgments xs => xs
    | _ => []
  rules := sections.flatMap Section.rules

abbrev Batch := ParametricExports.Action Block

def layerActions : List Section → List (ParametricExports.Action (List Section))
  | [] => []
  | .exports rows :: xs => rows.map .expose ++ layerActions xs
  | .replacements rows :: xs => rows.map .replace ++ layerActions xs
  | first :: rest =>
    match layerActions rest with
    | .extend bs :: others => .extend (first :: bs) :: others
    | tail => .extend [first] :: tail

def group : ParametricAssembly.Layer Section → ParametricAssembly.Layer Batch
  | .imported f t => .imported f t
  | .own sections => .own ((layerActions sections).map fun
      | .extend bs => .extend (collect bs)
      | .expose e => .expose e
      | .replace row => .replace row)

/-- Reassemble the checked nominal spine in its actual application order. -/
def assemble (source : Source) : Decode (Entry Batch) := do
  let e ← ParametricAssembly.plan source
  return ⟨e.target,e.nodes.map (fun p => (p.1,group p.2)),e.checks⟩

def selected (source : Source) (ok : (assemble source).toOption.isSome) : Entry Batch :=
  (assemble source).toOption.get ok

theorem selected_exact (source : Source) (ok : (assemble source).toOption.isSome) :
    assemble source = .ok (selected source ok) := by
  unfold selected
  generalize assemble source = value at ok ⊢
  cases value with
  | error msg => contradiction
  | ok e => rfl

/-- The operations on which a source depends may be supplied by an
external relation environment. Their signatures alone add no answers.
Each actual premise still needs a derivation or an external observation. -/
abbrev Providers := List (String × List (SortExpr (Parameter [])))

def checkProviders (H : Sorts) (ps : Providers) : Decode (List (Scheme H Judgment)) :=
  ps.mapM fun (name,ts) => do
    let fields := ParametricDecode.judgment.slots 0 (← ts.mapM (confirm H))
    return ⟨[],.nil,⟨⟨name,fields,[]⟩,.ordinary⟩⟩

def withProviders (c : Context) (ps : Providers) : Decode Context := do
  let js ← checkProviders (heads c.families) ps
  checkNames ⟨c.families,{c.signature with judgments := c.signature.judgments ++ js}⟩

theorem provider_rules {c c' : Context} {ps : Providers}
    (read : withProviders c ps = .ok c') :
    ∃ js, checkProviders (heads c.families) ps = .ok js ∧
      c' = ⟨c.families,{c.signature with judgments := c.signature.judgments ++ js}⟩ := by
  unfold withProviders at read
  cases h : checkProviders (heads c.families) ps with
  | error msg => rw [h] at read; contradiction
  | ok js =>
    refine ⟨js,rfl,?_⟩
    rw [h] at read
    change checkNames ⟨c.families,{c.signature with judgments := c.signature.judgments ++ js}⟩ =
      .ok c' at read
    unfold checkNames at read
    split at read <;> split at read <;> first | contradiction | exact (Except.ok.inj read).symm

/-- Use the checked projection of every supplying theory. -/
def read (library : List (String × Decode Dependency)) (entry : Entry Batch) : Decode ParametricAssembly.Export :=
  ParametricAssembly.assembleWith (fun file => library.lookup file) Except.ok entry

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations
