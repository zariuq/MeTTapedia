module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

/-!
# Comparing typed module inputs before interpreting their declarations

Two source readers can expose the same final sort spelling even
when they have used different arguments, imported different theories
or performed different exports. Compare the selected application
graph and the complete local actions before applying either. A match
then gives the same reading in every supplying library.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ParametricDeclarations (Batch)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

deriving instance DecidableEq for ParametricDeclarations.Block
deriving instance DecidableEq for ParametricExports.Action
deriving instance DecidableEq for Layer
deriving instance DecidableEq for Entry

def spellLayer : Layer Atom → Decode (Layer Batch)
  | .imported file name => .ok (.imported file name)
  | .own raw => return .own (← syntaxBlocks raw)

def spellNode (node : Link × Layer Atom) : Decode (Link × Layer Batch) := do
  return (node.1, ← spellLayer node.2)

def spellEntry (src : Entry Atom) : Decode (Entry Batch) := do
  return ⟨src.target,← src.nodes.mapM spellNode,src.checks⟩

private theorem layer_read {x y} (spelled : spellLayer x = .ok y) (lib : Library) :
    provide lib syntaxBlocks x = provide lib Except.ok y := by
  cases x with
  | imported => cases spelled; rfl
  | own raw =>
    rw [spellLayer] at spelled
    obtain ⟨actions,h,eq⟩ := bind_ok spelled
    obtain rfl := Except.ok.inj eq
    rw [provide,h]
    rfl

private theorem nodes_read {xs : List (Link × Layer Atom)} {ys} (spelled : xs.mapM spellNode = .ok ys) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    ∀ lib, (xs.map Prod.snd).mapM (provide lib syntaxBlocks) =
      (ys.map Prod.snd).mapM (provide lib Except.ok) := by
  induction xs generalizing ys with
  | nil => cases spelled; exact ⟨rfl,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at spelled
    obtain ⟨next,hn,tail⟩ := bind_ok spelled
    obtain ⟨rest,hr,eq⟩ := bind_ok tail
    obtain rfl := Except.ok.inj eq
    rw [spellNode] at hn
    obtain ⟨layer,read,e⟩ := bind_ok hn
    obtain rfl := Except.ok.inj e
    obtain ⟨links,content⟩ := ih hr
    refine ⟨by simp [links],fun lib => ?_⟩
    simp only [List.map_cons,List.mapM_cons,layer_read read lib,content lib]

theorem same_inputs {src : Entry Atom} {target : Entry Batch}
    (seen : spellEntry src = .ok target) :
    src.target = target.target ∧ src.links = target.links ∧ src.checks = target.checks ∧
      ∀ lib, src.inputs.mapM (provide lib syntaxBlocks) =
        target.inputs.mapM (provide lib Except.ok) := by
  unfold spellEntry at seen
  obtain ⟨ys,parts,eq⟩ := bind_ok seen
  obtain rfl := Except.ok.inj eq
  have paired := nodes_read parts
  exact ⟨rfl,paired.1,rfl,paired.2⟩

theorem same_reading {src : Entry Atom} {target : Entry Batch}
    (seen : spellEntry src = .ok target) (lib : Library) :
    assembleWith lib syntaxBlocks src = assembleWith lib Except.ok target := by
  obtain ⟨name,links,checks,supplies⟩ := same_inputs seen
  unfold assembleWith
  rw [name,links,checks,supplies lib]

def spellTree (tree : Atom) : Decode (Entry Batch) := do
  spellEntry (← plan (← decompose tree))

def sources (lib : List (String × Dependency)) : List (String × Decode Dependency) :=
  lib.map fun p => (p.1,Except.ok p.2)

private theorem lookup_sources (lib : List (String × Dependency)) (file : String) :
    (sources lib).lookup file = (lib.lookup file).map Except.ok := by
  induction lib with
  | nil => rfl
  | cons p lib ih =>
    obtain ⟨name,child⟩ := p
    change ((name, Except.ok child) :: sources lib).lookup file = _
    rw [List.lookup_cons,List.lookup_cons]
    split <;> first | exact ih | rfl

/-- Agreement on the observed lexical declarations suffices before any
import is available. The comparison covers both successful readings
and all failures of the subsequent import and formation steps. -/
theorem readers {tree : Atom} {target : Entry Batch}
    (seen : spellTree tree = .ok target) (lib : List (String × Dependency)) :
    read lib tree = ParametricDeclarations.read (sources lib) target := by
  unfold spellTree at seen
  obtain ⟨src,parsed,h⟩ := bind_ok seen
  obtain ⟨selected,entry,spelled⟩ := bind_ok h
  unfold read ParametricDeclarations.read
  rw [parsed]
  change (do
      let e ← plan src
      assembleWith (fun file => (lib.lookup file).map Except.ok) syntaxBlocks e) = _
  rw [entry]
  change assembleWith (fun file => (lib.lookup file).map Except.ok) syntaxBlocks selected = _
  rw [same_reading spelled]
  simp only [lookup_sources]

#print axioms readers
#print axioms same_inputs
#print axioms same_reading

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly
