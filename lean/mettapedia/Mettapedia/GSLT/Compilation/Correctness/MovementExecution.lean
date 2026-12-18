module

public import Mettapedia.GSLT.Compilation.Correctness.MovementSelections

/-!
# Execution at the selected origins of a mixed presentation

A declaration may be selected by a module application in a family of
files. The syntax reader retains all parse alternatives. A successful
call uses the sorts, terms and equation witnesses of its own reading.
Its root rule has an address in the selected source statement list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.LanguageDef.Parametric (Ty)
open FamilyFormation

/-- An import identifies which theory of the corresponding file supplies
its declarations. The expression itself still decides which declarations
are used and at which instances. -/
structure Application where
  target : Path
  arguments : List Expr := []

def Application.read (x : Application) (tree : Atom) :=
  Mettapedia.GSLT.LanguageDef.ModuleSource.Movements.read tree x.target x.arguments

variable (choices : Files Application)

def decode (files : Files Atom) : Option (Files Authored) := do
  guard (choices.library.map Prod.fst).Nodup
  let lib ← files.library.mapM fun (file,tree) => do
    let choice ← choices.library.lookup file
    return (file,← (choice.read tree).toOption)
  return ⟨lib,← (choices.main.read files.main).toOption⟩

def read (level : Nat) (positions : List Nat) (files : Files Atom) : Option Assembly := do
  let docs ← decode choices files
  let p ← (collect docs).toOption
  p.issue level positions

def Selected (files : Files Atom) (s : Assembly) : Prop :=
  ∃ docs, decode choices files = some docs ∧ ∃ p, collect docs = .ok p ∧ p.Presents s

theorem selected {files : Files Atom} {s : Assembly} {level positions}
    (seen : read choices level positions files = some s) : Selected choices files s := by
  simp only [read,bind,Option.bind_eq_some_iff,option_iff] at seen
  obtain ⟨docs,decoded,p,parsed,produced⟩ := seen
  exact ⟨docs,decoded,p,parsed,p.sound produced⟩

theorem selected_from {files : Files Atom} {s : Assembly}
    (available : Selected choices files s) :
    ∃ n, ∀ k ≥ n, ∃ addresses, read choices k addresses files = some s := by
  obtain ⟨docs,decoded,p,parsed,valid⟩ := available
  obtain ⟨n,h⟩ := p.complete valid
  refine ⟨n,fun k le => ?_⟩
  obtain ⟨i,atIndex⟩ := h k le
  exact ⟨i,by simp [read,decoded,parsed,Except.toOption,atIndex]⟩

variable (R : Reader) (input : Files String) (s : Assembly)
  {V : Type} [DecidableEq V] (B : Frame (ParametricSource.objects s.typed.signature V))
  [DecidableEq B.Names] (C : GuardedPremises.Interpretation B) (q : Request s.typed.signature B)

def Origin (s : Assembly) (i : FamilyFormation.Position s.typed.signature)
    (location : Position) : Prop :=
  s.origins[i.val]? = some location ∧
  location.declaration.name = (s.typed.signature.rules.get i).body.label

theorem unique_origin {files : Files Atom} (chosen : Selected choices files s)
    (i : FamilyFormation.Position s.typed.signature) : ∃! loc, Origin s i loc := by
  obtain ⟨_,_,p,_,accepted⟩ := chosen
  have indexed := congrArg (fun xs => xs[i.val]?) (p.labels accepted)
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some] at indexed
  obtain ⟨loc,atIndex,name⟩ := Option.map_eq_some_iff.mp indexed.symm
  exact ⟨loc,⟨atIndex,name⟩,fun other evidence => Option.some.inj (evidence.1.symm.trans atIndex)⟩

/-- A common level suffices for the syntax trees and all declaration
choices. Larger levels can renumber the choices, so the addresses
are relative to each level. -/
theorem source_iff :
    (∃ h positions p, (p,s) ∈ R.enumerate input (read choices h positions) h) ↔
      ∃ files, R.Parses input files ∧ Selected choices files s := by
  constructor
  · rintro ⟨h,positions,p,yes⟩
    obtain ⟨files,parsed,chosen⟩ :=
      (R.enumerate_iff input (read choices h positions) s).mp ⟨h,p,yes⟩
    exact ⟨files,parsed,selected choices chosen⟩
  · rintro ⟨files,parsed,chosen⟩
    obtain ⟨p,hp⟩ := (R.fileTrees_iff input files).mpr parsed
    have parts := hp
    simp only [Reader.fileTrees,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at parts
    obtain ⟨_,lib,_,front,_⟩ := parts
    obtain ⟨i,u⟩ := R.trees_eventually lib
    obtain ⟨j,v⟩ := R.syntax_eventually front
    obtain ⟨k,w⟩ := selected_from choices chosen
    let level := max (max i j) k
    obtain ⟨addresses,readAt⟩ := w level (le_max_right ..)
    have reached : R.interpret input (read choices level addresses) p = some s := by
      rw [Reader.interpret,hp,Option.bind_some,readAt]
    exact ⟨level,addresses,p,List.mem_flatMap.mpr
      ⟨p.imports,u level (le_trans (le_max_left ..) (le_max_left ..)),
        List.mem_filterMap.mpr ⟨p.main,v level (le_trans (le_max_right ..) (le_max_left ..)),
          Option.map_eq_some_iff.mpr ⟨s,reached,rfl⟩⟩⟩⟩

attribute [local instance] Paths.pointEq

theorem execution :
    (∃ h positions p moves, (p,s) ∈ R.enumerate input (read choices h positions) h ∧
      Paths.replay s.typed.signature B C q moves) ↔
      (∃ files, R.Parses input files ∧ Selected choices files s) ∧
        PathConversion.AnswersTo (Paths.observe s.typed.signature B)
          (program s.typed.signature B C) q := by
  rw [← Paths.executable,← source_iff]
  constructor
  · rintro ⟨h,i,p,moves,parsed,valid⟩
    exact ⟨⟨h,i,p,parsed⟩,moves,valid⟩
  · rintro ⟨⟨h,i,p,parsed⟩,moves,valid⟩
    exact ⟨h,i,p,moves,parsed,valid⟩

variable {p : Reader.Parse} {level : Nat} {positions : List Nat} {k : Site s.typed.signature}
  {Ω : List (Ty (ParametricDecode.heads s.typed.families) V)}
  {σ : ArgumentsAt s.typed.signature (V := V) k.position}
  {values : SourceBindings.Candidate k σ B Ω}
  {rest : Paths.Record s.typed.signature B}

theorem source_position (seen : R.interpret input (read choices level positions) p = some s)
    (accepted : Paths.replay s.typed.signature B C q
      (.enter (.inl (.inl (.rule k Ω σ values))) :: rest)) :
    (∃! loc, Origin s k.position loc) ∧ Paths.Used s.typed.signature B C q k Ω σ values := by
  obtain ⟨files,_,chosen⟩ := (R.interpret_iff input (read choices level positions) s).mp ⟨p,seen⟩
  exact ⟨unique_origin choices s (selected choices chosen) k.position,
    Paths.direct s.typed.signature B C accepted⟩

theorem converted_position (seen : R.interpret input (read choices level positions) p = some s)
    {u : PathConversion.Use (Request s.typed.signature B)}
    (accepted : Paths.replay s.typed.signature B C q
      (.enter (.inl (.inr (u,.rule k Ω σ values))) :: rest)) :
    (∃! loc, Origin s k.position loc) ∧ PathConversion.aligned (Paths.observe s.typed.signature B) q u ∧
      Paths.Used s.typed.signature B C u.center k Ω σ values := by
  obtain ⟨files,_,chosen⟩ := (R.interpret_iff input (read choices level positions) s).mp ⟨p,seen⟩
  exact ⟨unique_origin choices s (selected choices chosen) k.position,
    Paths.transported s.typed.signature B C accepted⟩

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements.execution
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements.source_position
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements.converted_position
