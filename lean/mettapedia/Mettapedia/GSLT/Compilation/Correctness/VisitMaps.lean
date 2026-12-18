module

public import Mettapedia.GSLT.Compilation.Correctness.VisitComposition
public import Mettapedia.GSLT.Control.SortedSelection

/-!
# Maps between typed presentations

A map chooses one legal image of each ordered list of formations.
Such a choice exists precisely when every allowed source formation
has an image at a finite level of the receiving declaration search.
An individual image can be checked without making a global choice.

The frame assignment records how the typing question changes on
entering a subterm. Erasing that index can also erase evidence of the
selected collection unit. Compatibility of the untyped frames is a
separate property.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Control (FrameRelation)
open ContextualReduction (Judgment)
open ModuleReplay (record accept_all)
open SymbolMap (Choice Ticket reader allowed)

namespace SymbolMap

variable {A B : Stage} (f : SymbolMap A B)

def covered : Prop :=
  ∀ i : Choice A, A.entry.source.RespectsAt A.definition i.position.val i.annotations.collections →
    ∃ n j, j ∈ f.menu n i

theorem destinations (all : f.covered) (a : List (Choice A))
    (ok : A.entry.source.Respects (reader A) a) :
    ∃ b : List (Choice B), B.entry.source.Respects (reader B) b ∧ List.Forall₂ f.matching a b := by
  induction a with
  | nil => exact ⟨[],by simp [ModuleGrammar.Entry.Respects],.nil⟩
  | cons i xs ih =>
    obtain ⟨n,j,h⟩ := all i (ok i (List.mem_cons_self ..))
    obtain ⟨fits,ready⟩ := (f.menu_iff n i j).mp h
    obtain ⟨bs,kept,others⟩ := ih (fun x mem => ok x (List.mem_cons_of_mem _ mem))
    refine ⟨j :: bs,?_,.cons fits others⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact (FormationChoices.authored_iff _ _ _).mp ⟨n,ready⟩
    · exact kept k m

theorem covered_iff : f.covered ↔
    ∀ xs, allowed A xs → ∃ ys, f.sends xs ys := by
  constructor
  · rintro all xs ⟨a,rfl,ok⟩
    obtain ⟨b,kept,ordered⟩ := f.destinations all a ok
    exact ⟨_,(f.sends_iff _ _).mpr ⟨a,b,rfl,rfl,kept,ordered⟩⟩
  · intro every i eligible
    have single : A.entry.source.Respects (reader A) [i] := by
      intro k mem
      obtain rfl := List.mem_singleton.mp mem
      exact eligible
    obtain ⟨ys,sent⟩ := every _ ⟨[i],rfl,single⟩
    obtain ⟨k,ready⟩ := f.supplied sent
    have hit := ready k le_rfl
    have accepted := (accept_all (reader A) _ [i]).mpr rfl
    rw [choices,accepted] at hit
    obtain ⟨b,chosen,rfl⟩ := List.mem_map.mp hit
    obtain ⟨j,_,hj,_,_⟩ := List.forall₂_cons_right_iff.mp
      (List.forall₂_map_right_iff.mp (List.mem_sections.mp chosen))
    exact ⟨k,j,hj⟩

end SymbolMap

namespace Typed

structure System where
  stage : Stage
  frames : FrameRelation Judgment

def System.erases (A : System) :=
  FrameRelation.Action .id (fun _ => ()) A.frames (.graph A.stage.places)

abbrev Orders (A : System) := {xs : List (Ticket A.stage) // allowed A.stage xs}

structure Arrow (A B : System) where
  symbols : SymbolMap A.stage B.stage
  frames : FrameRelation.Action symbols.presentation.symbols symbols.question A.frames B.frames
  select : Orders A → Orders B
  legal : ∀ a, symbols.sends a.val (select a).val

namespace Arrow

variable {A B C : System}

@[ext] theorem ext {f g : Arrow A B} (symbols : f.symbols = g.symbols)
    (choices : f.select = g.select) : f = g := by
  cases f
  cases g
  cases symbols
  cases choices
  rfl

theorem exists_iff (f : SymbolMap A.stage B.stage) :
    (∃ h : Arrow A B, h.symbols = f) ↔
      FrameRelation.Action f.presentation.symbols f.question A.frames B.frames ∧ f.covered := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h.frames,h.symbols.covered_iff.mpr (fun xs ok =>
      ⟨_,h.legal ⟨xs,ok⟩⟩)⟩
  · rintro ⟨frames,all⟩
    choose receive legal using fun a : Orders A => f.covered_iff.mp all a.val a.property
    exact ⟨⟨f,frames,fun a => ⟨receive a,f.received (legal a)⟩,legal⟩,rfl⟩

def identity (A : System) : Arrow A A where
  symbols := .identity A.stage
  frames := by
    rw [show (SymbolMap.identity A.stage).question = id from funext (SymbolMap.question_id A.stage)]
    exact .ident _
  select := id
  legal a := SymbolMap.sends_id a.property

def comp (f : Arrow A B) (g : Arrow B C) : Arrow A C where
  symbols := f.symbols.comp g.symbols
  frames := by
    rw [show (f.symbols.comp g.symbols).question = g.symbols.question ∘ f.symbols.question from
      funext (f.symbols.question_comp g.symbols)]
    exact f.frames.comp g.frames
  select := g.select ∘ f.select
  legal a := f.symbols.sends_comp g.symbols (f.legal a) (g.legal (f.select a))

end Arrow

instance : Category.{0} System where
  Hom := Arrow
  id := Arrow.identity
  comp := Arrow.comp
  id_comp _ := Arrow.ext (SymbolMap.ext (LanguageDef.SchematicTransport.PresentationMap.ext rfl rfl)) rfl
  comp_id _ := Arrow.ext (SymbolMap.ext (LanguageDef.SchematicTransport.PresentationMap.ext rfl rfl)) rfl
  assoc _ _ _ := Arrow.ext (SymbolMap.ext (LanguageDef.SchematicTransport.PresentationMap.ext rfl rfl)) rfl

def underlying : System ⥤ Stage where
  obj := System.stage
  map f := Arrow.symbols f

#print axioms Arrow.exists_iff
#print axioms underlying

end Typed
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
