module

public import Mettapedia.GSLT.Compilation.Correctness.VisitMaps

/-!
# Typed occurrences through arbitrary admitted frames

A label keeps the proof tree, its inner typing judgment and the
formation chosen at each inference. A complete observation also
names the ambient typing judgment, addressed position and opening
names. Replay uses the installed declarations at every visited root.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (Witness stepValid_equational_of_presentation)
open Mettapedia.GSLT.LanguageDef (mapPattern_id)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.GSLT.Control (Focus SortedSelection)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open ContextualReduction (Judgment)
open ModuleReplay (record)

structure Label (A : System) where
  question : Judgment
  proof : Witness
  sites : Orders A

variable {A B C : System} (f : A ⟶ B) (g : B ⟶ C)

namespace Label

def act (d : Label A) : Label B :=
  ⟨f.symbols.question d.question,f.symbols.proof d.proof,f.select d.sites⟩

theorem act_id (d : Label A) : d.act (𝟙 A) = d := by
  change Label.mk ((SymbolMap.identity A.stage).question d.question)
    ((SymbolMap.identity A.stage).proof d.proof) d.sites = d
  rw [SymbolMap.question_id,SymbolMap.proof_id]

theorem act_comp (d : Label A) : d.act (f ≫ g) = (d.act f).act g := by
  change Label.mk ((f.symbols.comp g.symbols).question d.question)
    ((f.symbols.comp g.symbols).proof d.proof) (g.select (f.select d.sites)) = _
  rw [SymbolMap.question_comp,SymbolMap.proof_comp]
  rfl

def visit (d : Label A) (s t : Pattern) : A.stage.Visit :=
  ⟨d.question,s,d.proof,t,d.sites.val⟩

def stated (i : Judgment) (s : Pattern) (d : Label A) (t : Pattern) :=
  i = d.question ∧ (d.visit s t).observed

def executed (i : Judgment) (s : Pattern) (d : Label A) (t : Pattern) :=
  i = d.question ∧ ∃ k, ∀ n ≥ k, A.stage.Offered n A.stage.result ∧ (d.visit s t).verify n

theorem executes (i : Judgment) (s : Pattern) (d : Label A) (t : Pattern) :
    executed i s d t ↔ stated i s d t := by
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,ready⟩
    exact ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ (ready k le_rfl).2
  · intro h
    obtain ⟨k,ready⟩ := (A.stage.joint (fun _ : Unit => d.visit s t)).mp (fun _ => h)
    exact ⟨k,fun n le => ⟨(ready n le).1,(ready n le).2 ()⟩⟩

theorem actual (i : Judgment) (s : Pattern) (d : Label A) (t : Pattern)
    (ok : stated i s d t) : Structural.Event.declared A.stage s d.proof t := by
  obtain ⟨k,ready⟩ := (d.visit s t).eventually ok.2
  have proof := ((d.visit s t).checked (ready k le_rfl)).2.1
  unfold Structural.Event.declared
  cases A.stage.reading with
  | presentation => exact proof
  | equational => exact stepValid_equational_of_presentation _ _ proof

theorem stated_iff (A : System) (keep : ContextualReduction.Record (SymbolMap.reader A.stage))
    (i : Judgment) (x y : Pattern) :
    (∃ d : Label A, stated i x d y ∧ keep i d.proof d.sites.val) ↔
      ContextualReduction.sourceDerivation A.stage.provider (SymbolMap.reader A.stage)
        A.stage.entry.source keep i x y := by
  constructor
  · rintro ⟨d,⟨rfl,tr,ok,eq⟩,seen⟩
    exact ⟨d.proof,tr,ok,by erw [eq]; exact seen⟩
  · rintro ⟨w,tr,ok,seen⟩
    let ids := TypedFirings.visits tr
    exact ⟨⟨i,w,⟨ids.map (record _),ids,rfl,ok⟩⟩,⟨rfl,tr,ok,rfl⟩,seen⟩

theorem carry (i s d t) (h : stated i s d t) : stated (f.symbols.question i)
    (f.symbols.term s) (d.act f) (f.symbols.term t) :=
  ⟨congrArg f.symbols.question h.1,f.symbols.submitted (d.visit s t) _ h.2 (f.legal d.sites)⟩

end Label

structure Event (A : System) where
  question : Judgment
  start : Pattern
  place : Address
  focus : Focus (Label A)
  finish : Pattern

namespace Event

def act (e : Event A) : Event B :=
  ⟨f.symbols.question e.question,f.symbols.term e.start,e.place,
    e.focus.map f.symbols.presentation.symbols (Label.act f),f.symbols.term e.finish⟩

theorem act_id (e : Event A) : e.act (𝟙 A) = e := by
  obtain ⟨i,x,p,⟨xs,u,d,v⟩,y⟩ := e
  change Event.mk ((SymbolMap.identity A.stage).question i) ((SymbolMap.identity A.stage).term x) p
    ⟨xs,(SymbolMap.identity A.stage).term u,d.act (𝟙 A),(SymbolMap.identity A.stage).term v⟩
      ((SymbolMap.identity A.stage).term y) = _
  rw [SymbolMap.question_id,SymbolMap.term_id,SymbolMap.term_id,Label.act_id,
    SymbolMap.term_id,SymbolMap.term_id]

theorem act_comp (e : Event A) : e.act (f ≫ g) = (e.act f).act g := by
  let m := f.symbols.comp g.symbols
  change Event.mk (m.question e.question) (m.term e.start) e.place
    ⟨e.focus.openings,m.term e.focus.first,e.focus.proof.act (f ≫ g),m.term e.focus.last⟩
    (m.term e.finish) = _
  unfold m
  rw [SymbolMap.question_comp,SymbolMap.term_comp,SymbolMap.term_comp,Label.act_comp,
    SymbolMap.term_comp,SymbolMap.term_comp]
  rfl

variable (e : Event A)

def formed :=
  HasType A.stage.definition e.question.free e.question.ambient e.start e.question.input ∧
  HasType A.stage.definition e.question.free e.question.ambient e.finish e.question.output

def source := e.formed ∧ SortedSelection A.frames Label.stated e.question e.start e.place e.finish e.focus

def program := e.formed ∧ SortedSelection A.frames Label.executed e.question e.start e.place e.finish e.focus

theorem program_iff : e.program ↔ e.source := by
  have eq : Label.executed (A := A) = Label.stated := by
    funext j x d y
    exact propext (Label.executes j x d y)
  rw [program,eq]
  rfl

theorem carry (h : e.source) : (e.act f).source :=
  ⟨⟨f.symbols.presentation.terms.typed h.1.1,f.symbols.presentation.terms.typed h.1.2⟩,
    h.2.transport f.frames (Label.act f) (Label.carry f)⟩

theorem run (h : e.program) : (e.act f).program :=
  (e.act f).program_iff.mpr (e.carry f (e.program_iff.mp h))

def raw : Structural.Event :=
  ⟨e.start,e.start,e.place,⟨e.focus.openings,e.focus.first,e.focus.proof.proof,e.focus.last⟩,
    e.finish,e.finish,0,0⟩

theorem project (keeps : A.erases) (h : e.source) : Structural.Event.source A.stage e.raw := by
  have data := h.2.transport keeps Label.proof
    (S := fun _ => Structural.Event.declared A.stage)
    (fun i s d t ok => by simpa only [mapPattern_id] using Label.actual i s d t ok)
  simp only [mapPattern_id,Focus.map] at data
  exact ⟨rfl,data.erase,rfl⟩

theorem project_run (keeps : A.erases) (h : e.program) : Structural.Event.program A.stage e.raw :=
  (Structural.Event.check_iff _ _).mpr (e.project keeps (e.program_iff.mp h))

#print axioms Label.stated_iff
#print axioms program_iff
#print axioms carry
#print axioms project_run

end Event
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed
