module

public import Mettapedia.GSLT.Compilation.Correctness.FiringLocals
public import Mettapedia.GSLT.Compilation.Correctness.LocalCompletionControls

/-!
# Controls for changing local declarations
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedFirings.LocalExamples

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open TypedOccurrences (Fillers)
open ScopedPremiseCorrespondence
open TypedOccurrences.EmptySort (obj constant a b)

def V := TypeExpr.base "V"
def H := TypeExpr.base "H"
def K := TypeExpr.base "K"

def child : RewriteRule := ⟨"Child",[],[],a,b,none⟩

def parent (label : String) (locals : List (String × TypeExpr)) : RewriteRule :=
  ⟨label,locals,[.congruence a b],b,a,none⟩

def language := LanguageDef.Source.ofRows "Domain" [.plain "T",.plain "V",.plain "H",.plain "K"]
  [constant "A",constant "B"] [] [
    child, parent "Both" [("v",V),("h",H)], parent "Repeat" [("x",H),("y",V),("z",V)],
    parent "Other" [("x",K)]]

def reader := (TypedOccurrenceReader.read language []).toOption.get (by decide +kernel)
abbrev program := compile Engine.RelationEnv.empty reader.sites
def childSite : program.Site := (ModuleReplay.accept reader {position := 0}).get (by decide +kernel)
def both : program.Site := (ModuleReplay.accept reader {position := 1}).get (by decide +kernel)
def repeated : program.Site := (ModuleReplay.accept reader {position := 2}).get (by decide +kernel)
def other : program.Site := (ModuleReplay.accept reader {position := 3}).get (by decide +kernel)

def calls : List Witness := [.premiseStep (.rule 0 [] []) b [] []]
abbrev runAt (k : program.Site) :=
  Fires program (HasType language .empty) [V,H] obj obj b
    (.rule (program.index k).val [] calls) a [k,childSite]

theorem first : runAt both := by
  have pos : (program.index both).val = 1 := by decide +kernel
  rw [runAt,pos]
  exact (ModuleReplay.replay (OpenTypingSearch.typed language .empty) program [V,H] obj obj b a
    (.rule 1 [] calls) [both,childSite]).sound 17 (by decide +kernel)

theorem repeated_fires : runAt repeated := by
  have code : program.code both = program.code repeated := by
    change RequestInputs.encode .schematic (reader.sites.rule both) =
      RequestInputs.encode .schematic (reader.sites.rule repeated)
    rw [show reader.sites.rule both = parent "Both" [("v",V),("h",H)] by decide +kernel,
        show reader.sites.rule repeated = parent "Repeat" [("x",H),("y",V),("z",V)] by decide +kernel]
    rfl
  apply change_site first code.symm (by decide +kernel) (by decide +kernel)
    (by decide +kernel) _ (by decide +kernel)
  intro x Δ c _ seen
  exact False.elim (seen rfl)

theorem other_refused : ¬ runAt other := by
  intro step
  have shape : (program.formation other).locals = [("x",[],K)] := by decide +kernel
  obtain ⟨_,_,total⟩ := TypedOccurrences.firing_completion step (by rw [shape]; decide)
  rw [shape] at total
  obtain ⟨_,_,typed⟩ := total "x" [] K (by simp)
  have impossible : ∀ c ∈ language.terms, c.category ≠ "K" := by decide +kernel
  have mem := TypedOccurrences.supplied_in_context impossible typed
  exact (by decide : K ∉ [V,H]) mem

/-- Repeated domains retain their distinct occupants before contraction.
The fourth position uses the first V again. An assigned name needs no
extra evidence. -/
def source : TypedOccurrences.Context := [("x",[],V),("y",[],V),("h",[],H)]
def receiver : TypedOccurrences.Context := [("u",[],V),("w",[],H),("v",[],V),("r",[],V),("k",[],K)]
def fixed : Bindings := [("k",.bvar 3)]
def caller := [V,V,H,K]
abbrev judge := HasType language .empty

def assignments : Fillers judge caller [] source :=
  .missing rfl (.bvar 0) (.bvar rfl)
    (.missing rfl (.bvar 1) (.bvar rfl)
      (.missing rfl (.bvar 2) (.bvar rfl) .nil))

def receipt : Fillers judge caller fixed receiver :=
  let move := Fillers.select
    (by decide +kernel : Fillers.covers id [] source fixed receiver = true)
  move.transfer (List.map_id caller) (J := judge) (K := judge) (F := fun _ p => p)
    (fun _ _ _ h => by simpa using h) assignments

theorem repeated_values :
    (Fillers.slots fixed receiver).map (fun i => (receipt.values i).val) =
      [.bvar 0,.bvar 2,.bvar 1,.bvar 0] := by decide +kernel

theorem missing_value : Fillers.covers id [] source [] receiver = false := by decide +kernel

theorem wrong_telescope : Fillers.covers id [] source [] [("x",[H],V)] = false := by
  decide +kernel

/-- Going through a stage with just one V forgets the second choice.
Reselecting at the endpoints gives a different proof action. -/
def single : TypedOccurrences.Context := [("u",[],V)]
def forget : Fillers.Selection id [] source [] single :=
  Fillers.select (by decide +kernel)

def middle : TypedOccurrences.Context := [("u",[],V),("v",[],H)]
def along : Fillers.Selection id [] source [] source :=
  let f : Fillers.Selection id [] source [] middle := Fillers.select (by decide +kernel)
  let g : Fillers.Selection id [] middle [] source := Fillers.select (by decide +kernel)
  g.comp f

theorem routes_differ :
    along.transfer (List.map_id caller) (K := judge) (F := fun _ p => p)
      (fun _ _ _ h => by simpa using h) assignments ≠ assignments := by
  intro h
  let i : Fillers.Slot [] source := .next (.here rfl)
  have impossible := congrArg (fun w : Fillers judge caller [] source => (w.values i).val) h
  exact (by decide : Pattern.bvar 0 ≠ Pattern.bvar 1) impossible

theorem later_agreement {J : TypedOccurrences.Typing} {Γ}
    (w : Fillers J Γ [] source) :
    (forget.comp along).transfer (List.map_id Γ) (K := J) (F := fun _ p => p)
      (fun _ _ _ h => by simpa using h) w =
    (forget.comp (Fillers.Selection.identity [] source)).transfer (List.map_id Γ)
      (K := J) (F := fun _ p => p) (fun _ _ _ h => by simpa using h) w := by
  apply Fillers.equalize
  intro i
  cases i with
  | here => rfl
  | next i => nomatch i

#print axioms routes_differ
#print axioms later_agreement
#print axioms repeated_values
#print axioms missing_value
#print axioms wrong_telescope
#print axioms first
#print axioms repeated_fires
#print axioms other_refused

end Mettapedia.GSLT.Compilation.Correctness.TypedFirings.LocalExamples
