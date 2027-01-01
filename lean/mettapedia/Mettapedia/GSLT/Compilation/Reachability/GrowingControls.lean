module

public import Mettapedia.GSLT.Compilation.Reachability.Growing

/-!
# An added choice and a former normal form

The first addition affects a source with a known successor. The
second affects an old leaf. Both changes matter to the same question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability.Colours

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic

def colour : Pattern := .apply "color" []
def red : Pattern := .apply "red" []
def blue : Pattern := .apply "blue" []

def word (name : String) : GrammarRule :=
  { label := name, category := "Term", params := [], syntaxPattern := [.terminal name] }

def rule (name : String) (s t : Pattern) : RewriteRule :=
  { name := name, typeContext := [], premises := [], left := s, right := t,
    bindings := some { dependencies := [] } }

def original : LanguageDef.Source :=
  { name := "Colours", types := ["Term"], terms := [word "color", word "red"],
    equations := [], rewrites := [rule "Red" colour red] }

def choice : LanguageDef.Source :=
  { original with terms := original.terms ++ [word "blue"],
                  rewrites := original.rewrites ++ [rule "Blue" colour blue] }

def change : LanguageDef.Source :=
  { choice with rewrites := choice.rewrites ++ [rule "Replace" red blue] }

def one := CoreLanguageDef.ofResolved original (by decide +kernel)
def two := CoreLanguageDef.ofResolved choice (by decide +kernel)
def three := CoreLanguageDef.ofResolved change (by decide +kernel)

theorem branch : Extension one two .empty .empty := by
  constructor
  · simp only [one,two,CoreLanguageDef.presentation_ofResolved,choice]
    exact List.subset_append_left _ _
  · simp [one,two,choice]
  · simp [one,two,choice]
  · exact RelationEnv.empty_le _

theorem replace : Extension two three .empty .empty := by
  constructor
  · simp [two,three,change]
  · simp [two,three,change]
  · simp [two,three,change]
  · exact RelationEnv.empty_le _

def first : Catalogue .empty one.presentation Pattern :=
  singleton .empty one.presentation (by decide +kernel) .syntax
def second : Catalogue .empty two.presentation Pattern :=
  singleton .empty two.presentation (by decide +kernel) .syntax
def third : Catalogue .empty three.presentation Pattern :=
  singleton .empty three.presentation (by decide +kernel) .syntax

def names : Representatives first := ⟨id,fun _ hs => hs,fun _ _ => rfl⟩
def nextNames : Representatives second := ⟨id,fun _ hs => hs,fun _ _ => rfl⟩

def old := first.evaluate 2 2 colour
def enlarged := names.continueAt second 2 3 old
def updated := nextNames.continueAt third 2 3 enlarged

theorem answered :
    old.finished = true ∧ old.forms = [red] ∧
    enlarged.finished = true ∧ enlarged.forms.Perm [red, blue] ∧
    updated.finished = true ∧ updated.forms = [blue] := by
  decide +kernel

/-- Even at zero new visits we know red is reachable. Its old
classification cannot be used to call it a normal form. -/
theorem resumed_from_cut :
    let prefixRun := first.evaluate 2 1 colour
    let continued := names.continueAt second 2 0 prefixRun
    prefixRun.finished = false ∧ continued.finished = false ∧ red ∈ continued.found ∧
    continued.forms = [] ∧ red ∉ (second.evaluate 2 0 colour).found ∧
    (names.continueAt second 2 3 prefixRun).rows.Perm (second.evaluate 2 3 colour).rows := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,?_⟩
  exact names.as_fresh second branch (s := colour) ⟨rfl,rfl⟩ (first.valid_run 2 1 colour)
    (budget := 2) (visits := 3) (by decide +kernel)

/-- A new successor is missed when only the old leaves are revisited. -/
theorem leaves_do_not_suffice :
    let wrong := BottomUp.ReferenceSearch.Search.run (second.next 2 .any) 3
      (old.retry fun x => decide (x = colour))
    wrong.finished = true ∧ blue ∉ wrong.found ∧ blue ∈ enlarged.forms := by
  decide +kernel

theorem can_and_must :
    (referenceStructure .empty one.presentation).sat Env.closed (.necessarily .any (.is red)) colour ∧
    (referenceStructure .empty two.presentation).sat Env.closed (.possibly .any (.is red)) colour ∧
    ¬ (referenceStructure .empty two.presentation).sat Env.closed (.necessarily .any (.is red)) colour := by
  have hc : IsState colour := ⟨rfl,rfl⟩
  have hr : IsState red := ⟨rfl,rfl⟩
  have full : (first.next 2 .any (first.key colour)).complete = true := by decide +kernel
  have rows : (first.next 2 .any (first.key colour)).targets = [first.key red] := by decide +kernel
  refine ⟨(first.must_iff hc hr full).mpr (by simp [rows]),
    branch.possible .any (first.possible hc hr (budget := 2) (label := .any) (by simp [rows])),?_⟩
  intro all
  have done : (second.next 2 .any (second.key colour)).complete = true := by decide +kernel
  have seen : blue ∈ (second.next 2 .any (second.key colour)).targets := by decide +kernel
  have same := (second.must_iff hc hr done).mp all blue seen
  exact (by decide +kernel : blue ≠ second.key red) same

/-- The state red is still reachable at the third stage. It cannot
be returned as a normal form there. -/
theorem old_answer_reopened :
    (referenceStructure .empty three.presentation).sat Env.closed (reachFormula [red]) colour ∧
    ¬ (referenceStructure .empty three.presentation).sat Env.closed (normalForm red) colour := by
  have hc : IsState colour := ⟨rfl,rfl⟩
  have hr : IsState red := ⟨rfl,rfl⟩
  have hit := first.reported hc hr (budget := 2) (visits := 2)
    (by decide +kernel)
  have before := names.valid second branch hc (first.valid_run 2 2 colour) 2 3
  have decided := nextNames.decides third replace hc hr before
    (budget := 2) (visits := 3) answered.2.2.2.2.1
  exact ⟨(branch.trans replace).reach hit.1,
    fun yes => (by decide +kernel : third.key red ∉ updated.forms) (decided.mpr yes)⟩

end Mettapedia.GSLT.Compilation.Reachability.Colours
