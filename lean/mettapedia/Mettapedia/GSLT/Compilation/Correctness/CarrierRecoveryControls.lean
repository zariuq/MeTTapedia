module

public import Mettapedia.GSLT.Compilation.Correctness.CarrierRecovery
public import Mettapedia.GSLT.LanguageDef.NamedPresentation

/-!
# An applied collection and an unqualified literal

At a directional root the carrier is not supplied from outside.
The two rules below have identical unwrapped presentations but allow
different instances. A second example fixes the sort and varies only
the declaration. The same issue can arise in a premise under a binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CarrierChoices.Controls

open Mettapedia.OSLF.MeTTaIL Syntax
open CoreReduction (unwrap bareLabels)
open CollectionViews (Choice)
def constant (label : String) : GrammarRule where
  label := label
  category := "Item"
  params := []
  syntaxPattern := [.terminal label]

def group (k : CollType) : GrammarRule where
  label := "Group"
  category := "Item"
  params := [.simple "xs" (.collection k (.base "Item"))]
  syntaxPattern := [.nonTerminal "xs"]
  collectionRepresentation := .bare

def literal (k : CollType) : Pattern := .collection k [.apply "Seed" []] none
def marked (k : CollType) := Pattern.apply "Group" [literal k]

def select (p : Pattern) : Prepared :=
  ⟨⟨"Select",[],[],p,.apply "Chosen" [],none⟩,[],[]⟩

def language (k : CollType) (p : Pattern) :=
  LanguageDef.Source.ofRows "Groups" [.plain "Item"] [constant "Seed", constant "Chosen", group k]
    [] [(select p).rule]

/-- Compare the actual checked cores, including binding declarations. -/
def core (l : LanguageDef.Source) := l.toCore.toOption.map CoreLanguageDef.language

def raw (k : CollType) := select (literal k)
def explicitRoot (k : CollType) := select (marked k)

theorem same_core (k : CollType) :
    (core (language k (marked k))).isSome ∧
    core (language k (marked k)) = core (language k (literal k)) := by
  cases k <;> decide +kernel

/-- Only the written application constrains the source to Item.
A structural collection can fire the literal rule. -/
theorem directional (k : CollType) :
    let l := language k (literal k)
    let available := fun (_ : List (Choice l)) (_ : Prepared) => true
    let a := permitted l available (explicitRoot k) (raw k)
    let b := permitted l available (raw k) (raw k)
    a [some ⟨2,by change 2 < 3; decide⟩] ∧ b [some ⟨2,by change 2 < 3; decide⟩] ∧
      a [none] = false ∧ b [none] := by
  cases k <;> decide +kernel

/-- If the expected sort fixes the unique carrier, removing the same
wrapper at that site preserves all choices. -/
theorem fixed_sort (k : CollType) :
    let l := language k (literal k)
    lossless l (fun cs _ => cs == [some ⟨2,by change 2 < 3; decide⟩]) (explicitRoot k) (raw k) := by
  cases k <;> decide +kernel

theorem no_recovery (k : CollType) :
    ¬ ∃ decode : Option LanguageDef.Source → Bool, ∀ p : Pattern,
      decode (core (language k p)) =
        permitted (language k (literal k)) (fun _ _ => true) (select p) (raw k) [none] := by
  rintro ⟨decode,agree⟩
  have wrong := (agree (marked k)).symm.trans
    ((congrArg decode (same_core k).2).trans (agree (literal k)))
  have d := directional k
  exact Bool.false_ne_true (d.2.2.1.symm.trans (wrong.trans d.2.2.2))

def other (k : CollType) := Pattern.apply "More" [literal k]

def pair (k : CollType) (p : Pattern) : LanguageDef.Source :=
  {language k p with terms := [constant "Seed", constant "Chosen", group k,
    {group k with label := "More",syntaxPattern := [.terminal "other",.nonTerminal "xs"]}]}

def inside (p : Pattern) : Prepared :=
  let r := select (.apply "Seed" [])
  { r with rule := {r.rule with premises := [.relationQuery "see" [.lambda (some "z") p]]} }

/-- Endpoint sorts alone do not decide whether an explicit occurrence
denotes Group or More. Testing the exact same sort in a premise under a
binder still requires the declared identity. -/
theorem same_sort (k : CollType) :
    let l := pair k (literal k)
    let i : Fin l.terms.length := ⟨2,by change 2 < 4; decide⟩
    let j : Fin l.terms.length := ⟨3,by change 3 < 4; decide⟩
    let sameItem := fun cs (_ : Prepared) => cs == [some i] || cs == [some j]
    let a := permitted l sameItem (select (marked k)) (raw k)
    let b := permitted l sameItem (select (other k)) (raw k)
    (core (pair k (marked k))).isSome ∧
    core (pair k (marked k)) = core (pair k (other k)) ∧
    atSort l (k,.base "Item") (some i) ∧ atSort l (k,.base "Item") (some j) ∧
    a [some i] ∧ a [some j] = false ∧ b [some i] = false ∧ b [some j] ∧
    lossless l sameItem (inside (marked k)) (inside (literal k)) = false := by
  cases k <;> simp only [atSort] <;> decide +kernel

#print axioms same_core
#print axioms no_recovery
#print axioms fixed_sort
#print axioms same_sort

end Mettapedia.GSLT.Compilation.Correctness.CarrierChoices.Controls
