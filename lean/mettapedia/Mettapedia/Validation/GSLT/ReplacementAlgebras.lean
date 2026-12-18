module

public import Mettapedia.Validation.GSLT.ReplacementMaps
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
meta import Mettapedia.Validation.GSLT.ReplacementMaps

/-!
# Why an interpretation needs the declared algebra

The source permits a singleton vector to stand for its only member.
Two carriers have exactly the same typed field and different
equational theories. Forgetting the flattening law loses this actual
equation. Reversing the change adds it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReplacementAlgebras

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef ModuleSource WellSorted EquationSemantics
open ReplacementMaps (a)

def elt : GrammarRule := {
  label := "Seed", category := "A", params := [], syntaxPattern := [] }
def carrier : GrammarRule := {
  label := "Together", category := "A", syntaxPattern := []
  params := [.simple "items" (.collection .vec a)]
  algebra? := some ⟨true,none⟩ }
def changed : GrammarRule := { carrier with label := "Row", algebra? := none }
def palette (g : GrammarRule) : Value := {
  entries := [
    newItem 0 .sort "A" (.sort "A"),
    newItem 0 .term elt.label (.term elt),
    newItem 0 .term g.label (.term g)] }

def singleton := Pattern.collection .vec [.apply "Seed" []] none
def seed := Pattern.apply "Seed" []
def source := flattenRaw "source" (palette carrier)
def target := flattenRaw "target" (palette changed)

#guard checkReplacementTyping carrier changed
#guard checkReplacementTyping changed carrier
def refusesChange (old new : GrammarRule) := match elaborateReplacement (palette old) ⟨old.label,new⟩ with
  | .error (.replaceAlgebra _ _) => true
  | _ => false

#guard refusesChange carrier changed
#guard refusesChange changed carrier

def combined := { carrier with algebra? := some ⟨true,some elt.label⟩ }

#guard refusesChange combined {changed with algebra? := some ⟨false,some elt.label⟩}
#guard refusesChange combined {changed with algebra? := some ⟨true,some "Missing"⟩}

def renamed : Option Value := do
  let first ← (elaborateReplacement (palette combined) ⟨carrier.label,{combined with label := "Row"}⟩).toOption
  let second ← (elaborateReplacement first ⟨"Seed",{elt with label := "Blank"}⟩).toOption
  let third ← (elaborateReplacement second ⟨"Blank",{elt with label := "Zero"}⟩).toOption
  (elaborateReplacement third ⟨"Row",{combined with label := "Rows", algebra? := some ⟨true,some "Zero"⟩}⟩).toOption

#guard renamed.any fun v => (flattenRaw "final" v).terms.any fun g =>
  g.label == "Rows" && g.algebra? == some ⟨true,some "Zero"⟩

theorem collapses : Equivalent .empty source singleton seed := by
  have algebra : AlgebraRule source carrier .vec ⟨true,none⟩ :=
    ⟨by decide +kernel,rfl,⟨"items",rfl⟩,by simp⟩
  have closed : HasType source FreeTypeContext.empty [] singleton a :=
    checkHasType_sound (by decide +kernel)
  exact ⟨1,.rel _ _ (.apply .hole (.inl (.singleton algebra rfl ⟨_,_,closed⟩)))⟩

theorem staysSeparate : ¬ Equivalent .empty target singleton seed := by
  rw [Equivalent,equivalentSetoid_structural _ _ (by decide +kernel)]
  intro h
  have eq : singleton = seed := (equivalent_iff_eq_of_isEquationFree (relEnv := .empty)
    (language := target) (by decide +kernel)).mp h
  cases eq

#print axioms collapses
#print axioms staysSeparate

end Mettapedia.Validation.GSLT.ReplacementAlgebras
