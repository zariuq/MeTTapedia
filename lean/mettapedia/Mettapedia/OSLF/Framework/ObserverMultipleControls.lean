module

import all Init.Data.Repr

public import Mettapedia.OSLF.Framework.ObserverMultipleReconstruction
public import Mettapedia.OSLF.Framework.ObserverScopedControls

/-!
# Width-sensitive application controls

An instrument for a two-name continuation is added to the rho grammar.
The same field can have a zero-width occurrence. The supplied arities
choose which application operations are present in this extension.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Many

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {opened bags : List String} {arities : List ℕ}

namespace Controls

def declaration : GrammarRule where
  label := "ReceiveMany"
  category := "Proc"
  params := [.multiAbstractionNamed ["left","right"] "body"
    (.arrow (.multiBinder (.base "Name")) (.base "Proc"))]
  syntaxPattern := [.terminal "ReceiveMany"]

def language := {rhoCalc with terms := declaration :: rhoCalc.terms}

def field : Field :=
  ⟨⟨"ReceiveMany",1,0,none,"body","Name","Proc"⟩,["left","right"]⟩

def extended := extension language .hashBag ["ReceiveMany"] ["Proc"] [0,2]

theorem selected : fields language ["ReceiveMany"] = [field] := by decide +kernel

theorem validated : extended.validate.isEmpty = true := by decide +kernel

theorem two : Available extended .hashBag field 2 := by
  constructor
  · unfold Opening; decide +kernel
  · unfold Isolated; decide +kernel
  · unfold Isolated; decide +kernel
  · decide +kernel

theorem empty : Available extended .hashBag field 0 := by
  constructor
  · unfold Opening; decide +kernel
  · unfold Isolated; decide +kernel
  · unfold Isolated; decide +kernel
  · decide +kernel

def body := Pattern.apply "POutput" [.bvar 0,.apply "PDrop" [.bvar 1]]
def channel := Pattern.apply "NQuote" [.apply "PZero" []]

def input (n : ℕ) (names : List String) (p : Pattern) :=
  Pattern.apply "ReceiveMany" [.multiLambda n names p]

/-- The second argument is open. Failing to lift it through the first
substitution would replace its free index with the first argument. -/
theorem ordered (base : BasePremiseEvaluator) (names : List String) :
    Applied base extended .hashBag field 2 (input 2 names body) [channel,.bvar 0]
      (.apply "POutput" [.bvar 0,.apply "PDrop" [channel]]) := by
  refine (applied_iff two (args := [.multiLambda 2 names body]) rfl
    (names := names) (body := body) rfl rfl _).mpr ?_
  simp [instantiate,body,instantiateBVar,instantiateBVarAt,liftBVars,liftBVars_zero]

theorem no_capture (base : BasePremiseEvaluator) :
    ¬ Applied base extended .hashBag field 2 (input 2 [] body) [channel,.bvar 0]
      (.apply "POutput" [channel,.apply "PDrop" [channel]]) := by
  intro h
  have wrong := (applied_iff two (args := [.multiLambda 2 [] body]) rfl
    (names := []) (body := body) rfl rfl _).mp h
  simp [instantiate,body,channel,instantiateBVar,instantiateBVarAt,liftBVars] at wrong

theorem zero_width (base : BasePremiseEvaluator) (p : Pattern) :
    Applied base extended .hashBag field 0 (input 0 [] p) [] p :=
  (applied_iff empty (args := [.multiLambda 0 [] p]) rfl
    (names := []) (body := p) rfl rfl _).mpr rfl

theorem width_not_generated (base : BasePremiseEvaluator) (args : List Pattern) (y : Pattern) :
    ¬ Step base extended (.apply (label field 1) args) y := by
  intro h
  obtain ⟨r, hr, _, matched, _⟩ := match_of_step h
  rw [matchPatternForRule_eq_syntactic] at matched
  have member : r ∈ extended.rewrites.filter (potential (label field 1)) :=
    List.mem_filter.mpr ⟨hr,potential_of_match matched⟩
  have e : extended.rewrites.filter (potential (label field 1)) = [] := by decide +kernel
  rw [e] at member
  cases member

end Controls

end Many

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

