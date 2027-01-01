module

import all Init.Data.Repr
public import Mettapedia.OSLF.Framework.ObserverRawReconstruction
public import Mettapedia.OSLF.Framework.ObserverMixedControls

/-!
# Single-step controls and the necessity of coverage

These are statements about the contextual relation itself. The first
control uses every ordinary context move, including the unfiltered
authored moves. The second control removes the instruments. The third
shows the specific loss incurred by restricting an input experiment to
closed object-language arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Raw

open CanonicalBags DerivedContexts

local infix:50 " ≃ₛ " => structural.r

open Mettapedia.GSLT.LanguageDef.WellSorted

theorem mixed (base : BasePremiseEvaluator) :
    Bisimilar base Witness.extensions Witness.source Witness.renamed ∧
    ¬ Bisimilar base Witness.extensions Witness.source Witness.captured ∧
    ¬ Bisimilar base Witness.extensions Witness.source Witness.repeated := by
  refine ⟨bisimilar_of_same Witness.equivalent,?_,?_⟩
  · exact fun h => Witness.binder_changed (structural_iff.mpr ((reconstruction Witness.visible).mp h))
  · exact fun h => Witness.multiplicity_changed
      (structural_iff.mpr ((reconstruction Witness.visible).mp h))

namespace Missing

open ObserverExtension.Gap

theorem no_move : ¬ Move base inertPair p q := by
  rintro ⟨x,y,_,move,_⟩
  exact inertPair_no_step base x y move

def alike (p q : Pattern) := ∀ b, observes b p ↔ observes b q

theorem blind : IsInstrumentBisimulation base inertPair alike where
  flip h b := (h b).symm
  barbs h b := (h b).mp
  forward _ _ _ move := (no_move move).elim
  packed _ _ _ move := (no_move move).elim
  peel _ _ _ _ move := (no_move move).elim

theorem before (base : BasePremiseEvaluator) : Bisimilar base inertPair termC termD := by
  refine ⟨alike,blind,?_⟩
  intro b
  cases b with
  | bundle c =>
    change "C" = argsLabel c ↔ "D" = argsLabel c
    have left : "C" ≠ argsLabel c := by
      intro e
      have first := congrArg (·.toList.head?) e
      simp [argsLabel] at first
    have right : "D" ≠ argsLabel c := by
      intro e
      have first := congrArg (·.toList.head?) e
      simp [argsLabel] at first
    exact iff_of_false left right
  | _ => simp [observes,termC,termD,bag]

theorem after (base : BasePremiseEvaluator) : ¬ Bisimilar base extended termC termD := by
  have vis : Visible extended .hashBag termC :=
    .constructor (by unfold Opening; decide +kernel) (fun _ h => nomatch h) (by simp)
  intro h
  have eq := no_args (structural_iff.mpr ((reconstruction vis).mp h))
  contradiction

end Missing

namespace Closed

def point : GrammarRule where
  label := "point"
  category := "D"
  params := []
  syntaxPattern := [.terminal "point"]

def handler : GrammarRule where
  label := "handle"
  category := "H"
  params := [.abstraction "body" (.arrow (.base "D") (.base "D"))]
  syntaxPattern := [.terminal "handle"]

def source : LanguageDef.Source where
  name := "ClosedArguments"
  types := ["D","H"]
  terms := [point,handler]
  equations := []
  rewrites := []

def extended := extend source .hashBag ["point","handle"] []
def site : Site := ⟨"handle",1,0,none,"body","D","D"⟩
def star : Pattern := .apply "point" []
def term (p : Pattern) : Pattern := .apply "handle" [.lambda (some "x") p]

theorem available : Site.Available extended .hashBag site := by
  constructor
  · unfold Opening; decide +kernel
  · unfold Isolated; decide +kernel
  · unfold Isolated; decide +kernel
  · decide +kernel

abbrev Typed (Γ : List TypeExpr) (p : Pattern) (ty : TypeExpr) :=
  HasType source FreeTypeContext.empty Γ p ty

theorem inhabitant {Γ} : Typed Γ star (.base "D") := by
  refine HasType.constructor (rule := point) (.head _) ?_ .nil
  rintro ⟨_,_,_,e⟩; cases e

theorem typed (body : Typed [.base "D"] p (.base "D")) :
    Typed [] (term p) (.base "H") := by
  refine HasType.constructor (rule := handler) (.tail _ (.head _)) ?_
    (.cons trivial rfl (.lambda body) .nil)
  rintro ⟨_,_,_,e⟩; cases e

theorem closed_pair :
    Typed [] (term (.bvar 0)) (.base "H") ∧ Typed [] (term star) (.base "H") :=
  ⟨typed (.bvar rfl),typed inhabitant⟩

theorem unique (obj : isObjectPattern p = true) (h : Typed [] p (.base "D")) :
    p = star := by
  generalize d : TypeExpr.base "D" = ty at h
  cases h with
  | bvar r => simp at r
  | fvar r => cases r
  | constructor member _ args =>
    change _ ∈ [point,handler] at member
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl|rfl
    · cases args; rfl
    · exact ((by decide : "D" ≠ "H") (TypeExpr.base.inj d)).elim
  | lambda | multiLambda | collection => cases d
  | subst => cases obj
  | collectionConstructor member bare _ =>
    change _ ∈ [point,handler] at member
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl|rfl <;> cases bare

theorem answers (base : BasePremiseEvaluator) (p v out : Pattern) :
    Site.Applied base extended .hashBag site (term p) v out ↔ out = instantiateBVar v p :=
  Site.apply_iff available (args := [.lambda (some "x") p]) rfl (name := some "x") rfl _ _

/-- All closed object-language arguments give an actual answer on both
sides. There is no separating closed argument. -/
theorem closed_agreement (base : BasePremiseEvaluator) {v : Pattern}
    (obj : isObjectPattern v = true) (h : Typed [] v (.base "D")) :
    Site.Applied base extended .hashBag site (term (.bvar 0)) v star ∧
    Site.Applied base extended .hashBag site (term star) v star ∧
    ∀ out, Site.Applied base extended .hashBag site (term (.bvar 0)) v out ↔
      Site.Applied base extended .hashBag site (term star) v out := by
  rw [unique obj h]
  simp [answers,instantiateBVar,instantiateBVarAt,liftBVars_zero,star]

theorem parameter_separates (base : BasePremiseEvaluator) (x : String) :
    Site.Applied base extended .hashBag site (term (.bvar 0)) (.fvar x) (.fvar x) ∧
    ¬ Site.Applied base extended .hashBag site (term star) (.fvar x) (.fvar x) := by
  simp [answers,instantiateBVar,instantiateBVarAt,liftBVars_zero,star]

theorem distinct (base : BasePremiseEvaluator) :
    ¬ Bisimilar base extended (term (.bvar 0)) (term star) := by
  have vis : Visible extended .hashBag (term (.bvar 0)) := by
    refine .constructor available.opening ?_ ?_
    · intro i h
      change i < 1 at h
      obtain rfl : i = 0 := by omega
      exact .inr ⟨site,rfl,rfl,rfl,available.take⟩
    · rw [List.forall_mem_singleton]
      exact .abstraction available.use (.bound _)
  intro h
  have e := structural_iff.mpr ((reconstruction vis).mp h)
  simp [structural_normal,normal,term,star,Pattern.eraseBinderMetadata,canon] at e

end Closed

end Raw

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

