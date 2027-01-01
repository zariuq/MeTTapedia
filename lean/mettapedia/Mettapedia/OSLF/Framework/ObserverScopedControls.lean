module

import all Init.Data.Repr

public import Mettapedia.OSLF.Framework.ObserverScopedOpening
public import Mettapedia.OSLF.Framework.ObserverBagBisimulation

/-!
# Opening a real rho input and peeling an actual parallel bag

The observer is generated from the existing PInput declaration, with
COMM and the recursive ParCong rule retained. The channel and the binder
are read by separate requests. The latter can be instantiated in an
open context, retaining its ambient indices without capture.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

def Reads (base : BasePremiseEvaluator) (lang : LanguageDef.Source)
    (cut : CollType) (constructor : String) (index : ℕ) (p y : Pattern) : Prop :=
  ∃ args, Returns base lang cut constructor p args ∧
    Step base lang (.apply (getLabel constructor index)
      [.apply (argsLabel constructor) args]) y

theorem read_iff {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {cut : CollType} {name : String} {arity index : ℕ}
    (openOk : Opening lang cut name arity)
    (getOk : Isolated lang (getLabel name index) (projectionRule name arity index))
    (bound : index < arity) {args : List Pattern} (length : args.length = arity) (y : Pattern) :
    Reads base lang cut name index (.apply name args) y ↔
      y = args[index]'(length.symm ▸ bound) := by
  constructor
  · rintro ⟨xs,seen,h⟩
    obtain ⟨e,_⟩ := (opening_iff openOk _ _).mp seen
    cases e
    obtain ⟨bindings,matched,result⟩ := (isolated_iff getOk rfl _ _).mp h
    rw [← result,applyRuleBindings_projectionRule]
    exact projectionRule_delivers_of_match name bound length matched
  · rintro rfl
    obtain ⟨bindings,matched,result⟩ := projectionRule_exposes name bound length
    refine ⟨args,(opening_iff openOk _ _).mpr ⟨rfl,length⟩,
      (isolated_iff getOk rfl _ _).mpr ⟨bindings,matched,?_⟩⟩
    rw [applyRuleBindings_projectionRule,result]

namespace Rho

def opened := ["PInput"]
def bags := ["Proc"]
def extended := extend rhoCalc .hashBag opened bags
def site : Site := ⟨"PInput",2,1,none,"p","Name","Proc"⟩

theorem selected : sites rhoCalc opened = [site] := by decide +kernel

theorem validated : extended.validate.isEmpty = true := by decide +kernel

theorem available : Site.Available extended .hashBag site := by
  constructor
  · unfold Opening; decide +kernel
  · unfold Isolated; decide +kernel
  · unfold Isolated; decide +kernel
  · decide +kernel

theorem channel :
    Isolated extended (getLabel "PInput" 0) (projectionRule "PInput" 2 0) := by
  unfold Isolated
  decide +kernel

theorem cut : Isolated extended (Bag.select "Proc") (Bag.rule "Proc") := by
  unfold Isolated
  decide +kernel

variable (base : BasePremiseEvaluator)

def input (n : Pattern) (name : Option String) (body : Pattern) : Pattern :=
  .apply "PInput" [n,.lambda name body]

def agreement (p q : Pattern) :=
  (∀ y, Reads base extended .hashBag "PInput" 0 p y ↔
    Reads base extended .hashBag "PInput" 0 q y) ∧
  (∀ v y, Site.Applied base extended .hashBag site p v y ↔
    Site.Applied base extended .hashBag site q v y)

theorem read_channel (n : Pattern) (name : Option String) (body y : Pattern) :
    Reads base extended .hashBag "PInput" 0 (input n name body) y ↔ y = n :=
  read_iff available.opening channel (by decide)
    (args := [n,.lambda name body]) rfl y

theorem instantiate (n : Pattern) (name : Option String) (body v y : Pattern) :
    Site.Applied base extended .hashBag site (input n name body) v y ↔
      y = Substitution.instantiateBVar v body :=
  Site.apply_iff available (args := [n,.lambda name body]) rfl (name := name) rfl v y

theorem agreement_iff (n m : Pattern) (x y : Option String) (p q : Pattern) :
    agreement base (input n x p) (input m y q) ↔ n = m ∧ p = q := by
  constructor
  · rintro ⟨first,second⟩
    refine ⟨(read_channel _ _ _ _ _).mp
      ((first n).mp ((read_channel _ _ _ _ _).mpr rfl)), ?_⟩
    have test := (instantiate base n x p (.fvar (probe p q)) _).mpr rfl
    exact (fresh_test_iff p q).mp ((instantiate _ _ _ _ _ _).mp ((second _ _).mp test))
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun _ => (read_channel _ _ _ _ _).trans (read_channel _ _ _ _ _).symm,
      fun _ _ => (instantiate _ _ _ _ _ _).trans (instantiate _ _ _ _ _ _).symm⟩

theorem alpha (n p : Pattern) :
    agreement base (input n (some "x") p) (input n (some "y") p) :=
  (agreement_iff _ _ _ _ _ _ _).mpr ⟨rfl,rfl⟩

theorem shadowing (n : Pattern) :
    ¬ agreement base (input n (some "x") (.lambda (some "x") (.bvar 0)))
      (input n (some "x") (.lambda (some "x") (.bvar 1))) := by
  rw [agreement_iff]
  simp

/-- An open argument remains outside the nested binder and the former
outer variable loses exactly one level. -/
theorem capture_avoided (n : Pattern) :
    Site.Applied base extended .hashBag site
      (input n (some "x") (.lambda (some "x")
        (.apply "POutput" [.bvar 1,.bvar 3]))) (.bvar 0)
      (.lambda (some "x") (.apply "POutput" [.bvar 1,.bvar 2])) := by
  apply (instantiate _ _ _ _ _ _).mpr
  simp [Substitution.instantiateBVar,Substitution.instantiateBVarAt,Substitution.liftBVars]

theorem bag_readout (xs ys : List Pattern) :
    Bag.Bisimilar base extended "Proc" id xs ys ↔ xs.Perm ys := by
  simpa using Bag.bisimilar_iff base cut id xs ys

theorem repeated (x : Pattern) :
    ¬ Bag.Bisimilar base extended "Proc" id [x] [x,x] :=
  Bag.duplicate_visible base cut id x

def intruder : RewriteRule where
  name := "rogue"
  typeContext := []
  premises := []
  left := .fvar "anything"
  right := .apply "PZero" []

def contaminated := {extended with rewrites := intruder :: extended.rewrites}

theorem contamination_detected :
    ¬ Isolated contaminated site.use site.application ∧
      ¬ Isolated contaminated (Bag.select "Proc") (Bag.rule "Proc") := by
  unfold Isolated
  decide +kernel

theorem false_reply (p : Pattern) :
    Step base contaminated (Bag.request "Proc" [p]) (.apply "PZero" []) := by
  have step := step_of_premiseFree_match (base := base) (lang := contaminated)
    (rule := intruder) (.head _) rfl (source := Bag.request "Proc" [p])
    (bindings := [("anything",Bag.request "Proc" [p])])
    (by rw [matchPatternForRule_eq_syntactic]; simp [intruder,matchPattern])
  exact step

end Rho

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

