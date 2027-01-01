module

public import Mettapedia.GSLT.Compilation.Correctness.SchemaFirings
public import Mettapedia.Validation.GSLT.SchemaReconstruction

/-!
# Controls for typed occurrences under compilation

One identity rule gives two derivation sites without any change to
the written schema. A quantified premise has a member at one binder
and opens one more binder for its local step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SchemaFirings

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef
open EquationSemantics (BinderScope)
open WellSorted (HasType FreeTypeContext)
open SortedRewriting
open SchemaReadback
open Mettapedia.GSLT.Compilation.Correctness
open SchemaReadings (FormsAt assigned Position)
open SchemaSites (intrinsic source formation)
open SchemaReconstruction (elem group)

def identity : RewriteRule := ⟨"Identity",[],[],.fvar "x",.fvar "x",none⟩
def language : LanguageDef.Source :=
  ⟨"Variable",[.plain "Elem",.plain "Group"],[],[],[identity]⟩

def root : Position language := ⟨0,by decide⟩

theorem accepts_elem : FormsAt language [] root [("x",elem)] BinderScope.empty elem elem :=
  SchemaReadings.from_ordinary (by unfold SchemaReadings.Fits; decide +kernel) rfl
    (ruleTyping_of_check (by decide +kernel)) (by intro _ h; contradiction)

theorem accepts_group : FormsAt language [] root [("x",group)] BinderScope.empty group group :=
  SchemaReadings.from_ordinary (by unfold SchemaReadings.Fits; decide +kernel) rfl
    (ruleTyping_of_check (by decide +kernel)) (by intro _ h; contradiction)

theorem distinct :
    ∃ x y : SchemaReadings.Compiled language [], x.position = root ∧ y.position = root ∧
      x.input = elem ∧ y.input = group ∧ x ≠ y :=
  SchemaReadings.distinct_inputs accepts_elem accepts_group (by decide)

theorem undeclared :
    ¬ FormsAt language [] root [("x",.base "Unknown")] BinderScope.empty elem elem := by
  intro h
  exact absurd h.1 (by unfold SchemaReadings.Fits; decide +kernel)

def value := Pattern.fvar "u"
def free := FreeTypeContext.ofList [("u",elem)]
def witness := Witness.rule 0 [("x",value)] []

def readElem : (source language []).Site :=
  let valid : RuleTyping language (assigned identity [("x",elem)]) BinderScope.empty elem :=
    ruleTyping_of_check (by decide +kernel)
  let pair := typed_sides rfl valid
  SchemaReadings.Choice.mk root [("x",elem)] accepts_elem.1 BinderScope.empty elem elem ⟨pair.left,pair.right,.nil⟩

theorem value_typed : HasType language free [] value elem := .fvar rfl

theorem environment :
    TypedOccurrences.Assigned language free [] [("x",[],elem)] [("x",value)] := by
  intro name Δ a member v found
  obtain ⟨rfl,rfl,rfl⟩ := (by simpa using member : name = "x" ∧ Δ = [] ∧ a = elem)
  change some value = some v at found
  rw [← Option.some.inj found]
  exact value_typed

def trace : TypedOccurrences.Trace RelationEnv.empty language (source language []) free
    [] elem elem value witness value :=
  .rule readElem value_typed (by decide +kernel) environment
    (.nil (.supplied (by decide +kernel) .nil)) (by decide +kernel) value_typed

theorem runs :
    ∃ js, js.map (SchemaSites.eraseTerms (l := language) (relations := [])).send = [readElem] ∧
      TypedFirings.Fires (TypedFirings.compile RelationEnv.empty (intrinsic language []))
        (TypedFirings.typing language free) [] elem elem value witness value js :=
  (SchemaSites.exact_replay _).mpr ⟨trace,rfl⟩

theorem changed_conclusion :
    ¬ ∃ js, TypedFirings.Fires (TypedFirings.compile RelationEnv.empty (intrinsic language []))
      (TypedFirings.typing language free) [] elem elem value witness (.fvar "v") js := by
  rintro ⟨js,h⟩
  exact absurd (SchemaSites.replay h) (by decide +kernel)

def localCall : ScopedStepPremise := ⟨[group],elem,.fvar "u",.fvar "u"⟩
def iteration := Premise.forAll "xs" "u" (.scopedStep localCall)
def scope : BinderScope := fun _ => [elem]
def δ : Declarations := [("xs",.collection .vec elem)]

def inner : Condition (Typed language) [] 0 (shadow scope "u" (scope "xs"))
    ((implicitUses scope).under "u" (scope "xs")) (("u",elem) :: δ) [elem] 1 (.scopedStep localCall) := by
  refine .localStep ?_ ?_ <;>
    rw [under_implicit,shadow_eq scope "u" (scope "xs") rfl] <;>
    exact .capture supplies_weakening (.fvar (by decide +kernel))

def loop : Condition (Typed language) [] 0 scope (implicitUses scope) δ [] 0 iteration :=
  .each (a := elem) (k := .vec) (by decide +kernel) (Joined.root _) inner

theorem iteration_context :
    SchemaSites.demand (loop.map chooseReading) =
      .each [elem] elem (.call [group,elem] elem elem) := by
  rw [SchemaSites.demand_map]
  rfl

theorem shortened_iteration :
    SchemaSites.demand (loop.map chooseReading) ≠
      .each [] elem (.call [group] elem elem) := by
  rw [iteration_context]
  decide

theorem incompatible : ¬ ∃ Δ, Joined [elem] [group] Δ := by
  rintro ⟨_,h⟩
  have invariant := (SchemaSites.joined_iff _ _ _).mp h
  exact absurd invariant.1.2 (by decide +kernel)

/-- A bare premise-typing proof alone allows the wrong local binder
sort. The additional address check rules out that use. -/
theorem wrong_telescope :
    let p := Premise.scopedStep ⟨[elem],group,.bvar 0,.bvar 0⟩
    PremiseTyping language [] BinderScope.empty [] [group] p ∧
    ¬ Aligned language [] BinderScope.empty [group] [] [] p := by
  exact ⟨.scopedStep ⟨.bvar rfl,rfl,.bvar rfl⟩,by simp [Aligned,group,elem]⟩

end Mettapedia.Validation.GSLT.SchemaFirings

#print axioms Mettapedia.Validation.GSLT.SchemaFirings.distinct
#print axioms Mettapedia.Validation.GSLT.SchemaFirings.runs
#print axioms Mettapedia.Validation.GSLT.SchemaFirings.iteration_context
#print axioms Mettapedia.Validation.GSLT.SchemaFirings.wrong_telescope
