module

public import Mettapedia.GSLT.Compilation.Correctness.SchemaSites
public import Mettapedia.GSLT.Compilation.Correctness.ReindexedFirings

/-!
# Exact firings for readings reconstructed from source typing

Each typed site can be enriched independently by choosing an intrinsic
term at every argument. Forgetting the terms recovers the source site.
A typed run of the compiled rules projects to a source derivation with
the same list of sites, and every such derivation lifts to a run. The
witness and every intermediate call are fixed in both directions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SchemaSites

open Mettapedia.OSLF.MeTTaIL
open Syntax Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef
open SchemaReadback
open EquationSemantics (BinderScope)
open WellSorted (FreeTypeContext)
open TypedOccurrences (SiteMap Step)
open TypedFirings (Fires compile typing visits)

variable {l : LanguageDef.Source} {relations : List LogicRelationDecl}
  {D : BinderScope} {c : Convention} {δ : Declarations} {Γ : List TypeExpr}
  {i q : Nat}

theorem forget_fields : ∀ {j xs ts} (fs : Fields (Typed l) c δ Γ i q j xs ts),
    (fs.map realize).map forget = fs
  | _,_,_,.nil => rfl
  | _,_,_,.cons a as => by rw [Fields.map,Fields.map,forget_fields as]

theorem forget_condition :
    ∀ {D c δ Γ q p} (h : Condition (Typed l) relations i D c δ Γ q p),
      (h.map realize).map forget = h
  | _,_,_,_,_,_,.call .. => rfl
  | _,_,_,_,_,_,.localStep .. => rfl
  | _,_,_,_,_,_,.relation h fs => by rw [Condition.map,Condition.map,forget_fields]
  | _,_,_,_,_,_,.fresh .. => rfl
  | _,_,_,_,_,_,.each h scope p => by rw [Condition.map,Condition.map,forget_condition p]

theorem forget_conditions :
    ∀ {i ps} (xs : Conditions (Typed l) relations D c δ i ps),
      (xs.map realize).map forget = xs
  | _,_,.nil => rfl
  | _,_,.cons h hs => by rw [Conditions.map,Conditions.map,forget_condition,forget_conditions hs]

theorem forget_choice (x : SchemaReadings.Source l relations) :
    (x.map realize).map forget = x := by
  obtain ⟨n,assigned,ok,scope,a,b,left,right,hyp⟩ := x
  unfold SchemaReadings.Choice.map Schema.map
  simp only [forget_conditions]

noncomputable def includeTerms :
    SiteMap (source l relations) (intrinsic l relations) where
  send x := x.map realize
  position _ := rfl
  formation x := formation_map realize x
  body _ := rfl

def eraseTerms : SiteMap (intrinsic l relations) (source l relations) where
  send x := x.map forget
  position _ := rfl
  formation x := formation_map forget x
  body _ := rfl

theorem section_law :
    Function.LeftInverse (eraseTerms (l := l) (relations := relations)).send includeTerms.send :=
  forget_choice

variable {env : RelationEnv} {free : FreeTypeContext} {a b : TypeExpr}
  {s t : Pattern} {w : Witness}

/-- Repeated uses of the same proof remain repeated. The entire
preorder of source choices, including the choices below each member
of a quantified premise, is preserved and reflected. -/
theorem exact_replay (ids : List (source l relations).Site) :
    (∃ js, js.map eraseTerms.send = ids ∧
      Fires (compile env (intrinsic l relations)) (typing l free) Γ a b s w t js) ↔
      ∃ tr : TypedOccurrences.Trace env l (source l relations) free Γ a b s w t, visits tr = ids :=
  includeTerms.projects eraseTerms section_law

theorem exact_step :
    (∃ js, Fires (compile env (intrinsic l relations)) (typing l free) Γ a b s w t js) ↔
      Step env l (source l relations) free Γ a b s w t :=
  TypedFirings.step_iff.trans (eraseTerms.step_iff includeTerms)

theorem replay {js}
    (h : Fires (compile env (intrinsic l relations)) (typing l free) Γ a b s w t js) :
    ReferenceStep.checkStep env l s w = some t :=
  (exact_step.mp ⟨js,h⟩).replays (fun _ => rfl)

end Mettapedia.GSLT.Compilation.Correctness.SchemaSites

#print axioms Mettapedia.GSLT.Compilation.Correctness.SchemaSites.exact_replay
#print axioms Mettapedia.GSLT.Compilation.Correctness.SchemaSites.exact_step
#print axioms Mettapedia.GSLT.Compilation.Correctness.SchemaSites.replay
