module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-!
# Conditions whose replies have unique representatives

A theory may identify many terms and still leave a provider's answer
columns rigid. Such a guard reads the same assignments in the theory
as in the presentation. This includes nested quantification over the
members of a captured collection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match Engine

def RigidReplies (T : Setoid Pattern) (env : RelationEnv) (l : LanguageDef.Source) (name : String) : Prop :=
  ∀ ask row, row ∈ builtinRelationTuples l name ask ++ env.tuples name ask →
    ∀ x ∈ row, ∀ y, T.r x y → x = y

namespace RigidReplies

variable {T : Setoid Pattern} {env : RelationEnv} {l : LanguageDef.Source} {n : String}
    {bs out : Bindings} {args : List Pattern} {scope : Option Frame}

theorem query (rigid : RigidReplies T env l n)
    (ok : PresentedQuery T env l bs n args out scope) :
    out ∈ Guard.observe scope env l bs (.relationQuery n args) := by
  obtain ⟨row,provided,shown,related,extension,accepted,merged⟩ := ok
  have fixed : ∀ x ∈ row, ∀ y, T.r x y → x = y := by
    unfold Guard.provided at provided
    split at provided
    · cases provided
    · exact rigid _ _ provided
  have same : row = shown := by
    clear provided accepted
    induction related with
    | nil => rfl
    | cons h _ ih =>
      rw [fixed _ List.mem_cons_self _ h,ih (fun _ m => fixed _ (List.mem_cons_of_mem _ m))]
  subst shown
  rw [Guard.read_query,Guard.query,List.mem_flatMap]
  exact ⟨row,provided,List.mem_filterMap.mpr ⟨extension,accepted,merged⟩⟩

def Supported (T : Setoid Pattern) (env : RelationEnv) (l : LanguageDef.Source) : Premise → Prop
  | .freshness _ => True
  | .relationQuery name _ => RigidReplies T env l name
  | .forAll _ _ p => Supported T env l p
  | _ => False

variable {i : Inputs} {p : Premise} {frame : Frame} {w : Witness}
    {ps : List Premise} {ws : List Witness}

theorem condition (supported : Supported T env l p)
    (ok : i.PremiseValid env l frame bs p w out (.equational T)) :
    i.PremiseValid env l frame bs p w out := by
  induction p generalizing frame bs w out with
  | freshness c =>
    cases ok with
    | equationalFreshness h => exact .base rfl h
    | equationalStep h => cases h
  | relationQuery n args =>
    cases ok with
    | equationalQuery h => exact .base rfl (query supported h)
    | equationalStep h => cases h
  | forAll xs x p ih =>
    cases ok with
    | equationalStep h => cases h
    | equationalForAll found each =>
      apply Inputs.PremiseValid.forAll found
      clear found
      rename_i elements witnesses
      induction elements generalizing witnesses with
      | nil => cases each;exact .nil
      | cons a rest later =>
        cases each with
        | equationalCons h t => exact .cons (ih supported h) (later t)
  | congruence | scopedStep => exact False.elim supported

theorem conditions (supported : ∀ p ∈ ps, Supported T env l p) :
    i.PremisesValid env l frame bs ps ws out (.equational T) ↔
      i.PremisesValid env l frame bs ps ws out := by
  refine ⟨?_,premisesValid_equational_of_presentation T ws⟩
  intro valid
  induction ps generalizing bs ws frame with
  | nil => cases valid; exact .nil _
  | cons p ps ih =>
    cases valid with
    | equationalCons head rest =>
      exact .cons (condition (supported p List.mem_cons_self) head)
        (ih (fun _ h => supported _ (List.mem_cons_of_mem _ h)) rest)

theorem step (supported : ∀ r ∈ l.rewrites, ∀ p ∈ r.premises, Supported T env l p) {s t : Pattern} :
    i.StepValid env l s w t (.equational T) ↔ i.StepValid env l s w t := by
  refine ⟨?_,stepValid_equational_of_presentation T w⟩
  intro valid
  cases valid with
  | equationalRule selection matched premises reduced =>
    exact .rule selection matched
      ((conditions (supported _ (List.mem_of_getElem? selection))).mp premises) reduced

#print axioms conditions
#print axioms step

end RigidReplies
end Mettapedia.OSLF.MeTTaIL.ReferenceStep
