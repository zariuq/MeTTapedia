module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms

/-!
# Typed constructor use across an imported replacement

A source occurrence chooses an operation at its original declaration
position. Its image in the final registration is obtained by following
that position through the vocabulary of each block. This recovers the
declared constant and its type from formation of the receiving signature.
A user of the operation supplies only arguments in the source telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstructorNames (Registry)
open FormationSensitive (ContextFormation DeclarationSpine)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

variable {e current : Entry} {f : String} {i : ConstructorNames.Interpretation} {n : Nat}

private theorem resolved_pairs {xs ys : Registry} {ps : DependentFormation.Table Tower.Head}
    (seen : ys.mapM (ConstructorNames.resolve xs) = .ok ps) :
    List.Forall₂ (fun d q => ConstructorNames.resolve xs d = .ok q) ys ps := by
  induction ys generalizing ps with
  | nil =>
    cases seen
    exact .nil
  | cons y ys ih =>
    cases first : ConstructorNames.resolve xs y with
    | error err => simp [List.mapM_cons,first,bind,Except.bind] at seen
    | ok x =>
      cases rest : ys.mapM (ConstructorNames.resolve xs) with
      | error err => simp [List.mapM_cons,first,rest,bind,Except.bind] at seen
      | ok zs =>
        simp only [List.mapM_cons,first,rest,bind,pure,Except.bind,Except.pure,
          Except.ok.injEq] at seen
        subst ps
        exact .cons first (ih rest)

/-- Every interpretation visible at this block names an actual member
of the final registration with precisely its resolved telescope. -/
theorem Entry.registered (e : Entry) (j : Fin e.view.length) :
    ((e.view.get j).name,(e.view.get j).after) ∈ (program e).profiles := by
  obtain ⟨_,_,last,_,_,atLast,meaning⟩ := e.lookup_source j
  obtain ⟨_,name,_,seen⟩ := ConstructorNames.selected meaning
  obtain ⟨size,rfl⟩ := List.getElem?_eq_some_iff.mp atLast
  have hRes := e.resolved
  cases hMap : e.symbols.mapM (ConstructorNames.resolve e.symbols) with
  | error msg =>
    rw [hMap] at hRes
    cases hRes
  | ok ps =>
    rw [hMap] at hRes
    have hProf : ps ++ e.collections = e.registration.profiles := Except.ok.inj hRes
    obtain ⟨same,each⟩ := List.forall₂_iff_get.mp (resolved_pairs hMap)
    have present := size.trans_eq same
    have last := each j.val size present
    simp only [List.get_eq_getElem,ConstructorNames.resolve,seen,bind,Except.bind] at last
    split at last <;> try contradiction
    have eq := Except.ok.inj last
    rw [name,List.get_eq_getElem,eq]
    change ps[j.val] ∈ e.registration.profiles
    rw [← hProf]
    exact List.mem_append_left e.collections (List.getElem_mem present)

theorem registered_head {position : Option Nat}
    (formed : ∀ p ∈ (program e).profiles,
      ContextFormation (rules e) (.snoc .nil p.2.type))
    (seen : e.atPosition position = some current) (member : i ∈ current.view)
    (Γ : Context n) :
    DeclarationSpine (rules e) Γ (.const i.name) (liftClosed i.after.type) := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
  have installed := current.registered j
  rw [Entry.same_program seen] at installed
  obtain ⟨idx,actual⟩ := List.mem_iff_get.mp installed
  have source := (program e).registered idx
  rw [actual] at source
  cases formed _ installed with
  | snoc _ typed univ => exact .constant source typed univ

theorem declared_head {position : Option Nat}
    (formed : ∀ p ∈ (program e).profiles,
      ContextFormation (rules e) (.snoc .nil p.2.type))
    (seen : e.atPosition position = some current) (found : constructor current f = some i)
    (Γ : Context n) :
    DeclarationSpine (rules e) Γ (.const i.name) (liftClosed i.after.type) := by
  have member : i ∈ current.view := by
    unfold constructor at found
    cases h : ConstructorNames.lookup current.view .operation f with
    | none =>
      rw [h] at found
      exact List.mem_of_find?_eq_some (show ConstructorNames.lookup current.view .family f = some i from found)
    | some k =>
      rw [h] at found
      obtain rfl := Option.some.inj (show some k = some i from found)
      exact List.mem_of_find?_eq_some h
  exact registered_head formed seen member Γ

/-- An authored application and an accepted argument substitution
suffice for a checked typed occurrence in the final theory. -/
theorem Motion.Theory.application {T : Motion.Theory} (formed : T.Formed)
    (site : T.Index)
    (seen : T.entry.atPosition (some (T.original site).afterObjects) = some current)
    (found : constructor current f = some i) (ordinary : f ≠ Pattern.evalHead)
    {Γ : Context n} {scope : Names n} {fields : List Pattern}
    {args : Assignment i.before.arity n}
    (actual : expressions current scope fields = some (forward args))
    (admitted : FormationSensitive.CtxMor (rules T.entry) i.before.arguments Γ args) :
    ∃ t, expression current scope (.apply f fields) = some t ∧
      DeclarationSpine (rules T.entry) Γ t (subst args i.before.result) := by
  refine ⟨ConstructorNames.apply i args,?_,
    ConstructorNames.typed i (declared_head formed.constants seen found Γ) admitted⟩
  rw [expression, expressionAt]
  simp only [ordinary, ite_false, found, readTelescope_of_expressions actual,
    (vector_iff (forward args) args).mpr rfl, bind, pure, Option.bind_some]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Entry.registered
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.declared_head
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Theory.application
