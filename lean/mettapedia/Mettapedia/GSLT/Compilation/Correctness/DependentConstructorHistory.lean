module

public import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorViews

/-!
# Lexical positions of the object blocks

The vocabulary before the first block and the vocabulary after each
object block are retained once. Judgments, inferences and movement
clauses in between share the same position. Each vocabulary is
interpreted in the final signature. Repeated changes of spelling
therefore follow declaration identity, including through an alias
whose spelling is introduced again later.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ContextualOperationDeclarations (Operation Argument)
open ModuleSource
open ModuleSource.JudgmentTelescopes (Section)
open DependentFormation.Standard (defaults)
open DependentSignatures (Scope Profile TelescopePermutation)
open LbnfDecode (Decode)

def history (initial : Registry) : List Section → Decode (Registry × List Registry)
  | [] => return (initial,[initial])
  | .judgments _ :: rest | .inferences _ :: rest => history initial rest
  | .objects b :: rest => do
    let next ← add initial (.objects b)
    let (final,states) ← history next rest
    return (final,initial :: states)

theorem final_state (xs : Registry) (parts : List Section) {ys stages}
    (seen : history xs parts = .ok (ys,stages)) :
    parts.foldlM add xs = .ok ys ∧ stages.getLast? = some ys := by
  induction parts generalizing xs stages with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj seen)
    exact ⟨rfl,rfl⟩
  | cons part ps ih =>
    cases part with
    | judgments | inferences =>
      rw [history] at seen
      exact ih xs seen
    | objects b =>
      cases h : add xs (.objects b) with
      | error err => simp [history,h,bind,Except.bind] at seen
      | ok next =>
        cases result : history next ps with
        | error err => simp [history,h,result,bind,Except.bind] at seen
        | ok pair =>
          obtain ⟨final,states⟩ := pair
          simp only [history,h,result,bind,Except.bind,pure,Except.pure,Except.ok.injEq,
            Prod.mk.injEq] at seen
          obtain ⟨rfl,rfl⟩ := seen
          obtain ⟨same,last⟩ := ih next result
          constructor
          · simpa only [List.foldlM_cons,h,bind,Except.bind] using same
          · cases states with
            | nil => contradiction
            | cons x tail => exact last

structure Positions (xs : Registry) where
  states : List Registry
  views : List View
  issued : states.mapM (reading xs) = some views
  final : states.getLast? = some xs

theorem Positions.nonempty {xs : Registry} (p : Positions xs) : 0 < p.views.length := by
  rw [← (List.mapM_eq_some_iff_forall₂.mp p.issued).length_eq]
  have final := p.final
  cases h : p.states with
  | nil => simp [h] at final
  | cons => simp

theorem at_block {xs : Registry} (p : Positions xs) (i : Nat)
    {v : View} (here : p.views[i]? = some v) :
    ∃ earlier, p.states[i]? = some earlier ∧ reading xs earlier = some v := by
  obtain ⟨j,rfl⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨same,each⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp p.issued)
  have size := j.trans_eq same.symm
  exact ⟨_,List.getElem?_eq_getElem size,each i size j⟩

theorem occurrence {xs : Registry} (p : Positions xs) (i : Nat)
    {v : View} (here : p.views[i]? = some v) (j : Fin v.length) :
    ∃ earlier first last, p.states[i]? = some earlier ∧ earlier[j.val]? = some first ∧
      xs[j.val]? = some last ∧ interpret xs first last = some (v.get j) := by
  obtain ⟨ys,atState,prepared⟩ := at_block p i here
  have paired := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp prepared)
  have len : ys.length = v.length := by simpa using paired.1
  let k := j.cast len.symm
  obtain ⟨later,f,there,actual,applied⟩ := position prepared k
  have same : f = v.get j := Option.some.inj (actual.symm.trans (List.getElem?_eq_getElem j.isLt))
  exact ⟨ys,ys.get k,later,atState,List.getElem?_eq_getElem k.isLt,there,same ▸ applied⟩

def prepare (parts : List Section) : Decode ((xs : Registry) × Positions xs) := do
  match seen : history [] parts with
  | .error msg => throw msg
  | .ok (xs,states) =>
    match issued : states.mapM (reading xs) with
    | none => throw "a declaration changed its dependent field types, binder roles or result"
    | some views => return ⟨xs,states,views,issued,(final_state [] parts seen).2⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames.occurrence
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames.final_state
