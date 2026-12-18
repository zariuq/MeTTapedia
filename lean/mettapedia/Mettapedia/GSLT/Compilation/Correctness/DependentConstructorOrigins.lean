module

public import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorApplications

/-!
# Where an interpreted constructor came from

The lexical scope of a declaration can be reconstructed by reading
just the object blocks preceding it. A later interpretation of its
arguments therefore has both an original slot in that prefix and the
same slot in the selected signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open ModuleSource.JudgmentTelescopes (Section)

namespace ConstructorNames

def priorBlocks (n : Nat) : List Section → List Section
  | [] => []
  | .judgments _ :: rest | .inferences _ :: rest => priorBlocks n rest
  | .objects b :: rest =>
    match n with
    | 0 => []
    | k + 1 => .objects b :: priorBlocks k rest

theorem snapshot {xs ys earlier : Registry} {parts : List Section} {states : List Registry}
    (seen : history xs parts = .ok (ys,states)) {n : Nat} (atBlock : states[n]? = some earlier) :
    (priorBlocks n parts).foldlM add xs = .ok earlier := by
  induction parts generalizing xs states n with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj seen)
    cases n with
    | zero => cases atBlock; rfl
    | succ k => simp at atBlock
  | cons part ps ih =>
    cases part with
    | judgments | inferences =>
      rw [history] at seen
      exact ih seen atBlock
    | objects b =>
      cases h : add xs (.objects b) with
      | error err => simp [history,h,bind,Except.bind] at seen
      | ok next =>
        cases result : history next ps with
        | error err => simp [history,h,result,bind,Except.bind] at seen
        | ok pair =>
          obtain ⟨final,tail⟩ := pair
          simp only [history,h,result,bind,Except.bind,pure,Except.pure,Except.ok.injEq,
            Prod.mk.injEq] at seen
          obtain ⟨rfl,rfl⟩ := seen
          cases n with
          | zero => cases atBlock; rfl
          | succ k =>
            have rest := ih result (n := k) atBlock
            simpa only [priorBlocks,List.foldlM_cons,h,bind,Except.bind] using rest

theorem prepared {parts : List Section} {result}
    (ok : prepare parts = .ok result) :
    history [] parts = .ok (result.1,result.2.states) := by
  unfold prepare at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · cases ok
      assumption

theorem assembled {parts : List Section} {e : Entry}
    {additional : List Mettapedia.OSLF.MeTTaIL.Syntax.CollType}
    (ok : assemble parts additional = .ok e) :
    history [] parts = .ok (e.symbols,e.positions.states) := by
  cases h : prepare parts with
  | error msg => simp [assemble,h,bind,Except.bind] at ok
  | ok pair =>
    obtain ⟨xs,ps⟩ := pair
    simp only [assemble,h,bind,Except.bind] at ok
    unfold atPositions at ok
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact prepared h

end ConstructorNames

open ConstructorNames (Registry priorBlocks interpret reading add fieldNames)

theorem at_origin {parts : List Section} {e current : Entry} {n : Nat}
    (ok : assemble parts = .ok e) (whereAt : e.atPosition (some n) = some current)
    (j : Fin current.view.length) :
    ∃ earlier first last, (priorBlocks n parts).foldlM add [] = .ok earlier ∧
      earlier[j.val]? = some first ∧ e.symbols[j.val]? = some last ∧
      interpret e.symbols first last = some (current.view.get j) := by
  simp only [Entry.atPosition] at whereAt
  split at whereAt
  · cases whereAt
    obtain ⟨before,source,target,registry,old,new,issued⟩ :=
      Entry.lookup_source _ j
    exact ⟨before,source,target,ConstructorNames.snapshot (ConstructorNames.assembled ok) registry,
      old,new,issued⟩
  · contradiction

theorem Motion.Theory.lexical_view (T : Motion.Theory) (i : T.Index) :
    ∃ (current : Entry) (earlier : Registry),
      T.entry.atPosition (some (T.original i).afterObjects) = some current ∧
      (priorBlocks (T.original i).afterObjects T.source.parts).foldlM add [] = .ok earlier ∧
      reading T.entry.symbols earlier = some current.view ∧
      ∀ j : Fin current.view.length, ∃ first last,
        earlier[j.val]? = some first ∧ T.entry.symbols[j.val]? = some last ∧
        interpret T.entry.symbols first last = some (current.view.get j) ∧
        ConstructorNames.layout (ConstructorNames.key T.entry.symbols last)
          (fieldNames first.active.operation) (fieldNames last.active.operation) =
          some (current.view.get j).image := by
  obtain ⟨current,seen,_⟩ := T.origin i
  have source := ConstructorNames.assembled T.objects
  have selected := seen
  simp only [Entry.atPosition] at seen
  split at seen
  · rename_i h
    cases seen
    obtain ⟨xs,whereAt,read⟩ := ConstructorNames.at_block T.entry.positions _
      (List.getElem?_eq_getElem h)
    refine ⟨_,xs,selected,ConstructorNames.snapshot source whereAt,read,?_⟩
    intro j
    obtain ⟨_,first,last,which,before,after,issued⟩ := ConstructorNames.occurrence
      T.entry.positions _ (List.getElem?_eq_getElem h) j
    obtain rfl := Option.some.inj (which.symm.trans whereAt)
    exact ⟨first,last,before,after,issued,ConstructorNames.common_image issued⟩
  · contradiction

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Theory.lexical_view
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.at_origin
