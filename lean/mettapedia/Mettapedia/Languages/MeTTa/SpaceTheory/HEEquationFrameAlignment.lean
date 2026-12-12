module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationWordAlignment

/-! # Check the scheduling frames and lookup word with the same permutation

Assignment keys, alias edges, comparison targets and held/active values
remain in the observation. The zipped name list is a constraint on the
permutation, not a serialization of a frame: the final comparison still
checks the complete frame encoding, including the shape of the environment. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationFrameAlignment
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.ScopeObservation (typeVars_renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings)
open HEWorldStepRenaming.TraceExtension (bindingNames assignmentNames frameNames environmentNames frame_agrees)
open HEEquationWordAlignment
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
variable {O : Type} [DecidableEq O]

private theorem frame_names (p : Equiv.Perm String) (f : Frame) :
    frameNames (f.rename p) = (frameNames f).map p := by
  simp [frameNames,bindingNames,assignmentNames,environmentNames,renameBindings,Entry.Value.renameEnvironment,
    List.flatMap_map,List.map_flatMap,Entry.Value.rename_erase,typeVars_renameTypeVars]

private theorem zip_eq (p : Equiv.Perm String) (xs ys : List String) (len : xs.length=ys.length) :
    extendsOn p (xs.zip ys) ↔ xs.map p=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [extendsOn]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have tail := ih ys (by simpa using len)
      simp [extendsOn] at tail ⊢
      tauto

def check (F : Finset String) (history : History) (xs ys : List (Item O)) (left right : List Frame) : Option Moves := do
  let a := left.flatMap frameNames
  let b := right.flatMap frameNames
  if a.length = b.length then
    let m ← align F (history ++ a.zip b) xs ys
    if (left.map (fun f => ContextualData.frameData (f.rename (NameAlignment.perm m)))) = right.map ContextualData.frameData
    then some m else none
  else none

theorem sound {F : Finset String} {old xs ys left right m}
    (yes : check (O := O) F old xs ys left right = some m) :
    NameAlignment.Fixes (NameAlignment.perm m) F ∧ extendsOn (NameAlignment.perm m) old ∧ xs.map (act (NameAlignment.perm m)) = ys ∧
      left.map (Frame.rename (NameAlignment.perm m))=right := by
  by_cases len : (left.flatMap frameNames).length = (right.flatMap frameNames).length
  · simp only [check,ite_eq_left len] at yes
    cases h : align F (old ++ (left.flatMap frameNames).zip (right.flatMap frameNames)) xs ys with
    | none => simp [h] at yes
    | some ms =>
      simp only [h] at yes
      change (if _ then some ms else none) = some m at yes
      split at yes
      · rename_i same
        obtain rfl := Option.some.inj yes
        obtain ⟨fix,hist,word⟩ := HEEquationWordAlignment.sound h
        exact ⟨fix,fun k km => hist _ (List.mem_append_left _ km),word,
          List.map_injective_iff.mpr ContextualData.frameData_injective (by simpa only [List.map_map,Function.comp_def] using same)⟩
      · contradiction
  · simp only [check,ite_eq_right len] at yes; contradiction

theorem exact_alignment (F : Finset String) (old : History) (xs ys : List (Item O)) (left right : List Frame) :
    (check F old xs ys left right).isSome = true ↔ ∃ p : Equiv.Perm String,
      NameAlignment.Fixes p F ∧ extendsOn p old ∧ xs.map (act p)=ys ∧ left.map (Frame.rename p)=right := by
  constructor
  · intro yes; obtain ⟨m,hit⟩ := Option.isSome_iff_exists.mp yes; exact ⟨_,sound hit⟩
  · rintro ⟨p,fix,oldOK,rfl,rfl⟩
    let a := left.flatMap frameNames
    let b := (left.map (Frame.rename p)).flatMap frameNames
    have ab : a.map p=b := by simp [a,b,frame_names,List.flatMap_map,List.map_flatMap]
    have len : a.length=b.length := by simpa using congrArg List.length ab
    have pairs := (zip_eq p a b len).mpr ab
    have past : extendsOn p (old ++ a.zip b) := fun x mem =>
      (List.mem_append.mp mem).elim (oldOK x) (pairs x)
    have found := (HEEquationWordAlignment.exact_alignment F _ xs (xs.map (act p))).mpr ⟨p,fix,past,rfl⟩
    obtain ⟨ms,ok⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨_,joint,_⟩ := HEEquationWordAlignment.sound ok
    have same := (zip_eq (NameAlignment.perm ms) a b len).mp (fun x mem => joint _ (List.mem_append_right _ mem))
    have namesEqual := List.map_eq_map_iff.mp (same.trans ab.symm)
    have frames : left.map (Frame.rename (NameAlignment.perm ms)) = left.map (Frame.rename p) := by
      apply List.map_congr_left; intro f hf
      exact frame_agrees _ _ f (fun name occurs => namesEqual name (List.mem_flatMap.mpr ⟨f,hf,occurs⟩))
    have encoded := congrArg (List.map ContextualData.frameData) frames
    simp only [List.map_map,Function.comp_def] at encoded
    change (if a.length=b.length then (align F (old ++ a.zip b) xs (xs.map (act p))).bind _ else none).isSome = true
    rw [ite_eq_left len,ok]
    simpa [List.map_map,Function.comp_def] using encoded

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationFrameAlignment
