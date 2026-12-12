module

public import Mettapedia.GSLT.Compilation.EvaluationCaptureCutSupport
public import Mettapedia.GSLT.LanguageDef.ContextSubstitution

/-! # Original indices, compact indices and open ambient variables

The scope goal consumes exactly the withheld local slots. Restoring those
slots embeds the retained variables in their original order and shifts
the complete ambient suffix by the change of prefix length.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationCaptureCuts
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Substitution (liftBVars)
open LanguageDef.ContextSubstitution

def countKept (kept : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if n ∈ kept then countKept kept n + 1 else countKept kept n

theorem restore_ambient (kept : List Nat) (size j : Nat) :
    restore (cuts kept size) (.bvar (countKept kept size + j)) = .bvar (size+j) := by
  induction size generalizing j with
  | zero => simp [cuts,countKept,restore]
  | succ n ih =>
    by_cases keep : n ∈ kept
    · simp only [cuts,countKept,ite_eq_left keep]
      simpa only [Nat.succ_add,Nat.add_succ] using ih (j+1)
    · simp only [cuts,countKept,ite_eq_right keep,restore,ih,liftBVars]
      simp [Nat.add_comm n j]; omega

theorem restore_retained (kept : List Nat) {i size : Nat} (inside : i < size) (member : i ∈ kept) :
    restore (cuts kept size) (.bvar (countKept kept i)) = .bvar i := by
  induction size with
  | zero => omega
  | succ n ih =>
    by_cases same : i = n
    · subst i
      simpa [cuts,member] using restore_ambient kept n 0
    · have lt : i < n := by omega
      by_cases last : n ∈ kept
      · simpa only [cuts,ite_eq_left last] using ih lt
      · simp [cuts,last,restore,ih lt,liftBVars,lt.not_ge]

def embedIndex (is : List Nat) (j : Nat) := is.foldr (fun cut i => if i < cut then i else i+1) j

private theorem skipped (cut depth : Nat) (p : Pattern) :
    renameAmbientBVarsAt (fun i => if i < cut then i else i+1) depth p = liftBVars (depth+cut) 1 p := by
  induction p using Pattern.inductionOn generalizing depth with
  | hbvar i =>
    simp only [renameAmbientBVarsAt,liftBVars]
    by_cases inner : i < depth
    · simp [inner,show ¬i ≥ depth+cut by omega]
    · by_cases kept : i-depth < cut
      · simp [inner,kept,show ¬i ≥ depth+cut by omega]; omega
      · simp [inner,kept,show i ≥ depth+cut by omega]; omega
  | hfvar => simp [renameAmbientBVarsAt,liftBVars]
  | happly h xs ih =>
    simp only [renameAmbientBVarsAt,liftBVars,Substitution.liftBVarsList_eq_map]
    exact congrArg (Pattern.apply h) (List.map_congr_left fun x mem => ih x mem depth)
  | hlambda n p ih =>
    simp only [renameAmbientBVarsAt,liftBVars]; congr 1
    simpa [Nat.add_right_comm] using ih (depth+1)
  | hmultiLambda k ns p ih =>
    simp only [renameAmbientBVarsAt,liftBVars]; congr 1
    simpa [Nat.add_right_comm] using ih (depth+k)
  | hsubst p v ih₁ ih₂ =>
    simp only [renameAmbientBVarsAt,liftBVars,ih₂ depth]; congr 1
    simpa [Nat.add_right_comm] using ih₁ (depth+1)
  | hcollection c xs rest ih =>
    simp only [renameAmbientBVarsAt,liftBVars,Substitution.liftBVarsList_eq_map]; congr 1
    exact List.map_congr_left fun x mem => ih x mem depth

theorem restore_is_renaming (is : List Nat) (p : Pattern) :
    restore is p = renameAmbientBVarsAt (embedIndex is) 0 p := by
  induction is with
  | nil => exact (renameAmbientBVarsAt_id 0 p).symm
  | cons c cs ih =>
    rw [restore,ih]
    have renameOne := (skipped c 0 (renameAmbientBVarsAt (embedIndex cs) 0 p)).symm
    rw [Nat.zero_add] at renameOne
    rw [renameOne,renameAmbientBVarsAt_comp]
    apply congrArg (fun ρ => renameAmbientBVarsAt ρ 0 p)
    funext j; rfl

theorem capture_iff (kept : List Nat) (size : Nat) (p q : Pattern) :
    strengthen (cuts kept size) p = some q ↔ renameAmbientBVarsAt (embedIndex (cuts kept size)) 0 q = p := by
  rw [strengthen_iff,restore_is_renaming]

#print axioms capture_iff
end Mettapedia.GSLT.Compilation.EvaluationCaptureCuts
