module

public import Mettapedia.GSLT.Compilation.EvaluationLayoutRegisters

/-! # Exact coverage of the register-renaming check for ordinary control transfers

The syntactic class ranges over all pairwise distinct operand and continuation
names. It fixes the two layouts and allows an arbitrary row name and local
type context.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep

private theorem register_pattern_correct {n : Nat} {avoid : List String} (r : Registers n) (v : OperandView n avoid) :
    isMatchCorrectAux (r.pattern v) = true := by
  have good (x) (h : x ∈ List.ofFn (fun i => Pattern.fvar (r.args i))) : isMatchCorrectAux x = true := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; rfl
  cases v with
  | whole ctrl head => simp [Registers.pattern,OperandView.render,isMatchCorrectAux,isMatchCorrectListAux,(isMatchCorrectListAux_iff_forall _).mpr good]
  | focused ctrl frame pos =>
    have fit : ∀ x ∈ (List.ofFn (fun i => Pattern.fvar (r.args i))).eraseIdx pos.val ++ [.fvar r.outer], isMatchCorrectAux x = true := by
      intro x mem
      rcases List.mem_append.mp mem with old | last
      · exact good x (List.mem_of_mem_eraseIdx old)
      · obtain rfl := List.mem_singleton.mp last; rfl
    simp [Registers.pattern,OperandView.render,isMatchCorrectAux,isMatchCorrectListAux,(isMatchCorrectListAux_iff_forall _).mpr fit]

theorem readsTransfer_iff {n : Nat} {avoid : List String} (s t : OperandView n avoid) (rule : RewriteRule) :
    readsTransfer s t rule = true ↔ ∃ r : Registers n, r.separate ∧
      operationalRow rule = controlRule rule.name [] (r.pattern s) (r.pattern t) := by
  constructor
  · intro h
    cases found : Registers.read s rule.left with
    | none => simp [readsTransfer,found] at h
    | some r =>
      have fields := (by simpa [readsTransfer,found,Bool.and_eq_true] using h :
        ((r.separate ∧ isMatchCorrectAux rule.left = true) ∧ isMatchCorrectAux rule.right = true) ∧
          {rule with typeContext := []} = controlRule rule.name [] (r.pattern s) (r.pattern t))
      exact ⟨r,fields.1.1.1,fields.2⟩
  · rintro ⟨r,sep,eq⟩
    have lhs : rule.left = r.pattern s := congrArg RewriteRule.left eq
    have rhs : rule.right = r.pattern t := congrArg RewriteRule.right eq
    change {rule with typeContext := []} = _ at eq
    have readLeft : Registers.read s rule.left = some r := by rw [lhs,Registers.read_pattern]
    simp only [readsTransfer,readLeft,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨sep,by rw [lhs]; exact register_pattern_correct r s⟩,by rw [rhs]; exact register_pattern_correct r t⟩,eq⟩

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
