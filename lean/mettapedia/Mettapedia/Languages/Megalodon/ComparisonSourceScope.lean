module

public import Mettapedia.Languages.Megalodon.ComparisonTermDecoder

@[expose] public section

/-! # Scope preservation of the Megalodon substitutions

A bound on free term indices and a separate bound on free type indices
travel through the term supplied to a contraction. This lets the same
finite literal dictionary read each reduct and each eta expansion.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.TermDecoder
open RuleModuleBindings (Tm Tp UNat)
open RuleModuleLazyConv

variable {v : Vocabulary}

theorem shift_type {a : Tp} {n} (ok : coversType v n a) (c k : Nat) : coversType v (n+k) (tpShift c k a) := by
  induction a generalizing n c with
  | var i => simp only [tpShift]; split <;> simp only [coversType,UNat.toNat_ofNat] at * <;> omega
  | prop | base => exact ok
  | arr _ _ first second => exact ⟨first ok.1 c,second ok.2 c⟩
  | all _ body => simpa [coversType,tpShift,Nat.add_right_comm] using body ok (c+1)

theorem shift_term {t : Tm} {m n} (ok : inScope v m n t) (c k : Nat) : inScope v (m+k) n (tmShift c k t) := by
  induction t generalizing m n c with
  | db i => simp only [tmShift]; split <;> simp only [inScope,UNat.toNat_ofNat] at * <;> omega
  | named _ | prim _ => exact ok
  | app _ _ first second | imp _ _ first second => exact ⟨first ok.1 c,second ok.2 c⟩
  | lam _ _ body | all _ _ body => exact ⟨ok.1,by simpa only [Nat.add_right_comm m 1 k] using body ok.2 (c+1)⟩
  | typeApp _ _ fn => exact ⟨fn ok.1 c,ok.2⟩
  | typeLam _ body | typeAll _ body => exact body ok c

theorem shift_types_in_term {t : Tm} {m n} (ok : inScope v m n t) (c k : Nat) : inScope v m (n+k) (tmTShift c k t) := by
  induction t generalizing m n c with
  | db _ | named _ | prim _ => exact ok
  | app _ _ first second | imp _ _ first second => exact ⟨first ok.1 c,second ok.2 c⟩
  | lam _ _ body | all _ _ body => exact ⟨shift_type ok.1 c k,body ok.2 c⟩
  | typeApp _ _ fn => exact ⟨fn ok.1 c,shift_type ok.2 c k⟩
  | typeLam _ body | typeAll _ body => simpa only [tmTShift,inScope,Nat.add_right_comm n 1 k] using body ok (c+1)

theorem substitute_type {a x : Tp} {n d : Nat} (body : coversType v (n+d+1) a) (arg : coversType v n x) :
    coversType v (n+d) (tpInst d x a) := by
  induction a generalizing n d with
  | var i =>
    simp only [tpInst]; split
    · change i.toNat ≤ n+d; omega
    · split
      · exact shift_type arg 0 d
      · simp only [coversType,UNat.toNat_ofNat] at *; omega
  | prop | base => exact body
  | arr _ _ first second => exact ⟨first body.1 arg,second body.2 arg⟩
  | all _ ih => exact ih (d := d+1) body arg

theorem substitute_term {t x : Tm} {m n d : Nat} (body : inScope v (m+d+1) n t) (arg : inScope v m n x) :
    inScope v (m+d) n (tmInst d x t) := by
  induction t generalizing d m n with
  | db i =>
    simp only [tmInst]; split
    · change i.toNat ≤ m+d; omega
    · split
      · exact shift_term arg 0 d
      · simp only [inScope,UNat.toNat_ofNat] at *; omega
  | named _ | prim _ => exact body
  | app _ _ first second | imp _ _ first second => exact ⟨first body.1 arg,second body.2 arg⟩
  | lam _ _ ih | all _ _ ih => exact ⟨body.1,ih (d := d+1) body.2 arg⟩
  | typeApp _ _ fn => exact ⟨fn body.1 arg,body.2⟩
  | typeLam _ ih | typeAll _ ih => exact ih body (inScope_mono le_rfl (Nat.le_succ _) arg)

theorem substitute_types_in_term {t : Tm} {a : Tp} {m n d : Nat} (body : inScope v m (n+d+1) t)
    (arg : coversType v n a) : inScope v m (n+d) (tmTInst d a t) := by
  induction t generalizing d m n with
  | db _ | named _ | prim _ => exact body
  | app _ _ first second | imp _ _ first second => exact ⟨first body.1 arg,second body.2 arg⟩
  | lam _ _ ih | all _ _ ih => exact ⟨substitute_type body.1 arg,ih body.2 arg⟩
  | typeApp _ _ fn => exact ⟨fn body.1 arg,substitute_type body.2 arg⟩
  | typeLam _ ih | typeAll _ ih => exact ih (d := d+1) body arg

end Mettapedia.Languages.Megalodon.ComparisonText.TermDecoder
