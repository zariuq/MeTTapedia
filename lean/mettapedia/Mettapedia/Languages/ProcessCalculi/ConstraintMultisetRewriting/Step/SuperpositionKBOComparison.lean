module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionKBO
public import Mettapedia.Logic.LP.TermEquality

/-!
# Deciding the linked Knuth--Bendix comparison

The variable multiplicity condition is tested in all three cases.
An equal-weight pair is compared by precedence, then by the first
differing argument of equal heads. The result decides the existing
inductive order; search weights do not enter the test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.KBOParams

open Mettapedia.Logic.LP

variable {sig : LPSignature} [DecidableEq sig.vars] [DecidableEq sig.constants]
  [DecidableEq sig.functionSymbols] (κ : KBOParams sig)

def prior (s t : Term sig) : Bool :=
  match thead s, thead t with
  | some p,some q => decide (κ.prec q < κ.prec p)
  | _,_ => false

def branch (f : sig.functionSymbols) (a : Fin (sig.functionArity f) → Term sig)
    (earlier : Fin (sig.functionArity f) → Term sig → Bool) : Term sig → Bool
  | .app g b =>
    if h : g = f then
      let bs : Fin (sig.functionArity f) → Term sig := h ▸ b
      (List.finRange (sig.functionArity f)).any fun i =>
        decide (∀ j, j < i → a j = bs j) && earlier i (bs i)
    else false
  | _ => false

def compareAt (s t : Term sig) (lex : Unit → Bool) : Bool :=
  decide (vars t ≤ vars s) &&
    (decide (κ.w t < κ.w s) || (decide (κ.w t = κ.w s) && (κ.prior s t || lex ())))

def above : Term sig → Term sig → Bool
  | .var x,t => κ.compareAt (.var x) t (fun _ => false)
  | .const c,t => κ.compareAt (.const c) t (fun _ => false)
  | .app f a,t =>
    κ.compareAt (.app f a) t (fun _ => branch f a (fun i => above (a i)) t)

variable {s t : Term sig}

omit [DecidableEq sig.constants] [DecidableEq sig.functionSymbols] in
theorem compare_sound {lex : Unit → Bool}
    (ordered : vars t ≤ vars s → κ.w t = κ.w s → lex () = true → κ.Gt s t)
    (test : κ.compareAt s t lex = true) : κ.Gt s t := by
  simp only [compareAt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨le,small|⟨same,head|sub⟩⟩ := test
  · exact .weight le small
  · unfold prior at head
    split at head
    next p q sp tq => exact .prec le same sp tq (of_decide_eq_true head)
    contradiction
  exact ordered le same sub

theorem above_sound : ∀ s t : Term sig, κ.above s t = true → κ.Gt s t
  | .var x,t,h => κ.compare_sound (fun _ _ bad => by contradiction) h
  | .const c,t,h => κ.compare_sound (fun _ _ bad => by contradiction) h
  | .app f a,t,h => by
    rw [above] at h
    refine κ.compare_sound ?_ h
    intro le eq pass
    cases t with
    | var => contradiction
    | const => contradiction
    | app g b =>
      simp only [branch] at pass
      split at pass
      next he =>
        subst g
        simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
          decide_eq_true_eq] at pass
        obtain ⟨i,earlier,sub⟩ := pass
        exact .lex le eq i earlier (above_sound _ _ sub)
      contradiction

theorem above_complete (h : κ.Gt s t) : κ.above s t = true := by
  induction h with
  | @weight s t le lt =>
    cases s <;> simp only [above,compareAt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      <;> exact ⟨le,Or.inl lt⟩
  | @prec s t p q le eq hs ht lt =>
    have head : κ.prior s t = true := by simp [prior,hs,ht,lt]
    cases s <;> simp only [above,compareAt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      <;> exact ⟨le,Or.inr ⟨eq,Or.inl head⟩⟩
  | @lex f ss ts le eq i earlier _ ih =>
    rw [above]
    simp only [compareAt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨le,Or.inr ⟨eq,Or.inr ?_⟩⟩
    simp [branch]
    exact ⟨i,earlier,ih⟩

theorem above_iff (s t : Term sig) : κ.above s t = true ↔ κ.Gt s t :=
  ⟨κ.above_sound s t,κ.above_complete⟩

instance decides : DecidableRel κ.Gt :=
  fun s t => decidable_of_iff _ (κ.above_iff s t)

instance decidesTerms : DecidableRel κ.grounded.gt := κ.decides

instance decidesLiterals : DecidableRel κ.grounded.litGt := by
  change DecidableRel (SidesBelow κ.Gt)
  intro L M
  unfold SidesBelow
  infer_instance

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.KBOParams
