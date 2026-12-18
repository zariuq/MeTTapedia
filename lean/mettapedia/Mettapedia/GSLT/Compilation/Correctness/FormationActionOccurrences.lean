module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionImages

/-!
# Exact domain of receipt transport under identifications
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Judgments.Meaning (Instance)
open DirectedEventually (Eventually)

namespace Arrow

variable {P Q : Stage} (f : Arrow P Q) {q : P.goal} {c : P.receipt}

private theorem selected {i n : Nat} {cs : List P.receipt}
    {a : Judgments.Meaning.Assign Pattern} (seen : P.replay (.rule i a n cs) q) :
    ∃ h : i < P.rules.length, ∃ u : Instance P.model P.heads (P.rules.get ⟨i,h⟩) q.concl,
      u.assign = a ∧ Replay.sequence P.tests P.heads P.rules cs
        (Replay.children P.heads P.rules q ⟨i,h⟩ u) := by
  obtain ⟨h,u,check,kids⟩ := Replay.selected (test := P.tests) (q := q)
    (ds := P.heads) (rs := P.rules) seen
  refine ⟨h,u,?_,kids⟩
  unfold InferenceSearch.check at check
  dsimp only at check
  split at check
  · cases check; rfl
  · contradiction

/-- Acceptance of the specified receiving proof implies that every
apartness check encountered in the source still holds. -/
theorem necessary {n : Nat} (seen : P.replay c q)
    (moved : Q.replay (f.forward n c) (f.goal q)) : f.enabled c := by
  induction c using forward.induct (P := P) generalizing q with
  | case1 => rw [enabled]
  | case2 i a k cs ih =>
    obtain ⟨hi,u,rfl,left⟩ := selected seen
    rw [forward] at moved
    obtain ⟨hj,v,eq,right⟩ := selected moved
    let j : Fin P.rules.length := ⟨i,hi⟩
    have allowedHere : allowed f.symbols u.assign (P.rules.get j) :=
      (f.receives_iff (i := j) u).mp ⟨v,eq⟩
    have same : v = f.send (i := j) u allowedHere :=
      eq_of_heq (Instance.heq rfl eq)
    erw [enabled,List.getElem?_eq_getElem hi]
    refine Bool.and_eq_true_iff.mpr ⟨allowedHere,List.all_eq_true.mpr ?_⟩
    let questions := Replay.children P.heads P.rules q j u
    have second : List.Forall₂ (fun e z => Q.replay e z = true)
        (cs.map (f.forward n)) (questions.map f.goal) := by
      unfold questions
      rw [← f.children q j u allowedHere]
      subst v
      exact Replay.ordered right
    have first : List.Forall₂ (fun e z => P.replay e z = true) cs questions :=
      Replay.ordered left
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff] at second
    intro x member
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
    have bound : i.val < questions.length := i.isLt.trans_eq first.length_eq
    exact ih _ member (first.get i.isLt bound) (second.get i.isLt bound)

theorem replay_iff (seen : P.replay c q) :
    (∃ n, Q.replay (f.forward n c) (f.goal q)) ↔ f.enabled c := by
  constructor
  · exact fun ⟨_,moved⟩ => f.necessary seen moved
  · intro permitted
    obtain ⟨k,later⟩ := f.replay_image seen permitted
    exact ⟨k,later k le_rfl⟩

/-- The receiving checker always gets the mapped source receipt.
It never receives a separately proposed destination proof. -/
def check (q : P.goal) (c : P.receipt) (n : Nat) : Bool :=
  P.replay c q && Q.replay (f.forward n c) (f.goal q)

theorem check_iff : (∃ n, f.check q c n) ↔ P.replay c q ∧ f.enabled c := by
  simp only [check,Bool.and_eq_true]
  constructor
  · exact fun ⟨n,source,moved⟩ => ⟨source,f.necessary source moved⟩
  · rintro ⟨source,allowed⟩
    obtain ⟨n,moved⟩ := (f.replay_iff source).mpr allowed
    exact ⟨n,source,moved⟩

#print axioms necessary
#print axioms replay_iff
#print axioms check_iff

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
