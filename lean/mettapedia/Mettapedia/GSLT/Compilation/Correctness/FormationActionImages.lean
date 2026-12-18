module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionReceipts

/-!
# Executable action on supplied formation receipts
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.TypeTheory.TelescopeJudgment (Var)
open Judgments.Meaning (Instance slots Judgment)
open DirectedEventually (Eventually)

namespace Arrow

variable {P Q : Stage} (f : Arrow P Q)

/-- Reporting a translated proof gives the original list of child
proofs, in order, with exactly the declared changes. -/
theorem report_image (n m : Nat) {q : P.goal} (d : Derivation f.domain q) :
    f.forward n (Stage.report m (P := P) (f.originalMap.translate d)) =
      Stage.report n (P := Q) (f.push.translate d) := by
  refine Mettapedia.TypeTheory.JudgmentDerivation.Derivation.rec (S := f.domain)
    (motive := fun _ h => f.forward n (Stage.report m (P := P) (f.originalMap.translate h)) =
      Stage.report n (P := Q) (f.push.translate h)) ?_ d
  rintro q ⟨pos | ⟨i,u⟩,ok⟩ children ih
  · change f.forward n (.localAt pos.idx) = .localAt (pos.map f.value).idx
    erw [forward,Var.idx_map]
    rfl
  · let target := f.send u ok
    let atSlot := fun k : Fin (slots (Q.rules.get (f.site i))).length =>
      cast (congrArg (Derivation Q.source) (f.child_goal q i u ok k))
        (f.push.translate (children (f.port i k)))
    change f.forward n (.rule i.val u.assign m
        (List.ofFn (n := (slots (P.rules.get i)).length) fun k =>
          Stage.report m (P := P) (f.originalMap.translate (children k)))) =
      .rule (f.site i).val target.assign n (List.ofFn fun k => Stage.report n (P := Q) (atSlot k))
    erw [forward,List.map_ofFn]
    refine congrArg (Receipt.rule (M := Q.model) (f.index i.val) (assignment f.symbols u.assign) n) ?_
    refine List.ext_getElem (by rw [List.length_ofFn,List.length_ofFn]; exact (f.width i).symm) ?_
    intro z hz ht
    rw [List.getElem_ofFn,List.getElem_ofFn]
    dsimp only [atSlot,Function.comp_apply]
    erw [Stage.report_cast]
    · exact ih _
    · exact f.child_goal q i u ok _

/-- Replay recovers a proof of the restricted signature. Its erasure
is exactly the submitted receipt, up to the test scheduler. -/
theorem recover (c : P.receipt) (q : P.goal)
    (seen : P.replay c q) (permitted : f.enabled c) :
    ∃ d : Derivation f.domain q, ∀ n,
      Stage.report n (P := P) (f.originalMap.translate d) = (identity P).forward n c := by
  induction c using forward.induct (P := P) generalizing q with
  | case1 i =>
    obtain ⟨pos,_,atI⟩ := List.any_eq_true.mp (show
      (InferenceSearch.positions (α := Judgment P.model P.heads) q.concl q.hyps).any
        (·.idx == i) from seen)
    refine ⟨.node ⟨.inl pos,rfl⟩ (fun k => nomatch k),fun n => ?_⟩
    rw [forward]
    exact congrArg Receipt.localAt (beq_iff_eq.mp atI)
  | case2 i a tests cs ih =>
    obtain ⟨hi,u,checked,kids⟩ := Replay.selected (test := P.tests)
      (ds := P.heads) (rs := P.rules) (q := q) seen
    have assigned : u.assign = a := by
      unfold InferenceSearch.check at checked
      dsimp only at checked
      split at checked
      · cases checked
        rfl
      · contradiction
    subst a
    let j : Fin P.rules.length := ⟨i,hi⟩
    let count := (slots (P.rules.get j)).length
    erw [enabled,List.getElem?_eq_getElem hi] at permitted
    obtain ⟨ok,sub⟩ := Bool.and_eq_true_iff.mp permitted
    have okAt : allowed f.symbols u.assign (P.rules.get j) := ok
    have listed : List.Forall₂ (fun e z => P.replay e z = true) cs
        (List.ofFn (child q j u)) := Replay.ordered kids
    have len : cs.length = count := listed.length_eq.trans List.length_ofFn
    let entry := fun k : Fin count => cs.get (k.cast len.symm)
    have subproof (k : Fin count) : ∃ d : Derivation f.domain (child q j u k), ∀ n,
        Stage.report n (P := P) (f.originalMap.translate d) =
          (identity P).forward n (entry k) := by
      have inside := List.get_mem cs (k.cast len.symm)
      have read := listed.get (k.cast len.symm).isLt (by rw [List.length_ofFn]; exact k.isLt)
      rw [List.get_ofFn] at read
      exact ih _ inside _ read (List.all_eq_true.mp sub _ inside)
    choose branch recorded using subproof
    refine ⟨.node ⟨.inr ⟨j,u⟩,okAt⟩ branch,fun n => ?_⟩
    change Receipt.rule i u.assign n
      (List.ofFn fun k => Stage.report n (P := P) (f.originalMap.translate (branch k))) = _
    rw [forward]
    change _ = Receipt.rule (M := P.model) i (assignment .id u.assign) n _
    erw [assignment_id]
    apply congrArg (Receipt.rule i u.assign n)
    refine List.ext_getElem (by rw [List.length_ofFn,List.length_map,len]) ?_
    intro k hk hc
    rw [List.getElem_ofFn,List.getElem_map]
    exact recorded _ n

theorem replay_image {c : P.receipt} {q : P.goal}
    (seen : P.replay c q) (permitted : f.enabled c) :
    Eventually fun n => Q.replay (f.forward n c) (f.goal q) = true := by
  obtain ⟨d,source⟩ := f.recover c q seen permitted
  apply (Stage.eventually (P := Q) (f.push.translate d)).mono
  intro n valid
  have same := f.report_image n n d
  have unit : (identity P).comp f = f := Arrow.ext (by exact _root_.CategoryTheory.Category.id_comp f.base)
    rfl rfl rfl
  erw [source,(identity P).forward_comp f,unit] at same
  rw [same]
  exact valid

#print axioms report_image
#print axioms recover
#print axioms replay_image

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
