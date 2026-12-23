module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SharedInstallations
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictRules
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DisplayRenaming

/-!
# Recognizing identity interpretations, including under local assumptions

A reader compares the finite installation and the action on every
generator. It cannot infer identity from the lack of visible changes
to a question. Equal installations have the same contextual consequences,
the same equations and the same individual steps. The interpretation
is onto the receiving states, so it also reflects equality and lifts
each successor.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)


variable {A B : Program} {a : ActionOf A B} {h : Hop}

namespace Installation

def ports (a : ActionOf A B) : Bool :=
  (List.finRange A.root.judgments.length).all fun i =>
    decide ((a.val.ports i).index.val = i.val ∧
      List.ofFn (a.val.ports i).values =
        List.ofFn ((OpenAction.identity A.root.judgments).ports i).values)

/-- Written rule images are checked by the general rule reader.
The special case applies only in the absence of such a choice. -/
def identityAt (a : ActionOf A B) (h : Hop) : Bool :=
  h.actions.isEmpty && keepsSymbols a && ports a && same A B

theorem accepts (a : ActionOf A A) (id : a.val = OpenAction.identity A.root.judgments)
    (none : h.actions = []) : identityAt a h := by
  unfold identityAt ports keepsSymbols
  rw [id,none]
  simp [same_self,OpenAction.identity]

theorem ports_eq {ds : DependentJudgments.Signature} (i : Fin ds.length)
    (c : Call ds (ds.get i).count)
    (eq : c.index.val = i.val ∧ List.ofFn c.values =
      List.ofFn ((OpenAction.identity ds).ports i).values) :
    c = (OpenAction.identity ds).ports i := by
  obtain ⟨j,vs⟩ := c
  obtain ⟨e,hs⟩ := eq
  cases Fin.ext (by exact e : j.val = i.val)
  have he : vs = ids := List.ofFn_injective hs
  rw [he]
  rfl

structure Agreement (a : ActionOf A B) : Prop where
  maps : OpenInterpretation a
  onto : ∀ y, ∃ x, a.state x = y
  steps : ∀ x y, A.sourceGraph.Step x y ↔ B.sourceGraph.Step (a.state x) (a.state y)
  equations : ∀ x y, A.sourceGraph.Equiv x y ↔ B.sourceGraph.Equiv (a.state x) (a.state y)

theorem identity_point {ds : DependentJudgments.Signature} (q : Motion.Point ds) :
    (OpenAction.identity ds).point q = q := by
  obtain ⟨n,Γ,hs,p⟩ := q
  have e : (OpenAction.identity ds).call (n := n) = id := funext OpenAction.identity_call
  simp only [OpenAction.point,e,List.map_id_fun,id_eq]
  change Motion.Point.mk n (expandCtx Tm.const Γ) hs
    ⟨expand Tm.const p.type, expand Tm.const p.value⟩ = _
  rw [OpenAction.identity_ctx,ConstantExpansion.expand_identity,ConstantExpansion.expand_identity]

theorem sameAction (f : Motion.Advice) (ok : agrees A f)
    (u : ActionOf A (reread A f ok)) (id : u.val = OpenAction.identity A.root.judgments) :
    Agreement u := by
  have claims (q : A.Claim) : u.claim q = q := by
    apply Subtype.ext
    exact (congrArg (fun b : MapOf A A => b.sequent q.val) id).trans
      (OpenAction.identity_sequent _)
  have states (x : A.State) : u.state x = x := by
    apply Subtype.ext
    exact (congrArg (fun b : MapOf A A => b.point x.val) id).trans (identity_point _)
  refine ⟨?_,fun y => ⟨y,states y⟩,?_,?_⟩
  · intro ps q proof
    erw [show u.claim = _root_.id from funext claims,List.map_id]
    exact ((reread A f ok).derives_iff _ q).mpr
      (consequence A f ok ((A.derives_iff _ _).mp proof))
  · intro x y
    erw [states x,states y]
    exact (observations A f ok x y).1
  · intro x y
    erw [states x,states y]
    exact (observations A f ok x y).2

theorem agreement (read : action h A B = some a.val) (yes : identityAt a h) : Agreement a := by
  obtain ⟨⟨⟨_,kept⟩,all⟩,same⟩ := (by
    simpa only [identityAt,Bool.and_eq_true] using yes :
      ((_ ∧ keepsSymbols a) ∧ ports a) ∧ Installation.same A B)
  have sym := unchanged read kept
  obtain ⟨f,ok,rfl⟩ : ∃ f, ∃ ok : agrees A f, B = reread A f ok :=
    ⟨_,_,replace A B same⟩
  apply sameAction f ok
  apply OpenAction.ext _ (congrFun sym)
  intro i
  exact ports_eq i _ (of_decide_eq_true (List.all_eq_true.mp all i (List.mem_finRange i)))

theorem Agreement.lifts (ok : Agreement a) (x : A.State) (y : B.State)
    (next : B.sourceGraph.Step (a.state x) y) :
    ∃ z, A.sourceGraph.Step x z ∧ B.sourceGraph.Equiv (a.state z) y := by
  obtain ⟨z,rfl⟩ := ok.onto y
  exact ⟨z,(ok.steps _ _).mpr next,B.sourceGraph.equations.iseqv.refl _⟩

#print axioms accepts
#print axioms agreement
#print axioms Agreement.lifts

end Installation
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
