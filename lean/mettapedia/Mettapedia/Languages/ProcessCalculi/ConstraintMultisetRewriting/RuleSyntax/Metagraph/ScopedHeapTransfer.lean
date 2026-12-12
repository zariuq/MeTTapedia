module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUse
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BinderHeap
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PresentationIntrinsicBinding

/-! # Scoped signature positions on the persistent metagraph
Every intrinsic constructor frame supplies an actual binding-tree position.
The encoding commutes with filling for arbitrary well-sorted signatures,
including non-first arguments and multiple binders per field. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedHeapTransfer
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ScopedEncoding (Scope BindingFrame BindingContext fillContext assembleArguments)
open Mettapedia.GSLT.LanguageDef
open Presentation
open SignatureIndexedABT.Position (prepend)
abbrev CtxPos := SignatureIndexedABT.Position.Context Payloads.Head
variable {S : Signature}
private theorem prepend_append (l r : List (Nat × Payloads.Term)) (ys : Payloads.Fields) :
    prepend (l++r) ys = prepend l (prepend r ys) := by
  induction l with | nil => rfl | cons x l ih => cases x; simp [prepend,ih]

private theorem splice {A : Type} {n : Nat} (i : Fin n) (old fresh : Fin n → A)
    (same : ∀ j, j ≠ i → fresh j = old j) :
    List.ofFn fresh = (List.ofFn old).take i.val ++ fresh i :: (List.ofFn old).drop (i.val+1) := by
  have E : List.ofFn fresh = (List.ofFn old).set i.val (fresh i) := by
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      have lt : k < n := by simpa using hk
      by_cases eq : i.val = k
      · subst k; simp
      · simpa [List.getElem_set_ne eq] using same ⟨k,lt⟩ (fun h => eq (congrArg Fin.val h).symm)
  rw [E,List.set_eq_take_append_cons_drop]
  simp [i.isLt]

def fields (code : Presentation.Intrinsic.HeadPresentation S) {Γ : Ctx S}
    {as : List (MetaArity S)} (xs : Args S as Γ) :=
  SignatureIndexedABT.mapFieldHeads (code.view (sort := ())) (CommonABT.lowerArgs xs)

theorem fields_assemble (code : Presentation.Intrinsic.HeadPresentation S) (Γ : Ctx S)
    (as : List (MetaArity S))
    (vals : (i : Fin as.length) → Term S ((as.get i).1 ++ Γ) (as.get i).2) :
    fields code (assembleArguments Γ as vals) =
      prepend (List.ofFn fun i => ((as.get i).1.length,Presentation.Intrinsic.lower code (vals i))) .nil := by
  induction as with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.ofFn_succ]
    change SignatureIndexedABT.Fields.cons _ _ (fields code (assembleArguments Γ tl _)) =
      .cons _ _ (prepend _ .nil)
    rw [ih]
    rfl

/-- The temporary dummy is used only to compute the two sibling sequences:
both exclude the selected entry. No dummy occurs in a filled result. -/
def lowerFrame (code : Presentation.Intrinsic.HeadPresentation S) {src dst : Scope S}
    (fr : BindingFrame S src dst) (inner : CtxPos) : CtxPos := by
  cases fr with
  | slot Γ s op i siblings =>
    let entries := List.ofFn (fun j => (((S.arity op).get j).1.length,
      if h : j = i then (.idx 0 : Payloads.Term) else Presentation.Intrinsic.lower code (siblings j h)))
    exact .child (code.view (sort := ()) ⟨s,op⟩) (entries.take i.val)
      (((S.arity op).get i).1.length) inner (prepend (entries.drop (i.val+1)) .nil)

theorem lower_frame_fill (code : Presentation.Intrinsic.HeadPresentation S) {src dst : Scope S}
    (fr : BindingFrame S src dst) (inner : CtxPos) (supplied : Term S src.1 src.2) (z : Payloads.Term)
    (aligned : inner.fill z = Presentation.Intrinsic.lower code supplied) :
    (lowerFrame code fr inner).fill z = Presentation.Intrinsic.lower code (fr.fill supplied) := by
  cases fr with
  | slot Γ s op i siblings =>
    let vals := fun j => if same : j = i then same.symm ▸ supplied else siblings j same
    let fresh := fun j => (((S.arity op).get j).1.length,Presentation.Intrinsic.lower code (vals j))
    let old := fun j => (((S.arity op).get j).1.length,
      if h : j = i then (.idx 0 : Payloads.Term) else Presentation.Intrinsic.lower code (siblings j h))
    have unchanged (j) (ne : j ≠ i) : fresh j = old j := by simp [fresh,old,vals,ne]
    change SignatureIndexedABT.Term.node _ (prepend ((List.ofFn old).take i.val)
      (.cons _ (inner.fill z) (prepend ((List.ofFn old).drop (i.val+1)) .nil))) =
      .node _ (fields code (assembleArguments Γ (S.arity op) vals))
    rw [fields_assemble,show (List.ofFn fun j => (((S.arity op).get j).1.length,Presentation.Intrinsic.lower code (vals j))) =
      List.ofFn fresh from rfl,splice i old fresh unchanged,prepend_append]
    simp [fresh,vals,prepend,aligned]

def lowerContext (code : Presentation.Intrinsic.HeadPresentation S) {src dst : Scope S}
    (c : BindingContext S src dst) : CtxPos := by
  induction c with
  | nil => exact .hole
  | cons previous fr ih => exact lowerFrame code fr ih

theorem lower_fill (code : Presentation.Intrinsic.HeadPresentation S) {src dst : Scope S}
    (c : BindingContext S src dst) (v : Term S src.1 src.2) :
    (lowerContext code c).fill (Presentation.Intrinsic.lower code v) = Presentation.Intrinsic.lower code (fillContext c v) := by
  induction c with
  | nil => rfl
  | cons prev fr ih =>
    exact lower_frame_fill code fr (lowerContext code prev) (fillContext prev v) _ ih

theorem physical {O : Type} [DecidableEq O] (code : Presentation.Intrinsic.HeadPresentation S)
    {src dst : Scope S} (c : BindingContext S src dst) (old v : Term S src.1 src.2) (w : World O) (o : O)
    (start : w.sees o = some (BinderHeap.encode (Presentation.Intrinsic.lower code (fillContext c old)))) :
    let root := BinderHeap.encode (Presentation.Intrinsic.lower code (fillContext c v))
    let edit := Changes w o (BinderHeap.shell (lowerContext code c)).path (BinderHeap.encode (Presentation.Intrinsic.lower code v))
    (∃ next, edit next) ∧ ∀ next, edit next →
      next.roots.live = w.roots.live ∧ ∀ x, next.sees x = if x = o then some root else w.sees x := by
  rw [← lower_fill] at start
  simpa only [lower_fill] using BinderHeap.physical_exact w o (lowerContext code c)
    (Presentation.Intrinsic.lower code old) (Presentation.Intrinsic.lower code v) start

abbrev coded (code : Presentation.Intrinsic.HeadPresentation S) {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :=
  BinderHeap.encode (Presentation.Intrinsic.lower code t)

theorem physical_read {O : Type} [DecidableEq O] (code : Presentation.Intrinsic.HeadPresentation S)
    {src dst : Scope S} (c : BindingContext S src dst) (v : Term S src.1 src.2) (w : World O) (o : O)
    (hit : w.sees o = some (coded code (fillContext c v))) :
    observe? w.heap w.roots w.values o (BinderHeap.shell (lowerContext code c)).path = some (coded code v) := by
  by_cases mem : o ∈ w.roots.live
  · have entry : w.values[w.roots.target o]? = some (coded code (fillContext c v)) := by
      simpa [World.sees,Roots.read,mem] using hit
    rw [observe?,ite_eq_right (not_not_intro mem)]
    change (follow? w.heap (w.roots.target o) _).bind (fun i => w.values[i]?) = _
    rw [follow_exact w.layout entry]
    unfold coded; rw [← lower_fill]
    exact BinderHeap.focus_exact ..
  · simp [World.sees,Roots.read,mem] at hit

/-- In the same entry snapshot one root supplies the read and another (or
the same one) receives the instantiated body. Only that occurrence changes,
even if the heap also assigns the same handle to other roots or ports. -/
theorem scoped_run {O V : Type} [DecidableEq O] [DecidableEq V] [DecidableEq S.Srt]
    {d : V → MetaArity S} (code : Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d))
    (x : V) {Γ Θ A B : Ctx S} {i j : S.Srt} (w : World O) (from_ to_ : O)
    (source : Term (ScopedRuleUse.Ext S d) A i) (p : List Nat)
    (target : Term (ScopedRuleUse.Ext S d) B j) (q : List Nat)
    (cs : PartTransfer.Spine (ScopedRuleUse.Ext S d) (d x).1 Γ)
    (us : PartTransfer.Spine (ScopedRuleUse.Ext S d) (d x).1 Θ)
    {answer : ContextualFamily.Assignment d d} {out : Term (ScopedRuleUse.Ext S d) B j}
    (run : ScopedRuleUse.run? x source p target q cs us = some (answer,out))
    (src : w.sees from_ = some (coded code source)) (dst : w.sees to_ = some (coded code target)) :
    ∃ readCtx value writeCtx old,
      PartTransfer.atAs? source p (Γ,(d x).2) = some (readCtx,value) ∧
      PartTransfer.atAs? target q (Θ,(d x).2) = some (writeCtx,old) ∧
      observe? w.heap w.roots w.values from_ (BinderHeap.shell (lowerContext code readCtx)).path = some (coded code value) ∧
      let value' := ContextualFamily.instantiate answer (.op (.inr (.mk x)) us)
      let put := Changes w to_ (BinderHeap.shell (lowerContext code writeCtx)).path (coded code value')
      (∃ next, put next) ∧ ∀ next, put next → next.roots.live = w.roots.live ∧
        ∀ root, next.sees root = if root = to_ then some (coded code out) else w.sees root := by
  obtain ⟨r,v,wr,old,sel,b,read,write,_,_,_,rfl,rfl⟩ := (ScopedRuleUse.run_exact ..).mp run
  rw [← PartTransfer.checked_readback _ _ _ read] at src
  rw [← PartTransfer.checked_readback _ _ _ write] at dst
  refine ⟨r,v,wr,old,read,write,physical_read code r v w from_ src,?_⟩
  dsimp only
  simpa only [ContextualFamily.instantiate,ContextualBinding.answer_same] using
    physical code wr old (ContextualFamily.instantiate (ContextualBinding.answer x b) (.op (.inr (.mk x)) us)) w to_ dst

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedHeapTransfer
