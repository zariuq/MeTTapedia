module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BinderHeap
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PresentationIntrinsicBinding
public import Mettapedia.OSLF.Syntax.LambdaContextualRung
public import Mettapedia.OSLF.Syntax.BindingSignatureABTSubstitution

/-! # Strong beta reduction at a scoped occurrence

The reference judgment has four inference rules, including abstraction
congruence. Its selected beta occurrence is in the extended context, not a
closed redex computed at the root and blindly lifted afterwards. -/

@[expose] public section

namespace Mettapedia.OSLF.Binding.LambdaContextualRung
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Metagraph
abbrev BinderPlace := Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Position.Context
abbrev Exp (Γ : Ctx sig) := Term sig Γ .term

def Context.lower (code : Presentation.Intrinsic.HeadPresentation sig) : Context Γ Δ → BinderPlace Presentation.Payloads.Head
  | .hole => .hole
  | .appLeft c a => .child (code.view (sort := ()) ⟨_,Op.app⟩) [] 0 (c.lower code)
      (.cons 0 (Presentation.Intrinsic.lower code a) .nil)
  | .appRight f c => .child (code.view (sort := ()) ⟨_,Op.app⟩)
      [(0,Presentation.Intrinsic.lower code f)] 0 (c.lower code) .nil
  | .underLam c => .child (code.view (sort := ()) ⟨_,Op.lam⟩) [] 1 (c.lower code) .nil

theorem Context.plug_lower (code : Presentation.Intrinsic.HeadPresentation sig)
    (c : Context Γ Δ) (s : Exp Δ) :
    (c.lower code).fill (Presentation.Intrinsic.lower code s) = Presentation.Intrinsic.lower code (c.plug s) := by
  induction c with
  | hole => rfl
  | appLeft inner a ih =>
    change _ = Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node _ (.cons 0 (Presentation.Intrinsic.lower code (inner.plug s)) _)
    rw [← ih]; rfl
  | appRight f inner ih =>
    change _ = Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node _ (.cons 0 _ (.cons 0 (Presentation.Intrinsic.lower code (inner.plug s)) .nil))
    rw [← ih]; rfl
  | underLam inner ih =>
    change _ = Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node _ (.cons 1 (Presentation.Intrinsic.lower code (inner.plug s)) .nil)
    rw [← ih]; rfl

theorem Context.ambient_depth (code : Presentation.Intrinsic.HeadPresentation sig) (c : Context Γ Δ) :
    Γ.length + (c.lower code).depth = Δ.length := by
  induction c with
  | hole => rfl
  | appLeft _ _ ih | appRight _ _ ih => simpa [Context.lower,
      Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Position.Context.depth] using ih
  | underLam inner ih =>
    change _ + 1 + (inner.lower code).depth = _ at ih
    change _ + (1 + (inner.lower code).depth) = _
    omega

/-- Concrete, reversible constructor tags for this two-operator calculus. -/
def betaHeads : Presentation.Intrinsic.HeadPresentation sig where
  key := ⟨"lambda.beta",1⟩
  view := fun head => match head with
    | ⟨.term,.app⟩ => .symbol 0
    | ⟨.term,.lam⟩ => .symbol 1
  expand := fun h => match h with
    | .symbol 0 => some ⟨_,Op.app⟩
    | .symbol 1 => some ⟨_,Op.lam⟩
    | _ => none
  expand_view := by rintro _ ⟨s,h⟩; cases h <;> rfl

/-- Executable beta on represented terms. Index zero is the argument; all
other ambient indices lose the eliminated binder. Parallel substitution
itself lifts this assignment below any further binding fields. -/
def contract (body arg : Presentation.Payloads.Term) : Presentation.Payloads.Term :=
  Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.substituteMany
    (fun | 0 => arg | k+1 => .idx k) body

theorem contract_exact (code : Presentation.Intrinsic.HeadPresentation sig)
    {Δ : Ctx sig} (b : Exp (.term :: Δ)) (a : Exp Δ) :
    contract (Presentation.Intrinsic.lower code b) (Presentation.Intrinsic.lower code a) =
      Presentation.Intrinsic.lower code (inst b a) := by
  let rho : Nat → Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term (CommonABT.Head sig) :=
    fun | 0 => CommonABT.lower a | k+1 => .idx k
  have agrees (s : Srt) (v : Var (.term :: Δ) s) :
      CommonABT.lower (extend a s v) = rho (CommonABT.index v) := by cases v <;> rfl
  change _ = Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.mapHeads (code.view (sort := ()))
    (CommonABT.lower (bind (extend a) b))
  rw [CommonABT.lower_bind (extend a) rho agrees b,
    Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.mapHeads_substitute]
  unfold contract
  apply congrArg (fun env => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.substituteMany env
    (Presentation.Intrinsic.lower code b))
  funext k; cases k <;> rfl

/-- Only the result of the contracted beta site is published. The statement
tracks which occurrence changed even when two occurrences share a handle. -/
theorem physical_step {O : Type*} [DecidableEq O] (code : Presentation.Intrinsic.HeadPresentation sig)
    (w : World O) (o : O) {s t : Exp Γ} (step : Step Γ s t)
    (start : w.sees o = some (BinderHeap.encode (Presentation.Intrinsic.lower code s))) :
    ∃ (Δ : Ctx sig) (c : Context Γ Δ) (v : Exp Δ) (next : World O),
      Changes w o (BinderHeap.shell (c.lower code)).path (BinderHeap.encode (Presentation.Intrinsic.lower code v)) next ∧
      ∀ q, next.sees q = if q = o then some (BinderHeap.encode (Presentation.Intrinsic.lower code t)) else w.sees q := by
  obtain ⟨Δ,c,b,a,rfl,rfl⟩ := step_iff_context_beta.mp step
  rw [← c.plug_lower] at start
  obtain ⟨⟨next,run⟩,all⟩ := BinderHeap.physical_exact w o (c.lower code) _ (Presentation.Intrinsic.lower code (inst b a)) start
  exact ⟨Δ,c,inst b a,next,run,by simpa only [Context.plug_lower] using (all next run).2⟩

/-- Only source beta redexes are authorized, but the result is observed by
reading the target occurrence of the independently defined heap operation. -/
def HeapBeta {O : Type*} [DecidableEq O] (w : World O) (o : O) (s : Exp Γ) (next : World O) : Prop :=
  ∃ (Δ : Ctx sig) (c : Context Γ Δ) (b : Exp (.term :: Δ)) (a : Exp Δ),
    s = c.plug (appT (lamT b) a) ∧ Changes w o (BinderHeap.shell (c.lower betaHeads)).path
      (BinderHeap.encode (contract (Presentation.Intrinsic.lower betaHeads b)
        (Presentation.Intrinsic.lower betaHeads a))) next

theorem heap_beta_iff {O : Type*} [DecidableEq O] (w : World O) (o : O) (s t : Exp Γ)
    (start : w.sees o = some (BinderHeap.encode (Presentation.Intrinsic.lower betaHeads s))) :
    Step Γ s t ↔ ∃ next, HeapBeta w o s next ∧
      next.sees o = some (BinderHeap.encode (Presentation.Intrinsic.lower betaHeads t)) := by
  constructor
  · intro step
    obtain ⟨Δ,c,b,a,rfl,rfl⟩ := step_iff_context_beta.mp step
    rw [← c.plug_lower] at start
    obtain ⟨⟨next,run⟩,all⟩ := BinderHeap.physical_exact w o (c.lower betaHeads) _
      (Presentation.Intrinsic.lower betaHeads (inst b a)) start
    exact ⟨next,⟨Δ,c,b,a,rfl,by simpa only [contract_exact] using run⟩,
      by simpa [Context.plug_lower] using (all next run).2 o⟩
  · rintro ⟨next,⟨Δ,c,b,a,rfl,run⟩,read⟩
    rw [contract_exact] at run
    rw [← c.plug_lower] at start
    obtain ⟨_,all⟩ := BinderHeap.physical_exact w o (c.lower betaHeads) _
      (Presentation.Intrinsic.lower betaHeads (inst b a)) start
    have same := (all next run).2 o
    simp only [eq_self,ite_true,Context.plug_lower,read,Option.some.injEq] at same
    have eq := Presentation.Intrinsic.lower_injective betaHeads (BinderHeap.faithful same)
    rw [eq]
    exact c.congr_step (.beta b a)

end Mettapedia.OSLF.Binding.LambdaContextualRung
