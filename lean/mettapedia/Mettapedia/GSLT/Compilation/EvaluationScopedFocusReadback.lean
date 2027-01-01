module

public import Mettapedia.GSLT.Compilation.EvaluationScopedFocusReadbackFrame
public import Mettapedia.GSLT.Compilation.PositionedEvaluation
import all Mettapedia.GSLT.Compilation.PositionedEvaluation

/-! # Evaluation contexts select the same typed guest port in the metagraph

Every demanded source operand is an ordinary base slot, so a sequence
of demanded positions can change the focus sort but crosses no local
binder. Replacing the focused term therefore restores the original
source context, even when some suspended siblings are open binder fields.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedFocusReadback
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration ScopedElaboration.TargetReification
open ScopedEncoding (Scope BindingContext fillContext)
open EvaluationScopedSchemaTerms (toListSchema object)
open EvaluationScopedSchemaInstantiation (address atAs_fill)
open Control.AuthoredEvaluation (Spec)
open Mettapedia.Machines.Refocusing (Context)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph (Shell)
open Mettapedia.GSLT.Compilation.PositionedEvaluation (surround)
local instance {S : Signature} : Quiver (Scope S) := ScopedEncoding.bindingFrameQuiver S

def ports {s : Spec} : {k : s.declaration.signature.Kind} → Context s.declaration.signature () k → List Nat
  | _,.nil => []
  | _,.cons tail f => ports tail ++ [f.1.before.length]

theorem surround_path {s : Spec} {k} (c : Context s.declaration.signature () k) :
    ∀ inner, (surround s.declaration c inner).path = ports c ++ inner.path := by
  induction c with
  | nil => intro arm; rfl
  | cons tail f ih =>
    intro arm
    change (surround s.declaration tail _).path = (ports tail ++ [f.1.before.length]) ++ arm.path
    rw [ih]
    simp [Shell.path,EvaluationMetagraphValues.trees_eq]

private theorem address_comp {S : Signature} {a b k : Scope S} (p : BindingContext S a b) (q : BindingContext S b k) :
    address (p.comp q) = address q ++ address p := by
  induction q with
  | nil => rfl
  | cons prev f ih => exact congrArg (List.cons _) ih

private theorem fill_comp {S : Signature} {a b k : Scope S} (p : BindingContext S a b) (q : BindingContext S b k)
    (t : Term S a.1 a.2) : fillContext (p.comp q) t = fillContext q (fillContext p t) := by
  induction q with
  | nil => rfl
  | cons prev f ih => exact congrArg f.fill ih

variable {l : LanguageDef.Source} {r : RewriteRule} {d : RuleBindingSpec} {s : Spec}
variable {root : String} {k : s.declaration.signature.Kind}

structure Cut (obj : Term (signatureOf l) [] (.base root)) (r : RewriteRule) (d : RuleBindingSpec)
    (ctx : Context s.declaration.signature () k) (focus : Pattern) where
  sort : String
  child : Term (signatureOf l) [] (.base sort)
  typed : CanonicalObject child
  view : erase child = focus
  context : BindingContext (Sig l r d) ([],.base sort) ([],.base root)
  path : address context = (PositionedEvaluation.shell s.declaration ctx).path
  rebuilt : fillContext context (object child) = object obj
  replace : ∀ t, readback (toListSchema (fillContext context t)) = ctx.plug (readback (toListSchema t))

theorem context_cut (base : EvaluationMachineLowering.BaseSlotsFor l s) (ctx : Context s.declaration.signature () k)
    (obj : Term (signatureOf l) [] (.base root)) (typed : CanonicalObject obj) (focus : Pattern)
    (source : erase obj = ctx.plug focus) : Nonempty (Cut obj r d ctx focus) := by
  let _ : Quiver (Scope (Sig l r d)) := ScopedEncoding.bindingFrameQuiver (Sig l r d)
  induction ctx generalizing focus with
  | nil => exact ⟨⟨root,obj,typed,source,.nil,rfl,rfl,fun _ => rfl⟩⟩
  | cons tail f ih =>
    let enclosing := f.1.plug focus
    obtain ⟨up⟩ := ih enclosing source
    have index : f.1.before.length ∈ s.order f.1.con :=
      List.mem_iff_getElem?.mpr ⟨_,f.2.1⟩
    obtain ⟨down⟩ := child_of_application (r := r) (d := d) base up.child up.typed f.1.con f.1.before f.1.after focus index up.view
    let ctx := (single down.frame).comp up.context
    refine ⟨⟨down.sort,down.child,down.canonical,down.view,ctx,?_,?_,?_⟩⟩
    · have shell {k'} (c : Context s.declaration.signature () k') :
          (PositionedEvaluation.shell s.declaration c).path = ports c := by
        simpa [PositionedEvaluation.shell,Shell.path] using surround_path c .hole
      dsimp only [ctx]
      rw [address_comp,up.path,shell,down.atIndex,shell]; rfl
    · exact (fill_comp (single down.frame) up.context _).trans ((congrArg (fillContext up.context) down.rebuild).trans up.rebuilt)
    · intro t
      dsimp only [ctx]
      rw [fill_comp]
      exact (up.replace _).trans (congrArg (Context.plug (g := s.declaration.signature) tail) (down.replace t))

theorem Cut.atPort {obj : Term (signatureOf l) [] (.base root)} {ctx : Context s.declaration.signature () k} {focus}
    (cut : Cut obj r d ctx focus) :
    PartTransfer.atAs? (object obj) (PositionedEvaluation.shell s.declaration ctx).path ([],.base cut.sort) =
      some (cut.context,object cut.child) := by
  rw [←cut.path,←cut.rebuilt]
  exact atAs_fill cut.context (object cut.child)

#print axioms context_cut
end Mettapedia.GSLT.Compilation.EvaluationScopedFocusReadback
