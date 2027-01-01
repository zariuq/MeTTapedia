module

public import Mettapedia.Machines.Places.LeanResidual

/-!
# An inference view of the head evaluator's places

The shape-valid handle is enough to reconstruct one constructor.
Children stay at the ambient levels supplied by the binding machine,
including the different depths of a domain and its body. Inference
forces a child's expression only at the demands of the expression rule.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanClosures

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open SyntaxView LeanExpr

abbrev Shape (X : Type) := ImageAgreement.Layer (ImageAgreement.Binders.Label ExprHead) X

/-- Arity is already part of the validity of the input. The option
records that a shape alone can have the wrong number of children. -/
def decode {X : Type} : Shape X → Option (ExpressionView.Layer X)
  | ⟨.index i, []⟩ => some (.bvar i)
  | ⟨.node (.sort u) _, []⟩ => some (.sort u)
  | ⟨.node (.const c us) _, []⟩ => some (.const c us)
  | ⟨.node (.lit l) _, []⟩ => some (.lit l)
  | ⟨.node .app _, [f,x]⟩ => some (.app f x)
  | ⟨.node .lam _, [A,b]⟩ => some (.lam A b)
  | ⟨.node .forallE _, [A,B]⟩ => some (.forallE A B)
  | ⟨.node .letE _, [A,v,b]⟩ => some (.letE A v b)
  | ⟨.node (.proj t i) _, [s]⟩ => some (.proj t i s)
  | _ => none

theorem decode_map {X Y : Type} (f : X → Y) (layer : Shape X) :
    (decode layer).map (fun x => f <$> x) = decode (layer.read f) := by
  obtain ⟨tag,fields⟩ := layer
  match fields with
  | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ =>
    cases tag with
    | index => rfl
    | node op _ => cases op <;> rfl

theorem decode_expr (e : Expr) :
    decode (exprSyntax.split e).toLayer = some (ExpressionView.expose e) := by
  cases e <;> rfl

variable {B Node : Type} (V : Backing exprSyntax B Node) (b : B)

abbrev Scoped (Node : Type) := WFPlace exprSyntax Node

def draw (p : Scoped Node) := denoteAt V b p.depth p.place

theorem expose_result (p : Scoped Node) :
    (decode (exposeWFPlace V b p)).map (fun layer => draw V b <$> layer) =
      some (ExpressionView.expose (draw V b p)) := by
  rw [decode_map,draw]
  unfold draw
  rw [exposeWFPlace_reveals,decode_expr]

theorem present (p : Scoped Node) : (decode (exposeWFPlace V b p)).isSome := by
  obtain ⟨layer,found,_⟩ := Option.map_eq_some_iff.mp (expose_result V b p)
  rw [found]; rfl

def access : Access ExpressionView.Layer Expr (Scoped Node) where
  head p := (decode (exposeWFPlace V b p)).get (present V b p)
  read := draw V b

theorem accurate : (access V b).Accurate ExpressionView.expose := by
  intro p
  obtain ⟨layer,found,ok⟩ := Option.map_eq_some_iff.mp (expose_result V b p)
  simp only [access,Option.get_of_eq_some (present V b p) found,ok]

variable (ext : Bool) (E : Env) (U : Nat) (safety : DefinitionSafety)
  (fuel : Nat) (Γ : List LocalDecl)

def inferAt (p : Scoped Node) :=
  ExpressionView.atPlace ext E U safety (access V b) fuel Γ p

theorem inferred (p : Scoped Node) :
    inferAt V b ext E U safety fuel Γ p = infer ext E U safety fuel Γ (draw V b p) :=
  ExpressionView.infer_eq (accurate V b) _ _ _

theorem packed_inference {node : Node} {e : Expr} {row : Nat → Cell Node}
    {d orig : Nat} (code : V.denoteNode b node = Closures.body e)
    (valid : (packed node e row orig).Valid exprSyntax d) :
    inferAt V b ext E U safety fuel Γ ⟨d,packed node e row orig,valid.1,valid.2⟩ =
      infer ext E U safety fuel Γ (NatWeakHead.esubst (denoteAt V b d ∘ row) e) := by
  rw [inferred]
  exact congrArg _ (read b code row d orig)

end Mettapedia.Machines.Places.LeanClosures
