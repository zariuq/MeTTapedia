module

public import Mettapedia.Machines.BinderImages
public import Mettapedia.Languages.Lean.Spec.ExpressionExtent
public import Mettapedia.Languages.Lean.Spec.Versions.ProductEvidence

/-!
# Comparing product images with suspended arguments

Keep the residual product and the array of arguments in a typing
derivation. Compare the resulting type to an expected domain one layer
at a time. Both expressions can be open at the typing context. This
comparison is structural and never invokes definitional conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Images

open Expr Demand
open Mettapedia.Machines.ImageAgreement
open Mettapedia.Machines.ImageAgreement.Binders

inductive Head where
  | leaf (e : Expr)
  | app
  | lam
  | pi
  | «let»
  | proj (typeName : Lean.Name) (field : Nat)

def Head.same : Head → Head → Bool
  | .leaf l,.leaf r => l.eqB r
  | .app,.app | .lam,.lam | .pi,.pi | .«let»,.«let» => true
  | .proj c i,.proj d j => c == d && i == j
  | _,_ => false

theorem Head.equal (a b : Head) : a.same b = true ↔ a = b := by
  cases a <;> cases b <;> simp [same,Expr.eqB_iff]

def look : Expr → Form Head Expr
  | .bvar i => .index i
  | .app f a => .op .app [(0,f),(0,a)]
  | .lam A b => .op .lam [(0,A),(1,b)]
  | .forallE A B => .op .pi [(0,A),(1,B)]
  | .letE A v b => .op .«let» [(0,A),(0,v),(1,b)]
  | .proj c i s => .op (.proj c i) [(0,s)]
  | e => .op (.leaf e) []

def combine : Form Head Expr → Option Expr
  | .index i => some (.bvar i)
  | .op .app [(0,f),(0,a)] => some (.app f a)
  | .op .lam [(0,A),(1,b)] => some (.lam A b)
  | .op .pi [(0,A),(1,B)] => some (.forallE A B)
  | .op .«let» [(0,A),(0,v),(1,b)] => some (.letE A v b)
  | .op (.proj c i) [(0,s)] => some (.proj c i s)
  | .op (.leaf e) [] => some e
  | _ => none

theorem combine_look (e : Expr) : combine (look e) = some e := by cases e <;> rfl

theorem distinct : Function.Injective look := by
  intro x y eq
  exact Option.some.inj (by rw [← combine_look x,eq,combine_look])

open Expr.Extent (count loose scope)

theorem smaller (x : Expr) : ((look x).outer.children.map count).sum < count x := by
  cases x <;> simp [look,Form.outer,count,Nat.add_assoc]

def read : View Expr → Expr
  | ⟨.apply args,d,e⟩ => e.substAll args 0 d
  | ⟨.lift k,d,e⟩ => e.liftN k d

theorem applied (body : Expr) (args : Array Expr) :
    read (Binders.start body args) = instantiate body args := by
  rw [instantiate_eq]
  rfl

theorem shifted_read (e : Expr) (n d : Nat) :
    (shifted n d (look e)).read read = (look (e.liftN n d)).outer := by
  cases e with
  | bvar => rw [liftN_bvar]; rfl
  | _ => rfl

theorem exposed (v : View Expr) :
    (expose look v).read read = (look (read v)).outer := by
  obtain ⟨how,d,e⟩ := v
  cases how with
  | lift n => exact shifted_read e n d
  | apply args =>
    cases e with
    | bvar i =>
      rw [expose,read,substAll_bvar]
      simp only [look,Nat.add_zero]
      split
      · rfl
      · cases arg : args[i-d]? with
        | none => rfl
        | some a => exact shifted_read a d 0
    | _ => rfl

def fixed : View Expr → Bool
  | ⟨.apply args,d,e⟩ => args.isEmpty || decide (loose e ≤ d)
  | ⟨.lift k,d,e⟩ => k == 0 || decide (loose e ≤ d)

theorem unchanged (v : View Expr) (h : fixed v = true) : read v = v.term := by
  obtain ⟨how,d,e⟩ := v
  cases how with
  | lift k =>
    rcases (by simpa [fixed,scope] using h : k = 0 ∨ e.ClosedN d) with rfl | yes
    · exact liftN_zero _ _
    · exact yes.liftN_eq (Nat.le_refl _)
  | apply args =>
    rcases (by simpa [fixed,scope] using h : args = [] ∨ e.ClosedN d) with rfl | yes
    · exact (substAll_nil _ _ _).trans (liftN_zero _ _)
    · rw [read,← Demand.fill_eq (σ := args) (ρ := fun i : Fin args.length => args[i.val])
        rfl (by intro i; exact List.getElem?_eq_getElem i.isLt)]
      exact Demand.closed yes _

def description : Presentation Expr Head :=
  ⟨look,distinct,read,exposed,count,smaller,Head.same,Head.equal,fixed,unchanged⟩

def machine := description.machine Expr.eqB (fun _ _ h => Expr.eqB_iff.mp h)

theorem images {x y : Expr} {σ τ : Array Expr} {limit : Nat}
    (pass : machine.agrees limit (Binders.start x σ) (Binders.start y τ) = true) :
    instantiate x σ = instantiate y τ := by
  rw [← applied,← applied]
  exact machine.sound pass

theorem decision (x y : Expr) (σ τ : Array Expr) (limit : Nat) :
    machine.compareWith Expr.eqB limit (Binders.start x σ) (Binders.start y τ) = true ↔
      instantiate x σ = instantiate y τ := by
  rw [Machine.compareWith_eq _ _ (fun _ => Expr.eqB_iff.mpr rfl), Expr.eqB_iff,
    ← applied,← applied]
  rfl

end Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Images
