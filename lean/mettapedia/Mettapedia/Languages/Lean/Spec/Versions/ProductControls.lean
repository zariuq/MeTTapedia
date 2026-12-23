module

public import Mettapedia.Languages.Lean.Spec.Versions.ProductEvidence
public import Mettapedia.Languages.Lean.Spec.Versions.PrefixReadback

/-!
# An application revealing its last product by substitution

The polymorphic identity is given a type of functions, the identity
of that type, and one further argument. Only the first two products
are visible before substitution, but the result is still a function.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Controls

open Expr Check Demand Mettapedia.Machines.Delayed

def prop := Expr.sort .zero
def type0 := Expr.sort (.succ .zero)
def kind := Expr.sort (.imax (.succ (.succ .zero)) (.succ (.succ .zero)))
def typeEndo := Expr.forallE type0 type0
def self := Expr.lam type0 (.bvar 0)
def poly := Expr.lam kind (.lam (.bvar 0) (.bvar 0))
def polyType := Expr.forallE kind (.forallE (.bvar 0) (.bvar 1))
def evidence : Inputs := [(typeEndo,kind),(self,typeEndo),(prop,type0)]
def subject := poly.appN [typeEndo,self,prop]

theorem dynamic_product :
    replay polyType #[] evidence = none ∧
    grouped 3 polyType evidence = some type0 ∧
    grouped 1 polyType evidence = some type0 ∧
    grouped 0 polyType evidence = none := by decide +kernel

theorem node_bounds :
    let middle := poly.appN [typeEndo,self]
    issue 3 poly polyType (evidence.take 2) middle typeEndo = true ∧
    issue 3 middle typeEndo (evidence.drop 2) subject type0 = true ∧
    issue 3 poly polyType evidence subject type0 = false ∧
    issue 1 poly polyType (evidence.take 2) middle typeEndo = false ∧
    issue 3 poly polyType [(typeEndo,kind),(self,kind)] middle typeEndo = false ∧
    issue 3 poly polyType [(typeEndo,kind),(self,typeEndo)] subject typeEndo = false ∧
    issue 3 poly polyType [(typeEndo,kind),(self,typeEndo)] middle type0 = false := by
  decide +kernel

local notation "J" => TypedDefEq true ProjGuardPolicy.strictNeverZero Env.empty (fun _ => False) 0
  _root_.Lean.DefinitionSafety.safe []

theorem polyTyped : J poly poly polyType :=
  .lamDF (.sortDF ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC))

theorem evidenceTyped : ∀ p ∈ evidence, J p.1 p.1 p.2 := by
  intro p h
  simp only [evidence,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact .forallEDF (.sortDF trivial trivial rfl) (.sortDF trivial trivial rfl)
  · exact .lamDF (.sortDF trivial trivial rfl) (.bvar .zeroC)
  · exact .sortDF trivial trivial rfl

theorem typed : J subject subject type0 :=
  grouped_typed (by decide : 0 < 3) polyTyped evidenceTyped dynamic_product.2.1

def search := Check.run true .strictNeverZero Env.empty [] [] 0 .safe 24

theorem discover :
    (walk search [] polyType #[] [typeEndo,self,prop]).toOption = some type0 ∧
    (walk search [] polyType #[] [typeEndo,prop,prop]).isNo = true := by
  decide +kernel

theorem exhausted : walk (fun _ => .out) [] polyType #[] [typeEndo] = .out := by rfl


theorem demanded_slots (x y z : Expr) :
    let b := Expr.lam (.bvar 0) (.app (.bvar 1) (.bvar 1))
    instantiate b #[x,y] = instantiate b #[z,y] := by
  intro b
  apply Demand.congr
  intro i h
  have used : i.val = 0 := by
    simp only [b,hasLooseBVar,Bool.or_eq_true,beq_iff_eq] at h
    omega
  obtain rfl : i = ⟨0,by simp⟩ := Fin.ext used
  rfl

theorem depth_and_scope :
    instantiate (.lam (.bvar 1) (.app (.bvar 0) (.bvar 2))) #[.bvar 3,.bvar 0] =
      .lam (.bvar 3) (.app (.bvar 0) (.bvar 4)) ∧
    instantiate (.bvar 3) #[prop,type0] ≠ instantiate (.bvar 3) #[prop] ∧
    instantiate (.bvar 1) #[prop,type0] ≠ instantiate (.bvar 1) #[type0,prop] := by
  decide +kernel

theorem lazy_answer :
    (Mettapedia.Machines.Delayed.run inspect 12 (load subject)).map answer = some prop := by
  have same : answer = language.readback := funext answer_eq
  rw [same]
  decide +kernel


theorem staged_beta :
    let first := Checked.peel poly [typeEndo,self,prop]
    let second := Checked.peel self [prop]
    first.supplied = [typeEndo,self] ∧ first.rest = [prop] ∧
    Prefix.output first = .app self prop ∧ Prefix.output second = prop ∧
    betaN poly [typeEndo,self,prop] ≠ Prefix.output first := by decide +kernel

theorem staged_budget :
    let evaluate (n : Nat) := Checked.execute Prefix.direct .strictNeverZero Env.empty
      [] [] 0 .safe 24 n [] subject type0
    evaluate 2 = .out ∧ evaluate 3 = .ok prop := by
  constructor <;> rfl

end Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Controls
