module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Operational
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveChecking

@[expose] public section

/-! # Checking dependent rewrite and equation witnesses

An instance cites a declaration in a finite inventory, supplies its
simultaneous argument assignment, and provides certificates for the argument
types and displayed result sort. Checking computes the two endpoints.
A move adds a finite equation proof before and after this instance.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.Receipts

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitiveChecking

variable {H : Type} {R : Rules H} {n : Nat}
variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]
variable (D : StructuralConversionCode.RootDecoder R.computation)

structure Instance (rules : List (Schema H)) (Γ : Ctx H n) where
  index : Fin rules.length
  assignment : Sub H rules[index].arity n
  arguments : SubstitutionRequest D rules[index].telescope Γ assignment
  conversion : StructuralConversionCode.Code H D.Code n

def Instance.endpoints {rules : List (Schema H)} {Γ : Ctx H n} (displayed : Tm H n)
    (receipt : Instance D rules Γ) : Option (Tm H n × Tm H n) :=
  let s := rules[receipt.index]
  if receipt.arguments.check D && receipt.conversion.check R.headEq D.decode (subst receipt.assignment s.leftType) displayed then
    some (subst receipt.assignment s.left, subst receipt.assignment s.right)
  else none

theorem instance_iff (rules : List (Schema H)) {Γ : Ctx H n} (formed : FormationSensitive.ContextFormation R Γ)
    (A x y : Tm H n) :
    InstanceAt R {s | s ∈ rules} Γ A x y ↔
      ∃ receipt : Instance D rules Γ, receipt.endpoints D A = some (x,y) := by
  constructor
  · rintro ⟨s, h, σ, types, rfl, rfl, conv⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
    obtain ⟨args, argOK⟩ := SubstitutionRequest.complete D formed types
    obtain ⟨cc, ccOK⟩ := (StructuralConversionCode.Code.conversion_iff_checked D).mp conv
    refine ⟨⟨i,σ,args,cc⟩, ?_⟩
    unfold Instance.endpoints
    exact if_pos (Bool.and_eq_true_iff.mpr ⟨argOK,ccOK⟩)
  · rintro ⟨⟨i,σ,args,cc⟩, h⟩
    dsimp only [Instance.endpoints] at h
    split at h
    · rename_i accepted
      obtain ⟨argsOK,ccOK⟩ := Bool.and_eq_true_iff.mp accepted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rules[i], List.getElem_mem i.isLt, σ, (args.sound D argsOK).2, rfl, rfl,
        StructuralConversionCode.Code.check_sound D ccOK⟩
    · contradiction

/-- Equality proof in the equivalence closure of the qualified generators. -/
inductive Equation (State Cert : Type) where
  | generator (receipt : Cert)
  | refl (state : State)
  | symm (p : Equation State Cert)
  | trans (p q : Equation State Cert)

def Equation.read {State Cert : Type} [DecidableEq State] (decode : Cert → Option (State × State)) :
    Equation State Cert → Option (State × State)
  | .generator c => decode c
  | .refl x => some (x,x)
  | .symm p => (p.read decode).map Prod.swap
  | .trans p q => do
    let (x,y) ← p.read decode
    let (z,t) ← q.read decode
    guard (y = z)
    return (x,t)

theorem EqvGen_iff {State Cert : Type} [DecidableEq State] {edge : State → State → Prop}
    (decode : Cert → Option (State × State))
    (exactly : ∀ x y, edge x y ↔ ∃ c, decode c = some (x,y)) (x y : State) :
    Relation.EqvGen edge x y ↔ ∃ code : Equation State Cert, code.read decode = some (x,y) := by
  constructor
  · intro path
    induction path with
    | rel x y e => obtain ⟨c,h⟩ := (exactly x y).mp e; exact ⟨.generator c,h⟩
    | refl x => exact ⟨.refl x,rfl⟩
    | symm x y _ ih => obtain ⟨p,h⟩ := ih; exact ⟨.symm p,by simp [Equation.read,h]⟩
    | trans x y z _ _ ih ik =>
      obtain ⟨p,h⟩ := ih
      obtain ⟨q,k⟩ := ik
      exact ⟨.trans p q,by simp [Equation.read,h,k]⟩
  · rintro ⟨code,ok⟩
    induction code generalizing x y with
    | generator c => exact .rel _ _ ((exactly _ _).mpr ⟨c,ok⟩)
    | refl a => cases ok; exact .refl _
    | symm p ih =>
      cases h : p.read decode with
      | none => simp [Equation.read,h] at ok
      | some pair =>
        obtain ⟨a,b⟩ := pair
        simp only [Equation.read,h,Option.map_some, Prod.swap_prod_mk,Option.some.injEq] at ok
        cases ok; exact .symm _ _ (ih _ _ h)
    | trans p q ih ik =>
      cases h : p.read decode with
      | none => simp [Equation.read,h] at ok
      | some pair =>
        obtain ⟨a,b⟩ := pair
        cases k : q.read decode with
        | none => simp [Equation.read,h,k] at ok
        | some pair =>
          obtain ⟨c,d⟩ := pair
          by_cases eq : b = c
          · subst c
            simp [Equation.read,h,k] at ok
            obtain ⟨rfl,rfl⟩ := ok; exact .trans _ _ _ (ih _ _ h) (ik _ _ k)
          · simp [Equation.read,h,k,eq] at ok

structure Move (equations rewrites : List (Schema H)) (Γ : Ctx H n) where
  before : Equation (Tm H n) (Instance D equations Γ)
  firing : Instance D rewrites Γ
  after : Equation (Tm H n) (Instance D equations Γ)

def Move.endpoints {E P : List (Schema H)} {Γ : Ctx H n} (A : Tm H n)
    (m : Move D E P Γ) : Option (Tm H n × Tm H n) := do
  let (a,x) ← m.before.read (Instance.endpoints D A)
  let (u,v) ← m.firing.endpoints D A
  let (y,b) ← m.after.read (Instance.endpoints D A)
  guard (x = u ∧ v = y)
  return (a,b)

theorem move_iff (E P : List (Schema H)) {Γ : Ctx H n} (formed : FormationSensitive.ContextFormation R Γ)
    (A x y : Tm H n) :
    (modulo R {e | e ∈ E} {p | p ∈ P} Γ A).Step x y ↔
      ∃ receipt : Move D E P Γ, receipt.endpoints D A = some (x,y) := by
  have equiv (a b : Tm H n) := EqvGen_iff (Instance.endpoints D A) (instance_iff D E formed A) a b
  constructor
  · rintro ⟨u,v,left,step,right⟩
    obtain ⟨p,h⟩ := (equiv _ _).mp left
    obtain ⟨q,k⟩ := (equiv _ _).mp right
    obtain ⟨c,j⟩ := (instance_iff D P formed A u v).mp step
    exact ⟨⟨p,c,q⟩, by simp [Move.endpoints,h,k,j]⟩
  · rintro ⟨⟨p,c,q⟩, checked⟩
    cases h : p.read (Instance.endpoints D A) with
    | none => simp [Move.endpoints,h] at checked
    | some pair =>
      obtain ⟨a,b⟩ := pair
      cases j : c.endpoints D A with
      | none => simp [Move.endpoints,h,j] at checked
      | some pair =>
        obtain ⟨u,v⟩ := pair
        cases k : q.read (Instance.endpoints D A) with
        | none => simp [Move.endpoints,h,j,k] at checked
        | some pair =>
          obtain ⟨w,t⟩ := pair
          by_cases meets : b = u ∧ v = w
          · obtain ⟨rfl,rfl⟩ := meets
            simp [Move.endpoints,h,j,k] at checked
            obtain ⟨rfl,rfl⟩ := checked
            exact ⟨_,_,(equiv _ _).mpr ⟨p,h⟩, (instance_iff D P formed A _ _).mpr ⟨c,j⟩,
              (equiv _ _).mpr ⟨q,k⟩⟩
          · simp [Move.endpoints,h,j,k,meets] at checked

end Mettapedia.GSLT.LanguageDef.DependentSignatures.Receipts
