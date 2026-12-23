module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Reading
public import Mettapedia.Logic.TierZero.Certification.ScopedValues

/-! # The verified search as a selection among the authored alternatives

Run one layer with any engine for premises and either continuation for
the reduction chain. Even before assuming anything about those calls,
a success uses an alternative in the parsed definition. Soundness of
the nested calls is used only when interpreting the selected answer. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open ProofLanguage


open NatLitArith (NatOp)
open Value

structure Context where
  env : Env
  guard : ProjGuardPolicy
  rules : List Mettapedia.Languages.Lean.Spec.Equation
  levels : Nat
  safety : Lean.DefinitionSafety
  locals : List LocalDecl

namespace Context
abbrev Reader := Task → Res Expr
abbrev Next := Bool → Reader
variable (c : Context)

def methods (ops : List NatOp) (rec : Reader) (oracle : Comparison) : Methods where
  ask := oracle
  parts x y T := cong true c.guard c.env c.levels c.safety rec c.locals x y = .ok T
  functionEta x y T := etaJ rec c.locals x y = .ok T
  structureEta x y T := etaStructJ true c.guard c.env c.levels c.safety rec c.locals x y = .ok T
  head expose x w T :=
    stepJ true c.guard c.env c.rules ops c.levels c.safety rec c.locals expose false x = .ok (w,T)
  change x y := conv rec c.locals x y = .ok ()
  proposition p := isProp c.levels rec c.locals p = .ok ()

/-- All recursive responses available to one step. The search decides
which caller to use. It never needs a decision procedure for the meaning. -/
def supplied (rec : Reader) (tail : Next) : Comparison := fun x y T =>
  rec (.synth c.locals x y) = .ok T ∨ ∃ b, tail b (.synth c.locals x y) = .ok T

abbrev offered (ops : List NatOp) (rec : Reader) (tail : Next) :=
  c.methods ops rec (c.supplied rec tail)

variable {ops : List NatOp} {rec : Reader} {tail : Next} {x y w T A : Expr} {b ir : Bool}

theorem left {δ : Bool}
    (hs : stepJ true c.guard c.env c.rules ops c.levels c.safety rec c.locals δ false x = .ok (w,T))
    (ok : transL rec (tail b) c.locals w T y = .ok A) :
    GoesLeft (c.offered ops rec tail) δ x y A := by
  obtain ⟨B,h,more⟩ := Res.bind_eq_ok ok
  obtain ⟨⟨⟩,hc,rfl⟩ := Res.map_eq_ok more
  exact ⟨w,B,hs,.inr ⟨b,h⟩,hc⟩

theorem right {δ : Bool}
    (hs : stepJ true c.guard c.env c.rules ops c.levels c.safety rec c.locals δ false y = .ok (w,T))
    (ok : transR rec (tail b) c.locals x w T = .ok A) :
    GoesRight (c.offered ops rec tail) δ x y A := by
  obtain ⟨B,h,more⟩ := Res.bind_eq_ok ok
  obtain ⟨⟨⟩,hc,rfl⟩ := Res.map_eq_ok more
  exact ⟨w,T,hs,.inr ⟨b,h⟩,hc⟩

theorem expose (ok : unfoldJ true c.guard c.env c.rules ops c.levels c.safety rec (tail false)
    c.locals x y = .ok A) : Offers (c.offered ops rec tail) x y A := by
  unfold unfoldJ at ok
  rcases Res.bindElse_eq_ok ok with ⟨⟨w,T⟩,hs,ok⟩ | ⟨_,ok⟩
  · exact .inr (.inr (.inr (.inl (c.left hs ok))))
  rcases Res.bindElse_eq_ok ok with ⟨⟨w,T⟩,hs,ok⟩ | ⟨_,ok⟩
  · exact .inr (.inr (.inr (.inr (.inl (c.right hs ok)))))
  · cases ok

theorem irrelevance {fallback : Unit → Res Expr}
    (other : fallback () = .ok A → Offers (c.offered ops rec tail) x y A)
    (ok : irrelOrElse c.levels rec c.locals x y fallback = .ok A) :
    Offers (c.offered ops rec tail) x y A := by
  unfold irrelOrElse at ok
  split at ok
  · rcases Res.bindElse_eq_ok ok with ⟨p,hp,ok⟩ | ⟨_,ok⟩
    · rcases Res.bindElse_eq_ok ok with ⟨⟨⟩,prop,ok⟩ | ⟨_,ok⟩
      · obtain ⟨q,hq,more⟩ := Res.bind_eq_ok ok
        obtain ⟨⟨⟩,hc,rfl⟩ := Res.map_eq_ok more
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨.inl hp,prop,q,.inl hq,hc⟩)))))
      · exact other ok
    · exact other ok
  · exact other ok

theorem selects (ok : synthStepAt ir true c.guard c.env c.rules ops c.levels c.safety
    rec tail c.locals x y = .ok A) : Offers (c.offered ops rec tail) x y A := by
  unfold synthStepAt at ok
  split at ok
  · next eq => obtain rfl := Expr.eqB_iff.mp eq; exact .inl ok
  split at ok
  · cases ok
  rcases Res.bindElse_eq_ok ok with ⟨⟨w,T⟩,hs,ok⟩ | ⟨_,ok⟩
  · exact .inr (.inl (c.left hs ok))
  rcases Res.bindElse_eq_ok ok with ⟨⟨w,T⟩,hs,ok⟩ | ⟨_,ok⟩
  · exact .inr (.inr (.inl (c.right hs ok)))
  have rest :
      ((if headsDiffer x y then
          (unfoldJ true c.guard c.env c.rules ops c.levels c.safety rec (tail false) c.locals x y).orElse
            fun _ => cong true c.guard c.env c.levels c.safety rec c.locals x y
        else
          (cong true c.guard c.env c.levels c.safety rec c.locals x y).orElse fun _ =>
            unfoldJ true c.guard c.env c.rules ops c.levels c.safety rec (tail false) c.locals x y).orElse
        fun _ => (etaJ rec c.locals x y).orElse fun _ =>
          etaStructJ true c.guard c.env c.levels c.safety rec c.locals x y) = .ok A →
      Offers (c.offered ops rec tail) x y A := by
    intro h
    rcases Res.orElse_eq_ok h with h | h
    · split at h
      · rcases Res.orElse_eq_ok h with h | h
        · exact c.expose h
        · exact .inl h
      · rcases Res.orElse_eq_ok h with h | h
        · exact .inl h
        · exact c.expose h
    rcases Res.orElse_eq_ok h with h | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  cases ir
  · exact rest ok
  · simp only [↓reduceIte] at ok
    refine c.irrelevance ?_ ok
    exact rest

theorem selected_program (ok : synthStepAt ir true c.guard c.env c.rules ops c.levels c.safety
    rec tail c.locals x y = .ok A) :
    let m := c.offered ops rec tail
    A ∈ (eval m.model (stateValuation m.model) [term x,term y] program).types :=
  (branches _ _ _ _).mpr (c.selects ok)

abbrev judgment (eqs : Mettapedia.Languages.Lean.Spec.Equation → Prop) : Comparison :=
  TypedDefEq true c.guard c.env eqs c.levels c.safety c.locals

variable {eqs : Mettapedia.Languages.Lean.Spec.Equation → Prop}

theorem legal (valid : ResSound true c.guard c.env eqs c.levels c.safety rec)
    (laws : ∀ df ∈ c.rules, eqs df)
    (arithmetic : ∀ op ∈ ops, op.Family true c.guard c.env eqs c.levels c.safety) :
    Laws (c.methods ops rec (c.judgment eqs)) where
  parts h := cong_sound valid h
  fn h := etaJ_sound valid h
  record h := etaStructJ_sound valid h
  head h := stepJ_sound valid laws arithmetic (ν := false) h
  change h := conv_sound valid h _ _
  trans := TypedDefEq.trans
  symm := TypedDefEq.symm
  proofs h := TypedDefEq.proofIrrel (isProp_sound valid h)

theorem reader_refines (valid : ResSound true c.guard c.env eqs c.levels c.safety rec)
    (next : ∀ b, ResSound true c.guard c.env eqs c.levels c.safety (tail b)) :
    (c.methods ops rec (c.judgment eqs)).Refines (c.offered ops rec tail) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rintro x y A (h | ⟨b,h⟩)
  · exact valid _ _ h
  · exact next b _ _ h

/-- All schedules of the checked calls are safe. -/
theorem licensed (laws : ∀ df ∈ c.rules, eqs df)
    (arithmetic : ∀ op ∈ ops, op.Family true c.guard c.env eqs c.levels c.safety)
    (valid : ResSound true c.guard c.env eqs c.levels c.safety rec)
    (next : ∀ b, ResSound true c.guard c.env eqs c.levels c.safety (tail b))
    {residual : Pattern} (steps : Relation.ReflTransGen (Rewrites definition) query residual)
    (found : A ∈ (eval (c.offered ops rec tail).model
      (stateValuation (c.offered ops rec tail).model) [term x,term y] residual).types) :
    c.judgment eqs x y A := by
  let m := c.methods ops rec (c.judgment eqs)
  obtain ⟨_,subset,implements⟩ := m.positive.scopedRun
    (includes (c.legal valid laws arithmetic)) shapes m.commutes steps
    (m.corresponds (c.reader_refines valid next)) (xs := [term x,term y]) (ys := [term x,term y])
    (.cons (refl _) (.cons (refl _) .nil))
  have result := subset.types (implements.types found)
  rw [calls] at result
  exact result

end Context

end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
