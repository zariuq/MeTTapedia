module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Checked
public import Mettapedia.Languages.Lean.Spec.ApplicationSpine
public import Mettapedia.Languages.Lean.Spec.ComparisonReuse
public import Mettapedia.Languages.Lean.Spec.FieldParameters
public import Mettapedia.Languages.Lean.Spec.LocalInstantiation

/-! # Typed arguments supplied by separate comparisons

A cited answer keeps its two expressions, type and context. There is
no empty chain establishing reflexivity. Prefix extension at the far
end of the context and insertion below binders have different actions. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open ProofLanguage


namespace Context
open Lean4Lean (VLevel)

variable (c : Context)

inductive Evidence : Comparison where
  | answer {budget depth s t A} : c.accepts budget depth s t A → Evidence s t A
  | reverse {s t A} : Evidence s t A → Evidence t s A
  | join {s r t A} : Evidence s r A → Evidence r t A → Evidence s t A
  | change {s t A B u} : Evidence A B (.sort u) → Evidence s t A → Evidence s t B

variable {c} {x y f g A B T : Expr} {xs ys : List Expr}
  {eqs : Mettapedia.Languages.Lean.Spec.Equation → Prop}

section
variable (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
include closed enabled

theorem Evidence.sound (e : c.Evidence x y A) : c.judgment eqs x y A := by
  induction e with
  | answer answer => exact c.accepts_sound closed enabled answer
  | reverse _ ih => exact .symm ih
  | join _ _ ih jh => exact .trans ih jh
  | change _ _ ih jh => exact .defeqDF ih jh

theorem Evidence.insert {n k : Nat} {Δ : List LocalDecl}
    (e : c.Evidence x y A) (pos : LiftCtx n k c.locals Δ) :
    TypedDefEq true c.guard c.env eqs c.levels c.safety Δ
      (x.liftN n k) (y.liftN n k) (A.liftN n k) :=
  TypedDefEq.weakN closed (e.sound closed enabled) pos

theorem Evidence.outer (e : c.Evidence x y A) (extra : List LocalDecl) :
    TypedDefEq true c.guard c.env eqs c.levels c.safety (c.locals ++ extra) x y A :=
  TypedDefEq.append (e.sound closed enabled) extra

theorem Evidence.prefix {Δ : List LocalDecl} (e : c.Evidence x y A) (initial : c.locals <+: Δ) :
    TypedDefEq true c.guard c.env eqs c.levels c.safety Δ x y A :=
  (e.sound closed enabled).along_prefix initial

theorem assemble (fn : c.Evidence f g A)
    (args : ApplicationSpine c.Evidence A xs ys T) :
    c.judgment eqs (f.appN xs) (g.appN ys) T :=
  (args.map (fun p => p.sound closed enabled)).apply (fn.sound closed enabled)

/-- The residual starts at the actual type of the prefix. This includes
conversions of the intermediate function type, even at a cut of length zero. -/
theorem pause (fn : c.Evidence f g A)
    (args : ApplicationSpine c.Evidence A xs ys T) (n : Nat) :
    ∃ B, c.judgment eqs (f.appN (xs.take n)) (g.appN (ys.take n)) B ∧
      ApplicationSpine c.Evidence B (xs.drop n) (ys.drop n) T := by
  obtain ⟨mid,first,rest⟩ := (ApplicationSpine.split n).mp args
  exact ⟨mid,assemble closed enabled fn first,rest⟩

theorem resume (first : c.judgment eqs f g B)
    (rest : ApplicationSpine c.Evidence B xs ys T) :
    c.judgment eqs (f.appN xs) (g.appN ys) T :=
  (rest.map (fun p => p.sound closed enabled)).apply first

end

/-- Only settled calls transfer to a larger budget. Arithmetic admission
has its own budget and remains fixed during this transfer. -/
theorem reuse {budget small large : Nat} {q : Task} {r : Res Expr}
    (before : c.reader budget small q = r) (settled : r ≠ .out) (more : small ≤ large) :
    c.reader budget large q = r :=
  Check.reuse before settled more

theorem agree {budget i j : Nat} {q : Task} {r t : Res Expr}
    (first : c.reader budget i q = r) (last : c.reader budget j q = t)
    (hr : r ≠ .out) (ht : t ≠ .out) : r = t :=
  Check.unique_result first last hr ht

end Context

end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
