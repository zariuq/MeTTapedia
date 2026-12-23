module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Reference

/-! # Discharging the primitive-operation contracts

The equation table below contains only equations of the selected
environment. Arithmetic is obtained from the checker's admission pass.
The one-step theorem describes a selection even for readers that fail
to find all answers. No negative conclusion follows from an empty set. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open ProofLanguage


open Value
open Mettapedia.Languages.Lean.Spec.NatLitArith (NatOp)

namespace Context
variable (c : Context)

def arithmetic (budget : Nat) :=
  arithAdmit true c.guard c.env c.rules c.levels c.safety budget

def reader (budget depth : Nat) : Reader :=
  Check.run true c.guard c.env c.rules (c.arithmetic budget) c.levels c.safety depth

def remaining (budget depth : Nat) : Next :=
  runChainAt true c.guard c.env c.rules (c.arithmetic budget) c.levels c.safety
    (c.reader budget depth) (chainBudget depth)

def layer (budget depth : Nat) :=
  c.offered (c.arithmetic budget) (c.reader budget depth) (c.remaining budget depth)

variable {budget depth : Nat} {s t A : Expr}
  {eqs : Mettapedia.Languages.Lean.Spec.Equation → Prop}

/-- At positive depth every success of the reference algorithm is a
choice of the actual first clause, with its recursive calls discharged
by the smaller searches. -/
theorem realizes
    (h : synth true c.guard c.env c.rules (c.arithmetic budget) c.levels c.safety
      (depth + 1) c.locals s t = some A) :
    A ∈ (eval (c.layer budget depth).model (stateValuation (c.layer budget depth).model)
      [term s,term t] program).types :=
  c.selected_program (ir := true) (rec := c.reader budget depth)
    (tail := c.remaining budget depth) (Res.toOption_eq_some h)

theorem reader_sound (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df) :
    ResSound true c.guard c.env eqs c.levels c.safety (c.reader budget depth) :=
  Check.run_sound enabled (arithAdmit_sound closed enabled) _

/-- An arbitrary sequence of scoped rewrites may expose a different
successful alternative than the one the reference scheduler takes. -/
theorem every_run (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    {p : Pattern} (steps : Relation.ReflTransGen (Rewrites definition) query p)
    (found : A ∈ (eval (c.layer budget depth).model (stateValuation (c.layer budget depth).model)
      [term s,term t] p).types) :
    TypedDefEq true c.guard c.env eqs c.levels c.safety c.locals s t A := by
  have ops : ∀ op ∈ c.arithmetic budget, op.Family true c.guard c.env eqs c.levels c.safety :=
    arithAdmit_sound closed enabled
  have premise := c.reader_sound (budget := budget) (depth := depth) closed enabled
  exact c.licensed enabled ops premise (runChainAt_sound enabled ops premise (chainBudget depth))
    steps found

/-- The selected answer is sound by the comparison definition. -/
theorem selected_sound (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    (h : synth true c.guard c.env c.rules (c.arithmetic budget) c.levels c.safety
      depth c.locals s t = some A) :
    TypedDefEq true c.guard c.env eqs c.levels c.safety c.locals s t A := by
  cases depth with
  | zero => cases h
  | succ n => exact c.every_run closed enabled (.single starts) (c.realizes h)

/-- The second clause checks a requested type, with both operations
using the same budget as in the specification's checkRes. -/
def requested : Pattern := .apply "atType" [.bvar 0,.bvar 1,.bvar 2]
def checking : Pattern := answerTerm second operands

theorem check_starts : Rewrites definition requested checking :=
  instantiate (c := second) (List.getElem_mem (by decide)) operands

def checkingMethods (budget depth : Nat) : Methods :=
  c.methods (c.arithmetic budget) (c.reader budget depth)
    (fun s t A => c.reader budget depth (.synth c.locals s t) = .ok A)

def accepts (budget depth : Nat) (s t A : Expr) :=
  let m := (c.checkingMethods budget depth).model
  A ∈ (eval m (stateValuation m) [term s,term t,term A] checking).types

theorem accepts_iff (budget depth : Nat) (s t A : Expr) :
    c.accepts budget depth s t A ↔
      Check.check true c.guard c.env c.rules (c.arithmetic budget) c.levels c.safety
        depth c.locals s t A = true := by
  change (some A = some A ∧ ∃ B, (∃ x y, some s = some x ∧ some t = some y ∧
    c.reader budget depth (.synth c.locals x y) = .ok B) ∧
    conv (c.reader budget depth) c.locals B A = .ok ()) ↔ _
  simp only [Option.some.injEq, true_and, eq_comm (a := s), eq_comm (a := t)]
  unfold Check.check checkRes
  change _ ↔ ((c.reader budget depth (.synth c.locals s t)).bind fun B =>
    conv (c.reader budget depth) c.locals B A).isOk = true
  cases h : c.reader budget depth (.synth c.locals s t) with
  | out | no => simp [Res.bind, Res.isOk,h]
  | ok B =>
    cases hc : conv (c.reader budget depth) c.locals B A <;>
      simp [Res.bind,Res.isOk,h,hc]

/-- The requested-type question also admits arbitrarily many steps
under binders, including intermediate explicit substitutions. -/
theorem every_check (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    {p : Pattern} {T : Expr} (steps : Relation.ReflTransGen (Rewrites definition) requested p)
    (found : T ∈ (eval (c.checkingMethods budget depth).model
      (stateValuation (c.checkingMethods budget depth).model) [term s,term t,term A] p).types) :
    T = A ∧ c.judgment eqs s t A := by
  let m := c.methods (c.arithmetic budget) (c.reader budget depth) (c.judgment eqs)
  have read := c.reader_sound (budget := budget) (depth := depth) closed enabled
  have valid : Laws m := c.legal read enabled (arithAdmit_sound closed enabled)
  have lower : m.Refines (c.checkingMethods budget depth) :=
    ⟨fun _ _ _ ok => read _ _ ok,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let input := [term s,term t,term A]
  obtain ⟨_,subset,implements⟩ := m.positive.scopedRun (includes valid) shapes m.commutes steps
    (m.corresponds lower) (xs := input) (ys := input)
    (.cons (refl _) (.cons (refl _) (.cons (refl _) .nil)))
  have answer := subset.types (implements.types found)
  change some A = some T ∧ ∃ B, (∃ x y, some s = some x ∧ some t = some y ∧
    m.ask x y B) ∧ m.change B T at answer
  obtain ⟨e,B,⟨x,y,l,r,typed⟩,cast⟩ := answer
  obtain rfl := Option.some.inj e
  obtain rfl := Option.some.inj l
  obtain rfl := Option.some.inj r
  exact ⟨rfl,valid.change cast typed⟩

theorem accepts_sound (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    (h : c.accepts budget depth s t A) : c.judgment eqs s t A := by
  have found := (c.accepts_iff _ _ _ _ _).mp h
  obtain ⟨_,h⟩ := Res.isOk_eq_true found
  obtain ⟨B,hB,hc⟩ := Res.bind_eq_ok h
  have typed := c.selected_sound (depth := depth) (budget := budget) (s := s) (t := t) (A := B)
    closed enabled (by unfold synth chk; rw [hB]; rfl)
  exact conv_sound (c.reader_sound closed enabled) hc _ _ typed

end Context

end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
