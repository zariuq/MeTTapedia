module

public import Mettapedia.OSLF.Syntax.ScopedPartTransfer
public import Mettapedia.OSLF.Syntax.BindingVariableSpineApplications
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualPatternBinding

/-! # A contextual rule captures at one addressed binder and uses at another
The matcher is the existing principal pattern-binding case. Capturing and
using a part are different operations: a capture spine is a list of distinct
variables; a use spine is instantiated by the answer and may contain
compound terms. The surrounding destination is not globally substituted. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUse
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.OSLF.Binding.PartTransfer (Spine atAs?)
open Mettapedia.OSLF.Binding.ScopedEncoding (fillContext)
variable {S : Signature} {V : Type} [DecidableEq S.Srt] [DecidableEq V] {d : V → MetaArity S}
abbrev Ext (S : Signature) {V : Type} (d : V → MetaArity S) := signature S d

def match? (x : V) {Γ : Ctx S} (cs : Spine (Ext S d) (d x).1 Γ)
    (value : Term (Ext S d) Γ (d x).2) : Option (Assignment d d) := do
  let sel ← recognizeVariableArguments cs
  ContextualPatternBinding.solve? x sel.rho sel.inverse value

theorem match_exact (x : V) {Γ : Ctx S} (cs : Spine (Ext S d) (d x).1 Γ)
    (v : Term (Ext S d) Γ (d x).2) (ans : Assignment d d) :
    match? x cs v = some ans ↔
      ∃ (sel : VariableArguments cs) (body : Term (Ext S d) (d x).1 (d x).2),
        recognizeVariableArguments cs = some sel ∧ rename sel.rho body = v ∧
        x ∉ support body ∧ ContextualBinding.answer x body = ans := by
  cases h : recognizeVariableArguments cs with
  | none => simp [match?,h]
  | some sel => simpa [match?,h] using ContextualPatternBinding.solve_success_iff (S := S) (declaration := d) x sel.rho sel.inverse v ans

theorem principal (x : V) {Γ : Ctx S} (cs : Spine (Ext S d) (d x).1 Γ)
    (v : Term (Ext S d) Γ (d x).2) {ans : Assignment d d} (ok : match? x cs v = some ans) :
    (ContextualFamilies.action d Γ (d x).2).Principal [(.op (.inr (.mk x)) cs,v)] ans := by
  obtain ⟨sel,b,recognized,eq,absent,rfl⟩ := (match_exact ..).mp ok
  rw [VariableSpines.application_eq_rename_generator x cs sel.rho sel.realizes,← eq]
  exact ContextualPatternBinding.principal_on_spine (S := S) (declaration := d) x sel.rho sel.inverse b absent

def run? (x : V) {Γ Θ A B : Ctx S} {i j : S.Srt}
    (source : Term (Ext S d) A i) (p : List Nat) (target : Term (Ext S d) B j) (q : List Nat)
    (cs : Spine (Ext S d) (d x).1 Γ) (us : Spine (Ext S d) (d x).1 Θ) :
    Option (Assignment d d × Term (Ext S d) B j) := do
  let (_,value) ← atAs? source p (Γ,(d x).2)
  let (ctx,_) ← atAs? target q (Θ,(d x).2)
  let answer ← match? x cs value
  return (answer,fillContext ctx (instantiate answer (.op (.inr (.mk x)) us)))

/-- The returned assignment is principal for the stated source equation.
The value put at the destination is independently described by simultaneous
substitution in the recovered body, not by erasing the binder stack. -/
theorem run_exact (x : V) {Γ Θ A B : Ctx S} {i j : S.Srt}
    (source : Term (Ext S d) A i) (p : List Nat) (target : Term (Ext S d) B j) (q : List Nat)
    (cs : Spine (Ext S d) (d x).1 Γ) (us : Spine (Ext S d) (d x).1 Θ)
    (ans : Assignment d d) (out : Term (Ext S d) B j) :
    run? x source p target q cs us = some (ans,out) ↔
      ∃ r v w old sel body, atAs? source p (Γ,(d x).2) = some (r,v) ∧
        atAs? target q (Θ,(d x).2) = some (w,old) ∧ recognizeVariableArguments cs = some sel ∧
        rename sel.rho body = v ∧ x ∉ support body ∧ ContextualBinding.answer x body = ans ∧
        out = fillContext w (bind (argsToSub (instantiateArgs ans us)) body) := by
  unfold run?
  cases h : atAs? source p (Γ,(d x).2) with
  | none => simp
  | some z =>
    rcases z with ⟨r,v⟩
    cases t : atAs? target q (Θ,(d x).2) with
    | none => simp
    | some z =>
      rcases z with ⟨w,old⟩
      simp only [Option.bind_eq_bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq]
      constructor
      · intro hit
        cases found : match? x cs v with
        | none => simp [found] at hit
        | some a =>
          simp [found] at hit
          obtain ⟨rfl,rfl⟩ := hit
          obtain ⟨sel,body,rec_,recover,absent,rfl⟩ := (match_exact ..).mp found
          exact ⟨r,v,w,old,sel,body,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rec_,recover,absent,rfl,
            by simp [instantiate,ContextualBinding.answer_same]⟩
      · rintro ⟨_,_,_,_,sel,body,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rec_,recover,absent,rfl,rfl⟩
        rw [(match_exact ..).mpr ⟨sel,body,rec_,recover,absent,rfl⟩]
        simp [instantiate,ContextualBinding.answer_same]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUse
