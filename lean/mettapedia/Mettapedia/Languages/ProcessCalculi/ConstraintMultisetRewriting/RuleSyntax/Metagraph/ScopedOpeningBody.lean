module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferPermissions

/-! # The private formal of one contextual transfer
Recover a body over its declared parameters, independently of any name for
the formal. Compare this with the existing named matcher and with the use
of its actual assignment. Other, unresolved metavariables are not erased. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open PartTransfer (Spine)
variable {S : Signature} {V : Type} {d : V → MetaArity S}
abbrev Ext (S : Signature) {V : Type} (d : V → MetaArity S) := ScopedRuleUse.Ext S d
abbrev Body (d : V → MetaArity S) (a : MetaArity S) := Term (Ext S d) a.1 a.2
variable [DecidableEq S.Srt] [DecidableEq V]
local instance : DecidableEq (Ext S d).Srt := inferInstanceAs (DecidableEq S.Srt)

def recover {Δ Γ : Ctx S} {s : S.Srt} (cs : Spine (Ext S d) Δ Γ) (v : Term (Ext S d) Γ s) :=
  (recognizeVariableArguments cs).bind fun sel => strengthenT sel.inverse v

omit [DecidableEq V] in
theorem recovered_support {Δ Γ : Ctx S} {s : S.Srt} (cs : Spine (Ext S d) Δ Γ)
    {v : Term (Ext S d) Γ s} {body} (ok : recover cs v = some body) :
    support body = support v := by
  obtain ⟨sel,_,back⟩ := Option.bind_eq_some_iff.mp ok
  rw [← rename_strengthenT sel.inverse v body back, support_rename]

theorem named_capture {Γ : Ctx S} (x : V) (cs : Spine (Ext S d) (d x).1 Γ)
    (v : Term (Ext S d) Γ (d x).2) (fresh : x ∉ support v) :
    ScopedRuleUse.match? x cs v = (recover cs v).map (ContextualBinding.answer x) := by
  unfold ScopedRuleUse.match? recover
  cases h : recognizeVariableArguments cs with
  | none => rfl
  | some sel =>
    simp only [Option.bind_eq_bind,Option.bind_some,ContextualPatternBinding.solve?]
    cases t : strengthenT sel.inverse v with
    | none => rfl
    | some body =>
      have free : x ∉ support body := by
        rwa [← support_rename (S:=S) (source:=d) sel.rho body,rename_strengthenT sel.inverse v body t]
      simp [ContextualBinding.solve?,free]

omit [DecidableEq S.Srt] in
theorem named_use {Θ : Ctx S} (x : V) (body : Body d (d x)) (us : Spine (Ext S d) (d x).1 Θ)
    (free : x ∉ supportArgs us) :
    instantiate (ContextualBinding.answer x body) (.op (.inr (.mk x)) us) =
      bind (argsToSub us) body := by
  have sp := instantiateArgs_congr (ContextualBinding.answer x body) (generator d) us (by
    intro k hit
    exact ContextualBinding.answer_other x k (fun eq => free (eq ▸ hit)) body)
  rw [instantiateArgs_identity] at sp
  simp only [instantiate,sp,ContextualBinding.answer_same]

/-- Not just equality when either matcher happens to succeed: invalid
capture spines, scope escape and failed location are still refusals. -/
theorem named_edit {A B Γ Θ : Ctx S} {i j : S.Srt} (x : V)
    (src : Term (Ext S d) A i) (dst : Term (Ext S d) B j) (p q : List Nat)
    (cs : Spine (Ext S d) (d x).1 Γ) (us : Spine (Ext S d) (d x).1 Θ)
    (clean : ∀ f v, PartTransfer.atAs? src p (Γ,(d x).2) = some (f,v) → x ∉ support v)
    (free : x ∉ supportArgs us) :
    (ScopedRuleUse.run? x src p dst q cs us).map Prod.snd =
      PartTransfer.editBetween? src p dst q (d x).2 cs us := by
  unfold ScopedRuleUse.run? PartTransfer.editBetween?
  cases h : PartTransfer.atAs? src p (Γ,(d x).2) with
  | none => rfl
  | some found =>
    obtain ⟨f,v⟩ := found
    cases t : PartTransfer.atAs? dst q (Θ,(d x).2) with
    | none => rfl
    | some pair =>
      obtain ⟨w,old⟩ := pair
      simp only [Option.bind_eq_bind,Option.bind_some,named_capture x cs v (clean f v h),
        PartTransfer.place?,PartTransfer.move?,recover]
      cases a : recognizeVariableArguments cs with
      | none => rfl
      | some sel =>
        simp only [Option.bind_some]
        cases b : strengthenT sel.inverse v with
        | none => rfl
        | some body =>
          simp [named_use x body us free]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening
