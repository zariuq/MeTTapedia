module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementSourceOwned

/-!
# A replacement at a chosen position of an extension

Evaluation factors at the selected row even when some part of the
extension raises a diagnostic. In a successful run the input is exactly
the result of evaluating the expression up to that position. The
surrounding declarations may have any number of further rows or blocks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport (checkTermLabelsCoherent)
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule)
open Mettapedia.OSLF.Binding (Term)
open Mettapedia.GSLT.Control.OperatorTemplates (term)
open SignatureInterpretation (ValueSort buildReplacementPlan)
open ReplacementInterpretations (Image)

structure Site where
  base : Option Expr
  earlier : List Block
  prior : List Edit
  row : Edit
  remaining : List Edit
  later : List Block

namespace Site

variable (site : Site)

def whole : Expr :=
  .extend site.base (site.earlier ++ .replacements (site.prior ++ site.row :: site.remaining) :: site.later)

def prefixExpr : Expr := .extend site.base (site.earlier ++ [.replacements site.prior])

def finish (inst : Nat) (v : Value) : Except Error Value := do
  let w ← site.remaining.foldlM elaborateReplacement v
  site.later.foldlM (applyBlock inst) w

private theorem split_blocks (inst : Nat) (start : Value) :
    (site.earlier ++ .replacements (site.prior ++ site.row :: site.remaining) :: site.later).foldlM
        (applyBlock inst) start =
      ((site.earlier ++ [Block.replacements site.prior]).foldlM (applyBlock inst) start >>= fun v =>
        elaborateReplacement v site.row >>= fun y => site.finish inst y) := by
  simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, applyBlock,
    finish, bind_assoc, bind_pure]

private def baseRun (s : Scope) (inst : Nat) : Option Expr → M Value
  | none => pure {entries := []}
  | some e => evalExpr s inst e

private theorem extension (s : Scope) (inst n : Nat) (base : Option Expr) (bs : List Block) :
    evalExpr s inst (.extend base bs) n =
      (baseRun s inst base n >>= fun p =>
        bs.foldlM (applyBlock inst) p.1 >>= fun v => pure (v,p.2)) := by
  cases base <;> rw [evalExpr] <;> rfl

/-- This is an equation of computations, including failed prefixes,
failed edits and failures later in the expression. -/
theorem split (s : Scope) (inst n : Nat) :
    evalExpr s inst site.whole n =
      (evalExpr s inst site.prefixExpr n >>= fun p =>
        elaborateReplacement p.1 site.row >>= fun v =>
          site.finish inst v >>= fun y => pure (y,p.2)) := by
  rw [whole,prefixExpr,extension,extension]
  simp only [split_blocks,bind_assoc,pure_bind]

variable {s : Scope} {inst n last : Nat} {output v : Value}

/-- The next row has a well-formed input even when it fails. -/
theorem input (ready : Prepared s.theories) (bound : ∀ p ∈ s.values, Built p.2)
    (prior : evalExpr s inst site.prefixExpr n = .ok (v,last)) :
    Built v ∧ checkTermLabelsCoherent v := by
  have h : Built v := expression s inst site.prefixExpr ready bound n (v,last) prior
  exact ⟨h,h.keys⟩

theorem occurred (ready : Prepared s.theories) (bound : ∀ p ∈ s.values, Built p.2)
    (run : evalExpr s inst site.whole n = .ok (output,last)) :
    ∃ v w, evalExpr s inst site.prefixExpr n = .ok (v,last) ∧
      elaborateReplacement v site.row = .ok w ∧ site.finish inst w = .ok output ∧
      Built v ∧ Built w := by
  rw [site.split] at run
  cases first : evalExpr s inst site.prefixExpr n with
  | error bad => rw [first] at run; contradiction
  | ok p =>
    obtain ⟨v,k⟩ := p
    rw [first] at run
    cases middle : elaborateReplacement v site.row with
    | error bad => simp [bind,Except.bind,middle] at run
    | ok w =>
      cases tail : site.finish inst w with
      | error bad => simp [bind,Except.bind,middle,tail] at run
      | ok y =>
        simp only [bind,Except.bind,middle,tail,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        have h := (site.input ready bound first).1
        exact ⟨v,w,rfl,middle,tail,h,.change h middle⟩

/-- For a closed authored expression over its compiled imports the row
and its interpretation are obtained from evaluation alone. -/
theorem readback {lib : List (String × ModuleData)} {m : ModuleData} {fuel : Nat}
    {policy : ApplicationPolicy} {env : List (Path × Closure)}
    (scope : theoriesOf lib fuel m policy = .ok env)
    (run : evalExpr ⟨env,[]⟩ inst site.whole n = .ok (output,last)) :
    ∃ (before after : Value) (old : GrammarRule) (plan : Image old site.row.rule)
      (layout : CoherentInterpretations.Replacement.Layout (termRules before.entries)
        (termRules after.entries) old site.row.rule),
      evalExpr ⟨env,[]⟩ inst site.prefixExpr n = .ok (before,last) ∧
      elaborateReplacement before site.row = .ok after ∧ site.finish inst after = .ok output ∧
      checkTermLabelsCoherent before ∧ old.label = site.row.old ∧
      buildReplacementPlan old site.row.rule = some plan ∧
      ∀ {vars : String → ValueSort} {Γ : List ValueSort} {s : ValueSort}
        (x : Term (Scoped (termRules before.entries) vars) Γ s),
        let I := layout.interpretation plan
        pattern (v := vars) (act I.typed x) = term plan.action (pattern x) ∧
          I.applyPattern (pattern x) = .ok (pattern (v := vars) (act I.typed x)) := by
  have ready := theories (policy := policy) lib fuel m _ scope
  obtain ⟨before,after,first,middle,tail,h,_⟩ :=
    site.occurred (s := ⟨env,[]⟩) ready (fun _ h => nomatch h) run
  obtain ⟨old,plan,layout,label,chosen,agree⟩ := h.readback middle
  exact ⟨before,after,old,plan,layout,first,middle,tail,h.keys,label,chosen,agree⟩

end Site

#print axioms Site.split
#print axioms Site.occurred
#print axioms Site.readback

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource
