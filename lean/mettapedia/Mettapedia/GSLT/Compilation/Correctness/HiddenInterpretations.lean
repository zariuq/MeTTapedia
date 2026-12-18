module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualDiagram

/-!
# Judgment action need not determine the action on syntax

The judgments retain their two distinct heads. Every judgment template
replaces its argument by the constant e. Two interpretations that differ
on an operator are then indistinguishable as maps of inference systems.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation.Hidden

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding (DerivedSigMor Term withMetas)
open TheoryMaps.Controls.Collapse

abbrev A := ofTheory TheoryMaps.Controls.Collapse.source closed
abbrev B := ofTheory image (collapse.frame closed)

def separate : DerivedSigMor src tgt where
  sortMap s := s
  template op := match op with
    | .c => .op (.inl TargetOp.e) .nil
    | .d => .op (.inl TargetOp.f) .nil

def constantPort (objects : DerivedSigMor src tgt) :
    TheoryMaps.JudgmentMap (S := src) (T := tgt) judgeArity judgeArity where
  morphism := objects
  head := id
  arguments _ := .cons (.op (.inl TargetOp.e) .nil) .nil

def interpretation (objects : DerivedSigMor src tgt) : A ⟶ B where
  forms := constantPort objects
  proof i := by
    cases i with
    | okC =>
      exact IndCompilation.primitive image Site.okC ((constantPort objects).frame closed)
        (fun i => Empty.elim i) _ (by intro _ h; contradiction)
    | anyX =>
      exact IndCompilation.primitive image Site.anyX ((constantPort objects).frame single)
        (fun _ => .op (.inl TargetOp.e) .nil) _ (by intro _ h; contradiction)
  assign i := Empty.elim i

theorem different :
    interpretation collapseSig ≠ interpretation separate := by
  intro eq
  have wrong := congrArg (fun f : A ⟶ B =>
    (⟨f.objectMap.sortMap (),f.objectMap.template SourceOp.d⟩ :
      Σ s, Term (withMetas tgt []) [] s)) eq
  cases wrong

theorem same_judgments (j : A.Fact) :
    (interpretation collapseSig).judgment j = (interpretation separate).judgment j := by
  obtain ⟨i,Γ,x⟩ := j
  cases i <;> rfl

theorem loses_information :
    interpretation collapseSig ≠ interpretation separate ∧
    program.map (interpretation collapseSig) = program.map (interpretation separate) := by
  refine ⟨different,InferenceTheory.Translation.ext ?_⟩
  funext x
  exact Prod.ext (same_judgments x.1) rfl

#print axioms loses_information

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation.Hidden
