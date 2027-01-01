module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceCapture
public import Mettapedia.GSLT.Compilation.EvaluationSelectedReading
public import Mettapedia.GSLT.Compilation.EvaluationSourceContractions

/-! # Complete raw contraction tables for directional source rows

Every competitor at the requested constructor comes from the ordered source
inventory. A declared non-capture row can coexist with ordinary capture
rows at the same constructor, and with arbitrary rows at other heads.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Administration (ControlShape possibleHead rawRows operationalRow)

/-- Recognize the source rows covered by the two contraction laws. -/
def contractionClass (r : RewriteRule) : Bool :=
  r.premises.isEmpty && Uniform.DirectLeftMatching.admits r &&
    r.bindings.all (fun d => ReferenceStep.readsByCapture r || RuleBinding.admittedFor r d)

private theorem contraction_law (n : Layout) (sort : String) (r : RewriteRule) (i : Nat)
    (qualifies : contractionClass r = true) :
    r.premises = [] ∧ ∀ s k out,
      Administration.Fires (contractionRule n r i sort (n.wrapperName r)) (.apply (n.reduce sort) [s,k]) out ↔
        ∃ t, Administration.Fires r s t ∧ out = .apply (n.eval sort) [t,k] := by
  obtain ⟨⟨empty,direct⟩,rest⟩ := (by simpa only [contractionClass,Bool.and_eq_true,List.isEmpty_iff] using qualifies :
    (r.premises = [] ∧ _) ∧ _)
  let w := contractionRule n r i sort (n.wrapperName r)
  have byCapture (read : ReferenceStep.readsByCapture r = true) (lhs : Uniform.DirectLeftMatching.admits w = true)
      (rhs : ReferenceStep.readsByCapture w = true) : ScopedContraction.reads n r i sort = true := by
    change (r.premises.isEmpty && (Uniform.StepPremises.captureCompatible r && ReferenceStep.readsByCapture r) &&
      (Uniform.StepPremises.captureCompatible w && ReferenceStep.readsByCapture w)) = true
    simp [Uniform.StepPremises.captureCompatible,empty,direct,read,lhs,rhs]
  refine ⟨empty,?_⟩
  cases given : r.bindings with
  | none => exact undeclared_fires_iff n r i sort given empty direct
  | some d =>
    cases reading : ReferenceStep.readsByCapture r with
    | true => exact ScopedContraction.fires_iff n r i sort (byCapture reading
        (wrapped_direct n r d i sort given direct) (wrapped_capture n r i sort given empty reading))
    | false =>
      have admitted : RuleBinding.admittedFor r d = true := by simpa [given,reading] using rest
      exact directional_fires_iff n r d i sort given admitted empty direct reading

/-- From constructor-headed guest rules, located roots, valid strict operands,
and qualification of each rule at this head, the generated raw table
reflects and preserves the entire guest step. There is no assumption about
the generated competitors and no uniqueness requirement on source rules. -/
theorem raw_contractions_iff {l : LanguageDef.Source} {s : Control.AuthoredEvaluation.Spec}
    (base : BaseSlotsFor l s) (located : LocatedRootsFor l)
    (heads : ∀ r ∈ l.rewrites, ∃ h args, r.left = .apply h args)
    {g : GrammarRule} (inLang : g ∈ l.terms)
    (source : ∀ r ∈ l.rewrites, possibleHead g.label r.left = true → contractionClass r = true)
    (aligned : Administration.Selected.check (layout l) l g.category g.label) :
    let n := layout l
    ∃ c, emitFor l s false = .ok c ∧ ∀ (src dst : Engine.RelationEnv) (xs : List Pattern) (k out : Pattern),
      ReferenceStep.Step dst {l with «rewrites» := rawRows c} (.apply (n.reduce g.category) [.apply g.label xs,k]) out ↔
        ∃ t, ReferenceStep.Step src l (.apply g.label xs) t ∧ out = .apply (n.eval g.category) [t,k] := by
  obtain ⟨c,em⟩ := (emitFor_coverage l s false).mpr ⟨base,located⟩
  let n := layout l
  let rows := l.rewrites.zipIdx.filter (fun ri => possibleHead g.label ri.1.left)
  let wrap := fun ri : RewriteRule × Nat => contractionRule n ri.1 ri.2 g.category (n.wrapperName ri.1)
  have checked : Administration.checkedTable n l {l with «rewrites» := rawRows c} g.category g.label
      (fun r _ => contractionClass r) = true := by
    change (rows.all (fun e => contractionClass e.1) &&
      ((rawRows c).filter (fun r => (ControlShape.first (n.reduce g.category) g.label).admits r.left)).map operationalRow ==
        rows.map (fun p => operationalRow (wrap p))) = true
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact List.all_eq_true.mpr (fun ri hit => source ri.1
        (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hit).1) (List.mem_filter.mp hit).2)
    · have selected := SourceInventory.contraction_candidates em heads inLang
      dsimp only at selected
      rw [selected]
      simp [rows,wrap,n,List.map_map,Function.comp_def]
  exact ⟨c,em,fun src dst xs k out => Administration.Selected.contracts checked
    (contraction_law n g.category) aligned dst src xs k out (by simp) (by simp)⟩

#print axioms raw_contractions_iff
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
