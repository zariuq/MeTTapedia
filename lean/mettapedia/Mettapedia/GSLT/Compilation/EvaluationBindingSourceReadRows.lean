module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadRepresentation
public import Mettapedia.GSLT.Compilation.EvaluationApplications
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory
import all Mettapedia.GSLT.Compilation.EvaluationReaderInventory

/-! # Individual operational rows across sort and binding installation

A successful public read preserves the erased matched side of every row.
A represented row with an explicit canonical declaration, or a binder-free
row, retains every operational field. Other rows may use the named reader.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.ModuleSource
open Administration (operationalRow)
open private canonical_context from Mettapedia.GSLT.Compilation.EvaluationReaderInventory

open SourceInventory
open Control.AuthoredEvaluation (Spec)
open CoreReduction
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)

theorem quiet_rows {l : LanguageDef.Source} {s : Spec} (quiet : ∀ r ∈ l.rewrites, r.premises = []) :
    ∀ q ∈ rows l s false, q.premises = [] := by
  intro q mem
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at mem
  rcases mem with (control | halt) | wrap
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp control
    exact (ordinary_controls _ _ _ _ ins).2.1
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt; rfl
  · obtain ⟨⟨r,i⟩,at_,ins⟩ := List.mem_flatMap.mp wrap
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp ins
    exact quiet r (List.fst_mem_of_mem_zipIdx at_)

theorem resolved_rows {l repr sig : LanguageDef.Source} {s : Spec}
    (scopes : ResolvedSource l) (quiet : ∀ r ∈ l.rewrites, r.premises = [])
    (empty : repr.equations = [])
    (rowsAt : repr.rewrites = (rows l s false).map (representRow sig)) :
    ContextualApplications.language repr = .ok repr := by
  apply ContextualApplications.quiet empty
  · intro r mem
    rw [rowsAt] at mem
    obtain ⟨q,ins,rfl⟩ := List.mem_map.mp mem
    simp [representRow,CollectionLiteralKinds.rekindRule,explicitSubstRule,bindNamesRule,
      etaLongRule,quiet_rows quiet q ins]
  · intro r mem
    rw [rowsAt] at mem
    obtain ⟨q,ins,rfl⟩ := List.mem_map.mp mem
    exact (scopes.instructions s q ins).represented (quiet_rows quiet q ins) sig

structure ReadRow (before after_ : RewriteRule) : Prop where
  left : after_.left = before.left.eraseBinderMetadata
  specified : CheckedBindingRead.alreadySpecified before = true → operationalRow after_ = operationalRow before

private theorem after_rows {language out : LanguageDef.Source} {sigs : List LogicRelationDecl}
    (read : CheckedViews.inferOutput language = some (out,sigs)) :
    List.Forall₂ ReadRow language.rewrites out.eraseBinderMetadata.rewrites := by
  unfold CheckedViews.inferOutput at read
  cases h : inferSorts language with
  | error bad => rw [h] at read; contradiction
  | ok pair =>
    cases a : CheckedBindingRead.install pair.2.1.relationDeclarations pair.1 with
    | error bad => simp [h,a,Except.toOption] at read
    | ok target =>
      rw [h] at read
      change (CheckedBindingRead.install _ pair.1).toOption.map _ = some _ at read
      rw [a] at read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
      obtain ⟨ss,eqs,_,eqRows,ruleRows,_⟩ := inferSorts_spec h
      have unchanged := congrArg LanguageDef.Source.rewrites (inferEquationSorts_spec eqRows).1
      have sorted := (inferRuleSorts_spec ruleRows).2
      change eqs.rewrites = language.rewrites at unchanged
      rw [unchanged] at sorted
      have installed := (CheckedBindingRead.install_sound a).rewrites
      suffices lift : ∀ {xs ys zs : List RewriteRule},
          List.Forall₂ (fun r t => ∃ c : List (String × TypeExpr), t = {r with typeContext := c}) xs ys →
          List.Forall₂ (fun r t => ∃ d, CheckedBindingRead.Reads .rewrite pair.2.1.relationDeclarations (CoreReduction.canonicalGrammar pair.1) r d ∧
            t = {r with bindings := d}) ys zs → List.Forall₂ ReadRow xs (zs.map RewriteRule.eraseBinderMetadata) from
        lift (sorted.imp (fun _ _ ⟨ctx,_,eq⟩ => ⟨ctx,eq⟩)) installed
      intro xs ys zs s b
      induction s generalizing zs with
      | nil => cases b; exact .nil
      | cons head _ ih =>
        cases b with
        | cons bind tail =>
          obtain ⟨ctx,rfl⟩ := head
          obtain ⟨d,seen,rfl⟩ := bind
          refine .cons ⟨rfl,?_⟩ (ih tail)
          intro fixed
          have typed := canonical_context (ctx := ctx) fixed
          cases seen with
          | canonical =>
            have erase := CheckedBindingRead.erase_eq_of_specified typed
            have eq := congrArg operationalRow erase
            exact eq
          | named _ no _ _ _ _ => exact (no typed).elim

/-- This transfer does not require the other entries of the module to use
the same binding reader. It keeps their list positions and multiplicity. -/
theorem reader_rows {lib : ModuleProgram.Library} {src : Module} {policy : ApplicationPolicy}
    {l : LanguageDef.Source} {e : ModuleProgram.Entry}
    (stage : withEntry lib src CheckedViews.rows policy = .ok l)
    (resolved : ContextualApplications.language l = .ok l) (read : ModuleProgram.read lib src policy = .ok e) :
    List.Forall₂ ReadRow l.rewrites e.language.eraseBinderMetadata.rewrites := by
  have views : CheckedViews.views lib src policy = some (e.language,e.signatures) := by
    unfold CheckedViews.views
    rw [←ModuleProgram.read_total lib src policy,read]
    rfl
  rw [CheckedViews.stages lib src policy,stage,Except.toOption,Option.bind_some,CheckedViews.ordinary resolved] at views
  exact after_rows views

theorem specified_contraction (n : Layout) (r : RewriteRule) (idx : Nat) (sort : String)
    (source : CheckedBindingRead.alreadySpecified r = true) :
    CheckedBindingRead.alreadySpecified (contractionRule n r idx sort (n.wrapperName r)) = true := by
  let k := n.wrapperName r
  let w := contractionRule n r idx sort k
  have erase := CheckedBindingRead.erase_eq_of_specified source
  have L := congrArg RewriteRule.left erase
  have R := congrArg RewriteRule.right erase
  have Q := congrArg RewriteRule.premises erase
  change r.left.eraseBinderMetadata = r.left at L
  change r.right.eraseBinderMetadata = r.right at R
  change r.premises.map Premise.eraseBinderMetadata = r.premises at Q
  have fixed : w.eraseBinderMetadata = w := by
    change {w with
      premises := r.premises.map Premise.eraseBinderMetadata
      left := .apply (n.reduce sort) [r.left.eraseBinderMetadata,.fvar k]
      right := .apply (n.eval sort) [r.right.eraseBinderMetadata,.fvar k]} = w
    rw [L,R,Q]; rfl
  obtain ⟨_,side⟩ := Bool.and_eq_true_iff.mp source
  change CheckedBindingRead.alreadySpecified w = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true fixed,?_⟩
  change ((r.bindings.map (completedBindings k)).isSome ||
    (Match.binderFree (.apply (n.reduce sort) [r.left,.fvar k]) &&
     Match.binderFree (.apply (n.eval sort) [r.right,.fvar k]) && _)) = true
  simpa only [Option.isSome_map,Match.binderFree,Match.binderFreeList,Bool.and_true,show w.premises = r.premises from rfl] using side

#print axioms reader_rows
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
