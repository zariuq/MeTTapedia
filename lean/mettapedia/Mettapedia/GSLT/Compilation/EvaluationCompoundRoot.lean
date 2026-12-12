module

public import Mettapedia.GSLT.Compilation.EvaluationCompoundTransfer
public import Mettapedia.GSLT.Compilation.EvaluationScopedRootRule

/-! # Issuing a whole-root residual from one live object

The stored input has one occurrence. A scoped match computes a new
Result root in private, then one residual reads the original body and
replaces that same occurrence. The generic issuer checks the source shape.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RulePositions (anywhere)
open ScopedHeapTransfer (coded)
open RuleDomains.ClosedValues (ground)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (heads path nested template source expected joined near far output capture readHole writeHole name_support)

local instance : DecidableEq guestSignature.Srt := inferInstanceAs (DecidableEq Ty)
local instance : DecidableEq scopedSignature.Srt := inferInstanceAs (DecidableEq Ty)

protected def schema (args : PartTransfer.Spine scopedSignature nameContext nameContext) :
    EvaluationScopedRootRule.Rule bodyDeclaration () [] nameContext nameContext .proc :=
  ⟨source,path,writeHole.1,capture,args⟩
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (schema)

/-- Issue this guest's checked replacement using the generic contextual
rule. The returned ticket names the exact checked port and replacement. -/
def rootIssue? (s : Term scopedSignature [] .proc) (args : PartTransfer.Spine scopedSignature nameContext nameContext) :=
  EvaluationScopedRootRule.issue? heads (schema args) s

/-- The issuer constructs the actual result for every pair of supplied
name terms, even in a store whose only live label is the original Start.
Its returned clause is the one which may subsequently fire. -/
theorem one_root (a b : Term scopedSignature nameContext .name) :
    let args : PartTransfer.Spine scopedSignature nameContext nameContext := .cons a (.cons b .nil)
    let final : Term scopedSignature [] .proc := .op (.inl Head.result_) (.cons (nested (output a b)) .nil)
    let seed : Store Unit := ⟨{()},fun _ => coded heads source⟩
    ∃ q, rootIssue? source args = some q ∧ q.result = final ∧
      ∀ k : EquationStore Mettapedia.Algorithms.Compression.FramedTree.Tree, ground.Models (a := ()) (b := ()) () k →
        ∀ can : Write Unit → Bool, can (.put ((),[]) (coded heads final)) = true →
          Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere {clauses := {q.clause heads source}}) ground
            ⟨(),k,seed.live,seed.label⟩
            ⟨(),k ++ [(coded heads source,coded heads source),(coded heads (output near far),coded heads (output near far))],
              seed.live,Function.update seed.label () (coded heads final)⟩ can := by
  intro args final seed
  let body := output near far
  let ans := ContextualBinding.answer () body
  let q : EvaluationScopedRootRule.Ticket bodyDeclaration () [] nameContext .proc := ⟨readHole.1,body,final⟩
  have issued : EvaluationScopedRootRule.issue? heads (schema args) source = some q := by
    refine (EvaluationScopedRootRule.issue_iff heads (schema args)).mpr ⟨readHole.1,body,ans,rfl,rfl,rfl,?_,rfl,?_⟩
    · decide_cbv
    · change final = .op (.inl Head.result_) (.cons (nested (output (ContextualFamily.instantiate ans a)
        (ContextualFamily.instantiate ans b))) .nil)
      rw [ContextualBinding.instantiate_answer_of_absent () body a (by simp [name_support]),
        ContextualBinding.instantiate_answer_of_absent () body b (by simp [name_support])]
  exact ⟨q,issued,rfl,fun k valid can grant =>
    EvaluationScopedRootRule.publish heads (schema args) issued seed () (by simp [seed]) rfl k valid can grant⟩

/-- The original query generates the computed body. Applying this same
source declaration to the returned Result is refused. -/
theorem issues_compound :
    (rootIssue? source (.cons joined (.cons near .nil))).map (·.result) = some expected ∧
      (rootIssue? expected (.cons joined (.cons near .nil))).isNone := by
  constructor
  · obtain ⟨q,issued,answer,_⟩ := one_root joined near
    rw [issued]; exact congrArg some answer
  · let args : PartTransfer.Spine scopedSignature nameContext nameContext := .cons joined (.cons near .nil)
    cases h : rootIssue? expected args with
    | none => exact rfl
    | some q =>
      obtain ⟨_,_,_,left,_,shape,_,_,_⟩ := (EvaluationScopedRootRule.issue_iff heads (schema args)).mp h
      have atSource : PartTransfer.atAs? (schema args).left (schema args).site (nameContext,Ty.proc) =
          some (readHole.1,output near far) := rfl
      cases Option.some.inj (atSource.symm.trans left)
      have no := congrArg (fun (t : Term scopedSignature [] Ty.proc) =>
        match t with | .op (.inl Head.start) _ => true | _ => false) shape
      change true = false at no
      cases no

#print axioms one_root
#print axioms issues_compound
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer
