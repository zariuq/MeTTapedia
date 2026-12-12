module

public import Mettapedia.GSLT.Compilation.EvaluationCompoundUse
public import Mettapedia.OSLF.Syntax.BindingPatternRendering
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring

/-! # A sorted metagraph transfer for a constructed name in a declared use

The expression placed beneath the nameContext Name binders is computed by the
scoped matcher. Readback compares its entire Result term with the independent
GSLT reference step. The physical transfer reads the original Start and
writes into a separately supplied Result template.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph RuleDomains Publication
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundUse (language result namePair)

inductive Ty where | name | proc deriving DecidableEq
inductive Head : Ty → Type where
  | start : Head .proc
  | result_ : Head .proc
  | nu : Head .proc
  | out : Head .proc
  | join : Head .name

abbrev guestSignature : Signature where
  Srt := Ty
  Op := Head
  arity := fun {_} h => match h with
    | .start | .result_ => [([],.proc)]
    | .nu => [([.name],.proc)]
    | .out | .join => [([],.name),([],.name)]

abbrev nameContext : Ctx guestSignature := [.name,.name]
def bodyDeclaration (_ : Unit) : MetaArity guestSignature := (nameContext,.proc)
abbrev scopedSignature := ScopedRuleUse.Ext guestSignature bodyDeclaration
local instance : DecidableEq guestSignature.Srt := inferInstanceAs (DecidableEq Ty)
local instance : DecidableEq scopedSignature.Srt := inferInstanceAs (DecidableEq Ty)

protected def names : {s : scopedSignature.Srt} → scopedSignature.Op s → String
  | _,.inl Head.start => "Start"
  | _,.inl Head.result_ => "Result"
  | _,.inl Head.nu => "Nu"
  | _,.inl Head.out => "Out"
  | _,.inl Head.join => "Join"
  | _,.inr (.mk ()) => "body"
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (names)

protected def rendering : PatternRendering.Rendering scopedSignature where
  operation := fun h args => .apply (names h) args
  shift := fun _ _ _ _ => rfl
  bind := fun _ _ _ => rfl
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (rendering)

protected def nested {Γ : Ctx guestSignature} (x : Term scopedSignature (.name :: .name :: Γ) .proc) : Term scopedSignature Γ .proc :=
  .op (.inl Head.nu) (.cons (.op (.inl Head.nu) (.cons x .nil)) .nil)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (nested)
protected def output (a b : Term scopedSignature nameContext .name) : Term scopedSignature nameContext .proc := .op (.inl Head.out) (.cons a (.cons b .nil))
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (output)
protected def near : Term scopedSignature nameContext .name := .var .zero
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (near)
protected def far : Term scopedSignature nameContext .name := .var (.succ .zero)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (far)
protected def joined : Term scopedSignature nameContext .name := .op (.inl Head.join) (.cons near (.cons far .nil))
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (joined)
protected def source : Term scopedSignature [] .proc := .op (.inl Head.start) (.cons (nested (output near far)) .nil)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (source)
protected def template : Term scopedSignature [] .proc := .op (.inl Head.result_) (.cons (nested (output near far)) .nil)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (template)
protected def expected : Term scopedSignature [] .proc := .op (.inl Head.result_) (.cons (nested (output joined near)) .nil)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (expected)
protected def capture : PartTransfer.Spine scopedSignature nameContext nameContext := .cons near (.cons far .nil)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (capture)
protected def use : PartTransfer.Spine scopedSignature nameContext nameContext := .cons joined (.cons near .nil)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (use)
protected def path := [0,0,0]
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (path)

/-- The selected source and destination contexts each bind two names. The
constructed argument is legal at use, and refused in the capture spine. -/
theorem scoped_computes :
    (ScopedRuleUse.run? () source path template path capture use).map Prod.snd = some expected ∧
    (ScopedRuleUse.run? () source path template path use capture).isNone ∧
    (ScopedRuleUse.run? () source path template [0] capture use).isNone := ⟨rfl,rfl,rfl⟩

/-- Two independent executions yield identical guest syntax with all
binders, indices and constructors visible. -/
theorem same_guest_answer :
    (ReferenceStep.stepsAt Engine.RelationEnv.empty language 1 (PatternRendering.encodeTerm rendering source)).map Prod.snd =
    ((ScopedRuleUse.run? () source path template path capture use).map (PatternRendering.encodeTerm rendering ∘ Prod.snd)).toList := by
  have input : PatternRendering.encodeTerm rendering source = DeclaredRewriteRuleControls.start := rfl
  rw [input,CompoundUse.reference_outputs,←Option.map_map,scoped_computes.1]
  rfl

open ScopedHeapTransfer (coded)
open ScopedTransferFiring (port)
open RulePositions (anywhere)
open RuleDomains.ClosedValues (ground)

protected def pack : CommonABT.Head scopedSignature → Presentation.Payloads.Head
  | ⟨_,.inl Head.start⟩ => .symbol 0
  | ⟨_,.inl Head.result_⟩ => .symbol 1
  | ⟨_,.inl Head.nu⟩ => .symbol 2
  | ⟨_,.inl Head.out⟩ => .symbol 3
  | ⟨_,.inl Head.join⟩ => .symbol 4
  | ⟨_,.inr (.mk ())⟩ => .hole 0
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (pack)

protected def unpack : Presentation.Payloads.Head → Option (CommonABT.Head scopedSignature)
  | .symbol 0 => some ⟨_,.inl Head.start⟩
  | .symbol 1 => some ⟨_,.inl Head.result_⟩
  | .symbol 2 => some ⟨_,.inl Head.nu⟩
  | .symbol 3 => some ⟨_,.inl Head.out⟩
  | .symbol 4 => some ⟨_,.inl Head.join⟩
  | .hole 0 => some ⟨_,.inr (.mk ())⟩
  | _ => none
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (unpack)

protected theorem roundtrip : ∀ h : CommonABT.Head scopedSignature, unpack (pack h) = some h
  | ⟨_,.inl Head.start⟩ => rfl
  | ⟨_,.inl Head.result_⟩ => rfl
  | ⟨_,.inl Head.nu⟩ => rfl
  | ⟨_,.inl Head.out⟩ => rfl
  | ⟨_,.inl Head.join⟩ => rfl
  | ⟨_,.inr (.mk ())⟩ => rfl
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (roundtrip)

protected def heads : Presentation.Intrinsic.HeadPresentation scopedSignature where
  key := ⟨"constructed-name",1⟩
  view := pack
  expand := unpack
  expand_view := roundtrip
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (heads)

protected abbrev readHole := (PartTransfer.atAs? source path (nameContext,Ty.proc)).get (by rfl)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (readHole)
protected abbrev writeHole := (PartTransfer.atAs? template path (nameContext,Ty.proc)).get (by rfl)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (writeHole)
protected def store : Store Bool := ⟨Finset.univ, fun id => if id then coded heads template else coded heads source⟩
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (store)

/-- The captured metavariable has sort Proc. A Name argument can contain
only name constructors and bound names, even in an arbitrary context. -/
protected theorem name_support : ∀ {Γ : Ctx guestSignature} (a : Term scopedSignature Γ .name), ContextualFamily.support a = []
  | _, .var _ => rfl
  | _, .op (.inl Head.join) (.cons a (.cons b .nil)) => by
    change ContextualFamily.support a ++ (ContextualFamily.support b ++ []) = []
    rw [Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer.name_support a,Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer.name_support b]
    rfl
termination_by _ t => termSize t
decreasing_by all_goals simp only [termSize,argsSize]; omega
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer (name_support)

/-- The issued transfer accepts any two well-scoped name expressions. In particular its operation
has no finite bound on the size or nesting of the supplied names. -/
theorem supply_terms (a b : Term scopedSignature nameContext .name) :
    let read := coded heads (output near far)
    let made := coded heads (output a b)
    let final : Term scopedSignature [] .proc := .op (.inl Head.result_) (.cons (nested (output a b)) .nil)
    let args : PartTransfer.Spine scopedSignature nameContext nameContext := .cons a (.cons b .nil)
    ((ScopedRuleUse.run? () source path template path capture args).map Prod.snd = some final) ∧
      ∀ k : EquationStore Mettapedia.Algorithms.Compression.FramedTree.Tree, ground.Models (a := ()) (b := ()) () k →
        Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere (ScopedTransferFiring.code read read made)) ground
          ⟨(),k,store.live,store.label⟩
          ⟨(),k ++ [(read,read),(read,read)],store.live,Function.update store.label true (coded heads final)⟩
          (fun _ => true) := by
  intro read made final args
  let body := output near far
  let ans := ContextualBinding.answer () body
  have move := ScopedTransferFiring.issue_scoped (S := guestSignature) heads () store false true source path template path capture args
    (r := readHole.1) (wr := writeHole.1) (value := body) (old := body) (answer := ans)
    (by rfl) (by rfl) (by rfl) (Finset.mem_univ _) (Finset.mem_univ _) rfl rfl
    (by intro eq; have h := congrArg Prod.fst eq; cases h) (fun _ => true) rfl
  have computed : ContextualFamily.instantiate ans (.op (.inr (.mk ())) args) = output a b := by
    change output (ContextualFamily.instantiate ans a) (ContextualFamily.instantiate ans b) = output a b
    rw [ContextualBinding.instantiate_answer_of_absent () body a (by simp [name_support]),
      ContextualBinding.instantiate_answer_of_absent () body b (by simp [name_support])]
  dsimp only at move
  rw [computed] at move
  exact ⟨congrArg (Option.map Prod.snd) move.1,move.2⟩

/-- An actual addressed read/take/make publishes the constructed result in
the destination occurrence. The read occurrence and surrounding template
are explicit. Every initially consistent equation store is allowed. -/
theorem physical_transfer (k : EquationStore Mettapedia.Algorithms.Compression.FramedTree.Tree)
    (consistent : ground.Models (a := ()) (b := ()) () k) :
    let read := coded heads (output near far)
    let made := coded heads (output joined near)
    Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere (ScopedTransferFiring.code read read made)) ground
      ⟨(),k,store.live,store.label⟩
      ⟨(),k ++ [(read,read),(read,read)],store.live,Function.update store.label true (coded heads expected)⟩
      (fun _ => true) := by
  exact (supply_terms joined near).2 k consistent

#print axioms physical_transfer
#print axioms same_guest_answer

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundTransfer
