module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BinaryCollectionLowering

/-!
# Whole-term interpretation of an authored replacement

The typing derivation supplies the arity of every operation occurrence.
The ordinary interpreter on open expressions therefore agrees with
`InterpretationAgreement.specPattern` (and hence with `DerivedSigMor` action).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.SignatureInterpretation
open LanguageDef.ModuleSource.InterpretationAgreement
open LanguageDef.ModuleSource.ReplacementTransport (Signature)
open Control.OperatorTemplates (term build args)

namespace Image

variable {old new : GrammarRule} (r : Image old new)

abbrev sourceTerm := specPattern r

theorem node {c : String} {xs : List Pattern}
    (size : c = old.label → xs.length = old.params.length)
    (children : xs.map (term r.action) = xs.map r.sourceTerm) :
    term r.action (.apply c xs) = r.sourceTerm (.apply c xs) := by
  rw [term,args,children,sourceTerm,specPattern]
  by_cases selected : c = old.label
  · rw [ite_eq_left selected,selected]
    exact r.selects _ ((List.length_map _).trans (size selected))
  · rw [ite_eq_right selected]
    exact r.retains selected _

variable {source target : Syntax.LanguageDef.Source} {F : FreeTypeContext}
  (signature : Signature source target old new)

mutual
theorem agrees (signature : Signature source target old new) {Γ x a} (typed : HasType source F Γ x a) :
    term r.action x = r.sourceTerm x := by
  cases typed with
  | bvar | fvar => simp only [sourceTerm,term,specPattern]
  | @constructor _ op arguments member _ fields =>
    apply r.node _ (agreesArgs signature fields)
    intro same
    rw [← signature.unique op member same]
    exact fields.length_eq
  | lambda body | multiLambda body =>
    rw [term,agrees signature body,sourceTerm,specPattern]
  | subst body value =>
    rw [term,agrees signature body,agrees signature value,sourceTerm,specPattern]
  | collection elements | collectionConstructor _ _ elements =>
    rw [term,args,agreesElements signature elements,sourceTerm,specPattern]
termination_by sizeOf x

theorem agreesArgs (signature : Signature source target old new) {Γ xs ps} (typed : ArgumentsHaveTypes source F Γ xs ps) :
    xs.map (term r.action) = xs.map r.sourceTerm := by
  cases typed with
  | nil => rfl
  | cons _ _ item items =>
    simp only [List.map_cons,agrees signature item,agreesArgs signature items]
termination_by sizeOf xs

theorem agreesElements (signature : Signature source target old new) {Γ xs a} (typed : ElementsHaveType source F Γ xs a) :
    xs.map (term r.action) = xs.map r.sourceTerm := by
  cases typed with
  | nil => rfl
  | cons item items =>
    simp only [List.map_cons,agrees signature item,agreesElements signature items]
termination_by sizeOf xs
end

/-- A named permutation preserves the existing field representation.
Packing uses the carrier choice in the target grammar. -/
def apply (target : Syntax.LanguageDef.Source) (x : Pattern) :=
  if namedArguments? old new then term r.action x
  else CoreReduction.unwrap (CoreReduction.bareLabels target) (term r.action x)

def checks (source target : Syntax.LanguageDef.Source) (old new : GrammarRule) : Bool :=
  if namedArguments? old new then true
  else match new.params with
    | [.simple _ (.collection k (.base _))] =>
        BinaryCollectionLowering.checkRepresentation source target old new k
    | _ => false

include signature in
theorem preserves (ok : checks source target old new) {Γ x a} (typed : HasType source F Γ x a) :
    HasType target F Γ (r.apply target x) a := by
  rw [apply,r.agrees signature typed]
  cases named : namedArguments? old new with
  | true => exact ReplacementTransport.typed signature r named _ typed
  | false =>
    obtain ⟨nm,sort,k,shape,_⟩ := r.packed named
    have represented : BinaryCollectionLowering.Representation source target old new k := by
      apply (BinaryCollectionLowering.checkRepresentation_iff ..).mp
      simpa only [checks,named,shape,Bool.false_eq_true,↓reduceIte] using ok
    rw [sourceTerm, BinaryCollectionLowering.specPattern_pack_eq r named shape]
    exact BinaryCollectionLowering.typed signature represented r.typed named shape _ _ typed

end Image

/-- Collection lowering follows instantiation only when a constructor
packages several operands into one field. -/
structure Operation where
  action : Control.OperatorTemplates.Action
  lower : Option (List (String × CollType))

def Operation.apply (op : Operation) (x : Pattern) : Pattern :=
  match op.lower with
  | none => term op.action x
  | some labels => CoreReduction.unwrap labels (term op.action x)

def Image.operation {old new : GrammarRule} (r : Image old new) (v : Value) : Operation :=
  ⟨r.action,if namedArguments? old new then none else some (CoreReduction.bareLabels (flattenRaw "" v))⟩

theorem Image.operation_apply {old new : GrammarRule} (r : Image old new) (v : Value)
    (name : String) (x : Pattern) :
    (r.operation v).apply x = r.apply (flattenRaw name v) x := by
  simp only [Operation.apply,Image.operation,Image.apply]
  cases namedArguments? old new <;> rfl

/-- The declarations and their interpretation are issued together from
the unified `DerivedSigMor`-backed `elaborateReplacement`. -/
def interpret (value : Value) (row : Replacement) : Option (Value × Operation) := do
  let result ← (elaborateReplacement value row).toOption
  let previous ← value.entries.find? (·.label == (.term,row.old))
  let .term old := previous.body | none
  guard (old.label = row.old)
  return (result,(← read old row.rule).operation result)

theorem issued {value result : Value} {row : Replacement}
    (ok : elaborateReplacement value row = .ok result)
    (coherent : ReplacementTransport.TermLabelsCoherent value)
    (valid : LanguageDef.ModuleAlgebra.Valid value.entries.toFinset) (before after : String) :
    ∃ (old : GrammarRule) (image : Image old row.rule), old.label = row.old ∧
      interpret value row = some (result,image.operation result) ∧
      Signature (flattenRaw before value) (flattenRaw after result) old row.rule := by
  obtain ⟨old, image, oldLabel, signature⟩ :=
    ReplacementTransport.signature_of_elaborateReplacement value row ok coherent valid before after
  obtain ⟨item, previous, _, _, found, declared, prevLabel, _, _, _, _, _, _⟩ :=
    elaborateReplacement_meets_spec value row ok
  have member := List.mem_of_find?_eq_some found
  have same := signature.unique previous ((ReplacementTransport.raw_term_member ..).mpr
    ⟨item, member, declared⟩) (prevLabel.trans oldLabel.symm)
  subst previous
  exact ⟨old, image, oldLabel,
    by simp [interpret, Except.toOption, ok, found, declared, oldLabel, read_complete image],
    signature⟩

#print axioms Image.agrees
#print axioms Image.preserves
#print axioms issued

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
