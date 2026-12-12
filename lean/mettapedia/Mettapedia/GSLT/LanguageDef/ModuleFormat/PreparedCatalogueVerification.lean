module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceCatalogueVerification
public import Mettapedia.GSLT.Parsing.ClassAwareChartCertificate

public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceCatalogueVerification
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceCatalogueVerification
public meta import Mettapedia.GSLT.Parsing.ClassAwareChartCertificate
import all Mettapedia.GSLT.Parsing.ClassAwareChartCertificate
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

/-!
# A fixed grammar and an independent catalogue check

The grammar plan belongs to the language. Forests, resolved identities,
certificates and coverage belong to the particular input. Within one check
the latter can be decoded once, without changing refusal or pending work.
-/

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.PreparedCatalogueVerification
open Mettapedia.GSLT.Parsing
open ClassAwareParserPackCorrespondence ClassAwareNativeForestFamilyWitness
open ClassAwareNativeForestFamilyCompleteness ClassAwareNativeForestQualification
open ClassAwareNativeForestParserCompleteness
open ClassAwarePackedForest ParserProfileSemantics

/-- The two result-sort indexes depend on the language, not on the input. -/
structure Grammar where
  private mk ::
  plan : CompiledParserPackPlan
  lexical : Std.HashMap String (List (CompiledLexicalProduction × Nat))
  structural : Std.HashMap String (List (CompiledStructuralProduction × Nat))

def Grammar.index (plan : CompiledParserPackPlan) : Grammar :=
  ⟨plan, ClassAwareChartCertificate.groupBySort CompiledLexicalProduction.resultSort plan.lexical.productions,
    ClassAwareChartCertificate.groupBySort CompiledStructuralProduction.resultSort plan.structural⟩

@[simp] theorem Grammar.index_plan (plan : CompiledParserPackPlan) : (Grammar.index plan).plan = plan := by rfl

/-- Start from the empty reference chart. In particular, a backend forest
does not decide how many reference rounds are needed for completion. -/
def Grammar.coverage? (grammar : Grammar) (profile : ParserProfileLayer) (input : List Nat)
    (backend : Forest) (rounds : Nat) : Option Bool :=
  let tables : ClassAwareChartCertificate.Tables := ⟨input.toArray, grammar.lexical, grammar.structural⟩
  (ClassAwareChartCertificate.finishAt? profile grammar.plan tables input rounds ⟨[], []⟩).map
    fun reference => ClassAwareGroundedChart.validateForestCovers reference backend

theorem Grammar.coverage_exact (plan : CompiledParserPackPlan) (profile : ParserProfileLayer)
    (input : List Nat) (backend : Forest) (rounds : Nat) :
    (Grammar.index plan).coverage? profile input backend rounds =
      ClassAwareChartCoverage.coverage? profile plan input backend rounds := by
  unfold Grammar.coverage? ClassAwareChartCoverage.coverage? ClassAwareChartDemand.reference?
  change (ClassAwareChartCertificate.finishAt? profile plan
    (ClassAwareChartCertificate.tables plan input) input rounds ⟨[], []⟩).map _ = _
  rw [ClassAwareChartCertificate.finishAt?_eq, ClassAwareChartCertificate.fastFinish?_eq]

def verify? (spec : Portable.SyntaxDescription) (prepared : Option Grammar)
    (filters : List SourceSyntax.FamilyFilter) (input : String)
    (bytes ids : List UInt8) (packets : List SourcePacket.Packet) (fuel : Nat) : Option Bool := do
  let some grammar := prepared | return false
  let plan := grammar.plan
  let some snapshot := ClassAwareNativeForestWire.decodeSnapshot? bytes | return false
  let some identity := ClassAwareNativeForestIdentityWire.decodeSnapshot? ids | return false
  let some view := snapshot.completedView? | return false
  if view.codepoints != input.toList.map Char.toNat then return false
  let some inventory := identity.resolveInventory? plan | return false
  if !validateExactFamilyRepresentation view inventory spec.profile plan then return false
  let some certs := SourceCatalogue.certificates? plan view.codepoints packets | return false
  let forest := decodedForestData view inventory spec.profile
  if !(← grammar.coverage? spec.profile view.codepoints forest fuel) then return false
  ClassAwareCatalogueValidation.validate? forest (SourcePacketSelection.allows filters view.codepoints)
    ⟨plan.lexical.startSort, 0, view.codepoints.length⟩ fuel certs

theorem exact_result (spec : Portable.SyntaxDescription) (filters : List SourceSyntax.FamilyFilter)
    (input : String) (bytes ids : List UInt8) (packets : List SourcePacket.Packet) (fuel : Nat) :
    verify? spec ((SourceSyntaxExport.plan? spec).map Grammar.index) filters input bytes ids packets fuel =
    SourceCatalogueVerification.verify? spec filters input bytes ids packets fuel := by
  unfold verify? SourceCatalogueVerification.verify? SourceSyntaxForest.check
    SourceSyntaxForest.complete? SourceCatalogue.validate? validateResolvedExactFamilyRepresentation
    ClassAwareChartCoverage.validate?
  cases SourceSyntaxExport.plan? spec <;> simp [Grammar.coverage_exact]
  rename_i plan
  cases ClassAwareNativeForestWire.decodeSnapshot? bytes <;> simp
  rename_i snapshot
  cases ClassAwareNativeForestIdentityWire.decodeSnapshot? ids <;> simp
  rename_i identity
  cases snapshot.completedView? <;> simp
  rename_i view
  by_cases h : view.codepoints = input.toList.map Char.toNat <;> simp [h]
  cases identity.resolveInventory? plan <;> simp
  rename_i inventory
  cases validateExactFamilyRepresentation view inventory spec.profile plan <;> simp
  cases SourceCatalogue.certificates? plan (input.toList.map Char.toNat) packets <;> simp
  cases ClassAwareChartCoverage.coverage? spec.profile plan (input.toList.map Char.toNat)
      (decodedForestData view inventory spec.profile) fuel <;> simp
  rename_i accepted
  cases accepted <;> rfl

#print axioms exact_result
end Mettapedia.GSLT.LanguageDef.ModuleFormat.PreparedCatalogueVerification

end
