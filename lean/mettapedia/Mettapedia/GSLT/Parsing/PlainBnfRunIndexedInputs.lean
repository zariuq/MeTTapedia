module

public import Mettapedia.GSLT.Parsing.PlainBnfRunSourceExecution
public import Mettapedia.GSLT.Parsing.PlainBnfControllerPublicationFrontier

public meta import Mettapedia.GSLT.Parsing.PlainBnfRunSourceExecution
import all Mettapedia.GSLT.Parsing.PlainBnfRunSourceExecution
public meta import Mettapedia.GSLT.Parsing.PlainBnfControllerPublicationFrontier
import all Mettapedia.GSLT.Parsing.PlainBnfControllerPublicationFrontier
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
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
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Indexed source inputs through the actual Run/Closure rules

Actual reverse-index execution discharges the publication rule's dependent
bucket premise. Actual enumeration supplies the closure's complete ordered
candidate input. These are compositions of proved source executions, not
whole-loop convergence or generated/native correctness theorems.
-/

namespace Mettapedia.GSLT.Parsing.PlainBnfRunIndexedInputs

open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises)
open PlainBnfLexicalMatcherSourceExecution (relations)
open PlainBnfTrieSourceExecution (scalarRelations result trie)
open PlainBnfReverseIndexSourceExecution (Item nodes)
open PlainBnfStructuredDenotation (LexicalDeclaration)
open PlainBnfWakeContextualExecution (NameIndex)
open PlainBnfWakeSourceExecution (heapItem)
open PlainBnfRunSourceFamily (language)
open PlainBnfRunSourceExecution
  (runCall closureCall publishedIndex publishedHistory publishedQueues initialQueues)
open Batteries.PairingHeapImp (Heap)

theorem run_publish_indexed_iff (productive : Bool) (item : Item) (input : List Item)
    (reverse index : NameIndex) (history : List SExpr) (lexicals : List LexicalDeclaration)
    (children following : Heap PlainBnfHeapSourceExecution.Item) (scheduled : NameIndex)
    (valid : PlainBnfKnownNamesSourceExecution.Valid index history)
    (indexed : Step (engineBasePremises scalarRelations) PlainBnfReverseIndexSourceExecution.language
      (PlainBnfReverseIndexSourceExecution.reverseCall input lexicals .empty) (result (trie reverse)))
    (output : Pattern) :
    Step (engineBasePremises relations) language
      (runCall productive reverse lexicals index history
        (.node (heapItem item) children .nil, following, scheduled)) output ↔
    Step (engineBasePremises relations) language
      (runCall productive reverse lexicals (publishedIndex item index) (publishedHistory item history)
        (publishedQueues productive item (PlainBnfStructuredReverseDependencies.bucket input item.2.name lexicals)
          history lexicals children following scheduled)) output :=
  PlainBnfRunSourceExecution.run_publish_iff productive item _ reverse index history lexicals
    children following scheduled valid
    (PlainBnfStructuredReverseDependencies.execution_lookup_bucket input item.2.name lexicals reverse indexed)
    output

theorem closure_enumerated_iff (productive : Bool)
    (definitions : PlainBnfStructuredDiscoveryGraph.Definitions) (input : List Item)
    (enumerated : Step (engineBasePremises scalarRelations) PlainBnfEnumerationSourceExecution.language
      (PlainBnfEnumerationSourceExecution.enumerationCall
        (definitions.map PlainBnfStructuredEnumeration.wireDefinition) .zero) (result (nodes input)))
    (reverse : NameIndex) (lexicals : List LexicalDeclaration) (output : Pattern) :
    Step (engineBasePremises relations) language (closureCall productive input reverse lexicals) output ↔
    Step (engineBasePremises relations) language
      (runCall productive reverse lexicals .empty []
        (initialQueues productive (PlainBnfStructuredEnumeration.candidates definitions) lexicals)) output := by
  have exactInput := (PlainBnfStructuredEnumeration.source_decoded_step_iff
    scalarRelations definitions input).mp enumerated
  subst input
  exact PlainBnfRunSourceExecution.closure_iff productive _ reverse lexicals output

/-- Empty internal work is a valid controller boundary, not admission of an
empty grammar by the public library. The exact empty known packet is returned. -/
theorem empty_closure_iff (productive : Bool) (reverse : NameIndex)
    (lexicals : List LexicalDeclaration) (output : Pattern) :
    Step (engineBasePremises relations) language (closureCall productive [] reverse lexicals) output ↔
      output = result (PlainBnfKnownNamesSourceExecution.known (.empty : NameIndex) []) := by
  rw [PlainBnfRunSourceExecution.closure_iff]
  exact PlainBnfRunSourceExecution.run_done productive reverse lexicals .empty [] .empty output

theorem empty_closure_cannot_invent_atom (productive : Bool) (reverse : NameIndex)
    (lexicals : List LexicalDeclaration) (atom : String) :
    ¬ Step (engineBasePremises relations) language (closureCall productive [] reverse lexicals)
      (result (.atom atom)) := by
  rw [empty_closure_iff, PlainBnfTrieSourceExecution.result_injective.eq_iff]
  simp [PlainBnfKnownNamesSourceExecution.known]

#print axioms run_publish_indexed_iff
#print axioms closure_enumerated_iff
#print axioms empty_closure_iff
#print axioms empty_closure_cannot_invent_atom

end Mettapedia.GSLT.Parsing.PlainBnfRunIndexedInputs

end
