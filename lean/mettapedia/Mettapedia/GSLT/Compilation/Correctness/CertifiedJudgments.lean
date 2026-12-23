import Mettapedia.GSLT.Compilation.Correctness.CertifiedEvents

/-!
# Judgment formation through the authored replacement

Both applications act on the two judgment blocks introduced by Frames.
The blocks are compared before any sort choice. For kernel computation
the replacement is traversed by simultaneous structural recursion on a
term and its list of children. The traversal agrees on all patterns with
the higher-order specification, including substitution and rest variables.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open ReceivingOrigins.Cases
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax
open AuthoredCompilation (Declaration selections declarations)
open ModuleGrammar
open Judgments (Blocks)
open SignatureInterpretation
set_option maxHeartbeats 0
set_option maxRecDepth 85000

def pair : GrammarRule where
  label := "Pair"
  category := "T"
  params := [.simple "l" (.base "T"),.simple "r" (.base "T")]
  syntaxPattern := [.terminal "pair",.nonTerminal "l",.nonTerminal "r"]

def items (r : CollectionRepresentation) : GrammarRule where
  label := "Items"
  category := "T"
  params := [.simple "xs" (.collection .hashBag (.base "T"))]
  syntaxPattern := [.terminal "items",.nonTerminal "xs"]
  collectionRepresentation := r

def plan (r : CollectionRepresentation) :=
  (buildReplacementPlan pair (items r)).get (by cases r <;> decide +kernel)

def frameBlocks : List Blocks :=
  (own ((ArgumentPartitions.judgments.lookup "Frames").getD {})).map (·.declaration)

def replacements (r : CollectionRepresentation) :=
  frameBlocks.map (Change.replaceTerm (plan r)).statements

/-- Expose the vocabulary and the exact interpreted blocks at the boundary
between application and inference formation. -/
def before (action : Owned.Action Blocks) (docs : Files Proofs.Authored) :
    Option (Entry × List Blocks) := do
  guard (docs.library.map Prod.fst).Nodup
  let e ← Entry.choose (Proofs.modules docs) .nominal
  let family ← (@Owned.select Blocks action _ docs.library docs.main e.value).toOption
  return (e,@Owned.Family.contents Blocks action family)

def chosen (name : String) := choose (request name) commandFiles
def languageAt (name : String) := Entry.choose (Proofs.modules (chosen name)) .nominal

theorem dataFlat : before inferInstance (chosen "Flat") =
    (languageAt "Flat").map (fun e => (e,replacements .bare)) := by
  unfold before Owned.instActionBlocks Lexical.statements Lexical.inference Lexical.occurrences
  rw [resolve_eq,uses_eq]
  kernel_reflexivity

theorem dataWrapped : before inferInstance (chosen "Wrapped") =
    (languageAt "Wrapped").map (fun e => (e,replacements .wrapped)) := by
  unfold before Owned.instActionBlocks Lexical.statements Lexical.inference Lexical.occurrences
  rw [resolve_eq,uses_eq]
  kernel_reflexivity

open InterpretationAgreement (specPattern planArgAction)
variable {old new : GrammarRule} (p : ReplacementPlan old new)
mutual
def interpret : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .apply label args =>
      let inner := interpretList args
      if label = old.label then .apply new.label (planArgAction p inner)
      else .apply label inner
  | .lambda name body => .lambda name (interpret body)
  | .multiLambda n names body => .multiLambda n names (interpret body)
  | .subst body repl => .subst (interpret body) (interpret repl)
  | .collection kind elems rest => .collection kind (interpretList elems) rest
def interpretList : List Pattern → List Pattern
  | [] => []
  | x :: xs => interpret x :: interpretList xs
end

theorem interpret_map (xs : List Pattern) : interpretList p xs = xs.map (interpret p) := by
  induction xs <;> simp [interpretList, *]

theorem interpret_eq : specPattern p = interpret p := by
  funext t
  induction t using Pattern.inductionOn with
  | hbvar _ | hfvar _ => rw [specPattern,interpret]
  | happly c xs ih => rw [specPattern,interpret,interpret_map,List.map_congr_left ih]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => rw [specPattern,interpret,ih]
  | hsubst _ _ ihb ihr => rw [specPattern,interpret,ihb,ihr]
  | hcollection _ _ _ ih => rw [specPattern,interpret,interpret_map,List.map_congr_left ih]

theorem assemblyVia (docs : Files Proofs.Authored) :
    (Proofs.select docs).map Proofs.Assembly.typed =
    (before inferInstance docs).bind (fun a =>
      (JudgmentFormation.read a.1.language a.2).toOption) := by
  simp [before,Proofs.select,Option.map_bind,Option.bind_assoc]

theorem readyFlat : (allowed "Flat").isSome = true := by
  rw [allowed,picked,determined,assemblyVia]
  change ((before inferInstance (chosen "Flat")).bind _ |>.filter _).isSome = true
  rw [dataFlat]
  unfold replacements Change.statements Change.inference Change.replaceTerm
  rw [move_eq,interpret_eq]
  unfold JudgmentFormation.read JudgmentFormation.readAt
    JudgmentFormation.choose JudgmentFormation.options JudgmentFormation.determined JudgmentViews.alternatives
    JudgmentFormation.inference JudgmentFormation.written ParametricDeclarations.rule
  rw [view_eq,hypothesis_eq,convert_eq]
  kernel_reflexivity
theorem readyWrapped : (allowed "Wrapped").isSome = true := by
  rw [allowed,picked,determined,assemblyVia]
  change ((before inferInstance (chosen "Wrapped")).bind _ |>.filter _).isSome = true
  rw [dataWrapped]
  unfold replacements Change.statements Change.inference Change.replaceTerm
  rw [move_eq,interpret_eq]
  unfold JudgmentFormation.read JudgmentFormation.readAt
    JudgmentFormation.choose JudgmentFormation.options JudgmentFormation.determined JudgmentViews.alternatives
    JudgmentFormation.inference JudgmentFormation.written ParametricDeclarations.rule
  rw [view_eq,hypothesis_eq,convert_eq]
  kernel_reflexivity

theorem input_of_selection {docs : Files Proofs.Authored} {s : Proofs.Assembly}
    (h : Proofs.select docs = some s) :
    before inferInstance docs = some (s.entry,s.family.contents) := by
  obtain ⟨keys,same,chosen,used,agree,_⟩ := (Proofs.select_iff ..).mp h
  have found := (Entry.choose_iff ..).mpr ⟨same,chosen⟩
  have applied := (Owned.selected_iff ..).mpr ⟨used,agree⟩
  simp [before,keys,found,applied,Except.toOption]

def context (bs : List Blocks) :=
  (bs.flatMap Blocks.declarations).map fun d => LogicRelationDecl.mk d.name (d.inputs ++ d.outputs)

def emit (a : Entry × List Blocks) : Option Declaration :=
  ((declarations (selections [.source (context a.2)]) a.1).filter fun d =>
    d.installation.receiver.relations == context a.2).head?

theorem statement_eq {name : String} (ok : (allowed name).isSome = true) :
    statement name = (before inferInstance (chosen name)).bind emit := by
  obtain ⟨a,yes⟩ := Option.isSome_iff_exists.mp ok
  have seen : Proofs.select (chosen name) = some a := (Option.filter_eq_some_iff.mp yes).1
  rw [statement,yes,input_of_selection seen,Option.bind_some,Option.bind_some]
  rfl

theorem flat_installed : (statement "Flat").isSome = true := by
  rw [statement_eq readyFlat,dataFlat]
  kernel_reflexivity

theorem wrapped_installed : (statement "Wrapped").isSome = true := by
  rw [statement_eq readyWrapped,dataWrapped]
  kernel_reflexivity

theorem claims_installed : (statement "Claims").isSome = true := by
  rw [statement_eq claims_ready]
  kernel_reflexivity

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
