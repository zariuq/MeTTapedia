module

public import Mettapedia.Languages.MeTTa.HE.Spec.Match.Merge
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.SolutionTheory
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.ModelTheory
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.LPBridge
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.StructuralModel
public import Mettapedia.Languages.MeTTa.HE.LeaTTaMergeExistence
public import Mettapedia.Languages.MeTTa.HE.LeaTTaMatcherCongruence
import all Mettapedia.Languages.MeTTa.HE.LeaTTaBindingTransport
@[expose] public section

open Mettapedia.Languages.MeTTa.HE.Spec.Match.SolutionTheory
open Mettapedia.Languages.MeTTa.HE.BindingComposition
open Mettapedia.Languages.MeTTa.HE.MatchSizeTheory

/-!
# Direct repaired-LeaTTa conformance to the spec HE matcher/merge relation

The theorems in this file relate repaired LeaTTa directly to
`Spec.Match.Merge`.  Membership in the executable HE matcher or merger is
not a premise or a conclusion of the conformance statements.  Compatibility
with the older HE executable model remains a separate validation layer.
-/

namespace Mettapedia.Languages.MeTTa.HE.LeaTTaSpecConformance

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.HE.LeaTTaBridge
open Mettapedia.Languages.MeTTa.HE.LeaTTaMergeExistence
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Match.ModelTheory

/-! ## Direct semantic attachment -/

/-- Once a direct structural proof supplies equality-class closure and raw
class-value provenance, successful spec and repaired-LeaTTa matches supply
the complete solution field automatically.  Thus the remaining compound
induction never has to compare representative choice, list order, or MGU
presentation. -/
theorem specMatch_leaMatch_congruence_of_structural
    {query pattern : Atom} {specOut : Bindings}
    {leaOut : Metta.Bindings}
    (hspec : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (hlea : leaOut ∈ Metta.matchAtoms
      (encodeModelAtom pattern) (encodeModelAtom query))
    (hstruct : LeaBindingStructuralCongruence specOut leaOut) :
    LeaBindingCongruence specOut leaOut :=
  hstruct.withSolutions
    (specMatch_leaMatch_solutionTheoryEquiv
      hspec hlea)

/-! ## Leaf fragment: declarative completeness -/

/-- The neutral occurrence relation agrees with variable membership after the
structural HE-to-LeaTTa atom translation. -/
theorem mem_translated_vars_of_atomOccurs {atom : Atom} {name : String}
    (hoccurs : Spec.Match.Merge.AtomOccurs atom name) :
    name ∈ (encodeModelAtom atom).vars :=
  mem_encodeModelAtom_vars_iff_atomOccurs.mpr hoccurs

/-- Variable support of the translated atom is exactly the neutral occurrence
relation used by the spec specification. -/
theorem atomOccurs_of_mem_translated_vars {atom : Atom} {name : String}
    (hmem : name ∈ (encodeModelAtom atom).vars) :
    Spec.Match.Merge.AtomOccurs atom name :=
  mem_encodeModelAtom_vars_iff_atomOccurs.mp hmem

/-- An admitted singleton assignment cannot contain its own key. -/
theorem not_atomOccurs_self_of_single_assignment_semanticLoopFree
    {key : String} {value : Atom}
    (hloopFree : Spec.Match.Merge.SemanticLoopFree
      (Bindings.empty.assign key value)) :
    ¬Spec.Match.Merge.AtomOccurs value key :=
  hloopFree.not_atomOccurs_of_assignment (by
    simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup])

private theorem applyClassSolution_update_of_not_mem_vars_direct
    (valuation : String → Metta.Atom) (key : String)
    (replacement : Metta.Atom) :
    ∀ atom : Metta.Atom, key ∉ atom.vars →
      applyClassSolution (Function.update valuation key replacement) atom =
        applyClassSolution valuation atom := by
  intro atom
  induction atom with
  | sym symbol => intro _; simp [applyClassSolution]
  | var name =>
      intro hnotmem
      have hne : name ≠ key := by
        intro heq
        subst name
        exact hnotmem (by simp [Metta.Atom.vars])
      simp [applyClassSolution, Function.update, hne]
  | gnd ground => intro _; simp [applyClassSolution]
  | expr atoms ih =>
      intro hnotmem
      simp only [applyClassSolution]
      congr 1
      apply List.map_congr_left
      intro child hchild
      apply ih child hchild
      intro hkey
      apply hnotmem
      simpa [Metta.Atom.vars] using
        (List.mem_flatten.mpr
          ⟨child.vars, List.mem_map.mpr ⟨child, hchild, rfl⟩, hkey⟩)

/-- Every admitted non-expression match in the equality-grounded spec
profile has a concrete model.  In the variable/compound cases the witness is
the identity valuation updated at the matched variable; semantic loop freedom
is exactly what makes that update non-self-referential. -/
theorem specLeafMatch_has_model
    {left right : Atom} {out : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic left right out)
    (hleaf : ¬BothExpressions left right) :
    ∃ valuation : String → Metta.Atom,
      HEBindingSatisfied valuation out := by
  let identity : String → Metta.Atom := fun name => .var name
  cases hmatch with
  | symSym symbol hadmissible =>
      refine ⟨identity, (Spec.Match.SolutionTheory.matchRel_solution_iff
        (.symSym symbol hadmissible) identity).2 ?_⟩
      rfl
  | varVar left right hadmissible =>
      let valuation : String → Metta.Atom := fun _ => .sym "spec-model"
      refine ⟨valuation, (Spec.Match.SolutionTheory.matchRel_solution_iff
        (.varVar left right hadmissible) valuation).2 ?_⟩
      simp [valuation, encodeModelAtom, applyClassSolution]
  | varNonVar hnonvariable hadmissible =>
      rename_i varName
      have hnotOccurs : ¬Spec.Match.Merge.AtomOccurs right varName :=
        not_atomOccurs_self_of_single_assignment_semanticLoopFree hadmissible
      have hnotMem : varName ∉ (encodeModelAtom right).vars := by
        intro hmem
        exact hnotOccurs (atomOccurs_of_mem_translated_vars hmem)
      let replacement := applyClassSolution identity (encodeModelAtom right)
      let valuation := Function.update identity varName replacement
      have hvalue : applyClassSolution valuation (encodeModelAtom right) =
          replacement := by
        exact (applyClassSolution_update_of_not_mem_vars_direct
          identity varName replacement (encodeModelAtom right) hnotMem).trans rfl
      refine ⟨valuation, (Spec.Match.SolutionTheory.matchRel_solution_iff
        (.varNonVar hnonvariable hadmissible) valuation).2 ?_⟩
      simpa [valuation, replacement, encodeModelAtom, applyClassSolution]
        using hvalue.symm
  | nonVarVar hnonvariable hadmissible =>
      rename_i varName
      have hnotOccurs : ¬Spec.Match.Merge.AtomOccurs left varName :=
        not_atomOccurs_self_of_single_assignment_semanticLoopFree hadmissible
      have hnotMem : varName ∉ (encodeModelAtom left).vars := by
        intro hmem
        exact hnotOccurs (atomOccurs_of_mem_translated_vars hmem)
      let replacement := applyClassSolution identity (encodeModelAtom left)
      let valuation := Function.update identity varName replacement
      have hvalue : applyClassSolution valuation (encodeModelAtom left) =
          replacement := by
        exact (applyClassSolution_update_of_not_mem_vars_direct
          identity varName replacement (encodeModelAtom left) hnotMem).trans rfl
      refine ⟨valuation, (Spec.Match.SolutionTheory.matchRel_solution_iff
        (.nonVarVar hnonvariable hadmissible) valuation).2 ?_⟩
      simpa [valuation, replacement, encodeModelAtom, applyClassSolution]
        using hvalue
  | @expression leftAtoms rightAtoms out hitems hadmissible =>
      exact (hleaf ⟨leftAtoms, rightAtoms, rfl, rfl⟩).elim
  | @groundedLeftCustom grounded right out hright hcustom hground
      hadmissible =>
      rcases hground with ⟨hrightEq, houtEq⟩
      subst right
      subst out
      exact ⟨identity, hesat_empty identity⟩
  | @groundedRightCustom left grounded out hleft hleftNoCustom hcustom
      hground hadmissible =>
      rcases hground with ⟨hleftEq, houtEq⟩
      subst left
      subst out
      exact ⟨identity, hesat_empty identity⟩
  | @groundedFallback left right hleft hright hadmissible =>
      exact (hleft (by
        simp [Spec.Match.Merge.equalityGroundedSemantic])).elim

/-- Model existence may equivalently be read at the matched atom equation.
This is the leaf base used by the compound consistency induction. -/
theorem specLeafMatch_equation_satisfiable
    {left right : Atom} {out : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic left right out)
    (hleaf : ¬BothExpressions left right) :
    ∃ valuation : String → Metta.Atom,
      MettaEquationSatisfied valuation
        (encodeModelAtom left, encodeModelAtom right) := by
  obtain ⟨valuation, hsatisfied⟩ := specLeafMatch_has_model hmatch hleaf
  exact ⟨valuation,
    Spec.Match.SolutionTheory.matchRel_solution_iff hmatch valuation |>.1
      hsatisfied⟩

/-- Any satisfiable binding record whose assignments are genuine values has
an acyclic class-dependency graph.  Along every dependency edge, the size of
the interpreted target strictly decreases; a directed cycle is therefore
impossible. -/
theorem semanticLoopFree_of_satisfied_nonvariable
    {valuation : String → Metta.Atom} {bindings : Bindings}
    (hsatisfied : HEBindingSatisfied valuation bindings)
    (hnonvariable : HEAssignmentsNonVariable bindings) :
    Spec.Match.Merge.SemanticLoopFree bindings := by
  apply Spec.Match.ModelTheory.semanticLoopFree_of_satisfied_nonvariable
    hsatisfied
  intro key value hassignment
  cases value with
  | symbol symbol => rfl
  | var target => exact (hnonvariable key target hassignment).elim
  | grounded grounded => rfl
  | expression atoms => rfl

/-- Every old declarative leaf witness selected under standardized-apart
inputs satisfies the spec relation's semantic loop policy. -/
theorem declLeaf_semanticLoopFree
    {query pattern : Atom} {out : Bindings}
    (hmatch : DeclMatchSpec.MatchRel query pattern out)
    (hdisjoint : VarsDisjoint query pattern)
    (hleaf : ¬BothExpressions query pattern) :
    Spec.Match.Merge.SemanticLoopFree out := by
  cases hmatch with
  | symSym => exact Spec.Match.Merge.semanticLoopFree_empty
  | varVar => exact
      Spec.Match.Merge.semanticLoopFree_of_assignments_nil rfl
  | @varNonVar varName value _ =>
      apply Spec.Match.Merge.semanticLoopFree_single_assignment
      intro hoccurs
      exact hdisjoint varName
        (by simp [encodeModelAtom, Metta.Atom.vars])
        (mem_translated_vars_of_atomOccurs hoccurs)
  | @nonVarVar value varName _ =>
      apply Spec.Match.Merge.semanticLoopFree_single_assignment
      intro hoccurs
      exact hdisjoint varName
        (mem_translated_vars_of_atomOccurs hoccurs)
        (by simp [encodeModelAtom, Metta.Atom.vars])
  | grounded => exact Spec.Match.Merge.semanticLoopFree_empty
  | @expr left right out hitems =>
      exact (hleaf ⟨left, right, rfl, rfl⟩).elim

/-- Embed an admissible old leaf derivation into the executable-independent
spec relation.  This lemma is structural and does not invoke old executable
soundness or completeness. -/
theorem declLeaf_to_specMatchRel
    {query pattern : Atom} {out : Bindings}
    (hmatch : DeclMatchSpec.MatchRel query pattern out)
    (hadmissible : Spec.Match.Merge.SemanticLoopFree out)
    (hleaf : ¬BothExpressions query pattern) :
    Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic query pattern out := by
  cases hmatch with
  | symSym symbol => exact .symSym symbol hadmissible
  | varVar left right => exact .varVar left right hadmissible
  | varNonVar hnonvar =>
      exact .varNonVar
        (by cases pattern <;>
          simp_all [Spec.Match.Merge.isVariableB,
            DeclMatchSpec.Atom.isVarB]) hadmissible
  | nonVarVar hnonvar =>
      exact .nonVarVar
        (by cases query <;>
          simp_all [Spec.Match.Merge.isVariableB,
            DeclMatchSpec.Atom.isVarB]) hadmissible
  | grounded grounded =>
      exact .groundedLeftCustom
        (by simp [Spec.Match.Merge.isVariableB])
        (by simp [Spec.Match.Merge.equalityGroundedSemantic])
        ⟨rfl, rfl⟩ hadmissible
  | @expr left right out hitems =>
      exact (hleaf ⟨left, right, rfl, rfl⟩).elim

/-- On the non-expression fragment, the executable-independent spec relation
with equality grounded callbacks implies the older leaf relation.  This is a
compatibility lemma between two *relations*; it invokes no executable matcher
or merger. -/
theorem specLeaf_to_declMatchRel
    {query pattern : Atom} {out : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic query pattern out)
    (hleaf : ¬BothExpressions query pattern) :
    DeclMatchSpec.MatchRel query pattern out := by
  cases hmatch with
  | symSym symbol _ => exact .symSym symbol
  | varVar left right _ => exact .varVar left right
  | varNonVar hnonvar hadmissible =>
      exact .varNonVar (by
        cases pattern <;>
          simp_all [Spec.Match.Merge.isVariableB,
            DeclMatchSpec.Atom.isVarB])
        (not_atomOccurs_self_of_single_assignment_semanticLoopFree hadmissible)
  | nonVarVar hnonvar hadmissible =>
      exact .nonVarVar (by
        cases query <;>
          simp_all [Spec.Match.Merge.isVariableB,
            DeclMatchSpec.Atom.isVarB])
        (not_atomOccurs_self_of_single_assignment_semanticLoopFree hadmissible)
  | @expression left right out hitems _ =>
      exact (hleaf ⟨left, right, rfl, rfl⟩).elim
  | groundedLeftCustom _ _ hcustom _ =>
      rcases hcustom with ⟨hright, hout⟩
      subst hright
      subst hout
      exact .grounded _
  | groundedRightCustom _ hleftNoCustom _ hcustom _ =>
      rcases hcustom with ⟨hleft, _⟩
      subst hleft
      exact (hleftNoCustom (by
        simp [Spec.Match.Merge.Parameters.atomHasCustomMatcher,
          Spec.Match.Merge.equalityGroundedSemantic])).elim
  | groundedFallback hleft _ _ =>
      exact (hleft (by
        simp [Spec.Match.Merge.equalityGroundedSemantic])).elim

/-- Every specification leaf derivation in the standardized-apart fragment is
realized by repaired LeaTTa modulo the compositional binding observation:
equality-class closure, complete solution theory, and class-value provenance.
The theorem is direct—there is no HE executable membership witness. -/
theorem specLeafMatch_complete
    {query pattern : Atom} {out : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic query pattern out)
    (hdisjoint : VarsDisjoint query pattern)
    (hleaf : ¬BothExpressions query pattern) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
        (encodeModelAtom pattern) (encodeModelAtom query) ∧
      LeaBindingCongruence out leaOut := by
  exact matchRel_leaf_congruence_transport
    (specLeaf_to_declMatchRel hmatch hleaf) hdisjoint hleaf

/-! ## Leaf fragment: direct soundness -/

/-- Every successful repaired-LeaTTa leaf match is admitted directly by the
spec relation modulo the same observational binding congruence.  The proof
uses only the existing direct LeaTTa/leaf-relation lemmas; it never constructs
or assumes an HE executable matcher result. -/
theorem leaLeafMatch_sound
    {query pattern : Atom} {leaOut : Metta.Bindings}
    (hmatch : leaOut ∈ Metta.matchAtoms
      (encodeModelAtom pattern) (encodeModelAtom query))
    (hleaf : ¬BothExpressions query pattern) :
    ∃ out,
      Spec.Match.Merge.MatchRel
        Spec.Match.Merge.equalityGroundedSemantic query pattern out ∧
      LeaBindingCongruence out leaOut := by
  rcases reflexiveVar_or_varsDisjoint_of_leaMatchAtoms_leaf hmatch hleaf with
    ⟨name, hquery, hpattern⟩ | hdisjoint
  · subst query
    subst pattern
    have hout : leaOut = [] := by
      simpa [Metta.matchAtoms, Metta.matchAtomsWith, encodeModelAtom] using hmatch
    subst leaOut
    refine ⟨Bindings.empty.addEquality name name,
      .varVar name name
        (Spec.Match.Merge.semanticLoopFree_of_assignments_nil rfl), ?_⟩
    simpa [Bindings.empty, Bindings.addEquality, Metta.Bindings.empty] using
      (LeaBindingCongruence.reflexiveSingleton name)
  · obtain ⟨out, hout⟩ :=
      exists_matchRel_of_leaMatchAtoms_leaf hmatch hdisjoint hleaf
    have hadmissible :=
      declLeaf_semanticLoopFree hout hdisjoint hleaf
    have hspec := declLeaf_to_specMatchRel hout hadmissible hleaf
    obtain ⟨other, hother, hcongruence⟩ :=
      matchRel_leaf_congruence_transport hout hdisjoint hleaf
    have heq : other = leaOut :=
      leaMatchAtoms_leaf_subsingleton hleaf hother hmatch
    subst other
    exact ⟨out, hspec, hcongruence⟩

/-- Positive direct conformance witness: the spec var/var equality is
realized by LeaTTa as an equality relation (orientation is observationally
irrelevant). -/
example : ∃ leaOut,
    leaOut ∈ Metta.matchAtoms (.var "y") (.var "x") ∧
    LeaBindingCongruence
      (Bindings.empty.addEquality "x" "y") leaOut := by
  apply specLeafMatch_complete
    (Spec.Match.Merge.MatchRel.varVar "x" "y"
      (Spec.Match.Merge.semanticLoopFree_of_assignments_nil rfl))
  · simp [VarsDisjoint, encodeModelAtom, Metta.Atom.vars]
  · simp [BothExpressions]

/-- Negative direct-spec witness: a mismatching symbol pair has no spec
derivation, independently of either executable. -/
example (out : Bindings) :
    ¬Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      (.symbol "a") (.symbol "b") out :=
  Spec.Match.Merge.symbol_mismatch_not_match (by decide) out

/-! ## Compound completeness reduced to direct declarative merge -/

/-- Structural variable disjointness for two atom lists. -/
def AtomListsVarsDisjoint (left right : List Atom) : Prop :=
  ∀ name,
    name ∈ ((encodeModelAtoms left).map Metta.Atom.vars).flatten →
      name ∉ ((encodeModelAtoms right).map Metta.Atom.vars).flatten

theorem varsDisjoint_expression_iff {left right : List Atom} :
    VarsDisjoint (.expression left) (.expression right) ↔
      AtomListsVarsDisjoint left right := by
  simp [VarsDisjoint, AtomListsVarsDisjoint, encodeModelAtom,
    Metta.Atom.vars]

theorem AtomListsVarsDisjoint.head
    {left right : Atom} {lefts rights : List Atom}
    (h : AtomListsVarsDisjoint (left :: lefts) (right :: rights)) :
    VarsDisjoint left right := by
  intro name hleft hright
  exact h name
    (by simp [encodeModelAtoms, hleft])
    (by simp [encodeModelAtoms, hright])

theorem AtomListsVarsDisjoint.tail
    {left right : Atom} {lefts rights : List Atom}
    (h : AtomListsVarsDisjoint (left :: lefts) (right :: rights)) :
    AtomListsVarsDisjoint lefts rights := by
  intro name hleft hright
  exact h name
    (by simp [encodeModelAtoms, hleft])
    (by simp [encodeModelAtoms, hright])

/-- LeaTTa's seeded list matcher distributes over an arbitrary accumulator.
This is an internal view of LeaTTa alone; it mentions no HE executable. -/
private theorem directMatchAll_flatMap_acc
    (patterns queries : List Metta.Atom) {α : Type} (acc : List α)
    (f : α → List Metta.Bindings) :
    Metta.matchAll none (acc.flatMap f) patterns queries =
      acc.flatMap (fun seed =>
        Metta.matchAll none (f seed) patterns queries) := by
  induction patterns generalizing queries acc f with
  | nil =>
      cases queries <;> simp [Metta.matchAll]
  | cons pattern patterns ih =>
      cases queries with
      | nil => simp [Metta.matchAll]
      | cons query queries =>
          simp only [Metta.matchAll]
          rw [List.flatMap_assoc]
          simpa using ih queries acc
            (fun seed =>
              (f seed).flatMap fun current =>
                ((Metta.matchAtomsWith none pattern query).filter
                  (fun bindings => !bindings.hasLoop)).flatMap fun matched =>
                  Metta.Bindings.merge current matched)

/-- A successful singleton-seed list match remains successful when that seed
is selected from a larger accumulator. -/
theorem mem_matchAll_of_mem_seed
    {patterns queries : List Metta.Atom}
    {seeds : List Metta.Bindings} {seed out : Metta.Bindings}
    (hseed : seed ∈ seeds)
    (hout : out ∈ Metta.matchAll none [seed] patterns queries) :
    out ∈ Metta.matchAll none seeds patterns queries := by
  have hseedwise :
      Metta.matchAll none seeds patterns queries =
        seeds.flatMap (fun candidate =>
          Metta.matchAll none [candidate] patterns queries) := by
    simpa using
      (directMatchAll_flatMap_acc patterns queries seeds
        (fun candidate => [candidate]))
  rw [hseedwise]
  exact List.mem_flatMap.mpr ⟨seed, hseed, hout⟩

/-- The direct merge-completeness base case: the declarative empty-right merge
is realized by LeaTTa's empty-right merge with the settled congruence unchanged. -/
theorem specMerge_empty_right_complete
    {specLeft specOut : Bindings} {leaLeft : Metta.Bindings}
    (hmerge : Spec.Match.Merge.MergeRel
      Spec.Match.Merge.equalityGroundedSemantic
      specLeft Bindings.empty specOut)
    (hleft : LeaBindingCongruence specLeft leaLeft) :
    ∃ leaOut,
      leaOut ∈ Metta.Bindings.merge leaLeft Metta.Bindings.empty ∧
        LeaBindingCongruence specOut leaOut := by
  have hout := Spec.Match.Merge.mergeRel_empty_right_eq hmerge
  subst specOut
  exact ⟨leaLeft, by simp [Metta.Bindings.merge, Metta.Bindings.empty], hleft⟩

/-! The shared six-relation induction exposes both matcher and merger roots. -/
/-- The matcher-output invariant in the direct conformance development is the
non-variable assignment predicate consumed by the canonical spec model. -/
theorem specMatch_modelAssignmentsNonVariable
    {query pattern : Atom} {out : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic query pattern out) :
    Spec.Match.ModelTheory.AssignmentsNonVariable out := by
  have hnonvariable := specMatch_assignmentsNonVariable hmatch
  intro key value hassignment
  cases value with
  | symbol symbol => rfl
  | var target => exact (hnonvariable key target hassignment).elim
  | grounded grounded => rfl
  | expression atoms => rfl

/-- Admissibility is an explicit conclusion of every spec match constructor. -/
theorem specMatch_semanticLoopFree
    {query pattern : Atom} {out : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic query pattern out) :
    Spec.Match.Merge.SemanticLoopFree out := by
  cases hmatch <;> assumption

/-- Every non-expression spec match is already in the conflict-free guarded
path fragment.  This packages all leaf constructors as the base case for the
remaining recursive match/merge proof. -/
theorem specLeafMatch_pathReconciled
    {query pattern : Atom} {out : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic query pattern out)
    (hleaf : ¬BothExpressions query pattern) :
    Spec.Match.StructuralModel.ClassAssignmentsPathReconciled out := by
  apply Spec.Match.StructuralModel.pathReconciled_of_subsingleton_classAssignments
    (specMatch_modelAssignmentsNonVariable hmatch)
  apply Spec.Match.StructuralModel.classAssignments_subsingleton_of_assignments_unique
  intro left hleft right hright
  cases hmatch with
  | symSym symbol hadmissible =>
      simp [Bindings.empty] at hleft
  | varVar leftName rightName hadmissible =>
      simp [Bindings.empty, Bindings.addEquality] at hleft
  | varNonVar hnonvariable hadmissible =>
      rename_i varName
      have hleftEq : left = (varName, pattern) := by
        simpa [Bindings.empty, Bindings.assign, Bindings.isBound,
          Bindings.lookup] using hleft
      have hrightEq : right = (varName, pattern) := by
        simpa [Bindings.empty, Bindings.assign, Bindings.isBound,
          Bindings.lookup] using hright
      exact hleftEq.trans hrightEq.symm
  | nonVarVar hnonvariable hadmissible =>
      rename_i varName
      have hleftEq : left = (varName, query) := by
        simpa [Bindings.empty, Bindings.assign, Bindings.isBound,
          Bindings.lookup] using hleft
      have hrightEq : right = (varName, query) := by
        simpa [Bindings.empty, Bindings.assign, Bindings.isBound,
          Bindings.lookup] using hright
      exact hleftEq.trans hrightEq.symm
  | @expression lefts rights result hitems hadmissible =>
      exact (hleaf ⟨lefts, rights, rfl, rfl⟩).elim
  | @groundedLeftCustom grounded right out hright hcustom hground
      hadmissible =>
      rcases hground with ⟨hrightEq, houtEq⟩
      rw [houtEq] at hleft
      simp [Bindings.empty] at hleft
  | @groundedRightCustom left grounded out hleftNonvar
      hleftNoCustom hcustom hground hadmissible =>
      rcases hground with ⟨hleftEq, houtEq⟩
      rw [houtEq] at hleft
      simp [Bindings.empty] at hleft
  | @groundedFallback leftGround rightGround hleftNoCustom
      hrightNoCustom hadmissible =>
      exact (hleftNoCustom (by
        simp [Spec.Match.Merge.equalityGroundedSemantic])).elim

/-- General direct completeness of spec matching, reduced to two genuine
operation-level obligations: realize a *declarative* spec merge between two
already-congruent LeaTTa accumulators, and prove that a congruent raw LeaTTa
candidate passes the public semantic loop filter.  Neither hypothesis mentions
an HE executable matcher or merger.  They remain explicit until the direct
spec-merge induction and raw-admissibility theorem are discharged. -/
theorem specMatch_complete_of_directMerge
    (hmerge : ∀ {specLeft specRight specOut : Bindings}
        {leaLeft leaRight : Metta.Bindings},
      Spec.Match.Merge.MergeRel
          Spec.Match.Merge.equalityGroundedSemantic
          specLeft specRight specOut →
        HEAssignmentsNonVariable specLeft →
          HEAssignmentsNonVariable specRight →
            LeaBindingCongruence specLeft leaLeft →
              LeaBindingCongruence specRight leaRight →
            ∃ leaOut,
              leaOut ∈ Metta.Bindings.merge leaLeft leaRight ∧
                LeaBindingCongruence specOut leaOut ∧
                  HEAssignmentsNonVariable specOut)
    (hrawAcyclic : ∀ {queries patterns : List Atom}
        {specOut : Bindings}
        {leaOut : Metta.Bindings},
      Spec.Match.Merge.MatchListAccRel
          Spec.Match.Merge.equalityGroundedSemantic
          queries patterns Bindings.empty specOut →
        leaOut ∈ Metta.matchAll none [Metta.Bindings.empty]
          (encodeModelAtoms patterns) (encodeModelAtoms queries) →
        LeaBindingCongruence specOut leaOut →
          leaOut.hasLoop = false) :
    ∀ {query pattern : Atom} {specOut : Bindings},
      Spec.Match.Merge.MatchRel
          Spec.Match.Merge.equalityGroundedSemantic
          query pattern specOut →
        VarsDisjoint query pattern →
          ∃ leaOut,
            leaOut ∈ Metta.matchAtoms
              (encodeModelAtom pattern) (encodeModelAtom query) ∧
              LeaBindingCongruence specOut leaOut := by
  intro query pattern specOut hmatch
  apply Spec.Match.Merge.MatchRel.rec
    (motive_1 := fun query pattern specOut _ =>
      VarsDisjoint query pattern →
        ∃ leaOut,
          leaOut ∈ Metta.matchAtoms
            (encodeModelAtom pattern) (encodeModelAtom query) ∧
          LeaBindingCongruence specOut leaOut)
    (motive_2 := fun queries patterns specSeed specOut _ =>
      AtomListsVarsDisjoint queries patterns →
        HEAssignmentsNonVariable specSeed →
        ∀ {leaSeed : Metta.Bindings},
          LeaBindingCongruence specSeed leaSeed →
            ∃ leaOut,
              leaOut ∈ Metta.matchAll none [leaSeed]
                (encodeModelAtoms patterns) (encodeModelAtoms queries) ∧
              LeaBindingCongruence specOut leaOut ∧
                HEAssignmentsNonVariable specOut)
    (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (t := hmatch)
  next =>
      intro symbol hadmissible hdisjoint
      exact specLeafMatch_complete
        (.symSym symbol hadmissible) hdisjoint (by simp [BothExpressions])
  next =>
      intro left right hadmissible hdisjoint
      exact specLeafMatch_complete
        (.varVar left right hadmissible) hdisjoint (by simp [BothExpressions])
  next =>
      intro varName value hnonvar hadmissible hdisjoint
      exact specLeafMatch_complete
        (.varNonVar hnonvar hadmissible) hdisjoint
        (by simp [BothExpressions])
  next =>
      intro value varName hnonvar hadmissible hdisjoint
      exact specLeafMatch_complete
        (.nonVarVar hnonvar hadmissible) hdisjoint
        (by simp [BothExpressions])
  next =>
      intro queries patterns out hitems hadmissible ih hdisjoint
      obtain ⟨leaOut, hlea, hcongruence, _hnonvar⟩ :=
        ih (varsDisjoint_expression_iff.mp hdisjoint)
          (by simp [HEAssignmentsNonVariable, Bindings.empty])
          LeaBindingCongruence.empty
      refine ⟨leaOut, ?_, hcongruence⟩
      have hraw : leaOut ∈ Metta.matchAtomsWith none
          (encodeModelAtom (.expression patterns))
          (encodeModelAtom (.expression queries)) := by
        simpa [Metta.matchAtomsWith, encodeModelAtom,
          Metta.Bindings.empty] using hlea
      have hloop := hrawAcyclic hitems hlea hcongruence
      simpa [Metta.matchAtoms] using And.intro hraw hloop
  next =>
      intro grounded right out hright hcustom hground hadmissible hdisjoint
      exact specLeafMatch_complete
        (.groundedLeftCustom hright hcustom hground hadmissible)
        hdisjoint (by simp [BothExpressions])
  next =>
      intro left grounded out hleft hleftNoCustom hcustom hground
        hadmissible hdisjoint
      exact specLeafMatch_complete
        (.groundedRightCustom hleft hleftNoCustom hcustom hground hadmissible)
        hdisjoint (by simp [BothExpressions])
  next =>
      intro left right hleft hright hadmissible hdisjoint
      exact specLeafMatch_complete
        (.groundedFallback hleft hright hadmissible)
        hdisjoint (by simp [BothExpressions])
  next =>
      intro specSeed hdisjoint hseedNonvar leaSeed hseed
      exact ⟨leaSeed, by simp [Metta.matchAll], hseed, hseedNonvar⟩
  next =>
      intro query pattern queries patterns specSeed specMatched specNext
        specOut hhead hmergeRel htail ihHead ihMerge ihTail
        hdisjoint hseedNonvar leaSeed hseed
      obtain ⟨leaMatched, hleaMatched, hmatchedCongruence⟩ :=
        ihHead hdisjoint.head
      have hmatchedNonvar := specMatch_assignmentsNonVariable hhead
      obtain ⟨leaNext, hleaNext, hnextCongruence, hnextNonvar⟩ :=
        hmerge hmergeRel hseedNonvar hmatchedNonvar
          hseed hmatchedCongruence
      obtain ⟨leaOut, hleaOut, houtCongruence, houtNonvar⟩ :=
        ihTail hdisjoint.tail hnextNonvar hnextCongruence
      refine ⟨leaOut, ?_, houtCongruence, houtNonvar⟩
      have hnextAccumulator : leaNext ∈
          [leaSeed].flatMap (fun current =>
            ((Metta.matchAtomsWith none (encodeModelAtom pattern)
              (encodeModelAtom query)).filter
                (fun bindings => !bindings.hasLoop)).flatMap (fun matched =>
                Metta.Bindings.merge current matched)) := by
        simp only [List.flatMap_singleton, List.mem_flatMap]
        exact ⟨leaMatched, (by
          simpa [Metta.matchAtoms] using hleaMatched), hleaNext⟩
      have hlifted := mem_matchAll_of_mem_seed hnextAccumulator hleaOut
      simpa only [encodeModelAtoms, Metta.matchAll] using hlifted
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial

/-! ## Observational completeness through one common valuation -/

/-- A legal leaf can share a variable only through the reflexive
variable/variable case. A nonvariable self-occurrence is excluded by the
independent matcher's semantic loop premise. -/
private theorem specLeaf_disjoint_or_reflexive_variable
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic query pattern specOut)
    (hleaf : ¬BothExpressions query pattern) :
    VarsDisjoint query pattern ∨ ∃ name, query = .var name ∧ pattern = .var name := by
  cases hmatch with
  | symSym => exact Or.inl (by simp [VarsDisjoint, encodeModelAtom, Metta.Atom.vars])
  | varVar left right _ =>
      by_cases same : left = right
      · exact Or.inr ⟨left, rfl, by rw [same]⟩
      · exact Or.inl (by simpa [VarsDisjoint, encodeModelAtom, Metta.Atom.vars] using same)
  | @varNonVar name value nonvariable admissible =>
      apply Or.inl
      intro candidate left right
      have same : candidate = name := by simpa [encodeModelAtom, Metta.Atom.vars] using left
      subst candidate
      exact not_atomOccurs_self_of_single_assignment_semanticLoopFree admissible
        (atomOccurs_of_mem_translated_vars right)
  | @nonVarVar value name nonvariable admissible =>
      apply Or.inl
      intro candidate left right
      have same : candidate = name := by simpa [encodeModelAtom, Metta.Atom.vars] using right
      subst candidate
      exact not_atomOccurs_self_of_single_assignment_semanticLoopFree admissible
        (atomOccurs_of_mem_translated_vars left)
  | expression => exact (hleaf ⟨_, _, rfl, rfl⟩).elim
  | groundedLeftCustom => exact Or.inl (by simp [VarsDisjoint, encodeModelAtom, Metta.Atom.vars])
  | groundedRightCustom => exact Or.inl (by simp [VarsDisjoint, encodeModelAtom, Metta.Atom.vars])
  | groundedFallback => exact Or.inl (by simp [VarsDisjoint, encodeModelAtom, Metta.Atom.vars])

private theorem specLeafMatch_complete_satisfied
    {valuation : String → Metta.Atom}
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (hleaf : ¬BothExpressions query pattern)
    (hsatisfied : MettaEquationSatisfied valuation
      (encodeModelAtom query, encodeModelAtom pattern)) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSatisfied valuation leaOut ∧
          LeaBindingsNoFloat leaOut := by
  rcases specLeaf_disjoint_or_reflexive_variable hmatch hleaf with disjoint | ⟨name, rfl, rfl⟩
  · obtain ⟨leaOut, hlea, _hcongruence⟩ :=
      specLeafMatch_complete hmatch disjoint hleaf
    refine ⟨leaOut, hlea, ?_,
      leaMatchAtoms_result_noFloat
        (encodeModelAtom_noFloat pattern)
        (encodeModelAtom_noFloat query) hlea⟩
    apply (leaMatchAtoms_solution_iff valuation
      (encodeModelAtom_noFloat pattern)
      (encodeModelAtom_noFloat query) hlea).mpr
    simpa [MettaEquationSatisfied] using hsatisfied.symm
  · exact ⟨[], by simp [encodeModelAtom, Metta.matchAtoms, Metta.matchAtomsWith,
        Metta.Bindings.hasLoop, Metta.Bindings.vars],
      by simp [LeaBindingSatisfied], by simp [LeaBindingsNoFloat]⟩

/-- Any satisfiable spec match equation is realized directly by the default
repaired matcher, including shared variables and reflexive variable leaves.
The same mutual construction uses a common valuation for every actual merge;
its raw outputs pass the already-proved runtime loop filter. -/
theorem specMatch_complete_of_equation
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    {valuation : String → Metta.Atom}
    (hsatisfied : MettaEquationSatisfied valuation
      (encodeModelAtom query, encodeModelAtom pattern)) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSatisfied valuation leaOut ∧
          LeaBindingsNoFloat leaOut := by
  revert hsatisfied
  apply Spec.Match.Merge.MatchRel.rec
    (motive_1 := fun query pattern _ _ =>
        MettaEquationSatisfied valuation
            (encodeModelAtom query, encodeModelAtom pattern) →
          ∃ leaOut,
            leaOut ∈ Metta.matchAtoms
                (encodeModelAtom pattern) (encodeModelAtom query) ∧
              LeaBindingSatisfied valuation leaOut ∧
                LeaBindingsNoFloat leaOut)
    (motive_2 := fun queries patterns _ _ _ =>
        MettaAtomListsSatisfied valuation
          (encodeModelAtoms queries) (encodeModelAtoms patterns) →
        ∀ {leaSeed : Metta.Bindings},
          LeaBindingSatisfied valuation leaSeed →
          LeaBindingsNoFloat leaSeed →
            ∃ leaOut,
              leaOut ∈ Metta.matchAll none [leaSeed]
                (encodeModelAtoms patterns) (encodeModelAtoms queries) ∧
              LeaBindingSatisfied valuation leaOut ∧
                LeaBindingsNoFloat leaOut)
    (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (t := hmatch)
  next =>
      intro symbol hadmissible hsatisfied
      exact specLeafMatch_complete_satisfied
        (.symSym symbol hadmissible)
        (by simp [BothExpressions]) hsatisfied
  next =>
      intro left right hadmissible hsatisfied
      exact specLeafMatch_complete_satisfied
        (.varVar left right hadmissible)
        (by simp [BothExpressions]) hsatisfied
  next =>
      intro varName value hnonvar hadmissible hsatisfied
      exact specLeafMatch_complete_satisfied
        (.varNonVar hnonvar hadmissible)
        (by simp [BothExpressions]) hsatisfied
  next =>
      intro value varName hnonvar hadmissible hsatisfied
      exact specLeafMatch_complete_satisfied
        (.nonVarVar hnonvar hadmissible)
        (by simp [BothExpressions]) hsatisfied
  next =>
      intro queries patterns specOut hitems hadmissible ih
        hsatisfied
      have hlists : MettaAtomListsSatisfied valuation
          (encodeModelAtoms queries) (encodeModelAtoms patterns) := by
        simpa [MettaAtomListsSatisfied, MettaEquationSatisfied,
          applyClassSolution,
          encodeModelAtom] using hsatisfied
      obtain ⟨leaOut, hlea, hleaSatisfied, hleaNoFloat⟩ :=
        ih hlists
          (leaSeed := Metta.Bindings.empty)
          (by simp [LeaBindingSatisfied, Metta.Bindings.empty])
          (by simp [LeaBindingsNoFloat, Metta.Bindings.empty])
      refine ⟨leaOut, ?_, hleaSatisfied, hleaNoFloat⟩
      have hraw : leaOut ∈ Metta.matchAtomsWith none
          (encodeModelAtom (.expression patterns))
          (encodeModelAtom (.expression queries)) := by
        simpa [Metta.matchAtomsWith, encodeModelAtom,
          Metta.Bindings.empty] using hlea
      have hloop := leaMatchAll_empty_hasLoop_false_of_satisfied hlea hleaSatisfied
      simpa [Metta.matchAtoms] using And.intro hraw hloop
  next =>
      intro grounded right out hright hcustom hground hadmissible
        hsatisfied
      exact specLeafMatch_complete_satisfied
        (.groundedLeftCustom hright hcustom hground hadmissible)
        (by simp [BothExpressions]) hsatisfied
  next =>
      intro left grounded out hleft hleftNoCustom hcustom hground
        hadmissible hsatisfied
      exact specLeafMatch_complete_satisfied
        (.groundedRightCustom hleft hleftNoCustom hcustom hground hadmissible)
        (by simp [BothExpressions]) hsatisfied
  next =>
      intro left right hleft hright hadmissible hsatisfied
      exact specLeafMatch_complete_satisfied
        (.groundedFallback hleft hright hadmissible)
        (by simp [BothExpressions]) hsatisfied
  next =>
      intro specSeed hlists leaSeed hseedSatisfied hseedNoFloat
      exact ⟨leaSeed, by simp [Metta.matchAll],
        hseedSatisfied, hseedNoFloat⟩
  next =>
      intro query pattern queries patterns specSeed specMatched specNext
        specOut hhead hmergeRel htail ihHead ihMerge ihTail
        hlists leaSeed hseedSatisfied hseedNoFloat
      have hlistParts :
          MettaEquationSatisfied valuation
              (encodeModelAtom query, encodeModelAtom pattern) ∧
            MettaAtomListsSatisfied valuation
              (encodeModelAtoms queries) (encodeModelAtoms patterns) := by
        simpa [MettaAtomListsSatisfied, MettaEquationSatisfied] using hlists
      obtain ⟨leaMatched, hleaMatched, hmatchedSatisfied,
          hmatchedNoFloat⟩ :=
        ihHead hlistParts.1
      obtain ⟨leaNext, hleaNext, hnextSatisfied, hnextNoFloat⟩ :=
        merge_exists_of_satisfied hseedNoFloat hmatchedNoFloat
          hseedSatisfied hmatchedSatisfied
      obtain ⟨leaOut, hleaOut, houtSatisfied, houtNoFloat⟩ :=
        ihTail hlistParts.2 hnextSatisfied hnextNoFloat
      refine ⟨leaOut, ?_, houtSatisfied, houtNoFloat⟩
      have hnextAccumulator : leaNext ∈
          [leaSeed].flatMap (fun current =>
            ((Metta.matchAtomsWith none (encodeModelAtom pattern)
              (encodeModelAtom query)).filter
                (fun bindings => !bindings.hasLoop)).flatMap (fun matched =>
                Metta.Bindings.merge current matched)) := by
        simp only [List.flatMap_singleton, List.mem_flatMap]
        exact ⟨leaMatched, (by
          simpa [Metta.matchAtoms] using hleaMatched), hleaNext⟩
      have hlifted := mem_matchAll_of_mem_seed hnextAccumulator hleaOut
      simpa only [encodeModelAtoms, Metta.matchAll] using hlifted
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial
  next => intros; trivial

/-- The former standardized-apart API follows from unrestricted semantic
completeness. Its historical local loop contract remains source compatible. -/
theorem specMatch_complete_of_satisfied
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (_hdisjoint : VarsDisjoint query pattern)
    {valuation : String → Metta.Atom}
    (_hrawAcyclic : ∀ {patterns queries : List Metta.Atom}
        {out : Metta.Bindings},
      out ∈ Metta.matchAll none [Metta.Bindings.empty]
          patterns queries →
        LeaBindingSatisfied valuation out →
          out.hasLoop = false)
    (hsatisfied : MettaEquationSatisfied valuation
      (encodeModelAtom query, encodeModelAtom pattern)) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSatisfied valuation leaOut ∧
          LeaBindingsNoFloat leaOut := by
  exact specMatch_complete_of_equation hmatch hsatisfied

/-- Extensional completeness of repaired LeaTTa for every satisfiable spec
match derivation.  The comparison is exactly equality of binding solution
theories, so arbitrary constraint order and reconciliation chronology are not
observable in the statement.  Raw matcher candidates pass the public loop
filter by the exact structural resolver-budget theorem. -/
theorem specMatch_observational_complete_of_satisfiable
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (hdisjoint : VarsDisjoint query pattern)
    (hsatisfiable : ∃ valuation : String → Metta.Atom,
      MettaEquationSatisfied valuation
        (encodeModelAtom query, encodeModelAtom pattern)) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSolutionTheoryEquiv specOut leaOut := by
  obtain ⟨valuation, hsatisfied⟩ := hsatisfiable
  obtain ⟨leaOut, hlea, _hleaSatisfied, _hleaNoFloat⟩ :=
    specMatch_complete_of_satisfied hmatch hdisjoint
      (fun hout hsolution =>
        leaMatchAll_empty_hasLoop_false_of_satisfied hout hsolution)
      hsatisfied
  exact ⟨leaOut, hlea,
    specMatch_leaMatch_solutionTheoryEquiv
      hmatch hlea⟩

/-- Reconciliation coherence supplies the spec-side model required for direct
completeness.  Its canonical most-general solution then feeds the LeaTTa
realization theorem. -/
theorem specMatch_observational_complete_of_classCoherent
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (hdisjoint : VarsDisjoint query pattern)
    (hcoherent : Spec.Match.ModelTheory.CanonicalClassCoherent specOut
      (specMatch_semanticLoopFree hmatch)
      (specMatch_modelAssignmentsNonVariable hmatch)) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSolutionTheoryEquiv specOut leaOut := by
  let valuation := Spec.Match.ModelTheory.canonicalValuation specOut
    (specMatch_semanticLoopFree hmatch)
    (specMatch_modelAssignmentsNonVariable hmatch)
  have hbindings : HEBindingSatisfied valuation specOut :=
    Spec.Match.ModelTheory.canonicalValuation_satisfies_of_classCoherent
      (specMatch_semanticLoopFree hmatch)
      (specMatch_modelAssignmentsNonVariable hmatch) hcoherent
  have hequation : MettaEquationSatisfied valuation
      (encodeModelAtom query, encodeModelAtom pattern) := by
    exact (Spec.Match.SolutionTheory.matchRel_solution_iff
      hmatch valuation).mp hbindings
  exact specMatch_observational_complete_of_satisfiable
    hmatch hdisjoint ⟨valuation, hequation⟩

/-- Direct completeness of repaired LeaTTa against the executable-independent
spec matcher relation.  Reconciliation provenance is discharged internally:
every successful spec derivation has the canonical model constructed by
`Spec.Match.StructuralModel.specMatch_has_model`. -/
theorem specMatch_observational_complete_unrestricted
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSolutionTheoryEquiv specOut leaOut := by
  obtain ⟨valuation, hbindings⟩ :=
    Spec.Match.StructuralModel.specMatch_has_model hmatch
      (specMatch_semanticLoopFree hmatch)
      (specMatch_modelAssignmentsNonVariable hmatch)
  have hequation : MettaEquationSatisfied valuation
      (encodeModelAtom query, encodeModelAtom pattern) :=
    (Spec.Match.SolutionTheory.matchRel_solution_iff
      hmatch valuation).mp hbindings
  obtain ⟨leaOut, member, _, _⟩ := specMatch_complete_of_equation hmatch hequation
  exact ⟨leaOut, member, specMatch_leaMatch_solutionTheoryEquiv
    hmatch member⟩

/-- Preserve the standardized-apart API as a projection of the general law. -/
theorem specMatch_observational_complete
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (_hdisjoint : VarsDisjoint query pattern) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSolutionTheoryEquiv specOut leaOut := by
  exact specMatch_observational_complete_unrestricted hmatch

/-- A derivation-produced rooted reconciliation certificate is the direct
syntactic premise for spec-to-LeaTTa completeness.  Unlike bare
satisfiability or loop freedom, it records the common class value selected by
recursive reconciliation and therefore excludes incompatible acyclic binding
records. -/
theorem specMatch_observational_complete_of_structurallyRooted
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (hdisjoint : VarsDisjoint query pattern)
    (hrooted : Spec.Match.StructuralModel.ClassAssignmentsStructurallyRooted
      specOut) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSolutionTheoryEquiv specOut leaOut := by
  apply specMatch_observational_complete_of_classCoherent hmatch hdisjoint
  exact Spec.Match.StructuralModel.canonicalClassCoherent_of_structurallyRooted
    (specMatch_semanticLoopFree hmatch)
    (specMatch_modelAssignmentsNonVariable hmatch) hrooted

/-- The directional reconciliation certificate is the general direct
completeness boundary: it supports recursively replaced assignments while
remaining strong enough to construct the canonical spec model. -/
theorem specMatch_observational_complete_of_reconciled
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (hdisjoint : VarsDisjoint query pattern)
    (hreconciled : Spec.Match.StructuralModel.ClassAssignmentsReconciled
      specOut) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSolutionTheoryEquiv specOut leaOut := by
  apply specMatch_observational_complete_of_classCoherent hmatch hdisjoint
  exact Spec.Match.StructuralModel.canonicalClassCoherent_of_reconciled
    (specMatch_semanticLoopFree hmatch)
    (specMatch_modelAssignmentsNonVariable hmatch) hreconciled

/-- Guarded reconciliation paths are the compositional direct-completeness
boundary.  Every intermediate equation is constrained to dependency classes
strictly below the ambient class, so recursive merge-back may compose paths
without admitting the current-class bridge refuted by the negative oracle. -/
theorem specMatch_observational_complete_of_pathReconciled
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (hdisjoint : VarsDisjoint query pattern)
    (hreconciled :
      Spec.Match.StructuralModel.ClassAssignmentsPathReconciled specOut) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSolutionTheoryEquiv specOut leaOut := by
  apply specMatch_observational_complete_of_classCoherent hmatch hdisjoint
  exact Spec.Match.StructuralModel.canonicalClassCoherent_of_pathReconciled
    (specMatch_semanticLoopFree hmatch)
    (specMatch_modelAssignmentsNonVariable hmatch) hreconciled

/-- Closed conflict-free spec fragment: if every final equality class carries
at most one assignment, spec-side model existence is unconditional. -/
theorem specMatch_observational_complete_of_subsingleton_classAssignments
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (hdisjoint : VarsDisjoint query pattern)
    (hsubsingleton : ∀ source :
        Spec.Match.ModelTheory.DependencyNode specOut,
      Subsingleton
        (Spec.Match.ModelTheory.ClassAssignment specOut source.1)) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSolutionTheoryEquiv specOut leaOut := by
  apply specMatch_observational_complete_of_classCoherent hmatch hdisjoint
  exact Spec.Match.ModelTheory.canonicalClassCoherent_of_subsingleton_classAssignments
    (specMatch_semanticLoopFree hmatch)
    (specMatch_modelAssignmentsNonVariable hmatch) hsubsingleton

/-- Independent Robinson certificate route to spec-side model existence.
Translating a successful spec match derivation into `UnifyDerives` supplies
the model. -/
theorem specMatch_observational_complete_of_unifyDerives
    {query pattern : Atom} {specOut : Bindings}
    (hmatch : Spec.Match.Merge.MatchRel
      Spec.Match.Merge.equalityGroundedSemantic
      query pattern specOut)
    (hdisjoint : VarsDisjoint query pattern)
    (hderives : Mettapedia.Logic.LP.UnifyDerives
      (Spec.Match.LPBridge.bindingEquations specOut)) :
    ∃ leaOut,
      leaOut ∈ Metta.matchAtoms
          (encodeModelAtom pattern) (encodeModelAtom query) ∧
        LeaBindingSolutionTheoryEquiv specOut leaOut := by
  obtain ⟨valuation, hbindings⟩ :=
    Spec.Match.LPBridge.has_model_of_unifyDerives hderives
  have hequation : MettaEquationSatisfied valuation
      (encodeModelAtom query, encodeModelAtom pattern) :=
    (Spec.Match.SolutionTheory.matchRel_solution_iff
      hmatch valuation).mp hbindings
  exact specMatch_observational_complete_of_satisfiable
    hmatch hdisjoint ⟨valuation, hequation⟩

end Mettapedia.Languages.MeTTa.HE.LeaTTaSpecConformance

end
