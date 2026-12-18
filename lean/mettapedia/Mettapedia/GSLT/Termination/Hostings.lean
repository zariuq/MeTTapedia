module

public import Mettapedia.GSLT.Termination.Transfer
public import Mettapedia.GSLT.Compilation.Hosting.Soup.DerivedRho
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay
public import Mettapedia.GSLT.Core.NonemptyColimits

/-!
# Termination of the compiled hostings

* **Every weak correspondence is termination exact** (`WeakCorrespondenceExactness.terminationExact`).
  Its potential is a ranked readback with natural-number values, and its implementation blocks
  (silent steps followed by one observed step) are nonempty. Weak and strong normalization and
  divergence are then preserved and reflected at every related pair. This covers the compiled
  program of every admissible soup presentation (`soupHosting_terminationExact`) and the program
  derived from the reflective calculus (`rhoDerivedHosting_terminationExact`): a class of the
  reflective calculus, modulo its equations, may terminate, must terminate or diverges exactly
  when its derived compiled program does, from any state that hosts it, and every class is hosted
  (`rho_termination_iff`).
* **The checked replay machine of the compiled closed reflective calculus** commits one listed
  communication at a time (`acceptCorrespondence`). It moves in lock-step with the source: the
  exposure of parallel components happens inside `accept`, so no step is silent and the rank is
  constantly zero; no rank argument is exercised here. The listed pairs are exactly the committed
  choices (`committed_iff_listed`): the search for the next commitment scans a finite list, and a
  pair outside it is never a step. The machine is termination exact for the source processes
  (`acceptCorrespondence_terminationExact`), and a replay reaches a state with an empty list
  exactly when the process may terminate (`replay_quiescent_iff`).
* **Path observations are blind to termination** (`closure_diverges`): in the reflexive-transitive
  closure every state diverges and none may terminate. Nonempty paths keep all three properties
  (`positive_stronglyNormalizing_iff`, `positive_weaklyNormalizing_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Hostings

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Compilation.Hosting.Soup
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Relation (ReflTransGen TransGen)

universe uA uB

/-! ## Weak correspondences -/

namespace WeakCorrespondenceExactness

variable {A : GSLT.{uA}} {B : GSLT.{uB}} (C : WeakCorrespondence A B)

/-- The potential of a weak correspondence is a ranked readback with natural-number values. -/
theorem rankedReadback : RankedReadback C.toCorrespondence.toOperationalReadback C.potential := by
  intro a t t' related step
  rcases C.readStep related step with silent | ⟨b, sourceStep, there, _⟩
  · exact .inl silent
  · exact .inr ⟨b, sourceStep, there⟩

/-- Silent steps followed by one observed step form a nonempty block. -/
theorem positive : PositiveImplementation C.toCorrespondence.related := by
  intro a b t related step
  obtain ⟨t₁, t₂, silentPath, last, there, _⟩ := C.forward related step
  have before : ReflTransGen B.Step t t₁ := by
    clear last there
    induction silentPath with
    | refl => exact .refl
    | tail _ silent ih => exact ih.tail silent.1
  exact ⟨t₂, Relation.TransGen.tail' before last, there⟩

/-- **Every weak correspondence is termination exact.** -/
theorem terminationExact : TerminationExact C.related :=
  terminationExact_of_ranked C.toCorrespondence (positive C) (rankedReadback C)

end WeakCorrespondenceExactness

/-- **The compiled program of every admissible soup presentation is termination exact.** -/
theorem soupHosting_terminationExact {S : Mettapedia.OSLF.Binding.Signature} (P : Presentation S)
    (admissible : P.Admissible) : TerminationExact (soupHosting P admissible).related :=
  WeakCorrespondenceExactness.terminationExact _

/-- **Every source state of an admissible soup presentation is hosted**, with the termination
behaviour of its hosting state. -/
theorem soupHosting_termination_iff {S : Mettapedia.OSLF.Binding.Signature} (P : Presentation S)
    (admissible : P.Admissible) (a : (soupSource P).Term) :
    ∃ t, (soupHosting P admissible).related a t ∧
      (WeaklyNormalizing (soupSource P) a ↔ WeaklyNormalizing (soupTarget P) t) ∧
      (StronglyNormalizing (soupSource P) a ↔ StronglyNormalizing (soupTarget P) t) ∧
      (Diverges (soupSource P) a ↔ Diverges (soupTarget P) t) := by
  obtain ⟨t, hosted⟩ := hosts_every_state P admissible a
  have exact := soupHosting_terminationExact P admissible
  exact ⟨t, hosted, exact.weak hosted, exact.strong hosted, exact.diverges_iff hosted⟩

/-- **The program derived from the reflective calculus is termination exact.** -/
theorem rhoDerivedHosting_terminationExact : TerminationExact rhoDerivedHosting.related :=
  WeakCorrespondenceExactness.terminationExact _

/-- **Every class of the reflective calculus is hosted, and its termination is that of its
derived compiled program.** -/
theorem rho_termination_iff (a : rhoSource.Term) :
    ∃ t, rhoDerivedHosting.related a t ∧
      (WeaklyNormalizing rhoSource a ↔ WeaklyNormalizing rhoDerivedTarget t) ∧
      (StronglyNormalizing rhoSource a ↔ StronglyNormalizing rhoDerivedTarget t) ∧
      (Diverges rhoSource a ↔ Diverges rhoDerivedTarget t) := by
  obtain ⟨t, hosted⟩ := derived_hosts_every_class a
  exact ⟨t, hosted, rhoDerivedHosting_terminationExact.weak hosted,
    rhoDerivedHosting_terminationExact.strong hosted,
    rhoDerivedHosting_terminationExact.diverges_iff hosted⟩

/-! ## The checked replay machine -/

namespace Replay

open Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT (RhoProcess rhoLanguageDefGSLT
  rhoProcessEquations)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

/-- The committed steps of the checked replay machine: accepting one listed communication, with
the administration that prepares the next state. -/
abbrev acceptMachine : GSLT := equalityGSLT Prepared (fun x y => ∃ ij, accept x ij = some y)

/-- **Committed choices are exactly the listed pairs.** -/
theorem committed_iff_listed (x : Prepared) (ij : ℕ × ℕ) :
    (∃ y, accept x ij = some y) ↔ ij ∈ x.val.communications :=
  ⟨fun ⟨_, accepted⟩ => accept_listed accepted, accept_total⟩

/-- **The replay machine corresponds to the reflective calculus**, one commitment per source step. -/
def acceptCorrespondence : OperationalCorrespondence rhoLanguageDefGSLT acceptMachine where
  related P x := RepresentsHere x.val P
  readStep := by
    rintro P x y represented ⟨ij, accepted⟩
    obtain ⟨Q, there⟩ := y.property.2
    exact .inr ⟨Q, (accept_iff x represented Q).mpr ⟨ij, accept_listed accepted, y, accepted, there⟩,
      there⟩
  forward := by
    intro P Q x represented step
    obtain ⟨ij, _, y, accepted, there⟩ := (accept_iff x represented Q).mp step
    exact ⟨y, ⟨.cons ⟨⟨ij, accepted⟩⟩ (.refl y)⟩, there⟩

theorem acceptCorrespondence_positive : PositiveImplementation acceptCorrespondence.related := by
  intro P Q x represented step
  obtain ⟨ij, _, y, accepted, there⟩ := (accept_iff x represented Q).mp step
  exact ⟨y, .single ⟨ij, accepted⟩, there⟩

/-- Every commitment reads back as a source step: no administration is visible at this level. -/
theorem acceptCorrespondence_ranked :
    RankedReadback acceptCorrespondence.toOperationalReadback (fun _ _ => (0 : ℕ)) := by
  rintro P x y represented ⟨ij, accepted⟩
  obtain ⟨Q, there⟩ := y.property.2
  exact .inr ⟨Q, (accept_iff x represented Q).mpr ⟨ij, accept_listed accepted, y, accepted, there⟩,
    there⟩

/-- **The replay machine is termination exact for the source processes.** -/
theorem acceptCorrespondence_terminationExact : TerminationExact acceptCorrespondence.related :=
  terminationExact_of_ranked acceptCorrespondence acceptCorrespondence_positive
    acceptCorrespondence_ranked

/-- **A replay reaches an exhausted catalogue exactly when the process may terminate.** -/
theorem replay_quiescent_iff (x : Prepared) {P : RhoProcess} (here : RepresentsHere x.val P) :
    (∃ path y, replay x path = some y ∧ y.val.communications = []) ↔
      WeaklyNormalizing rhoLanguageDefGSLT P := by
  constructor
  · rintro ⟨path, y, ran, empty⟩
    obtain ⟨Q, there⟩ := y.property.2
    obtain ⟨T, steps, equal⟩ := (replay_iff x here Q).mp ⟨path, y, ran, _, there⟩
    have stuckQ := (quiescent_iff y there).mp empty
    refine ⟨T, multiStep_of_reflTransGen steps, ?_⟩
    rintro ⟨T', step⟩
    obtain ⟨Q', stepQ, _⟩ := rhoLanguageDefGSLT.rewrites_resp_left equal step
    exact stuckQ ⟨Q', stepQ⟩
  · rintro ⟨T, path, normal⟩
    obtain ⟨route, y, ran, there⟩ := (replay_iff x here T).mpr
      ⟨T, reflTransGen_of_multiStep path, rhoProcessEquations.iseqv.refl T⟩
    exact ⟨route, y, ran, (quiescent_iff y (RhoCompiledReplay.represented there)).mpr normal⟩

section Hosts

open Mettapedia.GSLT.Readers.Rho.Record
open Mettapedia.GSLT.Readers.TreeCheck
open Mettapedia.OSLF.MeTTaIL.DerivedPresentationSyntax

/-- **Every checked closed plain process has a replay state.** -/
theorem accept_hosts (p : RProc) (plain : p.plain = true) (tree : Tree)
    (checked : check G "rho_item" p.toks tree = true)
    (bound : p.namesIn FreeSortContext.empty []) :
    ∃ x, acceptCorrespondence.related (Execution.closedProcess p bound) x := by
  obtain ⟨start, ok⟩ := (begin_iff p plain tree).mpr ⟨checked, bound⟩
  exact ⟨start, begin_represents p plain bound tree ok⟩

theorem accept_termination_iff (p : RProc) (plain : p.plain = true) (tree : Tree)
    (checked : check G "rho_item" p.toks tree = true)
    (bound : p.namesIn FreeSortContext.empty []) :
    ∃ x, acceptCorrespondence.related (Execution.closedProcess p bound) x ∧
      (WeaklyNormalizing rhoLanguageDefGSLT (Execution.closedProcess p bound) ↔
        WeaklyNormalizing acceptMachine x) ∧
      (StronglyNormalizing rhoLanguageDefGSLT (Execution.closedProcess p bound) ↔
        StronglyNormalizing acceptMachine x) := by
  obtain ⟨x, hosted⟩ := accept_hosts p plain tree checked bound
  exact ⟨x, hosted, acceptCorrespondence_terminationExact.weak hosted,
    acceptCorrespondence_terminationExact.strong hosted⟩

end Hosts

end Replay

/-! ## Path observations -/

/-- **Path observations are blind to termination**: the closure steps from every state to itself. -/
theorem closure_diverges (S : GSLT.{uA}) (x : S.Term) :
    Diverges S.closure x ∧ ¬ WeaklyNormalizing S.closure x :=
  ⟨⟨fun _ => x, rfl, fun _ => GSLT.closure_step_refl (S := S) x⟩,
    fun ⟨n, _, normal⟩ => normal ⟨n, GSLT.closure_step_refl (S := S) n⟩⟩

/-- Nonempty paths keep strong normalization. -/
theorem positive_stronglyNormalizing_iff (S : GSLT.{uA}) (x : S.Term) :
    StronglyNormalizing (NonemptyPaths.positive S) x ↔ StronglyNormalizing S x := by
  constructor
  · intro normalizing
    exact Subrelation.accessible (fun step => TransGen.single step) normalizing
  · intro normalizing
    have grouped : Acc (TransGen (fun next state => S.Step state next)) x := normalizing.transGen
    exact Subrelation.accessible (fun steps => Relation.transGen_swap.mpr steps) grouped

/-- Nonempty paths reach the same states. -/
theorem positive_multiStep_iff (S : GSLT.{uA}) {x y : S.Term} :
    (NonemptyPaths.positive S).MultiStep x y ↔ S.MultiStep x y := by
  constructor
  · intro path
    have steps : ReflTransGen (TransGen S.Step) x y := reflTransGen_of_multiStep path
    clear path
    apply multiStep_of_reflTransGen
    induction steps with
    | refl => exact .refl
    | tail _ last ih => exact ih.trans last.to_reflTransGen
  · intro path
    have steps : ReflTransGen S.Step x y := reflTransGen_of_multiStep path
    clear path
    apply multiStep_of_reflTransGen (S := NonemptyPaths.positive S)
    induction steps with
    | refl => exact .refl
    | tail _ last ih => exact ih.tail (TransGen.single last)

/-- Nonempty paths keep weak normalization. -/
theorem positive_weaklyNormalizing_iff (S : GSLT.{uA}) (x : S.Term) :
    WeaklyNormalizing (NonemptyPaths.positive S) x ↔ WeaklyNormalizing S x := by
  have normal (n : S.Term) : (NonemptyPaths.positive S).IsNormalForm n ↔ S.IsNormalForm n :=
    not_congr (NonemptyPaths.enabled S n)
  constructor
  · rintro ⟨n, path, stopped⟩
    exact ⟨n, (positive_multiStep_iff S).mp path, (normal n).mp stopped⟩
  · rintro ⟨n, path, stopped⟩
    exact ⟨n, (positive_multiStep_iff S).mpr path, (normal n).mpr stopped⟩

#print axioms WeakCorrespondenceExactness.terminationExact
#print axioms soupHosting_terminationExact
#print axioms rhoDerivedHosting_terminationExact
#print axioms rho_termination_iff
#print axioms Replay.committed_iff_listed
#print axioms Replay.acceptCorrespondence_terminationExact
#print axioms Replay.replay_quiescent_iff
#print axioms soupHosting_termination_iff
#print axioms Replay.accept_termination_iff
#print axioms closure_diverges
#print axioms positive_stronglyNormalizing_iff
#print axioms positive_weaklyNormalizing_iff

end Mettapedia.GSLT.Termination.Hostings
