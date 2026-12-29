module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedExpansion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadInstantiation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# One container declaration at the requested universes

A use of a nested type gets the container body and the permission
to copy it from the very same earlier declaration. Public membership,
universe parameters, argument order and the prohibition of K are all
observable before the first copy step.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace NamedContainer
open Files (Names Issued)
open HeadLevels (instanceAt localContext origin Unissued)
open HeadInstantiation (Opens inContext)
open Articles (scheme)
open Elimination (block)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open BlockFormation (formed)
open MutualFeatures (nested)
open UnseenValues (headSays const)
open InductiveAdmission (declaration firstAt memberAt)
open NestedExpansion (ask copy prepend)
open ContainerInstance (applyArgs underHead Consumes)

variable {N : Type} (M : Places N) (I : GuardedPremises.Interpretation (Names N))
  (Δ : List (Ty H Empty)) {U : Nat}
  {lib : List (N × Files.Says N)} {name : N} {ls : List VLevel}
  {hs : Facts LogicRange.Judged (Names N) (LevelAgreement.context Δ U)}

abbrev TermAt (N : Type) (Δ : List (Ty H Empty)) (U : Nat) (s : Ty H Empty) :=
  T (Names N) (LevelAgreement.context Δ U) s

/-- Only names of types and typing hypotheses are local to the family.
An assumption asserting a declaration or approving a mode would
invalidate the link to the earlier library. -/
structure Local {K : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} (a : J K Γ) : Prop where
  named : HeadInstantiation.Clear a
  issue : Unissued a
  universeFact : LevelAgreement.separate a
  instanceFact : ContainerInstance.Clear a
  expansion : NestedExpansion.Clear a
  formation : BlockFormation.Clear a
  permission : Isolation.apart EliminationTags.chosen a

theorem levels (safe : ∀ a ∈ hs, Local a) :
    ∀ a ∈ localContext M Δ hs, ContainerInstance.Clear a ∧ NestedExpansion.Clear a ∧
      BlockFormation.Clear a ∧ Isolation.apart EliminationTags.chosen a := by
  intro a mem
  rcases List.mem_append.mp mem with initial | here
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp initial
    exact ⟨by nofun,by nofun,by nofun,rfl⟩
  have yes := safe a here
  exact ⟨yes.instanceFact,yes.expansion,yes.formation,yes.permission⟩

variable (ordered : (lib.map (·.1)).Nodup)
  (safe : ∀ a ∈ hs, Local a) (wf : ∀ u ∈ ls, u.WF U)
  {S : Files.Says N} (prior : (name,S) ∈ lib)

include ordered safe wf prior I

/-- Names and universe arguments select a single declaration. -/
theorem named {text : TermAt N Δ U scheme}
    (opened : Opens (origin M Δ U) (inContext (LevelAgreement.context Δ U) S) ls.reverse text)
    (other : TermAt N Δ U scheme) :
    From (Issued lib) ⟨_,localContext M Δ hs,headSays (instanceAt M Δ U name ls) other⟩ ↔ other = text := by
  have context : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ Unissued j ∧ LevelAgreement.separate j :=
    fun j h => ⟨(safe _ h).named,(safe _ h).issue,(safe _ h).universeFact⟩
  have first := (HeadInstantiation.obtains_iff M I Δ (a := name) (lib := lib)
    (result := text) context wf).mpr ⟨S,prior,opened⟩
  refine Iff.trans (from_iff I (A := Issued lib) _) ?_
  exact ⟨fun second => HeadInstantiation.unique M I Δ ordered context wf second first,
      fun eq => eq.symm ▸ first⟩

variable {l n : TermAt N Δ U level} {e : TermAt N Δ U elimination}
  {r : TermAt N Δ U recTy} {container : TermAt N Δ U block}

noncomputable def family (g : TermAt N Δ U UnseenValues.head) (k : TermAt N Δ U pos)
    (args : List (TermAt N Δ U expr)) (type : TermAt N Δ U expr)
    (body : T (Names N) (expr :: LevelAgreement.context Δ U) block) :=
  nested (applyArgs (const (memberAt noSorts g k)) args) type body

/-- Both uses of the old declaration, and both uses of the nested body,
are fixed before constructor copying starts. The K bit is read from the
old declaration, independently of the elimination mode of the new one. -/
theorem formed_iff {revision : Revision} {imp : Bool} {policy : Recursors.Policy}
    (opened : Opens (origin M Δ U) (inContext (LevelAgreement.context Δ U) S) ls.reverse
      (declaration n (RecursorTarget.describe revision imp policy) r container))
    (k : TermAt N Δ U pos) (args : List (TermAt N Δ U expr)) (type : TermAt N Δ U expr)
    (body : T (Names N) (expr :: LevelAgreement.context Δ U) block) :
    let g := instanceAt M Δ U name ls
    let b := family Δ g k args type body
    From (Issued lib) ⟨_,localContext M Δ hs,formed l e b⟩ ↔
      k = firstAt noSorts ∧ policy.k = false ∧
      ∃ i, Consumes container args i ∧
        From (Issued lib) ⟨_,localContext M Δ hs,copy l e g k (underHead args) i b b (prepend [])⟩ := by
  intro g b
  have ambient := levels M Δ safe
  have external : ∀ a, Issued lib a → BlockFormation.Clear a ∧ NestedExpansion.Clear a ∧
      ContainerInstance.Clear a ∧ Isolation.apart EliminationTags.chosen a := by
    rintro _ ⟨_,_,rfl⟩
    exact ⟨by nofun,by nofun,by nofun,rfl⟩
  have mode : From (Issued lib) ⟨_,localContext M Δ hs,
      EliminationTags.ask .plain (RecursorTarget.describe revision imp policy)⟩ ↔ policy.k = false :=
    (from_iff I _).trans (EliminationTags.derives_iff noParameters M I
      (fun a h => (external a h).2.2.2) (fun a h => (ambient a h).2.2.2) .plain _ _ _)
  have declarationRead := named M I Δ ordered safe wf prior opened
  exact (NestedExpansion.entrance l e (fun a h => (external a h).1)
    (fun a h => (ambient a h).2.2.1)).trans
    ((NestedExpansion.anchored (fun a h => (external a h).2.1) (fun a h => (ambient a h).2.1) l e
      (fun a h => (external a h).2.2.1) (fun a h => (ambient a h).1)
      b g k args type body (prepend []) declarationRead).trans
        (and_congr_right (fun _ => and_congr mode Iff.rfl)))

end NamedContainer
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
