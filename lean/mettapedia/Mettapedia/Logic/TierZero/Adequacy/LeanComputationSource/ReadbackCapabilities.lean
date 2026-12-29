module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackOwnerGuards
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackDependencies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackEntries
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening a library with a restricted set of primitive declarations

The tests apply independently. Lack of a text format rules out both
ways of constructing a representation, hence also the two observations
of such a representation. Without an inductive scheme, no record
instance or natural-number family can be obtained. When neither a
family nor a quotient is available every signature comes directly
from an issued entry followed by its actual level arguments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Restriction header)

open ReadbackOrigins (Accounted Lifted Path Ends)
open ReadbackGuards (Without Avoids)
open ReadbackOwnerGuards (Requires primitive)

namespace ReadbackCapabilities

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {operations sites more : List Nat}
    {n : Fin LogicRange.judgmentCount} {h : T (Names N) Ω head} {S : T (Names N) Ω scheme}

theorem narrow {small : List Nat} (outside : Restriction operations old) (sub : small ⊆ operations) :
    Restriction small old where
  levels hit := outside.levels (sub hit)
  ordinary hit := outside.ordinary (sub hit)
  issued c S position := by
    obtain ⟨i,ok,classified⟩ := outside.issued c S position
    exact ⟨i,fun hit => ok (sub hit),classified⟩

theorem absent (outside : Restriction operations old) (guard : Requires operations sites)
    (covers : Focus.Covers n (sites ++ more) [] (fun _ => false))
    (localClear : ReadbackGuards.internal [n.val] = true) (ordinary : 5 ≠ n.val)
    (inside : more.all (Nat.blt · logicText.rules.length) = true)
    (requires : ReadbackGuards.checks [n.val] more = true) :
    Without [n.val] old := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have steps : ∀ r ∈ part (found logicText) (sites ++ more),
      r.Holds (Names N) C (fun q => From (Issued old) q ∧ Avoids [n.val] q) := by
    unfold part
    rw [List.filterMap_append,List.forall_mem_append]
    refine ⟨guard.stops outside C _ (fun _ blocked locals => (blocked locals).elim),?_⟩
    intro r mem Γ σ θ facts ps
    have hit := mem_of_part mem
    refine ⟨ReadbackGuards.supported C hit Γ σ θ facts (ReadbackGuards.project hit ps),?_⟩
    intro locals _
    obtain ⟨_,p,test⟩ := ReadbackGuards.premise (ReadbackGuards.at_sites inside requires mem) ps
    exact p.2 locals test
  have separate : ∀ q : Query Judged (Names N), q.conclusion.head.index ≠ .inl n → Avoids [n.val] q := by
    rintro q diff _ ⟨i,eq,same⟩
    exact diff (eq.trans (congrArg Sum.inl (Fin.ext (List.mem_singleton.mp same))))
  have closed := covers.closed (D := From (Issued old)) (E := Avoids [n.val]) C
    (pageOf logicText).derivesBy_closed
    (fun mem ctx => ReadbackGuards.assumptions localClear (ctx _ mem)) separate (by simp) steps
  intro Γ facts j locals seen
  refine (seen _ closed ?_).2 locals
  intro ps goal law all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1),separate goal ?_⟩
  rcases law with test | line
  · cases test; nofun
  · cases line with
    | line _ hit =>
      obtain ⟨_,_,rfl⟩ := hit
      exact fun eq => ordinary (congrArg Fin.val (Sum.inl.inj eq))

theorem no_numbers (outside : Restriction ReadbackOwnerGuards.families old) : Without ReadbackGuards.numeric old :=
  ReadbackGuards.no_numbers (absent (n := judgment% "numerals") (more := [])
    outside ReadbackOwnerGuards.numbers ⟨by kernel_reflexivity,by simp⟩
    (by kernel_reflexivity) (by decide +kernel) rfl rfl)

theorem no_fields (outside : Restriction ReadbackOwnerGuards.families old) : Without ReadbackGuards.fields old :=
  ReadbackGuards.no_records (absent (n := judgment% "instance")
    (more := evaluated% [names.idxOf "InstanceParameter"])
    outside ReadbackOwnerGuards.fields ⟨by kernel_reflexivity,by simp⟩
    (by kernel_reflexivity) (by decide +kernel) (by kernel_reflexivity) (by kernel_reflexivity))

def representation : List Nat := evaluated% [judgmentNames.idxOf "representation"]

theorem no_representation (outside : Restriction ReadbackOwnerGuards.strings old) :
    Without representation old :=
  absent (n := judgment% "representation") (more := [])
    outside ReadbackOwnerGuards.representations ⟨by kernel_reflexivity,by simp⟩
    (by kernel_reflexivity) (by decide +kernel) rfl rfl

theorem no_text (R : Book N U) {D : ReadbackScope.Reader N U R.names} (C : GuardedPremises.Interpretation (Names N))
    (outside : Restriction ReadbackOwnerGuards.strings R.old) : R.Steps C CoreReadback.strings D :=
  R.append C (ReadbackOwnerGuards.formats.steps R C outside)
    (ReadbackGuards.excluded (sites := LiteralRestoration.steps) R C (no_representation outside)
      (by kernel_reflexivity) (by kernel_reflexivity))

theorem direct (outside : Restriction primitive old) (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,headSays h S⟩ ↔ Path old hs h S := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have covered : Focus.Covers (judgment% "says")
      (HeadInstantiation.positions ++ HeadInstantiation.others) [] (fun _ => false) :=
    ⟨by kernel_reflexivity,by simp⟩
  have steps : ∀ r ∈ part (found logicText) (HeadInstantiation.positions ++ HeadInstantiation.others),
      r.Holds (Names N) C (Lifted false old) := by
    unfold part
    rw [List.filterMap_append,List.forall_mem_append]
    exact ⟨ReadbackOrigins.starts C,ReadbackOwnerGuards.generated.stops outside C _
      (fun _ no localFacts => (no localFacts).elim)⟩
  have closed := covered.closed (D := From (Issued old)) (E := Accounted false old) C
    (pageOf logicText).derivesBy_closed ReadbackOrigins.locally
    (fun _ => ReadbackOrigins.external) (by simp) steps
  refine ⟨fun source => ?_,fun path => path.generated⟩
  rcases ReadbackOrigins.concluded closed source locals rfl with ⟨_,_,eq,p⟩ | ⟨bad,_⟩
  · cases eq; exact p
  · cases bad

/-- All terminal declarations are ordinary. The number of level
binders and the bodies of definitions are unrestricted. -/
def Plain (old : Library N) := ∀ c S, (c,S) ∈ old → Ends saysOperation S

theorem Plain.excludes (plain : Plain old) (levels : levelsOperation ∉ operations)
    (ordinary : saysOperation ∉ operations) : Restriction operations old :=
  ⟨levels,ordinary,fun c S seen => ⟨_,ordinary,plain c S seen⟩⟩

theorem Plain.direct (plain : Plain old) (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,headSays h S⟩ ↔ Path old hs h S :=
  ReadbackCapabilities.direct (plain.excludes (by decide +kernel) (by decide +kernel)) locals

theorem Plain.steps (R : Book N U) (C : GuardedPremises.Interpretation (Names N))
    (plain : Plain R.old) (directory : ReadbackEntries.Directory R) : R.Steps C CoreReadback.primitives := by
  have noInd : Restriction ReadbackOwnerGuards.families R.old := plain.excludes (by decide +kernel) (by decide +kernel)
  have noQuot : Restriction ReadbackOwnerGuards.quotient R.old :=
    plain.excludes (by decide +kernel) (by decide +kernel)
  have noStrings : Restriction ReadbackOwnerGuards.strings R.old :=
    plain.excludes (by decide +kernel) (by decide +kernel)
  exact R.append C (R.append C (R.append C (R.append C (R.append C
    (ReadbackEntries.names directory C) (ReadbackOwnerGuards.computation.steps R C noInd))
    (ReadbackGuards.records R C (no_fields noInd))) (ReadbackOwnerGuards.lift.steps R C noQuot))
    (ReadbackGuards.arithmetic R C (no_numbers noInd))) (no_text R C noStrings)

end
end ReadbackCapabilities
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
