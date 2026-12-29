module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardPages
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchCaller
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchComposition

/-!
# Family entries in a mixed article

Every family publication has a concrete header and a common theorem
of independent admission in the empty theory. The two projections
recover the reference event and the statement in the chosen alphabet.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Layout (Request)
open Revision.Core (Event result)
open Revision
open CanonicalFamilies (Group)
open MutualBranches (Graph canonical options)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

inductive Subject
  | standard (g : Group)
  | branches (g : Graph)

def Subject.request : Subject → Request
  | .standard g => g.request
  | .branches g => MutualBranches.request g canonical

def Subject.features : Subject → Features
  | .standard g => g.features
  | .branches _ => options

def Subject.original : Subject → Files.Says Symbol
  | .standard g => g.line
  | .branches g => MutualBranches.statement g

def subject (large : Bool) : Entry → Option Subject
  | .family g => some (.branches g)
  | .standard .equality => some (.standard .equality)
  | .standard .equivalence => some (.standard .iff)
  | .standard .existence => some (.standard .existence)
  | .standard .natural => some (.standard (CanonicalSchedule.numbers large))
  | _ => none

variable {N : Type} {g : Subject} {e : Entry} {large : Bool}

theorem described (seen : subject large e = some g) (f : Key → N) :
    event large e = .family g.request ∧
      line f large e = NameTransport.move (alphabet f) g.original := by
  cases e with
  | family => cases seen; exact ⟨rfl,rfl⟩
  | standard i => cases i <;> cases seen <;> exact ⟨rfl,rfl⟩

theorem family_iff {r : Request} :
    event large e = .family r ↔ ∃ g, subject large e = some g ∧ g.request = r := by
  cases e with
  | family => simp [event,MutualBranches.event,subject,Subject.request]
  | standard i =>
    cases i <;> simp [event,CanonicalSchedule.event,Group.event,subject,Subject.request]

theorem Subject.issued (g : Subject) : Admits .standard .empty (.family g.request) := by
  cases g with
  | standard g => exact g.reference _
  | branches g => exact MutualBranches.reference g _

theorem Subject.actual (g : Subject) : g.request.Matches .v438 :=
  (LeanDeclarations.Revised.family_iff.mp g.issued).1.shape

theorem Subject.distinct (g : Subject) : (PublishedNames.names g.request.d).Nodup := by
  rw [PublishedNames.records g.actual]
  exact (LeanDeclarations.Revised.family_iff.mp g.issued).1.distinct

theorem Subject.names (seen : subject large e = some g) :
    PublishedNames.names g.request.d = exports e := by
  have found := exported large .empty e
  rw [(described seen id).1] at found
  exact (PublishedNames.records g.actual).trans found

theorem Subject.primary (g : Subject) (seen : subject large e = some g) :
    g.request.d.typeName 0 = owner (key e) := by
  cases e with
  | family g =>
    cases seen
    exact (MutualBranches.formers canonical g.positive).1
  | standard i =>
    cases i <;> cases seen <;> cases large <;> rfl

theorem Subject.caller {D : Book N} {a : N} {old : Library N} {t : Theory}
    (M : Places N) (g : Subject) (f : Symbol → N)
    (book : Registered D a g.request.d (Recursors.declared g.features))
    (present : (a,NameTransport.move f g.original) ∈ old) (ordered : (old.map Prod.fst).Nodup)
    (more : Grows (Revision.addFamily .empty g.request) t) (valid : t.Valid) :
    Receives M D old t g.request := by
  cases g with
  | standard g => exact g.caller M f book present ordered more valid
  | branches g => exact MutualBranches.caller M g f book present ordered more valid

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
