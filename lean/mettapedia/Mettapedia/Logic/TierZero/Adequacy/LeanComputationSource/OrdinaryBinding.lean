module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleBook
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedFormation

/-!
# Ordinary declarations using a mixed directory

A direct name has a source address and a reference name. Its
statement and body use the full public directory, so either may
refer to family members, recursors, projections and quotients.
The same input spelling supplies a link at every caller arity.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open ReadbackScope (Reads)
open DeclarationOrder (Library)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedFormation (Printed)
open CoreReadback (Book)
open OrdinaryAgreement (Specializes)

variable {N : Type} {D : Index N} {M : Places N} {U : Nat} {old : Library N} {t : Theory}
    {i : N} {S : Files.Says N} {ci : ConstInfo} {P Q : Name → Prop} {n : Name}

def snapshot (M : Places N) (D : Index N) (old : Library N) (t : Theory) (U : Nat) : Book N U :=
  ⟨M,Active t,t,.safe,D.book.scope M U,old,.introduced⟩

structure Direct (D : Index N) (i : N) (n : Name) : Prop where
  label : D.route.raw n = i
  name : D.refer i = n
  location : D.book.address n = (i,.ordinary)

structure Binding (M : Places N) (D : Index N) (P : Name → Prop)
    (i : N) (S : Files.Says N) (ci : ConstInfo) : Prop extends Direct D i ci.name where
  line : ∃ U, Printed P (D.book.scope M U) ci S

theorem Direct.head (place : Direct D i n) (M : Places N) (U : Nat) (ls : List VLevel) :
    (D.book.scope M U).constantAt n ls = HeadLevels.spine (LevelFacts.read M U) i ls := by
  change D.book.atName M U n ls = _
  rw [PublicDirectory.Book.atName,place.location,HeadDirectory.ordinary]
  rfl

theorem Direct.specializes (place : Direct D i n) (k : Nat) :
    Specializes (snapshot M D old t U) n i k (D.book.scope M k) where
  clear _ := rfl
  levels := rfl
  head := place.head M U
  use _ size := CallerLevels.directory M U size D.book

theorem Binding.grow (line : Binding M D P i S ci) (keep : ∀ n, P n → Q n) :
    Binding M D Q i S ci := by
  obtain ⟨site,U,printed⟩ := line
  have move {word x} (read : Reads U P (D.book.scope M U) word x) :
      Reads U Q (D.book.scope M U) word x := ⟨read.levels,read.names.mono keep,read.word⟩
  refine ⟨site,U,?_⟩
  cases printed with
  | definition type val => exact .definition (move type) (move val)
  | opaqueValue type val => exact .opaqueValue (move type) (move val)
  | proof type val => exact .proof (move type) (move val)
  | assumption type => exact .assumption (move type)

theorem Binding.safe (line : Binding M D P i S ci) : constAllowed .safe ci.hideProof := by
  obtain ⟨_,_,printed⟩ := line
  cases printed <;> exact ⟨by nofun,by nofun⟩

theorem Binding.definition {v : Expr} {α : AxiomPolicy}
    (line : Binding M D P i S ci) (step : Revision.Single α t ci)
    (body : ci.hideProof.deltaValue? = some v) :
    Revision.Derives t ci.hideProof.uvars .safe [] v v ci.hideProof.type := by
  obtain ⟨_,_,printed⟩ := line
  cases printed with
  | definition =>
    cases body
    cases step with | definition _ _ _ _ _ value => exact value
  | opaqueValue | proof | assumption => cases body

theorem Binding.link (line : Binding M D (Active t) i S ci)
    (seen : t.visible.lookup ci.name = some ci.hideProof) (old : Library N) (U : Nat) :
    ReadbackOrdinary.Link (snapshot M D old t U) D.book.names i S ci.name ci.hideProof
      (D.book.scope M ci.hideProof.uvars) := by
  have ok := line.safe
  have active : Active t ci.name := ⟨_,seen,ok⟩
  obtain ⟨site,_,printed⟩ := line
  cases printed with
  | definition type val =>
    exact ⟨site.label,active,seen,ok,type.levels,type.names,_,_,rfl,type.word,
      .transparent rfl val.levels val.names val.word⟩
  | proof type val =>
    exact ⟨site.label,active,seen,ok,type.levels,type.names,_,_,rfl,type.word,
      .sealed rfl (.proved _)⟩
  | opaqueValue type val =>
    exact ⟨site.label,active,seen,ok,type.levels,type.names,_,_,rfl,type.word,
      .sealed rfl (.hidden _)⟩
  | assumption type =>
    exact ⟨site.label,active,seen,ok,type.levels,type.names,_,_,rfl,type.word,
      .sealed rfl .assumed⟩

theorem Binding.issued (line : Binding M D (Active t) i S ci)
    (seen : t.visible.lookup ci.name = some ci.hideProof) (old : Library N) (U : Nat) :
    IssuedVocabulary.Line (snapshot M D old t U) i S := by
  refine .direct (line.link seen old U) ?_ (fun _ size => CallerLevels.directory M U size D.book)
  intro ls h _ _ address
  cases address
  exact line.head M U ls

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
