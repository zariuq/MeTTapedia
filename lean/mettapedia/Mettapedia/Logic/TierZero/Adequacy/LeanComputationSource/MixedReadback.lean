module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionProofQuestions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LoopInduction
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueStructure
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Comparing expressions in mixed libraries

Read a source comparison by interpreting each kind of primitive
authorization. The value semantics permits noncanonical numerals in
intermediate judgments. A comparison between printed expressions
agrees with the reference rules. In the exact reading even a raw
source query can be characterized by its printed witnesses.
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
open Articles (Terms Judged J image Policy)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert saying proved defined hidden assumed)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Expr LocalDecl Revision ConstInfo AxiomPolicy)
open Spec.Revision (Theory)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library Allows)
open MixedAnswers (Compared Aligned)
open SelectedSpine (TermAt Host)
open OpenContributions (Extension)
open IndependentWitnesses (Piece)
open ArticleEncoding (Vocabulary Emits)
open LevelTransport (publish)
open _root_.Lean (Name)

open FamilyControls (Directory environment)
open OrdinaryAgreement (Distinct Exact)
open ReadbackOrdinary (Link)
open CoreReadback (Book)
open Spec (Env)

open ReadbackOrigins (Restriction)
open ReadbackGuards (Without)
open ReadbackScope (Reads)
open ScopeReflection (Separates)
open SelectedSpine (Answer)

namespace MixedReadback

noncomputable section

variable {N : Type} {U : Nat} {R : Book N U} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {x y A : Expr} {a b w : TermAt N Ω}

open ReadbackScope (Structural)
open Ordinary (context)

/-- The numeric judgments either have no owner or are interpreted
at an installed natural family. Coherence of reference typing suffices
to reconstruct all the workers. Explicit method data can also be used. -/
inductive Numbers (R : Book N U) : ReadbackScope.Reader N U R.names → Prop where
  | absent {D : ReadbackScope.Reader N U R.names} :
      (NumeralAuthorization.Absent R.old ∨ Restriction ReadbackOwnerGuards.families R.old) →
      Numbers R D
  | installed {other : Nat} {i : N} :
      ValueNumbers.Family R i → ValueOperations.Support R other i → ValueOperations.Loops R other i →
      Numbers R (ValueWords.reading R other)
  | coherent {other : Nat} {i : N} :
      ValueNumbers.Family R i → ValueOperations.Coherent R →
      Numbers R (ValueWords.reading R other)

variable {D : ReadbackScope.Reader N U R.names}

theorem Numbers.steps (ok : Numbers R D) (C : GuardedPremises.Interpretation (Names N))
    (base : R.Steps C (CoreReadback.constants ++ CoreReadback.equations ++
      CoreReadback.records ++ CoreReadback.quotient) D)
    (texts : R.Steps C CoreReadback.strings D) :
    R.Steps C CoreReadback.arithmetic D := by
  cases ok with
  | absent quiet =>
    exact ReadbackGuards.arithmetic R C (quiet.elim (fun h => h.unavailable) ReadbackCapabilities.no_numbers)
  | installed family types loops =>
    have regular := R.append C (R.append C (R.append C (R.localSteps C) base) (family.steps C)) texts
    exact ValueOperations.arithmetic family C (ValueOperations.Support.directory family types C regular loops)
  | coherent family agreement =>
    have regular := R.append C (R.append C (R.append C (R.localSteps C) base) (family.steps C)) texts
    exact ValueOperations.all_arithmetic family agreement C regular

/-- An absent primitive needs no interpretation. For a live one,
the data are a signature lookup, an equation row, a record telescope,
or the five dependent arguments of a quotient lift. -/
structure Access (R : Book N U)
    (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) : Prop where
  structural : Structural D
  directory : MixedDirectory.Catalog R D
  records : ReadbackRecords.Directory R D ∨ Without ReadbackGuards.fields R.old
  numbers : Numbers R D
  texts : Restriction ReadbackOwnerGuards.strings R.old

theorem Access.ordinary {d : Directory N} (all : Exact R d) : Access R := by
  have supply := all.toSupplied
  have families : Restriction ReadbackOwnerGuards.families R.old :=
    supply.plain.excludes (by decide +kernel) (by decide +kernel)
  exact ⟨inferInstance,(MixedDirectory.Table.ordinary supply).catalog all.ordered all.entries,
    .inr (ReadbackCapabilities.no_fields families),.absent (.inr families),
    supply.plain.excludes (by decide +kernel) (by decide +kernel)⟩

theorem components [Structural D] (C : GuardedPremises.Interpretation (Names N))
    (names : ReadbackEntries.Interpret R D) (rows : ReadbackEntries.Rows R D)
    (classes : ReadbackQuotient.Directory R D)
    (records : ReadbackRecords.Directory R D ∨ Without ReadbackGuards.fields R.old)
    (numbers : Numbers R D) (texts : Restriction ReadbackOwnerGuards.strings R.old) :
    R.Steps C CoreReadback.primitives D := by
  have laws := ReadbackEntries.computations rows C
  have fields := records.elim (fun h => h.steps C) (ReadbackGuards.records R C)
  have quotient := classes.steps C
  have base := R.append C (R.append C (R.append C (names.steps C) laws) fields) quotient
  have strings := ReadbackCapabilities.no_text (D := D) R C texts
  exact R.append C (R.append C base (numbers.steps C base strings)) strings

theorem Access.steps (access : Access R D) (C : GuardedPremises.Interpretation (Names N)) :
    R.Steps C CoreReadback.primitives D := by
  let _ := access.structural
  exact components C access.directory.interpret access.directory.rows access.directory.reductions
    access.records access.numbers access.texts

theorem Access.sound (access : Access R D)
    (path : D.path R.root env hs Γ)
    (ctx : R.Context env hs Γ D)
    (seen : From (Issued R.old) ⟨Ω,hs,convert a b w⟩) :
    ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w D := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact R.recover C (access.steps C) path ctx seen

/-- The data needed to translate typed reference terms. They
specify the signature and the available projection rules, without
an inverse for arbitrary source judgments. -/
structure Forward (R : Book N U) : Prop where
  root : ∀ i, R.root.localAt i = none
  distinct : Separates U R.names R.names R.root R.root
  entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root
  projections : ProjectionLibrary.Covers R.places R.old R.theory U R.safety R.root ∨
    R.safety = .safe ∧ R.rule = .introduced ∧ ProofFields.LibraryData R.places R.old R.theory U R.root

theorem Forward.scope (book : Forward R) (path : Extension R.root env hs Γ) :
    ReadbackScope.Universe R.places U env ∧ Separates U R.names R.names env env := by
  induction path with
  | start => exact ⟨.start book.entries.levels,book.distinct⟩
  | next _ _ ih | letE _ _ _ ih => exact ⟨ih.1.push,ih.2.bind⟩

/-- Use either unrestricted projection rows or the rules for proof
fields in a context introduced by the comparison itself. -/
theorem Forward.compared (matching : Forward R) (path : Extension R.root env hs Γ)
    (entered : ReadbackTerms.Entered R.rule U R.names R.theory R.safety Γ)
    (typed : Revision.Derives R.theory U R.safety Γ x y A) : Compared R.old env hs x y A := by
  rcases matching.projections with records | ⟨safe,mode,library⟩
  · exact ReferenceConversion.compared matching.entries records typed path
  · rw [mode,safe] at entered
    rw [safe] at typed
    exact (ProofFields.conversion library typed (ProofFields.contextual library path entered)).answer

/-- The public entries provide canonical signatures in both directions.
Uniqueness identifies the answer of a generated source head. -/
structure Correspondence (R : Book N U)
    (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) : Prop where
  ordered : (R.old.map Prod.fst).Nodup
  root : ∀ i, R.root.localAt i = none
  distinct : Separates U R.names R.names R.root R.root
  entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root
  projections : ProjectionLibrary.Covers R.places R.old R.theory U R.safety R.root ∨
    R.safety = .safe ∧ R.rule = .introduced ∧ ProofFields.LibraryData R.places R.old R.theory U R.root
  start : D.path R.root R.root (context N U) []
  access : Access R D

theorem Correspondence.forward (matching : Correspondence R D) : Forward R :=
  ⟨matching.root,matching.distinct,matching.entries,matching.projections⟩

theorem Correspondence.ordinary {d : Directory N} (all : Exact R d) : Correspondence R where
  ordered := all.ordered
  root := by intro i; rw [all.vocabulary]; rfl
  distinct := by rw [all.vocabulary]; exact all.distinct.separates _ _
  entries := all.entries
  projections := .inl (ProjectionLibrary.disabled all.fields)
  start := Extension.start (by intro i; rw [all.vocabulary]; rfl)
  access := .ordinary all

namespace Correspondence

variable (matching : Correspondence R D) (path : Extension R.root env hs Γ)
    (scope : ∀ e ∈ Γ, LocalDecl.LevelWF U e) (names : Spec.ContextNamesIn R.names Γ)
    (entered : ReadbackTerms.Entered R.rule U R.names R.theory R.safety Γ)

include matching path scope names

theorem telescope :
    D.path R.root env hs Γ ∧ ReadbackScope.State R.places U R.names env hs Γ D := by
  induction path with
  | start => exact ⟨matching.start,.start matching.entries.levels matching.distinct⟩
  | next _ ty ih =>
    obtain ⟨prior,state⟩ := ih (fun d mem => scope d (.tail _ mem)) names.1
    have read := D.accepts prior state.distinct.left ⟨scope _ List.mem_cons_self,names.2,ty⟩
    exact ⟨D.next prior read,state.bind read⟩
  | letE _ ty val ih =>
    obtain ⟨prior,state⟩ := ih (fun d mem => scope d (.tail _ mem)) names.1
    have here := scope _ List.mem_cons_self
    have domain := D.accepts prior state.distinct.left ⟨here.1,names.2.1,ty⟩
    have body := D.accepts prior state.distinct.left ⟨here.2,names.2.2,val⟩
    exact ⟨D.letE prior domain body,state.letE domain body⟩

include entered

omit scope names in
theorem compared (typed : Revision.Derives R.theory U R.safety Γ x y A) : Compared R.old env hs x y A :=
  matching.forward.compared path entered typed

theorem state : R.Context env hs Γ D :=
  ⟨(matching.telescope path scope names).2,entered,.plain path⟩

theorem recover (seen : From (Issued R.old) ⟨Ω,hs,convert a b w⟩) :
    ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w D :=
  matching.access.sound (matching.telescope path scope names).1 (matching.state path scope names entered) seen

theorem entries_at (left : Reads U R.names env a x) (right : Reads U R.names env b y)
    (ty : Reads U R.names env w A) :
    From (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔ Revision.Derives R.theory U R.safety Γ x y A := by
  obtain ⟨route,ctx⟩ := matching.telescope path scope names
  refine ⟨fun h => ?_,fun d => ReadbackAgreement.at_words (matching.compared path entered d)
    left.word right.word ty.word⟩
  exact ReadbackTerms.interpret ctx (matching.access.sound route ⟨ctx,entered,.plain path⟩ h)
    (D.accepts route ctx.distinct.left left) (D.accepts route ctx.distinct.left right)
    (D.accepts route ctx.distinct.left ty)

theorem expressions (wx : x.LevelWF U) (wy : y.LevelWF U) (wa : A.LevelWF U)
    (nx : x.NamesIn R.names) (ny : y.NamesIn R.names) (na : A.NamesIn R.names) :
    Compared R.old env hs x y A ↔ Revision.Derives R.theory U R.safety Γ x y A := by
  refine ⟨?_,matching.compared path entered⟩
  rintro ⟨_,_,_,l,r,t,p⟩
  exact (matching.entries_at path scope names entered ⟨wx,nx,l⟩ ⟨wy,ny,r⟩ ⟨wa,na,t⟩).mp p

theorem selected_at (F : Host N) (left : Reads U R.names env a x) (right : Reads U R.names env b y)
    (ty : Reads U R.names env w A) :
    ContextualAnswer.Selected F (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔
      Revision.Derives R.theory U R.safety Γ x y A :=
  (ContextualAssumptions.comparison R.places _ _ _ (Files.declaresOnce R.places matching.ordered)
    (matching.state path scope names entered).locals F).trans
    (matching.entries_at path scope names entered left right ty)

theorem sublibrary_at (left : Reads U R.names env a x) (right : Reads U R.names env b y)
    (ty : Reads U R.names env w A) :
    Answer R.old hs a b w ↔ Revision.Derives R.theory U R.safety Γ x y A :=
  (Answer.iff_derived R.places (matching.state path scope names entered).locals matching.ordered).trans
    (matching.entries_at path scope names entered left right ty)

omit scope names in
/-- A named comparison includes the scope and name checks on its
three input expressions. The reference derivation itself supplies
all three checks, including under local definitions. -/
theorem named (closed : Spec.EnvClosed R.theory.visible R.theory.equations)
    (sources : Spec.NameSources R.names R.theory.visible R.theory.equations R.safety)
    (F : Host N) :
    (∃ a b w, Reads U R.names env a x ∧ Reads U R.names env b y ∧ Reads U R.names env w A ∧
      ContextualAnswer.Selected F (Issued R.old) ⟨Ω,hs,convert a b w⟩) ↔
      Revision.Derives R.theory U R.safety Γ x y A := by
  have scope := ReadbackContexts.levels (fun _ => closed) entered
  have names := ReadbackContexts.names (fun _ => closed) sources entered
  constructor
  · rintro ⟨_,_,_,l,r,t,proof⟩
    exact (matching.selected_at path scope names entered F l r t).mp proof
  · intro proof
    obtain ⟨a,b,w,aw,bw,tw,answer⟩ := matching.compared path entered proof
    have read := proof.forget (fun _ => closed)
    obtain ⟨lx,ly,la⟩ := read.levelScope scope
    obtain ⟨nx,ny,na⟩ := read.namesIn sources names
    exact ⟨a,b,w,⟨lx,nx,aw⟩,⟨ly,ny,bw⟩,⟨la,na,tw⟩,ContextualAnswer.run R.places F answer⟩

omit matching
variable (exactReading : Correspondence R)
include exactReading

theorem raw :
    From (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔
      ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w := by
  refine ⟨exactReading.recover path scope names entered,?_⟩
  rintro ⟨_,_,_,left,right,ty,typed⟩
  exact ReadbackAgreement.at_words (exactReading.compared path entered typed) left.word right.word ty.word

theorem selected (F : Host N) :
    ContextualAnswer.Selected F (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔
      ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w :=
  (ContextualAssumptions.comparison R.places _ _ _ (Files.declaresOnce R.places exactReading.ordered)
    (exactReading.state path scope names entered).locals F).trans (exactReading.raw path scope names entered)

theorem sublibrary :
    Answer R.old hs a b w ↔ ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w :=
  (Answer.iff_derived R.places (exactReading.state path scope names entered).locals exactReading.ordered).trans
    (exactReading.raw path scope names entered)

end Correspondence

end
end MixedReadback
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
