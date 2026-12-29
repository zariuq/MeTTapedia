module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffObservation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionProofQuestions

/-!
# Projection typing and eta for the equivalence record

The two public records force the precise number of parameters,
indices and fields. The pointwise side condition on projection
out of a proposition forces the sort of each field to be zero.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open UnseenValues (expr level head sortAt convert prop const)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open JudgmentsWithProofs (exists_interpretation pageOf)
open LogicRange (Judged)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Imported Spelled)
open AppliedFamily (field appAt)
open QuotientMembers (member constructorOf)
open ConstructorLookup (first flag)
open _root_.Lean (Name)

namespace EquivalenceRecord

noncomputable section

open BranchSchedule (Listed Index Found Key)
open NumeralHeader (named)
open ContextualAssumptions (Locals)
open JudgmentsWithProofs (constant)
open ProjectionInputs (record)
open Elimination (expandAt)

variable {N : Type} {Γ Δ : List (Ty H Empty)} {U : Nat}
    {old : Library N} {hs : Facts Judged (Names N) Γ} {env : Scope (Names N) Γ}
    {f : Key → N} {D : Index N} {large : Bool} {a : N} {L : List LocalDecl}
open Revision (Theory)
open RecordEta (typeOf)
open BranchSchedule (Entry)

variable {t : Theory} {M : Places N}

theorem output_level {Γ : List Expr} {l : VLevel}
    (arity : canonicalIffType.ArityForm 0 2 Γ l) : l = .zero := by
  have eq := arity.eq_of_written (by rfl)
  have old : canonicalIffType.arity? 2 = some ([.sort .zero,.sort .zero],.zero) := by rfl
  rw [eq,Expr.arity?_literal arity.length] at old
  cases old
  rfl

theorem to_prop {Γ : List Expr} {l v : VLevel} (edition : t.revision = .v438)
    (arity : canonicalIffType.ArityForm 0 2 Γ l) (valid : t.fieldGuard (l.inst []) v) :
    v ≈ VLevel.zero := by
  rw [output_level arity,Theory.fieldGuard,edition] at valid
  exact VLevel.equiv_def.mpr (fun ρ => valid ρ rfl)

theorem arguments {ps : List Expr} (len : ps.length = 2) : ∃ p q, ps = [p,q] := by
  cases ps with
  | nil => cases len
  | cons p ps =>
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj len)
    exact ⟨p,q,rfl⟩

theorem records (edition : t.revision = .v438) (ordered : (old.map Prod.fst).Nodup)
    (installed : ∀ n, t.allow Features.projections n = true ∨ t.allow Features.eta n = true →
      n = iffName ∧ IffInstalled t.visible ∧ Listed f D old large (.standard .equivalence))
    (path : Extension (D.book.scope M U) env hs L) : ProofFields.Records old t env hs where
  row := by
    intro n iu ty np ni nn all ctor recFlag reflFlag risk cu nf unsafeAt
      ls ps is ΓT ΔC l v BC grant name constructor arity size params indices compared valid
    obtain ⟨rfl,⟨owner,make⟩,seen⟩ := installed n (.inl grant)
    cases Option.some.inj (owner.symm.trans name)
    obtain rfl := List.length_eq_zero_iff.mp size
    obtain rfl := List.length_eq_zero_iff.mp indices
    obtain ⟨p,q,rfl⟩ := arguments params
    have same := (ConstInfo.ctorInfo.inj (Option.some.inj (make.symm.trans constructor))).2.2.1
    rw [← same]
    obtain ⟨s,_,_,word,_⟩ := compared
    exact ⟨projection ordered seen path (p := p) (q := q) word _,to_prop edition arity valid⟩
  eta := by
    intro n iu ty np nn all ctor reflFlag risk cu nf unsafeAt ls ps ΔC BC x grant name constructor
      size params compared
    obtain ⟨rfl,⟨owner,make⟩,seen⟩ := installed n (.inr grant)
    cases Option.some.inj (owner.symm.trans name)
    obtain rfl := List.length_eq_zero_iff.mp size
    obtain ⟨p,q,rfl⟩ := arguments params
    have count := (ConstInfo.ctorInfo.inj (Option.some.inj (make.symm.trans constructor))).2.2.2.2.2.2.1
    rw [← count]
    obtain ⟨_,_,s,_,_,word,_⟩ := compared
    exact expansion ordered seen path (p := p) (q := q) word x

end
end EquivalenceRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
