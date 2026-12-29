module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReferenceConversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PieceDeclaration
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TelescopePublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleEncoding
public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Ordinary declarations after an arbitrary mixed prefix

A contributor supplies the statement and value in the directory in
force at that position. The publication binds universes in export
order. A later use may depend on the distinction between a definition,
an opaque declaration, and a theorem.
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

namespace MixedDeclaration

noncomputable section

variable {N : Type} {M : Places N} {U : Nat} {old : Library N}
    {env : Scope (Names N) (params U)}
    {t : Theory} {α : AxiomPolicy} {p : Policy} {x y A : Expr}
    {u : VLevel} {a b : Expression N U} {ci : ConstInfo} {line : Files.Says N}

inductive Offer (M : Places N) (old : Library N) (t : Theory) :
    Policy → ConstInfo → Files.Says N → Prop where
  | definition {p : Policy} {n : Name} {U : Nat} {env : Scope (Names N) (params U)}
      {A v : Expr} {u : VLevel} {a b : Expression N U} :
      PieceDeclaration.Request M old t env A v u → env.write A = some a → env.write v = some b →
      Offer M old t p (.defnInfo n U A v .safe) (publish (saying a (defined b)))
  | opaqueValue {p : Policy} {n : Name} {U : Nat} {env : Scope (Names N) (params U)}
      {A v : Expr} {u : VLevel} {a b : Expression N U} :
      PieceDeclaration.Request M old t env A v u → env.write A = some a → env.write v = some b →
      Offer M old t p (.opaqueInfo n U A v false) (publish (saying a (hidden b)))
  | proof {p : Policy} {n : Name} {U : Nat} {env : Scope (Names N) (params U)}
      {A v : Expr} {u : VLevel} {a b : Expression N U} :
      PieceDeclaration.Request M old t env A v u → env.write A = some a → env.write v = some b →
      env.universeAt u = LevelFacts.read M U u → u ≈ .zero →
      Offer M old t p (.thmInfo n U A v) (publish (saying a (proved b)))
  | assumption {n : Name} {U : Nat} {env : Scope (Names N) (params U)}
      {A : Expr} {u : VLevel} {a : Expression N U} :
      (∀ i, env.localAt i = none) → env.write A = some a →
      Piece M old t U .safe env (context N U) [] A A (.sort u) →
      Offer M old t .open (.axiomInfo n U A false) (publish (saying a assumed))

theorem formation (C : GuardedPremises.Interpretation (Names N))
    (ty : env.write A = some a) (proof : Compared old env (context N U) A A (.sort u)) :
    Ordinary.HasType C old a (sortAt noSorts (env.universeAt u)) := by
  obtain ⟨_,_,l,r,value⟩ := proof.at_sort
  obtain rfl := Option.some.inj (ty.symm.trans l)
  obtain rfl := Option.some.inj (ty.symm.trans r)
  exact (Ordinary.from_iff C _).mp value

theorem value (C : GuardedPremises.Interpretation (Names N))
    (ty : env.write A = some a) (body : env.write x = some b)
    (proof : Compared old env (context N U) x x A) : Ordinary.HasType C old b a := by
  obtain ⟨_,_,_,l,r,t,q⟩ := proof
  obtain rfl := Option.some.inj (ty.symm.trans t)
  obtain rfl := Option.some.inj (body.symm.trans l)
  obtain rfl := Option.some.inj (body.symm.trans r)
  exact (Ordinary.from_iff C _).mp q

theorem proposition (M : Places N) (C : GuardedPremises.Interpretation (Names N))
    (scale : env.universeAt u = LevelFacts.read M U u) (wf : u.WF U) (low : u ≈ .zero)
    (proof : Ordinary.HasType C old a (sortAt noSorts (env.universeAt u))) :
    Ordinary.HasType C old a UnseenValues.prop := by
  have same := (LevelFacts.levels M C old wf (show VLevel.zero.WF U from trivial)).mpr low
  rw [← scale,LevelFacts.zero] at same
  exact (Ordinary.from_iff C _).mp (FieldSorting.change_level (pageOf logicText).derivesBy_closed
    same ((Ordinary.from_iff C _).mpr proof))

theorem Offer.both (C : GuardedPremises.Interpretation (Names N)) (valid : t.Valid)
    (compatible : p = .open → α.allowedAxioms = none) (permitted : Spec.isQuotFamily ci.name = false)
    (offer : Offer M old t p ci line) :
    Allows C p old line ∧ Revision.Single α t ci := by
  cases offer with
  | definition req ty body =>
    obtain ⟨formed,kind⟩ := req.formation.assemble (.start req.empty)
    obtain ⟨typed,result⟩ := req.proof.assemble (.start req.empty)
    exact ⟨(TelescopePublication.allows C _).mpr ((Ordinary.definition_body C).mpr
      ⟨⟨_,formation C ty formed⟩,value C ty body typed⟩),
      .definition (by decide) (by nofun) req.statement req.term kind result⟩
  | opaqueValue req ty body =>
    obtain ⟨formed,kind⟩ := req.formation.assemble (.start req.empty)
    obtain ⟨typed,result⟩ := req.proof.assemble (.start req.empty)
    exact ⟨(TelescopePublication.allows C _).mpr ((Ordinary.opaque_body C).mpr
      ⟨⟨_,formation C ty formed⟩,value C ty body typed⟩),
      .opaqueValue (by nofun) req.statement req.term kind result⟩
  | proof req ty body scale low =>
    obtain ⟨formed,kind⟩ := req.formation.assemble (.start req.empty)
    obtain ⟨typed,result⟩ := req.proof.assemble (.start req.empty)
    have wf := ((kind.forget (fun _ => valid.hidden)).closedLevels).2.2
    exact ⟨(TelescopePublication.allows C _).mpr ((Ordinary.proof_body C).mpr
      ⟨proposition M C scale wf low (formation C ty formed),value C ty body typed⟩),
      .proof req.statement req.term kind low result⟩
  | assumption empty ty claim =>
    obtain ⟨formed,kind⟩ := claim.assemble (.start empty)
    have wf := ((kind.forget (fun _ => valid.hidden)).closedLevels).1
    have openPolicy := compatible rfl
    refine ⟨(TelescopePublication.allows C _).mpr ((Ordinary.open_formation C).mpr
      ⟨_,formation C ty formed⟩),.assumption ⟨permitted,by nofun,?_⟩ ?_ wf kind⟩
    · rw [openPolicy]; trivial
    · rw [openPolicy]; nofun

theorem Offer.publish (F : Host N) (valid : t.Valid)
    (compatible : p = .open → α.allowedAxioms = none) (fresh : t.env.lookup ci.name = none)
    (permitted : Spec.isQuotFamily ci.name = false) (offer : Offer M old t p ci line) :
    Execution.Uses F p old line ∧ LeanDeclarations.Revised.Admits α t (.constant ci) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨used,accepted⟩ := offer.both C valid compatible permitted
  exact ⟨ProgramSelection.uses M C F used,
    LeanDeclarations.Revised.constant_iff.mpr ⟨fresh,permitted,accepted⟩⟩

/-- In the other direction the input contains only the spelling of an
ordinary record and the library information for its universe scope. -/
theorem of_reference {D : Vocabulary N} {external : Name → N} {refer : N → Name}
    (F : Host N) (valid : t.Valid) (empty : ∀ U i, (D U).localAt i = none)
    (book : ∀ U, ConversionLibrary.Entries M old t U .safe (D U))
    (records : ∀ U, ProjectionLibrary.Covers M old t U .safe (D U))
    (raw : Emits D external refer ci line)
    (policy : ∀ n k A, ci = .axiomInfo n k A false → p = .open)
    (accepted : Revision.Single α t ci) : Execution.Uses F p old line := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have read {U : Nat} {x A : Expr} (d : Revision.Derives t U .safe [] x x A) :
      Compared old (D U) (context N U) x x A :=
    ReferenceConversion.compared (book U) (records U) d (.start (empty U))
  apply ProgramSelection.uses M C F
  cases raw with
  | definition ty body =>
    cases accepted with
    | definition _ _ _ _ form prf =>
      exact (TelescopePublication.allows C _).mpr ((Ordinary.definition_body C).mpr
        ⟨⟨_,formation C ty.word (read form)⟩,value C ty.word body.word (read prf)⟩)
  | opaqueValue ty body =>
    cases accepted with
    | opaqueValue _ _ _ form prf =>
      exact (TelescopePublication.allows C _).mpr ((Ordinary.opaque_body C).mpr
        ⟨⟨_,formation C ty.word (read form)⟩,value C ty.word body.word (read prf)⟩)
  | proof ty body =>
    cases accepted with
    | proof _ _ form low prf =>
      have wf := ((form.forget (fun _ => valid.hidden)).closedLevels).2.2
      exact (TelescopePublication.allows C _).mpr ((Ordinary.proof_body C).mpr
        ⟨proposition M C (congrFun (book _).levels _) wf low (formation C ty.word (read form)),
          value C ty.word body.word (read prf)⟩)
  | assumption ty =>
    cases accepted with
    | assumption _ _ _ form =>
      rw [policy _ _ _ rfl]
      exact (TelescopePublication.allows C _).mpr ((Ordinary.open_formation C).mpr
        ⟨_,formation C ty.word (read form)⟩)

end
end MixedDeclaration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
