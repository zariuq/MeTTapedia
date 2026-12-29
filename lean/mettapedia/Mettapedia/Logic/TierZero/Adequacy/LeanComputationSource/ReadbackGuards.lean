module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CoreReadback
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Ruling out use of absent primitives

The use of a primitive can require a second judgment in precisely
the same context. This includes uses with further premises under
binders. We check the guard against the written rule, retaining the
judgment of the premise before any erasure of its arguments.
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

namespace ReadbackGuards

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {selection : List (Scheme H ParametricDecode.Rule)}
    {C : GuardedPremises.Interpretation (Names N)} {D : Query Judged (Names N) → Prop}
    {tags sites : List Nat}

def needs (tags : List Nat) (r : Reading (withRules logicText selection)) : Bool :=
  r.body.1.any fun
    | .claim q => q.binders.isEmpty && q.hypotheses.isEmpty && match q.judgment.head.index with
      | .inl n => tags.contains n.val
      | .inr _ => false
    | _ => false

def checks (tags sites : List Nat) :=
  match readings (withRules logicText (part logicText.rules sites)) with
  | .error _ => false
  | .ok rs => rs.all (needs tags)

def Tagged (tags : List Nat) (j : J (Names N) Ω) :=
  ∃ n : Fin LogicRange.judgmentCount, j.head.index = .inl n ∧ n.val ∈ tags

def Without (tags : List Nat) (old : Library N) :=
  ∀ ⦃Ω⦄ ⦃hs : Facts Judged (Names N) Ω⦄ ⦃j⦄, Locals hs →
    From (Issued old) ⟨Ω,hs,j⟩ → ¬ Tagged tags j

theorem premise {r : Reading (withRules logicText selection)} (guard : needs tags r = true)
    {σ : Parameter r.names → Ty H Empty} {θ : Given r σ (Names N) Ω}
    (ps : ∀ p ∈ r.body.1, GuardedPremises.Requires C σ θ D p (unit (Names N)) (empty (Names N)) hs) :
    ∃ j, D ⟨Ω,hs,j⟩ ∧ Tagged tags j := by
  obtain ⟨p,mem,ok⟩ := List.any_eq_true.mp guard
  cases p with
  | claim q =>
    obtain ⟨bs,extra,j⟩ := q
    simp only [Bool.and_eq_true,List.isEmpty_iff] at ok
    obtain ⟨⟨rfl,rfl⟩,ok⟩ := ok
    have read := (requires_claim C σ θ D hs _).mp (ps _ mem)
    change D ⟨Ω,writtenHyps hs,SuppliedJudgments.read σ θ [] j⟩ at read
    rw [writtenHyps_eq] at read
    refine ⟨_,read,?_⟩
    split at ok
    · rename_i _ n eq
      exact ⟨n,eq,List.contains_iff_mem.mp ok⟩
    · cases ok
  | _ => cases ok

theorem at_sites (bound : sites.all (Nat.blt · logicText.rules.length) = true)
    (test : checks tags sites = true) {r : Reading logicText}
    (mem : r ∈ part (found logicText) sites) : needs tags r = true := by
  have within : ∀ i ∈ sites, i < logicText.rules.length :=
    fun i m => Nat.blt_eq.mp (List.all_eq_true.mp bound _ m)
  unfold checks at test
  rw [readings_part logic_coded.1 within] at test
  exact List.all_eq_true.mp test _ (List.mem_map_of_mem mem)

theorem supported (C : GuardedPremises.Interpretation (Names N)) {r : Reading logicText}
    (mem : r ∈ found logicText) :
    r.Holds (Names N) C (From (Issued old)) := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  exact ((closed_iff_readings (readings_found logic_coded.1) (Names N) C _).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
      (((pageOf logicText).closed_logic (Names N) C _).mpr closed))).2 r mem

theorem project {r : Reading logicText} (mem : r ∈ found logicText)
    {σ : Parameter r.names → Ty H Empty} {θ : Given r σ (Names N) Ω}
    (ps : ∀ p ∈ r.body.1, GuardedPremises.Requires C σ θ
      (fun q => From (Issued old) q ∧ D q) p (unit (Names N)) (empty (Names N)) hs) :
    ∀ p ∈ r.body.1, GuardedPremises.Requires C σ θ (From (Issued old)) p
      (unit (Names N)) (empty (Names N)) hs := by
  intro p h
  obtain ⟨q,rfl⟩ := claims_of_fitting (fitting_found fits_logic r mem) p h
  exact (requires_claim C σ θ _ hs q).mpr ((requires_claim C σ θ _ hs q).mp (ps _ h)).1

theorem excluded (R : Book N U) {D : ReadbackScope.Reader N U R.names} (C : GuardedPremises.Interpretation (Names N))
    (absent : Without tags R.old) (bound : sites.all (Nat.blt · logicText.rules.length) = true)
    (test : checks tags sites = true) : R.Steps C sites D := by
  intro r mem Γ σ θ facts ps
  have full := mem_of_part mem
  refine ⟨supported C full Γ σ θ facts (project full ps),?_⟩
  intro a b w eq env ctx path ok
  obtain ⟨j,h,tag⟩ := premise (at_sites bound test mem) ps
  exact (absent ok.locals h.1 tag).elim

def numeric : List Nat := evaluated% (["numerals","computes","takes"].map judgmentNames.idxOf)
def fields : List Nat := evaluated%
    (["instance","structure","earlierRecord","selectField"].map judgmentNames.idxOf)

theorem arithmetic (R : Book N U) {D : ReadbackScope.Reader N U R.names} (C : GuardedPremises.Interpretation (Names N))
    (absent : Without numeric R.old) : R.Steps C CoreReadback.arithmetic D :=
  excluded R C absent (by kernel_reflexivity) (by kernel_reflexivity)

theorem records (R : Book N U) {D : ReadbackScope.Reader N U R.names} (C : GuardedPremises.Interpretation (Names N))
    (absent : Without fields R.old) : R.Steps C CoreReadback.records D :=
  excluded R C absent (by kernel_reflexivity) (by kernel_reflexivity)

end
end ReadbackGuards
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
