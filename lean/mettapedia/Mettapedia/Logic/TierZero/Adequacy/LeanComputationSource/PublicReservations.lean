module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicContinuation

/-!
# Static reservations for an ordinary prefix

An ordinary publication has exactly one record and cannot add a
projectable type. Fresh external addresses give distinct record names
because the directory recovers the address of every emitted name.
No assumption about the term comparisons is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open DeclarationOrder (Library after)
open Articles (Policy publishing)
open OriginalArticle (Steps)
open FamilyControls (Directory environment)
open OrdinaryAgreement (Distinct)
open OrdinaryPrefix (active Prefix)
open CanonicalSchedule (Item alphabet owner exports slot)
open OrdinaryArticleAgreement (Action Encoding publications)
open ArticleJoining (lift)
open RawPublications (Reserved Fits)
open PublicationSlots (Paired)

namespace PublicPrefix

noncomputable section

/-- All names emitted by every standard item are left for the suffix.
Unpublished definitions and questions reserve no names. -/
def Apart (xs : List Action) :=
  ∀ c ∈ publications xs, ∀ i, c.name ∉ exports i

variable {N : Type} {M : Places N} {d : Directory N} {refer : N → Name} {old : Library N}
    {t : Theory} {f : Item → N} {α : AxiomPolicy} {p : Policy} {xs : List Action}

theorem records (t : Theory) (xs : List Action) :
    IndependentFamilies.names t (MixedArticleAgreement.publications (xs.map lift)) =
      (publications xs).map ConstInfo.name := by
  rw [ArticleJoining.issued]
  induction publications xs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons,IndependentFamilies.cons,ih]; rfl

theorem reserved {a : N} {S : Files.Says N} {ci : ConstInfo} (names : ∀ i, refer (f i) = owner i)
    (line : OrdinaryPrefix.Line M d refer a S ci) (apart : ∀ i, ci.name ∉ exports i) :
    Reserved (alphabet f) t a S (.constant ci) := by
  have paired (i : Item) : Paired (slot f true i) t a S (.constant ci) := by
    have ne : owner i ≠ ci.name := fun eq => apart i (eq ▸ CanonicalSchedule.included i)
    refine .inr ⟨fun hit => ne ((names i).symm.trans ((congrArg refer hit.symm).trans line.name)),?_⟩
    exact fun h => ne (List.mem_singleton.mp h)
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact paired .equality
  · exact paired .equivalence
  · exact paired .existence
  · exact paired .quotient

variable [DecidableEq N] {ss : Steps N p} (input : Encoding M d refer α p ss xs)
include input

theorem projections :
    ProjectionUniverses.checked t (MixedArticleAgreement.publications (xs.map lift)) = true := by
  induction input with
  | empty => rfl
  | ask _ _ _ ih => exact ih
  | @publish a S ci ss xs line _ _ ih =>
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih⟩
    cases line.emitted <;> rfl

theorem unique (before : Prefix M d refer old t)
    (scope : (publishing N p).Scoped (old.map Prod.fst) ss) :
    ((publications xs).map ConstInfo.name).Nodup ∧ ∀ c ∈ publications xs, t.env.lookup c.name = none := by
  induction input generalizing old t with
  | empty => exact ⟨.nil,by simp [publications]⟩
  | ask _ _ _ ih => exact ih before scope.2
  | @publish a S ci ss xs line _ _ ih =>
    obtain ⟨distinct,unused⟩ := ih (before.publish line scope.1.1) scope.2
    have avoid (c : ConstInfo) (m : c ∈ publications xs) : c.name ≠ ci.name := by
      intro eq
      have empty := unused c m
      rw [eq] at empty
      cases (Env.lookup_extend_self t.env ci).symm.trans empty
    rw [publications,List.map_cons,List.nodup_cons,List.forall_mem_cons]
    refine ⟨⟨?_,distinct⟩,(before.fresh line).mp scope.1.1,?_⟩
    · intro seen
      obtain ⟨c,m,eq⟩ := List.mem_map.mp seen
      exact avoid c m eq
    · exact fun c m => (Env.lookup_extend_ne _ _ (avoid c m)).symm.trans (unused c m)

theorem fits (scope : (publishing N p).Scoped [] ss) : Fits .empty (xs.map lift) := by
  refine ⟨RawPublications.Space.start.mpr ?_,?_⟩
  · rw [records]
    exact (unique input OrdinaryPrefix.initial scope).1
  · rw [ArticleJoining.requested,List.forall_mem_map]
    exact fun _ _ => .inl ⟨_,rfl⟩

theorem file (before : Prefix M d refer old t) (labels : Distinct d (active d refer))
    (scope : (publishing N p).Scoped (old.map Prod.fst) ss)
    (names : ∀ i, refer (f i) = owner i) (apart : Apart xs) :
    RawArticle.File M (alphabet f) refer α p old t ss (xs.map lift) := by
  induction input generalizing old t with
  | empty => exact .empty
  | @ask S ci ss xs printed auth _ ih =>
    refine .ask (name := ci.name) ?_ (ih before scope.2 apart)
    exact .ordinary (P := active d refer) (root := environment M d ci.uvars) (rule := .scoped)
      (.ordinary (before.exactBook labels _)) (OrdinaryAcceptance.proposal printed) auth
  | @publish a S ci ss xs line auth _ ih =>
    refine .publish ?_ (reserved names line (apart ci List.mem_cons_self))
      (ih (before.publish line scope.1.1) scope.2 (fun c m => apart c (.tail _ m)))
    rw [line.name]
    exact .ordinary (P := active d refer) (root := environment M d ci.uvars) (rule := .scoped)
      (.ordinary (before.exactBook labels _)) (OrdinaryAcceptance.proposal line.emitted) auth

end
end PublicPrefix
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
