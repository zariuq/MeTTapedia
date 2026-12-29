module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadIntroductions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicExtension
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Comparison of public recursor heads

Both the member and the target universe participate in comparison. The owner is looked up in the current library with the universe arguments in the order chosen by the author.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace RecursorHeads

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From params context)
open Introductions (Predicate)
open UnseenValues (head sameHead sameHeadAt sameLevel sameLevelAt)
open QuotientMembers (member recursor recursorAt)

def sites : List Nat := evaluated% [names.idxOf "SameRecursor"]

noncomputable section

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("d",head),("e",head),("l",level),("m",level)]
    [("d",0),("e",0),("l",0),("m",0)]
  let d : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 4))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 4))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 4))) .nil
  let m : T (unknowns E) [] level := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (sameHead d e),premise [] (sameLevel l m)],
    sameHead (recursor d l) (recursor e m))

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {C : GuardedPremises.Interpretation B} {D : Predicate B}
    {hs : Facts Judged B Γ} {g h : T B Γ head} {l m : T B Γ level}

theorem use (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)
    (θ : Given clause σ B Γ) :
    let g : T B Γ head := kernel! θ (0 : Fin 4)
    let h : T B Γ head := kernel! θ (1 : Fin 4)
    let u : T B Γ level := kernel! θ (2 : Fin 4)
    let v : T B Γ level := kernel! θ (3 : Fin 4)
    Goes C D hs clause σ θ ↔ (D ⟨Γ,hs,sameHead g h⟩ ∧ D ⟨Γ,hs,sameLevel u v⟩ →
      D ⟨Γ,hs,sameHead (recursor g u) (recursor h v)⟩) := by
  intro g h u v
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,sameHeadAt (image σ) (written g) (written h)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,sameLevelAt (image σ) (written u) (written v)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := sameHeadAt (image σ) (recursorAt (image σ) (written g) (written u))
      (recursorAt (image σ) (written h) (written v)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem congruence (closed : (pageOf logicText).Closed B D)
    (same : D ⟨Γ,hs,sameHead g h⟩) (levels : D ⟨Γ,hs,sameLevel l m⟩) :
    D ⟨Γ,hs,sameHead (recursor g l) (recursor h m)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I clause List.mem_cons_self
  exact (use hs noSorts (four (kernel! g) (kernel! h) (kernel! l) (kernel! m))).mp
    (yes _ _ _ hs) ⟨same,levels⟩

open Files (Names Issued)
open Lean4Lean (VLevel)
open HeadLevels (fromOutside spine)
open Mettapedia.Languages.Lean.Spec
open DeclarationOrder (Library)

variable {N : Type} (M : Places N) (I : GuardedPremises.Interpretation (Names N))
    {old : Library N} {U : Nat} {a b : N} {us vs : List VLevel}

include I in
theorem agree (left : ∀ u ∈ us, u.WF U) (right : ∀ u ∈ vs, u.WF U) :
    From (Issued old) ⟨params U,context N U,
      sameHead (spine (LevelFacts.read M U) a us) (spine (LevelFacts.read M U) b vs)⟩ ↔
      a = b ∧ a ∈ old.map Prod.fst ∧ List.Forall₂ (· ≈ ·) us vs := by
  rw [← List.forall₂_reverse_iff]
  refine HeadLevels.fromOutside_iff ?_ ?_ _ (LevelFacts.levels M I old)
    (fun u hit => left _ (List.mem_reverse.mp hit))
    (fun u hit => right _ (List.mem_reverse.mp hit))
  · intro j h
    obtain ⟨x,rfl⟩ := (LevelFacts.in_file N U j).mp h
    nofun
  · intro j h
    obtain ⟨x,rfl⟩ := (LevelFacts.in_file N U j).mp h
    nofun

open PublicPage (Page)
open PublicPage.Page (owner)
open PublicAnswers (record destination)
open FieldIndices.Scope (position)
open Mettapedia.Languages.Lean.Spec.Revision
open MotiveSpecialization (target)
open IssuedRecursor (update)

variable {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory} {M : Places N}
    (page : Page M t v r) (interp : GuardedPremises.Interpretation (Names N))
    {i : Nat} {u w : VLevel}

include interp in
theorem owner_iff :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,sameHead (owner M r a) (owner M r b)⟩ ↔
      a = b ∧ a ∈ old.map Prod.fst := by
  have well := TelescopePublication.parameters r.d.uvars
  exact (agree M interp well well).trans (and_congr_right (fun _ =>
    and_iff_left (forall₂_equiv_refl _)))

theorem wf (ok : u.WF r.d.uvars) : (target page.policy u).WF r.d.uvars := by
  rw [target]
  split
  · exact ok
  · trivial

include interp in
theorem target_iff (left : u.WF r.d.uvars) (right : w.WF r.d.uvars) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
      sameLevel (destination page u) (destination page w)⟩ ↔
        (page.policy.large = true → u ≈ w) := by
  simp only [destination,page.levels]
  rw [LevelFacts.levels M interp old (wf page left) (wf page right)]
  unfold target
  split
  · exact ⟨fun h _ => h,fun h => h (by assumption)⟩
  · exact iff_of_true (VLevel.equiv_def.mpr (fun _ => rfl)) (fun h => absurd h (by assumption))

include interp in
theorem comparison (present : a ∈ old.map Prod.fst)
    (left : u.WF r.d.uvars) (right : w.WF r.d.uvars)
    (equal : page.policy.large = true → u ≈ w) (i : Nat) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
      sameHead (record page a u i) (record page a w i)⟩ := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  have same := (owner_iff (r := r) (M := M) (a := a) (b := a) (old := old) interp).mpr ⟨rfl,present⟩
  exact congruence closed (HeadIntroductions.member closed (position i) same)
    ((target_iff page interp left right).mpr equal)

include interp in
/-- The extension is ordered and safe. The checked type is used
for the left occurrence and compared with the right one. -/
theorem application (checked : PublicExtension.Consequences page a old)
    (safe : r.isUnsafe = false) (inside : i < r.d.ntypes)
    (left : u.WF r.d.uvars) (right : w.WF r.d.uvars)
    (equal : page.policy.large = true → u ≈ w) :
    ∃! ty, (PublicAnswers.familyScope page a u).write (PublicAnswers.signature page u i) = some ty ∧
      From (Issued (update page a old)) ⟨params r.d.uvars,context N r.d.uvars,UnseenValues.convert
        (UnseenValues.const (record page a u i)) (UnseenValues.const (record page a w i)) ty⟩ := by
  have present : a ∈ (update page a old).map Prod.fst := by
    rw [update,safe,ite_eq_right (by decide),List.map_cons]
    exact List.mem_cons_self
  obtain ⟨ty,⟨written,said⟩,_⟩ := checked.typed u left i inside
  refine ⟨ty,⟨written,HeadInstantiation.constant_step said
    (comparison page interp present left right equal i)⟩,fun other ok => ?_⟩
  exact Option.some.inj (ok.1.symm.trans written)

end

end RecursorHeads
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
