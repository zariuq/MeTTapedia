module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

public import Mettapedia.GSLT.Memo.PositiveReads
public import Mettapedia.TypeTheory.ProofRelevantRouteFamilyBridge

/-!
# Transport along an interpretation, under revisable permissions

An indexed family specifies the mathematical operation. A program
consulting current observations decides whether to perform it. The
permission can depend on the input witness. Exact sequential checking
makes these partial operations compose, but also puts a limit on which
route equations they can respect.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewedFamilies

open _root_.CategoryTheory
open Mettapedia.TypeTheory.CategoryIndexedFamilyCwf
open Mettapedia.GSLT.Memo PositiveReads

universe u v
variable {Γ : Context.{u}} {F : IndexedFamily Γ} {P : Type v} {a b d : Γ}

/-- The empty trip needs no review. A composite passes exactly when both
stages do, the second on the value delivered by the first. -/
structure Review (F : IndexedFamily Γ) (P : Type v) where
  ask : ∀ {a b : Γ}, (a ⟶ b) → F.obj a → Calls P Bool Bool
  stay : ∀ (a : Γ) (x : F.obj a) (w : Set P), passes id (ask (𝟙 a) x) w
  then_iff : ∀ {a b d : Γ} (p : a ⟶ b) (q : b ⟶ d) (x : F.obj a) (w : Set P),
    passes id (ask (p ≫ q) x) w ↔
      passes id (ask p x) w ∧ passes id (ask q (F.map p x)) w

namespace Review

variable (R : Review F P)

def allowed (p : a ⟶ b) (x : F.obj a) (w : Set P) := passes id (R.ask p x) w

open Classical in
noncomputable def act (w : Set P) (p : a ⟶ b) (x : F.obj a) : Option (F.obj b) :=
  if R.allowed p x w then some (F.map p x) else none

theorem sequential (w : Set P) (p : a ⟶ b) (q : b ⟶ d) (x : F.obj a) :
    R.act w (p ≫ q) x = (R.act w p x).bind (R.act w q) := by
  by_cases first : R.allowed p x w
  · have eq : R.allowed (p ≫ q) x w = R.allowed q (F.map p x) w := by
      exact propext ((R.then_iff p q x w).trans (and_iff_right first))
    rw [act, act, ite_eq_left first, Option.bind_some, act, F.map_comp_apply]
    split <;> split <;> first | rfl | exact False.elim (by grind)
  · have denied : ¬R.allowed (p ≫ q) x w := fun ok => first ((R.then_iff p q x w).mp ok).1
    rw [act, ite_eq_right denied, act, ite_eq_right first]
    rfl

/-- If the route is undone *as an equality of this category*, it cannot
need a revocable grant. This does not apply to a pair of arrows whose
values round-trip but whose proof histories are distinct. -/
theorem split_free (p : a ⟶ b) (q : b ⟶ a) (undo : p ≫ q = 𝟙 a) (x : F.obj a) (w : Set P) :
    R.allowed p x w := by
  apply ((R.then_iff p q x w).mp _).1
  rw [undo]
  exact R.stay a x w

/-- A program need only know that there was a route. It is not given a
path identifier, even when it runs after the permissions have changed. -/
def Forgets : Prop :=
  ∃ run : ∀ {a b : Γ}, Set P → Nonempty (a ⟶ b) → F.obj a → Option (F.obj b),
    ∀ {a b : Γ} (w : Set P) (p : a ⟶ b) (x : F.obj a), run w ⟨p⟩ x = R.act w p x

theorem issued (w : Set P) (p : a ⟶ b) (x : F.obj a) (y : F.obj b) :
    R.act w p x = some y ↔ R.allowed p x w ∧ F.map p x = y := by
  unfold act
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-- Hypothesis: every operation can be exercised in some stock. Without
it, differences between two permanently refused outputs can be hidden. -/
theorem forgets_iff (usable : ∀ {a b : Γ} (p : a ⟶ b) (x : F.obj a), ∃ w, R.allowed p x w) :
    R.Forgets ↔ Nonempty (ThinDescent F) ∧
      ∀ {a b : Γ} (p q : a ⟶ b) (x : F.obj a) (w : Set P),
        R.allowed p x w ↔ R.allowed q x w := by
  rw [ThinDescent.nonempty_iff_parallelInvariant]
  constructor
  · rintro ⟨run,law⟩
    have crosses {a b : Γ} (p q : a ⟶ b) (x : F.obj a) (w : Set P)
        (ok : R.allowed p x w) : R.allowed q x w ∧ F.map q x = F.map p x := by
      apply (R.issued ..).mp
      rw [← law w q x]
      exact (law w p x).trans ((R.issued ..).mpr ⟨ok,rfl⟩)
    exact ⟨fun p q x => by
      obtain ⟨w,ok⟩ := usable q x
      exact (crosses q p x w ok).2,
      fun p q x w => ⟨fun h => (crosses p q x w h).1,fun h => (crosses q p x w h).1⟩⟩
  · rintro ⟨same,ok⟩
    refine ⟨fun w h x => R.act w (Classical.choice h) x, ?_⟩
    intro a b w p x
    let q := Classical.choice (show Nonempty (a ⟶ b) from ⟨p⟩)
    change R.act w q x = R.act w p x
    by_cases h : R.allowed p x w
    · exact ((R.issued ..).mpr ⟨(ok p q x w).mp h,same q p x⟩).trans
        ((R.issued ..).mpr ⟨h,rfl⟩).symm
    · rw [act, ite_eq_right (mt (ok q p x w).mp h), act, ite_eq_right h]

open Mettapedia.GSLT.Dynamics.SupportProfiles

/-- For each pair of paths and input, the permission part of the test
is finite. The number of paths or of possible inputs need not be finite. -/
theorem finite_test [DecidableEq P]
    (clean : ∀ {a b : Γ} (p : a ⟶ b) (x : F.obj a), conflicts id (R.ask p x) = [])
    (enabled : ∀ {a b : Γ} (p : a ⟶ b) (x : F.obj a), R.allowed p x Set.univ) :
    R.Forgets ↔ Nonempty (ThinDescent F) ∧
      ∀ {a b : Γ} (p q : a ⟶ b) (x : F.obj a),
        basis id (candidates id (R.ask p x)) = basis id (candidates id (R.ask q x)) := by
  rw [R.forgets_iff (fun p x => ⟨_,enabled p x⟩)]
  exact and_congr_right fun _ =>
    ⟨fun h {_ _} p q x => (PositiveReads.compare_iff id _ _ (clean p x) (clean q x)).mp (h p q x),
     fun h {_ _} p q x => (PositiveReads.compare_iff id _ _ (clean p x) (clean q x)).mpr (h p q x)⟩

end Review

open Mettapedia.GSLT.ProofRelevant
open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.TypeTheory.ProofRelevantRouteFamilyBridge

section Steps

variable {S : ProofRelevantGSLT.{u}} (label : ∀ {a b}, S.steps.Evidence a b → P)
  {i j k : EvidenceObject S}

/-- Reading one grant per generating step works in the free history
category. Two steps can use the same grant. -/
def checkPath : {i j : EvidenceObject S} → EvidencePath S i j → Calls P Bool Bool
  | _,_,.refl _ => .pure true
  | _,_,.cons e r => .call (label e) fun ok => if ok then checkPath r else .pure false

theorem check_append (p : EvidencePath S i j) (q : EvidencePath S j k) (w : Set P) :
    passes id (checkPath label (p.append q)) w ↔
      passes id (checkPath label p) w ∧ passes id (checkPath label q) w := by
  induction p with
  | refl => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | cons e r ih =>
    cases h : answers w (label e) <;>
      simp [passes, Route.append, checkPath, Calls.run,h] at ih ⊢
    exact ih q

def perStep (family : IndexedFamily (evidenceContext S)) : Review family P where
  ask p _ := checkPath label p
  stay _ _ _ := rfl
  then_iff p q _ w := check_append label p q w

theorem perStep_enabled (family : IndexedFamily (evidenceContext S))
    (p : EvidencePath S i j) (x : family.obj i) :
    (perStep label family).allowed p x Set.univ := by
  change passes id (checkPath label p) Set.univ
  clear x
  induction p with
  | refl => rfl
  | cons e r ih =>
    have ok : answers (Set.univ : Set P) (label e) = true := yes.mpr (Set.mem_univ _)
    simpa [passes, checkPath, Calls.run, ok] using ih

theorem perStep_clean [DecidableEq P] (p : EvidencePath S i j) :
    conflicts id (checkPath label p) = [] := by
  apply (check_exact ..).mpr
  intro v w sub
  induction p with
  | refl => exact fun _ => rfl
  | cons e r ih =>
    cases h : answers v (label e)
    · simp [passes,checkPath,Calls.run,h]
    · have kept : answers w (label e) = true := yes.mpr (sub (yes.mp h))
      simpa [passes,checkPath,Calls.run,h,kept] using ih

end Steps

namespace Communication

open Rho
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.TypedCommunicationProtocol

def reviewed (family : IndexedFamily communicationContext) : Review family ℕ :=
  perStep (S := revisionedTypedCommSystem) (fun e => e.1) family

/-- Even on the very same typed communication occurrence, two revision
tags require different tokens. The input type may depend on the source. -/
theorem separate (family : IndexedFamily communicationContext)
    (x : family.obj closedNilCommData.source) :
    (reviewed family).allowed zeroRevisionPath x {0} ∧
    ¬ (reviewed family).allowed oneRevisionPath x {0} := by
  have ok : answers ({0} : Set ℕ) 0 = true := yes.mpr rfl
  have noGrant : answers ({0} : Set ℕ) 1 = false := no.mpr (by decide)
  change Calls.run (answers ({0} : Set ℕ))
      (.call 0 fun b => if b then .pure true else .pure false) = true ∧
    ¬ Calls.run (answers ({0} : Set ℕ))
      (.call 1 fun b => if b then .pure true else .pure false) = true
  simp [Calls.run,ok,noGrant]

/-- With both grants present, the dependent history itself distinguishes
the actions. -/
theorem retained :
    let x := Mettapedia.GSLT.Ultrainfinite.Route.refl
      (Step := revisionedTypedCommSystem.steps.Evidence) closedNilCommData.source
    let R := reviewed communicationHistoryFamily
    R.act Set.univ zeroRevisionPath x ≠ R.act Set.univ oneRevisionPath x := by
  intro x R eq
  have full (p : CommunicationPath closedNilCommData.source closedNilCommData.target) :
      R.allowed p x Set.univ :=
    perStep_enabled (S := revisionedTypedCommSystem) (fun e => e.1) communicationHistoryFamily p x
  have wrong := ((R.issued Set.univ zeroRevisionPath x _).mp
    (eq.trans ((R.issued _ oneRevisionPath _ _).mpr ⟨full _,rfl⟩))).2
  exact communicationHistoryFamily_distinguishes_revisions wrong

/-- An ordinary Boolean payload reaches the same value along every path.
It is the request to *use* the path which prevents erasure here. -/
theorem payload_only :
    let plain := Canary.constantBoolFamily communicationContext
    Nonempty (ThinDescent plain) ∧ ¬ (reviewed plain).Forgets := by
  intro plain
  refine ⟨Canary.constantBool_descends _,fun forget => ?_⟩
  have full {a b : communicationContext} (p : a ⟶ b) (x : plain.obj a) :
      ∃ w, (reviewed plain).allowed p x w :=
    ⟨_,perStep_enabled (S := revisionedTypedCommSystem) (fun e => e.1) plain p x⟩
  obtain ⟨ok,refused⟩ := separate plain (ULift.up true)
  exact refused ((((reviewed plain).forgets_iff full).mp forget).2
    zeroRevisionPath oneRevisionPath (ULift.up true) {0} |>.mp ok)

end Communication

namespace TwoReaders

open _root_.CategoryTheory.Limits WalkingParallelPair

abbrev sites : Context.{0} := Cat.of WalkingParallelPair

def encode : Bool → Fin 3 := fun x => if x then 2 else 1

/-- Two readers convert a bit into the same nonzero code in a larger
alphabet. Each consults the two grants in the opposite order. -/
def codes : IndexedFamily sites := parallelPair (TypeCat.ofHom encode) (TypeCat.ofHom encode)

def tryBoth (first x : Bool) : Calls (Bool × Bool) Bool Bool :=
  .call (x,first) fun ok => if ok then .pure true else .call (x,!first) .pure

def policy : Review codes (Bool × Bool) where
  ask {_ _} p := match p with
    | .id _ => fun _ => .pure true
    | .left => tryBoth false
    | .right => tryBoth true
  stay _ _ _ := rfl
  then_iff := by
    rintro _ _ _ ⟨⟩ ⟨⟩ x w
    all_goals first | exact ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩ | exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

theorem approvals (first x : Bool) (w : Set (Bool × Bool)) :
    passes id (tryBoth first x) w ↔ (x,false) ∈ w ∨ (x,true) ∈ w := by
  cases first <;> by_cases l : (x,false) ∈ w <;> by_cases r : (x,true) ∈ w <;>
    simp [passes,tryBoth,Calls.run,answers,l,r]

theorem forgets : policy.Forgets := by
  have full : ∀ {i j : sites} (p : i ⟶ j) (x : codes.obj i), ∃ w, policy.allowed p x w := by
    rintro _ _ ⟨⟩ x
    · exact ⟨_,(approvals false x Set.univ).mpr (.inl (Set.mem_univ _))⟩
    · exact ⟨_,(approvals true x Set.univ).mpr (.inl (Set.mem_univ _))⟩
    · exact ⟨∅,rfl⟩
  apply (policy.forgets_iff full).mpr
  constructor
  · apply (ThinDescent.nonempty_iff_parallelInvariant _).mpr
    rintro _ _ ⟨⟩ ⟨⟩ x <;> rfl
  · rintro _ _ ⟨⟩ ⟨⟩ x w
    all_goals first
      | rfl
      | exact (approvals false x w).trans (approvals true x w).symm
      | exact (approvals true x w).trans (approvals false x w).symm

theorem observed_order :
    (tryBoth false true).trace (fun xy => !xy.2) = [(true,false)] ∧
    (tryBoth true true).trace (fun xy => !xy.2) = [(true,true),(true,false)] := by decide

end TwoReaders
end Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewedFamilies
