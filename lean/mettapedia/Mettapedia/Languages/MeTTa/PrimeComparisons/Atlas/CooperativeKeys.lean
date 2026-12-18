module

public import Mettapedia.GSLT.Logic.ObserverAlignment
public import Mettapedia.Logic.WorldModel.PartialMembership
public import Mettapedia.Logic.WorldModel.ThreeNames
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.PairKeyTransport

/-!
# Comparing independently supplied, checked ledger keys

The client sees a query and a list covering the allowed store. Request
terms and stored terms may admit different helpers. Every released result
agrees with membership at conversion-class addresses. Local checks can
leave the lookup unresolved; an empty roster cannot certify a miss.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CooperativeKeys

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates
open DeclarationBased SharedJudgmentFragment
open Mettapedia.Logic.WorldModel Mettapedia.GSLT ObserverBubble
open ConvertedLedgerMemory ConversionKeys

variable {m : ℕ}

def observe (r : NativeRigidConversion.Roots) : NormalFormObserver (@converts m) where
  normalForm := NativeRigidConversion.discover r
  normalForm_mono := NativeRigidConversion.monotone r
  normalForm_exact h k := (OpaqueRelatorExtension.conversion_iff
    HOLNativeRelatorCompatibility.opacity).trans (NativeRigidConversion.exact_result r h k)

variable {I : Type} (strategy : I → NativeRigidConversion.Roots)

theorem aligned : ObserverAlignment.Aligned (fun i => observe (m := m) (strategy i)) := by
  intro i j _ _ _ _ _ _ l r
  obtain ⟨hl,cl⟩ := NativeRigidConversion.sound (strategy i) l
  obtain ⟨hr,cr⟩ := NativeRigidConversion.sound (strategy j) r
  exact (OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).trans
    (NativeRigidConversion.exact_at hl hr cl cr)

variable (caller : List I) (owners : Tower.Tm m → List I) (fuel : ℕ)

def compare (x y : Tower.Tm m) :=
  ObserverAlignment.pair (fun i => observe (strategy i)) caller (owners y) fuel fuel x y

def search (x : Tower.Tm m) (ledger : List (Tower.Tm m)) :=
  PartialMembership.scan (compare strategy caller owners fuel x) ledger

theorem located {x : Tower.Tm m} {ledger : List (Tower.Tm m)} {b : Bool}
    (found : search strategy caller owners fuel x ledger = some b) :
    address x ∈ ledger.map address ↔ b = true := by
  have observed : (∃ y ∈ ledger, converts x y) ↔ b = true :=
    PartialMembership.sound _ _ (fun _ _ h => (aligned strategy).sound h) found
  rw [← observed,List.mem_map]
  exact ⟨fun ⟨y,mem,eq⟩ => ⟨y,mem,same.mp eq.symm⟩,
    fun ⟨y,mem,eq⟩ => ⟨y,mem,(same.mpr eq).symm⟩⟩

def readout (arg : Tower.Tm m) (ledger : List (Tower.Tm m)) :=
  (search strategy caller owners fuel arg.fst ledger).map (fun b => if b then arg.fst else arg.snd)

theorem readout_correct [DecidableEq (Key m)] (bit : Bool)
    {arg ans : Tower.Tm m} {ledger : List (Tower.Tm m)}
    (out : readout strategy caller owners fuel arg ledger = some ans) :
    ans = ValueKeys.read address (bit,((ledger.map address : List (Key m)) : Multiset (Key m))) arg := by
  obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp out
  have eq := located strategy caller owners fuel h
  simp only [ValueKeys.read,Multiset.mem_coe,eq]

theorem more {x : Tower.Tm m} {ledger : List (Tower.Tm m)} {b : Bool} (k : ℕ)
    (agents : List I) (grants : Tower.Tm m → List I) (le : fuel ≤ k)
    (asked : caller ⊆ agents) (shared : ∀ a, owners a ⊆ grants a)
    (found : search strategy caller owners fuel x ledger = some b) :
    search strategy agents grants k x ledger = some b := by
  refine PartialMembership.refines _ ?_ found
  intro y flag answer
  unfold compare ObserverAlignment.pair at answer ⊢
  split at answer
  · rename_i _ _ a c
    rw [(aligned strategy).more le asked a,(aligned strategy).more le (shared y) c]
    exact answer
  contradiction

namespace Trial

open PairKeyTransport NativeRigidConversion

def procedures : Bool → Roots
  | false => structural
  | true => NativeRigidConversion.Controls.nilCase

/-- Only the requester gets the query; only the holder gets the stored
    term. Both are allowed to release their checked representatives. -/
def role (roster : List Bool) (who : Bool) :=
  if who ∈ roster then [who] else []

def observeAt (roster : List Bool) (n : ℕ) (σ : Sub Tower.Head 2 m) :=
  readout procedures (role roster false) (fun _ => role roster true) n
    (.pair (subst σ rebuilt) (subst σ other)) [subst σ raw]

theorem without_both (L : List Bool) (n : ℕ) (σ : Sub Tower.Head 2 m)
    (missing : false ∉ L ∨ true ∉ L) : observeAt L n σ = none := by
  rcases missing with miss|miss
  · have silent : role L false = [] := by simp [role,miss]
    rw [observeAt,silent]
    rfl
  have silent : role L true = [] := by simp [role,miss]
  have unresolved (x y : Tower.Tm m) :
      compare procedures (role L false) (fun _ => role L true) n x y = none := by
    rw [compare,ObserverAlignment.pair,silent]
    cases ObserverAlignment.first (fun i => observe (procedures i)) (role L false) n x <;> rfl
  simp only [observeAt,readout,search,PartialMembership.scan,unresolved]
  rfl

theorem two_helpers :
    observeAt [true,false] 5 fill = none ∧
    observeAt [true,false] 2 ids = some (.snd (.pair rebuilt other)) ∧
    observeAt [true,false] 6 fill =
      some (.fst (.pair (subst fill rebuilt) (subst fill other))) := by
  decide

end Trial

section Calibration

open ReferenceAlignment Mettapedia.Logic.TheoryModel

variable {A E : Type} [DecidableEq A]

/-- A participant encodes in its local vocabulary and a dictionary
    candidate decodes back into the vocabulary of a comparison. -/
def translated (d c : Dictionaries I A) (i : I) :=
  ObserverAlignment.renamed ((d i).symm.trans (c i))

theorem safe_iff (p : Plan I A E) (d : Dictionaries I A) :
    (∀ c ∈ models agrees (p.evidence d), ObserverAlignment.Aligned (translated d c)) ↔
      p.determines d := by
  rw [p.determines_iff]
  constructor
  · intro all g fits i j
    let c : Dictionaries I A := fun u => (d u).trans (g u)
    have ok : c ∈ models agrees (p.evidence d) := by
      rw [p.consistent]
      intro e
      simpa [c] using fits e
    have edge := (ObserverAlignment.renamed_iff (fun u => (d u).symm.trans (c u))).mp
      (all c ok) i j
    apply Equiv.ext
    intro x
    simpa [c] using DFunLike.congr_fun edge x
  intro h c ok
  exact (ObserverAlignment.renamed_iff _).mpr (h _ ((p.consistent d c).mp ok))

open ThreeNames.Grid (People6 layout probe revision repaired_aligns ambiguous)

/-- An independent release test before and after the extra observation. -/
theorem one_encounter (d : Dictionaries People6 (Fin 3)) :
    ¬ (∀ c ∈ models agrees (layout.evidence d), ObserverAlignment.Aligned (translated d c)) ∧
    ∀ c ∈ models agrees ((Satisfaction.world agrees).revise (layout.evidence d) {probe d}),
      ObserverAlignment.Aligned (translated d c) := by
  rw [revision,safe_iff,safe_iff,Plan.determines_iff,Plan.determines_iff]
  exact ⟨ambiguous,repaired_aligns⟩

end Calibration

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CooperativeKeys
