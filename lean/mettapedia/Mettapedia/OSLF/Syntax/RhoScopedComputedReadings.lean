module

public import Mettapedia.OSLF.Syntax.RhoScopedDecodedConstructors
public import Mathlib.Data.List.Dedup

/-!
# Executable scoped communication and reflection readings

Each communication pairs an input with an output on the same quoted
channel. Reflection ranges over every process origin of a dropped name.
Positions and reassociations may generate repeated copies of a reading.
Here equal readings count once. Distinct readings with the same target
remain available to observers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open RhoScopedFiniteReactions

local instance (Γ : Ctx sig) : DecidableEq (Process Γ) :=
  equationClassDecision Γ Srt.pr

local instance (Γ : Ctx sig) : DecidableEq (Name Γ) :=
  equationClassDecision Γ Srt.nm

abbrev readingEq (Γ : Ctx sig) : DecidableEq (Reading Γ) := by
  intro r s
  cases r <;> cases s <;> simp only [Reading.communication.injEq, Reading.reflection.injEq,
    reduceCtorEq] <;> infer_instance

attribute [local instance] readingEq

def conversations (whole : Process Γ) : List (Reading Γ) :=
  (receivers whole).flatMap fun input =>
    ((senders whole).filter fun output => decide (input.1 = output.1)).map fun output =>
      .communication input.1 output.2 input.2

def reflectionsAt (whole : Process Γ) : List (Reading Γ) :=
  (reflections whole).flatMap fun n => (origins n).map Reading.reflection

theorem conversations_iff (whole : Process Γ)
    (n : Name Γ) (p : Process Γ) (c : Process (Srt.nm :: Γ)) :
    .communication n p c ∈ conversations whole ↔
      (n,c) ∈ inputs whole ∧ (n,p) ∈ outputs whole := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hi, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨m,r⟩, ho, e⟩ := List.mem_map.mp hs
    obtain ⟨ho, he⟩ := List.mem_filter.mp ho
    have same : a = m := of_decide_eq_true he
    subst m
    cases e
    exact ⟨(receivers_iff _ _).mp hi, (senders_iff _ _).mp ho⟩
  · rintro ⟨h,k⟩
    exact List.mem_flatMap.mpr ⟨(n,c), (receivers_iff _ _).mpr h,
      List.mem_map.mpr ⟨(n,p), List.mem_filter.mpr
        ⟨(senders_iff _ _).mpr k, decide_eq_true rfl⟩, rfl⟩⟩

theorem reflectionsAt_iff (whole : Process Γ) (p : Process Γ) :
    .reflection p ∈ reflectionsAt whole ↔ quote p ∈ drops whole := by
  constructor
  · intro h
    obtain ⟨n, hn, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hp, e⟩ := List.mem_map.mp hm
    cases e
    rw [(origins_iff _ _).mp hp]
    exact (reflections_iff _ _).mp hn
  · intro h
    exact List.mem_flatMap.mpr ⟨quote p, (reflections_iff _ _).mpr h,
      List.mem_map.mpr ⟨p, (origins_iff _ _).mpr rfl, rfl⟩⟩

theorem fits_found (whole : Process Γ) (r : Reading Γ) (h : fits whole r) :
    r ∈ conversations whole ++ reflectionsAt whole := by
  have inclusion := components_le h
  apply List.mem_append.mpr
  cases r with
  | communication n p c =>
    change components (join (outputClass n p) (inputClass n c)) ≤ components whole at inclusion
    rw [join_components, output_components, input_components] at inclusion
    exact Or.inl ((conversations_iff _ _ _ _).mpr
      ⟨Multiset.mem_of_le inclusion (by simp), Multiset.mem_of_le inclusion (by simp)⟩)
  | reflection p =>
    change components (drop (quote p)) ≤ components whole at inclusion
    rw [drop_components] at inclusion
    exact Or.inr ((reflectionsAt_iff _ _).mpr
      (Multiset.mem_of_le inclusion (by simp [dropPattern])))

variable (permit : SourceRule → Bool)

def allows (rule : SourceRule) : Prop := permit rule = true

def bounded (whole : Process Γ) (r : Reading Γ) : Bool :=
  decide (read r.source ≤ read whole)

def readings (whole : Process Γ) : List (Reading Γ) :=
  ((conversations whole ++ reflectionsAt whole).filter fun r =>
    permit r.rule && bounded whole r).dedup

theorem readings_nodup (whole : Process Γ) : (readings permit whole).Nodup :=
  List.nodup_dedup _

theorem readings_iff (whole : Process Γ) (r : Reading Γ) :
    r ∈ readings permit whole ↔ fits whole r ∧ allows permit r.rule := by
  rw [readings, List.mem_dedup, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨_,h,k⟩
    exact ⟨of_decide_eq_true (p := read r.source ≤ read whole) k, h⟩
  · rintro ⟨h,k⟩
    exact ⟨fits_found whole r h, k, decide_eq_true (show read r.source ≤ read whole from h)⟩

/-- Agreement with the earlier, choice-based finiteness proof for the
independently specified set of readings. -/
theorem catalogue_eq (whole : Process Γ) :
    (readings permit whole).toFinset = catalogue (allows permit) whole := by
  ext r
  rw [List.mem_toFinset, readings_iff, mem_catalogue]

theorem readings_length (whole : Process Γ) :
    (readings permit whole).length = (catalogue (allows permit) whole).card := by
  rw [← catalogue_eq, List.toFinset_card_of_nodup (readings_nodup _ _)]

end Mettapedia.OSLF.Binding.RhoScopedSearch

