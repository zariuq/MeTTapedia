module

public import Mettapedia.OSLF.Syntax.RhoScopedPayloadObservations
public import Mettapedia.OSLF.Syntax.RhoScopedFiniteSuccessorControls

/-!
# Equal delivered names and distinguishable processes in transit

A process and a drop of its quotation have the same quoted name.
Using either as the payload of an isolated communication therefore
gives exactly the same immediate successor for every continuation.
A test of the actual payload distinguishes the two messages without
using any atomic observations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.OSLF.Binding.RhoScopedPayloadObservations

open RhoSchema RhoQuotationClassFibres RhoScopedParallelInventory
open RhoScopedParallelEvents RhoScopedParallelReactiveSystem RhoScopedParallelContexts
open RhoScopedReactionReadout RhoScopedFiniteReactions RhoScopedFiniteSuccessors
open Mettapedia.GSLT.RedexRelativeCongruence
open Mettapedia.GSLT.HigherOrderBisimulation Mettapedia.GSLT.HigherOrderModal

variable {Γ Δ : Ctx sig}

open RhoIntrinsicReadback RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoEquationConstructorControls RhoScopedInstanceReadout RhoCanonicalNamePairs

namespace Messages

def packet (c : Name Γ) (p : Process Γ) (u : Process (Srt.nm :: Γ)) :=
  join (outputClass c p) (inputClass c u)

theorem unique_reading (c : Name Γ) (p : Process Γ) (u : Process (Srt.nm :: Γ))
    {r : Reading Γ} (h : fits (packet c p u) r) : r = .communication c p u := by
  have parts := components_le h
  rw [packet,join_components,output_components,input_components] at parts
  cases r with
  | communication d q v =>
    rw [Reading.source,join_components,output_components,input_components] at parts
    have sent := Multiset.mem_of_le parts (show outputPattern (d,q) ∈ _ from by simp)
    have heard := Multiset.mem_of_le parts (show inputPattern (d,v) ∈ _ from by simp)
    simp only [Multiset.mem_add,Multiset.mem_singleton] at sent heard
    rcases sent with same | clash
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (outputPattern_injective Γ same)
      rcases heard with clash | same
      · simp [inputPattern,outputPattern] at clash
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (inputPattern_injective Γ same)
        rfl
    · simp [inputPattern,outputPattern] at clash
  | reflection body =>
    rw [Reading.source,drop_components] at parts
    have sent := Multiset.mem_of_le parts (show dropPattern (quote body) ∈ _ from by simp [dropPattern])
    simp [dropPattern,inputPattern,outputPattern] at sent

variable (policy : Observations)

theorem itself (r : Reading Γ) :
    report r.source r = ⟨Γ,readingLabel (zero Γ) r,r.target⟩ := by
  simp only [report,missing,outcome,RhoScopedFiniteSuccessors.residual,tsub_self,
    write_zero,join_zero_right]

theorem fires_itself (r : Reading Γ) :
    Act withReflection (readingLabel (zero Γ) r) r.source r.target := by
  have h := report_actual withReflection r.source r trivial
  rw [itself] at h
  exact h

theorem internal {k : vocabulary.Skeleton Γ Γ} (extra : partner k = zero Γ)
    {x : Process Γ} {a : Reply Process k}
    (h : Act withReflection (Γ := Γ) (Δ := Γ) ⟨k,fun i => a (some i)⟩ x (a none)) :
    ∃ r : Reading Γ, fits x r ∧ report x r = record k a := by
  let _ : DecidableEq (Process Γ) := Classical.decEq _
  obtain ⟨r,member,eq⟩ := (report_iff withReflection x (record k a)).mp h
  change r ∈ enabledReadings withReflection x (partner k) at member
  rw [extra] at member
  have used := ((mem_catalogue _ _ r).mp (Finset.mem_filter.mp member).1).1
  rw [join_zero_right] at used
  exact ⟨r,used,eq⟩

theorem result_iff (c : Name Γ) (p : Process Γ) (u : Process (Srt.nm :: Γ)) (y : Process Γ) :
    RhoScopedParallelEvents.Step (rules := sourceRules) (admitted := withReflection) (packet c p u) y ↔
      y = receive (quote p) u := by
  rw [step_iff_actIPO_identity,← arrow_zero,← forget_iff]
  constructor
  · rintro ⟨l,extra,fires⟩
    obtain ⟨r,fit,seen⟩ := internal extra
      (a := reply (X := Process) l.skeleton l.payload y) fires
    rw [unique_reading c p u fit] at seen
    change report (Reading.communication c p u).source _ = _ at seen
    rw [itself] at seen
    exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj seen).2)).2.symm
  · rintro rfl
    exact ⟨_,partner_reading _ _,fires_itself (.communication c p u)⟩

def reflects (Γ : Ctx sig) : Formula vocabulary policy.Atom Γ :=
  .event (reflectionAt (zero Γ)) (n := 0) Fin.elim0 (fun i => Fin.elim0 i)

def sentReflects (c : Name Γ) : Formula vocabulary policy.Atom Γ :=
  .event (message (zero Γ) c) (n := 1) (fun _ => some false) (fun _ => reflects policy Γ)

theorem inspects_message (c : Name Γ) (p : Process Γ) (u : Process (Srt.nm :: Γ)) :
    Holds (system withReflection policy) (sentReflects policy c) (packet c p u) ↔
      Holds (system withReflection policy) (reflects policy Γ) p := by
  let k := message (zero Γ) c
  let r := Reading.communication c p u
  let b := reply (X := Process) k (readingLabel (zero Γ) r).payload r.target
  constructor
  · rintro ⟨a,step,query⟩
    obtain ⟨r',fit,eq⟩ := internal (k := k) (a := a) rfl step
    rw [unique_reading c p u fit] at eq
    change report r.source r = _ at eq
    rw [itself] at eq
    have fixed : b = a := record_injective k eq
    subst a
    exact query 0
  · intro test
    exact ⟨b,fires_itself r,fun _ => test⟩

theorem suspended_reflects : Holds (system withReflection policy) (reflects policy []) suspended := by
  let k := reflectionAt (zero [])
  exact ⟨reply (X := Process) k (fun _ => visible) visible,
    fires_itself (.reflection visible),fun i => Fin.elim0 i⟩

theorem visible_inert : ¬ Holds (system withReflection policy) (reflects policy []) visible := by
  rintro ⟨a,step,_⟩
  obtain ⟨r,fit,_⟩ := internal (k := reflectionAt (zero [])) (a := a) rfl step
  have parts := components_le fit
  change components r.source ≤ components (outputClass (quote (zero [])) (zero [])) at parts
  rw [output_components] at parts
  cases r with
  | communication c p u =>
    rw [Reading.source,join_components,output_components,input_components] at parts
    have count := Multiset.card_le_card parts
    simp at count
  | reflection p =>
    rw [Reading.source,drop_components] at parts
    have same := Multiset.mem_of_le parts (show dropPattern (quote p) ∈ _ from by simp [dropPattern])
    simp [outputPattern,dropPattern] at same

theorem same_immediate_results (c : Name []) (u : Process [Srt.nm]) (y : Process []) :
    RhoScopedParallelEvents.Step (rules := sourceRules) (admitted := withReflection)
      (packet c visible u) y ↔
    RhoScopedParallelEvents.Step (rules := sourceRules) (admitted := withReflection)
      (packet c suspended u) y := by
  rw [result_iff,result_iff,same_actual_name]

theorem separated (c : Name []) (u : Process [Srt.nm]) :
    ¬ (system withReflection policy).Bisimilar [] (packet c visible u) (packet c suspended u) := by
  intro similar
  have question := invariant _ (sentReflects policy c) similar
  rw [inspects_message,inspects_message] at question
  exact visible_inert policy (question.mpr (suspended_reflects policy))

end Messages

end Mettapedia.OSLF.Binding.RhoScopedPayloadObservations
