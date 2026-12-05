module

public import Mettapedia.GSLT.Core.HistoryResolver

/-! # Finite control with partial observation and uncontrollable events

A proposed next occurrence may expose only a view of its history and
identity. A supervisor must give the same answer to the same view. The
interface also specifies which visible proposals must always be permitted.
The representation below characterizes realizability under these two
constraints. Only decisions after live histories need agree.
-/
@[expose] public section
namespace Mettapedia.GSLT.HistoryResolver

open Quiver
universe u v
variable {V : Type u} [Quiver.{v} V] {start : V} {I : Type*}

structure Proposal (start : V) where
  {source target : V}
  history : Path start source
  event : source ⟶ target

namespace Proposal

def after (d : Proposal start) : Path start d.target := d.history.cons d.event

end Proposal

/-- An observation interface includes the proposed action. An environment
input marked mandatory can never be vetoed. -/
structure Interface (start : V) (I : Type*) where
  observe : Proposal start → I
  mandatory : I → Prop

namespace Interface

variable (f : Interface start I)

def policy (allow : I → Prop) : Policy start Unit where
  permit h e := allow (f.observe ⟨h,e⟩)
  publish _ _ := False

/-- All restrictions here are on a proposed language of typed finite paths. -/
structure Admissible (L : PrefixProperty start) : Prop where
  root : L (.nil : Path start start)
  closed : ∀ d : Proposal start, L d.after → L d.history
  input : ∀ d : Proposal start, L d.history → f.mandatory (f.observe d) → L d.after
  observable : ∀ d e : Proposal start, L d.history → L e.history →
    f.observe d = f.observe e → L d.after → L e.after

theorem live_iff_admissible (L : PrefixProperty start) :
    (∃ allow : I → Prop, (∀ i, f.mandatory i → allow i) ∧
      ∀ {s} (h : Path start s), (f.policy allow).Live h ↔ L h) ↔ f.Admissible L := by
  constructor
  · rintro ⟨allow, total, agrees⟩
    refine ⟨(agrees .nil).mp trivial, ?_, ?_, ?_⟩
    · intro d next
      exact (agrees d.history).mp ((agrees d.after).mpr next).1
    · intro d live required
      exact (agrees d.after).mp ⟨(agrees d.history).mpr live, total _ required⟩
    · intro d e _ live same next
      have permitted : allow (f.observe d) := ((agrees d.after).mpr next).2
      exact (agrees e.after).mp ⟨(agrees e.history).mpr live, show allow (f.observe e) from same ▸ permitted⟩
  · intro valid
    let allow := fun i => f.mandatory i ∨ ∃ d : Proposal start, f.observe d = i ∧ L d.after
    refine ⟨allow, fun _ => Or.inl, fun {s} h => ?_⟩
    induction h with
    | nil => exact iff_of_true trivial valid.root
    | cons h e ih =>
      let d : Proposal start := ⟨h,e⟩
      change ((f.policy allow).Live h ∧ allow (f.observe d)) ↔ L d.after
      constructor
      · rintro ⟨live, required | ⟨other,same,accepted⟩⟩
        · exact valid.input d (ih.mp live) required
        · exact valid.observable other d (valid.closed other accepted) (ih.mp live) same accepted
      · intro accepted
        exact ⟨ih.mpr (valid.closed d accepted), Or.inr ⟨d,rfl,accepted⟩⟩

end Interface
end Mettapedia.GSLT.HistoryResolver
