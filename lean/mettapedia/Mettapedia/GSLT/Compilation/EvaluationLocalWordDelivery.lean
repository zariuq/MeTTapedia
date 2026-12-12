module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordUniquePublication
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSourceDelivery

/-! # A unique finite publication at every guest allowance

An operand selected by the module reader is a proper subterm, including
the open body selected inside a binder. Substitution can grow the subject;
only contractions pay from the guest allowance.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Control.Sestoft (Term)
open Payload (publicObject)
open PortRules (cells)
open SetExecution (rounds consequence)

/-- Finite publication exists without an input source derivation or a
next-redex witness. A repeated configuration is unnecessary. -/
theorem native_delivers {mode text} (image : Frames.CheckedReading mode text) {start : Pattern}
    (well : Term image.functionLast start) (budget : Nat) :
    ∃ b v hist j, observation b v hist ∈ rounds (consequence (code := image.installed.rows))
      {startRow mode.key start budget} j := by
  obtain ⟨w,r,run⟩ := source_delivers image.source well budget
  obtain ⟨events,_,published⟩ := NativeControl.Runs.budget_publication image well run
  cases r with
  | answer v => exact ⟨false,publicObject v,cells events.reverse,published⟩
  | pending t e => exact ⟨true,publicObject t,cells events.reverse,published.2⟩

theorem exactly_one {lib doc mode name text image} (checked : Frames.verifyReading lib doc mode name text = .ok image)
    {start : Pattern} (well : Term image.functionLast start) (budget : Nat) :
    ∃! obs : Bool × Atom × Atom, ∃ j, observation obs.1 obs.2.1 obs.2.2 ∈ rounds
      (consequence (code := image.installed.rows)) {startRow mode.key start budget} j := by
  obtain ⟨b,v,h,j,seen⟩ := native_delivers image well budget
  refine ⟨(b,v,h),⟨j,seen⟩,?_⟩
  rintro ⟨c,u,g⟩ ⟨k,other⟩
  obtain ⟨rfl,rfl,rfl⟩ := unique_publication checked well other seen
  rfl

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
