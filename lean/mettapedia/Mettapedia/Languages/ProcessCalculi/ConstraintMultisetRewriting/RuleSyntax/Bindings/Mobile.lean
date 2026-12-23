module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Repack

/-!
# Sending an executable rule closure

The outer store can contain a rule of a lower universe with its environment
and its annotation. The receiver uses its own interpretation of the imported
signature. It may inspect the code without being able to run every symbol.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Mobile
open Repack
open Worlds.Packages (extend)
open Interface (Frames)

variable {Op : Type → Type → Type 1} {A B Q : Type} {Obj O R : Type 1}
  {Tm : Obj → Type 1} {Hom : Obj → Obj → Type 1} [DecidableEq O]
  (X : Frames Tm Hom) (s : Snapshot (Data Tm (Closure Op A B Q)) O R)

def applies (s : Snapshot (Data Tm (Closure Op A B Q)) O R) (i : O)
    (I : Meaning Op) (a : A) (b : B) (q : Q) :=
  ∃ r ∈ load s i, r.weight = q ∧ r.code.Yields I (r.capture,a) b

/-- Even the receiver's interpretation of the code may be chosen
after transfer. The rule is a variable of the outer program. -/
theorem move (charge : R) (i j : O) (r : Closure Op A B Q) (live : i ∈ s.present)
    (fresh : j ∉ s.present) (input : s.label i = .inr {r}) :
    let Aout := (program (O := O) X (fun _ : Closure Op A B Q => False) charge).execution (extend X _)
    ∃ t, Aout.Moves s t ∧ i ∉ t.present ∧ j ∈ t.present ∧
      ∀ (I : Meaning Op) (a : A) (b : B) (q : Q), applies t j I a b q ↔
        r.weight = q ∧ r.code.Yields I (r.capture,a) b := by
  intro outer
  have cargo : load s i = {r} := by simp [load,input]
  obtain ⟨f,h,_,atEnd,lab⟩ :=
    gather X s (fun _ => False) charge [i] (List.nodup_singleton _) (by simpa)
      (by simp [cargo,input]) j fresh
  have diff : i ≠ j := by rintro rfl; contradiction
  refine ⟨outer.result f h,⟨f,h,rfl⟩,?_,?_,?_⟩
  · rw [atEnd]; simp [diff]
  · rw [atEnd]; simp
  · intro I a b q
    have result : (outer.result f h).label j = .inr {r} := by simpa [cargo] using lab
    simp [applies,load,result]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Mobile
