module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixTables

/-!
# Run the synthesized controllers on live scripts

A passing table classifies every pair, including pairs absent from
the table. If it fails, each returned exception is impossible even
for an infinite family staying within the table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)

variable (f : State A → State B) (t : Table A B)

def interpreter : Arrow ⟨A⟩ ⟨B⟩ :=
  controllers f {u | u ∈ compile f t}

theorem runs (p : History A) (q : History B) :
    (interpreter f t).carries p q ↔ ∃ rs, rs ∈ accepted (lookup t) f p q :=
  (reflects ..).trans (effective ..)

theorem licensed (p : History A) (q : History B) (h : (interpreter f t).carries p q) :
    (p,q) ∈ t :=
  (lookup_iff ..).mp (included _ ((reflects ..).mp h))

theorem refusal_iff (p : History A) (q : History B) :
    (p,q) ∈ uncovered f t ↔ (p,q) ∈ t ∧ ¬(interpreter f t).carries p q := by
  rw [uncovered,List.mem_filter,runs]
  change ((p,q) ∈ t ∧ (accepted (lookup t) f p q).isEmpty = true) ↔ _
  cases accepted (lookup t) f p q <;> simp

theorem full (ok : (uncovered f t).isEmpty = true) (p : History A) (q : History B) :
    (interpreter f t).carries p q ↔ (p,q) ∈ t := by
  refine ⟨licensed f t p q,fun h => ?_⟩
  have empty : uncovered f t = [] := by cases e : uncovered f t <;> simp_all
  by_contra no
  have contradiction := (refusal_iff f t p q).mpr ⟨h,no⟩
  rw [empty] at contradiction
  cases contradiction

theorem exact_presentation :
    (uncovered f t).isEmpty = true ↔ ∀ p q, (interpreter f t).carries p q ↔ (p,q) ∈ t := by
  refine ⟨full f t,fun h => (decides f t).mpr ?_⟩
  exact ⟨{u | u ∈ compile f t},fun p q => (h p q).symm⟩

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

theorem live (p : History A) (q : History B) :
    Live.translates X a prior (interpreter f t)
        (Live.encode X a prior ⟨A⟩ p) (Live.encode X a prior ⟨B⟩ q) ↔
      (p,q) ∈ t ∧ (p,q) ∉ uncovered f t := by
  rw [Live.transport,refusal_iff]
  have ok := licensed f t p q
  tauto

theorem live_full (ok : (uncovered f t).isEmpty = true) (p : History A) (q : History B) :
    Live.translates X a prior (interpreter f t)
        (Live.encode X a prior ⟨A⟩ p) (Live.encode X a prior ⟨B⟩ q) ↔
      (p,q) ∈ t :=
  (Live.transport ..).trans (full f t ok p q)

theorem via (g : State B → State C) (v : Table B C)
    (a₀ : (uncovered f t).isEmpty = true) (a₁ : (uncovered g v).isEmpty = true)
    (p : History A) (r : History C) :
    Live.translates X a prior (compose (interpreter f t) (interpreter g v))
        (Live.encode X a prior ⟨A⟩ p) (Live.encode X a prior ⟨C⟩ r) ↔
      ∃ q, (p,q) ∈ t ∧ (q,r) ∈ v := by
  rw [Live.transport]
  change (∃ q, (interpreter f t).carries p q ∧ (interpreter g v).carries q r) ↔ _
  simp only [full f t a₀,full g v a₁]

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
