module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineStages

/-!
# Exact recovery of choices at a particular representative

The packed outcome forgets a particular choice only if all of its
later effects are recovered together. For a finite list of inputs
one common later target can certify all these comparisons.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Derived.Growth (strict alternatives alternative_iff move)

variable {K L M : Language} {D E : IndDiagram Language}

/-- Histories obtained by choosing a controller before the input is
complete. Keep the original domain requirement on every controller. -/
def options (b : K ⟶ L) (p : History K.stage) :=
  {q : History L.stage | admitted b.carries b.term p q}

def Agrees (E : IndDiagram Language) {i : E.I}
    (b : K ⟶ E.F.obj i) (p : History K.stage) :=
  strict.pack E i (alternatives b p) = strict.pack E i (options b p)

/-- Every outcome of any retrospective translation must be accessible
after the same change of target from some safe translation of that
very input. -/
def Recovers (b : K ⟶ L) (v : L ⟶ M) (p : History K.stage) :=
  ∀ q r, b.carries p q → v.carries q r →
    ∃ q', admitted b.carries b.term p q' ∧ v.carries q' r

theorem recovers_iff (b : K ⟶ L) (v : L ⟶ M) (p : History K.stage) :
    Recovers b v p ↔
      histories.direct v (alternatives b p) = histories.direct v (options b p) := by
  constructor
  · intro h
    ext r
    constructor
    · rintro ⟨q,yes,next⟩
      exact h q r ((alternative_iff ..).mp yes) next
    · rintro ⟨q,yes,next⟩
      exact ⟨q,(alternative_iff ..).mpr ((future _ _).allowed _ _ yes),next⟩
  · intro same q r yes next
    have result : r ∈ histories.direct v (alternatives b p) :=
      ⟨q,(alternative_iff ..).mpr yes,next⟩
    rw [same] at result
    exact result

theorem recovery_iff {i : E.I} (b : K ⟶ E.F.obj i) (p : History K.stage) :
    Agrees E b p ↔ ∃ j, ∃ v : i ⟶ j, Recovers b (E.F.map v) p := by
  simp only [recovers_iff]
  exact strict.pack_eq_at (X := E) (i := i) _ _

theorem Sustainable.agrees {i : E.I} {b : K ⟶ E.F.obj i}
    (h : Sustainable b) (p : History K.stage) : Agrees E b p := by
  have same : alternatives b p = options b p := by
    ext q
    change q ∈ alternatives b p ↔ admitted b.carries b.term p q
    unfold Sustainable at h
    rw [h,alternative_iff]
  unfold Agrees
  rw [same]

theorem move_iff {f : D.value ⟶ E.value} {i : D.I} {j : E.I}
    {b : D.F.obj i ⟶ E.F.obj j} (rep : Represents f i j b)
    (p : History (D.F.obj i).stage) :
    move f (strict.pack D i {p}) = strict.pack E j (options b p) ↔
      ∃ k, ∃ v : j ⟶ k, Recovers b (E.F.map v) p := by
  rw [Derived.Growth.on_history rep]
  exact recovery_iff b p

theorem common {I : Type} [Finite I] {i : E.I} (b : K ⟶ E.F.obj i)
    (inputs : I → History K.stage) :
    (∀ n, Agrees E b (inputs n)) ↔ ∃ j, ∃ v : i ⟶ j, ∀ n k, ∀ w : j ⟶ k,
      Recovers b (E.F.map (v ≫ w)) (inputs n) := by
  obtain ⟨j,v,see⟩ := Derived.Growth.together (X := E) i
    (fun n => alternatives b (inputs n)) (fun n => options b (inputs n))
  constructor
  · intro h
    exact ⟨j,v,fun n k w => (recovers_iff ..).mpr ((see n k w).mp (h n))⟩
  · rintro ⟨l,u,all⟩ n
    exact (recovery_iff ..).mpr ⟨l,u ≫ 𝟙 l,all n l (𝟙 l)⟩

/-- If no target history can disappear under growth, a rule with
at least one declared outcome must already have an online response
for agreement to be possible at this representative. -/
theorem necessary {i : E.I} (b : K ⟶ E.F.obj i) (p : History K.stage)
    (live : histories.Serial E) (planned : ∃ q, b.carries p q)
    (h : Agrees E b p) : ∃ u : Controller K.stage (E.F.obj i).stage b.term, Selects b.carries u := by
  obtain ⟨q,ok⟩ := planned
  obtain ⟨j,v,keeps⟩ := (recovery_iff ..).mp h
  obtain ⟨r,out⟩ := live v q
  obtain ⟨_,⟨u,yes,_⟩,_⟩ := keeps q r ok out
  exact ⟨u,yes⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
