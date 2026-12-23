module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineSingle

/-!
# Composing choices through a partial second stage

Stagewise guarantees have a precise limit. Different allowed middle
histories may disagree about whether the continuation exists. The
condition on each actual controller can be weaker than the condition
for every choice of controllers.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable (R : RelationAt A B) (S : RelationAt B C)

/-- The domain of the relation through both stages is existential
in the intermediate choice. -/
def through (p : History A) (z : History C) := ∃ q, R p q ∧ S q z

/-- A call with at least one route must be able to use the particular
intermediate result selected by the first translator. -/
def Continues (u : Controller A B f) :=
  ∀ p q z, through R S p z → u.image p = some q → ∃ w, S q w

def Compatible :=
  ∀ p q z, through R S p z → R p q → ∃ w, S q w

variable {R S} {u : Controller A B f} {v : Controller B C g}

theorem composition_iff (a : Selects R u) (b : Selects S v) :
    Selects (through R S) (u.compose v) ↔ Continues R S u := by
  constructor
  · intro composed p q z route chosen
    obtain ⟨w,ok⟩ := composed.covers p z route
    rw [Controller.images,chosen,Option.bind_some] at ok
    exact ⟨w,b.sound _ _ ok⟩
  · intro safe
    constructor
    · intro p z hit
      rw [Controller.images] at hit
      obtain ⟨q,left,right⟩ := Option.bind_eq_some_iff.mp hit
      exact ⟨q,a.sound _ _ left,b.sound _ _ right⟩
    · intro p z route
      obtain ⟨y,h,k⟩ := route
      obtain ⟨q,left⟩ := a.covers p y h
      obtain ⟨w,next⟩ := safe p q z ⟨y,h,k⟩ left
      obtain ⟨r,right⟩ := b.covers q w next
      exact ⟨r,by rw [Controller.images,left,Option.bind_some,right]⟩

theorem Compatible.compose (h : Compatible R S) (a : Selects R u) (b : Selects S v) :
    Selects (through R S) (u.compose v) :=
  (composition_iff a b).mpr (fun p q z route yes => h p q z route (a.sound _ _ yes))

/-- The condition is exact once all first-stage alternatives can be
chosen without foresight. A single valid second translator suffices
for the test. -/
theorem every_composition (all : admitted R f = R) (b : Selects S v) :
    (∀ u : Controller A B f, Selects R u → Selects (through R S) (u.compose v)) ↔
      Compatible R S := by
  constructor
  · intro ok p q z route yes
    rw [← all] at yes
    obtain ⟨u,h,sent⟩ := yes
    exact (composition_iff h b).mp (ok u h) p q z route sent
  · exact fun h _ a => h.compose a b

theorem full_composite (compatible : Compatible R S)
    (left : admitted R f = R) (right : admitted S g = S) :
    admitted (through R S) (g ∘ f) = through R S := by
  funext p z
  apply propext
  refine ⟨(future _ _).allowed p z,?_⟩
  rintro ⟨q,a,b⟩
  rw [← left] at a
  rw [← right] at b
  obtain ⟨u,yes,x⟩ := a
  obtain ⟨v,ok,y⟩ := b
  exact ⟨u.compose v,compatible.compose yes ok,by rw [Controller.images,x,Option.bind_some,y]⟩

theorem total_compatible (R : RelationAt A B) (total : ∀ q, ∃ z, S q z) : Compatible R S :=
  fun _ q _ _ _ => total q

/-- A function on complete histories can be composable even though
its implementation might require lookahead. Here these properties
are kept separate. -/
theorem single_compatible (unique : Single R) (S : RelationAt B C) : Compatible R S := by
  rintro p q z ⟨q',left,right⟩ chosen
  rw [unique p q q' chosen left]
  exact ⟨z,right⟩

theorem compatible_iff (R : RelationAt A B) (S : RelationAt B C) :
    Compatible R S ↔
      ∀ p q q', R p q → R p q' → ((∃ z, S q z) ↔ ∃ z, S q' z) := by
  constructor
  · intro ok p q q' h h'
    constructor
    · rintro ⟨z,sz⟩
      exact ok _ _ z ⟨q,h,sz⟩ h'
    · rintro ⟨z,sz⟩
      exact ok _ _ z ⟨q',h',sz⟩ h
  · rintro same p q z ⟨q',h,m⟩ h'
    exact (same _ _ _ h h').mp ⟨z,m⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
