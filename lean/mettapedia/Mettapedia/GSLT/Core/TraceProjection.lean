module

public import Mettapedia.GSLT.Core.ComputationQuotient

/-! # Changing the resolution of a finite execution trace

The state reader can forget private state. The event reader can rename an
event or hide it. Exact finite observations require sound projection of each
inner step and realization of each outer step from every related starting
state. Both requirements survive composition, including a second reader
which hides events that the first reader retained.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.TraceProjection
open ComputationQuotient.Split (Trace)

variable {X Y Z A B C : Type*}

structure Reading (X A Y B : Type*) where
  state : X → Y
  event : A → Option B

def Reading.comp (p : Reading X A Y B) (q : Reading Y B Z C) : Reading X A Z C :=
  ⟨q.state ∘ p.state, fun a => (p.event a).bind q.event⟩

def Exact (p : Reading X A Y B) (fine : A → X → X → Prop) (outer : B → Y → Y → Prop) : Prop :=
  ∀ x word out, Trace outer (p.state x) word out ↔
    ∃ w y, Trace fine x w y ∧ w.filterMap p.event = word ∧ p.state y = out

private theorem append_trace {step : A → X → X → Prop} {x y z : X} {xs ys}
    (first : Trace step x xs y) (second : Trace step y ys z) : Trace step x (xs ++ ys) z := by
  induction first with
  | nil => exact second
  | cons head _ ih => exact .cons head (ih second)

def SoundSteps (p : Reading X A Y B) (fine : A → X → X → Prop) (outer : B → Y → Y → Prop) : Prop :=
  ∀ {x y a}, fine a x y → Trace outer (p.state x) ([a].filterMap p.event) (p.state y)

def LiftsSteps (p : Reading X A Y B) (fine : A → X → X → Prop) (outer : B → Y → Y → Prop) : Prop :=
  ∀ {x out b}, outer b (p.state x) out →
    ∃ w y, Trace fine x w y ∧ w.filterMap p.event = [b] ∧ p.state y = out

theorem exact_iff_steps (p : Reading X A Y B) (fine : A → X → X → Prop) (outer : B → Y → Y → Prop) :
    Exact p fine outer ↔ SoundSteps p fine outer ∧ LiftsSteps p fine outer := by
  constructor
  · intro exactness
    exact ⟨fun h => (exactness _ _ _).mpr ⟨_,_,.cons h (.nil _),rfl,rfl⟩,
      fun h => (exactness _ _ _).mp (.cons h (.nil _))⟩
  · rintro ⟨sound,lifts⟩ x word out
    constructor
    · intro path
      generalize initial : p.state x = start at path
      induction path generalizing x with
      | nil => exact ⟨[],x,.nil _,rfl,initial⟩
      | cons head _ ih =>
        obtain ⟨first,y,one,letter,mid⟩ := lifts (initial.symm ▸ head)
        obtain ⟨rest,z,tail,letters,last⟩ := ih y mid
        exact ⟨_,z,append_trace one tail,by rw [List.filterMap_append,letter,letters]; rfl,last⟩
    · rintro ⟨w,y,path,rfl,rfl⟩
      induction path with
      | nil => exact .nil _
      | cons head _ ih =>
        rw [← List.singleton_append, List.filterMap_append]
        exact append_trace (sound head) ih

theorem Exact.comp {p : Reading X A Y B} {q : Reading Y B Z C}
    {fine : A → X → X → Prop} {middle : B → Y → Y → Prop} {outer : C → Z → Z → Prop}
    (first : Exact p fine middle) (second : Exact q middle outer) : Exact (p.comp q) fine outer := by
  intro x word out
  change Trace outer (q.state (p.state x)) word out ↔ _
  rw [second]
  constructor
  · rintro ⟨w,y,path,emit,finish⟩
    obtain ⟨v,z,steps,rfl,rfl⟩ := (first x w y).mp path
    exact ⟨v,z,steps,by simpa only [List.filterMap_filterMap,Reading.comp] using emit,finish⟩
  · rintro ⟨v,z,steps,emit,finish⟩
    exact ⟨_,_,(first x _ _).mpr ⟨v,z,steps,rfl,rfl⟩,
      by simpa only [List.filterMap_filterMap,Reading.comp] using emit,finish⟩

/-- The quotient reading already used for GSLTs is an instance. Its inner
edge here includes any finite preparation before a visible event. -/
theorem of_split {S : GSLT} {L : Type*} (p : ComputationQuotient.Split S L) (lift : p.Lifts) :
    Exact (⟨p.project,some⟩ : Reading S.Term L p.Class L) p.weak p.visible := by
  intro x word out
  simpa [List.filterMap_some] using p.trace_iff lift x word out

end Mettapedia.GSLT.TraceProjection
