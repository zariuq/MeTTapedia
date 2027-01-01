module

public import Mettapedia.GSLT.Core.InevitableCompletions

/-!
# Deadlines under partially specified transitions

For each natural budget, two finite iterations give the exact universal
progress bounds over independent completions. A single completion realizes
the favorable bound for every state and every deadline simultaneously.
Where no reply is required, it admits the permitted successors attaining
the earliest possible deadline. Admitting every eventually successful
successor could reintroduce a loop.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.InevitableObservation

/-- Existential counterpart to bounded inevitable progress. -/
def MayWithin {X : Type*} (step : X → X → Prop) (goal : X → Prop) : ℕ → X → Prop
  | 0, x => goal x
  | k+1, x => goal x ∨ ∃ y, step x y ∧ MayWithin step goal k y

theorem MayWithin.map {X : Type*} {r s : X → X → Prop} {g h : X → Prop}
    {k : ℕ} {x : X} (hit : MayWithin r g k x)
    (move : ∀ {u v}, r u v → s u v) (test : ∀ {u}, g u → h u) :
    MayWithin s h k x := by
  induction k generalizing x with
  | zero => exact test hit
  | succ k ih =>
    rw [MayWithin] at hit ⊢
    exact hit.imp test fun ⟨y,e,rest⟩ => ⟨y,move e,ih rest⟩

theorem Within.may {X : Type*} {r : X → X → Prop} {g : X → Prop}
    {k : ℕ} {x : X} (h : Within r g k x) : MayWithin r g k x := by
  induction h with
  | @hit k y h =>
    cases k with
    | zero => exact h
    | succ k => exact Or.inl h
  | progress active _ ih =>
    obtain ⟨y,e⟩ := active
    exact Or.inr ⟨y,e,ih y e⟩

theorem MayWithin.mono {X : Type*} {r : X → X → Prop} {g : X → Prop}
    {k m : ℕ} {x : X} (h : MayWithin r g k x) (le : k ≤ m) : MayWithin r g m x := by
  induction k generalizing m x with
  | zero =>
    cases m with
    | zero => exact h
    | succ m => exact Or.inl h
  | succ k ih =>
    cases m with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ m =>
      rw [MayWithin] at h ⊢
      exact h.imp_right fun ⟨y,e,win⟩ => ⟨y,e,ih win (Nat.le_of_succ_le_succ le)⟩

namespace Bounds

variable {X : Type*} (B : Bounds X) {x : X} {n : ℕ}

def lowerAt : ℕ → Set X
  | 0 => {x | B.certain x}
  | k+1 => B.lower (lowerAt k)

def upperAt : ℕ → Set X
  | 0 => {x | B.possible x}
  | k+1 => B.upper (upperAt k)

theorem lowerAt_sound (C : B.Completion) (h : x ∈ B.lowerAt n) :
    Within C.step C.goal n x := by
  induction n generalizing x with
  | zero => exact .hit (C.positive h)
  | succ k ih =>
    rw [lowerAt] at h
    rcases h with hit | ⟨⟨y,e⟩,all⟩
    · exact .hit (C.positive hit)
    · exact .progress ⟨y,C.retains e⟩ fun z m => ih (all z (C.respects m))

theorem adverse_within_iff : Within B.adverse.step B.adverse.goal n x ↔ x ∈ B.lowerAt n := by
  refine ⟨fun witness => ?_,B.lowerAt_sound B.adverse⟩
  induction witness with
  | @hit k y hit =>
    cases k with
    | zero => exact hit
    | succ k => rw [lowerAt]; exact .inl hit
  | progress active _ ih =>
    obtain ⟨_,enabled,_⟩ := active
    rw [lowerAt]
    exact .inr ⟨enabled,fun y e => ih y ⟨enabled,e⟩⟩

theorem lowerAt_iff : x ∈ B.lowerAt n ↔ ∀ C : B.Completion, Within C.step C.goal n x :=
  ⟨fun h C => B.lowerAt_sound C h,fun h => B.adverse_within_iff.mp (h B.adverse)⟩

theorem upperAt_necessary (C : B.Completion) (h : Within C.step C.goal n x) :
    x ∈ B.upperAt n := by
  induction h with
  | @hit k y hit =>
    cases k with
    | zero => exact C.negative hit
    | succ k => rw [upperAt]; exact .inl (C.negative hit)
  | progress active _ ih =>
    obtain ⟨y,e⟩ := active
    rw [upperAt]
    exact .inr ⟨⟨y,C.respects e,ih y e⟩,fun z a => ih z (C.retains a)⟩

theorem upperAt_mono : Monotone B.upperAt := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero =>
    intro x h
    rw [upperAt]
    exact .inl h
  | succ k ih =>
    rw [upperAt,upperAt]
    exact B.upper.mono ih

/-- Every attainable deadline for some reply must also be attainable
for this reply. The definition uses no enumeration of the state space. -/
def fastest (s t : X) :=
  B.permitted s t ∧ ∀ k, (∃ z, B.permitted s z ∧ z ∈ B.upperAt k) → t ∈ B.upperAt k

theorem fastest_exists (h : ∃ t, B.permitted x t ∧ t ∈ B.upperAt n) :
    ∃ t, B.fastest x t := by
  classical
  have someTime : ∃ k, ∃ t, B.permitted x t ∧ t ∈ B.upperAt k := ⟨n,h⟩
  obtain ⟨t,move,win⟩ := Nat.find_spec someTime
  exact ⟨t,move,fun k e => B.upperAt_mono (Nat.find_min' someTime e) win⟩

def prompt : B.Completion where
  step s t := B.required s t ∨ (¬ ∃ z, B.required s z) ∧ B.fastest s t
  goal := B.possible
  retains := Or.inl
  respects := fun e => e.elim B.allowed (fun m => m.2.1)
  positive := B.consistent
  negative := id

theorem prompt_within (h : x ∈ B.upperAt n) : Within B.prompt.step B.prompt.goal n x := by
  induction n generalizing x with
  | zero => exact .hit h
  | succ k ih =>
    rw [upperAt] at h
    rcases h with hit | ⟨active,all⟩
    · exact .hit hit
    apply Within.progress
    · by_cases required : ∃ t, B.required x t
      · obtain ⟨t,e⟩ := required
        exact ⟨t,.inl e⟩
      · obtain ⟨t,e⟩ := B.fastest_exists active
        exact ⟨t,.inr ⟨required,e⟩⟩
    · rintro y (e | ⟨_,fast⟩)
      · exact ih (all y e)
      · exact ih (fast.2 k active)

theorem upperAt_iff : x ∈ B.upperAt n ↔ ∃ C : B.Completion, Within C.step C.goal n x :=
  ⟨fun h => ⟨B.prompt,B.prompt_within h⟩,fun ⟨C,h⟩ => B.upperAt_necessary C h⟩

/-- Refining the information can only remove possible completions. -/
def forget {older : Bounds X} (h : B.Refines older) (C : B.Completion) : older.Completion where
  step := C.step
  goal := C.goal
  retains := fun e => C.retains (h.steps e)
  respects := fun e => h.permitted (C.respects e)
  positive := fun e => C.positive (h.certain e)
  negative := fun e => h.possible (C.negative e)

theorem deadlines_refine {older : Bounds X} (h : B.Refines older) (k : ℕ) :
    older.lowerAt k ⊆ B.lowerAt k ∧ B.upperAt k ⊆ older.upperAt k := by
  constructor
  · intro s m
    exact B.lowerAt_iff.mpr fun C => older.lowerAt_sound (B.forget h C) m
  · intro s m
    exact older.upperAt_necessary (B.forget h B.prompt) (B.prompt_within m)

theorem may_lower_iff : MayWithin B.required B.certain n x ↔
    ∀ C : B.Completion, MayWithin C.step C.goal n x := by
  refine ⟨fun h C => h.map C.retains C.positive,fun h => ?_⟩
  exact h ⟨B.required,B.certain,id,B.allowed,id,B.consistent⟩

theorem may_upper_iff : MayWithin B.permitted B.possible n x ↔
    ∃ C : B.Completion, MayWithin C.step C.goal n x := by
  refine ⟨fun h => ?_,fun ⟨C,h⟩ => h.map C.respects C.negative⟩
  exact ⟨⟨B.permitted,B.possible,B.allowed,id,B.consistent,id⟩,h⟩

def lowerObservation (k : ℕ) (s : X) : Prop × Prop :=
  (MayWithin B.required B.certain k s, s ∈ B.lowerAt k)

def upperObservation (k : ℕ) (s : X) : Prop × Prop :=
  (MayWithin B.permitted B.possible k s, s ∈ B.upperAt k)

def Completion.observe {P : Bounds X} (C : P.Completion) (k : ℕ) (s : X) : Prop × Prop :=
  (MayWithin C.step C.goal k s, Within C.step C.goal k s)

/-- A fixed reading of both questions needs no further exploration
exactly when the lower and upper answers coincide. Different completions
may witness the two coordinates. -/
theorem settled_iff :
    B.lowerObservation n x = B.upperObservation n x ↔
      ∀ C : B.Completion, C.observe n x = B.lowerObservation n x := by
  simp only [Completion.observe,lowerObservation,upperObservation,Prod.mk.injEq,
    eq_iff_iff,may_lower_iff,may_upper_iff,lowerAt_iff,upperAt_iff]
  constructor
  · intro eq C
    exact ⟨⟨fun h => eq.1.mpr ⟨C,h⟩,fun h => h C⟩,
           ⟨fun h => eq.2.mpr ⟨C,h⟩,fun h => h C⟩⟩
  · intro same
    exact ⟨⟨fun h => ⟨B.adverse,h _⟩,fun ⟨C,h⟩ => (same C).1.mp h⟩,
           ⟨fun h => ⟨B.adverse,h _⟩,fun ⟨C,h⟩ => (same C).2.mp h⟩⟩

end Bounds
end Mettapedia.GSLT.InevitableObservation
