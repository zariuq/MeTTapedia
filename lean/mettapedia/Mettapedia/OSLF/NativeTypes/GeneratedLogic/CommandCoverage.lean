module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.FiniteCommands
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CommandMemory

/-!
# Unfinished command and reply lists

Known replies witness enabledness. Guaranteed progress additionally
covers every reply that the unknown part might supply. Dually, even an
optimistic reading has to account for every reply already witnessed.
These bounds allow correlated choices of extensions. No simultaneous
attainability of the extrema is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands

variable {X A : Type*}

structure Survey (X A : Type*) where
  known : X → A → X → Prop
  possible : X → A → X → Prop
  certain : X → Prop
  maybe : X → Prop

namespace Survey
variable (B : Survey X A)

def lower : Set X →o Set X where
  toFun Z := {x | B.certain x ∨
    ∃ a, (∃ y, B.known x a y) ∧ ∀ y, B.possible x a y → y ∈ Z}
  monotone' := by
    intro U V incl x h
    exact h.imp_right fun ⟨a,ok,all⟩ => ⟨a,ok,fun y e => incl (all y e)⟩

def upper : Set X →o Set X where
  toFun Z := {x | B.maybe x ∨
    ∃ a, (∃ y, B.possible x a y ∧ y ∈ Z) ∧ ∀ y, B.known x a y → y ∈ Z}
  monotone' := by
    intro U V incl x h
    exact h.imp_right fun ⟨a,⟨y,e,mem⟩,all⟩ => ⟨a,⟨y,e,incl mem⟩,fun z m => incl (all z m)⟩

structure Fits (move : X → A → X → Prop) (goal : X → Prop) : Prop where
  keeps : ∀ {x a y}, B.known x a y → move x a y
  covers : ∀ {x a y}, move x a y → B.possible x a y
  hits : ∀ {x}, B.certain x → goal x
  contains : ∀ {x}, goal x → B.maybe x

theorem bounds {move : X → A → X → Prop} {goal : X → Prop} (fits : B.Fits move goal) :
    B.lower.lfp ⊆ winning (protocol move) goal ∧ winning (protocol move) goal ⊆ B.upper.lfp := by
  constructor
  · apply OrderHom.lfp.mono
    intro Z x h
    rw [mem_advance]
    exact Or.imp fits.hits (fun ⟨a,⟨y,e⟩,all⟩ =>
      ⟨a,⟨y,fits.keeps e⟩,fun z m => all z (fits.covers m)⟩) h
  · apply OrderHom.lfp.mono
    intro Z x h
    rw [mem_advance] at h
    exact Or.imp fits.contains (fun ⟨a,⟨y,e⟩,all⟩ =>
      ⟨a,⟨y,fits.covers e,all y e⟩,fun z m => all z (fits.keeps m)⟩) h

/-- Adding witnesses and excluding impossible replies narrows the interval. -/
theorem refine (newer : Survey X A)
    (steps : ∀ x a y, B.known x a y → newer.known x a y)
    (may : ∀ x a y, newer.possible x a y → B.possible x a y)
    (pos : ∀ x, B.certain x → newer.certain x) (neg : ∀ x, newer.maybe x → B.maybe x) :
    B.lower.lfp ⊆ newer.lower.lfp ∧ newer.upper.lfp ⊆ B.upper.lfp := by
  constructor
  · apply OrderHom.lfp.mono
    intro Z x h
    exact Or.imp (pos x) (fun ⟨a,⟨y,e⟩,all⟩ =>
      ⟨a,⟨y,steps _ _ _ e⟩,fun z m => all z (may _ _ _ m)⟩) h
  · apply OrderHom.lfp.mono
    intro Z x h
    exact Or.imp (neg x) (fun ⟨a,⟨y,e,mem⟩,all⟩ =>
      ⟨a,⟨y,may _ _ _ e,mem⟩,fun z m => all z (steps _ _ _ m)⟩) h

theorem covered (steps : B.possible = B.known) (tests : B.maybe = B.certain) :
    B.lower.lfp = B.upper.lfp := by
  suffices B.lower = B.upper from congrArg OrderHom.lfp this
  ext Z x
  change (B.certain x ∨ ∃ a, (∃ y, B.known x a y) ∧ ∀ y, B.possible x a y → y ∈ Z) ↔
    B.maybe x ∨ ∃ a, (∃ y, B.possible x a y ∧ y ∈ Z) ∧ ∀ y, B.known x a y → y ∈ Z
  rw [steps,tests]
  exact or_congr_right (exists_congr fun a =>
    ⟨fun ⟨⟨y,e⟩,all⟩ => ⟨⟨y,e,all y e⟩,all⟩,fun ⟨⟨y,e,_⟩,all⟩ => ⟨⟨y,e⟩,all⟩⟩)

end Survey

/-- Look behind an arbitrary observable history. Restricting the
information available to the controller can never improve a deadline. -/
theorem Table.full_information {V : Type*} [DecidableEq X] (T : Table X A)
    (region : List X) (closed : T.Closed region)
    (see : X → V) (p : Memory.Controller V A) (h : List V) {x : X} (hx : x ∈ region) {n : ℕ}
    (win : Memory.within T.step (fun y => T.goal y = true) see p h x n) :
    Mettapedia.GSLT.InevitableObservation.Within (plays (protocol T.step) (T.policy region))
      (fun y => T.goal y = true) n x := by
  have covers : T.CoversReplies (Memory.run T.step see p) Prod.snd := by
    rintro s ⟨t,a,pick,edge,_⟩
    exact ⟨a,⟨t.2,edge⟩,fun y m => ⟨(s.1 ++ [see y],y),⟨a,pick,m,rfl⟩,rfl⟩⟩
  exact T.optimal region closed covers (s := (h,x)) hx win

namespace Frontier

/-! A finite inspection can leave whole rows unread, even on an infinite
system. Preserve a history controller if its proof uses only inspected
rows. Conversely, grant perfect state information and declare the first
unread row an immediate success. Even this relaxation must meet any
deadline attained by a real controller. -/

variable {V : Type*}
variable (seen : X → Prop) (edges : X → A → X → Prop) (marked : X → Prop)
    (move : X → A → X → Prop) (goal : X → Prop)

/-- Agreement is required on the inspected rows alone. -/
structure Agrees : Prop where
  moves : ∀ x, seen x → ∀ a y, edges x a y ↔ move x a y
  goals : ∀ x, seen x → (marked x ↔ goal x)

def cut (x : X) (a : A) (y : X) := seen x ∧ edges x a y

def optimistic : ℕ → Set X
  | 0 => {x | ¬seen x ∨ marked x}
  | n+1 => advance (protocol (cut seen edges)) (fun x => ¬seen x ∨ marked x) (optimistic n)

variable {seen edges marked move goal}
variable (ok : Agrees seen edges marked move goal) (see : X → V)

include ok in
theorem preserve (p : Memory.Controller V A) (h : List V) (x : X) (n : ℕ)
    (win : Memory.within (cut seen edges) (fun y => seen y ∧ marked y) see p h x n) :
    Memory.within move goal see p h x n := by
  induction n generalizing h x with
  | zero =>
    rw [Memory.zero] at win ⊢
    exact (ok.goals x win.1).mp win.2
  | succ n ih =>
    rw [Memory.succ] at win ⊢
    rcases win with ⟨known,hit⟩ | ⟨a,pick,⟨y,known,e⟩,all⟩
    · exact .inl ((ok.goals x known).mp hit)
    · exact .inr ⟨a,pick,⟨y,(ok.moves x known a y).mp e⟩,fun z m =>
        ih _ z (all z ⟨known,(ok.moves x known a z).mpr m⟩)⟩

include ok in
theorem necessary (p : Memory.Controller V A) (h : List V) (x : X) (n : ℕ)
    (win : Memory.within move goal see p h x n) :
    x ∈ optimistic seen edges marked n := by
  classical
  induction n generalizing h x with
  | zero =>
    rw [Memory.zero] at win
    exact or_iff_not_imp_left.mpr fun known => (ok.goals x (not_not.mp known)).mpr win
  | succ n ih =>
    rw [optimistic,mem_advance]
    by_cases known : seen x
    · rw [Memory.succ] at win
      rcases win with hit | ⟨a,_,⟨y,e⟩,all⟩
      · exact .inl (.inr ((ok.goals x known).mpr hit))
      · exact .inr ⟨a,⟨y,known,(ok.moves x known a y).mpr e⟩,fun z m =>
          ih _ z (all z ((ok.moves x known a z).mp m.2))⟩
    · exact .inl (.inl known)

include ok in
/-- No finite branching assumption is needed for the unbounded exclusion. -/
theorem eventual_necessary (p : Memory.Controller V A) (s : List V × X)
    (win : Mettapedia.GSLT.InevitableObservation.Inevitable
      (Memory.run move see p) (fun t => goal t.2) s) :
    s.2 ∈ winning (protocol (cut seen edges)) (fun x => ¬seen x ∨ marked x) := by
  induction win with
  | @hit t hit =>
    apply (advance _ _).map_lfp.le
    by_cases known : seen t.2
    · exact .inl (.inr ((ok.goals t.2 known).mpr hit))
    · exact .inl (.inl known)
  | @progress t enabled _ ih =>
    apply (advance _ _).map_lfp.le
    rw [mem_advance]
    by_cases known : seen t.2
    · obtain ⟨u,a,pick,e,_⟩ := enabled
      exact .inr ⟨a,⟨u.2,known,(ok.moves _ known _ _).mpr e⟩,fun y m =>
        ih (t.1 ++ [see y],y) ⟨a,pick,(ok.moves _ known _ _).mp m.2,rfl⟩⟩
    · exact .inl (.inl known)

end Frontier

namespace Examples

inductive Place where
  | start | middle | home | pit
  deriving DecidableEq

inductive Action where
  | walk | wait | leave | spin
  deriving DecidableEq

open Place Action

def journey : Table Place Action where
  menu
    | start => [walk, wait]
    | middle => [spin, leave]
    | _ => []
  replies
    | start, walk => [home,pit]
    | start, wait => [middle]
    | middle, leave => [home]
    | middle, spin => [middle]
    | _, _ => []
  goal x := x == home

def places := [start,middle,home,pit]

theorem choices :
    journey.choose places start 4 = some wait ∧
    journey.choose places middle 4 = some leave ∧
    pit ∉ journey.regionAt places 4 := by decide

theorem first_deadline (n : ℕ) :
    (∃ p, Mettapedia.GSLT.InevitableObservation.Within (plays (protocol journey.step) p)
          (fun x => journey.goal x = true) n start) ↔ 2 ≤ n := by
  have closed : journey.Closed places := by
    intro _ _ _ _ y _
    cases y <;> simp [places]
  rw [journey.deadline_iff places closed (by decide)]
  change start ∈ journey.regionAt places (min (n+1) 4) ↔ _
  rcases n with _ | _ | _ | n
  · decide
  · decide
  · decide
  · rw [min_eq_right (by omega)]
    exact iff_of_true (by decide) (by omega)

/-- An empty reply list is not a way to win. Losing the second, adverse
reply would change which command is chosen. -/
theorem incomplete :
    journey.good [home] start leave = false ∧
    journey.good [home] start walk = false ∧
    ({journey with replies := fun _ _ => [home]} : Table Place Action).choose places start 4 =
      some walk := by decide

end Examples
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands
