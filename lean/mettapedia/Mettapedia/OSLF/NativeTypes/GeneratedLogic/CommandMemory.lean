module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CommandViews
public import Mettapedia.GSLT.Core.InevitableRanks

/-!
# Perfect recall with partial information

A controller sees the next observation after every transition. Its
decision can depend on the entire list of observations. Runs that have
already reached the goal impose no further obligations. For the other
runs one command must be enabled throughout the current information set.

Replacing observation histories by sets of possible unfinished states
preserves the attainable deadlines. On a finitely branching system with
a finite initial set this also characterizes eventual sure reachability.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands.Memory

open Mettapedia.GSLT.InevitableObservation

variable {X A V : Type*}
variable (move : X → A → X → Prop) (goal : X → Prop) (see : X → V)

abbrev Controller (V A : Type*) := List V → Option A

/-- Step of the real system paired with the history received by its controller. -/
def run (p : Controller V A) (s t : List V × X) :=
  ∃ a, p s.1 = some a ∧ move s.2 a t.2 ∧ t.1 = s.1 ++ [see t.2]

def done (I : Set X) := ∀ x ∈ I, goal x

def ready (I : Set X) (a : A) :=
  ∀ x ∈ I, ¬goal x → ∃ y, move x a y

def update (I : Set X) (a : A) (v : V) : Set X :=
  {y | ¬goal y ∧ see y = v ∧ ∃ x ∈ I, ¬goal x ∧ move x a y}

/-- One belief transition for each observation that can actually arrive.
Success may lead to the empty set of unfinished states. -/
def reply (I : Set X) (a : A) (J : Set X) :=
  ready move goal I a ∧
  ∃ x ∈ I, ¬goal x ∧ ∃ y, move x a y ∧ J = update move goal see I a (see y)

def within (p : Controller V A) (h : List V) (x : X) (k : ℕ) :=
  Within (run move see p) (fun s => goal s.2) k (h,x)

theorem zero (p : Controller V A) (h : List V) (x : X) :
    within move goal see p h x 0 ↔ goal x := by
  constructor
  · intro step
    cases step with | hit good => exact good
  · exact fun good => .hit good

theorem succ (p : Controller V A) (h : List V) (x : X) (n : ℕ) :
    within move goal see p h x (n+1) ↔ goal x ∨
      ∃ a, p h = some a ∧ (∃ y, move x a y) ∧
        ∀ y, move x a y → within move goal see p (h ++ [see y]) y n := by
  constructor
  · intro step
    cases step with
    | hit good => exact .inl good
    | progress enabled all =>
      obtain ⟨⟨_,y⟩,a,pick,e,_⟩ := enabled
      exact .inr ⟨a,pick,⟨y,e⟩,fun z ez => all (_,z) ⟨a,pick,ez,rfl⟩⟩
  · rintro (good | ⟨a,pick,⟨y,e⟩,all⟩)
    · exact .hit good
    refine .progress ⟨(h ++ [see y],y),a,pick,e,rfl⟩ ?_
    rintro ⟨k,z⟩ ⟨b,eq,ez,hz⟩
    change k = h ++ [see z] at hz
    subst k
    obtain rfl : a = b := Option.some.inj (pick.symm.trans eq)
    exact all z ez

theorem withSignal (p q : Controller V A) (v : V) (eq : ∀ l, p (v::l) = q l)
    (h : List V) (x : X) (n : ℕ) :
    within move goal see p (v::h) x n ↔ within move goal see q h x n := by
  induction n generalizing h x with
  | zero => rw [zero,zero]
  | succ n ih =>
    rw [succ,succ,eq]
    simp only [List.cons_append,ih]

def possible (I : Set X) (n : ℕ) :=
  ∃ p, ∀ x ∈ I, within move goal see p [] x n

/-- Computation of an attainable deadline by command predecessors. -/
def region : ℕ → Set (Set X)
  | 0 => {I | done goal I}
  | n+1 => advance (protocol (reply move goal see)) (done goal) (region n)

theorem deadline (I : Set X) (n : ℕ) :
    possible move goal see I n ↔ I ∈ region move goal see n := by
  classical
  induction n generalizing I with
  | zero =>
    exact ⟨fun ⟨p,h⟩ x ix => (zero _ _ _ _ _ _).mp (h x ix),
      fun win => ⟨fun _ => none,fun x ix => .hit (win x ix)⟩⟩
  | succ n ih =>
    rw [region,mem_advance]
    constructor
    · rintro ⟨p,h⟩
      by_cases endNow : done goal I
      · exact .inl endNow
      unfold done at endNow
      push Not at endNow
      obtain ⟨x,ix,nx⟩ := endNow
      obtain ⟨a,pick,⟨y,e⟩,_⟩ := ((succ _ _ _ _ _ _ _).mp (h x ix)).resolve_left nx
      have all : ∀ u ∈ I, ¬goal u → (∃ t, move u a t) ∧
          ∀ t, move u a t → within move goal see p [see t] t n := by
        intro u iu nu
        obtain ⟨b,eq,r⟩ := ((succ _ _ _ _ _ _ _).mp (h u iu)).resolve_left nu
        obtain rfl : a = b := Option.some.inj (pick.symm.trans eq)
        exact r
      refine .inr ⟨a,⟨_,fun u iu nu => (all u iu nu).1,x,ix,nx,y,e,rfl⟩,?_⟩
      rintro _ ⟨_,_,_,_,t,_,rfl⟩
      refine (ih _).mp ⟨fun h => p (see t::h),?_⟩
      rintro z ⟨_,vz,u,iu,nu,ez⟩
      apply (withSignal move goal see p (fun h => p (see t::h)) (see t) (fun _ => rfl) [] z n).mp
      rw [← vz]
      exact (all u iu nu).2 z ez
    · rintro (endNow | ⟨a,⟨_,ha,_⟩,all⟩)
      · exact ⟨fun _ => none,fun x ix => .hit (endNow x ix)⟩
      have sub : ∀ v, possible move goal see (update move goal see I a v) n := by
        intro v
        by_cases present : ∃ x ∈ I, ¬goal x ∧ ∃ y, move x a y ∧ see y = v
        · obtain ⟨x,ix,nx,y,e,rfl⟩ := present
          exact (ih _).mpr (all _ ⟨ha,x,ix,nx,y,e,rfl⟩)
        · refine ⟨fun _ => none,?_⟩
          rintro y ⟨_,eq,x,ix,nx,e⟩
          exact (present ⟨x,ix,nx,y,e,eq⟩).elim
      unfold possible at sub
      choose q hq using sub
      let p : Controller V A := fun l => match l with
        | [] => some a
        | v::tail => q v tail
      refine ⟨p,fun x ix => (succ _ _ _ _ _ _ _).mpr ?_⟩
      by_cases nx : goal x
      · exact .inl nx
      refine .inr ⟨a,rfl,ha x ix nx,fun y e => ?_⟩
      by_cases ny : goal y
      · exact .hit ny
      exact (withSignal _ _ _ p (q (see y)) (see y) (fun _ => rfl) [] _ _).mpr
        (hq (see y) y ⟨ny,rfl,x,ix,nx,e⟩)

/-- Run a positional policy on information sets using only the actual signals. -/
def feedback (d : Set X → Option A) (I : Set X) : Controller V A
  | [] => d I
  | v::l => match d I with
    | none => none
    | some a => feedback d (update move goal see I a v) l

/-- A winning policy on information sets yields one controller for all
possible initial states. No finiteness hypothesis is required here. -/
theorem execute (d : Set X → Option A) (I : Set X)
    (win : Inevitable (plays (protocol (reply move goal see)) d) (done goal) I)
    (p : Controller V A) (h : List V) (runEq : ∀ l, p (h ++ l) = feedback move goal see d I l)
    (x : X) (ix : x ∈ I) :
    Inevitable (run move see p) (fun s => goal s.2) (h,x) := by
  induction win generalizing x h with
  | hit stop => exact .hit (stop x ix)
  | @progress S enabled _ ih =>
    by_cases nx : goal x
    · exact .hit nx
    obtain ⟨_,a,pick,⟨J,ha,_⟩,_⟩ := enabled
    have decision : d S = some a := pick
    have chosen : p h = some a := by simpa [feedback,decision] using runEq []
    obtain ⟨y,e⟩ := ha x ix nx
    refine .progress ⟨(h ++ [see y],y),a,chosen,e,rfl⟩ ?_
    rintro ⟨l,z⟩ ⟨b,eq,edge,hz⟩
    change l = h ++ [see z] at hz
    subst l
    obtain rfl : a = b := Option.some.inj (chosen.symm.trans eq)
    by_cases nz : goal z
    · exact .hit nz
    refine ih (update move goal see S a (see z))
      ⟨a,pick,⟨_,ha,x,ix,nx,z,edge,rfl⟩,rfl⟩ (h ++ [see z]) ?_ z ⟨nz,rfl,x,ix,nx,edge⟩
    intro l
    simpa [List.append_assoc,feedback,decision] using runEq (see z :: l)

theorem region_subset (n : ℕ) :
    region move goal see n ⊆ winning (protocol (reply move goal see)) (done goal) := by
  induction n with
  | zero =>
    intro I h
    exact (advance _ _).map_lfp.le (.inl h)
  | succ n ih =>
    rw [region]
    exact ((advance _ _).monotone ih).trans (advance _ _).map_lfp.le

theorem finite_run (branch : ∀ x a, {y | move x a y}.Finite)
    (p : Controller V A) (s : List V × X) : {t | run move see p s t}.Finite := by
  cases h : p s.1 with
  | none =>
    refine Set.finite_empty.subset ?_
    rintro _ ⟨a,choice,_⟩
    cases h.symm.trans choice
  | some a =>
    apply ((branch s.2 a).image (fun y => (s.1 ++ [see y],y))).subset
    rintro ⟨l,y⟩ ⟨b,choice,e,eq⟩
    obtain rfl : a = b := Option.some.inj (h.symm.trans choice)
    exact ⟨y,e,Prod.ext eq.symm rfl⟩

/-- Finite branching supplies a common deadline for the finitely many
initial states. The set of all reachable guest states may be infinite. -/
theorem eventual (branch : ∀ x a, {y | move x a y}.Finite) (I : Set X) (init : I.Finite) :
    (∃ p, ∀ x ∈ I, Inevitable (run move see p) (fun s => goal s.2) ([],x)) ↔
      I ∈ winning (protocol (reply move goal see)) (done goal) := by
  constructor
  · rintro ⟨p,hp⟩
    let cost x := leastBudget (run move see p) (fun s => goal s.2) ([],x)
    obtain ⟨k,bound⟩ := (init.image cost).bddAbove
    refine region_subset move goal see k ((deadline move goal see I k).mp ⟨p,fun x ix => ?_⟩)
    have h := (inevitable_iff_bounded (fun s _ _ => finite_run move see branch p s)).mp (hp x ix)
    exact (leastBudget_spec h).mono (bound ⟨x,ix,rfl⟩)
  · intro win
    obtain ⟨d,h⟩ := (winning_iff _ _ _).mp win
    exact ⟨feedback move goal see d I,fun x ix =>
      execute move goal see d I h _ [] (fun _ => rfl) x ix⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands.Memory
