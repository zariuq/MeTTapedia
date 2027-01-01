module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CommandReachability

/-!
# Response coverage, visible choices and progress

A move is indexed by a command name. The name need not be enabled at
every state. At a state with only environmental moves a single command
can denote the complete row. Histories and saved continuations may be
part of the state. The visible information is specified separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands

open Mettapedia.GSLT.Dynamics.IndexedPolynomialProtocol
open Mettapedia.GSLT.InevitableObservation
open Mettapedia.GSLT.Control.UniformDecision

universe u v
variable {X : Type u} {A : Type v} {V : Type*}

def protocol (move : X → A → X → Prop) : ProtocolPolynomial.{u,v,u} X where
  Shape _ _ := A
  Position {_ x} a := {y : X // move x a y}
  next _ y := y.val

theorem mem_advance (move : X → A → X → Prop) (goal : X → Prop) (Z : Set X) (x : X) :
    x ∈ advance (protocol move) goal Z ↔
      goal x ∨ ∃ a, (∃ y, move x a y) ∧ ∀ y, move x a y → y ∈ Z := by
  apply or_congr_right
  change (∃ a : A, Nonempty {y : X // move x a y} ∧ ∀ r : {y : X // move x a y}, r.val ∈ Z) ↔ _
  apply exists_congr
  intro a
  exact and_congr
    ⟨fun ⟨y⟩ => ⟨y.val,y.property⟩,fun ⟨y,e⟩ => ⟨⟨y,e⟩⟩⟩
    ⟨fun h y e => h ⟨y,e⟩,fun h y => h y.val y.property⟩

open scoped Classical in
/-- Specializing commands to individual controlled successors and a
single environmental command recovers the turn-based OSLF formula. -/
noncomputable def turns (step : X → X → Prop) (ours : X → Prop) (x : X) (a : Option X) (y : X) :=
  step x y ∧ if ours x then a = some y else a = none


theorem turn_advance {n : ℕ} (S : NativeStructure X) (env : Env X n)
    (label : StepLabel) (ours goal : Formula n) :
    advance (protocol (turns (fun x y => S.step x label y) (S.sat env ours))) (S.sat env goal) =
      (S.turnBounds env label ours goal).upper := by
  classical
  ext Z x
  rw [mem_advance]
  constructor
  · rintro (hit | ⟨a,⟨y,e,eq⟩,all⟩)
    · exact .inl hit
    · by_cases mine : S.sat env ours x
      · exact .inr ⟨⟨y,e,all y ⟨e,eq⟩⟩,
          fun _ req => (req.1 mine).elim⟩
      · have nothing : a = none := by simpa [mine] using eq
        exact .inr ⟨⟨y,e,all y ⟨e,by simp [mine,nothing]⟩⟩,
          fun t req => all t ⟨req.2,by simp [mine,nothing]⟩⟩
  · rintro (hit | ⟨⟨y,e,hy⟩,all⟩)
    · exact .inl hit
    · by_cases mine : S.sat env ours x
      · refine .inr ⟨some y,⟨y,e,by simp [mine]⟩,?_⟩
        rintro t ⟨_,eq⟩
        have h : y = t := by simpa [mine] using eq
        exact h ▸ hy
      · exact .inr ⟨none,⟨y,e,by simp [mine]⟩,fun t h => all t ⟨mine,h.1⟩⟩

theorem canForce_commands {n : ℕ} (S : NativeStructure X) (env : Env X n)
    (label : StepLabel) (ours others goal : Formula n)
    (partition : ∀ x y, S.step x label y → (S.sat env others x ↔ ¬S.sat env ours x)) (x : X) :
    S.sat env (.canForce label ours others goal) x ↔
      x ∈ winning (protocol (turns (fun a b => S.step a label b) (S.sat env ours)))
        (S.sat env goal) := by
  rw [winning,turn_advance,S.sat_canForce_iff_upper env label ours others goal partition]

section View
variable (move : X → A → X → Prop) (goal : X → Prop) (view : X → V)
    (region : Set X) (rank : X → ℕ)

def descends (x : X) (a : A) :=
  (∃ y, move x a y) ∧ ∀ y, move x a y → y ∈ region ∧ rank y < rank x

def enact (p : V → Option A) (x y : X) :=
  ∃ a, p (view x) = some a ∧ move x a y

/-- One common action must cover the whole visible class, including
every reply that the environment can force. -/
theorem uniform_rank_iff :
    (∃ p : V → Option A, ∃ r : Ranking (enact move view p) goal,
      r.region = region ∧ r.rank = rank) ↔
    ∀ v, (∃ x, (x ∈ region ∧ ¬goal x) ∧ view x = v) →
      ∃ a, Common (fun x => x ∈ region ∧ ¬goal x) view (descends move region rank) v a := by
  rw [← sufficient_iff]
  constructor
  · rintro ⟨p,⟨domain,height,progress,decrease⟩,rfl,rfl⟩
    refine ⟨p,fun x live => ?_⟩
    obtain ⟨y,a,chosen,e⟩ := progress x live.1 live.2
    exact ⟨a,chosen,⟨y,e⟩,fun z m => decrease x live.1 live.2 z ⟨a,chosen,m⟩⟩
  · rintro ⟨p,ok⟩
    refine ⟨p,⟨region,rank,?_,?_⟩,rfl,rfl⟩
    · intro x inside miss
      obtain ⟨a,chosen,⟨y,m⟩,_⟩ := ok x ⟨inside,miss⟩
      exact ⟨y,a,chosen,m⟩
    · rintro x inside miss y ⟨a,chosen,m⟩
      obtain ⟨b,eq,_,all⟩ := ok x ⟨inside,miss⟩
      have same := Option.some.inj (eq.symm.trans chosen)
      subst b
      exact all y m

/-- Dynamic switching is safe throughout a common progress certificate. -/
theorem mixed (allowed : X → A → Prop)
    (active : ∀ x ∈ region, ¬goal x → ∃ a, allowed x a)
    (each : ∀ x ∈ region, ¬goal x → ∀ a, allowed x a → descends move region rank x a)
    {x : X} (hx : x ∈ region) :
    Within (fun s t => ∃ a, allowed s a ∧ move s a t) goal (rank x) x := by
  let r : Ranking (fun s t => ∃ a, allowed s a ∧ move s a t) goal :=
    { region := region
      rank := rank
      progress := by
        intro s hs miss
        obtain ⟨a,ha⟩ := active s hs miss
        obtain ⟨t,e⟩ := (each s hs miss a ha).1
        exact ⟨t,a,ha,e⟩
      decrease := by
        rintro s hs miss t ⟨a,ha,m⟩
        exact (each s hs miss a ha).2 t m }
  exact r.within hx le_rfl

end View


section Obligations

variable (move : X → A → X → Prop) (goal : X → Prop) (start : X)

/-- At any such point the environment may continue to this successor
under *every* enabled command. Only points before the first hit matter. -/
def unavoidable (s t : X) :=
  ¬goal s ∧ ∀ a, (∃ z, move s a z) → move s a t

def required (s : X) :=
  _root_.Relation.ReflTransGen (unavoidable move goal) start s ∧ ¬goal s

def viable (s : X) (a : A) :=
  (∃ t, move s a t) ∧ ∀ t, move s a t → t ∈ winning (protocol move) goal

theorem must_cover (view : X → V) (p : V → Option A)
    (wins : Inevitable (enact move view p) goal start) :
    Realizes (required move goal start) view (viable move goal) p := by
  have asPolicy : enact move view p = plays (protocol move) (fun x => p (view x)) := by
    funext x y
    apply propext
    constructor
    · rintro ⟨a,choice,e⟩
      exact ⟨a,choice,⟨y,e⟩,rfl⟩
    · rintro ⟨a,choice,⟨z,e⟩,rfl⟩
      exact ⟨a,choice,e⟩
  rintro x ⟨path,miss⟩
  have visits : Inevitable (enact move view p) goal x := by
    clear miss
    induction path with
    | refl => exact wins
    | tail _ step prior =>
      cases prior with
      | hit ok => exact (step.1 ok).elim
      | progress enabled all =>
        obtain ⟨z,a,choice,e⟩ := enabled
        exact all _ ⟨a,choice,step.2 a ⟨z,e⟩⟩
  cases visits with
  | hit ok => exact (miss ok).elim
  | progress enabled all =>
    obtain ⟨z,a,pick,e⟩ := enabled
    refine ⟨a,pick,⟨z,e⟩,fun y reply => ?_⟩
    have result := all y ⟨a,pick,reply⟩
    rw [asPolicy] at result
    exact wins_of_policy _ _ result

/-- An empty intersection here rules out even policies that take
longer than the optimal fully informed policy. -/
theorem obstruction (view : X → V) (v : V)
    (occupied : ∃ x, required move goal start x ∧ view x = v)
    (blocks : ∀ a, ∃ x, required move goal start x ∧ view x = v ∧ ¬viable move goal x a) :
    ¬ ∃ p, Inevitable (enact move view p) goal start := by
  rintro ⟨p,h⟩
  exact (obstruction_iff ..).mpr ⟨v,occupied,blocks⟩
    ⟨p,must_cover move goal start view p h⟩

end Obligations

namespace Incompatible

/-- Two agents pass a token. Each policy directs it to one of them
for delivery. Switching the intended recipient at each step loses the
guarantee, although there is always a move. -/
inductive State where
  | held (side : Bool)
  | delivered
  deriving DecidableEq

open State

def sendTo (who : Bool) : State → State → Prop
  | held side,t => t = if side = who then delivered else held who
  | delivered,_ => False

theorem delivers (who : Bool) (x : State) :
    Within (sendTo who) (· = delivered) 2 x := by
  cases x with
  | delivered => exact .hit rfl
  | held side =>
    have last : Within (sendTo who) (· = delivered) 1 (held who) := by
      refine .progress ⟨delivered,by simp [sendTo]⟩ ?_
      intro y h
      exact .hit (by simpa [sendTo] using h)
    refine .progress ⟨_,rfl⟩ ?_
    intro y h
    change y = if side = who then delivered else held who at h
    rw [h]
    split
    · exact .hit rfl
    · exact last

theorem switching_fails (side : Bool) :
    ¬Inevitable (fun x y => ∃ who, sendTo who x y) (· = delivered) (held side) := by
  suffices ∀ x, Inevitable (fun u v => ∃ who, sendTo who u v) (· = delivered) x →
      ∀ b, x ≠ held b from fun h => this _ h side rfl
  intro x success
  induction success with
  | hit h => simp [h]
  | progress _ _ ih =>
    rintro b rfl
    exact ih (held (!b)) ⟨!b, by cases b <;> rfl⟩ (!b) rfl

end Incompatible

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands
