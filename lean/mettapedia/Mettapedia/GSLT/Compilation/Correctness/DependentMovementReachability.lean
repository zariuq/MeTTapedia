module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementEquations
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTyping

/-!
# Reachability of dependent judgments modulo conversion

A path of proper steps between written endpoints has a stricter empty
case than reachability between their conversion classes. For the latter
we can use two existing questions. The first asks for a path of steps.
The second asks for an equation, and only makes sense at one type.

The quotient is taken on the entire point, including the telescope and
ordered assumptions. Its edges are actual rule instances whose premises
hold in the least model. An equation can change how either end is
written. It cannot by itself supply a proper step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.Relation (EqvGen ReflTransGen)

namespace ClassMovement

variable {X : Type*} (laws act : X → X → Prop)

/-- Forget the chosen representatives of the two ends of a single action. -/
def edge (a b : Quot laws) :=
  ∃ x y, Quot.mk laws x = a ∧ act x y ∧ Quot.mk laws y = b

/-- A proper action on representatives, with conversions at both ends. -/
def proper (x y : X) :=
  ∃ a b, EqvGen laws x a ∧ act a b ∧ EqvGen laws b y

theorem edge_iff (x y : X) :
    edge laws act (Quot.mk laws x) (Quot.mk laws y) ↔ proper laws act x y := by
  constructor
  · rintro ⟨a,b,left,move,right⟩
    exact ⟨a,b,Quot.eqvGen_exact left.symm,move,Quot.eqvGen_exact right⟩
  · rintro ⟨a,b,left,move,right⟩
    exact ⟨a,b,(Quot.eqvGen_sound left).symm,move,Quot.eqvGen_sound right⟩

/-- A nonempty path lifts with any chosen representatives at the two ends.
Only the empty path needs a separate conversion. -/
theorem path_iff (x y : X) :
    ReflTransGen (edge laws act) (Quot.mk laws x) (Quot.mk laws y) ↔
      EqvGen laws x y ∨ ReflTransGen (proper laws act) x y := by
  constructor
  · intro run
    suffices lift : ∀ b, ReflTransGen (edge laws act) (Quot.mk laws x) b →
        ∀ z, Quot.mk laws z = b →
          EqvGen laws x z ∨ ReflTransGen (proper laws act) x z from lift _ run y rfl
    intro b chain
    induction chain with
    | refl => exact fun _ same => .inl (Quot.eqvGen_exact same.symm)
    | tail _ step ih =>
      rintro z rfl
      obtain ⟨u,v,before,move,after⟩ := step
      right
      rcases ih u before with conv | path
      · exact .single ⟨u,v,conv,move,Quot.eqvGen_exact after⟩
      · exact .tail path ⟨u,v,.refl u,move,Quot.eqvGen_exact after⟩
  · rintro (conv | path)
    · rw [Quot.eqvGen_sound conv]
    · exact ReflTransGen.lift (Quot.mk laws)
        (fun a b => (edge_iff laws act a b).mpr) _ _ path

namespace Controls

/-- Two spellings per state, with a single license between states one and two. -/
def spell (a b : Nat) := a / 2 = b / 2
def send (a b : Nat) := a = 2 ∧ b = 4

private theorem fixed {x y : Nat} (change : EqvGen spell x y) : x / 2 = y / 2 := by
  induction change with
  | rel _ _ h => exact h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right

/-- One step can change both representatives. -/
theorem alias_step : edge spell send (Quot.mk spell 3) (Quot.mk spell 5) :=
  (edge_iff ..).mpr ⟨2,4,.rel _ _ rfl,⟨rfl,rfl⟩,.rel _ _ rfl⟩

private theorem no_first {y : Nat} (step : proper spell send 0 y) : False := by
  obtain ⟨a,b,left,⟨rfl,rfl⟩,_⟩ := step
  exact absurd (fixed left) (by decide)

/-- Forgetting the empty case loses the change of spelling. -/
theorem conversion_only :
    ReflTransGen (edge spell send) (Quot.mk spell 0) (Quot.mk spell 1) ∧
      ¬ ReflTransGen (proper spell send) 0 1 := by
  refine ⟨(path_iff ..).mpr (.inl (.rel _ _ rfl)),fun p => ?_⟩
  rcases p.cases_head with eq | ⟨_,first,_⟩
  · contradiction
  · exact no_first first

/-- A new action leaving the first state would introduce an extra answer. -/
theorem unreachable : ¬ ReflTransGen (edge spell send) (Quot.mk spell 0) (Quot.mk spell 5) := by
  intro p
  rcases (path_iff ..).mp p with same | path
  · exact absurd (fixed same) (by decide)
  rcases path.cases_head with eq | ⟨_,first,_⟩
  · contradiction
  · exact no_first first

end Controls

end ClassMovement

namespace DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable (T : Theory) {x y : Point T.judgments}

/-- A rule at its own endpoints, with all its premises established. -/
abbrev Action := PathPremises.Edge observe (InstanceAt T (Derives T))

private theorem step_view {q : Query T} (seen : PathPremises.step observe q = some (x,y)) :
    observe q = .step x y := by
  unfold PathPremises.step at seen
  split at seen
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
    assumption
  · contradiction

/-- A converted step is still a request in a single ambient context.
Its source and target need not have the same type. -/
theorem step_on_points :
    PathPremises.Edge observe (Derives T) x y ↔
      ClassMovement.proper (Law T) (Action T) x y := by
  constructor
  · rintro ⟨q,seen,proof⟩
    exact (one_instance T (step_view T seen)).mp proof
  · intro h
    have ⟨u,v,left,⟨q,seen,_⟩,right⟩ := h
    obtain ⟨d₁,c₁,a₁,_⟩ := same_fiber T left
    obtain ⟨d₂,c₂,a₂⟩ := connection (step_view T seen)
    obtain ⟨d₃,c₃,a₃,_⟩ := same_fiber T right
    have d := d₁.trans (d₂.trans d₃)
    have c := c₁.trans (c₂.trans c₃)
    have a := a₁.trans (a₂.trans a₃)
    obtain ⟨n,Γ,hs,start⟩ := x
    obtain ⟨m,Δ,ks,finish⟩ := y
    dsimp only at d
    subst m
    obtain rfl := eq_of_heq c
    obtain rfl := eq_of_heq a
    exact ⟨⟨n,Γ,hs,.step start finish⟩, rfl, (one_instance T rfl).mpr h⟩

variable {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))

/-- Reachability on classes of full dependent points. -/
def Reaches (a b : Endpoint n) :=
  ReflTransGen (ClassMovement.edge (Law T) (Action T))
    (Quot.mk (Law T) ⟨n,Γ,hs,a⟩) (Quot.mk (Law T) ⟨n,Γ,hs,b⟩)

theorem reaches_iff (a b : Endpoint n) :
    Reaches T Γ hs a b ↔ EqvGen (Law T) ⟨n,Γ,hs,a⟩ ⟨n,Γ,hs,b⟩ ∨
      Derives T ⟨n,Γ,hs,.path a b⟩ := by
  have edges : PathPremises.Edge observe (Derives T) =
      ClassMovement.proper (Law T) (Action T) :=
    funext fun _ => funext fun _ => propext (step_on_points T)
  rw [Reaches, ClassMovement.path_iff, path T (x := ⟨n,Γ,hs,a⟩) (y := ⟨n,Γ,hs,b⟩) rfl, edges]

/-- At unlike types only the proper-step question is available. -/
theorem different_types {a b : Endpoint n} (different : a.type ≠ b.type) :
    Reaches T Γ hs a b ↔ Derives T ⟨n,Γ,hs,.path a b⟩ := by
  rw [reaches_iff,or_iff_right]
  exact fun conv => different (eq_of_heq (same_fiber T conv).2.2.2)

/-- Lower a reachability question to the movement program. An equation
is an alternative even when proper steps can also reach the target. -/
def questions (a b : Endpoint n) : List (Query T) :=
  ⟨n,Γ,hs,.path a b⟩ ::
    if a.type = b.type then [⟨n,Γ,hs,.equation a.type a.value b.value⟩] else []

private theorem formation (a b : Endpoint n) :
    Typed T ⟨n,Γ,hs,.path a b⟩ ↔ AtPoint T ⟨n,Γ,hs,a⟩ ∧ AtPoint T ⟨n,Γ,hs,b⟩ :=
  step_points T (q := ⟨n,Γ,hs,.step a b⟩) (x := ⟨n,Γ,hs,a⟩) (y := ⟨n,Γ,hs,b⟩) rfl

theorem questions_iff (a b : Endpoint n) :
    (∃ q ∈ questions T Γ hs a b, Typed T q ∧ Derives T q) ↔
      AtPoint T ⟨n,Γ,hs,a⟩ ∧ AtPoint T ⟨n,Γ,hs,b⟩ ∧ Reaches T Γ hs a b := by
  obtain ⟨A,u⟩ := a
  obtain ⟨B,v⟩ := b
  by_cases same : A = B
  · subst B
    have formed : Typed T ⟨n,Γ,hs,.equation A u v⟩ ↔
        Typed T ⟨n,Γ,hs,.path ⟨A,u⟩ ⟨A,v⟩⟩ := by
      simp only [Typed,Sequent.requirements,Goal.requirements,Endpoint.requirements,Valid,
        List.mem_append,List.mem_cons,or_imp,forall_and]
      tauto
    simp [questions,formed,formation,reaches_iff]
    have eq := equation_iff T Γ hs A u v
    constructor
    · rintro (⟨⟨l,r⟩,p⟩ | ⟨⟨l,r⟩,e⟩)
      · exact ⟨l,r,.inr p⟩
      · exact ⟨l,r,.inl ((eq (formed.mpr ((formation ..).mpr ⟨l,r⟩))).mp e)⟩
    · rintro ⟨l,r,e | p⟩
      · exact .inr ⟨⟨l,r⟩,(eq (formed.mpr ((formation ..).mpr ⟨l,r⟩))).mpr e⟩
      · exact .inl ⟨⟨l,r⟩,p⟩
  · rw [different_types T Γ hs same]
    simp [questions,same,formation,and_assoc]

open Hosting.Premises CallReturn

/-- All the answers of the two lower-level calls, observed by existence,
are exactly the formed destinations reachable in the quotient. -/
theorem execute_reachability (a b : Endpoint n) :
    (∃ q ∈ questions T Γ hs a b,
      ∃ h, replay T.entry (T.declarations ++ q.requirements) h ∧
        ∃ tr, Evaluation (machine T) (.call q) () tr) ↔
      T.Formed ∧ AtPoint T ⟨n,Γ,hs,a⟩ ∧ AtPoint T ⟨n,Γ,hs,b⟩ ∧ Reaches T Γ hs a b := by
  rw [← questions_iff]
  simp only [execution_iff,Typed]
  exact ⟨fun ⟨q,h,f,u⟩ => ⟨f,q,h,u⟩,fun ⟨f,q,h,u⟩ => ⟨q,h,f,u⟩⟩

end DependentJudgments.Motion

end Mettapedia.GSLT.Compilation.Correctness

#print axioms Mettapedia.GSLT.Compilation.Correctness.ClassMovement.path_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.different_types
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.execute_reachability
