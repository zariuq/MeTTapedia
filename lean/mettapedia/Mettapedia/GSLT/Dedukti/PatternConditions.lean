module

public import Mettapedia.GSLT.Dedukti.PatternConflict
public import Mettapedia.GSLT.Dedukti.RuleForms

/-!
# Solving the facts of a rewrite pattern

A pattern may require the same variable to have several types and several
values. Each demand is extracted from the facts of the left side, before
any assignment is chosen. Injectivity permits projecting a demand through
an application. The same assignment must satisfy every projection.

A chain of such demands can identify variables. A cycle that goes through
a proper subterm of a fixed application excludes normalizing solutions,
even if the other steps in the cycle are just identifications.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.PatternConflict

open Mettapedia.GSLT.LanguageDef LF
open LFTyping (Ctx subst)
open Mettapedia.Logic.Relation (Confluent IsNormalFormOf)

variable {θ ρ : Theory} {fixed : String → Prop} {L : RuleTypingLaws ρ θ fixed}
  {F G : PatternFact} {Γ : Ctx} {i j : Nat} {s : Bool}
  {a b f g x y z u v n : Term} {σ : Nat → Term}

/-- Common head and number of supplied arguments at a pair of sites. -/
inductive Parallel (fixed : String → Prop) : Term → Term → Prop where
  | symbol {c : String} : fixed c → Parallel fixed (.con c) (.con c)
  | app {f g a b : Term} : Parallel fixed f g → Parallel fixed (.app f a) (.app g b)

theorem Parallel.rigid (pair : Parallel fixed f g) (σ : Nat → Term) :
    RigidHead fixed (inst σ f) ∧ RigidHead fixed (inst σ g) := by
  induction pair with
  | symbol h => exact ⟨.con h, .con h⟩
  | app _ ih => exact ⟨.app _ ih.1, .app _ ih.2⟩

/-- An equation visible in two matching spines, in either orientation.
Both continuations of a split are available. -/
inductive Segment (fixed : String → Prop) : Term → Term → Term → Term → Prop where
  | left {a b : Term} : Segment fixed a b a b
  | right {a b : Term} : Segment fixed a b b a
  | fn {f g a b u v : Term} : Parallel fixed f g → Segment fixed f g u v →
      Segment fixed (.app f a) (.app g b) u v
  | arg {f g a b u v : Term} : Parallel fixed f g → Segment fixed a b u v →
      Segment fixed (.app f a) (.app g b) u v

theorem Segment.project (laws : RuleTypingLaws ρ θ fixed) (part : Segment fixed a b u v)
    (eq : Conv θ (inst σ a) (inst σ b)) : Conv θ (inst σ u) (inst σ v) := by
  induction part with
  | left => exact eq
  | right => exact .symm _ _ eq
  | fn pair _ ih | arg pair _ ih =>
    obtain ⟨first, second⟩ := pair.rigid σ
    simp only [inst_app] at eq
    have parts := laws.applications first second eq
    first | exact ih parts.1 | exact ih parts.2

inductive Demand (fixed : String → Prop) : PatternFact → Term → Term → Prop where
  | equation {a b x y : Term} : Segment fixed a b x y → Demand fixed (.are a b) x y
  | left {F G : PatternFact} {x y : Term} : Demand fixed F x y → Demand fixed (.both F G) x y
  | right {F G : PatternFact} {x y : Term} : Demand fixed G x y → Demand fixed (.both F G) x y

theorem Demand.forced (demand : Demand fixed F x y) (holds : (F.inst σ).Holds L Γ) :
    Conv θ (inst σ x) (inst σ y) := by
  induction demand with
  | equation part => exact part.project L holds
  | left _ ih => exact ih holds.1
  | right _ ih => exact ih holds.2

/-- A repeated place cannot have different values on its two occurrences. -/
theorem Demand.agree (one : Demand fixed F x a) (two : Demand fixed F x b)
    (holds : (F.inst σ).Holds L Γ) : Conv θ (inst σ a) (inst σ b) :=
  .trans _ _ _ (.symm _ _ (one.forced holds)) (two.forced holds)

inductive Assigned : PatternFact → Term → Term → Prop where
  | has {x a : Term} : Assigned (.has x a) x a
  | left {F G : PatternFact} {x a : Term} : Assigned F x a → Assigned (.both F G) x a
  | right {F G : PatternFact} {x a : Term} : Assigned G x a → Assigned (.both F G) x a

theorem Assigned.forced (entry : Assigned F x a) (holds : (F.inst σ).Holds L Γ) :
    L.Entries Γ ∧ L.Ty Γ (inst σ x) (inst σ a) := by
  induction entry with
  | has => exact holds
  | left _ ih => exact ih holds.1
  | right _ ih => exact ih holds.2

theorem Assigned.agree (one : Assigned F x a) (two : Assigned F x b)
    (holds : (F.inst σ).Holds L Γ) : Conv θ (inst σ a) (inst σ b) :=
  L.unique (one.forced holds).1 (one.forced holds).2 (two.forced holds).2

/-- A demand on variable i mentions variable j at the end of a rigid
path. A bare alias gives a non-strict edge. -/
def Edge (θ : Theory) (fixed : String → Prop) (F : PatternFact) (s : Bool) (i j : Nat) : Prop :=
  ∃ t, Demand fixed F (.var i) t ∧ At θ 0 j t s

theorem Edge.realize (edge : Edge θ fixed F s i j) (holds : (F.inst σ).Holds L Γ) :
    Link θ (σ i) (σ j) := by
  obtain ⟨_, demand, path⟩ := edge
  exact path.solution σ (by simpa only [inst_var] using demand.forced holds)

abbrev Connected (θ : Theory) (fixed : String → Prop) (F : PatternFact) :=
  Relation.ReflTransGen (fun i j => ∃ s, Edge θ fixed F s i j)

theorem realize (chain : Connected θ fixed F i j) (holds : (F.inst σ).Holds L Γ) :
    Relation.ReflTransGen (Link θ) (σ i) (σ j) := by
  induction chain with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨_, edge⟩ := step
    exact ih.tail (edge.realize holds)

theorem conflict (conf : Confluent (Step θ)) (head : θ.Headed)
    (edge : Edge θ fixed F true i j) (back : Connected θ fixed F j i)
    (nf : IsNormalFormOf (Step θ) (σ i) n) : ¬ (F.inst σ).Holds L Γ := by
  intro holds
  obtain ⟨_, demand, path⟩ := edge
  exact path.impossible conf head σ (by simpa only [inst_var] using demand.forced holds)
    (realize back holds) nf

/-- Below a binder every solution leaves the local variable in place. -/
theorem missing_under (conf : Confluent (Step θ)) (head : θ.Headed)
    (eq : Demand fixed F (.lam f a) (.lam g b))
    (path : At θ 1 0 a s) (absent : Commutativity.occurs 0 b = false) :
    ¬ (F.inst σ).Holds L Γ := by
  intro holds
  have same := eq.forced holds
  simp only [inst_lam] at same
  have bodies := (Conv.lam_injective conf head same).2
  rw [inst, inst, instantiate_underBinder, instantiate_underBinder] at bodies
  exact missing conf head L.closed (by decide) path absent σ bodies

/-- Identifying two arguments is a consequence of every solution. The
substitution lowers the first argument to index zero and sends the second
to the same name. Neither occurrence is chosen independently. -/
theorem diagonal (conf : Confluent (Step θ)) (head : θ.Headed)
    (eq : Demand fixed F (.lam f (.lam g a)) (.lam x (.lam y b)))
    (holds : (F.inst σ).Holds L Γ) :
    Conv θ (subst 0 (.var 0) (instantiate σ 2 a)) (subst 0 (.var 0) (instantiate σ 2 b)) := by
  have same := eq.forced holds
  simp only [inst_lam] at same
  have bodies := (Conv.lam_injective conf head (Conv.lam_injective conf head same).2).2
  simp only [inst, instantiate_underBinder] at bodies
  exact bodies.subst L.closed 0 (.var 0)

/-- A fact can mention the pattern variables already in scope. Under
`each` it can also mention the newly introduced local variable. -/
def Scoped : Nat → PatternFact → Prop
  | _, .nothing => True
  | d, .both F G => Scoped d F ∧ Scoped d G
  | d, .has t A | d, .gives _ t A | d, .are t A => LF.WellScoped d t ∧ LF.WellScoped d A
  | d, .each D F => LF.WellScoped d D ∧ Scoped (d + 1) F

theorem Scoped.congr {τ : Nat → Term} {d : Nat} (scope : Scoped d F)
    (agree : ∀ i < d, σ i = τ i) : F.inst σ = F.inst τ := by
  induction F generalizing d σ τ with
  | nothing => rfl
  | both _ _ left right =>
    exact congrArg₂ PatternFact.both (left scope.1 agree) (right scope.2 agree)
  | has | gives | are =>
    rw [PatternFact.inst, PatternFact.inst, inst_congr scope.1 agree, inst_congr scope.2 agree]
  | each _ _ inner =>
    rw [PatternFact.inst, PatternFact.inst, inst_congr scope.1 agree]
    apply congrArg
    apply inner scope.2
    rintro (_ | i) hi
    · rfl
    · exact congrArg (LFTyping.lift 1 0) (agree i (Nat.lt_of_succ_lt_succ hi))

end Mettapedia.GSLT.Dedukti.PatternConflict
