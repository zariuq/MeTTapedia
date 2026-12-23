module

public import Mettapedia.Logic.TierZero.QDag
public import Mettapedia.GSLT.Core.GSLT

/-!
# Execution as a proof of finite reachability

A judgment names both endpoints and the ordered observations of the run.
Composition can split the proof at any intermediate world. A successful
trace establishes one path. It makes no claim that another path does not
exist or that every computation terminates. The result works for a
nondeterministic step relation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Execution
open Mettapedia.Logic

universe u v
variable {X : Type u} {E : Type v} (step : X → E → X → Prop)

structure Segment (X : Type u) (E : Type v) where
  start : X
  events : List E
  stop : X
  deriving DecidableEq

inductive Run : X → List E → X → Prop
  | idle (x) : Run x [] x
  | next {x e y es z} (first : step x e y) (rest : Run y es z) : Run x (e :: es) z

inductive Rule : List (Segment X E) → Segment X E → Prop
  | idle (x) : Rule [] ⟨x,[],x⟩
  | edge {x e y} (fired : step x e y) : Rule [] ⟨x,[e],y⟩
  | join (x es y fs z) :
      Rule [⟨x,es,y⟩,⟨y,fs,z⟩] ⟨x,es ++ fs,z⟩

variable {step}

theorem Run.append {x y z : X} {es fs : List E}
    (l : Run step x es y) (r : Run step y fs z) : Run step x (es ++ fs) z := by
  induction l with
  | idle => exact r
  | next h _ ih => exact .next h (ih r)

theorem derives_iff {x z : X} {es : List E} :
    Derives (Rule step) ⟨x,es,z⟩ ↔ Run step x es z := by
  constructor
  · intro d
    refine Derives.least (fun seg => Run step seg.start seg.events seg.stop) ?_ d
    intro ps seg h children
    cases h with
    | idle => exact .idle _
    | edge fired => exact .next fired (.idle _)
    | join x as y bs z =>
      have l : Run step x as y := children ⟨x,as,y⟩ (by simp)
      have r : Run step y bs z := children ⟨y,bs,z⟩ (by simp)
      exact l.append r
  · intro h
    induction h with
    | idle x => exact .node [] _ (.idle x) (by simp)
    | @next x e y es z fired _ ih =>
      refine .node _ _ (.join x [e] y es z) ?_
      intro seg mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact .node [] _ (.edge fired) (by simp)
      · obtain rfl := List.mem_singleton.mp tail
        exact ih

/-- For an abstract GSLT one may observe each destination, even when the
system does not give its transitions names. -/
def visits (g : Mettapedia.GSLT.GSLT) (x e y : g.Term) : Prop :=
  g.Step x y ∧ e = y

theorem path_iff (g : Mettapedia.GSLT.GSLT) (x z : g.Term) :
    Nonempty (g.RewritePath x z) ↔
      ∃ es, Derives (Rule (visits g)) ⟨x,es,z⟩ := by
  simp only [derives_iff]
  constructor
  · rintro ⟨path⟩
    induction path with
    | nil x => exact ⟨[], .idle x⟩
    | cons h _ ih =>
      obtain ⟨es,run⟩ := ih
      exact ⟨_ :: es, .next ⟨h,rfl⟩ run⟩
  · rintro ⟨_,run⟩
    induction run with
    | idle x => exact ⟨.nil x⟩
    | next h _ ih =>
      obtain ⟨p⟩ := ih
      exact ⟨.cons h.1 p⟩

/-- Use the actual committed state transition of the resource machine.
A failed probe and a refusal that stops replay are distinguished. -/
theorem committed_iff {S W α : Type} [DecidableEq S] (probe : Bool)
    (x z : QDag.State S W α) (rs : List (QDag.Record S W α)) :
    Derives (Rule fun b r a => QDag.step probe r b = .commit a) ⟨x,rs,z⟩ ↔
      QDag.Commits probe x rs z := by
  rw [derives_iff]
  constructor
  · intro h
    induction h with
    | idle => exact .nil _
    | next first _ ih => exact .cons first ih
  · intro h
    induction h with
    | nil => exact .idle _
    | cons first _ ih => exact .next first ih

/-- For decidable steps, there is an exact local witness interface. A
join checks the intermediate world and the complete ordered event list. -/
inductive Piece (X : Type u) (E : Type v) where
  | idle (x : X)
  | edge (x : X) (e : E) (y : X)
  | join (x : X) (es : List E) (y : X) (fs : List E) (z : X)

variable (step) [DecidableEq X] [DecidableEq E] [∀ x e y, Decidable (step x e y)]

def check : Piece X E → List (Segment X E) → Segment X E → Bool
  | .idle x, ps, j => decide (ps = [] ∧ j = ⟨x,[],x⟩)
  | .edge x e y, ps, j => decide (ps = [] ∧ j = ⟨x,[e],y⟩ ∧ step x e y)
  | .join x es y fs z, ps, j =>
    decide (ps = [⟨x,es,y⟩,⟨y,fs,z⟩] ∧ j = ⟨x,es ++ fs,z⟩)

def witness : RuleWitness (Rule step) where
  W := Piece X E
  isInstance := check step
  sound p ps j h := by
    cases p with
    | idle x =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
      exact .idle x
    | edge x e y =>
      obtain ⟨rfl,rfl,ok⟩ := of_decide_eq_true h
      exact .edge ok
    | join x es y fs z =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
      exact .join x es y fs z
  complete ps j h := by
    cases h with
    | idle x => exact ⟨.idle x, by simp [check]⟩
    | @edge x e y h => exact ⟨.edge x e y, by simp [check,h]⟩
    | join x es y fs z => exact ⟨.join x es y fs z, by simp [check]⟩

/-- The same sorted-stack executor used by proofs can carry a witness
to an actual finite run. A read of a cached proof has no effect on X. -/
theorem stack_iff {X E : Type} (fires : X → E → X → Prop) [DecidableEq X]
    [DecidableEq E] [∀ x e y, Decidable (fires x e y)] (x z : X) (es : List E) :
    (∃ t : QDag.Authority.Proof (witness fires) Unit,
      QDag.Authority.evaluate (witness fires) .empty t = some (⟨x,es,z⟩,.empty)) ↔
      Run fires x es z := by
  refine (QDag.Authority.exact_at (witness fires) (fun _ => ()) .empty ?_ _).trans derives_iff
  intro _ _ _ h
  simp [QDag.Store.empty, QDag.Bank.lookup] at h

end Mettapedia.Logic.TierZero.QMetagraph.Execution
