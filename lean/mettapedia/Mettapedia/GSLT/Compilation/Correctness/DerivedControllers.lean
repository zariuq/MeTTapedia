module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedEventPaths

/-!
# Reading a proof word with a private control state

A controller receives one checked event, emits a nonempty block at
the mapped endpoints and passes its new state to the next event.
A fixed action, a schedule indexed by input position and a finite
state transducer are instances. For composition, the second machine
sees *every* emitted event, including intermediate events. An input
index cannot be substituted for an output index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

structure Controller (A B : Stage) (f : State A → State B) where
  Memory : Type
  initial : Memory
  read : ∀ {x y : State A}, Memory → (e : Firing A) → Edge A x y e →
    Option (Memory × Block B (f x) (f y))

namespace Controller

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}
  {x y z : State A}

def walk (u : Controller A B f) :
    {x y : State A} → u.Memory → Trace A x y → Option (u.Memory × Trace B (f x) (f y))
  | _,_,s,.nil _ => some (s,.nil _)
  | _,_,s,.cons (site := e) h rest =>
    (u.read s e h).bind fun first =>
      (walk u first.1 rest).map fun last => (last.1,first.2.val.append _ last.2)

variable (u : Controller A B f) (v : Controller B C g)

theorem walk_append (s : u.Memory) (p : Trace A x y) (q : Trace A y z) :
    u.walk s (p.append _ q) =
      (u.walk s p).bind fun mid =>
        (u.walk mid.1 q).map fun last => (last.1,mid.2.append _ last.2) := by
  induction p generalizing s with
  | nil => simp [walk]
  | @cons _ _ _ e h p ih =>
    rw [EventPath.append,walk,walk]
    cases hit : u.read s e h with
    | none => rfl
    | some first =>
      simp only [Option.bind_some,ih]
      cases u.walk first.1 p with
      | none => rfl
      | some mid =>
        simp only [Option.map_some,Option.bind_some]
        cases u.walk mid.1 q <;> simp [EventPath.append_assoc]

theorem grows {s t : u.Memory} {p : Trace A x y} {q : Trace B (f x) (f y)}
    (hit : u.walk s p = some (t,q)) : p.pathLength _ ≤ q.pathLength _ := by
  induction p generalizing s t with
  | nil => exact Nat.zero_le _
  | cons h p ih =>
    rw [walk] at hit
    obtain ⟨⟨mid,b⟩,_,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨t',r⟩,tail,eq⟩ := Option.map_eq_some_iff.mp next
    cases eq
    rw [EventPath.pathLength,EventPath.pathLength_append]
    exact Nat.add_le_add b.property (ih tail)

def carry (s : u.Memory) (p : Block A x y) : Option (u.Memory × Block B (f x) (f y)) :=
  (u.walk s p.val).pmap (fun q h =>
    (q.1,⟨q.2,lt_of_lt_of_le p.property (u.grows (q := q.2) (t := q.1) h)⟩)) (fun _ h => h)

theorem carry_val (s : u.Memory) (p : Block A x y) :
    (u.carry s p).map (fun r => (r.1,r.2.val)) = u.walk s p.val := by
  unfold carry
  rw [Option.map_pmap]
  erw [Option.pmap_eq_map _ id, Option.map_id]
  rfl

theorem carry_iff (s t : u.Memory) (p : Block A x y) (q : Block B (f x) (f y)) :
    u.carry s p = some (t,q) ↔ u.walk s p.val = some (t,q.val) := by
  rw [← u.carry_val]
  constructor
  · intro h
    rw [h]; rfl
  · intro hit
    obtain ⟨⟨k,b⟩,ok,e⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨rfl,same⟩ := Prod.mk.inj e
    have eq : b = q := Subtype.ext same
    subst q
    exact ok

def compose : Controller A C (g ∘ f) where
  Memory := u.Memory × v.Memory
  initial := (u.initial,v.initial)
  read s e h := (u.read s.1 e h).bind fun b =>
    (v.carry s.2 b.2).map fun c => ((b.1,c.1),c.2)

theorem walk_comp (s : u.Memory) (t : v.Memory) (p : Trace A x y) :
    (u.compose v).walk (s,t) p = (u.walk s p).bind fun b =>
      (v.walk t b.2).map fun c => ((b.1,c.1),c.2) := by
  induction p generalizing s t with
  | nil => rfl
  | @cons x y z e h p ih =>
    erw [walk.eq_2,walk.eq_2]
    change ((u.read s e h).bind fun b =>
      (v.carry t b.2).map fun c => ((b.1,c.1),c.2)).bind _ = _
    cases u.read s e h with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      cases next : v.carry t b.2 with
      | none =>
        have lost := v.carry_val t b.2
        rw [next,Option.map_none] at lost
        cases u.walk b.1 p with
        | none => rfl
        | some d =>
          simp only [Option.map_some,Option.bind_some,v.walk_append,← lost]
          rfl
      | some c =>
        have got := (v.carry_iff t c.1 b.2 c.2).mp next
        erw [Option.map_some,Option.bind_some,ih]
        cases u.walk b.1 p with
        | none => rfl
        | some d =>
          simp only [Option.map_some,Option.bind_some,v.walk_append,got]
          cases v.walk c.1 d.2 <;> rfl

def fixed (a : Action A B f) : Controller A B f where
  Memory := Unit
  initial := ()
  read _ e h := (a e h).map fun b => ((),b)

theorem walk_fixed (a : Action A B f) (p : Trace A x y) :
    (fixed a).walk () p = (Action.walk a p).map fun q => ((),q) := by
  induction p with
  | nil => rfl
  | @cons x y z e h p ih =>
    erw [walk.eq_2,Action.walk.eq_2]
    change ((a e h).map fun b => ((),b)).bind _ = _
    cases a e h with
    | none => rfl
    | some q =>
      erw [Option.map_some,Option.bind_some,ih]
      cases Action.walk a p <;> rfl

/-- Position in the incoming script is a bound argument of the chooser. -/
def scheduled (plan : Nat → Action A B f) : Controller A B f where
  Memory := Nat
  initial := 0
  read i e h := (plan i e h).map fun b => (i+1,b)

end Controller

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived
