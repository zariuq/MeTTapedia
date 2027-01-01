module

public import Mettapedia.Machines.TIsa.EquationCompiler.Schedule

/-!
# Omitting unchanged parameters

New arguments are read in the entry state. Omitting a parameter that
passes itself has no effect when destinations are distinct, including
when a later computation fails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X V : Type} [DecidableEq X]

def stays (m : Move X V) : Bool :=
  match m.rhs with
  | .var y => m.dst == y
  | _ => false

def changes (ms : Moves X V) := ms.filter fun m => !stays m

theorem stays_read {m : Move X V} (same : stays m) (s : X → V) :
    m.rhs.eval s = some (s m.dst) := by
  rcases m with ⟨x,e⟩
  cases e <;> simp [stays] at same
  subst x
  rfl

theorem stays_put {s t : X → V} {ms : Moves X V} (run : together s ms = some t)
    {x : X} (away : x ∉ ms.map Move.dst) : t x = s x := by
  induction ms generalizing t with
  | nil => cases run; rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at away
    obtain ⟨v,_,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨u,walk,finish⟩ := Option.bind_eq_some_iff.mp more
    cases finish
    exact (Function.update_of_ne away.1 _ _).trans (ih walk away.2)

theorem changes_unique {ms : Moves X V} (unique : (ms.map Move.dst).Nodup) :
    ((changes ms).map Move.dst).Nodup :=
  unique.sublist ((List.filter_sublist ..).map _)

theorem omission {ms : Moves X V} (unique : (ms.map Move.dst).Nodup)
    (s : X → V) : together s (changes ms) = together s ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp unique
    by_cases same : stays m
    · have eq : changes (m::ms) = changes ms := by simp [changes,same]
      rw [eq,ih tail,together,stays_read same s]
      cases run : together s ms with
      | none => rfl
      | some t =>
        change some t = some (Function.update t m.dst (s m.dst))
        rw [← stays_put run away,Function.update_eq_self]
    · have eq : changes (m::ms) = m::changes ms := by simp [changes,same]
      rw [eq,together,together,ih tail]

theorem plan_cost {ms : Moves X V} :
    (schedule (changes ms)).evaluations = (changes ms).length :=
  (scheduled _).cost.1

theorem repeated_destination :
    let a : Move Nat Nat := ⟨0,.var 0⟩
    let b : Move Nat Nat := ⟨0,.num 7⟩
    (together id (changes [a,b])).map (fun σ => σ 0) ≠
      (together id [a,b]).map (fun σ => σ 0) := by decide +kernel

end Mettapedia.Machines.TIsa.EquationCompiler
