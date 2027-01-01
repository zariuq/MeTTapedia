module

public import Mettapedia.Machines.TIsa.EquationCompiler.Bindings
public import Mettapedia.Machines.TIsa.EquationCompiler.Unchanged
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup

/-!
# Changing the active arity of a parameter bank

The callees share a bank. A call writes a prefix as long as the
destination's parameter list. All argument expressions read from
the old state. Unused parameter places can remain untouched, even
when a later tail call grows the active prefix again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

variable {X L V : Type} {n : Nat} [DecidableEq X]

theorem reads_from_old {moves : Moves X V} {s t : X → V}
    (unique : (moves.map Move.dst).Nodup) (success : together s moves = some t)
    {m : Move X V} (member : m ∈ moves) :
    m.rhs.eval s = some (t m.dst) := by
  induction moves generalizing t with
  | nil => contradiction
  | cons a more ih =>
    obtain ⟨unused,rest⟩ := List.nodup_cons.mp unique
    obtain ⟨v,value,run⟩ := Option.bind_eq_some_iff.mp success
    obtain ⟨after,all,finish⟩ := Option.bind_eq_some_iff.mp run
    cases finish
    rcases List.mem_cons.mp member with rfl|inMore
    · simpa only [Function.update_self] using value
    · have diff : m.dst ≠ a.dst := fun eq => unused (eq ▸ List.mem_map_of_mem inMore)
      rw [Function.update_of_ne diff]
      exact ih rest all inMore

theorem succeeds (moves : Moves X V) (s : X → V)
    (ready : ∀ m ∈ moves, ∃ v, m.rhs.eval s = some v) :
    ∃ t, together s moves = some t := by
  induction moves with
  | nil => exact ⟨s,rfl⟩
  | cons m ms ih =>
    obtain ⟨v,value⟩ := ready m List.mem_cons_self
    obtain ⟨t,run⟩ := ih (fun x mem => ready x (List.mem_cons_of_mem _ mem))
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨v,value,Option.bind_eq_some_iff.mpr ⟨t,run,rfl⟩⟩⟩

def arguments (slots : Fin n → X) (args : Fin n → Expr X V) : Moves X V :=
  (List.finRange n).map fun i => ⟨slots i,args i⟩

omit [DecidableEq X] in
theorem destinations {slots : Fin n → X} (different : Function.Injective slots)
    (args : Fin n → Expr X V) :
    ((arguments slots args).map Move.dst).Nodup := by
  rw [arguments,List.map_map]
  exact List.Nodup.map different (List.nodup_finRange n)

variable {slots : Fin n → X} (different : Function.Injective slots)
    (args : Fin n → Expr X V) (s : X → V)

def send (slots : Fin n → X) (args : Fin n → Expr X V) :=
  schedule (changes (arguments slots args))

include different

theorem send_eq :
    (send slots args).run s = together s (arguments slots args) := by
  have unique := destinations different args
  rw [send,scheduled_correct _ (changes_unique unique),omission unique]

theorem sent {t : X → V} (done : (send slots args).run s = some t) (i : Fin n) :
    (args i).eval s = some (t (slots i)) := by
  rw [send_eq different] at done
  exact reads_from_old (destinations different args) done
    (m := ⟨slots i,args i⟩) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

theorem sends_iff :
    (∃ t, (send slots args).run s = some t) ↔ ∀ i, ∃ v, (args i).eval s = some v := by
  constructor
  · rintro ⟨t,run⟩ i
    exact ⟨_,sent different args s run i⟩
  · intro ready
    rw [send_eq different]
    apply succeeds
    intro m mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact ready i

theorem inactive {t : X → V} (done : (send slots args).run s = some t)
    (x : X) (outside : ∀ i, x ≠ slots i) : t x = s x := by
  rw [send_eq different] at done
  apply stays_put done
  intro inside
  obtain ⟨m,mem,eq⟩ := List.mem_map.mp inside
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact outside i eq.symm

theorem placed [DecidableEq L] (layout : Layout X L) (before : L → V) :
    (((send slots args).emit layout).run before).map layout.read =
      together (layout.read before) (arguments slots args) := by
  have unique := destinations different args
  rw [send,placed_moves _ (changes_unique unique),omission unique]

omit different in
theorem charge (slots : Fin n → X) :
    (send slots args).evaluations = (changes (arguments slots args)).length ∧
      (send slots args).evaluations ≤ n := by
  refine ⟨plan_cost,?_⟩
  rw [send,plan_cost]
  exact (List.length_filter_le _ _).trans (by simp [arguments])

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
