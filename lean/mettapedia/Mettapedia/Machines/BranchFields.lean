module

public import Mettapedia.Machines.PatternFields
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets

/-!
# What an alternative needs from overwritten fields

A guard reads a new linear pattern and can try further computations
before it commits. They can succeed, throw or fail with observable
effects. The alternative is entitled to the old values of the slots
it reads. The projected fields need no undo when none occur there.

More generally, if independent old contents are possible, the exact
information for recovery is the intersection of overwritten and read
coordinates. The reader can also see every coordinate after the write.
The cost counts distinguishable saved states, excluding the fixed masks,
the shared substitution and the decision about whether to commit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BranchFields

open PatternFields
variable {S K V Event A : Type} [DecidableEq S]

def view (r : Finset S) (w : S → V) : r → V := fun i => w i

/-- All remaining guard actions run with the projection installed. The
first component carries their effects even if the guard rejects. -/
def branch (guard : (S → Option V) → Event × Option A)
    (env : S → Option V) (otherwise : Unit → A) : Event × A :=
  let step := guard env
  (step.1, step.2.getD (otherwise ()))

theorem no_restore [DecidableEq V] (fields : List (S × K))
    (linear : (fields.map Prod.fst).Nodup) (row : K → V)
    (w : S → Option V) (fresh : ∀ i ∈ fields.map Prod.fst, w i = none)
    (r : Finset S) (privateFields : ∀ i ∈ r, i ∉ fields.map Prod.fst)
    (guard : (S → Option V) → Event × Option A) (other : (r → Option V) → A) :
    (solve row fields w).map (fun env => branch guard env (fun _ => other (view r w))) =
      let env := project row w fields
      some (branch guard env (fun _ => other (view r env))) := by
  have eq : view r (project row w fields) = view r w := by
    funext x
    exact outside _ _ _ _ (privateFields _ x.property)
  rw [solve_linear row linear fresh]
  simp only [Option.map_some, eq]

def overwrite (writes : Finset S) (next prev : S → V) : S → V :=
  fun i => if i ∈ writes then next i else prev i

/-- Restore only the part of the old state which is both hidden by the
write and visible on the alternative. -/
def recover (writes reads : Finset S) (now : S → V)
    (saved : ↥(writes ∩ reads) → V) : reads → V :=
  fun i => if h : i.val ∈ writes then saved ⟨i, Finset.mem_inter.mpr ⟨h,i.property⟩⟩ else now i

theorem sufficient (writes reads : Finset S) (next prev : S → V) :
    recover writes reads (overwrite writes next prev) (view (writes ∩ reads) prev) =
      view reads prev := by
  funext i
  by_cases h : i.val ∈ writes <;> simp [recover, view, overwrite, h]

theorem exact_states (writes reads : Finset S) [Fintype V] :
    Fintype.card (↥(writes ∩ reads) → V) = Fintype.card V ^ (writes ∩ reads).card := by
  simp

theorem minimum (writes reads : Finset S) [Fintype V] (next : S → V)
    {Code : Type} [Fintype Code] (save : (S → V) → Code)
    (retry : (S → V) → Code → (↥reads → V))
    (right : ∀ w, retry (overwrite writes next w) (save w) = view reads w) :
    Fintype.card V ^ (writes ∩ reads).card ≤ Fintype.card Code := by
  let build (x : ↥(writes ∩ reads) → V) : S → V :=
    fun i => if h : i ∈ writes ∩ reads then x ⟨i,h⟩ else next i
  have erased (x) : overwrite writes next (build x) = next := by
    funext i
    by_cases h : i ∈ writes <;> simp [overwrite, build, h]
  have sep : Function.Injective (fun x => save (build x)) := by
    intro x y same
    change save (build x) = save (build y) at same
    have a := right (build x)
    have b := right (build y)
    rw [erased, same] at a
    rw [erased] at b
    funext i
    have eq := congrFun (a.symm.trans b) ⟨i.val, (Finset.mem_inter.mp i.property).2⟩
    simpa only [view, build, dite_eq_left i.property] using eq
  rw [← exact_states writes reads]
  exact Fintype.card_le_of_injective _ sep

theorem visible_failure :
    let w := fun _ : Bool => (none : Option Bool)
    let env := project id w [(false,true)]
    let guard := fun _ : Bool → Option Bool => ([1,2],(none : Option (Option Bool)))
    branch guard env (fun _ => w false) = ([1,2],none) ∧
    branch guard env (fun _ => env false) = ([1,2],some true) := by
  decide

end Mettapedia.Machines.BranchFields
