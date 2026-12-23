module

public import Mettapedia.Machines.AssignableArguments.LayersOfLog

/-!
# Which arguments need locations in the machine

In the model no program can tell which terms have locations, as long as no operation asks for one
that is not there and following variables ends (`names_only_where_needed`). In the region the
machine gives the outputs of the model, so there it is the same. Outside the region the machine can
tell. A term in which a location stands raises the bar when it is stored for good, and the same term
without locations need not. If a variable is bound that lies below the bar, the binding gets a
record, and the retry undoes it. If it lies above, the binding may get none, and stay.

* `machine_names_only_where_needed`: this is the only way. Under the same two conditions a program
  gives the outputs that it gives with locations in every term, if the bar goes up at the same
  operations (`Machine.raised`).
* `machine_hides_locations`: it does under a rule that goes by the functor (`Rule.byFunctor`). Such a
  rule lets only constants pass of the terms, some or all of them. Then the bar goes up with every
  term that has arguments, with locations or without.

Both are `Carried.outs_eq`, for the machine as a machine with layers (`Machine.layered`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F : Type u}

/-- **With locations in every term a program gives the same outputs**, if following ends in the
program as it is, no operation meets a term without the locations that it needs, and either the bar
goes up at the same operations or the rule cannot tell. -/
theorem machine_all_located {rule : Rule F} (ops : List (Op F)) :
    let start : Machine F := {rule := rule}
    let all := ops.map (Op.name fun _ => true)
    start.FollowingEnds ops → Out.unnamed ∉ start.outs ops →
    start.raised all = start.raised ops ∨ rule.Blind {} (fun _ _ => True) →
    start.outs all = start.outs ops := by
  intro start all ends named raised
  have nested : start.Nested := Machine.Allocated.empty.toNested
  have run := Carried.outs_eq (l := start.layered) (l' := start.layered) (bare := fun _ _ => True)
    ((Sim.empty _ .all).alike.carried (Nat.le_refl 0) (Nat.le_refl 0)) rfl (.inr fun _ => trivial)
    (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun op _ => op.name_same))
    (.inr (Machine.layered_follows nested ends)) (.inr (by rwa [Machine.layered_outs nested]))
    (by rw [Machine.layered_raised nested, Machine.layered_raised nested]
        exact raised.imp_right fun blind => ⟨rfl, blind⟩)
  rw [Machine.layered_outs nested, Machine.layered_outs nested] at run
  exact run.1

/-- **In the machine only the bar shows which terms have locations.** A program gives the outputs
that it gives with locations in every term, also outside the region, if no operation meets a term
without the locations that it needs, if following variables ends, and if the bar goes up at the same
operations. -/
theorem machine_names_only_where_needed {rule : Rule F} (ops : List (Op F)) :
    let start : Machine F := {rule := rule}
    let all := ops.map (Op.name fun _ => true)
    start.FollowingEnds ops → Out.unnamed ∉ start.outs ops → start.raised ops = start.raised all →
    start.outs ops = start.outs all :=
  fun ends named raised => (machine_all_located ops ends named (.inl raised.symm)).symm

/-- **A machine whose rule goes by the functor hides the locations**, under the other two conditions.
Its bar goes up with each term that has arguments, with locations or without; and a rule that lets a
free variable pass compares two variables, which are in the same order in both runs. -/
theorem machine_hides_locations (small : Op F → F → Bool) (older : Bool) (ops : List (Op F)) :
    let start : Machine F := {rule := .byFunctor small older}
    start.FollowingEnds ops → Out.unnamed ∉ start.outs ops →
    start.outs ops = start.outs (ops.map (Op.name fun _ => true)) :=
  fun ends named => (machine_all_located ops ends named (.inr (.inl ⟨small, older, rfl⟩))).symm

/-- Following ends all through the run when the newer of two free variables refers to the older. -/
theorem machine_followingEnds_of_newerToOlder {rule : Rule F} (ops : List (Op F))
    (down : ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (Machine.after {rule := rule} first).toState op) :
    Machine.FollowingEnds {rule := rule} ops := by
  rintro start ⟨last, rfl⟩ r _
  exact machine_following_ends start (fun first op rest split => down first op (rest ++ last)
    (by rw [split, List.append_assoc]; rfl)) _ (.head _) r

end Mettapedia.Machines.AssignableArguments
