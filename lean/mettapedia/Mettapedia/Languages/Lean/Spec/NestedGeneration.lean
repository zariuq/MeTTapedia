module

public import Mettapedia.Languages.Lean.Spec.NestedTraversal

/-!
# Generation and sharing of mutual auxiliary families
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

/-- The suffix counter is shared across mutual siblings and all later
discoveries. Occupied names consume a suffix without creating a row. -/
structure Queue where
  requests : List Request := []
  next : Nat := 1

/-- The kernel's indexed `_nested` names, using ordinary string append
so that comparison also reduces during proof checking. -/
def candidate (I : Name) (i : Nat) : Name :=
  (Lean.Name.append `_nested I).modifyBase fun n =>
    match n with
    | .str p s => .str p (s ++ "_" ++ toString i)
    | _ => .str n ("_" ++ toString i)

def nextName (E : Env) (I : Name) : Nat → Nat → Except Error (Name × Nat)
  | 0, _ => .error .exhausted
  | fuel + 1, i =>
    match E.lookup (candidate I i) with
    | none => .ok (candidate I i, i+1)
    | some _ => nextName E I fuel (i+1)

theorem nextName_fresh {E : Env} {I n : Name} {fuel start stop : Nat}
    (h : nextName E I fuel start = .ok (n, stop)) :
    E.lookup n = none ∧ start < stop ∧ n = candidate I (stop - 1) ∧
    ∀ j, start ≤ j → j + 1 < stop → (E.lookup (candidate I j)).isSome = true := by
  induction fuel generalizing start with
  | zero => cases h
  | succ fuel ih =>
    rw [nextName] at h
    split at h
    · next fresh =>
      cases h
      exact ⟨fresh, by omega, rfl, by intros; omega⟩
    · next _ used =>
      obtain ⟨fresh, gt, name, prior⟩ := ih h
      refine ⟨fresh, by omega, name, ?_⟩
      intro j lo hi
      by_cases hj : start = j
      · subst j
        rw [used]
        rfl
      · exact prior j (by omega) hi

/-- All members of the installed mutual declaration share the levels
and parameters of the triggering application. -/
def enqueue (E : Env) (fuel : Nat) (C : Container) :
    List Name → Queue → Except Error Queue
  | [], q => .ok q
  | I :: rest, q => do
    let D := { C with name := I }
    if q.requests.any (sameKey D ·.container) then throw .container
    let (n,i) ← nextName E I fuel q.next
    enqueue E fuel C rest ⟨q.requests ++ [⟨D,n⟩], i⟩

/-- A new group contributes exactly one row per installed name in the
installed order. Existing assignments are a literal prefix. -/
theorem enqueue_order {E : Env} {fuel : Nat} {C : Container} {names : List Name} {q q' : Queue}
    (h : enqueue E fuel C names q = .ok q') :
    ∃ added, q'.requests = q.requests ++ added ∧
      added.map Request.container = names.map (fun I => { C with name := I }) ∧
      ∀ r ∈ added, E.lookup r.temporary = none := by
  induction names generalizing q with
  | nil =>
    cases h
    exact ⟨[], (List.append_nil _).symm, rfl, by simp⟩
  | cons I rest ih =>
    simp only [enqueue] at h
    split at h
    · cases h
    · obtain ⟨⟨n,i⟩, hn, next⟩ := bind_ok.mp h
      obtain ⟨added, addedEq, keysEq, fresh⟩ := ih next
      refine ⟨⟨{ C with name := I }, n⟩ :: added, ?_, ?_, ?_⟩
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using addedEq
      · rw [List.map_cons, List.map_cons, keysEq]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact (nextName_fresh hn).1
        · exact fresh _ hrest

/-- Reuse an existing group before considering any new assignment. -/
def register (E : Env) (fuel : Nat) (C : Container) : StateT Queue (Except Error) Name :=
  fun q =>
    match resolve q.requests C with
    | .ok n => .ok (n,q)
    | .error _ =>
      match E.lookup C.name with
      | some (.inductInfo _ _ _ _ _ _ all ..) => do
        let q' ← enqueue E fuel C all q
        return (← resolve q'.requests C, q')
      | _ => .error .container

theorem register_reuse {q : Queue} {C : Container} {n : Name}
    (h : resolve q.requests C = .ok n) (E : Env) (fuel : Nat) :
    (register E fuel C).run q = .ok (n,q) := by
  simp [register, StateT.run, h]

theorem register_group {E : Env} {fuel : Nat} {C : Container} {q q' : Queue}
    {n : Name} {err : Error} (new : resolve q.requests C = .error err)
    (h : (register E fuel C).run q = .ok (n,q')) :
    ∃ I U T np ni nn all cs recFlag reflFlag unsafeFlag,
      E.lookup C.name = some (.inductInfo I U T np ni nn all cs recFlag reflFlag unsafeFlag) ∧
      enqueue E fuel C all q = .ok q' ∧ resolve q'.requests C = .ok n := by
  simp only [register, StateT.run, new] at h
  split at h
  · next I U T np ni nn all cs recFlag reflFlag unsafeFlag lookup =>
    obtain ⟨q'', he, h⟩ := bind_ok.mp h
    obtain ⟨m, hm, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    exact ⟨I, U, T, np, ni, nn, all, cs, recFlag, reflFlag, unsafeFlag, lookup, he, hm⟩
  · contradiction

end Mettapedia.Languages.Lean.Spec.Nested
