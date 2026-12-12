module

public import Mettapedia.Machines.ReadOnlyQueryExpansion

/-!
# Composition of stateful partial query expansion

An unavailable subquery returns its reached private state without
evaluating the continuation. A successful expansion threads that
state into the continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

open ReadOnlyQueryExpansion (expandState)

variable {Key Reply PrimitiveKey PrimitiveReply State A B C : Type}

theorem bind_associate (program : Program Key Reply A)
    (first : A → Program Key Reply B) (later : B → Program Key Reply C) :
    bind (bind program first) later = bind program (fun answer => bind (first answer) later) := by
  induction program with
  | pure answer => rfl
  | read key next ih =>
    simp only [bind]
    exact congrArg (Program.read key) (funext ih)

theorem expandState_bind (service : State → Key → Program PrimitiveKey PrimitiveReply (Option Reply × State))
    (program : Program Key Reply A) (next : A → Program Key Reply B) (initial : State) :
    expandState service (bind program next) initial =
      bind (expandState service program initial) (fun
        | (none,reached) => .pure (none,reached)
        | (some answer,reached) => expandState service (next answer) reached) := by
  induction program generalizing initial with
  | pure result => rfl
  | read key follow ih =>
    simp only [bind,expandState,bind_associate]
    apply congrArg (bind (service initial key))
    funext answer
    rcases answer with ⟨(_ | value), reached⟩
    · rfl
    · exact ih value reached

theorem expandState_map (service : State → Key → Program PrimitiveKey PrimitiveReply (Option Reply × State))
    (f : A → B) (program : Program Key Reply A) (initial : State) :
    expandState service (map f program) initial =
      map (fun result => (result.1.map f,result.2)) (expandState service program initial) := by
  unfold map
  rw [expandState_bind]
  apply congrArg (bind (expandState service program initial))
  funext answer
  rcases answer with ⟨(_ | result),reached⟩ <;> rfl

#print axioms expandState_bind
#print axioms expandState_map

end Mettapedia.Machines.ReadOnlyQuery
