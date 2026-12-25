module

public import Mettapedia.Machines.AssignableArguments.LastingStores
public import Mettapedia.Machines.AssignableArguments.StoreControls

/-!
# Controls: what may be stored for good

**The rule allows**
* a copy, where the term itself is not settled (`copy_by_rule`);
* a push that shares the old list, as long as no variable stands in the elements
  (`pushes_by_rule`).

**It leaves out**
* an old value in which a variable stands, although `nb_setarg/3` shares it (`shared_unsettled`);
* an argument that `setarg/3` freed, although it is a free variable (`freed_unsettled`).

The answers of both programs are those of SWI-Prolog 10.1.21, so the model is right about them too;
but the theorems that assume the region do not cover them.

**A program outside the region, and the same program inside.** A translator keeps the clause that it
is translating in a global variable. With `nb_linkval/2` it is outside as soon as a part of the
clause was bound under an open alternative (`linked_outside`), and with `b_setval/2` it is inside
(`undone_inside`, `undone_works`).

The rule speaks of states that a program makes. In others even a new variable can have a record
(`copy_unsettled`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

universe u

variable {F : Type u}

/-- What the operation stores for good is a term in which no variable and no location stands. -/
def storesFixed (c : State F) (op : Op F) : Bool :=
  op.stores.all fun x => (c.value x).any Ref.fixed

theorem storesByRule_of_fixed {ops : List (Op F)} (ok : every storesFixed {} ops = true) :
    StoresByRule ops :=
  fun first op rest split x stores =>
    have ok := of_every (P := fun c op => storesFixed c op = true) (fun _ _ => id) ok first op rest
      split
    have ⟨_, value, fixed⟩ : ∃ r, (after {} first).value x = some r ∧ r.fixed = true := by
      simpa [storesFixed, stores, Option.any_eq_true] using ok
    .fixed value fixed

/-! ## A copy -/

/-- `T = f(X,g(Y)), ( X = 1, …`: the term is in register 3. -/
def original : List (Op String) :=
  [.fresh, .fresh, .build true "g" [some 1], .build true "f" [some 0, some 2], .save, const "1",
    .bind 0 4]

/-- `copy_term(T,C)`: look at each part, share the constant, take a new variable for `Y`, and build
from the bottom up. The copy is in register 10. -/
def copier : List (Op String) :=
  [.look 3, .arg 3 0, .look 5, .arg 3 1, .look 6, .arg 6 0, .look 7, .build true "g" [none],
    .build true "f" [some 5, some 9]]

/-- **The copy may be stored, and the term may not.** With the copy the program is in the region
(`settled_by_construction`). The retry frees `X`; the copy goes on to hold `1`. -/
theorem copy_by_rule :
    ¬ Settled (after {} original) 3 ∧ StoresByRule (original ++ copier ++ [.put 0 10]) ∧
    StoresSettled {} (original ++ copier ++ [.put 0 10]) ∧
    outs (after {} (original ++ copier)) [.put 0 10, .retry, .arg 3 0, .look 4, .get 0, .arg 5 0,
      .look 6, .arg 5 1, .arg 7 0, .look 8, .same 1 8] =
        [.ok, .ok, .ok, .free, .ok, .ok, .term "1" 0, .ok, .ok, .free, .no] := by
  have copy : Storable (original ++ copier) 10 := by
    have constant : Storable (original ++ copier.take 8) 5 := .fixed rfl rfl
    have inner : Storable (original ++ copier.take 7 ++ [.build true "g" [none]]) 9 :=
      .build (fun _ mem => by cases List.mem_singleton.1 mem) (by decide) (by decide)
    refine .build (ops := original ++ copier.take 8) (fun y mem => ?_) (by decide) (by decide)
    simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact constant
    · exact inner
  have rule : StoresByRule (original ++ copier ++ [.put 0 10]) :=
    (storesByRule_of_fixed rfl).snoc fun x stores => by
      cases stores
      exact copy
  refine ⟨fun settled => ?_, rule, settled_by_construction rule, rfl⟩
  exact settled _ rfl 0 (.cell (w := 3) (.head _) (.bound (v := 3) rfl .here)) _ (.head _)
    ⟨0, none⟩ (.head _) rfl

/-- **The rule speaks of states that a program makes.** In another state a new variable can have a
record already, and then not even a new variable is settled. -/
theorem copy_unsettled : ∃ c : State String, ¬ Settled (step c .fresh).1 0 :=
  ⟨{heap := ⟨fun _ => none, [⟨0, none⟩]⟩, live := [⟨0, []⟩]}, fun settled =>
    settled (.var 0) rfl 0 .here ⟨0, []⟩ (.head _) ⟨0, none⟩ (.head _) rfl⟩

/-! ## A push -/

/-- `T = box([])` and then twice `( arg(1,T,Old), nb_setarg(1,T,[V|Old]), fail ; true )`. A push is
three operations, however long the list is. -/
def pushes : List (Op String) :=
  [.build false "[]" [], .build true "box" [some 0],
    .save, .arg 1 0, .build false "a" [], .build false "[|]" [some 3, some 2],
    .assign false 1 0 (some 4), .retry,
    .save, .arg 1 0, .build false "b" [], .build false "[|]" [some 3, some 2],
    .assign false 1 0 (some 4), .retry]

/-- **The rule allows the push that shares the old list**, and the program is in the region. The box
then holds `[b,a]`. -/
theorem pushes_by_rule : StoresByRule pushes ∧ StoresSettled {} pushes ∧
    outs (after {} pushes) [.arg 1 0, .look 2, .arg 2 0, .look 3, .arg 2 1, .look 4, .arg 4 0,
      .look 5, .arg 4 1, .look 6] =
        [.ok, .term "[|]" 2, .ok, .term "b" 0, .ok, .term "[|]" 2, .ok, .term "a" 0, .ok,
          .term "[]" 0] :=
  ⟨storesByRule_of_fixed rfl, settled_by_construction (storesByRule_of_fixed rfl), rfl⟩

/-! ## What the rule leaves out -/

/-- `A = f(g(X)), ( X = 1, arg(1,A,Old), H = h(Old), …`: registers 2, 4 and 5. -/
def sharing : List (Op String) :=
  [.fresh, .build true "g" [some 0], .build true "f" [some 1], .save, const "1", .bind 0 3,
    .arg 2 0, .build true "h" [some 4]]

/-- **An old value in which a variable stands need not be settled**, nor a new term that shares it.
After `nb_setarg(1,A,H), fail` the term `A` is `f(h(g(_)))`, not `f(h(g(1)))`. -/
theorem shared_unsettled : ¬ Settled (after {} sharing) 5 ∧
    outs (after {} sharing) [.assign false 2 0 (some 5), .retry, .arg 2 0, .look 3, .arg 3 0,
      .look 4, .arg 4 0, .look 5] =
        [.ok, .ok, .ok, .term "h" 1, .ok, .term "g" 1, .ok, .free] :=
  ⟨fun settled => settled _ rfl 0 (.cell (w := 3) (.head _) (.bound (v := 3) rfl
    (.cell (w := 1) (.head _) (.bound (v := 1) rfl .here)))) _ (.head _) ⟨0, none⟩ (.head _) rfl,
    rfl⟩

/-- `T = f(0), U = u(none), ( setarg(1,T,_), arg(1,T,X), …`: registers 1, 3 and 4. -/
def freed : List (Op String) :=
  [const "0", .build true "f" [some 0], const "none", .build true "u" [some 2], .save,
    .assign true 1 0 none, .arg 1 0]

/-- **An argument that an undone assignment freed need not be settled**, although it is a free
variable: it is a location. After `nb_setarg(1,U,X), fail` the term `U` is `u(0)`. -/
theorem freed_unsettled : (after {} freed).value 4 = some (.var 0) ∧
    (after {} freed).heap.store 0 = none ∧ (after {} freed).location 0 = true ∧
    ¬ Settled (after {} freed) 4 ∧
    outs (after {} freed) [.look 4, .assign false 3 0 (some 4), .retry, .arg 3 0, .look 4] =
      [.free, .ok, .ok, .ok, .term "0" 0] :=
  ⟨rfl, rfl, rfl, fun settled =>
    settled _ rfl 0 .here _ (.head _) ⟨0, some (.located "0" [])⟩ (.head _) rfl, rfl⟩

/-! ## A translator that keeps the clause it is translating -/

/-- Under an open alternative a parser makes `[a|T]` and then binds `T`, as every parser does that
builds a list from the top. The translator makes `clause([a],Slot)` of it, to fill in the slot
later. Registers: 0 `T`, 1 `a`, 2 `[a|T]`, 3 `[]`, 4 `Slot`, 5 the clause. -/
def parsed : List (Op String) :=
  [.save, .fresh, .build false "a" [], .build false "[|]" [some 1, some 0], .build false "[]" [],
    .bind 0 3, .build false "clause" [some 2, none]]

/-- **It keeps the clause with `nb_linkval/2`, and is outside the region**: in the model the retry
frees `T`, which was made after the alternative. `Machine` and SWI-Prolog keep no record of its
binding and leave `T = []` (`stored_list`). -/
theorem linked_outside : ¬ StoresSettled {} (parsed ++ [.put 0 5]) := fun settled =>
  settled parsed (.put 0 5) [] rfl 5 rfl
    (.shared "clause" [.shared "[|]" [.shared "a" [], .var 0], .var 1]) rfl 0
    (.part List.mem_cons_self (.part (.tail _ (.head _)) .here)) ⟨0, []⟩ (.head _) ⟨0, none⟩
    (.head _) rfl

/-- The same translator, with a global variable that has a value before: a box with one argument.
`b_setval/2` assigns the argument, so that a retry undoes it. Now the slot is in register 6 and the
clause in register 7. -/
def undone : List (Op String) :=
  [.build false "absent" [], .build true "box" [some 0], .put 0 1, .save, .fresh,
    .build false "a" [], .build false "[|]" [some 3, some 2], .build false "[]" [], .bind 2 5,
    .build false "clause" [some 4, none], .get 0, .assign true 8 0 (some 7)]

/-- **It keeps the clause with `b_setval/2`, and is inside.** -/
theorem undone_inside : StoresSettled {} undone := storesSettled_of_settles (n := 9) rfl

/-- The clause can be read there, and its slot is the variable itself, which a copy would not give.
After the retry the global variable has the value that it had. -/
theorem undone_works :
    outs (after {} undone) [.get 0, .arg 9 0, .look 10, .arg 10 1, .same 11 6, .bind 11 3,
      .look 6, .retry, .get 0, .arg 2 0, .look 3] =
    [.ok, .ok, .term "clause" 2, .ok, .ok, .ok, .term "a" 0, .ok, .ok, .ok, .term "absent" 0] := rfl

end Mettapedia.Machines.AssignableArguments.Controls
