module

public import Mettapedia.Machines.AssignableArguments.Simulation
public import Mettapedia.Machines.AssignableArguments.StoreControls

/-!
# Controls: which terms need locations

* When the arguments of a term are shared, two terms and one term with two names lead to the same
  state, and no assignment can answer both programs rightly (`names_needed`). A comparison needs
  locations too (`comparison_needs_names`).
* The arguments of the functors that are neither assigned nor compared may be shared
  (`naming_example`), a functor may get locations while the program runs (`named_late`), and what is
  stored for good need not be settled (`named_unsettled`).
* Both naming theorems need their hypotheses (`naming_hypotheses`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

universe u

variable {F : Type u}

/-! ## Locations are needed -/

/-- `mk(A), mk(B)` with the fact `mk(count(0))`. The first term is also kept. -/
def twoCalls (named : Bool) : List (Op String) :=
  [const "0", .build named "count" [some 0], .put 0 1, .build named "count" [some 0]]

/-- `mk(A), B = A`. -/
def oneCall (named : Bool) : List (Op String) :=
  [const "0", .build named "count" [some 0], .put 0 1, .get 0]

/-- `nb_setarg(1,A,5)`, then read `B`. -/
def assignAndRead : List (Op String) :=
  [const "5", .assign false 1 0 (some 3), .arg 2 0, .look 4]

/-- **An assigned term needs locations.** With them the assignment tells two terms from one. When
the arguments are shared, both programs lead to the same state: whatever an assignment through that
state did, it would answer both alike, and one of them wrongly. -/
theorem names_needed :
    outs (after {} (twoCalls true)) assignAndRead = [.ok, .ok, .ok, .term "0" 0] ∧
    outs (after {} (oneCall true)) assignAndRead = [.ok, .ok, .ok, .term "5" 0] ∧
    after {} (twoCalls false) = after {} (oneCall false) ∧
    ¬ ∃ assign : State String → List (Out String),
      assign (after {} (twoCalls false)) = outs (after {} (twoCalls true)) assignAndRead ∧
      assign (after {} (oneCall false)) = outs (after {} (oneCall true)) assignAndRead := by
  have same : after {} (twoCalls false) = after {} (oneCall false) := rfl
  refine ⟨rfl, rfl, same, fun ⟨assign, two, one⟩ => ?_⟩
  rw [same, one] at two
  have two : [Out.ok, .ok, .ok, .term "5" 0] = [Out.ok, .ok, .ok, .term "0" 0] := two
  simp at two

/-- **So does a term that is compared.** `mk(A), mk(B), same_term(A,B)` fails, and `same_term(A,A)`
holds; without locations nothing tells the two calls apart. -/
theorem comparison_needs_names :
    outs (after {} (twoCalls true)) [.same 1 2, .same 1 1] = [.no, .ok] ∧
    outs (after {} (twoCalls false)) [.same 1 2, .same 1 1] = [.unnamed, .unnamed] :=
  ⟨rfl, rfl⟩

/-! ## And no others -/

/-- The operation needs the locations of terms with a functor in `S` only. -/
def needsOnly (S : F → Bool) (c : State F) : Op F → Bool
  | .assign _ x i _ => match c.value x with
    | some (.located f cells) => S f || decide (cells.length ≤ i)
    | _ => true
  | .same x y => match c.value x, c.value y with
    | some (.located f cells), some (.located g cells') =>
      cells.isEmpty || cells'.isEmpty || (S f && S g)
    | _, _ => true
  | _ => true

theorem named_of_needsOnly {S : F → Bool} (c : State F) (op : Op F) (ok : needsOnly S c op = true)
    (f : F) (n : ℕ) (needs : op.Needs c f n) : S f = true := by
  cases op with
  | assign undone x i y =>
    obtain ⟨cells, value, rfl, lt⟩ := needs
    simpa [needsOnly, value, Nat.not_le.2 lt] using ok
  | same x y =>
    obtain ⟨g, cells, g', cells', at_x, at_y, some_cell, some_cell', which⟩ := needs
    have both : S g = true ∧ S g' = true := by
      simpa [needsOnly, at_x, at_y, some_cell, some_cell'] using ok
    rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact both.1
    · exact both.2
  | _ => exact needs.elim

/-- `C = count(0), D = pair(C,C), nb_setarg(1,C,5), arg(1,D,E), arg(1,E,N), write(N)`. -/
def assignInPair (countNamed pairNamed : Bool) : List (Op String) :=
  [const "0", .build countNamed "count" [some 0], .build pairNamed "pair" [some 1, some 1],
    const "5", .assign false 1 0 (some 3), .arg 2 0, .arg 4 0, .look 5]

/-- **It is enough to give locations to the functor that is assigned.** The arguments of `pair`,
which the program only reads, may be shared; those of `count` may not. -/
theorem naming_example :
    outs {} (assignInPair true false) = outs {} (assignInPair true true) ∧
    outs {} ((assignInPair true true).map (Op.name (· == "count"))) =
      outs {} (assignInPair true true) ∧
    outs {} (assignInPair true true) = [.ok, .ok, .ok, .ok, .ok, .ok, .ok, .term "5" 0] ∧
    outs {} (assignInPair false true) = [.ok, .ok, .ok, .ok, .unnamed, .ok, .ok, .term "0" 0] :=
  ⟨names_only_where_needed (assignInPair true false) (followingEnds_of_downward rfl) (by decide),
    functors_that_need_locations (· == "count") (assignInPair true true)
      (followingEnds_of_downward rfl) (fun first op rest f n split =>
        of_every (P := fun c op => ∀ f n, op.Needs c f n → (f == "count") = true)
          named_of_needsOnly rfl first op rest split f n), rfl, rfl⟩

/-- `count(0)` is built and read, and then built again and assigned. The first of the two terms has
locations or not. -/
def namedFrom (start : Bool) : List (Op String) :=
  [const "0", .build start "count" [some 0], .arg 1 0, .look 2, .build true "count" [some 0],
    const "5", .assign false 3 0 (some 4), .arg 3 0, .look 5, .arg 1 0, .look 6]

/-- **A functor may get locations while the program runs**, as soon as the program comes to an
operation that assigns or compares its terms, if no such operation meets an older term. -/
theorem named_late :
    outs {} (namedFrom false) = outs {} (namedFrom true) ∧
    outs {} (namedFrom false) = [.ok, .ok, .ok, .term "0" 0, .ok, .ok, .ok, .ok, .term "5" 0, .ok,
      .term "0" 0] :=
  ⟨names_only_where_needed (namedFrom false) (followingEnds_of_downward rfl) (by decide), rfl⟩

/-- `( T = f(X), X = a, nb_linkval(k,T), fail ; nb_getval(k,T), arg(1,T,Y) )`. The arguments of `f`
have locations or not. -/
def linkedOpen (named : Bool) : List (Op String) :=
  [.save, .fresh, .build named "f" [some 0], const "a", .bind 0 2, .put 0 1, .retry, .get 0,
    .arg 0 0, .look 1]

/-- **What is stored for good need not be settled.** The binding of `X` has a record, and the retry
frees `X` again, with locations and without. -/
theorem named_unsettled :
    ¬ StoresSettled {} (linkedOpen false) ∧
    outs {} (linkedOpen false) = outs {} (linkedOpen true) ∧
    outs {} (linkedOpen false) = List.replicate 9 .ok ++ [.free] :=
  ⟨fun settled => settled ((linkedOpen false).take 5) _ _ rfl 1 rfl _ rfl 0 (.part (.head _) .here)
      _ (.head _) _ (.head _) rfl,
    names_only_where_needed (linkedOpen false) (followingEnds_of_downward rfl) (by decide), rfl⟩

/-! ## What the theorems ask for -/

/-- `B = f(0)`, a cycle of variables in the term `A` as in `cyclic`, and `arg(1,A,Z), Z == X`. -/
def askCyclic : List (Op String) :=
  [const "0", .build false "f" [some 0], .build true "box" [none, none],
    .assign true 4 0 (some 3), .save, .assign true 4 0 none, .assign false 4 1 (some 2), .retry,
    .arg 4 0, .same 2 5]

/-- **Both naming theorems need their hypotheses.** An assignment that meets an argument without a
location tells that it has none. And in a cycle of variables following stops at one that depends on
how many variables there are, so that the location of an argument of `B`, which nobody assigns,
shows. -/
theorem naming_hypotheses :
    (let assigned := [const "0", .build false "count" [some 0], .assign false 1 0 none]
     let all := assigned.map (Op.name fun _ => true)
     FollowingEnds {} assigned ∧ FollowingEnds {} all ∧
      outs {} assigned = [.ok, .ok, .unnamed] ∧ outs {} all = [.ok, .ok, .ok]) ∧
    (let all := askCyclic.map (Op.name fun _ => true)
     ¬ FollowingEnds {} askCyclic ∧ ¬ FollowingEnds {} all ∧ Out.unnamed ∉ outs {} askCyclic ∧
      (∀ first op rest f n, all = first ++ op :: rest → op.Needs (after {} first) f n →
        (f == "box") = true) ∧
      outs {} askCyclic ≠ outs {} all ∧
      outs {} (askCyclic.map (Op.name (· == "box"))) ≠ outs {} all) := by
  have named : Out.unnamed ∉ outs {} askCyclic := by decide
  have needed : ∀ first op rest f n, askCyclic.map (Op.name fun _ => true) = first ++ op :: rest →
      op.Needs (after {} first) f n → (f == "box") = true := fun first op rest f n split =>
    of_every (P := fun c op => ∀ f n, op.Needs c f n → (f == "box") = true) named_of_needsOnly rfl
      first op rest split f n
  have apart : outs {} askCyclic ≠ outs {} (askCyclic.map (Op.name fun _ => true)) := by decide
  have apart' : outs {} (askCyclic.map (Op.name (· == "box"))) ≠
      outs {} (askCyclic.map (Op.name fun _ => true)) := by decide
  exact ⟨⟨followingEnds_of_downward rfl, followingEnds_of_downward rfl, rfl, rfl⟩,
    fun ends => apart (names_only_where_needed _ ends named),
    fun ends => apart' (functors_that_need_locations _ _ ends needed), named, needed, apart, apart'⟩

end Mettapedia.Machines.AssignableArguments.Controls
