module

public import Mettapedia.Languages.MeTTa.PeTTa.ReadbackElision
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingSound
public import Mettapedia.Machines.Cursor.ListCarrierSummary

/-!
# Consumers that observe a root read it through the store

A consumer of a value often looks only at its root, or at its root and the roots of its
elements: `if` asks for a truth value or an error, `case` compares rigid nodes of a pattern
with the key, `car-atom`, `cdr-atom` and `size-atom` take the elements of a list, and
`cons-atom` asks what kind of list its tail is. Each can read what it needs through the store
(`observeRoot`), leaving every element unmaterialized.

## The laws

* **Reading through the store is reading the materialization** (`shapeThrough_eq`). A term's
  shape to any depth, each node being the root the store shows, is the shape of its
  materialization to that depth. The consumers below observe the root, or the root and the
  roots of its elements; the comparison of `case` may look deeper.
* **`if`** (`truth_observeRoot`, `isErrorThrough_eq`). The truth a condition shows is decided
  by its root. The error test also reads the root of the head, and that head must itself be
  read through the store (`Controls.error_test_reads_the_head_through_the_store`).
* **`case`** (`apart_sound`, `apart_through`). When the pattern, read through the store, and
  the key show different rigid nodes at one position, no substitution unifies the
  materialized pattern with the key.
* **`car-atom`, `cdr-atom`, `size-atom`** (`elements_observeRoot`). The elements the root shows,
  each materialized later, are the elements of the materialization.
* **`cons-atom`** (`tailKindThrough_eq`, `consThrough_eq`). The kind of the tail (an unbound
  variable, a partial list, a flat list, or no list) is read from its root and the root of its
  head; the head of the new list is never inspected.
* **`=`**, unification read as a truth value (`unifyTerms_resolve`, `equal_exact_of_summaryZero`). On the search machine's store,
  which is resolved (`resolved_of_idempotent`), unifying the operands is unifying their
  materializations, at every fuel. Where values may hold list cells, the structural question on
  the materialized operands answers the list-aware question on the operands exactly when the
  carrier summary is zero and the store acyclic.

## Controls

* Testing the head of the root without reading it through the store misses an error value
  whose head is a bound variable (`Controls.error_test_reads_the_head_through_the_store`).
* With a list cell reachable through the store, the structural answer to `=` on the
  materialized operands is no where the list-aware answer is yes
  (`Controls.equal_with_reachable_cell_differs`).
* In the cyclic store `$x ↦ $y`, `$y ↦ $x` no chase reaches a root, and the store's equations
  have solutions that disagree (`Controls.swap_never_reaches_a_root`,
  `Controls.swap_solutions_disagree`); `$v ↦ (quote (f $v))` has no solution at all
  (`ReadbackElision.cyclic_store_has_no_solution`).

## Realization

These are the observations of CeTTa's ready-goal consumers: the truth and error tests of
`IF_SELECT`, `petta_case_rigid_pattern_mismatch` of `CASE_SELECT`, the list views of
`LIST_UNARY_READY` and `LIST_SIZE_READY`, the tail test of `petta_semantics_cons_value`, and
`petta_machine_unify_values` of `EQUAL_READY`, each reading `bindings_observe_value_root`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ReadbackObservers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra
open Mettapedia.Languages.MeTTa.PeTTa.ReadbackElision

variable {σ : Subst} (acyclic : Acyclic σ)

/-! ## Reading to a depth -/

/-- What an observer sees of a term down to a depth; below it, nothing. -/
inductive Shape where
  | hidden
  | var (name : Var)
  | symbol (name : String)
  | grounded (value : GroundedValue)
  | expression (elements : List Shape)

/-- A term's shape to depth `n`. -/
def shape : Nat → Atom → Shape
  | 0, _ => .hidden
  | _ + 1, .var name => .var name
  | _ + 1, .symbol name => .symbol name
  | _ + 1, .grounded value => .grounded value
  | n + 1, .expression atoms => .expression (atoms.map (shape n))

/-- A term's shape to depth `n` read through the store: each node is the root the store shows
for the subterm there. -/
noncomputable def shapeThrough (σ : Subst) (acyclic : Acyclic σ) : Nat → Atom → Shape
  | 0, _ => .hidden
  | n + 1, atom =>
    match observeRoot σ acyclic atom with
    | .var name => .var name
    | .symbol name => .symbol name
    | .grounded value => .grounded value
    | .expression atoms => .expression (atoms.map (shapeThrough σ acyclic n))

/-- **Reading through the store is reading the materialization**, to every depth. -/
theorem shapeThrough_eq : ∀ (n : Nat) (atom : Atom),
    shapeThrough σ acyclic n atom = shape n (subst (resolution σ acyclic) atom)
  | 0, _ => rfl
  | n + 1, atom => by
    rcases observeRoot_spec σ acyclic atom with ⟨other, same, _⟩ | rigid
    · rw [(materialize_eq_of_observeRoot_var σ acyclic same).2]
      simp only [shapeThrough, same, shape]
    · rw [← materialize_observeRoot σ acyclic atom]
      cases observed : observeRoot σ acyclic atom with
      | var name => exact absurd observed (rigid name)
      | symbol name => simp only [shapeThrough, observed]; rfl
      | grounded value => simp only [shapeThrough, observed]; rfl
      | expression atoms =>
        simp only [shapeThrough, observed, subst_expression, shape, List.map_map]
        congr 1
        exact List.map_congr_left fun element _ => shapeThrough_eq n element

/-! ## `if`: truth and error -/

/-- The truth a value shows: `truthOf` decides a symbol, any other value is undecided. -/
def truth (truthOf : String → Option Bool) : Atom → Option Bool
  | .symbol name => truthOf name
  | _ => none

theorem truth_eq_ofRoot (truthOf : String → Option Bool) (atom : Atom) :
    truth truthOf atom = (match root atom with
      | .symbol name => truthOf name
      | _ => none) := by
  cases atom <;> rfl

/-- **`if` decides on the root.** -/
theorem truth_observeRoot (truthOf : String → Option Bool) (atom : Atom) :
    truth truthOf (observeRoot σ acyclic atom) = truth truthOf (subst (resolution σ acyclic) atom) := by
  rw [truth_eq_ofRoot, truth_eq_ofRoot, root_materialize]

/-- An error value: an expression headed by the symbol `Error`. -/
def isError : Atom → Bool
  | .expression (head :: _) => decide (root head = .symbol "Error")
  | _ => false

/-- The error test read through the store: the root, then the root of its head. -/
noncomputable def isErrorThrough (σ : Subst) (acyclic : Acyclic σ) (atom : Atom) : Bool :=
  match observeRoot σ acyclic atom with
  | .expression (head :: _) => decide (root (observeRoot σ acyclic head) = .symbol "Error")
  | _ => false

/-- **The head of the root, read through the store, has the root of the materialization's
head.** -/
theorem headRoot_materialize (atom : Atom) :
    (headOf (observeRoot σ acyclic atom)).map (fun head => root (observeRoot σ acyclic head)) =
      (headOf (subst (resolution σ acyclic) atom)).map root := by
  rcases observeRoot_spec σ acyclic atom with ⟨other, same, _⟩ | rigid
  · rw [(materialize_eq_of_observeRoot_var σ acyclic same).2, same]
    rfl
  · rw [← materialize_observeRoot σ acyclic atom, headOf_subst_of_rigid _ rigid, Option.map_map]
    congr 1
    funext head
    exact (root_materialize σ acyclic head).symm

/-- **The error test reads two roots.** -/
theorem isErrorThrough_eq (atom : Atom) :
    isErrorThrough σ acyclic atom = isError (subst (resolution σ acyclic) atom) := by
  have heads := headRoot_materialize acyclic atom
  rcases observeRoot_spec σ acyclic atom with ⟨other, same, _⟩ | rigid
  · rw [(materialize_eq_of_observeRoot_var σ acyclic same).2]
    simp only [isErrorThrough, same, isError]
  · rw [← materialize_observeRoot σ acyclic atom] at heads ⊢
    unfold isErrorThrough
    cases observed : observeRoot σ acyclic atom with
    | var name => exact absurd observed (rigid name)
    | symbol name => rfl
    | grounded value => rfl
    | expression atoms =>
      cases atoms with
      | nil => rfl
      | cons head rest =>
        rw [observed] at heads
        simp only [headOf, Option.map_some, subst_expression, List.map_cons,
          Option.some.injEq] at heads
        simp only [subst_expression, List.map_cons, isError, heads]

/-! ## `case`: rigid nodes that differ -/

/-- The node a shape shows at its root, when it is rigid. -/
def Shape.node : Shape → Option Root
  | .hidden => none
  | .var _ => none
  | .symbol name => some (.symbol name)
  | .grounded value => some (.grounded value)
  | .expression elements => some (.expression elements.length)

/-- Two shapes that show different rigid nodes at one position. -/
inductive Apart : Shape → Shape → Prop
  | node {left right : Shape} {first second : Root} :
      left.node = some first → right.node = some second → first ≠ second → Apart left right
  | element {lefts rights : List Shape} {left right : Shape} :
      (left, right) ∈ lefts.zip rights → Apart left right →
        Apart (.expression lefts) (.expression rights)

theorem rigid_root_of_node : ∀ {n : Nat} {atom : Atom} {node : Root},
    (shape n atom).node = some node → Rigid atom ∧ root atom = node
  | 0, _, _, found => by cases found
  | _ + 1, .var _, _, found => by cases found
  | _ + 1, .symbol name, _, found => by
      cases found
      exact ⟨rigid_symbol name, rfl⟩
  | _ + 1, .grounded value, _, found => by
      cases found
      exact ⟨rigid_grounded value, rfl⟩
  | _ + 1, .expression atoms, _, found => by
      simp only [shape, Shape.node, List.length_map, Option.some.injEq] at found
      exact ⟨rigid_expression atoms, by rw [← found]; rfl⟩

theorem shape_eq_expression : ∀ {n : Nat} {atom : Atom} {elements : List Shape},
    shape n atom = .expression elements →
      ∃ m atoms, n = m + 1 ∧ atom = .expression atoms ∧ elements = atoms.map (shape m)
  | 0, _, _, same => by cases same
  | _ + 1, .var _, _, same => by cases same
  | _ + 1, .symbol _, _, same => by cases same
  | _ + 1, .grounded _, _, same => by cases same
  | m + 1, .expression atoms, _, same => by
      simp only [shape, Shape.expression.injEq] at same
      exact ⟨m, atoms, rfl, rfl, same.symm⟩

theorem map_eq_of_mem_zip {α β : Type} (f : α → β) :
    ∀ {lefts rights : List α} {left right : α}, (left, right) ∈ lefts.zip rights →
      lefts.map f = rights.map f → f left = f right
  | [], _, _, _, member, _ => by cases member
  | _ :: _, [], _, _, member, _ => by cases member
  | first :: lefts, second :: rights, left, right, member, same => by
      simp only [List.map_cons, List.cons.injEq] at same
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl⟩ | member
      · exact same.1
      · exact map_eq_of_mem_zip f member same.2

/-- **Rigid nodes that differ have no unifier.** -/
theorem apart_sound {left right : Shape} (apart : Apart left right) :
    ∀ (n : Nat) (first second : Atom), left = shape n first → right = shape n second →
      ∀ θ : Subst, subst θ first ≠ subst θ second := by
  induction apart with
  | node leftNode rightNode differ =>
    intro n first second isLeft isRight θ same
    subst isLeft isRight
    obtain ⟨rigidFirst, rootFirst⟩ := rigid_root_of_node leftNode
    obtain ⟨rigidSecond, rootSecond⟩ := rigid_root_of_node rightNode
    apply differ
    rw [← rootFirst, ← rootSecond, ← root_subst_of_rigid θ rigidFirst,
      ← root_subst_of_rigid θ rigidSecond, same]
  | element member _ ih =>
    intro n first second isLeft isRight θ same
    obtain ⟨m, firsts, rfl, rfl, rfl⟩ := shape_eq_expression isLeft.symm
    obtain ⟨m', seconds, same', rfl, rfl⟩ := shape_eq_expression isRight.symm
    cases same'
    rw [List.zip_map, List.mem_map] at member
    obtain ⟨⟨x, y⟩, inZip, pair⟩ := member
    simp only [Prod.map, Prod.mk.injEq] at pair
    rw [subst_expression, subst_expression, Atom.expression.injEq] at same
    exact ih m x y pair.1.symm pair.2.symm θ (map_eq_of_mem_zip (subst θ) inZip same)

/-- **`case` mismatch through the store.** When the pattern read through the store and the key
show different rigid nodes at one position, the materialized pattern and the key have no
unifier. -/
theorem apart_through (n : Nat) (pattern key : Atom)
    (apart : Apart (shapeThrough σ acyclic n pattern) (shape n key)) (θ : Subst) :
    subst θ (subst (resolution σ acyclic) pattern) ≠ subst θ key :=
  apart_sound apart n _ _ (shapeThrough_eq acyclic n pattern) rfl θ

/-! ## `car-atom`, `cdr-atom`, `size-atom` -/

/-- The elements of an expression. -/
def elements : Atom → Option (List Atom)
  | .expression atoms => some atoms
  | _ => none

/-- **The list consumers read the root.** The elements the root shows, each materialized, are
the elements of the materialization. -/
theorem elements_observeRoot (atom : Atom) :
    (elements (observeRoot σ acyclic atom)).map (List.map (subst (resolution σ acyclic))) =
      elements (subst (resolution σ acyclic) atom) := by
  rcases observeRoot_spec σ acyclic atom with ⟨other, same, _⟩ | rigid
  · rw [(materialize_eq_of_observeRoot_var σ acyclic same).2, same]
    rfl
  · rw [← materialize_observeRoot σ acyclic atom]
    cases observed : observeRoot σ acyclic atom with
    | var name => exact absurd observed (rigid name)
    | symbol name => rfl
    | grounded value => rfl
    | expression atoms => simp [elements, subst_expression]

/-- `car-atom`: the first element the root shows, materialized, is the materialization's
first element. -/
theorem car_observeRoot (atom : Atom) :
    ((elements (observeRoot σ acyclic atom)).bind List.head?).map (subst (resolution σ acyclic)) =
      (elements (subst (resolution σ acyclic) atom)).bind List.head? := by
  rw [← elements_observeRoot acyclic atom]
  cases elements (observeRoot σ acyclic atom) with
  | none => rfl
  | some atoms => cases atoms <;> rfl

/-- `cdr-atom`: the remaining elements the root shows, materialized, are the materialization's
remaining elements. -/
theorem cdr_observeRoot (atom : Atom) :
    ((elements (observeRoot σ acyclic atom)).map List.tail).map
        (List.map (subst (resolution σ acyclic))) =
      (elements (subst (resolution σ acyclic) atom)).map List.tail := by
  rw [← elements_observeRoot acyclic atom]
  cases elements (observeRoot σ acyclic atom) with
  | none => rfl
  | some atoms => simp [List.map_tail]

/-- `size-atom`: the root shows the materialization's length. -/
theorem size_observeRoot (atom : Atom) :
    (elements (observeRoot σ acyclic atom)).map List.length =
      (elements (subst (resolution σ acyclic) atom)).map List.length := by
  rw [← elements_observeRoot acyclic atom]
  cases elements (observeRoot σ acyclic atom) <;> simp

/-! ## `cons-atom` -/

/-- What a tail is to `cons-atom`. -/
inductive TailKind where
  /-- An unbound variable: the result is an open cell. -/
  | unbound
  /-- An open cell: the result is a cell onto it. -/
  | cell
  /-- A flat list: the head is prepended. -/
  | flat
  /-- No list. -/
  | notList
  deriving DecidableEq

/-- The kind of a tail, from its root and the root of its head: an expression headed by the
cell tag is an open cell, one headed by a carrier tag is no list. -/
def kindOf (cellTag : GroundedValue) (carrier : GroundedValue → Bool) :
    Root → Option Root → TailKind
  | .var _, _ => .unbound
  | .expression _, some (.grounded value) =>
      if value = cellTag then .cell else if carrier value then .notList else .flat
  | .expression _, _ => .flat
  | _, _ => .notList

/-- The kind of a materialized tail. -/
def tailKind (cellTag : GroundedValue) (carrier : GroundedValue → Bool) (tail : Atom) :
    TailKind :=
  kindOf cellTag carrier (root tail) ((headOf tail).map root)

/-- The kind of a tail read through the store: its root, then the root of its head. -/
noncomputable def tailKindThrough (σ : Subst) (acyclic : Acyclic σ) (cellTag : GroundedValue)
    (carrier : GroundedValue → Bool) (tail : Atom) : TailKind :=
  kindOf cellTag carrier (root (observeRoot σ acyclic tail))
    ((headOf (observeRoot σ acyclic tail)).map fun head => root (observeRoot σ acyclic head))

/-- **The tail's kind is read through the store.** -/
theorem tailKindThrough_eq (cellTag : GroundedValue) (carrier : GroundedValue → Bool)
    (tail : Atom) :
    tailKindThrough σ acyclic cellTag carrier tail =
      tailKind cellTag carrier (subst (resolution σ acyclic) tail) := by
  rw [tailKindThrough, tailKind, root_materialize, headRoot_materialize]

/-- `cons-atom` of a head onto a tail of a known kind. The head is placed, never inspected. -/
def consWith (cellTag : GroundedValue) : TailKind → Atom → Atom → Option Atom
  | .unbound, head, tail => some (.expression [.grounded cellTag, head, tail])
  | .cell, head, tail => some (.expression [.grounded cellTag, head, tail])
  | .flat, head, .expression atoms => some (.expression (head :: atoms))
  | _, _, _ => none

/-- `cons-atom` on materialized operands. -/
def consOnto (cellTag : GroundedValue) (carrier : GroundedValue → Bool) (head tail : Atom) :
    Option Atom :=
  consWith cellTag (tailKind cellTag carrier tail) head tail

/-- `cons-atom` through the store: the tail's kind read through it, the tail's root kept as
the store shows it, and the head as it stands. -/
noncomputable def consThrough (σ : Subst) (acyclic : Acyclic σ) (cellTag : GroundedValue)
    (carrier : GroundedValue → Bool) (head tail : Atom) : Option Atom :=
  consWith cellTag (tailKindThrough σ acyclic cellTag carrier tail) head
    (observeRoot σ acyclic tail)

theorem consWith_subst (θ : Subst) (cellTag : GroundedValue) (kind : TailKind) (head : Atom)
    {tail : Atom} (kept : Rigid tail ∨ subst θ tail = tail) :
    (consWith cellTag kind head tail).map (subst θ) =
      consWith cellTag kind (subst θ head) (subst θ tail) := by
  cases kind with
  | unbound =>
    simp only [consWith, Option.map_some, subst_expression, List.map_cons, List.map_nil]
    rfl
  | cell =>
    simp only [consWith, Option.map_some, subst_expression, List.map_cons, List.map_nil]
    rfl
  | notList => rfl
  | flat =>
    rcases kept with rigid | same
    · cases tail with
      | var name => exact absurd rfl (rigid name)
      | symbol name => rfl
      | grounded value => rfl
      | expression atoms => simp [consWith, subst_expression]
    · cases tail with
      | expression atoms => simp [consWith, subst_expression]
      | var name => rw [same]; rfl
      | symbol name => rfl
      | grounded value => rfl

/-- **`cons-atom` through the store.** The result built from the tail's root and the head as
they stand, materialized, is `cons-atom` of the materialized operands. -/
theorem consThrough_eq (cellTag : GroundedValue) (carrier : GroundedValue → Bool)
    (head tail : Atom) :
    (consThrough σ acyclic cellTag carrier head tail).map (subst (resolution σ acyclic)) =
      consOnto cellTag carrier (subst (resolution σ acyclic) head)
        (subst (resolution σ acyclic) tail) := by
  rw [consThrough, consOnto, tailKindThrough_eq, ← materialize_observeRoot σ acyclic tail]
  rw [materialize_observeRoot σ acyclic tail]
  have kept : Rigid (observeRoot σ acyclic tail) ∨
      subst (resolution σ acyclic) (observeRoot σ acyclic tail) = observeRoot σ acyclic tail := by
    rcases observeRoot_spec σ acyclic tail with ⟨other, same, unbound⟩ | rigid
    · right
      rw [same, subst_resolution_of_unbound σ acyclic unbound]
    · exact .inl rigid
  rw [consWith_subst _ cellTag _ head kept, materialize_observeRoot σ acyclic tail]

/-! ## `=` -/

/-- The search machine keeps its store resolved: no bound variable occurs in a bound value
(`Unifying.Idempotent`), so `Unifying.resolve_idem` is `subst_subst_self_iff` for it. -/
theorem resolved_of_idempotent {bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst}
    (valid : Unifying.Idempotent bindings) : Resolved bindings.lookup := by
  intro name value bound
  rw [← Mettapedia.Languages.ProcessCalculi.MORK.applySubst_eq_subst]
  exact Unifying.resolve_of_unbound value (valid name value bound)

/-- **`=` needs no readback on the search machine's store.** Unifying the materialized
operands is unifying the operands as they stand, at every fuel. -/
theorem unifyTerms_resolve (fuel : Nat) {bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst}
    (valid : Unifying.Idempotent bindings) (left right : Atom) :
    Unifying.unifyTerms fuel bindings (Unifying.resolve bindings left)
        (Unifying.resolve bindings right) =
      Unifying.unifyTerms fuel bindings left right := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [Unifying.unifyTerms, Unifying.resolve_idem valid]

open Mettapedia.Machines.Cursor in
/-- **`=` through a store without list cells.** In an acyclic store whose carrier summary is
zero, neither operand's flag being set, the structural question on the materialized operands
answers the list-aware question on the operands themselves, read through the store's reading
`ρ`. -/
theorem equal_exact_of_summaryZero {V : Type} [ListCarrierSummary.CarrierFlag V]
    {E : ListCarrierSummary.Store V} {coord : Nat → Option (Nat × Nat)}
    (hInv : ListCarrierSummary.CarrierInv E) (hZero : ListCarrierSummary.SummaryZero E)
    (hAcyc : ListCarrierSummary.Acyclic (E.view coord)) {left right : V}
    (hL : ListCarrierSummary.CarrierFlag.mayCarry left = false)
    (hR : ListCarrierSummary.CarrierFlag.mayCarry right = false) :
    ∃ ρ : Nat → ListCells.PT,
      ListCells.Represents (ListCarrierSummary.resolve (E.view coord) hAcyc) ρ ∧
      ((∃ σ : Nat → ListCells.Tm,
          ((ListCarrierSummary.CarrierFlag.term left).subst
              (ListCarrierSummary.resolve (E.view coord) hAcyc)).subst σ =
            ((ListCarrierSummary.CarrierFlag.term right).subst
              (ListCarrierSummary.resolve (E.view coord) hAcyc)).subst σ) ↔
        ∃ θ : Nat → ListCells.PT, ListCells.Unifies (fun w => (ρ w).subst θ)
          (ListCarrierSummary.CarrierFlag.term left)
          (ListCarrierSummary.CarrierFlag.term right)) := by
  obtain ⟨ρ, represents, through⟩ :=
    ListCarrierSummary.unify_through_store hInv hZero hAcyc left right
  exact ⟨ρ, represents,
    (ListCarrierSummary.structural_unify_exact_of_summaryZero hInv hZero hAcyc hL hR).2.trans
      (exists_congr through)⟩

namespace Controls

/-! ### `if` -/

/-- The store `$c ↦ ($h boom)`, `$h ↦ Error`. -/
def errorStore : Subst := fun name =>
  if name = "c" then some (.expression [.var "h", .symbol "boom"])
  else if name = "h" then some (.symbol "Error")
  else none

theorem errorStore_acyclic : Acyclic errorStore :=
  acyclic_of_rank (fun name => if name = "c" then 1 else 0)
    fun name value later bound occurs => by
      unfold errorStore at bound
      split_ifs at bound with isC isH
      · cases bound
        subst isC
        simp [vars, vars.varsList] at occurs
        subst occurs
        decide
      · cases bound
        simp [vars] at occurs

/-- **The error test must read the head through the store.** The root `$c` shows is
`($h boom)`; testing its head as it stands finds no error, while `$c` materializes as the error
value `(Error boom)`, which reading the head through the store finds. -/
theorem error_test_reads_the_head_through_the_store :
    isError (observeRoot errorStore errorStore_acyclic (.var "c")) = false ∧
      isError (subst (resolution errorStore errorStore_acyclic) (.var "c")) = true ∧
      isErrorThrough errorStore errorStore_acyclic (.var "c") = true := by
  have boundC : errorStore "c" = some (.expression [.var "h", .symbol "boom"]) := by decide
  have boundH : errorStore "h" = some (.symbol "Error") := by decide
  have rootC : observeRoot errorStore errorStore_acyclic (.var "c") =
      .expression [.var "h", .symbol "boom"] :=
    chase_of_rigid errorStore_acyclic boundC (rigid_expression _)
  have materialized : subst (resolution errorStore errorStore_acyclic) (.var "c") =
      .expression [.symbol "Error", .symbol "boom"] := by
    rw [subst_resolution_of_bound errorStore errorStore_acyclic boundC, subst_expression]
    simp only [List.map_cons, List.map_nil]
    rw [subst_resolution_of_bound errorStore errorStore_acyclic boundH]
    rfl
  refine ⟨by rw [rootC]; rfl, by rw [materialized]; rfl, ?_⟩
  rw [isErrorThrough_eq, materialized]
  rfl

/-! ### `=` -/

open Mettapedia.Machines.Cursor in
/-- **`=` with a reachable list cell.** In the store `$0 ↦ [1 | $1]`, whose carrier summary
is not zero, `(f $0)` materializes as `(f [1 | $1])`. Structurally it never meets `(f (1 2))`,
while the list-aware unification of the two succeeds. -/
theorem equal_with_reachable_cell_differs :
    ¬ ListCarrierSummary.SummaryZero ListCarrierSummary.Controls.n1 ∧
      (¬ ∃ σ : Nat → ListCells.Tm,
        (ListCarrierSummary.Controls.wrap0.subst
            (ListCarrierSummary.resolve (ListCarrierSummary.Controls.n1.view
              ListCarrierSummary.Controls.noFrames) ListCarrierSummary.Controls.n1_acyclic)).subst σ =
          ListCarrierSummary.Controls.wrapList.subst σ) ∧
      ∃ θ : Nat → ListCells.PT, ListCells.Unifies θ
        (ListCarrierSummary.Controls.wrap0.subst
          (ListCarrierSummary.resolve (ListCarrierSummary.Controls.n1.view
            ListCarrierSummary.Controls.noFrames) ListCarrierSummary.Controls.n1_acyclic))
        ListCarrierSummary.Controls.wrapList := by
  obtain ⟨_, _, notZero, _, _, resolves, structural, reference⟩ :=
    ListCarrierSummary.Controls.n1_control
  rw [resolves]
  exact ⟨notZero, fun ⟨σ, same⟩ => structural σ same, reference⟩

/-! ### A cyclic store -/

/-- Following bound variables for `fuel` steps. -/
def derefFor (σ : Subst) : Nat → Var → Atom
  | 0, name => .var name
  | fuel + 1, name =>
    match σ name with
    | some (.var next) => derefFor σ fuel next
    | some value => value
    | none => .var name

/-- The store `$x ↦ $y`, `$y ↦ $x`. -/
def swap : Subst := fun name =>
  if name = "x" then some (.var "y") else if name = "y" then some (.var "x") else none

theorem swap_not_acyclic : ¬ Acyclic swap := by
  intro acyclic
  have xy : Dep swap "x" "y" := ⟨.var "x", by decide, by simp [vars]⟩
  have yx : Dep swap "y" "x" := ⟨.var "y", by decide, by simp [vars]⟩
  exact acyclic.not_transGen_self "x" (.tail (.single xy) yx)

/-- **No chase reaches a root** in `swap`: following bound variables from `$x` for any number
of steps stops at a bound variable. -/
theorem swap_never_reaches_a_root (fuel : Nat) :
    ∃ name, derefFor swap fuel "x" = .var name ∧ swap name ≠ none := by
  have both : ∀ fuel name, (name = "x" ∨ name = "y") →
      ∃ other, derefFor swap fuel name = .var other ∧ (other = "x" ∨ other = "y") := by
    intro fuel
    induction fuel with
    | zero => exact fun name member => ⟨name, rfl, member⟩
    | succ fuel ih =>
      intro name member
      rcases member with rfl | rfl
      · exact ih "y" (.inr rfl)
      · exact ih "x" (.inl rfl)
  obtain ⟨other, same, member⟩ := both fuel "x" (.inl rfl)
  refine ⟨other, same, ?_⟩
  rcases member with rfl | rfl <;> decide

/-- **The equations of `swap` have solutions that disagree**: one reads `$x` as `a`, the other
as `b`, so `swap` determines no materialization. -/
theorem swap_solutions_disagree :
    ∃ first second : Subst,
      (∀ name value, swap name = some value → subst first (.var name) = subst first value) ∧
      (∀ name value, swap name = some value → subst second (.var name) = subst second value) ∧
      subst first (.var "x") ≠ subst second (.var "x") := by
  refine ⟨fun _ => some (.symbol "a"), fun _ => some (.symbol "b"), ?_, ?_, by decide⟩
  · intro name value bound
    unfold swap at bound
    split_ifs at bound <;> cases bound <;> rfl
  · intro name value bound
    unfold swap at bound
    split_ifs at bound <;> cases bound <;> rfl

/-! ### Positive examples -/

/-- The list tag of the examples. -/
def cellTag : GroundedValue := .custom "tag" "cell"

/-- In `$x ↦ (f $y)`, `$y ↦ $z`: `size-atom` of `$x` reads two elements from the root, and
`cons-atom` of `h` onto `$y` reads the unbound `$z` and builds the open cell `[h | $z]`. -/
theorem chain_consumers :
    (elements (observeRoot ReadbackElision.Controls.chain
        ReadbackElision.Controls.chain_acyclic (.var "x"))).map List.length = some 2 ∧
      consThrough ReadbackElision.Controls.chain ReadbackElision.Controls.chain_acyclic
          cellTag (fun _ => false) (.symbol "h") (.var "y") =
        some (.expression [.grounded cellTag, .symbol "h", .var "z"]) := by
  have unboundZ : ReadbackElision.Controls.chain "z" = none := by decide
  have boundY : ReadbackElision.Controls.chain "y" = some (.var "z") := by decide
  have boundX : ReadbackElision.Controls.chain "x" =
      some (ReadbackElision.Controls.call "f" [.var "y"]) := by decide
  have rootX : observeRoot ReadbackElision.Controls.chain ReadbackElision.Controls.chain_acyclic
      (.var "x") = ReadbackElision.Controls.call "f" [.var "y"] :=
    chase_of_rigid _ boundX (rigid_expression _)
  have rootY : observeRoot ReadbackElision.Controls.chain ReadbackElision.Controls.chain_acyclic
      (.var "y") = .var "z" := by
    show chase _ _ "y" = _
    rw [chase_of_var _ boundY, chase_of_none _ unboundZ]
  refine ⟨by rw [rootX]; rfl, ?_⟩
  simp only [consThrough, tailKindThrough, rootY]
  rfl

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.ReadbackObservers
