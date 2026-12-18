module

public import Mettapedia.Languages.MeTTa.PeTTa.ReadbackObservers
public import Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame

/-!
# Dispatching activation forms by reading through the frame

A firing of an equation can keep its body as stored and read it through the firing's frame
(`ActivationReadsThroughFrame`). The canonical path materializes a form of that body before
dispatching it: `case`, `=`, `cons-atom`, `car-atom`, `cdr-atom` and `size-atom` get every
operand, and every arm of a `case`, renamed for the firing and substituted. The activation path
dispatches the form as stored and reads only what the operation observes, through the frame.

## The laws

* **Operands** (`readThrough_form`, `activation_consumers`, `case_apart_activation`). The
  operands of a materialized form are the operands read through the frame. An operand in its
  activation is the stored operand renamed for the firing; the roots a consumer reads from it
  through the store are those of the canonical path's materialized operand, for the truth and
  error tests of `if`, the rigid comparison of `case`, the elements of `car-atom`, `cdr-atom` and
  `size-atom`, and the tail of `cons-atom`. Decomposing the root keeps the activation: its
  elements are the stored elements in the same activation (`elements_rename`).
* **`=`**, unification read as a truth value (`equal_activation`). On the search machine's store, unifying the operands read
  through the frame is unifying the renamed operands as they stand, at every fuel.
* **`case`** (`selectActivated_eq`, `selectActivated_patterns`, `case_activation`). Selecting
  among the stored arms, each pattern matched in the firing's activation, chooses the arm the
  canonical path chooses with every arm renamed. The choice depends on the patterns only; the
  selected body is the one entered, and it reads, under every later binding, as its renamed copy.
  The untaken arms' bodies are never read.
* **Arm patterns** (`arm_unifiers_through_frame`, `vars_readThrough`). An arm pattern read
  through the frame shows each activation-local variable as its value and each unbound variable
  as the firing's own slot. A substitution unifies the read pattern with a resolved key exactly
  when, after the solution, it unifies the renamed pattern with the key; the slots it binds are
  the firing's own, which no other firing reads (`ActivationReadsThroughFrame.locals_disjoint`).
* **Rooting** (`PendingGoal.Live`, `PendingGoal.read_of_live`, `PendingGoal.LiveIn`,
  `PendingGoal.materialize_of_liveIn`). A goal pushed with its frame's slot array reads its
  subterm as the canonical path does while the frame stays live: every slot holds what the
  current solution, or the current store, holds there. This is the obligation compaction must
  meet for every pending goal that carries an activation. Reading at the pop instead of
  materializing at the push is then exact (`PendingGoal.deferred_read`).

## Controls

* A case arm `(pair $k $a)` with `$k` local and `$a` a fresh binder: read through the frame, the
  match binds the firing's own `$a` and the arm body `(g $a)` reads `(g 7)`; with the binder
  renamed apart from the frame the match also succeeds but the body reads its slot unbound
  (`Controls.mixed_arm_pattern`).
* A detached frame, cleared or recycled by another firing, is not live and reads differently
  (`Controls.detached_frame_reads_differently`).
* The list view of an arm pattern belongs to the written pattern: a pattern variable bound to
  `(cons $a $b)` is matched as a variable, its value as a list view
  (`Controls.pattern_list_view_is_written`).
* An element of an operand's root, read without its activation, misses the firing's binding
  (`Controls.element_without_its_frame`; `ActivationReadsThroughFrame.Controls.raw_reading_is_shared`
  is the same failure for a whole body).

## Realization

CeTTa's `petta_machine_dispatch_activation_solve` handles `if`, `let` and `let*` in activation
form and materializes the other forms at `canonical_activation_word` with
`bindings_apply_epoch_view`. A goal that defers activation fields keeps `activation_template`,
`activation_epoch` and `activation_first_entry`, which `petta_binding_roots_add_goal` roots for
compaction; `PendingGoal.Live` is what that rooting must guarantee.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ActivationDispatch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra
open Mettapedia.Languages.MeTTa.PeTTa.ReadbackElision
  (Acyclic resolution observeRoot Rigid rigid_expression subst_expression Extends
    materialize_forward materialize_subst_store)
open Mettapedia.Languages.MeTTa.PeTTa.ReadbackObservers
  (truth isError isErrorThrough elements Shape shape shapeThrough Apart consThrough consOnto
    truth_observeRoot isErrorThrough_eq elements_observeRoot consThrough_eq apart_through
    unifyTerms_resolve)
open Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame
  (frame frameOf readThrough readThrough_eq_rename readSlots readSlots_eq_readThrough
    resolve_rename_eq_frame)
open Mettapedia.Languages.MeTTa.PeTTa.LibTransformStep (tag rename withLocal)

/-! ## Operands in activation form -/

theorem renameList_eq_map (n : Nat) : ∀ atoms : List Atom,
    rename.renameList n atoms = atoms.map (rename n)
  | [] => rfl
  | first :: rest => by rw [rename.renameList, renameList_eq_map n rest, List.map_cons]

/-- **An activation form's operands are read through the frame**: materializing
`(head a₁ … aₖ)` for firing `n` gives the operands read through the firing's frame. -/
theorem readThrough_form (ρ : Subst) (n : Nat) (head : String) (operands : List Atom) :
    readThrough ρ n (.expression (.symbol head :: operands)) =
      .expression (.symbol head :: operands.map (readThrough ρ n)) := by
  simp only [readThrough, subst_expression, List.map_cons]
  rfl

/-- Decomposing an operand's root in activation form keeps the activation: the elements are
the stored elements, renamed for the same firing. -/
theorem elements_rename (n : Nat) (atoms : List Atom) :
    elements (rename n (.expression atoms)) = some (atoms.map (rename n)) := by
  simp only [rename, renameList_eq_map]
  rfl

variable {σ : Subst} (acyclic : Acyclic σ)

/-- **Activation-form consumers read roots through the frame.** For an operand `a` of firing
`n`'s stored body, reading its roots through the store in its activation (`rename n a`) agrees
with the canonical path, which reads the operand through the frame under the store's
resolution: the truth and error tests of `if`, the elements of `car-atom`, `cdr-atom` and
`size-atom`, and `cons-atom` onto it, whose head is placed in its activation as it stands. -/
theorem activation_consumers (n : Nat) (truthOf : String → Option Bool)
    (cellTag : Mettapedia.Languages.MeTTa.OSLFCore.GroundedValue)
    (carrier : Mettapedia.Languages.MeTTa.OSLFCore.GroundedValue → Bool) (head operand : Atom) :
    truth truthOf (observeRoot σ acyclic (rename n operand)) =
        truth truthOf (readThrough (resolution σ acyclic) n operand) ∧
      isErrorThrough σ acyclic (rename n operand) =
        isError (readThrough (resolution σ acyclic) n operand) ∧
      (elements (observeRoot σ acyclic (rename n operand))).map
          (List.map (subst (resolution σ acyclic))) =
        elements (readThrough (resolution σ acyclic) n operand) ∧
      (consThrough σ acyclic cellTag carrier (rename n head) (rename n operand)).map
          (subst (resolution σ acyclic)) =
        consOnto cellTag carrier (readThrough (resolution σ acyclic) n head)
          (readThrough (resolution σ acyclic) n operand) := by
  simp only [readThrough_eq_rename]
  exact ⟨truth_observeRoot acyclic truthOf _, isErrorThrough_eq acyclic _,
    elements_observeRoot acyclic _, consThrough_eq acyclic cellTag carrier _ _⟩

/-- **`case` mismatch in activation form.** When an arm pattern read through the store in its
activation and the key show different rigid nodes at one position, the canonical path's
materialized pattern has no unifier with the key. -/
theorem case_apart_activation (n depth : Nat) (pattern key : Atom)
    (apart : Apart (shapeThrough σ acyclic depth (rename n pattern)) (shape depth key))
    (θ : Subst) :
    subst θ (readThrough (resolution σ acyclic) n pattern) ≠ subst θ key := by
  rw [readThrough_eq_rename]
  exact apart_through acyclic depth _ key apart θ

/-! ## `=` on the search machine -/

/-- **`=` in activation form.** On the search machine's store, unifying the operands read
through firing `n`'s frame is unifying the renamed operands as they stand, at every fuel. -/
theorem equal_activation (fuel : Nat) {bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst}
    (valid : Unifying.Idempotent bindings) (n : Nat) (left right : Atom) :
    Unifying.unifyTerms fuel bindings
        (subst (frameOf bindings.lookup (Unifying.freshName n)) left)
        (subst (frameOf bindings.lookup (Unifying.freshName n)) right) =
      Unifying.unifyTerms fuel bindings (Unifying.rename n left) (Unifying.rename n right) := by
  rw [← resolve_rename_eq_frame, ← resolve_rename_eq_frame]
  exact unifyTerms_resolve fuel valid _ _

/-! ## `case` on the search machine -/

/-- `case` in activation form: the arms stay as stored; each pattern is matched in firing
`n`'s activation, and the selected arm's body is returned as stored, to be entered by the
activation. -/
def selectActivated (bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst) (key : Atom)
    (n : Nat) : List (Atom × Atom) →
      Option (Option (Mettapedia.Languages.ProcessCalculi.MORK.Subst × Atom))
  | [] => some none
  | (pattern, body) :: rest =>
      match Unifying.unifyAsPattern bindings (Unifying.rename n pattern) key with
      | .ok bound => some (some (bound, body))
      | .clash => selectActivated bindings key n rest
      | .exhausted => none

/-- The canonical path's arms: every pattern and body renamed for the firing. -/
def renameArms (n : Nat) (arms : List (Atom × Atom)) : List (Atom × Atom) :=
  arms.map fun arm => (Unifying.rename n arm.1, Unifying.rename n arm.2)

/-- **`case` in activation form selects the canonical arm.** -/
theorem selectActivated_eq (bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst)
    (key : Atom) (n : Nat) : ∀ arms : List (Atom × Atom),
    (selectActivated bindings key n arms).map
        (Option.map fun chosen => (chosen.1, Unifying.rename n chosen.2)) =
      Unifying.selectCase bindings key (renameArms n arms)
  | [] => rfl
  | (pattern, body) :: rest => by
    simp only [selectActivated, renameArms, List.map_cons, Unifying.selectCase]
    cases Unifying.unifyAsPattern bindings (Unifying.rename n pattern) key with
    | ok bound => rfl
    | clash => exact selectActivated_eq bindings key n rest
    | exhausted => rfl

/-- Matching the patterns alone: the substitution of the first arm whose pattern matches, and
that arm's position. -/
def selectPattern (bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst) (key : Atom)
    (n : Nat) : List Atom → Option (Option (Mettapedia.Languages.ProcessCalculi.MORK.Subst × Nat))
  | [] => some none
  | pattern :: rest =>
      match Unifying.unifyAsPattern bindings (Unifying.rename n pattern) key with
      | .ok bound => some (some (bound, 0))
      | .clash => (selectPattern bindings key n rest).map
          (Option.map fun chosen => (chosen.1, chosen.2 + 1))
      | .exhausted => none

/-- **Only the selected body is read.** The selection is decided by the patterns; the body
returned is the one at the selected position. -/
theorem selectActivated_patterns (bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst)
    (key : Atom) (n : Nat) : ∀ arms : List (Atom × Atom),
    selectActivated bindings key n arms =
      (selectPattern bindings key n (arms.map Prod.fst)).map
        (Option.map fun chosen => (chosen.1, (arms.map Prod.snd).getD chosen.2 key))
  | [] => rfl
  | (pattern, body) :: rest => by
    simp only [selectActivated, selectPattern, List.map_cons]
    cases Unifying.unifyAsPattern bindings (Unifying.rename n pattern) key with
    | ok bound => rfl
    | clash =>
      dsimp only
      rw [selectActivated_patterns bindings key n rest, Option.map_map]
      congr 1
      funext choice
      cases choice with
      | none => rfl
      | some chosen => simp
    | exhausted => rfl

/-- **The selected arm enters by its activation.** The arm `case` selects in activation form
is the canonical arm, and its stored body, read through the frame under every later binding,
is the canonical path's renamed body. -/
theorem case_activation (bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst)
    (key : Atom) (n : Nat) (arms : List (Atom × Atom))
    {bound : Mettapedia.Languages.ProcessCalculi.MORK.Subst} {body : Atom}
    (selected : selectActivated bindings key n arms = some (some (bound, body))) :
    Unifying.selectCase bindings key (renameArms n arms) =
        some (some (bound, Unifying.rename n body)) ∧
      ∀ later : Mettapedia.Languages.ProcessCalculi.MORK.Subst,
        Unifying.resolve later (Unifying.rename n body) =
          subst (frameOf later.lookup (Unifying.freshName n)) body := by
  refine ⟨?_, fun later => resolve_rename_eq_frame later n body⟩
  rw [← selectActivated_eq, selected]
  rfl

/-! ## Arm patterns: local variables and fresh binders -/

/-- **An arm pattern read through the frame has the renamed pattern's unifiers.** For a key
that the solution leaves alone, `θ` unifies the pattern read through firing `n`'s frame with
the key exactly when the solution followed by `θ` unifies the renamed pattern with it. -/
theorem arm_unifiers_through_frame (ρ : Subst) (n : Nat) (pattern key : Atom)
    (resolvedKey : SilentOn ρ key) (θ : Subst) :
    subst θ (readThrough ρ n pattern) = subst θ key ↔
      subst (comp ρ θ) (rename n pattern) = subst (comp ρ θ) key := by
  rw [readThrough_eq_rename, subst_subst, ← subst_subst ρ θ key,
    subst_eq_self_of_silentOn ρ key resolvedKey]

/-- **Local variables read as their values, binders as the firing's own slots.** Every
variable of an arm pattern read through firing `n`'s frame is the slot of an unbound pattern
variable, or a variable of the value an activation-local variable is bound to. -/
theorem vars_readThrough (ρ : Subst) (n : Nat) (pattern : Atom) :
    ∀ v ∈ vars (readThrough ρ n pattern), ∃ x ∈ vars pattern,
      (ρ (tag n x) = none ∧ v = tag n x) ∨ ∃ value, ρ (tag n x) = some value ∧ v ∈ vars value := by
  intro v member
  rw [readThrough_eq_rename, vars_subst] at member
  obtain ⟨slot, inRenamed, inValue⟩ := List.mem_flatMap.mp member
  rw [LibTransformStep.vars_rename] at inRenamed
  obtain ⟨x, inPattern, rfl⟩ := List.mem_map.mp inRenamed
  refine ⟨x, inPattern, ?_⟩
  cases bound : ρ (tag n x) with
  | none =>
    left
    simp only [subst, bound, Option.getD_none, vars, List.mem_singleton] at inValue
    exact ⟨rfl, inValue⟩
  | some value =>
    right
    simp only [subst, bound, Option.getD_some] at inValue
    exact ⟨value, rfl, inValue⟩

/-! ## Rooting a pending goal -/

/-- A goal pushed in activation form: a subterm of firing `firing`'s stored body, with the slot
array of that firing's frame. -/
structure PendingGoal where
  inventory : MetavariableFrame.Frame
  unique : inventory.Nodup
  slots : MetavariableFrame.FrameEnv inventory
  firing : Nat
  subterm : Atom
  covered : ∀ x ∈ vars subterm, x ∈ inventory

/-- **The rooting obligation.** While the goal is pending its frame stays live: every slot
holds what the current solution holds at that slot. -/
def PendingGoal.Live (goal : PendingGoal) (ρ : Subst) : Prop :=
  ∀ slot, goal.slots slot = ρ (tag goal.firing (MetavariableFrame.nameOf slot))

/-- **A live pending goal reads as the canonical path.** Reading its subterm through the slot
array is materializing the renamed subterm under the current solution. -/
theorem PendingGoal.read_of_live (goal : PendingGoal) (ρ : Subst) (live : goal.Live ρ) :
    readSlots goal.slots goal.firing goal.subterm = subst ρ (rename goal.firing goal.subterm) := by
  rw [readSlots_eq_readThrough goal.unique goal.slots ρ goal.firing live goal.subterm
    goal.covered, readThrough_eq_rename]

/-- **The rooting obligation for a store.** While the goal is pending its frame stays live in
the store: every slot holds what the store binds at that slot. -/
def PendingGoal.LiveIn (goal : PendingGoal) (τ : Subst) : Prop :=
  ∀ slot, goal.slots slot = τ (tag goal.firing (MetavariableFrame.nameOf slot))

/-- A goal whose frame is live in an acyclic store reads its subterm, through the slot array and
then through the store, as the materialized renamed subterm. -/
theorem PendingGoal.materialize_of_liveIn {τ : Subst} (acyclic : Acyclic τ) (goal : PendingGoal)
    (live : goal.LiveIn τ) :
    subst (resolution τ acyclic) (readSlots goal.slots goal.firing goal.subterm) =
      subst (resolution τ acyclic) (rename goal.firing goal.subterm) := by
  rw [readSlots_eq_readThrough goal.unique goal.slots τ goal.firing live goal.subterm
    goal.covered, readThrough_eq_rename, materialize_subst_store]

/-- **Deferring the read to the pop is exact.** A goal pushed when the store is `σ` and popped
when it is `τ`, which extends `σ`: the canonical path materialized the renamed subterm at the
push and reads it at the pop; the activation path reads the stored subterm through the frame,
live at the pop. Both read the same term. -/
theorem PendingGoal.deferred_read {σ τ : Subst} (acyclicσ : Acyclic σ) (acyclicτ : Acyclic τ)
    (grows : Extends σ τ) (goal : PendingGoal) (live : goal.LiveIn τ) :
    subst (resolution τ acyclicτ) (readSlots goal.slots goal.firing goal.subterm) =
      subst (resolution τ acyclicτ)
        (subst (resolution σ acyclicσ) (rename goal.firing goal.subterm)) := by
  rw [goal.materialize_of_liveIn acyclicτ live, materialize_forward acyclicσ acyclicτ grows]

namespace Controls

def int (value : Int) : Atom := .grounded (.int value)

def call (head : String) (arguments : List Atom) : Atom := .expression (.symbol head :: arguments)

/-! ### A case arm with a local variable and a fresh binder -/

/-- The arm pattern `(pair $k $a)`. -/
def armPattern : Atom := call "pair" [.var "k", .var "a"]

/-- The arm body `(g $a)`. -/
def armBody : Atom := call "g" [.var "a"]

/-- The key `(pair 1 7)`. -/
def key : Atom := call "pair" [int 1, int 7]

/-- Firing `0` has bound its local `$k` to `1`; `$a` is unbound. -/
def localK : Subst := fun v => if v = tag 0 "k" then some (int 1) else none

/-- The match binds the binder `$a` as the firing's own slot. -/
def boundHere : Subst := fun v => if v = tag 0 "a" then some (int 7) else localK v

/-- The match binds a binder renamed apart from the frame, firing `1`'s slot. -/
def boundApart : Subst := fun v => if v = tag 1 "a" then some (int 7) else localK v

/-- **A case arm mixing a local variable and a fresh binder.** Read through firing `0`'s frame
the pattern shows `$k` as `1` and `$a` as the firing's slot; the match binds that slot, and the
body read through the same frame is `(g 7)`. With the binder renamed apart, the pattern also
matches, but the body reads its own slot, unbound. -/
theorem mixed_arm_pattern :
    readThrough localK 0 armPattern = call "pair" [int 1, .var (tag 0 "a")] ∧
      subst boundHere (readThrough localK 0 armPattern) = key ∧
      readThrough boundHere 0 armBody = call "g" [int 7] ∧
      subst boundApart (call "pair" [int 1, .var (tag 1 "a")]) = key ∧
      readThrough boundApart 0 armBody = call "g" [.var (tag 0 "a")] := by
  decide

/-! ### A detached frame -/

/-- The inventory `[$x]`. -/
def inventoryX : MetavariableFrame.Frame := ["x"]

/-- The pending goal `(g $x)` of firing `0` with the slot array `slots`. -/
def goalX (slots : MetavariableFrame.FrameEnv inventoryX) : PendingGoal where
  inventory := inventoryX
  unique := by decide
  slots := slots
  firing := 0
  subterm := call "g" [.var "x"]
  covered := by
    intro x member
    simp [call, vars, vars.varsList] at member
    simp [inventoryX, member]

/-- The solution: firing `0`'s `$x` is `1`. -/
def solutionX : Subst := fun v => if v = tag 0 "x" then some (int 1) else none

/-- **A detached frame is excluded.** The live slot array reads `(g 1)`, as the canonical path
does. Cleared, or recycled by another firing whose `$x` is `2`, it is not live and reads
`(g $x₀)` or `(g 2)`. -/
theorem detached_frame_reads_differently :
    (goalX fun _ => some (int 1)).Live solutionX ∧
      readSlots (φ := inventoryX) (fun _ => some (int 1)) 0 (call "g" [.var "x"]) =
        subst solutionX (rename 0 (call "g" [.var "x"])) ∧
      ¬ (goalX fun _ => none).Live solutionX ∧
      readSlots (φ := inventoryX) (fun _ => none) 0 (call "g" [.var "x"]) ≠
        subst solutionX (rename 0 (call "g" [.var "x"])) ∧
      ¬ (goalX fun _ => some (int 2)).Live solutionX ∧
      readSlots (φ := inventoryX) (fun _ => some (int 2)) 0 (call "g" [.var "x"]) ≠
        subst solutionX (rename 0 (call "g" [.var "x"])) := by
  refine ⟨?_, by decide, ?_, by decide, ?_, by decide⟩
  · unfold PendingGoal.Live
    decide
  · intro live
    have := live ⟨0, by decide⟩
    revert this
    decide
  · intro live
    have := live ⟨0, by decide⟩
    revert this
    decide

/-! ### The list view of a pattern -/

/-- `$p` is bound to `(cons $a $b)`. -/
def consBindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst :=
  [("p", .expression [.symbol "cons", .var "a", .var "b"])]

/-- The value `(x1 x2 x3)`. -/
def listValue : Atom := .expression [.symbol "x1", .symbol "x2", .symbol "x3"]

/-- **The list view belongs to the written pattern.** The pattern variable `$p`, bound to
`(cons $a $b)`, is matched as a variable: its value against `(x1 x2 x3)` clashes. Its value
read as a written pattern takes the list view and matches. -/
theorem pattern_list_view_is_written :
    Unifying.unifyAsPattern consBindings (.var "p") listValue = .clash ∧
      Unifying.unifyAsPattern consBindings (Unifying.resolve consBindings (.var "p")) listValue ≠
        .clash ∧
      Unifying.unifyAsPattern consBindings (Unifying.resolve consBindings (.var "p")) listValue ≠
        .exhausted := by
  decide

/-! ### An element without its activation -/

/-- Firing `0` has bound its `$x` to `1`. -/
def localX : Subst := fun v => if v = tag 0 "x" then some (int 1) else none

/-- **An element keeps its activation.** The operand `(pair $x)` of firing `0` has the element
`$x` in its activation, which reads `1`; the same element read without the activation is
unbound. -/
theorem element_without_its_frame :
    elements (rename 0 (call "pair" [.var "x"])) = some [.symbol "pair", .var (tag 0 "x")] ∧
      subst localX (.var (tag 0 "x")) = int 1 ∧ subst localX (.var "x") = .var "x" := by
  refine ⟨?_, by decide, by decide⟩
  rw [call, elements_rename]
  rfl

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.ActivationDispatch
