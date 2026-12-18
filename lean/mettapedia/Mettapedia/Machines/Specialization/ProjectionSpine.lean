module

public import Mettapedia.Machines.ContextualSequenceObservation
public import Mettapedia.GSLT.Dynamics.PartialRegionPlan
public import Mettapedia.Languages.MeTTa.SequenceProjection
public import Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame

/-!
# Shared structural reads before a dynamic application

The two projections use a single root observation in the same store. The
first item can itself be callable. The continuation therefore receives the
two results in order and retains the application decision. Unresolved
operands, empty sequences and non-ordinary carriers keep their own rules.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.ProjectionSpine

open Mettapedia.Machines.ContextualSequenceObservation

variable {F V L : Type}

/-- A shared projection preserves the complete value relation in both
directions, including references into the entered lexical frame. -/
theorem shared_image {store : Store F V L} {source : Value F V L} {frame : F}
    {x : Term V L} {xs : List (Term V L)}
    (root : RootRead store source ⟨.expr (x :: xs), frame⟩)
    (a : Term (F × V) L) (as : List (Term (F × V) L)) :
    Image store source (.expr (a :: as)) ↔
      Image store ⟨x, frame⟩ a ∧ Image store ⟨.expr xs, frame⟩ (.expr as) := by
  constructor
  · intro whole
    exact ⟨head_projection root whole, tail_projection root whole⟩
  · rintro ⟨first, tail⟩
    apply (root_image_iff root _).mpr
    cases tail with
    | expression rest => exact .expression (.cons first rest)

/-- The chosen continuation is allowed to inspect both values. Hence
an expression in function position need not be inert. -/
theorem deliver {store : Store F V L} {source : Value F V L} {frame : F}
    {x : Term V L} {xs : List (Term V L)}
    (root : RootRead store source ⟨.expr (x :: xs), frame⟩)
    (k : Term (F × V) L → Term (F × V) L → Prop) :
    (∃ a as, Image store source (.expr (a :: as)) ∧ k a (.expr as)) ↔
      ∃ a as, Image store ⟨x, frame⟩ a ∧
        Image store ⟨.expr xs, frame⟩ (.expr as) ∧ k a (.expr as) := by
  simp only [shared_image root, and_assoc]

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra
open Mettapedia.Languages.MeTTa.SequenceProjection

/-- Keeping the split across a further substitution follows the same
source variables in both fields. No freshening of one field in isolation. -/
theorem after_binding {Answer : Type} (σ τ : Subst) (x : Atom) (xs : List Atom)
    (apply : Option Atom → Option Atom → Answer) :
    let full := subst τ (subst σ (.expression (x :: xs)))
    apply (project .head full) (project .tail full) =
      apply (some (subst (comp σ τ) x)) (some (subst (comp σ τ) (.expression xs))) := by
  dsimp only
  rw [project_subst_refinement, project_subst_refinement]
  rfl

theorem alias_scope :
    Image separatingStore ⟨.var 0, 2⟩ (.expr [.leaf 23]) ∧
    ¬ Image separatingStore ⟨.var 1, 2⟩ (.leaf 23) := by
  exact ⟨(shared_image alias_enters_new_frame _ _).mpr
    ⟨preserved_child_scope, .expression .nil⟩, wrong_scope_cannot_return_selected_child⟩

/-- Sharing would lose a read if two equal-looking requests could
observe different snapshots. -/
theorem changed_operand :
    let a := Atom.expression [.symbol "f"]
    let b := Atom.expression [.symbol "f", .symbol "new"]
    (project .head a, project .tail a) ≠ (project .head a, project .tail b) := by
  intro a b eq
  cases eq

open Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame (slots frameOf)

/- In an ordinary binder built entirely from unbound coordinates, every
application has either a free variable or a data tuple at its head. A bound
coordinate could instead introduce a callable head. -/
mutual
  def openBinder (ρ : Subst) (slot : Var → Var) : Atom → Bool
    | .var x => (ρ (slot x)).isNone
    | .expression (x :: xs) => openBinder ρ slot x && openFields ρ slot xs
    | _ => false
  def openFields (ρ : Subst) (slot : Var → Var) : List Atom → Bool
    | [] => true
    | x :: xs => openBinder ρ slot x && openFields ρ slot xs
end

mutual
  theorem open_support (ρ : Subst) (slot : Var → Var) (a : Atom)
      (ok : openBinder ρ slot a = true) : ∀ x ∈ vars a, ρ (slot x) = none := by
    cases a with
    | var => simpa [openBinder, vars] using ok
    | symbol | grounded => simp [openBinder] at ok
    | expression xs =>
      cases xs with
      | nil => simp [openBinder] at ok
      | cons x xs =>
        simp only [openBinder, Bool.and_eq_true] at ok
        simp only [vars, vars.varsList, List.mem_append, or_imp, forall_and]
        exact ⟨open_support ρ slot x ok.1, open_fields_support ρ slot xs ok.2⟩
  theorem open_fields_support (ρ : Subst) (slot : Var → Var) (xs : List Atom)
      (ok : openFields ρ slot xs = true) : ∀ x ∈ vars.varsList xs, ρ (slot x) = none := by
    cases xs with
    | nil => simp [vars.varsList]
    | cons x xs =>
      simp only [openFields, Bool.and_eq_true] at ok
      simp only [vars.varsList, List.mem_append, or_imp, forall_and]
      exact ⟨open_support ρ slot x ok.1, open_fields_support ρ slot xs ok.2⟩
end

/-- Substitution by the lexical coordinates alone gives the same
destination as reading through the whole store. Any subsequent binding
acts simultaneously on repeated coordinates in either representation. -/
theorem direct_destination {A : Type} (ρ τ : Subst) (slot : Var → Var) (a : Atom)
    (ok : openBinder ρ slot a = true) (next : Atom → A) :
    next (subst τ (subst (frameOf ρ slot) a)) =
      next (subst τ (subst (slots slot) a)) := by
  have eq := subst_congr_on_vars (frameOf ρ slot) (slots slot) a (by
    intro x h
    simp [frameOf, slots, subst, open_support ρ slot a ok x h])
  rw [eq]

theorem bound_head_changes_destination :
    let b := Atom.expression [.var "h", .var "x"]
    let ρ : Subst := fun x => if x = "h" then some (.symbol "f") else none
    openBinder empty id b = true ∧ openBinder ρ id b = false ∧
      subst (frameOf ρ id) b ≠ subst (slots id) b := by decide

open Mettapedia.GSLT.Dynamics.PartialRegionPlan

/-- Slot names are scoped by the current firing. Resolution supplies an
operand root for each slot and a substitution for the children of that
root. The caller has already checked intrinsic authority and barriers. -/
structure Input where
  roots : Var → Atom
  image : Var → Subst
  fields : List (Var × Direction)

/-- The separate calls first resolve the complete operand in each
position. Empty and non-expression roots remain partial here. -/
def separate (input : Input) : List (Option Atom) :=
  input.fields.map fun (v, d) => project d (subst (input.image v) (input.roots v))

/-- The guarded entry reads one root, names the two available results
once, and projects back to all authored positions, including duplicates. -/
def shared (input : Input) : Attempt Input (List (Option Atom)) :=
  match input.fields with
  | [] => .declined input
  | (key, _) :: rest =>
    if rest.all (fun op => op.1 == key) then
      match input.roots key with
      | .expression (h :: t) =>
        let first := subst (input.image key) h
        let tail := subst (input.image key) (.expression t)
        .committed (input.fields.map fun op =>
          match op.2 with
          | .head => some first
          | .tail => some tail)
      | _ => .declined input
    else .declined input

theorem shared_restores : RestoresOnDecline shared := by
  intro input other h
  unfold shared at h
  split at h
  · exact (Attempt.declined.inj h).symm
  · split at h
    · split at h
      · contradiction
      · exact (Attempt.declined.inj h).symm
    · exact (Attempt.declined.inj h).symm

theorem shared_commit : ExactOnCommit shared separate := by
  intro input out h
  unfold shared at h
  split at h
  · contradiction
  next key d rest eq =>
    split at h
    next same =>
      split at h
      next a as root =>
        rw [← Attempt.committed.inj h]
        unfold separate
        apply List.map_congr_left
        rintro ⟨v, op⟩ present
        have equal : v = key := by
          rw [eq, List.mem_cons] at present
          rcases present with pair | later
          · exact congrArg Prod.fst pair
          · simpa using List.all_eq_true.mp same _ later
        subst v
        dsimp only
        rw [root]
        cases op <;> rfl
      · contradiction
    · contradiction

/-- Normalization may fuse adjacent deterministic regions. The dynamic
application retains its ordered answers and all visible exits, and its
continuation can itself contain further open operations. -/
theorem continuation {Exit Result Answer : Type}
    (dispatch : OpenBoundary (List (Option Atom)) Result Exit)
    (later : ExecutionPlan Exit Result Answer) :
    let compiled : ExecutionPlan Exit Input Answer :=
      .region (continueWith (realize shared separate)) (.hole dispatch later)
    let ordinary : ExecutionPlan Exit Input Answer :=
      .region (continueWith separate) (.hole dispatch later)
    denoteExecutionNormalForm (normalizeExecutionPlan compiled) =
      denoteExecutionPlan ordinary := by
  dsimp only
  rw [normalizeExecutionPlan_exact, realize_exact shared separate shared_restores shared_commit]

theorem two_different_slots :
    let request : Input := ⟨fun _ => .expression [.symbol "a"], fun _ => empty,
      [("x", .head), ("y", .tail)]⟩
    shared request = .declined request := by rfl

theorem duplicate_fields :
    let request : Input := ⟨fun _ => .expression [.symbol "a"], fun _ => empty,
      [("x", .tail), ("x", .head), ("x", .tail)]⟩
    shared request = .committed [some (.expression []), some (.symbol "a"),
      some (.expression [])] := by rfl

end Mettapedia.Machines.Specialization.ProjectionSpine
