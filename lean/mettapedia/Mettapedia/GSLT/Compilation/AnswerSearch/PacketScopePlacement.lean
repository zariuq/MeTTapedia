module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PacketScopeMovement
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingGround

/-!
# Least enclosing scope of a PeTTa unknown

A field carries the path of candidate binding scopes enclosing it. Paths
contain only admissible binding points. The empty path is the equation.
Patterns, values, binders, match templates, and arm bodies all contribute
their actual free names. A fresh activation has its own names. Analyze a
single visibility region at a time: an independent alternative has no
path into its sibling, and the separately copied answers of a collection
already have different identities.

The placement function reads the residual terms after applying the
incoming substitution, so a resolved name needs no new binder, and
two names that were aliased use one location. The proofs concern these
semantic fields, independent of how syntax was parsed or scheduled.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst atomFreeVars)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.ScopedString (Before)
open EagerDFS OpenAnswers
open Unifying (resolve Supported Idempotent freshName rename)
open UnifyingConstraintPresentation (absorbs_of_solves)

abbrev Path := List Nat

structure Field where
  scope : Path
  term : Atom

/-- Longest common prefix of two scope paths. -/
def shared : Path → Path → Path
  | x :: xs, y :: ys => if x = y then x :: shared xs ys else []
  | _, _ => []

theorem prefix_shared (p x y : Path) : p <+: shared x y ↔ p <+: x ∧ p <+: y := by
  induction x generalizing p y with
  | nil => cases p <;> simp [shared]
  | cons a xs ih =>
    cases y with
    | nil => cases p <;> simp [shared]
    | cons b ys =>
      cases p with
      | nil => simp
      | cons c ps =>
        by_cases same : a = b
        · subst b
          simp [shared, ih, and_assoc, and_left_comm]
        · simp only [shared, ite_eq_right same, List.cons_prefix_cons]
          constructor
          · simp
          · rintro ⟨⟨rfl, _⟩, rfl, _⟩
            exact (same rfl).elim

theorem prefix_fold (p start : Path) (rest : List Path) :
    p <+: rest.foldl shared start ↔ p <+: start ∧ ∀ x ∈ rest, p <+: x := by
  induction rest generalizing start with
  | nil => simp
  | cons head tail ih => simp only [List.foldl_cons, ih, prefix_shared, List.forall_mem_cons, and_assoc]

/-- Every residual occurrence participates, including repeated positions
in the same field. -/
def locations (b : Subst) (name : String) (fields : List Field) : List Path :=
  fields.flatMap fun field =>
    (atomFreeVars (resolve b field.term)).filterMap fun k =>
      if k = name then some field.scope else none

def owner (b : Subst) (name : String) (fields : List Field) : Option Path :=
  match locations b name fields with
  | [] => none
  | first :: rest => some (rest.foldl shared first)

variable {name : String} {fields : List Field} {b : Subst} {p q : Path}

theorem mem_locations :
    p ∈ locations b name fields ↔
      ∃ f ∈ fields, name ∈ atomFreeVars (resolve b f.term) ∧ f.scope = p := by
  simp only [locations, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨f, member, x, used, hit⟩
    split at hit
    · rename_i h
      exact ⟨f, member, h ▸ used, Option.some.inj hit⟩
    · contradiction
  · rintro ⟨f, member, used, rfl⟩
    exact ⟨f, member, name, used, by simp⟩

theorem owner_none :
    owner b name fields = none ↔
    ∀ f ∈ fields, name ∉ atomFreeVars (resolve b f.term) := by
  have empty : owner b name fields = none ↔ locations b name fields = [] := by
    unfold owner
    cases locations b name fields <;> simp
  rw [empty]
  constructor
  · intro no f member occurs
    have present : f.scope ∈ locations b name fields :=
      mem_locations.mpr ⟨f, member, occurs, rfl⟩
    rw [no] at present
    cases present
  · intro no
    cases h : locations b name fields with
    | nil => rfl
    | cons first tail =>
      have present : first ∈ locations b name fields := by rw [h]; exact List.mem_cons_self
      obtain ⟨f, member, occurs, _⟩ := mem_locations.mp present
      exact (no f member occurs).elim

/-- The selected scope is the unique deepest one containing every
occurrence. Testing fewer than all fields can invalidate either direction. -/
theorem owner_exact (placed : owner b name fields = some q) (p : Path) :
    p <+: q ↔ ∀ f ∈ fields, name ∈ atomFreeVars (resolve b f.term) → p <+: f.scope := by
  have paths : p <+: q ↔ ∀ x ∈ locations b name fields, p <+: x := by
    unfold owner at placed
    cases h : locations b name fields with
    | nil => simp [h] at placed
    | cons first rest =>
      rw [h] at placed
      cases placed
      exact (prefix_fold p first rest).trans (List.forall_mem_cons).symm
  rw [paths]
  constructor
  · intro all f present occurs
    exact all _ (mem_locations.mpr ⟨f, present, occurs, rfl⟩)
  · intro all x inside
    obtain ⟨f, member, used, rfl⟩ := mem_locations.mp inside
    exact all _ member used

/-- Changing the order of the fields or repeating an old one does not
move any owner. This is a placement property, not answer deduplication. -/
theorem owner_of_same_fields {other : List Field} (same : ∀ f, f ∈ fields ↔ f ∈ other) :
    owner b name fields = owner b name other := by
  cases h : owner b name fields with
  | none => exact (owner_none.mpr (fun f mem => owner_none.mp h f ((same f).mpr mem))).symm
  | some p =>
    cases k : owner b name other with
    | none =>
      have absent : owner b name fields = none :=
        owner_none.mpr (fun f mem => owner_none.mp k f ((same f).mp mem))
      rw [h] at absent
      cases absent
    | some q =>
      have left := (owner_exact h p).mp (List.prefix_refl _)
      have right := (owner_exact k q).mp (List.prefix_refl _)
      have pq := (owner_exact k p).mpr (fun f mem => left f ((same f).mpr mem))
      have qp := (owner_exact h q).mpr (fun f mem => right f ((same f).mp mem))
      exact congrArg some (pq.eq_of_length_le qp.length_le)

/-- No fresh unknown is needed precisely when every field's value is
already fixed by the caller. -/
theorem no_owner_iff (valid : Idempotent b) :
    (∀ x, owner b x fields = none) ↔ ∀ f ∈ fields, Determined b f.term := by
  constructor
  · intro no f mem σ τ left right
    have empty : Supported (Before 0) (resolve b f.term) :=
      fun x h => (owner_none.mp (no x) _ mem h).elim
    have same : Preserves 0 τ σ := by
      rintro x ⟨n, less, _⟩
      omega
    rw [← absorbs_of_solves _ _ left, ← absorbs_of_solves _ _ right]
    exact same.read _ empty
  · intro known x
    apply owner_none.mpr
    intro f mem
    rw [Unifying.freeVars_ground _ ((determined_iff valid _).mp (known f mem))]
    exact List.not_mem_nil

/-- A fresh copy cannot add a second use of an earlier variable. -/
theorem private_occurrence {n : Nat} (old : Before n name) (scope : Path) (body : Atom)
    (visible : List Field) :
    owner [] name (⟨scope, rename n body⟩ :: visible) = owner [] name visible := by
  have missing : name ∉ atomFreeVars (rename n body) := by
    rw [ScopedSource.rename_freeVars]
    rintro h
    obtain ⟨x, _, collision⟩ := List.mem_map.mp h
    exact Mettapedia.ScopedString.new_identity_is_fresh old x collision
  have absent : ((atomFreeVars (rename n body)).filterMap fun k =>
      if k = name then some scope else none) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p mem
    obtain ⟨x, used, found⟩ := List.mem_filterMap.mp mem
    split at found
    · rename_i same
      exact missing (same ▸ used)
    · contradiction

  have fixed : resolve [] (rename n body) = rename n body :=
    Unifying.CollectionCopies.caller_cannot_capture n n [] body
      (by simp [Unifying.SupportedBindings]) le_rfl
  simp only [owner, locations, List.flatMap_cons, fixed, absent, List.nil_append]

/-- If the caller has fixed the observed term, the actual copier
retains that value at every occurrence while still reserving a separate
identity for each position. -/
theorem copies_known (n : Nat) (valid : Idempotent b) (term : Atom)
    (fixed : Determined b term) (branches : List Subst)
    (inherits : ∀ c ∈ branches, Unifying.Refines b c) :
    Unifying.copies n (branches.map (fun c => ⟨term, c⟩)) =
      List.replicate branches.length (resolve b term) := by
  induction branches generalizing n with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, Unifying.copies, List.length_cons, List.replicate_succ]
    have held := known_in valid (inherits c List.mem_cons_self) fixed
    have rigid := Unifying.rename_ground n _ ((determined_iff valid term).mp fixed)
    simp only [held, rigid, ih (n + 1) (fun d h => inherits d (List.mem_cons_of_mem _ h))]

end Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope
