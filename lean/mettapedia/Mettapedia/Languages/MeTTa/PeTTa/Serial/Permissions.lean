module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Frame

/-!
# The state visible to a caller

Each permission lists the named spaces and cells a computation may
change. Rows of a space without removal permission grow by appending.
A call to a shared dispatcher can additionally exclude a
distinguished action. This allows read-only clients and writers to
use the same dispatcher without granting them the same effects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

namespace FrameRule

structure Permission where
  spaces : List String
  removable : List String
  cells : List String
  forbidden : List String
  dispatchers : List String
  reserved : String

structure Preserved (perm : Permission) (s t : State) : Prop where
  spaces : ∀ k, k.val ∉ perm.spaces → rowsAt t k = rowsAt s k
  cells : ∀ k, k ∉ perm.cells → t.cells k = s.cells k
  grows : ∀ k, k.val ∉ perm.removable → List.IsPrefix (rowsAt s k) (rowsAt t k)

theorem law (perm : Permission) : Law (Preserved perm) where
  refl _ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => List.prefix_refl _⟩
  trans before after := ⟨fun k keep => (after.spaces k keep).trans (before.spaces k keep),
    fun k keep => (after.cells k keep).trans (before.cells k keep),
    fun k keep => (before.grows k keep).trans (after.grows k keep)⟩

inductive Demand
  | denied
  | free
  | dispatch
  | writeSpace
  | eraseSpace
  | writeCell
  deriving DecidableEq

def demand (perm : Permission) (head : String) : Demand :=
  if head == "new-space" || perm.forbidden.contains head then .denied
  else if head == "add-atom" then .writeSpace
  else if head == "remove-atom" then .eraseSpace
  else if head == "change-state!" then .writeCell
  else if perm.dispatchers.contains head then .dispatch
  else .free

def allows (perm : Permission) (d : Demand) (vs : List Atom) : Bool :=
  match d with
  | .denied => false
  | .free => true
  | .dispatch => match vs with
    | x :: _ => x != .symbol perm.reserved
    | [] => false
  | .writeSpace => match vs with
    | [.symbol name,_] => name != "&self" && perm.spaces.contains name
    | _ => false
  | .eraseSpace => match vs with
    | [.symbol name,_] => name != "&self" && perm.spaces.contains name && perm.removable.contains name
    | _ => false
  | .writeCell => match vs with
    | [.symbol name,_] => perm.cells.contains name
    | _ => false

variable {p : Program} {s t : State} {perm : Permission} {k : NamedSpaces.Name}
  {a : Atom} {head name : String} {xs vs : List Atom}

theorem insert (allowed : k.val ∈ perm.spaces)
    (effect : Effects.insert s (.namedSpace k) a = some t) : Preserved perm s t where
  spaces other keep := by
    have different : other ≠ k := fun eq => keep (eq.symm ▸ allowed)
    exact Option.some.inj (Effects.insert_read_other (other := .namedSpace other) effect (by simpa using different))
  cells name _ := by rw [Effects.insert_preserves_cells effect]
  grows other _ := by
    by_cases eq : other = k
    · subst other
      obtain ⟨prior,read,after⟩ := Effects.insert_reads_back effect
      have same : rowsAt s k = prior := Option.some.inj read
      exact ⟨[a],by rw [same]; exact (Option.some.inj after).symm⟩
    · have unchanged : rowsAt t other = rowsAt s other := Option.some.inj
        (Effects.insert_read_other (other := .namedSpace other) effect (by simpa using eq))
      rw [unchanged]

theorem erase (allowed : k.val ∈ perm.spaces) (removed : k.val ∈ perm.removable)
    (effect : Effects.erase s (.namedSpace k) a = some t) : Preserved perm s t where
  spaces other keep := by
    have different : other ≠ k := fun eq => keep (eq.symm ▸ allowed)
    exact Option.some.inj (Effects.erase_read_other (other := .namedSpace other) effect (by simpa using different))
  cells name _ := by rw [Effects.erase_preserves_cells effect]
  grows other keep := by
    have different : other ≠ k := fun eq => keep (eq.symm ▸ removed)
    have unchanged : rowsAt t other = rowsAt s other := Option.some.inj
      (Effects.erase_read_other (other := .namedSpace other) effect (by simpa using different))
    rw [unchanged]

theorem put (allowed : name ∈ perm.cells) (a : Atom) :
    Preserved perm s (s.putCell name a) where
  spaces _ _ := rfl
  grows _ _ := List.prefix_refl _
  cells k keep := by
    have diff : k ≠ name := fun eq => keep (eq.symm ▸ allowed)
    simp [NamedSpaces.Store.putCell, diff]

private theorem add_call (allowed : k.val ∈ perm.spaces)
    (call : StdLib.apply s "add-atom" [.symbol k.val,a] = .ok (t,xs)) :
    Preserved perm s t := by
  by_cases var : a.isVariable = true
  · have impossible : Except.error (Effects.Fault.instantiation) = Except.ok (t,xs) := by
      change (if a.isVariable then Except.error Effects.Fault.instantiation else _) = _ at call
      rwa [ite_eq_left var] at call
    contradiction
  obtain ⟨u, inserted⟩ := Effects.insert_exists_of_read_some (state := s)
    (handle := .namedSpace k) (rows := rowsAt s k) rfl a
  have eq := (StdLib.add_atom_applies_of_inserted (Bool.eq_false_iff.mpr var) inserted).symm.trans call
  cases eq
  exact insert allowed inserted

private theorem remove_call (allowed : k.val ∈ perm.spaces) (removed : k.val ∈ perm.removable)
    (call : StdLib.apply s "remove-atom" [.symbol k.val,a] = .ok (t,xs)) :
    Preserved perm s t := by
  by_cases var : Effects.removalNeedsValue a = true
  · have impossible : Except.error (Effects.Fault.instantiation) = Except.ok (t,xs) := by
      change (if Effects.removalNeedsValue a then Except.error Effects.Fault.instantiation else _) = _
        at call
      rwa [ite_eq_left var] at call
    contradiction
  obtain ⟨u, erased⟩ := Effects.erase_exists_of_read_some (state := s)
    (handle := .namedSpace k) (rows := rowsAt s k) rfl a
  have eq := (StdLib.remove_atom_applies_of_erased (Bool.eq_false_iff.mpr var) erased).symm.trans call
  cases eq
  exact erase allowed removed erased

theorem primitive_effect (authorized : allows perm (demand perm head) vs = true)
    (call : StdLib.apply s head vs = .ok (t,xs)) : Preserved perm s t := by
  have notNew : head ≠ "new-space" := by
    rintro rfl
    simp [demand, allows] at authorized
  by_cases add : head = "add-atom"
  · subst head
    simp only [demand] at authorized
    split at authorized
    · contradiction
    simp only [beq_self_eq_true, ite_true, allows] at authorized
    split at authorized
    · rename_i name atom
      simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at authorized
      exact add_call (k := ⟨name,authorized.1⟩) authorized.2 call
    · contradiction
  by_cases remove : head = "remove-atom"
  · subst head
    simp only [demand] at authorized
    split at authorized
    · contradiction
    simp only [show ("remove-atom" == "add-atom") = false by decide, Bool.false_eq_true,
      ite_false, beq_self_eq_true, ite_true, allows] at authorized
    split at authorized
    · rename_i name atom
      simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at authorized
      exact remove_call (k := ⟨name,authorized.1.1⟩) authorized.1.2 authorized.2 call
    · contradiction
  by_cases change : head = "change-state!"
  · subst head
    simp [demand] at authorized
    split at authorized
    · contradiction
    simp only [allows] at authorized
    split at authorized
    · rename_i name atom
      change Except.ok (ε := Effects.Fault)
        (s.putCell name atom,[Effects.boolean true]) = .ok (t,xs) at call
      cases call
      exact put (List.contains_iff_mem.mp authorized) _
    · contradiction
  rw [StdLib.successful_apply_state notNew add remove change call]
  exact (law perm).refl _

end FrameRule

end Mettapedia.Languages.MeTTa.PeTTa.Serial
