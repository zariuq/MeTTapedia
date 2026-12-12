module

meta import MeTTailCore.Tools.ReprMatchers
public import Mettapedia.Machines.TrialRollback

/-!
# Logical cells and ordered alias writes

The frontier determines which slots exist. Reference following ends
at either an unbound cell or a term cell. A write between two free
representatives goes from the younger representative to the older
one. This orders aliases, not the edges inside compound terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedCellHeap

universe u
variable {Term : Type u}

inductive Cell (Term : Type u) where
  | free
  | alias (target : Nat)
  | value (term : Term)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Machines.OrderedCellHeap.Cell

structure Heap (Term : Type u) where
  top : Nat
  cells : Nat → Cell Term

def Heap.empty : Heap Term := ⟨0, fun _ => .free⟩

def Heap.read (heap : Heap Term) (address : Nat) : Option (Cell Term) :=
  if address < heap.top then some (heap.cells address) else none

/-- The same primitive slot update is used by the chronological undo log. -/
def Heap.write (heap : Heap Term) (address : Nat) (value : Cell Term) : Heap Term :=
  { heap with cells := MarkedUndoLog.restore (address, value) heap.cells }

def Heap.allocate (heap : Heap Term) : Heap Term :=
  ⟨heap.top + 1, MarkedUndoLog.restore (heap.top, .free) heap.cells⟩

def Heap.rewind (heap : Heap Term) (height : Nat) : Heap Term :=
  { heap with top := min height heap.top }

theorem Heap.read_bound {heap : Heap Term} {slot : Nat} {cell : Cell Term}
    (present : heap.read slot = some cell) : slot < heap.top := by
  unfold read at present
  split at present
  · assumption
  · cases present

theorem Heap.read_write_same {heap : Heap Term} {slot : Nat} (present : slot < heap.top)
    (cell : Cell Term) : (heap.write slot cell).read slot = some cell := by
  simp [read, write, MarkedUndoLog.restore, present]

theorem Heap.read_write_other (heap : Heap Term) (cell : Cell Term) {slot query : Nat}
    (different : query ≠ slot) : (heap.write slot cell).read query = heap.read query := by
  simp [read, write, MarkedUndoLog.restore, different]

@[simp] theorem Heap.allocate_top (heap : Heap Term) : heap.allocate.top = heap.top + 1 := rfl

theorem Heap.allocate_at_end (heap : Heap Term) : heap.allocate.read heap.top = some .free := by
  simp [allocate, read, MarkedUndoLog.restore]

theorem Heap.allocate_preserves (heap : Heap Term) {slot : Nat} (earlier : slot < heap.top) :
    heap.allocate.read slot = heap.read slot := by
  have notEnd := Nat.ne_of_lt earlier
  have inside := Nat.lt_trans earlier (Nat.lt_succ_self heap.top)
  simp [allocate, read, MarkedUndoLog.restore, earlier, inside, notEnd]

abbrev Edge (heap : Heap Term) (source target : Nat) : Prop :=
  heap.read source = some (.alias target)

def Backwards (heap : Heap Term) : Prop :=
  ∀ source target, Edge heap source target → target < source

abbrev Acyclic (heap : Heap Term) : Prop :=
  WellFounded (fun target source => Edge heap source target)

def LinksLive (heap : Heap Term) : Prop :=
  ∀ source target, Edge heap source target → target < heap.top

theorem backwards_live {heap : Heap Term} (decreases : Backwards heap) : LinksLive heap :=
  fun source target edge => Nat.lt_trans (decreases source target edge) (heap.read_bound edge)

theorem backwards_acyclic {heap : Heap Term} (decreases : Backwards heap) : Acyclic heap :=
  Subrelation.wf (fun edge => decreases _ _ edge) Nat.lt_wfRel.wf

/-- Declarative dereferencing. A dangling address and an alias cycle
cannot prove this relation by stopping early. -/
inductive Resolves (heap : Heap Term) : Nat → Nat → Prop where
  | free {slot : Nat} : heap.read slot = some .free → Resolves heap slot slot
  | term {slot : Nat} {term : Term} : heap.read slot = some (.value term) → Resolves heap slot slot
  | follow {slot target root : Nat} :
      Edge heap slot target → Resolves heap target root → Resolves heap slot root

theorem Resolves.accessible {heap : Heap Term} {slot root : Nat} (path : Resolves heap slot root) :
    Acc (fun target source => Edge heap source target) slot := by
  induction path with
  | free stored =>
    refine .intro _ fun target edge => ?_
    rw [Edge, stored] at edge
    cases edge
  | term stored =>
    refine .intro _ fun target edge => ?_
    rw [Edge, stored] at edge
    cases edge
  | follow edge _ ih =>
    refine .intro _ fun target other => ?_
    unfold Edge at edge other
    rw [edge] at other
    obtain rfl := Cell.alias.inj (Option.some.inj other)
    exact ih

theorem Resolves.after_write_free {heap : Heap Term} {start root changed nextRoot : Nat}
    {cell : Cell Term} (path : Resolves heap start root) (vacant : heap.read changed = some .free)
    (resumes : Resolves (heap.write changed cell) changed nextRoot) :
    Resolves (heap.write changed cell) start (if root = changed then nextRoot else root) := by
  induction path with
  | @free slot stored =>
    by_cases same : slot = changed
    · subst slot
      rw [ite_eq_left (rfl : changed = changed)]
      exact resumes
    · rw [ite_eq_right same]
      exact .free ((heap.read_write_other cell same).trans stored)
  | @term slot term stored =>
    have different : slot ≠ changed := by
      intro same
      rw [same, vacant] at stored
      cases stored
    rw [ite_eq_right different]
    exact .term ((heap.read_write_other cell different).trans stored)
  | @follow slot target root edge _ ih =>
    have different : slot ≠ changed := by
      intro same
      rw [Edge, same, vacant] at edge
      cases edge
    exact .follow ((heap.read_write_other cell different).trans edge) ih

theorem Resolves.unaffected_by_free_write {heap : Heap Term} {start root changed : Nat}
    (path : Resolves heap start root) (vacant : heap.read changed = some .free)
    (different : root ≠ changed) (cell : Cell Term) :
    Resolves (heap.write changed cell) start root := by
  induction path with
  | free stored =>
    exact .free ((heap.read_write_other cell different).trans stored)
  | term stored =>
    exact .term ((heap.read_write_other cell different).trans stored)
  | @follow slot target root edge _ ih =>
    have unchanged : slot ≠ changed := by
      intro same
      rw [Edge, same, vacant] at edge
      cases edge
    exact .follow ((heap.read_write_other cell unchanged).trans edge) (ih different)

theorem resolves_of_acyclic {heap : Heap Term} (live : LinksLive heap) (acyclic : Acyclic heap)
    (slot : Nat) (used : slot < heap.top) : ∃ root, Resolves heap slot root := by
  revert used
  refine acyclic.induction (C := fun i => i < heap.top → ∃ root, Resolves heap i root) slot ?_
  intro here prior allocated
  cases stored : heap.cells here with
  | free => exact ⟨here, .free (by simp [Heap.read, allocated, stored])⟩
  | value term => exact ⟨here, .term (term := term) (by simp [Heap.read, allocated, stored])⟩
  | «alias» target =>
    have edge : Edge heap here target := by simp [Edge, Heap.read, allocated, stored]
    obtain ⟨root, path⟩ := prior target edge (live here target edge)
    exact ⟨root, .follow edge path⟩

/-- A free cell can link to an existing alias chain only if that chain
ends at a different representative. Being acyclic before the link is not
by itself an occurs check. -/
theorem write_free_alias_preserves_acyclic {heap : Heap Term} {source target root : Nat}
    (live : LinksLive heap) (acyclic : Acyclic heap) (vacant : heap.read source = some .free)
    (targetPath : Resolves heap target root) (separate : root ≠ source) :
    Acyclic (heap.write source (.alias target)) := by
  have resumed : Resolves (heap.write source (.alias target)) source root :=
    .follow (heap.read_write_same (heap.read_bound vacant) _)
      (targetPath.unaffected_by_free_write vacant separate _)
  refine ⟨fun slot => ?_⟩
  by_cases allocated : slot < heap.top
  · obtain ⟨_, path⟩ := resolves_of_acyclic live acyclic slot allocated
    exact (path.after_write_free vacant resumed).accessible
  · refine .intro _ fun target edge => ?_
    unfold Edge at edge
    exact False.elim (allocated ((heap.write source (.alias _)).read_bound edge))

def derefFuel (heap : Heap Term) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, address =>
    match heap.read address with
    | none => none
    | some (.alias target) => derefFuel heap fuel target
    | some .free | some (.value _) => some address

theorem derefFuel_sound {heap : Heap Term} {fuel slot root : Nat}
    (readout : derefFuel heap fuel slot = some root) : Resolves heap slot root := by
  induction fuel generalizing slot with
  | zero => cases readout
  | succ lower ih =>
    cases result : heap.read slot with
    | none => simp [derefFuel, result] at readout
    | some cell =>
      cases cell with
      | free =>
        simp only [derefFuel, result, Option.some.injEq] at readout
        subst root
        exact .free result
      | value term =>
        simp only [derefFuel, result, Option.some.injEq] at readout
        subst root
        exact .term result
      | «alias» target =>
        exact .follow result (ih (by simpa only [derefFuel, result] using readout))

theorem Resolves.fuel {heap : Heap Term} {slot root : Nat} (path : Resolves heap slot root) :
    ∃ bound, ∀ fuel, bound ≤ fuel → derefFuel heap fuel slot = some root := by
  induction path with
  | free stored =>
    refine ⟨1, fun fuel enough => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel => simp [derefFuel, stored]
  | term stored =>
    refine ⟨1, fun fuel enough => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel => simp [derefFuel, stored]
  | follow edge _ ih =>
    obtain ⟨bound, later⟩ := ih
    refine ⟨bound + 1, fun fuel enough => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold Edge at edge
      exact (by simpa only [derefFuel, edge] using later fuel (by omega))

theorem deref_eventually_returns {heap : Heap Term} (live : LinksLive heap) (acyclic : Acyclic heap)
    {slot : Nat} (used : slot < heap.top) :
    ∃ bound root, ∀ fuel, bound ≤ fuel → derefFuel heap fuel slot = some root := by
  obtain ⟨root, path⟩ := resolves_of_acyclic live acyclic slot used
  obtain ⟨bound, finishes⟩ := path.fuel
  exact ⟨bound, root, finishes⟩

theorem Resolves.unique {heap : Heap Term} {slot first second : Nat}
    (left : Resolves heap slot first) (right : Resolves heap slot second) : first = second := by
  obtain ⟨a, left⟩ := left.fuel
  obtain ⟨b, right⟩ := right.fuel
  exact Option.some.inj ((left (max a b) (Nat.le_max_left _ _)).symm.trans
    (right (max a b) (Nat.le_max_right _ _)))

theorem Resolves.allocated {heap : Heap Term} {slot root : Nat} (path : Resolves heap slot root) :
    slot < heap.top := by
  cases path with
  | free stored => exact heap.read_bound stored
  | term stored => exact heap.read_bound stored
  | follow edge _ => exact heap.read_bound edge

theorem Resolves.terminal {heap : Heap Term} {slot root : Nat} (path : Resolves heap slot root) :
    heap.read root = some .free ∨ ∃ term, heap.read root = some (.value term) := by
  induction path with
  | free stored => exact Or.inl stored
  | term stored => exact Or.inr ⟨_, stored⟩
  | follow _ _ ih => exact ih

/-- Dereferencing can also run without choosing a fuel bound, in the
well-founded order given by the actual alias edges. -/
def deref (heap : Heap Term) (acyclic : Acyclic heap) (slot : Nat) : Option Nat :=
  acyclic.fix (C := fun _ => Option Nat) (fun here recur =>
    match found : heap.read here with
    | none => none
    | some (.alias child) => recur child found
    | some .free | some (.value _) => some here) slot

theorem deref_step (heap : Heap Term) (acyclic : Acyclic heap) (slot : Nat) :
    deref heap acyclic slot =
      match heap.read slot with
      | none => none
      | some (.alias child) => deref heap acyclic child
      | some .free | some (.value _) => some slot := by
  conv_lhs => rw [deref, WellFounded.fix_eq]
  split <;> rename_i observed <;> (conv_rhs => rw [observed])
  rfl

theorem deref_of_resolves {heap : Heap Term} (acyclic : Acyclic heap) {slot root : Nat}
    (path : Resolves heap slot root) : deref heap acyclic slot = some root := by
  induction path with
  | free stored => rw [deref_step, stored]
  | term stored => rw [deref_step, stored]
  | follow edge _ ih =>
    unfold Edge at edge
    rw [deref_step, edge]
    exact ih

theorem deref_total_on_live_heap {heap : Heap Term} (live : LinksLive heap) (acyclic : Acyclic heap)
    {slot : Nat} (used : slot < heap.top) :
    ∃ root, deref heap acyclic slot = some root ∧ Resolves heap slot root := by
  obtain ⟨root, path⟩ := resolves_of_acyclic live acyclic slot used
  exact ⟨root, deref_of_resolves acyclic path, path⟩

theorem Resolves.root_le {heap : Heap Term} {slot root : Nat}
    (path : Resolves heap slot root) (decreases : Backwards heap) : root ≤ slot := by
  induction path with
  | free _ => exact Nat.le_refl _
  | term _ => exact Nat.le_refl _
  | follow edge _ ih => exact Nat.le_trans ih (Nat.le_of_lt (decreases _ _ edge))

theorem Resolves.root_lt_of_alias {heap : Heap Term} {slot next root : Nat}
    (decreases : Backwards heap) (edge : Edge heap slot next) (path : Resolves heap slot root) :
    root < slot := by
  unfold Edge at edge
  cases path with
  | free stored => rw [stored] at edge; cases edge
  | term stored => rw [stored] at edge; cases edge
  | follow actual tail => exact Nat.lt_of_le_of_lt (tail.root_le decreases) (decreases _ _ actual)

/-- Shortcut an existing alias to its representative. This does not change
the representative reached by any path, including paths through that alias. -/
theorem Resolves.shortcut {heap : Heap Term} {source prior target slot root : Nat}
    (aliasBefore : Edge heap source prior) (redirect : Resolves heap source target)
    (path : Resolves heap slot root) : Resolves (heap.write source (.alias target)) slot root := by
  have different {i : Nat} {terminal : Cell Term} (readout : heap.read i = some terminal)
      (noAlias : terminal ≠ .alias prior) : i ≠ source := by
    intro same
    subst i
    exact noAlias (Option.some.inj (readout.symm.trans aliasBefore))
  have landing : Resolves (heap.write source (.alias target)) target target := by
    rcases redirect.terminal with vacant | ⟨term, stored⟩
    · exact .free ((heap.read_write_other _ (different vacant (by intro h; cases h))).trans vacant)
    · exact .term ((heap.read_write_other _ (different stored (by intro h; cases h))).trans stored)
  induction path with
  | free stored => exact .free ((heap.read_write_other _ (different stored (by intro h; cases h))).trans stored)
  | term stored => exact .term ((heap.read_write_other _ (different stored (by intro h; cases h))).trans stored)
  | @follow slot next root edge tail ih =>
    by_cases same : slot = source
    · subst slot
      have agreement := (Resolves.follow edge tail).unique redirect
      rw [agreement]
      exact .follow (heap.read_write_same (heap.read_bound aliasBefore) _) landing
    · exact .follow ((heap.read_write_other _ same).trans edge) ih

theorem resolves_shortcut_iff {heap : Heap Term} {source prior target slot root : Nat}
    (live : LinksLive heap) (acyclic : Acyclic heap)
    (aliasBefore : Edge heap source prior) (redirect : Resolves heap source target) :
    Resolves (heap.write source (.alias target)) slot root ↔ Resolves heap slot root := by
  refine ⟨fun after => ?_, Resolves.shortcut aliasBefore redirect⟩
  obtain ⟨_, before⟩ := resolves_of_acyclic live acyclic slot after.allocated
  have reached := (Resolves.shortcut aliasBefore redirect before).unique after
  exact reached ▸ before

/-- With strictly decreasing aliases, the address itself bounds the
number of reference hops. The heap frontier is therefore enough fuel. -/
theorem deref_at_heap_top {heap : Heap Term} (decreases : Backwards heap) {slot : Nat}
    (used : slot < heap.top) : ∃ root, derefFuel heap heap.top slot = some root := by
  have visits : ∀ first < heap.top, ∀ fuel, first < fuel → ∃ root, derefFuel heap fuel first = some root := by
    intro first
    refine Nat.lt_wfRel.wf.induction (C := fun i =>
      i < heap.top → ∀ fuel, i < fuel → ∃ root, derefFuel heap fuel i = some root) first ?_
    intro first smaller allocated fuel enough
    cases fuel with
    | zero => omega
    | succ lower =>
      cases stored : heap.cells first with
      | free => exact ⟨first, by simp [derefFuel, Heap.read, allocated, stored]⟩
      | value term => exact ⟨first, by simp [derefFuel, Heap.read, allocated, stored]⟩
      | «alias» target =>
        have read : heap.read first = some (.alias target) := by simp [Heap.read, allocated, stored]
        have younger := decreases first target read
        obtain ⟨root, resolved⟩ := smaller target younger (Nat.lt_trans younger allocated) lower (by omega)
        exact ⟨root, by simpa only [derefFuel, read] using resolved⟩
  exact visits slot used heap.top used

theorem write_backward_alias {heap : Heap Term} (decreases : Backwards heap)
    {source dest : Nat} (within : source < heap.top) (orientation : dest < source) :
    Backwards (heap.write source (.alias dest)) := by
  intro slot target link
  unfold Edge at link
  by_cases changed : slot = source
  · subst slot
    rw [Heap.read_write_same within] at link
    obtain rfl := Cell.alias.inj (Option.some.inj link)
    exact orientation
  · rw [Heap.read_write_other _ _ changed] at link
    exact decreases slot target link

def bindRepresentatives (heap : Heap Term) (first second : Nat) : Heap Term :=
  if first < second then heap.write second (.alias first)
  else if second < first then heap.write first (.alias second) else heap

def linkFree (heap : Heap Term) (first second : Nat) : Option (Heap Term) :=
  match heap.read first, heap.read second with
  | some .free, some .free => some (bindRepresentatives heap first second)
  | _, _ => none

theorem linked_free_remains_backward {heap next : Heap Term} (decreases : Backwards heap)
    {first second : Nat} (linked : linkFree heap first second = some next) :
    Backwards next := by
  cases left : heap.read first with
  | none => simp [linkFree, left] at linked
  | some cellLeft =>
    cases right : heap.read second with
    | none => cases cellLeft <;> simp [linkFree, left, right] at linked
    | some cellRight =>
      cases cellLeft <;> cases cellRight <;> simp [linkFree, left, right] at linked
      subst next
      unfold bindRepresentatives
      split
      · exact write_backward_alias decreases (heap.read_bound right) (by assumption)
      · split
        · exact write_backward_alias decreases (heap.read_bound left) (by assumption)
        · exact decreases

namespace Examples

def twoFree : Heap Nat := Heap.empty.allocate.allocate

theorem free_alias_points_to_the_older_cell :
    (linkFree twoFree 0 1).map (fun heap => (heap.read 0, heap.read 1, derefFuel heap 2 1)) =
      some (some .free, some (.alias 0), some 0) := rfl

def writeForward := TrialRollback.recordWrites [(0, Cell.alias (Term := Nat) 1)] twoFree.cells

def resetWithoutUndo : Heap Nat := ⟨1, writeForward.1⟩
def resetAfterUndo : Heap Nat := ⟨1, MarkedUndoLog.rollback writeForward.2 writeForward.1⟩

theorem a_forward_link_dangles_if_its_undo_is_omitted :
    resetWithoutUndo.read 0 = some (.alias 1) ∧ derefFuel resetWithoutUndo 2 0 = none := ⟨rfl, rfl⟩

theorem correct_undo_also_makes_the_forward_link_safe :
    resetAfterUndo.read 0 = some .free ∧ derefFuel resetAfterUndo 2 0 = some 0 := ⟨rfl, rfl⟩

theorem linking_back_into_an_acyclic_chain_breaks_acyclicity :
    let path := twoFree.write 1 (.alias 0)
    Acyclic path ∧ ¬Acyclic (path.write 0 (.alias 1)) := by
  dsimp only
  have vacant : Backwards twoFree := by
    intro slot target edge
    unfold Edge at edge
    by_cases below : slot < 2
    · simp [twoFree, Heap.read, Heap.allocate, Heap.empty, MarkedUndoLog.restore, below] at edge
    · exact False.elim (below (twoFree.read_bound edge))
  refine ⟨backwards_acyclic (write_backward_alias vacant (by decide) (by decide)), ?_⟩
  intro loop
  let next := (twoFree.write 1 (.alias 0)).write 0 (.alias 1)
  have invalidPair (slot : Nat) (visit : Acc (fun target source => Edge next source target) slot) :
      (∃ neighbor, Edge next slot neighbor ∧ Edge next neighbor slot) → False := by
    induction visit with
    | intro slot _ ih =>
      rintro ⟨neighbor, forward, backward⟩
      exact ih neighbor forward ⟨slot, backward, forward⟩
  exact invalidPair 0 (loop.apply 0) ⟨1, rfl, rfl⟩

end Examples

#print axioms deref_eventually_returns
#print axioms deref_total_on_live_heap
#print axioms deref_at_heap_top
#print axioms write_free_alias_preserves_acyclic
#print axioms linked_free_remains_backward
#print axioms resolves_shortcut_iff
#print axioms Examples.a_forward_link_dangles_if_its_undo_is_omitted
#print axioms Examples.correct_undo_also_makes_the_forward_link_safe
#print axioms Examples.linking_back_into_an_acyclic_chain_breaks_acyclicity

end Mettapedia.Machines.OrderedCellHeap
