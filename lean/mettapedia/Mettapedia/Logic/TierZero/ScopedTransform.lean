module

public import Mettapedia.Logic.TierZero.ScopedFlat
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.IndexedOccurrences

/-! # Finite scoped specializations run as ordinary Transform firings

A row reads its premise occurrences and produces one conclusion. Contexts are
part of each judgment value. The store uses the Transform occurrence model with
a fresh index for every produced value. Runtime selection can choose any matching
occurrences, including the same surviving occurrence for repeated reads. The
installation is fixed throughout a run. Observing a label forgets the particular
proof and schedule that produced it.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Physical
open Mettapedia.Logic.TierZero
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels)
open IndexedOccurrences (Occurrence label)
universe u
variable {J : Type u} [DecidableEq J]

abbrev Store (J : Type u) := Configuration J (Occurrence J)
def bag (s : Store J) : Multiset J := labels label s.present
def firing (ps : List J) (c : J) : RuleInstance J := ⟨[],ps,[],[],[c]⟩

/-- Exact enabling condition and observable effect of one compiled instruction. -/
theorem one_firing (s : Store J) (consistent : (GroundAtomEffects.action J).Consistent s.equations)
    (ps : List J) (c : J) (out : Multiset J) :
    (∃ t, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action J) label (firing ps c) s t ∧ bag t = out) ↔
      (∀ j ∈ ps, j ∈ bag s) ∧ out = bag s + {c} := by
  refine (GroundAtomEffects.step_exists_iff label s (firing ps c) consistent IndexedOccurrences.supply out).trans ?_
  have allows : GroundAtomEffects.Admits (firing ps c) (bag s) ↔ ∀ j ∈ ps, j ∈ bag s := by
    constructor
    · exact fun h j m => by simpa [firing] using h.reads j m
    · intro h
      constructor
      · simp [firing]
      · intro j m; simpa [firing] using h j m
      · intro a m; cases m
      · intro x m; cases m
  change (GroundAtomEffects.Admits _ (bag s) ∧ _) ↔ _
  rw [allows]
  simp [GroundAtomEffects.output,firing,bag]

def Installed (rows : Flat.Image J) (s t : Store J) : Prop :=
  ∃ ps c, some (ps,c) ∈ rows ∧ Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action J) label (firing ps c) s t

abbrev Runs (rows : Flat.Image J) := Relation.ReflTransGen (Installed rows)

private theorem effect {rows : Flat.Image J} {s t : Store J} (one : Installed rows s t) :
    ∃ ps c, some (ps,c) ∈ rows ∧ (∀ j ∈ ps, j ∈ bag s) ∧ bag t = bag s + {c} := by
  obtain ⟨ps,c,member,pick,valid,rfl⟩ := one
  have allowed := GroundAtomEffects.admits_of_valid valid
  refine ⟨ps,c,member,fun j m => ?_,?_⟩
  · simpa [firing,bag] using allowed.reads j m
  · simpa [GroundAtomEffects.output,firing,bag] using GroundAtomEffects.output_of_valid valid

private theorem kept {rows : Flat.Image J} {s t : Store J} (run : Runs rows s t) :
    ∀ j ∈ bag s, j ∈ bag t := by
  induction run with
  | refl => exact fun _ h => h
  | tail _ step ih =>
    obtain ⟨_,_,_,_,eq⟩ := effect step
    exact fun j m => eq ▸ Multiset.mem_add.mpr (.inl (ih j m))

private theorem consistent_after {rows : Flat.Image J} {s t : Store J} (run : Runs rows s t)
    (h : (GroundAtomEffects.action J).Consistent s.equations) :
    (GroundAtomEffects.action J).Consistent t.equations := by
  cases run with
  | refl => exact h
  | tail _ step => obtain ⟨_,_,_,f⟩ := step; exact f.consistent

private def Can (rows : Flat.Image J) (lib : List J) (j : J) := ∀ s : Store J,
  (GroundAtomEffects.action J).Consistent s.equations → (∀ x ∈ lib, x ∈ bag s) →
  ∃ t, Runs rows s t ∧ j ∈ bag t

private theorem collect {rows : Flat.Image J} {lib : List J} (ps : List J)
    (can : ∀ j ∈ ps, Can rows lib j) (s : Store J)
    (consistent : (GroundAtomEffects.action J).Consistent s.equations) (inputs : ∀ j ∈ lib, j ∈ bag s) :
    ∃ t, Runs rows s t ∧ ∀ j ∈ ps, j ∈ bag t := by
  induction ps generalizing s with
  | nil => exact ⟨s,.refl,by simp⟩
  | cons p ps ih =>
    obtain ⟨mid,head,atMid⟩ := can p (by simp) s consistent inputs
    obtain ⟨t,tail,all⟩ := ih (fun q m => can q (List.mem_cons_of_mem _ m))
      mid (consistent_after head consistent) (fun j m => kept head j (inputs j m))
    refine ⟨t,head.trans tail,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl | m
    · exact kept tail j atMid
    · exact all j m

private theorem realizable (rows : Flat.Image J) (lib : List J) {j : J}
    (h : Derivable (Flat.machine rows) lib j) : Can rows lib j := by
  refine Derivable.rec (P := Flat.machine rows) (hyps := lib) (motive := fun q _ => Can rows lib q)
    (fun m s _ inputs => ⟨s,.refl,inputs _ m⟩) ?_ h
  rintro ⟨i⟩ _ ps c hit _ ih s ok inputs
  obtain ⟨mid,first,got⟩ := collect ps (fun q m => ih q m rfl) s ok inputs
  obtain ⟨t,f,eq⟩ := (one_firing mid (consistent_after first ok) ps c _).mpr ⟨got,rfl⟩
  change rows[i]?.join = some (ps,c) at hit
  cases row : rows[i]? with
  | none => simp [row] at hit
  | some entry =>
    have same : entry = some (ps,c) := by simpa [row] using hit
    subst entry
    exact ⟨t,first.tail ⟨ps,c,List.mem_of_getElem? row,f⟩,eq ▸ (by simp)⟩

private theorem all_derivable {rows : Flat.Image J} {s t : Store J} {lib : List J} (run : Runs rows s t)
    (initial : ∀ q ∈ bag s, Derivable (Flat.machine rows) lib q) :
    ∀ q ∈ bag t, Derivable (Flat.machine rows) lib q := by
  induction run with
  | refl => exact initial
  | tail _ one ih =>
    obtain ⟨ps,c,member,available,advance⟩ := effect one
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp member
    have row : (Flat.machine rows).inst (ULift.up i) PUnit.unit = some (ps,c) := by
      change rows[i]?.join = _; simp [atIndex]
    intro q m
    rw [advance,Multiset.mem_add] at m
    rcases m with old | produced
    · exact ih q old
    · obtain rfl := Multiset.mem_singleton.mp produced
      exact .rule row (fun j p _ => ih _ (available j p))

/-- The starting world represents the actual multiset of imports, including duplicates. -/
def Observes (rows : Flat.Image J) (lib : List J) (j : J) := ∃ initial : Finset (Occurrence J),
  labels label initial = (lib : Multiset J) ∧ ∃ t, Runs rows ⟨[],initial⟩ t ∧ j ∈ bag t

theorem observes_iff (rows : Flat.Image J) (lib : List J) (j : J) :
    Observes rows lib j ↔ Derivable (Flat.machine rows) lib j := by
  constructor
  · rintro ⟨initial,represented,t,run,found⟩
    apply all_derivable run _ j found
    intro q m
    change q ∈ labels label initial at m
    rw [represented] at m
    exact .hyp m
  · intro h
    obtain ⟨initial,represented⟩ := IndexedOccurrences.realize (lib : Multiset J)
    have ok : (GroundAtomEffects.action J).Consistent [] := ⟨(),by intro _ m; cases m⟩
    exact ⟨initial,represented,realizable rows lib h ⟨[],initial⟩ ok
      (fun q m => by change q ∈ labels label initial; rw [represented]; exact m)⟩

/-- For every scoped theory, its open judgments are exactly the observations of
finite installed specializations on the persistent, ground fragment of Transform. -/
theorem scoped_iff {T : Theory.{u}} [DecidableEq T.Decl] [DecidableEq T.J]
    (lib : List (Sequent T)) (s : Sequent T) :
    (∃ keys, Observes (Flat.install T keys) lib s) ↔ Derives T lib s := by
  constructor
  · rintro ⟨keys,h⟩
    exact Flat.installed_sound ((observes_iff _ _ _).mp h)
  · intro h
    obtain ⟨keys,tape,root,checked⟩ := (Flat.flat_iff lib s).mpr h
    exact ⟨keys,(observes_iff _ _ _).mpr (check_sound checked)⟩

end Mettapedia.Logic.TierZero.Scoped.Physical
