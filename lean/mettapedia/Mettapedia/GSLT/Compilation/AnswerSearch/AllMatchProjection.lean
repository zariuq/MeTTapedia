module

public import Mettapedia.GSLT.Compilation.AnswerSearch.AllMatches
public import Mathlib.Data.Multiset.Count

/-!
# Projection counts each successful selection

Each row holds the entire instantiated branch. It can include both
the selected item and the remainder, so correlations survive projection.
The source of the occurrence list must be complete at a fixed cut. An
unfinished enumeration gives no negative conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.AllMatches

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open Slot

variable {I A R : Type} [DecidableEq I]

def projectRows (payload : I → R) (state : Finset (Slot I)) : Multiset R :=
  (regionOf id state hit).val.bind fun s =>
    match s with
    | .row i => {payload i}
    | _ => 0

theorem projection_exact (xs : List I) (unique : xs.Nodup) (payload : I → R) :
    projectRows payload (ready xs) = (xs.map payload : List R) := by
  have asList : rows xs = (xs.map row).toFinset := by
    ext x; simp [rows]
  have noDup := unique.map (show Function.Injective (@Slot.row I) from fun _ _ h => Slot.row.inj h)
  rw [projectRows,all_rows,asList,List.toFinset_val,noDup.dedup,← Multiset.map_coe,
    Multiset.bind_map]
  exact (Multiset.bind_singleton _ payload).trans (Multiset.map_coe _ _)

/-- The first wave supplies all answers to the second, even for an
empty list and for repeated equal payloads. -/
theorem two_rounds (xs : List R) :
    let indices := List.finRange xs.length
    let first := batch indices
    let second := finish indices
    let after := fire {request} (amalgamate first)
    EveryEnabled id {request} first ∧
    EveryEnabled id after second ∧
    projectRows xs.get after = (xs : Multiset R) ∧
    fire after (amalgamate second) = {output} := by
  dsimp only
  rw [made,projection_exact _ (List.nodup_finRange _),List.map_get_finRange,retired]
  exact ⟨batch_enabled (List.nodup_finRange _),finish_enabled (List.nodup_finRange _),rfl,rfl⟩

/-- Serializing the seal ahead of the other readers disables them. -/
theorem too_early (i : I) : ¬ Enabled id (fire {request} (read (I := I) none)) (read (some i)) := by
  have empty : fire {request} (read (I := I) none) = ready [] := by
    ext s;cases s <;> simp [fire,read,ready,product,rows]
  rw [empty];exact closed [] (some i)

variable [DecidableEq A]

/-- A one-hole bag pattern, with a higher-order consumer of the bindings. -/
def picks (s : Multiset A) (next : A → Multiset A → R) : Multiset R :=
  s.map fun a => next a (s.erase a)

theorem picked_iff (s : Multiset A) (next : A → Multiset A → R) (v : R) :
    v ∈ picks s next ↔ ∃ a rest, s = a ::ₘ rest ∧ next a rest = v := by
  rw [picks,Multiset.mem_map]
  constructor
  · rintro ⟨a,mem,eq⟩
    exact ⟨a,s.erase a,(Multiset.cons_erase mem).symm,eq⟩
  · rintro ⟨a,rest,rfl,rfl⟩
    exact ⟨a,Multiset.mem_cons_self ..,by rw [Multiset.erase_cons_head]⟩

theorem size (s : Multiset A) (next : A → Multiset A → R) : (picks s next).card = s.card :=
  Multiset.card_map ..

theorem all_projections (xs : List A) (next : A → Multiset A → R) :
    let indices := List.finRange xs.length
    let complete := fire {request} (amalgamate (batch indices))
    projectRows (fun i => next (xs.get i) ((xs : Multiset A).erase (xs.get i))) complete =
      picks xs next := by
  dsimp only
  rw [made,projection_exact _ (List.nodup_finRange _),picks,Multiset.map_coe]
  have eq := List.map_get_finRange xs
  simpa only [List.map_map,Function.comp_def] using
    congrArg (fun ys : List A => (ys.map fun a => next a ((xs : Multiset A).erase a) : Multiset R)) eq

theorem no_success (s : Multiset A) (good : A → Prop) :
    (¬∃ x ∈ picks s (fun a _ => a), good x) ↔ ∀ x ∈ s, ¬good x := by
  simp [picks]

theorem another_match :
    let xs : Multiset Nat := {0,1,2}
    let good := fun n : Nat => n = 2
    (∃ x ∈ xs, ¬good x) ∧ ¬(∀ x ∈ xs, ¬good x) := by simp

end Mettapedia.GSLT.Compilation.AnswerSearch.AllMatches
