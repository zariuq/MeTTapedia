module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Changing the address of an adaptive read

A logical key identifies a read site. Two layouts interpret it as a
physical address, e.g. a name and a sampling epoch. We compare one fixed
program on every memory, observing the answer and logical read trace but
not physical addresses. Equal addresses suffice. They are not necessary:
a guard may already have established equality at distinct addresses.

Prefix coverage characterizes uniform correctness without requiring the
read sequence to be known in advance. With chronological access to an
ordered resource, coverage imposes a stronger restriction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

variable {K L V A : Type*}

theorem agrees_prefix (old current : K → V) (p : Program K V A) (xs : Reads K V)
    (initial : xs <+: (run old p).reads) (valid : Agrees current xs) :
    xs <+: (run current p).reads := by
  induction p generalizing xs with
  | pure => exact initial
  | read k next ih =>
    cases xs with
    | nil => exact List.nil_prefix
    | cons x tail =>
      simp only [run, List.cons_prefix_cons] at initial ⊢
      obtain ⟨rfl, rest⟩ := initial
      have head : current k = old k := valid _ (List.mem_cons_self ..)
      rw [head]
      exact ⟨rfl, ih (old k) tail rest (fun y hy => valid y (List.mem_cons_of_mem _ hy))⟩

namespace Retiming

/-- Each relocated request can already be answered from the observed
physical reads, including the current read itself. -/
def Covered (source target : K → L) (word : Reads K V) : Prop :=
  ∀ r ∈ word, ∃ s ∈ word, source s.1 = target r.1 ∧ s.2 = r.2

variable (p : Program K V A) (source target : K → L)

def Preserves : Prop :=
  ∀ memory : L → V, run (memory ∘ target) p = run (memory ∘ source) p

theorem preserves_iff [Nontrivial V] :
    Preserves p source target ↔
      ∀ memory : L → V, ∀ xs, xs <+: (run (memory ∘ source) p).reads → Covered source target xs := by
  classical
  constructor
  · intro same memory xs pre r hr
    have old : Agrees (memory ∘ source) xs := fun x hx =>
      run_agrees _ p x (pre.subset hx)
    have new : Agrees (memory ∘ target) xs := by
      rw [← same] at pre
      exact fun x hx => run_agrees _ p x (pre.subset hx)
    by_contra absent
    obtain ⟨alt, diff⟩ := exists_ne r.2
    let changed := Function.update memory (target r.1) alt
    have still : Agrees (changed ∘ source) xs := by
      intro s hs
      have ne : source s.1 ≠ target r.1 := by
        intro hit
        exact absent ⟨s, hs, hit, (old s hs).symm.trans
          ((congrArg memory hit).trans (new r hr))⟩
      simp only [Function.comp_apply, changed, Function.update_of_ne ne]
      exact old s hs
    have replay := agrees_prefix _ _ p xs pre still
    rw [← same] at replay
    have wrong := run_agrees (changed ∘ target) p r (replay.subset hr)
    exact diff (by simpa [changed] using wrong)
  · intro covered memory
    apply run_eq_of_agrees
    intro r hr
    obtain ⟨s,hs,eq,reply⟩ := covered memory _ (List.prefix_refl _) r hr
    exact (congrArg memory eq.symm).trans ((run_agrees _ p s hs).trans reply)

section Ordered

variable {Resource Time : Type*} [PartialOrder Time] [Nontrivial V]
  (resource : L → Resource) (date : L → Time)

/-- A different resource may use a different clock. Only repeated
reads of the same resource have to respect its order. -/
def Chronological : Prop :=
  ∀ memory : L → V, (run (memory ∘ source) p).reads.Pairwise fun r s =>
    resource (source r.1) = resource (source s.1) → date (source r.1) ≤ date (source s.1)

theorem no_later (kept : Preserves p source target)
    (same : ∀ k, resource (target k) = resource (source k))
    (ordered : Chronological p source resource date)
    (memory : L → V) (r : K × V) (read : r ∈ (run (memory ∘ source) p).reads) :
    date (target r.1) ≤ date (source r.1) := by
  obtain ⟨prior, rest, eq⟩ := List.append_of_mem read
  have pre : prior ++ [r] <+: (run (memory ∘ source) p).reads := by
    exact ⟨rest, by simp [eq]⟩
  have covered := (preserves_iff p source target).mp kept memory _ pre
  obtain ⟨s, hs, key, _⟩ := covered r (by simp)
  have order := ordered memory
  rw [eq, List.pairwise_append] at order
  rw [← key]
  rcases List.mem_append.mp hs with seen | last
  · exact order.2.2 s seen r (List.mem_cons_self ..) ((congrArg resource key).trans (same _))
  · rw [List.mem_singleton.mp last]

/-- Preserving the logical trace in both chronological layouts forces
the same date at every reachable read. Syntactically present but dead
reads need not agree. -/
theorem chronological_iff
    (same : ∀ k, resource (target k) = resource (source k))
    (identified : ∀ k, date (target k) = date (source k) → target k = source k)
    (left : Chronological p source resource date)
    (right : Chronological p target resource date) :
    Preserves p source target ↔
      ∀ memory : L → V, ∀ r ∈ (run (memory ∘ source) p).reads,
        date (target r.1) = date (source r.1) := by
  constructor
  · intro kept memory r read
    apply le_antisymm (no_later p source target resource date kept same left memory r read)
    exact no_later p target source resource date (fun h => (kept h).symm)
      (fun k => (same k).symm) right memory r (by rw [kept memory]; exact read)
  · intro aligned memory
    apply run_eq_of_agrees
    intro r read
    exact (congrArg memory (identified _ (aligned memory r read))).trans (run_agrees _ p r read)

end Ordered

namespace Controls

/-- Site 2 asks for a repeat. The two earlier reads are version 0
and version 1. One implementation consults version 1, the other
returns to version 0. -/
def repeatAt (version : ℕ) (site : ℕ) := if site = 2 then version else site

def reader (guarded : Bool) : Program ℕ Bool Bool :=
  .read 0 fun first => .read 1 fun second =>
    if guarded && first != second then .pure false else .read 2 .pure

theorem comparison_licenses_reuse :
    Preserves (reader true) (repeatAt 1) (repeatAt 0) := by
  intro memory
  by_cases eq : memory 0 = memory 1 <;> simp [reader, run, repeatAt, eq]

theorem moved_site_live :
    (run ((fun _ => true) ∘ repeatAt 1) (reader true)).reads =
      [(0,true),(1,true),(2,true)] ∧ repeatAt 1 2 ≠ repeatAt 0 2 := by decide

theorem no_comparison :
    ¬ Preserves (reader false) (repeatAt 1) (repeatAt 0) := by
  intro same
  have wrong := congrArg Observation.answer (same (fun n => n == 1))
  cases (show false = true from wrong)

end Controls

end Retiming
end Mettapedia.Machines.ReadOnlyQuery
