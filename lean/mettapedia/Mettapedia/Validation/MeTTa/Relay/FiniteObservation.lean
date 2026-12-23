module

public import Mettapedia.SetTheory.Hyperuniverse.FrontierRepresentation
public import Mettapedia.SetTheory.Profiles.ProfileGraphReadoutPresentations

/-!
# Verifying the finite observation of a pointed graph

Match successors in both directions. No assumption on how the sender
numbered the original vertices, eliminated duplicate occurrences, or
shared the observations of subgraphs is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.FiniteObservation

open Mettapedia.SetTheory.Hyperuniverse Frontier
open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open TopologicalSpace

variable (p : Checked)

def Matches : ℕ → Node p → Diagram → ℕ → Prop
  | 0, _, _, i => i = 0
  | n+1, x, d, i =>
    (∀ y, edge p x y → ∃ j ∈ atRow d i, Matches n y d.tail j) ∧
    (∀ j ∈ atRow d i, ∃ y, edge p x y ∧ Matches n y d.tail j)

instance matchesDec (n : ℕ) (x : Node p) (d : Diagram) (i : ℕ) :
    Decidable (Matches p n x d i) := by
  induction n generalizing x d i with
  | zero => rw [Matches]; infer_instance
  | succ n ih =>
    rw [Matches]
    let _ := ih
    infer_instance

theorem match_iff (n : ℕ) (x : Node p) {d : Diagram} {xs : List ℕ}
    (h : Canonical n xs d) {i : ℕ} (hi : i ∈ xs) :
    Matches p n x d i ↔ shadowAt (HSet.decorate (edge p) x) n = read n d i := by
  induction n generalizing x d xs i with
  | zero =>
    rw [Canonical] at h
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => h.2 _ hi⟩
  | succ n ih =>
    rw [Matches]
    constructor
    · rintro ⟨forward,backward⟩
      apply Compacts.ext
      ext t
      rw [mem_shadowAt,mem_read]
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨y,hy,rfl⟩ := HSet.mem_decorate.mp ha
        obtain ⟨j,hj,m⟩ := forward y hy
        exact ⟨j,hj,((ih y h.deeper (h.below hi hj)).mp m).symm⟩
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨y,hy,m⟩ := backward j hj
        exact ⟨_,HSet.mem_decorate.mpr ⟨y,hy,rfl⟩,(ih y h.deeper (h.below hi hj)).mp m⟩
    · intro eq
      constructor
      · intro y hy
        have mem : shadowAt (HSet.decorate (edge p) y) n ∈
            (shadowAt (HSet.decorate (edge p) x) (n+1) : Set (Stage n)) :=
          mem_shadowAt.mpr ⟨_,HSet.mem_decorate.mpr ⟨y,hy,rfl⟩,rfl⟩
        rw [eq,mem_read] at mem
        obtain ⟨j,hj,e⟩ := mem
        exact ⟨j,hj,(ih y h.deeper (h.below hi hj)).mpr e.symm⟩
      · intro j hj
        have mem : read n d.tail j ∈ (read (n+1) d i : Set (Stage n)) :=
          mem_read.mpr ⟨j,hj,rfl⟩
        rw [← eq,mem_shadowAt] at mem
        obtain ⟨a,ha,e⟩ := mem
        obtain ⟨y,hy,rfl⟩ := HSet.mem_decorate.mp ha
        exact ⟨y,hy,(ih y h.deeper (h.below hi hj)).mpr e⟩

def accept (n : ℕ) (d : Diagram) : Bool :=
  decide (Canonical n [0] d ∧ Matches p n (root p) d 0)

theorem accept_iff (n : ℕ) (d : Diagram) :
    accept p n d = true ↔ Canonical n [0] d ∧ shadowAt (material p) n = read n d 0 := by
  rw [accept,decide_eq_true_eq]
  exact and_congr_right fun h => match_iff p n (root p) h List.mem_cons_self

variable {p} {n : ℕ} {d e : Diagram}

/-- For accepted reports, equality of the actual messages is exactly
equality of the stage projections, even across different source graphs. -/
theorem report_eq_iff {q : Checked} (left : accept p n d = true) (right : accept q n e = true) :
    d = e ↔ shadowAt (material p) n = shadowAt (material q) n := by
  obtain ⟨hl,el⟩ := (accept_iff ..).mp left
  obtain ⟨hr,er⟩ := (accept_iff ..).mp right
  rw [el,er,read_eq_iff hl hr]

theorem retained {q : Checked} (ok : accept p n d = true) :
    accept q n d = true ↔ shadowAt (material p) n = shadowAt (material q) n := by
  obtain ⟨hl,el⟩ := (accept_iff ..).mp ok
  rw [accept_iff,and_iff_right hl,el,eq_comm]

theorem unique_report (p : Checked) (n : ℕ) : ∃! d, accept p n d = true := by
  obtain ⟨d,h,e⟩ := represents n (shadowAt (material p) n)
  have ok := (accept_iff p n d).mpr ⟨h,e.symm⟩
  exact ⟨d,ok,fun _ other => (report_eq_iff other ok).mpr rfl⟩

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations.Controls

theorem controls :
    accept loop 1 [[[0]]] = true ∧ accept chain 1 [[[0]]] = true ∧
    accept loop 2 [[[0]],[[0]]] = true ∧ accept chain 2 [[[0]],[[0]]] = false ∧
    accept duplicate 2 [[[0]],[[]]] = true ∧ accept chain 2 [[[0,0]],[[]]] = false ∧
    accept chain 2 [[[0]],[[],[0]]] = false := by
  decide +kernel

end Mettapedia.Validation.MeTTa.Relay.FiniteObservation
