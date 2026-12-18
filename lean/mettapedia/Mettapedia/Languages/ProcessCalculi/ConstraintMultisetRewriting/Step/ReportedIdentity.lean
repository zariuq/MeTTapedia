module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Observation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceComparison
public import Mettapedia.GSLT.Dynamics.SupportProfiles
public import Mettapedia.GraphTheory.Representation.InterpretedIncidence

/-!
# Indexing, private identities and replay of shared reports

For a fixed observer, preserving a witness after every deletion and
arbitrary permitted private renaming places an exact constraint on each
cited footprint. It does not generally require every name to escape.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Observation.ReportedIdentity

open RuleSyntax.Metagraph.OccurrenceComparison
open Mettapedia.GSLT.Dynamics.SupportProfiles

variable {O T D : Type} [DecidableEq O] (label : O → T) (E : Finset O)

def Closed (s : Finset O) :=
  ∀ x y, x ∉ E → y ∉ E → label x = label y → (x ∈ s ↔ y ∈ s)

theorem private_iff (s : Finset O) :
    (∀ π, PrivateRenaming label E π → ∀ o, π o ∈ s ↔ o ∈ s) ↔ Closed label E s := by
  constructor
  · intro respect x y hx hy eq
    have allowed : PrivateRenaming label E (Equiv.swap x y) := by
      constructor
      · intro z
        by_cases h : z = x
        · subst z; simpa using eq.symm
        by_cases k : z = y
        · subst z; simpa using eq
        rw [Equiv.swap_apply_of_ne_of_ne h k]
      · intro z hz
        exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
          (by rintro rfl; contradiction)
    simpa using respect _ allowed y
  · intro closed π allowed o
    by_cases h : o ∈ E
    · rw [allowed.fixes o h]
    · have off : π o ∉ E := by
        intro hit
        exact h (π.injective (allowed.fixes _ hit) ▸ hit)
      exact closed _ _ off h (allowed.keeps _)

theorem recorded (client : Client O) (s : Finset O) (cited : s ⊆ client.evidence) :
    Closed label client.escaped s := by
  intro x y hx hy _
  exact iff_of_false (fun h => hx (client.evidence_escaped (cited h)))
    (fun h => hy (client.evidence_escaped (cited h)))

theorem withdrawals_iff (s : Finset O) :
    (∀ π, PrivateRenaming label E π → ∀ r : Finset O,
      Disjoint s (r.map π.toEmbedding) ↔ Disjoint s r) ↔ Closed label E s := by
  rw [← private_iff]
  constructor
  · intro test π ok x
    have h := test π ok {x}
    exact not_iff_not.mp (by simpa using h)
  · intro all π ok r
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · exact fun h x hx mem => h ((all π ok x).mpr hx)
        (Finset.mem_map.mpr ⟨x,mem,rfl⟩)
    · intro h x hx mem
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
      exact h ((all π ok y).mp hx) hy

theorem private_replay (uses : D → Finset O) (ds : List D)
    (closed : ∀ d ∈ ds, Closed label E (uses d)) {π : O ≃ O}
    (ok : PrivateRenaming label E π) (r : Finset O) :
    retain uses (r.map π.toEmbedding) ds = retain uses r ds := by
  apply List.filter_congr
  intro d h
  exact decide_eq_decide.mpr ((withdrawals_iff ..).mpr (closed d h) π ok r)

section Sharing

open Mettapedia.GraphTheory.Representation
open InterpretedIncidence PortIncidence

variable {I Q : Type} {N R E' : I → Type}
  (G : ∀ i, Metagraph.Rep (N i) (R i) (E' i))
  (L : SourceAmalgamation.Links (SourceAmalgamation.here Schema) (tables G))

/-- The selected observer need not be equality. Reuse its answer once
per shared node and replay it over the original ordered occurrences. -/
theorem scan_iff (test : Q → Item N → Bool) :
    (∃ via : Q → Reached G L → Bool,
      ∀ q (rows : List (Item N)), scan via q (key G L) rows = scan test q id rows) ↔
      ∀ q, Shared G L (test q) := by
  constructor
  · rintro ⟨via,ok⟩ q
    have same (x : Item N) : via q (key G L x) = test q x := by
      have h := ok q [x]
      cases a : via q (key G L x) <;> cases b : test q x <;> simp [scan,a,b] at h ⊢
    exact (shared_iff ..).mpr fun x y e =>
      (same x).symm.trans ((congrArg (via q) ((key_eq ..).mpr e)).trans (same y))
  · intro h
    choose via works using fun q => (h q).exists
    exact ⟨via,fun q _ => List.filter_congr (fun x _ => works q x)⟩

/-- Using a node identity as the entire comparison, rather than as
a cache key for one predicate, requires both directions. -/
theorem identity_iff [DecidableEq (Reached G L)] [DecidableEq T] (read : Item N → T) :
    (∀ x y, byId (fun x y => decide (read x = read y)) (key G L) (fun _ => true) x y =
      decide (read x = read y)) ↔
      Shared G L read ∧ ∀ x y, read x = read y → node G L x = node G L y := by
  rw [identity_exact, shared_iff]
  simp only [decide_eq_true_eq, key_eq, forall_const]
  exact ⟨fun h => ⟨fun x y => (h x y).mpr,fun x y => (h x y).mp⟩,
    fun ⟨safe,back⟩ x y => ⟨back x y,safe x y⟩⟩

end Sharing

namespace Controls

theorem private_group :
    Closed (fun _ : Bool => 0) ∅ {false,true} ∧
    ¬ Closed (fun _ : Bool => 0) ∅ {false} := by
  constructor
  · intro x y _ _ _
    cases x <;> cases y <;> simp
  · intro h
    have same := h false true (by simp) (by simp) rfl
    simp at same

open Mettapedia.GraphTheory.Representation.PortIncidence.Controls
open Mettapedia.GraphTheory.Representation.InterpretedIncidence

open Mettapedia.GraphTheory.Representation.InterpretedIncidence.Controls (Objects)

theorem shared_scan :
    (∃ via : Unit → Reached copies agree → Bool,
       ∀ q (rows : List (Item Objects)),
       scan via q (key copies agree) rows = scan (fun _ x => x.2) q id rows) ∧
    ¬ ∃ via : Unit → Reached copies agree → Bool,
       ∀ q (rows : List (Item Objects)),
       scan via q (key copies agree) rows = scan (fun _ x => x.1) q id rows := by
  exact ⟨(scan_iff ..).mpr (fun _ => Mettapedia.GraphTheory.Representation.InterpretedIncidence.Controls.content_shared),
    fun h => Mettapedia.GraphTheory.Representation.InterpretedIncidence.Controls.attribution_not_shared ((scan_iff ..).mp h ())⟩

end Controls
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Observation.ReportedIdentity
