module

public import Mettapedia.Logic.LP.GroundingSeparation
public import Mettapedia.Logic.LP.IndependentOutputUnification
public import Mettapedia.Logic.LP.TotalUnificationStructural
public import Mettapedia.Machines.StoreAndDemand.FirstCandidateScan
public import Mettapedia.Machines.TIsa.Derivation.FirstOrderTerms

/-!
# A closed continuation after an open occurrence match

Use the existing first-order solver on the equations for one selected
occurrence, with the occurrence's variables already freshened. Export
only the projected, fully solved observation word. The full answer
still belongs to the owner if a demanded observation is open.

This is the plain finite-term profile. Groundness does not discharge
dialect-specific readiness, effects or representation checks.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StoreAndDemand.FirstGroundCaptures

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.IndependentOutputUnification (solutions refinements)
open Mettapedia.Machines.TIsa.Derivation.FirstOrderTerms (instantiate instantiate_sound)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

variable {σ : LPSignature} [DecidableEq σ.vars]

/-- Read a word of terms without inventing values for any of its variables. -/
def closeWord : List (Term σ) → Option (List (GroundTerm σ))
  | [] => some []
  | term :: rest => do
      let value ← instantiate [] term
      let later ← closeWord rest
      pure (value :: later)

private theorem close_roundtrip (term : GroundTerm σ) :
    instantiate [] term.toTerm = some term := by
  induction term with
  | const _ => rfl
  | app _ _ ih => simp [GroundTerm.toTerm, instantiate, ih]

theorem closeWord_exact {terms : List (Term σ)} {values : List (GroundTerm σ)} :
    closeWord terms = some values ↔ values.map GroundTerm.toTerm = terms := by
  constructor
  · intro closed
    induction terms generalizing values with
    | nil => simpa [closeWord] using congrArg (Option.map (List.map GroundTerm.toTerm)) closed.symm
    | cons term rest ih =>
      obtain ⟨value, read, tail⟩ := Option.bind_eq_some_iff.mp closed
      obtain ⟨later, readRest, equal⟩ := Option.bind_eq_some_iff.mp tail
      change some (value :: later) = some values at equal
      obtain rfl := Option.some.inj equal
      have same := instantiate_sound [] (Subst.id σ)
        (fun _ _ absent => False.elim (List.not_mem_nil absent)) term value read
      simp only [Subst.applyTerm_id] at same
      rw [List.map_cons, same, ih readRest]
  · rintro rfl
    induction values with
    | nil => rfl
    | cons value rest ih => simp [closeWord, close_roundtrip, ih]

inductive Decline
  | openCapture
  deriving DecidableEq

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Inconsistency skips the occurrence. A solved but open capture doesn't. -/
def read (observations : List (Term σ)) (problem : List (Term σ × Term σ)) :
    Except Decline (Option (List (GroundTerm σ))) :=
  match unifyTotal problem with
  | none => .ok none
  | some θ =>
    match closeWord (observations.map θ.applyTerm) with
    | none => .error .openCapture
    | some values => .ok (some values)

theorem no_match_iff (observations : List (Term σ)) (problem : List (Term σ × Term σ)) :
    read observations problem = .ok none ↔ ¬ ∃ θ, Unifies θ problem := by
  rw [← unifyTotal_none_iff_not_unifiable]
  cases solved : unifyTotal problem with
  | none => simp [read, solved]
  | some θ =>
    cases closed : closeWord (observations.map θ.applyTerm) <;> simp [read, solved, closed]

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem closed_refinements (θ : Subst σ) (observations : List (Term σ))
    (values : List (GroundTerm σ)) (captured : values.map GroundTerm.toTerm =
      observations.map θ.applyTerm) :
    refinements θ observations = {values.map GroundTerm.toTerm} := by
  ext visible
  change (∃ later : Subst σ, visible = observations.map (later.comp θ).applyTerm) ↔
    visible = values.map GroundTerm.toTerm
  have fixes (later : Subst σ) :
      observations.map (later.comp θ).applyTerm = values.map GroundTerm.toTerm := by
    calc
      _ = (observations.map θ.applyTerm).map later.applyTerm := by
        rw [List.map_map]
        exact List.map_congr_left fun term _ => Subst.applyTerm_comp later θ term
      _ = _ := by
        rw [← captured, List.map_map]
        exact List.map_congr_left fun term _ =>
          FirstOrder.ground_fixed later term.toTerm term.toTerm_isGround
  constructor
  · rintro ⟨later, rfl⟩
    exact fixes later
  · rintro rfl
    exact ⟨Subst.id σ, (fixes _).symm⟩

/-- The observer may forget the private solver frame precisely when the
solution family on its ordered observations is one ground word. -/
theorem published_iff (observations : List (Term σ)) (problem : List (Term σ × Term σ))
    (values : List (GroundTerm σ)) :
    read observations problem = .ok (some values) ↔
      solutions problem observations = {values.map GroundTerm.toTerm} := by
  cases solved : unifyTotal problem with
  | none =>
    have no := (unifyTotal_none_iff_not_unifiable problem).mp solved
    constructor
    · simp [read, solved]
    · intro same
      have member : values.map GroundTerm.toTerm ∈ solutions problem observations := by
        rw [same]
        rfl
      obtain ⟨θ, ok, _⟩ := member
      exact (no ⟨θ, ok⟩).elim
  | some θ =>
    have exactFamily := IndependentOutputUnification.total_refinements_exact
      problem θ solved observations
    constructor
    · intro accepted
      have close : closeWord (observations.map θ.applyTerm) = some values := by
        cases closed : closeWord (observations.map θ.applyTerm) with
        | none => simp [read, solved, closed] at accepted
        | some projected => simpa [read, solved, closed] using accepted
      rw [← exactFamily]
      exact closed_refinements θ observations values (closeWord_exact.mp close)
    · intro same
      have principal : observations.map θ.applyTerm ∈ solutions problem observations :=
        ⟨θ, unifyTotal_sound problem θ solved, rfl⟩
      rw [same] at principal
      have captured : values.map GroundTerm.toTerm = observations.map θ.applyTerm := principal.symm
      simp [read, solved, closeWord_exact.mpr captured]

theorem open_capture_iff (observations : List (Term σ)) (problem : List (Term σ × Term σ)) :
    read observations problem = .error .openCapture ↔
      (∃ θ, Unifies θ problem) ∧
      ∀ values : List (GroundTerm σ),
        solutions problem observations ≠ {values.map GroundTerm.toTerm} := by
  constructor
  · intro refused
    refine ⟨?_, ?_⟩
    · by_contra no
      have mismatch := (no_match_iff observations problem).mpr no
      rw [refused] at mismatch
      cases mismatch
    · intro values singleton
      have mismatch := (published_iff observations problem values).mpr singleton
      rw [refused] at mismatch
      cases mismatch
  · rintro ⟨solvable, unsettled⟩
    cases result : read observations problem with
    | error why => cases why; rfl
    | ok taken =>
      cases taken with
      | none => exact ((no_match_iff observations problem).mp result solvable).elim
      | some values =>
        exact (unsettled values ((published_iff observations problem values).mp result)).elim

/-- In a nondegenerate Herbrand signature, an open demanded capture does
not merely lack a codec. Two actual ground refinements can give different
observation words. Picking either in place of the open answer is unsound. -/
theorem open_has_distinct_ground_refinements (observations : List (Term σ))
    (problem : List (Term σ × Term σ)) {a b : GroundTerm σ} (distinct : a ≠ b)
    (openAnswer : read observations problem = .error .openCapture) :
    ∃ left right : List (GroundTerm σ), left ≠ right ∧
      left.map GroundTerm.toTerm ∈ solutions problem observations ∧
      right.map GroundTerm.toTerm ∈ solutions problem observations := by
  classical
  cases solved : unifyTotal problem with
  | none => simp [read, solved] at openAnswer
  | some θ =>
    let projected := observations.map θ.applyTerm
    let ground (g : Grounding σ) := projected.map g.groundTerm
    have realized (g : Grounding σ) :
        (ground g).map GroundTerm.toTerm ∈ solutions problem observations := by
      refine ⟨g.toSubst.comp θ, IndependentOutputUnification.unifies_refinement problem θ _
        (unifyTotal_sound problem θ solved), ?_⟩
      simp only [ground, projected, List.map_map]
      apply List.map_congr_left
      intro t _
      exact (Grounding.groundTerm_toTerm g (θ.applyTerm t)).trans
        (Subst.applyTerm_comp g.toSubst θ t).symm
    by_cases separates : ∃ g h : Grounding σ, ground g ≠ ground h
    · obtain ⟨g, h, apart⟩ := separates
      exact ⟨ground g, ground h, apart, realized g, realized h⟩
    · let default := Grounding.constant a
      have fixed (g : Grounding σ) (value : GroundTerm σ) :
          g.groundTerm value.toTerm = value :=
        GroundTerm.toTerm_injective <| (Grounding.groundTerm_toTerm g value.toTerm).trans
          (FirstOrder.ground_fixed _ _ value.toTerm_isGround)
      have same (g : Grounding σ) : ground default = ground g := by
        by_contra apart
        exact separates ⟨default, g, apart⟩
      have closed : (ground default).map GroundTerm.toTerm = projected := by
        simp only [ground, List.map_map]
        conv_rhs => rw [← List.map_id (l := projected)]
        apply List.map_congr_left
        intro t inside
        apply Grounding.eq_of_groundTerm_eq distinct
        intro g
        change g.groundTerm (default.groundTerm t).toTerm = g.groundTerm t
        rw [fixed]
        exact (List.map_inj_left.mp (same g)) t inside
      have accepted : read observations problem = .ok (some (ground default)) := by
        simp [read, solved, closeWord_exact.mpr closed, projected]
      rw [openAnswer] at accepted
      cases accepted

theorem scan_skips_only_inconsistent
    {Slot Answer Event : Type} (catalog : Slot → List (Term σ × Term σ))
    (observations : List (Term σ)) (source : List (List (Term σ × Term σ)))
    (frontier : List Slot) (keep : List (Term σ × Term σ) → Bool)
    (exactWord : frontier.map catalog = source.filter keep)
    (negative : ∀ problem ∈ source, keep problem = false → ¬ ∃ θ, Unifies θ problem)
    (receive : List (GroundTerm σ) → List (FirstContinuation.Signal Answer Event Decline)) :
    FirstCandidateScan.scan catalog (read observations) receive frontier =
      FirstContinuation.run receive (FirstCandidateScan.offered (read observations) source) :=
  FirstCandidateScan.ordered_index_decision catalog (read observations) receive frontier keep source
    exactWord fun problem member pruned =>
      (no_match_iff observations problem).mpr (negative problem member pruned)

namespace Controls

abbrev sample : LPSignature where
  vars := Nat
  constants := Bool
  functionSymbols := Empty
  functionArity := nofun
  relationSymbols := Empty
  relationArity := nofun

def resolved : List (Term sample × Term sample) :=
  [(.var 1, .var 2), (.var 2, .const true)]

def conflict : List (Term sample × Term sample) :=
  resolved ++ [(.var 1, .const false)]

theorem a_shared_open_part_can_supply_two_closed_captures :
    read (σ := sample) [.var 1, .var 1] resolved = .ok (some [.const true, .const true]) := by
  simp only [read, ← unifyTotalStructural_eq_unifyTotal]
  rfl

theorem closing_an_unobserved_slot_is_unnecessary :
    read (σ := sample) [.var 1] resolved = .ok (some [.const true]) ∧
    read (σ := sample) [.var 1, .var 3] resolved = .error .openCapture := by
  simp only [read, ← unifyTotalStructural_eq_unifyTotal]
  exact ⟨rfl, rfl⟩

theorem wrong_alias_refutes_but_a_live_alias_refuses :
    read (σ := sample) [.var 1] conflict = .ok none ∧
    read (σ := sample) [.var 1] [(.var 1, .var 2)] = .error .openCapture := by
  simp only [read, ← unifyTotalStructural_eq_unifyTotal]
  exact ⟨rfl, rfl⟩

end Controls
end Mettapedia.Machines.StoreAndDemand.FirstGroundCaptures
