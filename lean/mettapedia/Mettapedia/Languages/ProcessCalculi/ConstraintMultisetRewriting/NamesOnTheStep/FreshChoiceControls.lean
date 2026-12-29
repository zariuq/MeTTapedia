module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.IssuedNamesRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.ContextualCode

/-!
# Controls for protected regions and fresh choice

The ground calculus separates an issued handle from a held handle.
The higher-order controls contrast canonical opening with an ignored
argument and exhibit a raw order test on two present rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
set_option backward.isDefEq.respectTransparency false

namespace IssuingControls

abbrev writeZero := makeA (.name 0) 0

theorem writes_zero : 0 ∈ naming.firing (s := empty.1) writeZero :=
  mem_firingNames.mpr (Or.inr (Or.inr (Or.inr ⟨_, List.mem_singleton_self _, by simp [factA]⟩)))

theorem no_live (n : ℕ) : n ∉ naming.state empty.1 := by
  simp [naming, firstOrderMentions, configurationNames, empty]

/-- Outside the region a literal can be written at an empty ledger. -/
theorem region_boundary (R : Set ℕ) :
    (withLedger base (Issues (region naming R))).Admits (s := empty) (writeZero, []) ↔ 0 ∉ R := by
  constructor
  · intro ok h
    have := ok.2.2.2 ⟨writes_zero,h⟩
    simp [empty] at this
  · intro unprotected
    refine ⟨fo04a1.1, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, ?_⟩
    intro n h
    have eq : n = 0 := by simpa using makeA_writes h.1
    exact (unprotected (eq ▸ h.2)).elim

/-- Two stores carry exactly the same data. The old policy admits a
write justified only by a dead ledger entry in one and refuses it in the other. -/
theorem forgotten_entry :
    (withLedger base (Issues naming)).Admits (s := (empty.1, {0})) (writeZero, []) ∧
    ¬ (withLedger base (Issues naming)).Admits (s := empty) (writeZero, []) := by
  constructor
  · refine ⟨fo04a1.1, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, ?_⟩
    intro n h
    exact Or.inl (show n = 0 by simpa using makeA_writes h)
  · intro h
    have := h.2.2.2 writes_zero
    simp [empty] at this

/-- A retained reply right changes the answer even with an unchanged ledger. -/
theorem retained_right (keep : Set ℕ) :
    (withLedger base (WritesHeld naming keep)).Admits (s := (empty.1, {0})) (writeZero, []) ↔
      0 ∈ keep := by
  constructor
  · intro h
    rcases h.2.2.2 writes_zero with (live | kept) | new
    · exact (no_live 0 live).elim
    · exact kept
    · exact (List.not_mem_nil new).elim
  · intro kept
    refine ⟨fo04a1.1, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, ?_⟩
    intro n h
    have eq : n = 0 := by simpa using makeA_writes h
    exact Or.inl (Or.inr (eq.symm ▸ kept))

/-- The issued name was absent at issue. A subsequent literal writer
can nevertheless take the same name without receiving any message. -/
theorem search_does_not_confer_exclusivity :
    0 ∉ naming.state empty.1 ∧ is04.Admits (s := empty) (issue 0 0, [0]) ∧
    is04.Admits (s := is04.result (s := empty) _ is04a1) (writeZero, []) :=
  ⟨no_live _, is04a1, is04p⟩

#print axioms region_boundary
#print axioms forgotten_entry
#print axioms retained_right
#print axioms search_does_not_confer_exclusivity

end IssuingControls

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open RuleSyntax
open Interface.Frames (Frame contextual)
open RuleSyntax.Contextual (Terms declarations canonicalOpening weakenNames)

namespace RigidNames.Controls

inductive Op where
  | answer
  | await
  | pair

abbrev guest : Signature where
  Srt := Unit
  Op _ := Op
  arity
    | .answer => []
    | .await => [([()], ())]
    | .pair => [([], ()), ([], ())]

abbrev sig := withAtoms (S := guest) () ℕ
abbrev ctx := contextual sig
abbrev decl := declarations sig
abbrev closed : Frame sig := ⟨Empty, Empty.elim⟩
abbrev blank : State (Terms sig) ℕ :=
  ⟨closed, [], ∅, fun _ => observe (Γ := []) (sort := ()) (.op (.inl (.inl Op.answer)) .nil)⟩

def row (a : Frame sig) (n : ℕ) : Terms sig a := observe (atom (Γ := []) n)
def pairState : State (Terms sig) ℕ := ⟨closed, [], {0, 1}, row closed⟩

/-- Selecting a row by the numerical order of atoms breaks equivariance. -/
abbrev firstIsSmaller (s : State (Terms sig) ℕ) : Prop :=
  ((atoms (s.label 0).2.2).head?).getD 0 < ((atoms (s.label 1).2.2).head?).getD 0

theorem raw_order :
    Related (Equiv.swap 0 1) pairState (onState (Equiv.swap 0 1) pairState) ∧
    firstIsSmaller pairState ∧ ¬ firstIsSmaller (onState (Equiv.swap 0 1) pairState) :=
  ⟨⟨_, _, ⟨List.Perm.refl _, fun _ _ => rfl⟩, rfl⟩, by decide, by decide⟩

/-- The hidden argument of the unary unknown is an actual rigid
constant. A solution may ignore that argument completely. -/
abbrev nullary : Frame sig := ⟨Unit, fun _ => ([], ())⟩
abbrev unary : Frame sig := ⟨Unit, fun _ => ([()], ())⟩
abbrev extended := Contextual.extend sig closed unary

abbrev original : Rule (Terms sig) :=
  ⟨nullary, ⟨[], [], [], [], [observe (generator nullary.arity ())]⟩, []⟩

abbrev one := ({original} : Program (Terms sig))
def hidden : Assignment nullary.arity extended.arity :=
  fun _ => .op (.inr (.mk (.inr ()))) (.cons (atom 7) .nil)
abbrev forged : Firing ℕ decl one blank.frame :=
  ⟨original, Program.singletonOccurrence _, unary, hidden, ⟨[], [], [0]⟩, []⟩

def ignore {b : Frame sig} (h : Assignment nullary.arity b.arity) :
    Assignment extended.arity b.arity
  | .inl x => nomatch x
  | .inr _ => weaken (h ())

theorem ignored {b : Frame sig} (h : Assignment nullary.arity b.arity) :
    instantiate (ignore h) (hidden ()) = h () := by
  change Mettapedia.OSLF.Binding.bind
    (argsToSub (S := signature sig b.arity) (bs := [()]) (Γ := []) (Args.cons (atom (a := b) (Γ := []) 7) Args.nil)) (weaken (h ())) = h ()
  rw [weaken, bind_rename]
  have same : (fun k (x : Var ([] : Ctx sig) k) =>
      argsToSub (S := signature sig b.arity) (bs := [()]) (Γ := []) (Args.cons (atom (a := b) (Γ := []) 7) Args.nil) k (.succ x)) =
      (fun k (x : Var ([] : Ctx sig) k) => Term.var (S := signature sig b.arity) x) := by
    funext k x
    cases x
  rw [same, bind_id]

theorem fresh_forged : forged.Fresh ctx blank := by
  intro b g h
  refine ⟨ignore h, ?_, ?_⟩
  · intro t h
    simp [State.Mentions, blank] at h
  · intro t hmem
    have only : t ∈ [observe (generator nullary.arity ())] := hmem
    obtain rfl := List.mem_singleton.mp only
    change instantiateObservation (ignore h)
      (instantiateObservation hidden (observe (generator nullary.arity ()))) =
      instantiateObservation h (observe (generator nullary.arity ()))
    rw [instantiateObservation_observe, instantiate_generator,
      instantiateObservation_observe, ignored, instantiateObservation_observe, instantiate_generator]

theorem forged_admitted : forged.Admits ctx blank := by
  refine ⟨⟨fresh_forged, List.nodup_nil, List.nodup_singleton _, rfl, rfl, rfl, rfl⟩, ?_,
    ⟨extended, generator extended.arity, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Selection.commit]
  · intro _ h
    exact (List.not_mem_nil h).elim
  · intro _ _ _
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem original_clean : text original = ∅ := by
  ext n
  constructor
  · rintro ⟨t, h, found⟩
    have only : t ∈ [observe (generator nullary.arity ())] := h
    obtain rfl := List.mem_singleton.mp only
    exact (List.not_mem_nil (a := n) found).elim
  · intro h
    cases h

theorem forged_writes : 7 ∈ written forged :=
  ⟨_, List.mem_singleton_self _, by change 7 ∈ [7]; exact List.mem_cons_self⟩

/-- Semantic freshness of an opening and clean rule text do not imply
the write condition. This uses the real admission and a live output row. -/
theorem fresh_does_not_imply_held :
    text forged.rule = ∅ ∧ forged.Admits ctx blank ∧ 7 ∈ live (forged.result ctx blank) ∧
    ¬ (withLedger (step ctx ℕ decl one).toStep (WritesHeld (naming ℕ one) ∅)).Admits
      (s := (blank, ∅)) (forged, []) := by
  refine ⟨original_clean, forged_admitted, ⟨_, Or.inr (Or.inr ⟨0, ?_, rfl⟩),
    by change 7 ∈ [7]; exact List.mem_cons_self⟩, ?_⟩
  · exact MeTTaCalculus.OccurrenceCommits.mem_fire.mpr (Or.inr (by decide))
  · intro ok
    have h : 7 ∈ live blank ∪ (∅ : Set ℕ) ∪ {n | n ∈ ([] : List ℕ)} := ok.2.2.2 forged_writes
    simp [live, State.Mentions, blank] at h

#print axioms raw_order
#print axioms fresh_does_not_imply_held

end RigidNames.Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
