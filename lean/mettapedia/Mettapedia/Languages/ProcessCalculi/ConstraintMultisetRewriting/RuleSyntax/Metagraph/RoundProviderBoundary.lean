module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NativeProviderContracts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixWork

/-! # Branch-local prefix reads through the checked storage projection
The provider may reorder whole (identity, atom) pairs. Permuting atom
values without their occurrence correspondence is not sufficient. A
failed add invalidates the derived projection, not the authoritative
entry bag; future replay then falls back to the latter. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundProviderBoundary
open RoundPrefixView RoundPrefixReplay
open NativeProviderContracts.ProjectionMove
variable {I A Q S E : Type} [DecidableEq I] {width : Nat}

theorem observations (sem : Semantics I A Q S E) {base alt : Entries I A} (h : alt.Perm base)
    (s : S) (d : Delta I A) :
    observation sem s (materialize alt d) = observation sem s (materialize base d) := by
  funext q; unfold observation
  have kept := h.filter (fun x => decide (x.1 ∉ d.gone))
  have orig := (kept.filter (fun x => sem.test s q x.2)).map (fun x => ((Sum.inl x.1 : I ⊕ Nat),x.2))
  exact (orig.append_right _).length_eq

theorem staged_perm (sem : Semantics I A Q S E) (p : Provider A Q S width)
    {base alt : Entries I A} (same : alt.Perm base) (safe : Covered sem p base) :
    staged sem p alt = staged sem p base := by
  have altCover : Covered sem p alt := fun s q k req x hx hit => safe s q k req x (same.mem_iff.mp hx) hit
  have reads : indexed sem p alt (prepare p.key alt) = indexed sem p base (prepare p.key base) := by
    funext s d
    rw [indexed_exact sem p alt altCover,indexed_exact sem p base safe,observations sem same]
  have present : prefixPresent alt = prefixPresent base := by
    funext d i; unfold prefixPresent
    exact decide_eq_decide.mpr (and_congr_left (fun _ => (same.map Prod.fst).mem_iff))
  unfold staged; rw [reads,present]

theorem checked_replay (sem : Semantics I A Q S E) (p : Provider A Q S width)
    (base : Entries I A) (safe : Covered sem p base) (h : I × A → Nat)
    (proj : Projection (I × A)) (synced : Synced h proj base) :
    staged sem p (readSyncedRows proj base) = staged sem p base :=
  staged_perm sem p (readSyncedRows_perm h proj base synced) safe

/-- After an actual refusal, even a nonempty partly built projection is
ineligible. This conclusion needs no hash equality or soundness of any
subsequent add; it follows from the refused add and sticky invalidity. -/
theorem refused_falls_back (sem : Semantics I A Q S E) (p : Provider A Q S width)
    (base : Entries I A) (h : I × A → Nat) (add : AddOracle (I × A)) (proj : Projection (I × A))
    (pre suffix_ : Entries I A) (atom : I × A) (refused : (add (checkedMove h add proj pre).published atom).1 = false) :
    staged sem p (readSyncedRows (checkedMove h add proj (pre++atom::suffix_)) base) = staged sem p base := by
  rw [readSyncedRows,checkedMove_flags_refusal h add proj pre suffix_ atom refused]; rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundProviderBoundary
