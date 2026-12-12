module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.EncodingMorphism
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.BackwardNormalization

/-!
# Backward Admin Reflection (π→ρ, Derived Layer)

Packages backward reflection over the derived ρ-calculus layer for the π→ρ
encoding:

- encoded-image closure up to ρ structural congruence (`EncodedSC`)
- reflected witnesses for combined ν/seed/replicate administrative traces
- restriction-free (RF) one-step and multi-step derived reflection endpoints
- concrete and nontrivial canaries

## References

- R. Milner, J. Parrow, and D. Walker, *A Calculus of Mobile Processes, I & II*,
  Information and Computation 100(1):1–77, 1992.
- D. Sangiorgi and D. Walker, *The π-Calculus: A Theory of Mobile Processes*,
  Cambridge University Press, 2001.
- L. G. Meredith and M. Radestock, *A Reflective Higher-Order Calculus*,
  ENTCS 141(5):49–67, 2005.
- D. Sangiorgi, *Introduction to Bisimulation and Coinduction*,
  Cambridge University Press, 2011.
-/


@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.BackwardAdminReflection

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (closeFVar)
open Mettapedia.Languages.ProcessCalculi.PiCalculus
open Mettapedia.Languages.ProcessCalculi.PiCalculus.EncodingMorphism
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedRepNu

/-- Encoded image closed under ρ structural congruence. -/
def EncodedSC (n v : String) (p : Pattern) : Prop :=
  ∃ p0, EncodingMorphism.Encoded n v p0 ∧ RhoCalculus.StructuralCongruence p p0

/-- Any directly encoded term is in `EncodedSC`. -/
theorem encodedSC_of_encoded {n v : String} {p : Pattern}
    (h : EncodingMorphism.Encoded n v p) : EncodedSC n v p :=
  ⟨p, h, RhoCalculus.StructuralCongruence.refl _⟩

/-- Encoding outputs are in `EncodedSC`. -/
theorem encode_is_EncodedSC (P : Process) (n v : String) :
    EncodedSC n v (encode P n v) :=
  encodedSC_of_encoded (EncodingMorphism.encode_is_Encoded P n v)

/-- `EncodedSC` is stable under left structural congruence transport. -/
theorem EncodedSC.of_sc {n v : String} {p q : Pattern}
    (hp : EncodedSC n v p) (hsc : RhoCalculus.StructuralCongruence p q) :
    EncodedSC n v q := by
  rcases hp with ⟨p0, henc, hp0⟩
  exact ⟨p0, henc, RhoCalculus.StructuralCongruence.trans _ _ _
    (RhoCalculus.StructuralCongruence.symm _ _ hsc) hp0⟩

/-- Non-RF admin-layer sources used in π→ρ derived correspondence. -/
inductive AdminSource : Pattern → Prop where
  | nuListener (x : Name) (P : Process) (n v : String) (listenerBody : Pattern) :
      AdminSource
        (rhoPar (encode (.nu x P) n v) (.apply "PInput" [.fvar v, .lambda none listenerBody]))
  | seedListener (x z v s : String) (listenerBody : Pattern) :
      AdminSource
        (rhoPar (nameServer x z v s) (.apply "PInput" [.fvar z, .lambda none listenerBody]))
  | replicate (x y : Name) (P : Process) (n v : String) :
      AdminSource (encode (.replicate x y P) n v)

/-- Canonical admin targets paired with `AdminSource` terms. -/
inductive AdminCanonicalTarget : Pattern → Pattern → Prop where
  | nuListener (x : Name) (P : Process) (n v : String) (listenerBody : Pattern) :
      AdminCanonicalTarget
        (rhoPar (encode (.nu x P) n v) (.apply "PInput" [.fvar v, .lambda none listenerBody]))
        (.collection .hashBag
          [semanticCommSubst listenerBody (.fvar n),
           rhoInput (.fvar n) x (encode P (n ++ "_" ++ n) v)] none)
  | seedListener (x z v s : String) (listenerBody : Pattern) :
      AdminCanonicalTarget
        (rhoPar (nameServer x z v s) (.apply "PInput" [.fvar z, .lambda none listenerBody]))
        (.collection .hashBag
          [semanticCommSubst listenerBody (.apply "PDrop" [.fvar s]),
           rhoReplicate (nameServerBody x z v),
           dropOperation x] none)
  | replicate (x y : Name) (P : Process) (n v : String) :
      AdminCanonicalTarget
        (encode (.replicate x y P) n v)
        (rhoPar
          (rhoInput (piNameToRhoName x) y (encode P (n ++ "_rep") v))
          (encode (.replicate x y P) n v))

/-- Progress to the canonical administrative target at the specified observations. -/
abbrev AdminProgress (N : Finset String) (src : Pattern) : Prop :=
  ∃ tgt canon, Nonempty (src ⇝ᵈ* tgt) ∧ AdminCanonicalTarget src canon ∧
    WeakRestrictedBisimD N tgt canon

/-- A π step whose encoding matches the source and reflects a derived ρ trace. -/
abbrev ReflectedPiStep (N : Finset String) (src : Pattern) : Prop :=
  ∃ P Q n v tgt,
    RhoCalculus.StructuralCongruence src (encode P n v) ∧
    Nonempty (P ⇝ Q) ∧ Nonempty ((encode P n v) ⇝ᵈ* tgt) ∧
    WeakRestrictedBisimD N tgt (encode Q n v)

/-- Restrict the observation set while retaining the administrative trace and its target. -/
theorem AdminProgress.restrictObservations {N N' : Finset String} {src : Pattern}
    (h : AdminProgress N src) (hsub : N' ⊆ N) : AdminProgress N' src := by
  rcases h with ⟨tgt, canon, hstar, hcanon, hbisim⟩
  exact ⟨tgt, canon, hstar, hcanon, hbisim.mono hsub⟩

/-- Restrict the observation set while retaining the encoded source and both traces. -/
theorem ReflectedPiStep.restrictObservations {N N' : Finset String} {src : Pattern}
    (h : ReflectedPiStep N src) (hsub : N' ⊆ N) : ReflectedPiStep N' src := by
  rcases h with ⟨P, Q, n, v, tgt, hsrc, hpi, hstar, hbisim⟩
  exact ⟨P, Q, n, v, tgt, hsrc, hpi, hstar, hbisim.mono hsub⟩

/-- Decomposition into a derived head step and a tail, with a judgment at the head target. -/
abbrev DerivedTraceHead (src tgt : Pattern) (holdsAtHead : Pattern → Prop) : Prop :=
  ∃ mid, Nonempty (src ⇝ᵈ mid) ∧ Nonempty (mid ⇝ᵈ* tgt) ∧ holdsAtHead mid

theorem DerivedTraceHead.imp {src tgt : Pattern} {P Q : Pattern → Prop}
    (h : DerivedTraceHead src tgt P) (step : ∀ mid, P mid → Q mid) :
    DerivedTraceHead src tgt Q := by
  rcases h with ⟨mid, hhead, htail, hP⟩
  exact ⟨mid, hhead, htail, step mid hP⟩

/-- A reflexive trace has equal endpoints. A nonempty trace exposes the actual first step. -/
theorem DerivedTraceHead.eq_or_of_star {src tgt : Pattern} {P : Pattern → Prop}
    (h : Nonempty (src ⇝ᵈ* tgt)) (first : ∀ mid, Nonempty (src ⇝ᵈ mid) → P mid) :
    src = tgt ∨ DerivedTraceHead src tgt P := by
  rcases h with ⟨hs⟩
  cases hs with
  | refl => exact Or.inl rfl
  | step head tail => exact Or.inr ⟨_, ⟨head⟩, ⟨tail⟩, first _ ⟨head⟩⟩

/-- First backward theorem endpoint for non-RF admin sources:
derived progress to a canonical admin target up to derived weak bisimilarity. -/
theorem admin_source_forward_progress {N : Finset String} {src : Pattern}
    (hsrc : AdminSource src) :
    ∃ tgt canon, Nonempty (src ⇝ᵈ* tgt) ∧
      AdminCanonicalTarget src canon ∧
      tgt ≈ᵈ{N} canon := by
  cases hsrc with
  | nuListener x P n v listenerBody =>
      rcases forward_single_step_nu_listener_derived (N := N) x P n v listenerBody with
        ⟨tgt, hstep, hbisim⟩
      exact ⟨tgt, _, hstep, .nuListener x P n v listenerBody, hbisim⟩
  | seedListener x z v s listenerBody =>
      rcases forward_single_step_nameServer_listener_derived (N := N) x z v s listenerBody with
        ⟨tgt, hstep, hbisim⟩
      exact ⟨tgt, _, hstep, .seedListener x z v s listenerBody, hbisim⟩
  | replicate x y P n v =>
      rcases forward_single_step_replicate_derived (N := N) x y P n v with
        ⟨tgt, hstep, hbisim⟩
      exact ⟨tgt, _, hstep, .replicate x y P n v, hbisim⟩

/-- Weak backward reflection outcomes for non-RF admin sources. -/
inductive WeakBackwardOutcome (N : Finset String) (src : Pattern) : Prop where
  | adminProgress :
      (tgt : Pattern) →
      (canon : Pattern) →
      Nonempty (ReducesDerivedStar src tgt) →
      AdminCanonicalTarget src canon →
      WeakRestrictedBisimD N tgt canon →
      WeakBackwardOutcome N src
  | piStep :
      (P P' : Process) →
      (n v : String) →
      (tgt : Pattern) →
      RhoCalculus.StructuralCongruence src (encode P n v) →
      Nonempty (P ⇝ P') →
      Nonempty (ReducesDerivedStar (encode P n v) tgt) →
      WeakRestrictedBisimD N tgt (encode P' n v) →
      WeakBackwardOutcome N src

/-- Weak backward outcomes paired with an explicit disjointness condition
for a chosen seed-name set. -/
def WeakBackwardOutcomeFreshAt
    (N : Finset String) (src : Pattern) (seeds : Finset Name) : Prop :=
  Disjoint N seeds ∧ WeakBackwardOutcome N src

/-- Convenience alias for full-encode reserved-name freshness. -/
abbrev WeakBackwardOutcomeFresh (N : Finset String) (src : Pattern) : Prop :=
  WeakBackwardOutcomeFreshAt N src fullEncodeReservedNames

/-- Observation-set weakening for weak backward outcomes. -/
theorem WeakBackwardOutcome.mono {N N' : Finset String} {src : Pattern}
    (h : WeakBackwardOutcome N src) (hsub : N' ⊆ N) :
    WeakBackwardOutcome N' src := by
  cases h with
  | adminProgress tgt canon hstep hcanon hbisim =>
      exact .adminProgress tgt canon hstep hcanon (hbisim.mono hsub)
  | piStep P P' n v tgt hsrcSC hpi hstep hbisim =>
      exact .piStep P P' n v tgt hsrcSC hpi hstep (hbisim.mono hsub)

private theorem WeakBackwardOutcome.of_adminProgress {N : Finset String} {src : Pattern}
    (h : AdminProgress N src) : WeakBackwardOutcome N src := by
  rcases h with ⟨tgt, canon, hstep, hcanon, hbisim⟩
  exact .adminProgress tgt canon hstep hcanon hbisim

private theorem WeakBackwardOutcome.of_reflectedPiStep {N : Finset String} {src : Pattern}
    (h : ReflectedPiStep N src) : WeakBackwardOutcome N src := by
  rcases h with ⟨P, P', n, v, tgt, hsrcSC, hpi, hstep, hbisim⟩
  exact .piStep P P' n v tgt hsrcSC hpi hstep hbisim

/-- SC-source adequacy wrapper for `piStep` outcomes:
if a source is SC-equivalent to an encoded π term, it can be reflected via the
`piStep` branch using the encoded-source derived trace witness. -/
theorem weak_backward_outcome_piStep_of_SC_source
    {N : Finset String} {src tgt : Pattern}
    (P P' : Process) (n v : String)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hpi : Nonempty (P ⇝ P'))
    (hstep : Nonempty (ReducesDerivedStar (encode P n v) tgt))
    (hbisim : WeakRestrictedBisimD N tgt (encode P' n v)) :
    WeakBackwardOutcome N src :=
  .piStep P P' n v tgt hsrcSC hpi hstep hbisim

private theorem hasDerivedHead_elem_false_of_any_false
    {elems : List Pattern} {e : Pattern}
    (hany : (elems.map hasDerivedHead).any (fun b => b) = false)
    (he : e ∈ elems) :
    hasDerivedHead e = false := by
  simpa using List.any_eq_false.mp hany (hasDerivedHead e) (List.mem_map_of_mem he)

private theorem hasDerivedHead_closeFVar_false {k : Nat} {x : String} {p : Pattern}
    (hp : hasDerivedHead p = false) :
    hasDerivedHead (closeFVar k x p) = false := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar n =>
      simp [closeFVar, hasDerivedHead]
  | hfvar y =>
      simp only [closeFVar]
      split_ifs <;> simp [hasDerivedHead]
  | happly c args ih =>
      by_cases hrep : c = "PReplicate"
      · subst hrep; simp [hasDerivedHead] at hp
      by_cases hnu : c = "PNu"
      · subst hnu; simp [hasDerivedHead] at hp
      · simp only [hasDerivedHead, List.any_eq_false, List.mem_map,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hp
        simp only [closeFVar, hasDerivedHead, List.any_eq_false, List.mem_map,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro a ha
        simpa [Bool.not_eq_true] using ih a ha (k := k) (by simpa using hp a ha)
  | hlambda _ body ih =>
      simpa [closeFVar, hasDerivedHead] using ih (k := k + 1) (by simpa [hasDerivedHead] using hp)
  | hmultiLambda n _ body ih =>
      simpa [closeFVar, hasDerivedHead] using ih (k := k + n) (by simpa [hasDerivedHead] using hp)
  | hsubst body repl ihBody ihRepl =>
      have hparts : hasDerivedHead body = false ∧ hasDerivedHead repl = false := by
        simpa [hasDerivedHead, Bool.or_eq_false_iff] using hp
      simp [closeFVar, hasDerivedHead, ihBody (k := k + 1) hparts.1, ihRepl (k := k) hparts.2]
  | hcollection ct elems rest ih =>
      simp only [hasDerivedHead, List.any_eq_false, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at hp
      simp only [closeFVar, hasDerivedHead, List.any_eq_false, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      intro a ha
      simpa [Bool.not_eq_true] using ih a ha (k := k) (by simpa using hp a ha)

private theorem rhoPar_eq_parComponents_append (p q : Pattern) :
    rhoPar p q = .collection .hashBag
      (RhoCalculus.Context.parComponents p ++ RhoCalculus.Context.parComponents q) none := by
  cases p <;> cases q <;>
    simp only [rhoPar, RhoCalculus.Context.parComponents] <;>
    (repeat (first | cases ‹CollType› | cases ‹Option String›)) <;>
    first | rfl | (split <;> first | rfl | simp_all)

private theorem hasDerivedHead_parComponents_false_of_false {p : Pattern}
    (hp : hasDerivedHead p = false) :
    ∀ e ∈ RhoCalculus.Context.parComponents p, hasDerivedHead e = false := by
  intro e he
  cases p with
  | collection ct elems rest =>
      cases ct <;> cases rest <;> simp [RhoCalculus.Context.parComponents] at he
      case hashBag.none =>
        exact coreCanonical_elem_of_collection (ct := .hashBag) (elems := elems) (e := e) hp he
      all_goals (subst he; exact hp)
  | _ =>
      simp [RhoCalculus.Context.parComponents] at he
      subst he; exact hp

private theorem hasDerivedHead_collection_false_of_forall {elems : List Pattern}
    (hall : ∀ e ∈ elems, hasDerivedHead e = false) :
    hasDerivedHead (.collection .hashBag elems none) = false := by
  unfold hasDerivedHead
  simpa using hasDerivedHead_any_false_of_forall_false hall

private theorem hasDerivedHead_rhoPar_false (p q : Pattern)
    (hp : hasDerivedHead p = false) (hq : hasDerivedHead q = false) :
    hasDerivedHead (rhoPar p q) = false := by
  rw [rhoPar_eq_parComponents_append]
  refine hasDerivedHead_collection_false_of_forall fun e he => ?_
  rcases List.mem_append.mp he with hmem | hmem
  · exact hasDerivedHead_parComponents_false_of_false hp e hmem
  · exact hasDerivedHead_parComponents_false_of_false hq e hmem

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivedHead_encode_rf {P : Process}
    (hrf : ForwardSimulation.RestrictionFree P) :
    ∀ n v, hasDerivedHead (encode P n v) = false := by
  induction P with
  | nil =>
      intro n v; simp [encode, rhoNil, hasDerivedHead]
  | par P Q ihP ihQ =>
      intro n v
      exact hasDerivedHead_rhoPar_false _ _ (ihP hrf.1 (n ++ "_L") v) (ihQ hrf.2 (n ++ "_R") v)
  | input x y P ih =>
      intro n v
      simp [encode, rhoInput, hasDerivedHead, hasDerivedHead_closeFVar_false (ih hrf n v),
        piNameToRhoName]
  | output x z =>
      intro n v; simp [encode, rhoOutput, rhoDrop, piNameToRhoName, hasDerivedHead]
  | nu x P _ => cases hrf
  | replicate x y P _ => cases hrf

private theorem coreCanonical_of_sc_encode_rf {P : Process} {p : Pattern}
    (hrf : ForwardSimulation.RestrictionFree P) (n v : String)
    (hsc : RhoCalculus.StructuralCongruence p (encode P n v)) :
    CoreCanonical p :=
  coreCanonical_of_SC (hasDerivedHead_encode_rf hrf n v)
    (RhoCalculus.StructuralCongruence.symm _ _ hsc)

private theorem rf_core_bisim_derived {N : Finset String} {P Q : Process} {n v : String}
    {T : Pattern} (hrfQ : ForwardSimulation.RestrictionFree Q)
    (hstar : Nonempty (RhoCalculus.ReducesStar (encode P n v) T))
    (hsc : RhoCalculus.StructuralCongruence T (encode Q n v)) :
    Nonempty ((encode P n v) ⇝ᵈ* T) ∧ WeakRestrictedBisimD N T (encode Q n v) :=
  ⟨⟨ReducesStar.toDerived (Classical.choice hstar)⟩,
    WeakRestrictedBisimD.of_SC_coreCanonical hsc (coreCanonical_of_sc_encode_rf hrfQ n v hsc)⟩

private theorem reducesRF_to_reduces
    {P Q : Process} (h : ForwardSimulation.ReducesRF P Q) :
    Nonempty (P ⇝ Q) := by
  induction h with
  | comm x y z R => exact ⟨PiCalculus.Reduces.comm x y z R⟩
  | par_left P P' R _ ih => rcases ih with ⟨h'⟩; exact ⟨.par_left P P' R h'⟩
  | par_right P Q Q' _ ih => rcases ih with ⟨h'⟩; exact ⟨.par_right P Q Q' h'⟩
  | struct P P' Q Q' hsc₁ _ hsc₂ ih =>
      rcases ForwardSimulation.rfsc_to_sc hsc₁ with ⟨hsc₁'⟩
      rcases ih with ⟨h'⟩
      rcases ForwardSimulation.rfsc_to_sc hsc₂ with ⟨hsc₂'⟩
      exact ⟨.struct P P' Q Q' hsc₁' h' hsc₂'⟩

private theorem rf_reflected_piStep {N : Finset String} {P Q : Process} {src : Pattern}
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (n v : String)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v)) :
    ReflectedPiStep N src := by
  rcases ForwardSimulation.forward_single_step_rf h hrf hsafe n v with ⟨tgt, hstepCore, hscTgt⟩
  rcases rf_core_bisim_derived (N := N) (ForwardSimulation.reducesRF_preserves_rf h hrf)
      hstepCore hscTgt with ⟨hstepDerived, hbisim⟩
  exact ⟨P, Q, n, v, tgt, hsrcSC, reducesRF_to_reduces h, hstepDerived, hbisim⟩

/-- SC-source lift for arbitrary RF one-step reflected `piStep` outcomes
at arbitrary encoding seeds/channels `(n,v)`. -/
theorem weak_backward_outcome_piStep_rf_step_of_SC_source_at
    {N : Finset String} {P Q : Process} {src : Pattern}
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (n v : String)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v)) :
    WeakBackwardOutcome N src :=
  .of_reflectedPiStep (rf_reflected_piStep h hrf hsafe n v hsrcSC)

/-- Any RF one-step has a reflected `piStep` outcome in the derived backward
layer at arbitrary encoding seeds/channels `(n,v)`. -/
theorem weak_backward_outcome_piStep_rf_step_at
    {N : Finset String} {P Q : Process}
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (n v : String) :
    WeakBackwardOutcome N (encode P n v) :=
  weak_backward_outcome_piStep_rf_step_of_SC_source_at h hrf hsafe n v
    (RhoCalculus.StructuralCongruence.refl _)

/-- Backward-compatible fixed-seed wrapper for RF one-step `piStep` reflection. -/
theorem weak_backward_outcome_piStep_rf_step
    {N : Finset String} {P Q : Process}
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h) :
    WeakBackwardOutcome N (encode P "n_init" "v_init") :=
  weak_backward_outcome_piStep_rf_step_at h hrf hsafe "n_init" "v_init"

/-- Weak backward reflection (non-RF admin layer):
an encoded/admin source reflects to administrative progress or a corresponding π-step.
Current closure is established by the administrative branch. -/
theorem weak_backward_reflection_nonRF_admin {N : Finset String} {src : Pattern}
    (hsrc : AdminSource src) :
    WeakBackwardOutcome N src :=
  .of_adminProgress (admin_source_forward_progress (N := N) hsrc)

/-- Freshness + user-observation discipline for ν-listener admin sources:
bundles disjointness of reserved names with the backward admin outcome. -/
theorem weak_backward_reflection_nonRF_admin_nu_fresh_userObs
    {N : Finset String} (x : Name) (P : Process) (listenerBody : Pattern)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    WeakBackwardOutcomeFreshAt N
      (rhoPar (encode (.nu x P) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none listenerBody]))
      fullEncodeReservedNames :=
  ⟨obs_disjoint_reserved_of_subset_freeNames (P := P) (N := N) hobs hfresh,
    weak_backward_reflection_nonRF_admin (.nuListener x P "n_init" "v_init" listenerBody)⟩

/-- Freshness + user-observation discipline for seed-listener admin sources:
bundles disjointness of reserved names with the backward admin outcome. -/
theorem weak_backward_reflection_nonRF_admin_seed_fresh_userObs
    {N : Finset String} (P : Process) (listenerBody : Pattern)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    WeakBackwardOutcomeFreshAt N
      (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none listenerBody]))
      fullEncodeReservedNames :=
  ⟨obs_disjoint_reserved_of_subset_freeNames (P := P) (N := N) hobs hfresh,
    weak_backward_reflection_nonRF_admin (.seedListener "ns_x" "ns_z" "v_init" "ns_seed" listenerBody)⟩

/-- Freshness + user-observation discipline for replicate admin sources:
bundles disjointness of the chosen seed pair with the backward admin outcome. -/
theorem weak_backward_reflection_nonRF_admin_replicate_freshAt_userObs
    {N : Finset String} (x y : Name) (P : Process) (n v : String)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFreshAt P n v) :
    WeakBackwardOutcomeFreshAt N (encode (.replicate x y P) n v) ({ n, v } : Finset Name) :=
  ⟨obs_disjoint_seedPair_of_subset_freeNames (P := P) (N := N) (n := n) (v := v) hobs hfresh,
    weak_backward_reflection_nonRF_admin (.replicate x y P n v)⟩

/-- Admin sources equipped with user-observation discipline and freshness
assumptions needed to derive disjointness of reserved names. -/
inductive AdminSourceFresh (N : Finset String) : Pattern → Prop where
  | nuListener (x : Name) (P : Process) (listenerBody : Pattern)
      (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
      AdminSourceFresh N
        (rhoPar (encode (.nu x P) "n_init" "v_init")
          (.apply "PInput" [.fvar "v_init", .lambda none listenerBody]))
  | seedListener (P : Process) (listenerBody : Pattern)
      (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
      AdminSourceFresh N
        (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
          (.apply "PInput" [.fvar "ns_z", .lambda none listenerBody]))
  | replicate (x y : Name) (P : Process) (n v : String)
      (hobs : N ⊆ P.freeNames) (hfresh : EncodingFreshAt P n v) :
      AdminSourceFresh N (encode (.replicate x y P) n v)

/-- Forgetful map from fresh admin sources to plain admin sources. -/
theorem AdminSourceFresh.to_AdminSource
    {N : Finset String} {src : Pattern} (h : AdminSourceFresh N src) : AdminSource src := by
  cases h with
  | nuListener x P listenerBody _ _ => exact .nuListener x P "n_init" "v_init" listenerBody
  | seedListener _ listenerBody _ _ => exact .seedListener "ns_x" "ns_z" "v_init" "ns_seed" listenerBody
  | replicate x y P n v _ _ => exact .replicate x y P n v

/-- Fresh admin sources yield admin-progress data with explicit disjointness. -/
theorem admin_source_forward_progress_fresh
    {N : Finset String} {src : Pattern} (h : AdminSourceFresh N src) :
    ∃ seeds tgt canon,
      Disjoint N seeds ∧
      Nonempty (src ⇝ᵈ* tgt) ∧
      AdminCanonicalTarget src canon ∧
      WeakRestrictedBisimD N tgt canon := by
  rcases admin_source_forward_progress (N := N) h.to_AdminSource with
    ⟨tgt, canon, hstep, hcanon, hbisim⟩
  cases h with
  | nuListener _ P _ hobs hfresh =>
      exact ⟨fullEncodeReservedNames, tgt, canon,
        obs_disjoint_reserved_of_subset_freeNames (P := P) (N := N) hobs hfresh,
        hstep, hcanon, hbisim⟩
  | seedListener P _ hobs hfresh =>
      exact ⟨fullEncodeReservedNames, tgt, canon,
        obs_disjoint_reserved_of_subset_freeNames (P := P) (N := N) hobs hfresh,
        hstep, hcanon, hbisim⟩
  | replicate _ _ P n v hobs hfresh =>
      exact ⟨({ n, v } : Finset Name), tgt, canon,
        obs_disjoint_seedPair_of_subset_freeNames (P := P) (N := N) (n := n) (v := v) hobs hfresh,
        hstep, hcanon, hbisim⟩

/-- Broader step-source classifier:
reuses admin sources and allows generic RF steps through the `rfStepAt` branch. -/
inductive EncodedSCStepSource (N : Finset String) : Pattern → Prop where
  | admin {src : Pattern} : AdminSource src → EncodedSCStepSource N src
  | rfStepAt {src : Pattern}
      (P Q : Process) (n v : String)
      (h : ForwardSimulation.ReducesRF P Q)
      (hrf : ForwardSimulation.RestrictionFree P)
      (hsafe : ForwardSimulation.CommSafe h)
      (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v)) :
      EncodedSCStepSource N src

/-- EncodedSC step sources equipped with freshness data for both admin and
RF-step branches. -/
inductive EncodedSCStepSourceFresh (N : Finset String) : Pattern → Prop where
  | admin {src : Pattern} : AdminSourceFresh N src → EncodedSCStepSourceFresh N src
  | rfStepAt {src : Pattern}
      (P Q : Process) (n v : String)
      (h : ForwardSimulation.ReducesRF P Q)
      (hrf : ForwardSimulation.RestrictionFree P)
      (hsafe : ForwardSimulation.CommSafe h)
      (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
      (hobs : N ⊆ P.freeNames)
      (hfresh : EncodingFreshAt P n v) :
      EncodedSCStepSourceFresh N src

/-- Forgetful map from fresh EncodedSC step sources to the base classifier. -/
theorem EncodedSCStepSourceFresh.to_EncodedSCStepSource
    {N : Finset String} {src : Pattern} (h : EncodedSCStepSourceFresh N src) :
    EncodedSCStepSource N src := by
  cases h with
  | admin hAdmin => exact .admin hAdmin.to_AdminSource
  | rfStepAt P Q n v h hrf hsafe hsrcSC _ _ => exact .rfStepAt P Q n v h hrf hsafe hsrcSC

/-- Data package for RF-step sources in the generic branch. -/
def RFStepData (src : Pattern) : Prop :=
  ∃ (P Q : Process) (n v : String) (h : ForwardSimulation.ReducesRF P Q),
    ForwardSimulation.RestrictionFree P ∧
    ForwardSimulation.CommSafe h ∧
    RhoCalculus.StructuralCongruence src (encode P n v)

/-- Generic RF-step classifier: any RF step source yields the `rfStepAt` branch. -/
theorem encodedSC_step_classifier_rfStepAt
    {N : Finset String} {src : Pattern}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v)) :
    EncodedSCStepSource N src :=
  .rfStepAt P Q n v h hrf hsafe hsrcSC

/-- Generic fresh RF-step classifier: RF step sources with freshness data
yield the fresh `rfStepAt` branch. -/
theorem encodedSC_step_classifier_rfStepAt_fresh
    {N : Finset String} {src : Pattern}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hobs : N ⊆ P.freeNames)
    (hfresh : EncodingFreshAt P n v) :
    EncodedSCStepSourceFresh N src :=
  .rfStepAt P Q n v h hrf hsafe hsrcSC hobs hfresh

/-- Observation-index monotonicity for the EncodedSC step-source classifier:
classification data can be reused at any observation set. -/
theorem EncodedSCStepSource.mono {N N' : Finset String} {src : Pattern}
    (h : EncodedSCStepSource N src) : EncodedSCStepSource N' src := by
  cases h with
  | admin hAdmin => exact .admin hAdmin
  | rfStepAt P Q n v h hrf hsafe hsrcSC => exact .rfStepAt P Q n v h hrf hsafe hsrcSC

/-- Collapse the RF-classification of an encoded source into either admin
progress or a generic RF-step branch. -/
theorem EncodedSCStepSource.to_admin_or_rf
    {N : Finset String} {src : Pattern} (h : EncodedSCStepSource N src) :
    AdminSource src ∨ RFStepData src := by
  cases h with
  | admin hAdmin => exact Or.inl hAdmin
  | rfStepAt P Q n v h hrf hsafe hsrcSC => exact Or.inr ⟨P, Q, n, v, h, hrf, hsafe, hsrcSC⟩

private theorem rf_comm_candidate_reduces {src : Pattern}
    (x y z : Name) (P : Process) (n v : String)
    (hsc : RhoCalculus.StructuralCongruence src
      (encode (Process.par (Process.input x y P) (Process.output x z)) n v)) :
    ∃ tgt, Nonempty (RhoCalculus.Reduction.Reduces src tgt) := by
  let src0 := encode (Process.par (Process.input x y P) (Process.output x z)) n v
  have hmemIn :
      .apply "PInput" [.fvar x, .lambda none (closeFVar 0 y (encode P (n ++ "_L") v))] ∈
        RhoCalculus.Context.parComponents src0 := by
    simp [src0, encode, rhoPar, rhoInput, rhoOutput, rhoDrop, piNameToRhoName,
      RhoCalculus.Context.parComponents]
  have hmemOut :
      .apply "POutput" [.fvar x, rhoDrop (.fvar z)] ∈
        RhoCalculus.Context.parComponents src0 := by
    simp [src0, encode, rhoPar, rhoInput, rhoOutput, rhoDrop, piNameToRhoName,
      RhoCalculus.Context.parComponents]
  rcases BackwardNormalization.comm_exists_from_parComponents_src
      (src := src0) (x := .fvar x) (body := closeFVar 0 y (encode P (n ++ "_L") v))
      (q := rhoDrop (.fvar z)) hmemIn hmemOut with ⟨tgt, hred⟩
  exact ⟨tgt, ⟨.equiv hsc (Classical.choice hred) (.refl _)⟩⟩

/-- EncodedSC step-classifier for a direct RF COMM redex: builds the `rfStepAt` branch. -/
theorem encodedSCStepSource_of_rf_comm_candidate
    {N : Finset String} (x y z : Name) (P : Process) (n v : String)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe (ForwardSimulation.ReducesRF.comm x y z P)) :
    EncodedSCStepSource N
      (encode (Process.par (Process.input x y P) (Process.output x z)) n v) :=
  .rfStepAt (Process.par (Process.input x y P) (Process.output x z)) (P.substitute y z) n v
    (.comm x y z P) (by simp [ForwardSimulation.RestrictionFree, hrf]) hsafe (.refl _)

/-- EncodedSC step-classifier for RF COMM redexes up to structural congruence:
produces the `rfStepAt` branch and a core COMM witness using component
inversion + `comm_exists_from_parComponents`. -/
theorem encodedSC_step_classifier_rf_comm_candidate_sc
    {N : Finset String} {src : Pattern}
    (x y z : Name) (P : Process) (n v : String)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe (ForwardSimulation.ReducesRF.comm x y z P))
    (hsc : RhoCalculus.StructuralCongruence src
      (encode (Process.par (Process.input x y P) (Process.output x z)) n v)) :
    EncodedSCStepSource N src ∧
    ∃ tgt, Nonempty (RhoCalculus.Reduction.Reduces src tgt) :=
  ⟨.rfStepAt (Process.par (Process.input x y P) (Process.output x z)) (P.substitute y z) n v
      (.comm x y z P) (by simp [ForwardSimulation.RestrictionFree, hrf]) hsafe hsc,
    rf_comm_candidate_reduces x y z P n v hsc⟩

/-- Fresh EncodedSC classifier for RF COMM redexes up to structural congruence. -/
theorem encodedSC_step_classifier_rf_comm_candidate_sc_fresh
    {N : Finset String} {src : Pattern}
    (x y z : Name) (P : Process) (n v : String)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe (ForwardSimulation.ReducesRF.comm x y z P))
    (hsc : RhoCalculus.StructuralCongruence src
      (encode (Process.par (Process.input x y P) (Process.output x z)) n v))
    (hobs : N ⊆ (Process.par (Process.input x y P) (Process.output x z)).freeNames)
    (hfresh : EncodingFreshAt (Process.par (Process.input x y P) (Process.output x z)) n v) :
    EncodedSCStepSourceFresh N src ∧
    ∃ tgt, Nonempty (RhoCalculus.Reduction.Reduces src tgt) :=
  ⟨.rfStepAt (Process.par (Process.input x y P) (Process.output x z)) (P.substitute y z) n v
      (.comm x y z P) (by simp [ForwardSimulation.RestrictionFree, hrf]) hsafe hsc hobs hfresh,
    rf_comm_candidate_reduces x y z P n v hsc⟩

/-- Generic RF one-step target-sensitive core extraction from an SC source. -/
theorem rfStepAt_oneStep_toCore
    {src tgt : Pattern}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (_hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    Nonempty (RhoCalculus.Reduction.Reduces src tgt) := by
  rcases hstep with ⟨hfirst⟩
  exact ⟨ReducesDerived.toCore_of_coreCanonical
    (coreCanonical_of_sc_encode_rf hrf n v hsrcSC) hfirst⟩

/-- Generic RF one-step reflected right-branch data from an SC source. -/
theorem rfStepAt_oneStep_partition_right
    {N : Finset String} {src tgt : Pattern}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (_hstep : Nonempty (src ⇝ᵈ tgt)) :
    ReflectedPiStep N src :=
  rf_reflected_piStep h hrf hsafe n v hsrcSC

/-! ## RF multi-step (trace) reflection endpoints -/

/-- Restriction-free preservation along RF multi-step traces. -/
theorem restrictionFree_of_multiStepRF
    {P Q : Process} (h : ForwardSimulation.MultiStepRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P) :
    ForwardSimulation.RestrictionFree Q := by
  induction h with
  | refl _ => exact hrf
  | step hstep _ ih => exact ih (ForwardSimulation.reducesRF_preserves_rf hstep hrf)

/-- Forward RF-trace endpoint (derived): multi-step RF traces produce a derived
trace and a derived bisim to the encoded target. -/
theorem rfTraceAt_forward
    {N : Finset String}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.MultiStepRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.MultiCommSafe h) :
    ∃ T, Nonempty ((encode P n v) ⇝ᵈ* T) ∧
      WeakRestrictedBisimD N T (encode Q n v) := by
  rcases ForwardSimulation.forward_multi_step_rf h hrf hsafe n v with ⟨T, hstar, hsc⟩
  exact ⟨T, rf_core_bisim_derived (restrictionFree_of_multiStepRF h hrf) hstar hsc⟩

/-- Encoded RF trace sources (multi-step): admin sources or exact RF-encoded sources. -/
inductive EncodedRFTraceSource (N : Finset String) : Pattern → Prop where
  | admin {src : Pattern} : AdminSource src → EncodedRFTraceSource N src
  | rfTraceAt (P Q : Process) (n v : String)
      (h : ForwardSimulation.MultiStepRF P Q)
      (hrf : ForwardSimulation.RestrictionFree P)
      (hsafe : ForwardSimulation.MultiCommSafe h) :
      EncodedRFTraceSource N (encode P n v)

/-- Branch-sensitive RF trace reflection: admin-progress or RF-trace forward
endpoint, in a single statement. -/
theorem weak_backward_reflection_trace_encodedRF
    {N : Finset String} {src : Pattern}
    (hsrc : EncodedRFTraceSource N src) :
    AdminProgress N src
    ∨
    (∃ P Q n v T,
      src = encode P n v ∧
      Nonempty (ForwardSimulation.MultiStepRF P Q) ∧
      Nonempty (src ⇝ᵈ* T) ∧
      WeakRestrictedBisimD N T (encode Q n v)) := by
  cases hsrc with
  | admin hAdmin =>
      exact Or.inl (admin_source_forward_progress (N := N) hAdmin)
  | rfTraceAt P Q n v h hrf hsafe =>
      rcases rfTraceAt_forward (N := N) P Q n v h hrf hsafe with ⟨T, hstep, hbisim⟩
      exact Or.inr ⟨P, Q, n, v, T, rfl, ⟨h⟩, hstep, hbisim⟩

/-! ## Generic RF one-step endpoint over SC sources -/

theorem weak_backward_reflection_step_rfStepAt_target_sensitive
    {N : Finset String} {src tgt : Pattern}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src :=
  ⟨rfStepAt_oneStep_toCore P Q n v h hrf hsafe hsrcSC hstep,
    rfStepAt_oneStep_partition_right P Q n v h hrf hsafe hsrcSC hstep⟩

/-- Freshness + user-observation discipline for the RF one-step target-sensitive
endpoint: includes disjointness of the chosen seed pair `{n, v}`. -/
theorem weak_backward_reflection_step_rfStepAt_target_sensitive_fresh_userObs
    {N : Finset String} {src tgt : Pattern}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hobs : N ⊆ P.freeNames)
    (hfresh : EncodingFreshAt P n v)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    Disjoint N ({ n, v } : Finset Name) ∧
    (Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src) :=
  ⟨obs_disjoint_seedPair_of_subset_freeNames (P := P) (N := N) (n := n) (v := v) hobs hfresh,
    weak_backward_reflection_step_rfStepAt_target_sensitive P Q n v h hrf hsafe hsrcSC hstep⟩

/-- Freshness + user-observation discipline for RF one-step sources:
bundles disjointness of the chosen seed pair with the backward `piStep` outcome. -/
theorem weak_backward_outcome_piStep_rfStepAt_fresh_userObs
    {N : Finset String} {src tgt : Pattern}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hobs : N ⊆ P.freeNames)
    (hfresh : EncodingFreshAt P n v)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    WeakBackwardOutcomeFreshAt N src ({ n, v } : Finset Name) :=
  ⟨obs_disjoint_seedPair_of_subset_freeNames (P := P) (N := N) (n := n) (v := v) hobs hfresh,
    .of_reflectedPiStep
      (weak_backward_reflection_step_rfStepAt_target_sensitive P Q n v h hrf hsafe hsrcSC hstep).2⟩

/-- Trace-sensitive target-sensitive decomposition for generic RF one-step SC sources. -/
theorem weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive
    {N : Finset String} {src tgt : Pattern}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    src = tgt ∨
    DerivedTraceHead src tgt (fun mid =>
      Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src) :=
  DerivedTraceHead.eq_or_of_star hstep fun _ hfirst =>
    weak_backward_reflection_step_rfStepAt_target_sensitive P Q n v h hrf hsafe hsrcSC hfirst

/-- Freshness + user-observation discipline for the RF star-level
trace-sensitive target-sensitive endpoint: includes disjointness of `{n, v}`. -/
theorem weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive_fresh_userObs
    {N : Finset String} {src tgt : Pattern}
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hobs : N ⊆ P.freeNames)
    (hfresh : EncodingFreshAt P n v)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    Disjoint N ({ n, v } : Finset Name) ∧
    (src = tgt ∨
      DerivedTraceHead src tgt (fun mid =>
        Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src)) :=
  ⟨obs_disjoint_seedPair_of_subset_freeNames (P := P) (N := N) (n := n) (v := v) hobs hfresh,
    weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive
      P Q n v h hrf hsafe hsrcSC hstep⟩

/-- Observation-set weakening for generic RF one-step target-sensitive
backward endpoints over SC sources. -/
theorem weak_backward_reflection_step_rfStepAt_target_sensitive_of_obsSuperset
    {N Nsup : Finset String} {src tgt : Pattern}
    (hsub : N ⊆ Nsup)
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src := by
  have r := weak_backward_reflection_step_rfStepAt_target_sensitive
    (N := Nsup) P Q n v h hrf hsafe hsrcSC hstep
  exact ⟨r.1, r.2.restrictObservations hsub⟩

/-- Observation-set weakening for generic RF trace-sensitive target-sensitive
backward endpoints over SC sources. -/
theorem weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive_of_obsSuperset
    {N Nsup : Finset String} {src tgt : Pattern}
    (hsub : N ⊆ Nsup)
    (P Q : Process) (n v : String)
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hsrcSC : RhoCalculus.StructuralCongruence src (encode P n v))
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    src = tgt ∨
    DerivedTraceHead src tgt (fun mid =>
      Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src) :=
  Or.imp id (fun d => d.imp fun _ p => ⟨p.1, p.2.restrictObservations hsub⟩)
    (weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive
      (N := Nsup) P Q n v h hrf hsafe hsrcSC hstep)

/-- Constructor-sensitive one-step reflection over `EncodedSCStepSource`:
for admin sources, returns explicit admin-progress branch data; for RF-step
sources, returns target-sensitive reflected π-step branch data. -/
theorem weak_backward_reflection_step_encodedSC_branch_sensitive
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    AdminProgress N src ∨
    (Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src) := by
  cases hsrc.to_admin_or_rf with
  | inl hAdmin => exact Or.inl (admin_source_forward_progress (N := N) hAdmin)
  | inr hrfData =>
      rcases hrfData with ⟨P, Q, n, v, h, hrf, hsafe, hsrcSC⟩
      exact Or.inr (weak_backward_reflection_step_rfStepAt_target_sensitive
        P Q n v h hrf hsafe hsrcSC hstep)

/-- One-step reflection over the broader EncodedSC-driven classifier. -/
theorem weak_backward_reflection_oneStep_encodedSC
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    WeakBackwardOutcome N src :=
  (weak_backward_reflection_step_encodedSC_branch_sensitive hsrc hstep).elim
    WeakBackwardOutcome.of_adminProgress
    (fun h => WeakBackwardOutcome.of_reflectedPiStep h.2)

/-- Branch-sensitive one-step reflection for RF COMM redexes up to SC:
builds the EncodedSC classifier using component inversion + `comm_exists_from_parComponents`,
then applies the generic branch-sensitive step reflection. -/
theorem weak_backward_reflection_step_comm_candidate_sc_branch_sensitive
    {N : Finset String} {src tgt : Pattern}
    (x y z : Name) (P : Process) (n v : String)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe (ForwardSimulation.ReducesRF.comm x y z P))
    (hsc : RhoCalculus.StructuralCongruence src
      (encode (Process.par (Process.input x y P) (Process.output x z)) n v))
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    AdminProgress N src ∨
    (Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src) :=
  weak_backward_reflection_step_encodedSC_branch_sensitive
    (encodedSC_step_classifier_rf_comm_candidate_sc x y z P n v hrf hsafe hsc).1 hstep

/-- Constructor-sensitive trace decomposition over `EncodedSCStepSource`:
for admin sources, returns explicit admin-progress branch data; for RF-step
sources, consumes the full star witness and returns the trace-sensitive +
target-sensitive reflected branch decomposition. -/
theorem weak_backward_reflection_star_encodedSC_branch_sensitive
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    AdminProgress N src ∨
    (src = tgt ∨
      DerivedTraceHead src tgt (fun mid =>
        Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src)) := by
  cases hsrc.to_admin_or_rf with
  | inl hAdmin => exact Or.inl (admin_source_forward_progress (N := N) hAdmin)
  | inr hrfData =>
      rcases hrfData with ⟨P, Q, n, v, h, hrf, hsafe, hsrcSC⟩
      exact Or.inr (weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive
        P Q n v h hrf hsafe hsrcSC hstep)

/-- Constructor-sensitive one-step reflection over the fresh EncodedSC
classifier, with explicit disjointness of the relevant seed set. -/
theorem weak_backward_reflection_step_encodedSC_branch_sensitive_fresh_userObs
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSourceFresh N src)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    (∃ seeds tgt' canon,
      Disjoint N seeds ∧
      Nonempty (src ⇝ᵈ* tgt') ∧
      AdminCanonicalTarget src canon ∧
      WeakRestrictedBisimD N tgt' canon) ∨
    (∃ n v,
      Disjoint N ({ n, v } : Finset Name) ∧
      (Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src)) := by
  cases hsrc with
  | admin hAdmin =>
      exact Or.inl (admin_source_forward_progress_fresh hAdmin)
  | rfStepAt P Q n v h hrf hsafe hsrcSC hobs hfresh =>
      exact Or.inr ⟨n, v,
        weak_backward_reflection_step_rfStepAt_target_sensitive_fresh_userObs
          P Q n v h hrf hsafe hsrcSC hobs hfresh hstep⟩

/-- Fresh backward outcome from a fresh EncodedSC step source: packages the
branch-sensitive result into a `WeakBackwardOutcomeFreshAt` witness. -/
theorem weak_backward_outcome_fresh_of_encodedSC_step_source_fresh
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSourceFresh N src)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    ∃ seeds, WeakBackwardOutcomeFreshAt N src seeds := by
  rcases weak_backward_reflection_step_encodedSC_branch_sensitive_fresh_userObs hsrc hstep with
    ⟨seeds, tgt', canon, hdisj, hstep', hcanon, hbisim⟩ | ⟨n, v, hdisj, _, hpi⟩
  · exact ⟨seeds, hdisj, .adminProgress tgt' canon hstep' hcanon hbisim⟩
  · exact ⟨({ n, v } : Finset Name), hdisj, .of_reflectedPiStep hpi⟩

/-- Fresh branch-sensitive one-step reflection for RF COMM redexes up to SC. -/
theorem weak_backward_reflection_step_comm_candidate_sc_branch_sensitive_fresh_userObs
    {N : Finset String} {src tgt : Pattern}
    (x y z : Name) (P : Process) (n v : String)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe (ForwardSimulation.ReducesRF.comm x y z P))
    (hsc : RhoCalculus.StructuralCongruence src
      (encode (Process.par (Process.input x y P) (Process.output x z)) n v))
    (hobs : N ⊆ (Process.par (Process.input x y P) (Process.output x z)).freeNames)
    (hfresh : EncodingFreshAt (Process.par (Process.input x y P) (Process.output x z)) n v)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    (∃ seeds tgt' canon,
      Disjoint N seeds ∧
      Nonempty (src ⇝ᵈ* tgt') ∧
      AdminCanonicalTarget src canon ∧
      WeakRestrictedBisimD N tgt' canon) ∨
    (∃ n v,
      Disjoint N ({ n, v } : Finset Name) ∧
      (Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src)) :=
  weak_backward_reflection_step_encodedSC_branch_sensitive_fresh_userObs
    (encodedSC_step_classifier_rf_comm_candidate_sc_fresh x y z P n v hrf hsafe hsc hobs hfresh).1
    hstep

/-- Constructor-sensitive star-level reflection over the fresh EncodedSC
classifier, with explicit disjointness of the relevant seed set. -/
theorem weak_backward_reflection_star_encodedSC_branch_sensitive_fresh_userObs
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSourceFresh N src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    (∃ seeds tgt' canon,
      Disjoint N seeds ∧
      Nonempty (src ⇝ᵈ* tgt') ∧
      AdminCanonicalTarget src canon ∧
      WeakRestrictedBisimD N tgt' canon) ∨
    (∃ n v,
      Disjoint N ({ n, v } : Finset Name) ∧
      (src = tgt ∨
        DerivedTraceHead src tgt (fun mid =>
          Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src))) := by
  cases hsrc with
  | admin hAdmin =>
      exact Or.inl (admin_source_forward_progress_fresh hAdmin)
  | rfStepAt P Q n v h hrf hsafe hsrcSC hobs hfresh =>
      exact Or.inr ⟨n, v,
        weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive_fresh_userObs
          P Q n v h hrf hsafe hsrcSC hobs hfresh hstep⟩

/-- Fresh backward outcome from a fresh EncodedSC star source: packages the
trace-sensitive fresh branch data into a `WeakBackwardOutcomeFreshAt` witness. -/
theorem weak_backward_outcome_fresh_of_encodedSC_star_source_fresh
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSourceFresh N src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    ∃ seeds, WeakBackwardOutcomeFreshAt N src seeds := by
  let _ := hstep
  cases hsrc with
  | admin hAdmin =>
      rcases admin_source_forward_progress_fresh hAdmin with
        ⟨seeds, tgt', canon, hdisj, hstep', hcanon, hbisim⟩
      exact ⟨seeds, hdisj, .adminProgress tgt' canon hstep' hcanon hbisim⟩
  | rfStepAt P Q n v h hrf hsafe hsrcSC hobs hfresh =>
      exact ⟨({ n, v } : Finset Name),
        obs_disjoint_seedPair_of_subset_freeNames (P := P) (N := N) (n := n) (v := v) hobs hfresh,
        weak_backward_outcome_piStep_rf_step_of_SC_source_at h hrf hsafe n v hsrcSC⟩

/-- Observation-set weakening for constructor-sensitive one-step EncodedSC
decomposition endpoints. -/
theorem weak_backward_reflection_step_encodedSC_branch_sensitive_of_obsSuperset
    {N Nsup : Finset String} {src tgt : Pattern}
    (hsub : N ⊆ Nsup)
    (hsrc : EncodedSCStepSource Nsup src)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    AdminProgress N src ∨
    (Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src) :=
  Or.imp (fun h => h.restrictObservations hsub) (fun h => ⟨h.1, h.2.restrictObservations hsub⟩)
    (weak_backward_reflection_step_encodedSC_branch_sensitive hsrc hstep)

/-- Observation-set weakening for constructor-sensitive star EncodedSC
decomposition endpoints. -/
theorem weak_backward_reflection_star_encodedSC_branch_sensitive_of_obsSuperset
    {N Nsup : Finset String} {src tgt : Pattern}
    (hsub : N ⊆ Nsup)
    (hsrc : EncodedSCStepSource Nsup src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    AdminProgress N src ∨
    (src = tgt ∨
      DerivedTraceHead src tgt (fun mid =>
        Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src)) :=
  Or.imp (fun h => h.restrictObservations hsub)
    (Or.imp id fun d => d.imp fun _ p => ⟨p.1, p.2.restrictObservations hsub⟩)
    (weak_backward_reflection_star_encodedSC_branch_sensitive hsrc hstep)

/-- Star-indexed `WeakBackwardOutcome` endpoint derived from constructor-sensitive
branch data. -/
theorem weak_backward_reflection_star_encodedSC_from_branch_sensitive
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    WeakBackwardOutcome N src := by
  rcases weak_backward_reflection_star_encodedSC_branch_sensitive hsrc hstep with
    hleft | (_ | ⟨_, _, _, _, hpi⟩)
  · exact .of_adminProgress hleft
  · cases hsrc.to_admin_or_rf with
    | inl hAdmin => exact weak_backward_reflection_nonRF_admin hAdmin
    | inr hrfData =>
        rcases hrfData with ⟨P, Q, n, v, h, hrf, hsafe, hsrcSC⟩
        exact weak_backward_outcome_piStep_rf_step_of_SC_source_at h hrf hsafe n v hsrcSC
  · exact .of_reflectedPiStep hpi

/-- Observation-set weakening for the star-indexed branch-sensitive outcome endpoint. -/
theorem weak_backward_reflection_star_encodedSC_from_branch_sensitive_of_obsSuperset
    {N Nsup : Finset String} {src tgt : Pattern}
    (hsub : N ⊆ Nsup)
    (hsrc : EncodedSCStepSource Nsup src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    WeakBackwardOutcome N src :=
  (weak_backward_reflection_star_encodedSC_from_branch_sensitive hsrc hstep).mono hsub

/-- Target-sensitive one-step partition over EncodedSC step-sources:
admin sources produce admin-progress branch; RF-step sources additionally
provide a core one-step witness to the concrete target. -/
theorem weak_backward_reflection_step_encodedSC_partition_target_sensitive
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    AdminProgress N src ∨
    (Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src) :=
  weak_backward_reflection_step_encodedSC_branch_sensitive hsrc hstep

/-- Observation-set weakening for target-sensitive one-step EncodedSC partition endpoints. -/
theorem weak_backward_reflection_step_encodedSC_partition_target_sensitive_of_obsSuperset
    {N Nsup : Finset String} {src tgt : Pattern}
    (hsub : N ⊆ Nsup)
    (hsrc : EncodedSCStepSource Nsup src)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    AdminProgress N src ∨
    (Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src) :=
  weak_backward_reflection_step_encodedSC_branch_sensitive_of_obsSuperset hsub hsrc hstep

/-- One-step partition theorem over the broader EncodedSC step-source family:
from a witnessed derived one-step, obtain explicit branch data for either
administrative progress or reflected π-step correspondence. -/
theorem weak_backward_reflection_step_encodedSC_partition
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    AdminProgress N src ∨ ReflectedPiStep N src :=
  Or.imp id And.right (weak_backward_reflection_step_encodedSC_branch_sensitive hsrc hstep)

/-- Observation-set weakening for one-step EncodedSC partition endpoints. -/
theorem weak_backward_reflection_step_encodedSC_partition_of_obsSuperset
    {N Nsup : Finset String} {src tgt : Pattern}
    (hsub : N ⊆ Nsup)
    (hsrc : EncodedSCStepSource Nsup src)
    (hstep : Nonempty (src ⇝ᵈ tgt)) :
    AdminProgress N src ∨ ReflectedPiStep N src :=
  Or.imp (fun h => h.restrictObservations hsub) (fun h => h.restrictObservations hsub)
    (weak_backward_reflection_step_encodedSC_partition hsrc hstep)

/-- Star-level partition theorem over EncodedSC step-sources:
consumes a full derived trace witness and returns explicit branch data. -/
theorem weak_backward_reflection_star_encodedSC_partition
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    AdminProgress N src ∨ ReflectedPiStep N src := by
  cases weak_backward_reflection_star_encodedSC_from_branch_sensitive hsrc hstep with
  | adminProgress tgt' canon hstar hcanon hbisim =>
      exact Or.inl ⟨tgt', canon, hstar, hcanon, hbisim⟩
  | piStep P P' n v tgt' hsrcSC hpi hstar hbisim =>
      exact Or.inr ⟨P, P', n, v, tgt', hsrcSC, hpi, hstar, hbisim⟩

/-- Trace-sensitive star decomposition over EncodedSC step-sources. -/
theorem weak_backward_reflection_star_encodedSC_partition_trace_sensitive
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    src = tgt ∨
    DerivedTraceHead src tgt (fun _ => AdminProgress N src ∨ ReflectedPiStep N src) :=
  DerivedTraceHead.eq_or_of_star hstep fun _ hfirst =>
    weak_backward_reflection_step_encodedSC_partition hsrc hfirst

/-- Trace-sensitive + target-sensitive star decomposition over EncodedSC step-sources. -/
theorem weak_backward_reflection_star_encodedSC_partition_trace_sensitive_target_sensitive
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    src = tgt ∨
    DerivedTraceHead src tgt (fun mid =>
      AdminProgress N src ∨
      (Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src)) :=
  DerivedTraceHead.eq_or_of_star hstep fun _ hfirst =>
    weak_backward_reflection_step_encodedSC_partition_target_sensitive hsrc hfirst

/-- Fully general backward-simulation endpoint over EncodedSC step-sources:
refl, admin-progress, or reflected π-step data with explicit head/tail trace. -/
theorem weak_backward_full_simulation_encodedSC
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    src = tgt ∨
    AdminProgress N src ∨
    DerivedTraceHead src tgt (fun mid =>
      Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src) := by
  rcases weak_backward_reflection_star_encodedSC_partition_trace_sensitive_target_sensitive
      hsrc hstep with hrefl | ⟨mid, hmid, hrest, hadmin | hpi⟩
  · exact Or.inl hrefl
  · exact Or.inr (Or.inl hadmin)
  · exact Or.inr (Or.inr ⟨mid, hmid, hrest, hpi⟩)

/-- Encoded-source specialization of the full backward-simulation endpoint. -/
theorem weak_backward_full_simulation_encode
    {N : Finset String} {P : Process} {n v : String} {tgt : Pattern}
    (hsrc : EncodedSCStepSource N (encode P n v))
    (hstep : Nonempty ((encode P n v) ⇝ᵈ* tgt)) :
    encode P n v = tgt ∨
    AdminProgress N (encode P n v) ∨
    DerivedTraceHead (encode P n v) tgt (fun mid =>
      Nonempty (RhoCalculus.Reduction.Reduces (encode P n v) mid) ∧
      ReflectedPiStep N (encode P n v)) :=
  weak_backward_full_simulation_encodedSC hsrc hstep

/-- RF-step-at encoded-source specialization. -/
theorem weak_backward_full_simulation_encode_rfStepAt
    {N : Finset String} {P Q : Process} {n v : String} {tgt : Pattern}
    (h : ForwardSimulation.ReducesRF P Q)
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.CommSafe h)
    (hstep : Nonempty ((encode P n v) ⇝ᵈ* tgt)) :
    encode P n v = tgt ∨
    AdminProgress N (encode P n v) ∨
    DerivedTraceHead (encode P n v) tgt (fun mid =>
      Nonempty (RhoCalculus.Reduction.Reduces (encode P n v) mid) ∧
      ReflectedPiStep N (encode P n v)) :=
  weak_backward_full_simulation_encode (.rfStepAt P Q n v h hrf hsafe (.refl _)) hstep

/-- Observation-set weakening for trace-sensitive+target-sensitive star
decomposition over EncodedSC step-sources. -/
theorem weak_backward_reflection_star_encodedSC_partition_trace_sensitive_target_sensitive_of_obsSuperset
    {N Nsup : Finset String} {src tgt : Pattern}
    (hsub : N ⊆ Nsup)
    (hsrc : EncodedSCStepSource Nsup src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    src = tgt ∨
    DerivedTraceHead src tgt (fun mid =>
      AdminProgress N src ∨
      (Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src)) :=
  Or.imp id (fun h => h.imp fun _ =>
    Or.imp (fun a => a.restrictObservations hsub) (fun p => ⟨p.1, p.2.restrictObservations hsub⟩))
    (weak_backward_reflection_star_encodedSC_partition_trace_sensitive_target_sensitive hsrc hstep)

/-- Observation-set weakening for star-level EncodedSC partition endpoints. -/
theorem weak_backward_reflection_star_encodedSC_partition_of_obsSuperset
    {N Nsup : Finset String} {src tgt : Pattern}
    (hsub : N ⊆ Nsup)
    (hsrc : EncodedSCStepSource Nsup src)
    (hstep : Nonempty (src ⇝ᵈ* tgt)) :
    AdminProgress N src ∨ ReflectedPiStep N src :=
  Or.imp (fun h => h.restrictObservations hsub) (fun h => h.restrictObservations hsub)
    (weak_backward_reflection_star_encodedSC_partition hsrc hstep)

/-! ## Concrete canaries and observation-weakening regressions -/

private theorem subset_pair_left (a b : String) : ({ a } : Finset String) ⊆ { a, b } := by
  intro x hx; simp at hx ⊢; exact Or.inl hx

abbrev canaryCommProc : Process :=
  Process.par (Process.input "alpha" "u" .nil) (Process.output "alpha" "w")

private theorem canaryComm_rf : ForwardSimulation.RestrictionFree canaryCommProc := by
  simp [ForwardSimulation.RestrictionFree]

private theorem canaryComm_safe :
    ForwardSimulation.CommSafe (ForwardSimulation.ReducesRF.comm "alpha" "u" "w" .nil) :=
  ⟨by decide, by simp [ForwardSimulation.BarendregtFor]⟩

/-- Non-empty-observation canary for the adminProgress branch. -/
theorem weak_backward_reflection_nonRF_admin_canary_nonempty :
    WeakBackwardOutcome ({ "v_init" } : Finset String)
      (rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none rhoNil])) :=
  weak_backward_reflection_nonRF_admin (.nuListener "x" .nil "n_init" "v_init" rhoNil)

/-- Non-empty-observation canary for the seed-listener adminProgress branch. -/
theorem weak_backward_reflection_nonRF_admin_seed_canary_nonempty :
    WeakBackwardOutcome ({ "ns_z" } : Finset String)
      (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none rhoNil])) :=
  weak_backward_reflection_nonRF_admin (.seedListener "ns_x" "ns_z" "v_init" "ns_seed" rhoNil)

/-- Observation-set weakening for the non-empty ν-listener admin canary. -/
theorem weak_backward_reflection_nonRF_admin_nu_canary_nonempty_of_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup) :
    WeakBackwardOutcome Nsup
      (rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none rhoNil])) →
    WeakBackwardOutcome N
      (rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none rhoNil])) :=
  fun h => h.mono hsub

/-- Regression: strict-superset weakening check for ν-listener admin branch. -/
theorem weak_backward_reflection_nonRF_admin_nu_obs_superset_regression :
    WeakBackwardOutcome ({ "v_init", "aux" } : Finset String)
      (rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none rhoNil])) →
    WeakBackwardOutcome ({ "v_init" } : Finset String)
      (rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none rhoNil])) :=
  weak_backward_reflection_nonRF_admin_nu_canary_nonempty_of_obsSuperset
    (subset_pair_left "v_init" "aux")

/-- Observation-set weakening for the non-empty seed-listener admin canary. -/
theorem weak_backward_reflection_nonRF_admin_seed_canary_nonempty_of_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup) :
    WeakBackwardOutcome Nsup
      (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none rhoNil])) →
    WeakBackwardOutcome N
      (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none rhoNil])) :=
  fun h => h.mono hsub

/-- Regression: strict-superset weakening check for seed-listener admin branch. -/
theorem weak_backward_reflection_nonRF_admin_seed_obs_superset_regression :
    WeakBackwardOutcome ({ "ns_z", "aux" } : Finset String)
      (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none rhoNil])) →
    WeakBackwardOutcome ({ "ns_z" } : Finset String)
      (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none rhoNil])) :=
  weak_backward_reflection_nonRF_admin_seed_canary_nonempty_of_obsSuperset
    (subset_pair_left "ns_z" "aux")

/-- Non-empty observation canary for the generic RF-step SC-source `piStep` wrapper. -/
theorem weak_backward_outcome_piStep_rf_step_of_SC_source_at_canary_nonempty :
    WeakBackwardOutcome ({ "alpha" } : Finset String)
      (encode canaryCommProc "n_custom" "v_custom") :=
  weak_backward_outcome_piStep_rf_step_of_SC_source_at
    (ForwardSimulation.ReducesRF.comm "alpha" "u" "w" .nil)
    canaryComm_rf canaryComm_safe "n_custom" "v_custom" (.refl _)

/-- Non-empty canary for the generic RF-step one-step target-sensitive backward endpoint. -/
theorem weak_backward_reflection_step_rfStepAt_target_sensitive_canary_nonempty :
    ∃ tgt,
      Nonempty ((encode canaryCommProc "n_custom" "v_custom") ⇝ᵈ tgt) ∧
      (Nonempty (RhoCalculus.Reduction.Reduces (encode canaryCommProc "n_custom" "v_custom") tgt) ∧
        ReflectedPiStep ({ "alpha" } : Finset String)
          (encode canaryCommProc "n_custom" "v_custom")) := by
  have hcore : ∃ tgt, Nonempty ((encode canaryCommProc "n_custom" "v_custom") ⇝ tgt) := by
    simpa [canaryCommProc, encode, rhoPar, rhoInput, rhoOutput, rhoDrop, piNameToRhoName] using
      (BackwardNormalization.comm_exists_from_encoded_source_via_canInteract
        "alpha" "u" "w" .nil ("n_custom" ++ "_L") "v_custom" [])
  rcases hcore with ⟨tgt, hcoreStep⟩
  have hstepD : Nonempty ((encode canaryCommProc "n_custom" "v_custom") ⇝ᵈ tgt) :=
    ⟨.core (Classical.choice hcoreStep)⟩
  exact ⟨tgt, hstepD,
    weak_backward_reflection_step_rfStepAt_target_sensitive
      canaryCommProc (Process.nil.substitute "u" "w") "n_custom" "v_custom"
      (.comm "alpha" "u" "w" .nil) canaryComm_rf canaryComm_safe (.refl _) hstepD⟩

/-- Non-empty observation canary for the generic RF-step star-level
trace-sensitive target-sensitive backward endpoint. -/
theorem weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive_canary_nonempty :
    encode canaryCommProc "n_custom" "v_custom" = encode canaryCommProc "n_custom" "v_custom" ∨
    DerivedTraceHead (encode canaryCommProc "n_custom" "v_custom")
      (encode canaryCommProc "n_custom" "v_custom") (fun mid =>
        Nonempty (RhoCalculus.Reduction.Reduces (encode canaryCommProc "n_custom" "v_custom") mid) ∧
        ReflectedPiStep ({ "alpha" } : Finset String)
          (encode canaryCommProc "n_custom" "v_custom")) :=
  weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive
    canaryCommProc (Process.nil.substitute "u" "w") "n_custom" "v_custom"
    (.comm "alpha" "u" "w" .nil) canaryComm_rf canaryComm_safe (.refl _) ⟨.refl _⟩

/-- Observation-set weakening regression for the generic RF-step star-level
trace-sensitive target-sensitive endpoint. -/
theorem weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive_canary_nonempty_of_obsSuperset :
    encode canaryCommProc "n_custom" "v_custom" = encode canaryCommProc "n_custom" "v_custom" ∨
    DerivedTraceHead (encode canaryCommProc "n_custom" "v_custom")
      (encode canaryCommProc "n_custom" "v_custom") (fun mid =>
        Nonempty (RhoCalculus.Reduction.Reduces (encode canaryCommProc "n_custom" "v_custom") mid) ∧
        ReflectedPiStep ({ "alpha" } : Finset String)
          (encode canaryCommProc "n_custom" "v_custom")) :=
  weak_backward_reflection_star_rfStepAt_trace_sensitive_target_sensitive_of_obsSuperset
    (Nsup := ({ "alpha", "aux" } : Finset String)) (subset_pair_left "alpha" "aux")
    canaryCommProc (Process.nil.substitute "u" "w") "n_custom" "v_custom"
    (.comm "alpha" "u" "w" .nil) canaryComm_rf canaryComm_safe (.refl _) ⟨.refl _⟩

/-- Non-empty observation canary for the fresh star-level outcome wrapper over `rfStepAt` sources. -/
theorem weak_backward_outcome_fresh_of_encodedSC_star_source_fresh_canary_nonempty :
    ∃ seeds,
      WeakBackwardOutcomeFreshAt ({ "alpha" } : Finset String)
        (encode canaryCommProc "n_custom" "v_custom") seeds := by
  have hobs : ({ "alpha" } : Finset String) ⊆ canaryCommProc.freeNames := by
    intro a ha; simp at ha; subst a
    exact Finset.mem_insert_self "alpha" ({"w"} : Finset String)
  have hfresh : EncodingFreshAt canaryCommProc "n_custom" "v_custom" := by
    simp [EncodingFreshAt, Process.freeNames]
  exact weak_backward_outcome_fresh_of_encodedSC_star_source_fresh
    (encodedSC_step_classifier_rfStepAt_fresh
      canaryCommProc (Process.nil.substitute "u" "w") "n_custom" "v_custom"
      (.comm "alpha" "u" "w" .nil) canaryComm_rf canaryComm_safe (.refl _) hobs hfresh)
    ⟨.refl _⟩

/-- Regression: combined admin + piStep weakening in one statement. -/
theorem weak_backward_outcome_admin_and_piStep_obs_superset_regression
    (hnu : WeakBackwardOutcome ({ "v_init", "aux" } : Finset String)
      (rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none rhoNil])))
    (hcomm : WeakBackwardOutcome ({ "a", "aux" } : Finset String)
      (encode (Process.par (Process.input "a" "y" .nil) (Process.output "a" "z"))
        "n_init" "v_init")) :
    WeakBackwardOutcome ({ "v_init" } : Finset String)
      (rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none rhoNil])) ∧
    WeakBackwardOutcome ({ "a" } : Finset String)
      (encode (Process.par (Process.input "a" "y" .nil) (Process.output "a" "z"))
        "n_init" "v_init") :=
  ⟨weak_backward_reflection_nonRF_admin_nu_obs_superset_regression hnu,
    hcomm.mono (subset_pair_left "a" "aux")⟩

/-- Backward outcomes for the three admitted administrative source shapes. -/
abbrev NonRFAdminBackwardOutcomes (N : Finset String)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) : Prop :=
  WeakBackwardOutcome N
    (rhoPar (encode (.nu x P) "n_init" "v_init")
      (.apply "PInput" [.fvar "v_init", .lambda none nuListenerBody])) ∧
  WeakBackwardOutcome N
    (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
      (.apply "PInput" [.fvar "ns_z", .lambda none seedListenerBody])) ∧
  WeakBackwardOutcome N (encode (.replicate xr yr Pr) n v)

/-- Both directions of the administrative observation for the derived
encoding, with the observer's name set explicit. -/
abbrev NonRFAdminOutcome (N : Finset String)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) : Prop :=
  ReplicationUnfoldOutcome N xr yr Pr n v ∧
  NuAdminOutcome N x P nuListenerBody seedListenerBody ∧
  NonRFAdminBackwardOutcomes N x P nuListenerBody seedListenerBody xr yr Pr n v

private theorem nonRF_admin_backward_outcomes {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) :
    NonRFAdminBackwardOutcomes N x P nuListenerBody seedListenerBody xr yr Pr n v :=
  ⟨weak_backward_reflection_nonRF_admin (.nuListener x P "n_init" "v_init" nuListenerBody),
    weak_backward_reflection_nonRF_admin
      (.seedListener "ns_x" "ns_z" "v_init" "ns_seed" seedListenerBody),
    weak_backward_reflection_nonRF_admin (.replicate xr yr Pr n v)⟩

/-- Restrict the observer while retaining the existing rewrite traces and
endpoints. Only the weak bisimulations and backward outcomes are projected. -/
theorem NonRFAdminOutcome.mono {N Nsup : Finset String} {x xr yr : Name} {P Pr : Process}
    {nuListenerBody seedListenerBody : Pattern} {n v : String}
    (outcome : NonRFAdminOutcome Nsup x P nuListenerBody seedListenerBody xr yr Pr n v)
    (subset : N ⊆ Nsup) : NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v := by
  rcases outcome with ⟨⟨Trep, repTrace, repBisim⟩,
    ⟨Tnu, Tseed, TrepNu, encoding, trace, swap, nuBisim, seedBisim, repNuBisim⟩,
    nuBack, seedBack, repBack⟩
  exact ⟨⟨Trep, repTrace, repBisim.mono subset⟩,
    ⟨Tnu, Tseed, TrepNu, encoding, trace, swap, nuBisim.mono subset, seedBisim.mono subset,
      repNuBisim.mono subset⟩, nuBack.mono subset, seedBack.mono subset, repBack.mono subset⟩

/-- Full non-RF admin correspondence (both directions, derived weak form). -/
theorem full_nonRF_admin_correspondence_bidir {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) :
    NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v := by
  obtain ⟨rep, nu⟩ := full_nonRF_forward_correspondence_derived
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v
  exact ⟨rep, nu, nonRF_admin_backward_outcomes x P nuListenerBody seedListenerBody xr yr Pr n v⟩

/-- Freshness-threaded variant of the full non-RF admin bidirectional package. -/
theorem full_nonRF_admin_correspondence_bidir_fresh {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hfresh : EncodingFresh P) :
    NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v := by
  obtain ⟨rep, nu⟩ := full_nonRF_forward_correspondence_derived_fresh
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh
  exact ⟨rep, nu, nonRF_admin_backward_outcomes x P nuListenerBody seedListenerBody xr yr Pr n v⟩

/-- Freshness plus user-observation discipline yields explicit non-interference
of reserved full-encode names alongside the backward/admin outcomes. -/
theorem full_nonRF_admin_correspondence_bidir_fresh_userObs {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    Disjoint N fullEncodeReservedNames ∧
    NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v :=
  ⟨obs_disjoint_reserved_of_subset_freeNames (P := P) (N := N) hobs hfresh,
    full_nonRF_admin_correspondence_bidir_fresh x P nuListenerBody seedListenerBody
      xr yr Pr n v hfresh⟩

/-- Backward reflection package for the combined non-RF administrative closure:
extracts explicit source components and encoded-image witnesses. -/
theorem backward_reflect_fullEncode_nu_admin_progress {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern) :
    ∃ srcNu srcSeed srcRep Tnu Tseed Trep,
      fullEncode (.nu x P) =
        rhoPar (encode (.nu x P) "n_init" "v_init")
          (nameServer "ns_x" "ns_z" "v_init" "ns_seed") ∧
      srcNu = rhoPar (encode (.nu x P) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none nuListenerBody]) ∧
      srcSeed = rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none seedListenerBody]) ∧
      srcRep = encode (.replicate "ns_x" "_drop" .nil) "n_init" "v_init" ∧
      EncodedSC "n_init" "v_init" (encode (.nu x P) "n_init" "v_init") ∧
      EncodedSC "n_init" "v_init" srcRep ∧
      Nonempty ((.collection .hashBag [srcNu, srcSeed, srcRep] none) ⇝ᵈ*
        (.collection .hashBag [Tnu, Tseed, Trep] none)) ∧
      RhoCalculus.StructuralCongruence
        (.collection .hashBag [Tnu, Tseed] none)
        (.collection .hashBag [Tseed, Tnu] none) ∧
      WeakRestrictedBisimD N Tnu
        (.collection .hashBag
          [semanticCommSubst nuListenerBody (.fvar "n_init"),
           rhoInput (.fvar "n_init") x (encode P ("n_init" ++ "_" ++ "n_init") "v_init")] none) ∧
      WeakRestrictedBisimD N Tseed
        (.collection .hashBag
          [semanticCommSubst seedListenerBody (.apply "PDrop" [.fvar "ns_seed"]),
           rhoReplicate (nameServerBody "ns_x" "ns_z" "v_init"),
           dropOperation "ns_x"] none) ∧
      WeakRestrictedBisimD N Trep
        (rhoPar
          (rhoInput (piNameToRhoName "ns_x") "_drop" (encode .nil ("n_init" ++ "_rep") "v_init"))
          (encode (.replicate "ns_x" "_drop" .nil) "n_init" "v_init")) := by
  rcases fullEncode_nu_admin_progress_combined_derived (N := N) x P nuListenerBody seedListenerBody
    with ⟨Tnu, Tseed, Trep, hfull, htrace, hswap, hnu, hseed, hrep⟩
  exact ⟨_, _, _, Tnu, Tseed, Trep, hfull, rfl, rfl, rfl,
    encode_is_EncodedSC (.nu x P) "n_init" "v_init",
    encode_is_EncodedSC (.replicate "ns_x" "_drop" .nil) "n_init" "v_init",
    htrace, hswap, hnu, hseed, hrep⟩

/-- Concrete backward-stage canary. -/
theorem backward_reflect_fullEncode_nu_admin_progress_canary :
    ∃ srcNu srcSeed srcRep Tnu Tseed Trep,
      fullEncode (.nu "x" .nil) =
        rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
          (nameServer "ns_x" "ns_z" "v_init" "ns_seed") ∧
      srcNu = rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none rhoNil]) ∧
      srcSeed = rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none rhoNil]) ∧
      srcRep = encode (.replicate "ns_x" "_drop" .nil) "n_init" "v_init" ∧
      Nonempty ((.collection .hashBag [srcNu, srcSeed, srcRep] none) ⇝ᵈ*
        (.collection .hashBag [Tnu, Tseed, Trep] none)) := by
  rcases backward_reflect_fullEncode_nu_admin_progress (N := ∅) "x" .nil rhoNil rhoNil with
    ⟨srcNu, srcSeed, srcRep, Tnu, Tseed, Trep, hfull, hnuEq, hseedEq, hrepEq, _, _, htrace, _⟩
  exact ⟨srcNu, srcSeed, srcRep, Tnu, Tseed, Trep, hfull, hnuEq, hseedEq, hrepEq, htrace⟩

/-- Nontrivial backward-stage canary with concrete non-`rhoNil` listeners. -/
theorem backward_reflect_fullEncode_nu_admin_progress_canary_nontrivial :
    ∃ srcNu srcSeed srcRep Tnu Tseed Trep,
      srcNu = rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none (.apply "PDrop" [.fvar "k"])]) ∧
      srcSeed = rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none (.apply "NQuote" [.fvar "m"])]) ∧
      srcRep = encode (.replicate "ns_x" "_drop" .nil) "n_init" "v_init" ∧
      Nonempty ((.collection .hashBag [srcNu, srcSeed, srcRep] none) ⇝ᵈ*
        (.collection .hashBag [Tnu, Tseed, Trep] none)) := by
  rcases backward_reflect_fullEncode_nu_admin_progress (N := ∅) "x" .nil
      (.apply "PDrop" [.fvar "k"]) (.apply "NQuote" [.fvar "m"]) with
    ⟨srcNu, srcSeed, srcRep, Tnu, Tseed, Trep, _, hnuEq, hseedEq, hrepEq, _, _, htrace, _⟩
  exact ⟨srcNu, srcSeed, srcRep, Tnu, Tseed, Trep, hnuEq, hseedEq, hrepEq, htrace⟩

/-- Strong nontrivial backward-stage canary:
concrete listeners with encoded-image witnesses and endpoint bisim outputs. -/
theorem backward_reflect_fullEncode_nu_admin_progress_canary_nontrivial_full :
    ∃ srcNu srcSeed srcRep Tnu Tseed Trep,
      fullEncode (.nu "x" .nil) =
        rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
          (nameServer "ns_x" "ns_z" "v_init" "ns_seed") ∧
      srcNu = rhoPar (encode (.nu "x" .nil) "n_init" "v_init")
        (.apply "PInput" [.fvar "v_init", .lambda none (.apply "PDrop" [.fvar "k"])]) ∧
      srcSeed = rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none (.apply "NQuote" [.fvar "m"])]) ∧
      srcRep = encode (.replicate "ns_x" "_drop" .nil) "n_init" "v_init" ∧
      EncodedSC "n_init" "v_init" (encode (.nu "x" .nil) "n_init" "v_init") ∧
      EncodedSC "n_init" "v_init" srcRep ∧
      Nonempty ((.collection .hashBag [srcNu, srcSeed, srcRep] none) ⇝ᵈ*
        (.collection .hashBag [Tnu, Tseed, Trep] none)) ∧
      RhoCalculus.StructuralCongruence
        (.collection .hashBag [Tnu, Tseed] none)
        (.collection .hashBag [Tseed, Tnu] none) ∧
      WeakRestrictedBisimD (∅ : Finset String) Tnu
        (.collection .hashBag
          [semanticCommSubst (.apply "PDrop" [.fvar "k"]) (.fvar "n_init"),
           rhoInput (.fvar "n_init") "x" (encode .nil ("n_init" ++ "_" ++ "n_init") "v_init")] none) ∧
      WeakRestrictedBisimD (∅ : Finset String) Tseed
        (.collection .hashBag
          [semanticCommSubst (.apply "NQuote" [.fvar "m"]) (.apply "PDrop" [.fvar "ns_seed"]),
           rhoReplicate (nameServerBody "ns_x" "ns_z" "v_init"),
           dropOperation "ns_x"] none) ∧
      WeakRestrictedBisimD (∅ : Finset String) Trep
        (rhoPar
          (rhoInput (piNameToRhoName "ns_x") "_drop" (encode .nil ("n_init" ++ "_rep") "v_init"))
          (encode (.replicate "ns_x" "_drop" .nil) "n_init" "v_init")) :=
  backward_reflect_fullEncode_nu_admin_progress (N := ∅) "x" .nil
    (.apply "PDrop" [.fvar "k"]) (.apply "NQuote" [.fvar "m"])

end Mettapedia.Languages.ProcessCalculi.PiCalculus.BackwardAdminReflection
