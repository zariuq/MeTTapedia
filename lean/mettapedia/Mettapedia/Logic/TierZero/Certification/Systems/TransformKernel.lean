module

public import Mettapedia.Logic.TierZero.Certification.Signature
public import Mettapedia.Logic.TierZero.Rights
public import Mettapedia.Logic.TierZero.LogicalFramework.Rules
public import Mettapedia.GSLT.LanguageDef.KernelAuthority

/-!
# The transform kernel on its own terms: a sealed store and the proof lists it checks

The transform kernel is judged here against its own logic and its own artifacts. Its logic is a
tier-0 presentation (`TierZero.Presentation`): rule instances with premises and side conditions
that the kernel decides, read through the signature of the presentation with hypotheses
(`ofPresentation`), whose provability is tier-0 derivability (`derivable_iff_provable`).

* **LCF: the sealed store** (`TierZero.Rights`). Kernel steps work over private obligations and
  theorems; clients only submit rule instances. Kernel runs make every derivable judgment a
  theorem (`store_complete`), so the store's theorems are exactly the provable judgments
  (`store_theorem_iff`), soundness being `TierZero.reachable_theorem_derivable`. With
  client-writable obligations every judgment becomes a theorem
  (`TierZero.forgery_of_writable_obligations`): the seal is what makes the store an LCF kernel.
* **De Bruijn: the proof lists.** The kernel's own certificates are proof lists: one node per rule
  firing, naming the rule, its instance and the children it cites (hypotheses or earlier nodes),
  and a root. The tier-0 walk (`TierZero.check`) has exact authority for the provability of the
  presentation's signature (`presentationChecker`, `presentationChecker_authority`). Over rules
  given as data, the logical framework's walk (`ProofReconstruction.checkImplicit`) has exact authority for
  every rule table whose rules are determined (`table_accepts_iff_provable`,
  `TransformKernel.tableChecker_authority`).
* **Both styles accept the same judgments** (`store_iff_check`, `store_iff_checkImplicit`).
  `compact_to_store` replays even the unused nodes and preserves the root in the original order.
* **The Poincaré axis.** The kernel is tier 0 for its rules: each node is one firing, and the
  only computation is the decision of side conditions, which the presentation fixes as part of
  the logic (`Presentation.side`).

Controls: in the two-rule presentation of implication (`TierZero.Controls.pres`), a proof of
`q → p` from `p` is accepted, so that judgment is provable; the atom `p` is not provable from no
hypotheses, so no proof list certifies it and no run of the sealed store makes it a theorem
(`TransformKernel.Controls`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification

open Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.Logic.TierZero
open _root_.Relation

universe u

/-! ## The sealed store: an LCF kernel in the tier-0 kernel's own steps -/

section Store

variable {P : Presentation.{u}}

/-- Theorems only accumulate under kernel steps. -/
theorem KStep.thms_subset {s t : KStore P} (h : KStep s t) : s.thms ⊆ t.thms := by
  cases h with
  | «open» => exact fun _ m => m
  | dischargeTheorem => exact fun _ m => m
  | dischargeSide => exact fun _ m => m
  | close => exact fun _ m => List.mem_cons_of_mem _ m
  | rotate => exact fun _ m => m

theorem reach_thms_subset {s t : KStore P} (h : ReflTransGen KStep s t) : s.thms ⊆ t.thms := by
  induction h with
  | refl => exact fun _ m => m
  | tail _ step ih => exact fun _ m => KStep.thms_subset step (ih m)

/-- Discharging the premises of the first obligation, one by one. -/
theorem discharge_all {c : P.J} {rest : List (P.J × List P.J)} {thms : List P.J} :
    ∀ ps : List P.J, (∀ p ∈ ps, P.side p = false → p ∈ thms) →
      ReflTransGen KStep (⟨(c, ps) :: rest, thms⟩ : KStore P) ⟨(c, []) :: rest, thms⟩
  | [], _ => ReflTransGen.refl
  | p :: ps, h => by
      have later :=
        discharge_all (c := c) (rest := rest) ps fun q m => h q (List.mem_cons_of_mem _ m)
      by_cases sp : P.side p = true
      · exact ReflTransGen.head (KStep.dischargeSide (s := ⟨(c, p :: ps) :: rest, thms⟩) rfl sp)
          later
      · exact ReflTransGen.head (KStep.dischargeTheorem (s := ⟨(c, p :: ps) :: rest, thms⟩) rfl
          (h p List.mem_cons_self (by simpa using sp))) later

/-- What a kernel run achieves for one judgment: from any store, it becomes a theorem, the
obligations are as they were, and earlier theorems stay. -/
def Achievable (j : P.J) : Prop :=
  ∀ s : KStore P, ∃ t, ReflTransGen KStep s t ∧ t.obs = s.obs ∧ s.thms ⊆ t.thms ∧ j ∈ t.thms

/-- Achieving a list of premises, one after another. -/
theorem gather {ps : List P.J} (each : ∀ p ∈ ps, P.side p = false → Achievable p) :
    ∀ qs : List P.J, (∀ q ∈ qs, q ∈ ps) → ∀ s : KStore P, ∃ t,
      ReflTransGen KStep s t ∧ t.obs = s.obs ∧ s.thms ⊆ t.thms ∧
        ∀ q ∈ qs, P.side q = false → q ∈ t.thms
  | [], _, s => ⟨s, ReflTransGen.refl, rfl, fun _ m => m, by simp⟩
  | q :: qs, sub, s => by
      obtain ⟨t₁, run₁, obs₁, grow₁, ready₁⟩ :=
        gather each qs (fun x m => sub x (List.mem_cons_of_mem _ m)) s
      by_cases sq : P.side q = false
      · obtain ⟨t₂, run₂, obs₂, grow₂, mem₂⟩ := each q (sub q List.mem_cons_self) sq t₁
        refine ⟨t₂, run₁.trans run₂, obs₂.trans obs₁, fun x m => grow₂ (grow₁ m), ?_⟩
        intro x m side
        rcases List.mem_cons.mp m with rfl | m
        · exact mem₂
        · exact grow₂ (ready₁ x m side)
      · refine ⟨t₁, run₁, obs₁, grow₁, ?_⟩
        intro x m side
        rcases List.mem_cons.mp m with rfl | m
        · exact absurd side sq
        · exact ready₁ x m side

/-- **Completeness of the sealed store**: kernel steps make every derivable judgment a theorem. -/
theorem store_complete {j : P.J} (h : Derivable P [] j) : Achievable j := by
  induction h with
  | hyp mem => exact absurd mem List.not_mem_nil
  | @rule r a ps c hi _ ih =>
      intro s
      obtain ⟨t₁, run₁, obs₁, grow₁, ready⟩ := gather ih ps (fun _ m => m) s
      refine ⟨⟨t₁.obs, c :: t₁.thms⟩, ?_, obs₁, fun _ m => List.mem_cons_of_mem _ (grow₁ m),
        List.mem_cons_self⟩
      have opened : KStep t₁ ⟨(c, ps) :: t₁.obs, t₁.thms⟩ := KStep.open hi
      have discharged := discharge_all (c := c) (rest := t₁.obs) (thms := t₁.thms) ps ready
      have closed : KStep (⟨(c, []) :: t₁.obs, t₁.thms⟩ : KStore P) ⟨t₁.obs, c :: t₁.thms⟩ :=
        KStep.close rfl
      exact (run₁.tail opened).trans (discharged.tail closed)

/-- **The sealed store's theorems are exactly the provable judgments** of the presentation's
signature. -/
theorem store_theorem_iff (j : P.J) :
    (∃ t, ReflTransGen KStep (⟨[], []⟩ : KStore P) t ∧ j ∈ t.thms) ↔
      (ofPresentation P []).signature.Provable j := by
  rw [← derivable_iff_provable]
  constructor
  · rintro ⟨t, reach, mem⟩
    exact reachable_theorem_derivable reach j mem
  · intro h
    obtain ⟨t, reach, _, _, mem⟩ := store_complete h ⟨[], []⟩
    exact ⟨t, reach, mem⟩

/-- The tier-0 checker as a de Bruijn checker of the presentation's signature: a certificate is a
proof list and a root. -/
def presentationChecker [DecidableEq P.J] (hyps : List P.J) :
    Mettapedia.GSLT.LanguageDef.KernelAuthority.Checker P.J (List (Node P) × Kid) where
  check j x := check (P := P) hyps x.1 x.2 j

theorem presentationChecker_authority [DecidableEq P.J] (hyps : List P.J) :
    (presentationChecker (P := P) hyps).Authority (ofPresentation P hyps).signature.Provable where
  sound j x accepted := (check_iff_provable P hyps j).mp ⟨x.1, x.2, accepted⟩
  complete j provable := by
    obtain ⟨proof, root, ok⟩ := (check_iff_provable P hyps j).mpr provable
    exact ⟨(proof, root), ok⟩

/-- **The tier-0 kernel's two styles accept the same judgments**: a judgment is a theorem of
some reachable sealed store exactly when some proof list certifies it. -/
theorem store_iff_check [DecidableEq P.J] (j : P.J) :
    (∃ t, ReflTransGen KStep (⟨[], []⟩ : KStore P) t ∧ j ∈ t.thms) ↔
      ∃ proof root, check (P := P) [] proof root j = true :=
  (store_theorem_iff j).trans (check_iff_provable P [] j).symm

end Store

/-! ## Replaying a particular certificate in the sealed store

The initial facts are precisely the fixed hypotheses. The client never
writes to the theorem store during replay. The list walk appends results,
whereas the store puts the latest theorem first. -/

variable {P : Presentation.{u}}

def storeOf (hyps : List P.J) (s : TierZero.State P) : KStore P :=
  ⟨s.ob.toList.map (fun o => (o.1, o.2.1)), s.done.reverse ++ hyps⟩

private theorem cited {hyps done : List P.J} {k : Kid} {p : P.J}
    (found : lookup hyps done k = some p) : p ∈ done.reverse ++ hyps := by
  cases k with
  | hyp i => exact List.mem_append_right _ (List.mem_of_getElem? found)
  | node n => exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_of_getElem? found))

/-- Each step of the explicit certificate is one kernel operation. -/
theorem step_store {hyps : List P.J} {s t : TierZero.State P} (step : Step hyps s t) :
    KStep (storeOf hyps s) (storeOf hyps t) := by
  cases step with
  | «open» hi => exact KStep.open hi
  | dischargeChild _ h => exact KStep.dischargeTheorem rfl (cited h)
  | dischargeSide sp => exact KStep.dischargeSide rfl sp
  | @close done c walk =>
    simp only [storeOf, List.reverse_append, List.reverse_singleton, List.cons_append]
    exact KStep.close rfl

theorem steps_store {hyps : List P.J} {s t : TierZero.State P}
    (run : ReflTransGen (Step hyps) s t) :
    ReflTransGen KStep (storeOf hyps s) (storeOf hyps t) := by
  induction run with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step_store step)

variable [DecidableEq P.J]

/-- The sealed run produces the actual sequence of node conclusions, including
unused nodes. The same root names the original goal. -/
theorem compact_to_store (M : ProofReconstruction.Matcher P) {hyps : List P.J}
    {proof : List (ProofReconstruction.ImplicitNode P)} {root : Kid} {goal : P.J}
    (ok : ProofReconstruction.checkImplicit M hyps proof root goal = true) :
    ∃ out, ProofReconstruction.replayImplicit M hyps [] proof = some out ∧ lookup hyps out root = some goal ∧
      ReflTransGen KStep (⟨[],hyps⟩ : KStore P) ⟨[],out.reverse ++ hyps⟩ := by
  unfold ProofReconstruction.checkImplicit at ok
  cases run : ProofReconstruction.replayImplicit M hyps [] proof with
  | none => simp [run] at ok
  | some out =>
    obtain ⟨full,_,walk⟩ := ProofReconstruction.replayImplicit_sound M hyps [] proof out run
    exact ⟨out,rfl,by simpa [run] using ok,steps_store (run_steps [] full out walk)⟩

/-- Clients may replace compact replay by sealed construction with exactly
the same initial assumptions. The two sides quantify over different artifacts. -/
theorem store_iff_checkImplicit (M : ProofReconstruction.Matcher P) (hyps : List P.J) (goal : P.J) :
    (∃ t, ReflTransGen KStep (⟨[],hyps⟩ : KStore P) t ∧ goal ∈ t.thms) ↔
      ∃ proof root, ProofReconstruction.checkImplicit M hyps proof root goal = true := by
  constructor
  · rintro ⟨t,run,mem⟩
    exact (ProofReconstruction.checkImplicit_iff_derivable M hyps goal).mpr
      (reachable_derivable_from run goal mem)
  · rintro ⟨_,_,ok⟩
    obtain ⟨out,_,found,run⟩ := compact_to_store M ok
    exact ⟨_,run,cited found⟩

#print axioms compact_to_store
#print axioms store_iff_checkImplicit

/-! ## Rule tables of the logical framework -/

section Tables

open Mettapedia.Logic.TierZero.LogicalFramework

/-- **The logical framework's checker decides the provability of every rule table's
signature.** -/
theorem table_accepts_iff_provable {R : Type} (env : Env R) (fr : Frame) (wf : EnvDetermined env)
    (hyps : List Tm) (goal : Tm) :
    (∃ proof root, ProofReconstruction.checkImplicit (matcherOf env fr wf) hyps proof root goal = true) ↔
      (ofPresentation (presOf env fr) hyps).signature.Provable goal :=
  (accepts_iff_derivable env fr wf hyps goal).trans
    (derivable_iff_provable (presOf env fr) hyps goal)

end Tables

end Mettapedia.Logic.TierZero.Certification

namespace Mettapedia.Logic.TierZero.Certification.Systems.TransformKernel

open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)

/-- The logical framework's walk over a rule table, as a checker of goals: a certificate is a
proof list and a root. -/
def tableChecker {R : Type} (env : Env R) (fr : Frame) (wf : EnvDetermined env)
    (hyps : List Tm) : Checker Tm (List (ProofReconstruction.ImplicitNode (presOf env fr)) × Kid) where
  check goal certificate :=
    ProofReconstruction.checkImplicit (matcherOf env fr wf) hyps certificate.1 certificate.2 goal

/-- **The transform kernel meets the de Bruijn criterion over rule tables**: its walk has exact
authority for the provability of every determined rule table's signature. -/
theorem tableChecker_authority {R : Type} (env : Env R) (fr : Frame) (wf : EnvDetermined env)
    (hyps : List Tm) :
    (tableChecker env fr wf hyps).Authority (ofPresentation (presOf env fr) hyps).signature.Provable
    where
  sound goal certificate accepted :=
    (table_accepts_iff_provable env fr wf hyps goal).mp ⟨certificate.1, certificate.2, accepted⟩
  complete goal provable := by
    obtain ⟨proof, root, accepted⟩ := (table_accepts_iff_provable env fr wf hyps goal).mpr provable
    exact ⟨(proof, root), accepted⟩

namespace Controls

open Mettapedia.Logic.TierZero.Controls

/-- An accepted proof list: from `p`, rule `k` and then `mp` prove `q → p`. -/
theorem good_provable : (ofPresentation pres [p]).signature.Provable (F.imp q p) :=
  (presentationChecker_authority (P := pres) [p]).sound _ (good, .node 1) good_accepted

/-- The atom `p` is not provable from no hypotheses. -/
theorem atom_unprovable : ¬ (ofPresentation pres []).signature.Provable (F.atom 0) :=
  fun provable => p_underivable ((derivable_iff_provable pres [] _).mpr provable)

/-- So no proof list certifies it, whoever wrote it. -/
theorem atom_refused (certificate : List (Node pres) × Kid) :
    (presentationChecker (P := pres) []).check (F.atom 0) certificate = false := by
  cases accepted : (presentationChecker (P := pres) []).check (F.atom 0) certificate
  · rfl
  · exact absurd ((presentationChecker_authority (P := pres) []).sound _ _ accepted)
      atom_unprovable

/-- And no run of the sealed store makes it a theorem. -/
theorem atom_never_stored :
    ¬ ∃ t, Relation.ReflTransGen KStep (⟨[], []⟩ : KStore pres) t ∧ F.atom 0 ∈ t.thms :=
  fun stored => atom_unprovable ((store_theorem_iff _).mp stored)

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.TransformKernel
