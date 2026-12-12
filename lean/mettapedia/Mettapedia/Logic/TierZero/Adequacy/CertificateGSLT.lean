module

public import Mettapedia.Logic.TierZero.PresentationPushout
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTOpen
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceKernelReachability

/-!
# The open judgments of a validated certificate GSLT on the tier-zero walk

A node is the original rule identifier and its ordered arguments. Instantiation uses
the validated calculus's own rule interpreter, including its scope checks. The model
on the other side of the equivalence has explicit premise positions and explicitly
ordered vectors of open derivations. Taking inhabitation forgets proof distinctions.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.GSLT

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open InferenceChecker CertificateGSLT TierZero.PresentationTransport

def presentation (d : ValidatedCalculusLanguageDef) : Presentation where
  J := Pattern
  R := RuleInstance
  A := Unit
  inst ri _ := instantiateRule? d ri
  side _ := false

instance (d : ValidatedCalculusLanguageDef) : DecidableEq (presentation d).J :=
  inferInstanceAs (DecidableEq Pattern)

private theorem orderedChildren {d : ValidatedCalculusLanguageDef} {Γ : List Pattern}
    (ps : List Pattern) (h : ∀ p ∈ ps, Nonempty (OpenDerivation d Γ p)) :
    Nonempty (OpenDerivationList d Γ ps) := by
  induction ps with
  | nil => exact ⟨.nil⟩
  | cons p ps ih =>
    obtain ⟨head⟩ := h p (by simp)
    obtain ⟨tail⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ⟨.cons head tail⟩

theorem derives_iff_open (d : ValidatedCalculusLanguageDef) (Γ : List Pattern) (goal : Pattern) :
    Derivable (presentation d) Γ goal ↔ Nonempty (OpenDerivation d Γ goal) := by
  constructor
  · intro derived
    have closed : Closed (presentation d) {p | Nonempty (OpenDerivation d Γ p)} := by
      intro ri _ ps c inst children
      obtain ⟨ds⟩ := orderedChildren ps (fun p hp => children p (mem_obligations.mpr ⟨hp,rfl⟩))
      exact ⟨.byRule ri (instantiateRule?_eq_some_iff_application.mp inst) ds⟩
    apply closed.contains _ derived
    intro p hp
    obtain ⟨i,hi⟩ := List.get_of_mem hp
    exact hi ▸ ⟨OpenDerivation.assumption i⟩
  · rintro ⟨derived⟩
    apply derived.sound_of_ruleApplications (Derivable (presentation d) Γ) _ (fun _ m => .hyp m)
    intro ri ps c app children
    exact .rule (r := ri) (a := ()) (instantiateRule?_eq_some_iff_application.mpr app)
      (fun p hp _ => children p hp)

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceKernelReachability (Reaches reaches_iff_derivation)

/-- A finite tier-zero check and an ordinary protected Transform run yield the same
closed judgments for every validated GSLT inference catalogue. -/
theorem accepts_iff_protected_run (d : ValidatedCalculusLanguageDef) (j : Pattern) :
    (∃ proof root, check (P := presentation d) [] proof root j = true) ↔ Reaches d j := by
  refine (check_iff_derivable (P := presentation d) [] j).trans ((derives_iff_open d [] j).trans ?_)
  apply Iff.trans _ (reaches_iff_derivation d j).symm
  exact ⟨fun ⟨p⟩ => ⟨p.close⟩, fun ⟨p⟩ => ⟨OpenDerivation.ofClosed p⟩⟩

/-- It is enough, and necessary, to derive each translated rule from its original
children for a proposed passage between two GSLT presentations to preserve all open
judgments. The target derivation can take arbitrarily many inference steps. -/
theorem translates_iff_rule_images (d e : ValidatedCalculusLanguageDef) (f : Pattern → Pattern) :
    (∀ Γ j, Nonempty (OpenDerivation d Γ j) → Nonempty (OpenDerivation e (Γ.map f) (f j))) ↔
      ∀ ri ps c, RuleApplication d ri ps c → Nonempty (OpenDerivation e (ps.map f) (f c)) := by
  constructor
  · intro h ri ps c app
    apply h
    obtain ⟨ds⟩ := orderedChildren (d := d) (Γ := ps) ps (fun _ hp => by
      obtain ⟨i,hi⟩ := List.get_of_mem hp
      exact hi ▸ ⟨OpenDerivation.assumption i⟩)
    exact ⟨.byRule ri app ds⟩
  · intro h Γ j hj
    apply (derives_iff_open e _ _).mp
    apply (implements_iff_preserves (P := presentation d) (Q := presentation e) f).mp _ Γ j
      ((derives_iff_open d Γ j).mpr hj)
    intro ri _ ps c inst
    have openProof := h ri ps c (instantiateRule?_eq_some_iff_application.mp inst)
    have exactPremises : obligations (presentation d) ps = ps := by
      change ps.filter (fun _ => true) = ps
      exact List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [exactPremises]
    exact (derives_iff_open e _ _).mpr openProof

/-- Attaching an extension at its declared GSLT interface leaves the host's old
open judgments exactly as before when the extension reflects interface derivability.
The generated result is a consequence presentation over the glued alphabet. -/
theorem attachment_iff_open (base host ext : ValidatedCalculusLanguageDef)
    (h : Pushout.Translation (presentation base) (presentation host))
    (e : Pushout.Translation (presentation base) (presentation ext))
    (reflects : ∀ Γ j, Nonempty (OpenDerivation ext (Γ.map e.1) (e.1 j)) →
      Nonempty (OpenDerivation base Γ j))
    (Γ : List Pattern) (j : Pattern) :
    Derivable (Pushout.presentation h e) (Γ.map (Pushout.left h e)) (Pushout.left h e j) ↔
      Nonempty (OpenDerivation host Γ j) := by
  have reflectsBase : Reflects (presentation base) (presentation ext) e.1 :=
    fun Δ q d => (derives_iff_open base _ _).mpr (reflects Δ q ((derives_iff_open ext _ _).mp d))
  constructor
  · intro d
    exact (derives_iff_open host Γ j).mp ((Pushout.left_reflects_of_right_reflects h e reflectsBase) Γ j d)
  · intro d
    exact (Pushout.inclusions h e).1 Γ j ((derives_iff_open host Γ j).mpr d)

end Mettapedia.Logic.TierZero.Adequacy.GSLT
