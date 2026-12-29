module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeStability
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeQuotient
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientReduction

/-!
# Formation of newly exposed types

The equality used by a quotient lift must be usable in a safe
declaration. This follows for every history whose policy excludes
unsafe blocks. Without such a policy only the installed quotient
needs a check about equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event)
open LeanDeclarations.Revised
open QuotientReduction (EqAllowedAt installed_visible_quot)
open Lean4Lean (VLevel)

namespace TypeFormation

variable {t u : Theory} {e : Event} {p : AxiomPolicy} {ci : ConstInfo} {U : Nat}
    {ls : List VLevel} {n : _root_.Lean.Name}

def Protected (t : Theory) := t.revision.Installed t.env → EqAllowedAt t .safe

theorem Protected.of_history (pinned : p.allowUnsafe = false) (issued : Revision.History p t) :
    Protected t := by
  intro installed c seen
  obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := (installed_visible_quot installed).2.2.2.2
  obtain rfl := Option.some.inj (seen.symm.trans eq)
  exact protected_lookup pinned issued eq trivial

theorem Protected.restrict (ok : Protected u) (more : Grows t u) : Protected t := by
  intro installed c seen
  rw [more.revision] at installed
  exact ok (installed.mono more.names) c (more.visible.lookup seen)

theorem quotient_record (ok : Protected t) (installed : t.revision.Installed t.env)
    (member : ci ∈ t.revision.quotientConstants) :
    RevisionProducts.Formed t .safe ci.hideProof.uvars [] ci.hideProof.type := by
  obtain ⟨q,mk,_,_,eq⟩ := installed_visible_quot installed
  simp only [Revision.quotientConstants,quotInfos,List.tail_cons,List.mem_cons,
    List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact Quotient.former _
  · exact Quotient.constructor q
  · exact Quotient.lift q eq (ok installed)
  · exact Quotient.induction q mk

theorem fresh (valid : t.Valid) (protectedEq : Protected (e.commit t)) (step : Admits p t e)
    (member : ci ∈ records t e) (allowed : constAllowed .safe ci.hideProof) :
    RevisionProducts.Formed (stage t e) .safe ci.hideProof.uvars [] ci.hideProof.type := by
  cases e with
  | constant =>
    obtain rfl := List.mem_singleton.mp member
    exact grow (ordinary (constant_iff.mp step).2.2 allowed) (extends_prior valid step)
  | simultaneous U s ds =>
    have risk := (simultaneous_iff.mp step).safety
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    cases s with
    | safe => exact (risk rfl).elim
    | «partial» => exact (allowed.2 rfl rfl).elim
    | «unsafe» => cases allowed.1 rfl
  | quotient =>
    exact quotient_record (protectedEq.restrict (finish t .quotient))
      (quotient_iff.mp step).1.installed member
  | family => exact safe_record valid (family_iff.mp step).1 member allowed

theorem at_stage (valid : t.Valid) (protectedEq : Protected (e.commit t)) (step : Admits p t e)
    (stable : Stable t e) (known : Signature t .safe)
    (hit : (stage t e).visible.lookup n = some ci) (allowed : constAllowed .safe ci)
    (wf : ∀ l ∈ ls, l.WF U) (size : ls.length = ci.uvars) :
    RevisionProducts.Formed (stage t e) .safe U [] (ci.type.instL ls) := by
  rw [visible] at hit
  rcases origin valid step hit with prior | ⟨_,member,rfl⟩
  · exact grow (known.constant prior allowed wf size) (extends_prior valid step)
  · exact (stable.constant _ member allowed).specialize
      (lawful valid step) (fresh valid protectedEq step member allowed) wf size

end TypeFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
