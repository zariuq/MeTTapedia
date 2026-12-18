module

public import Mettapedia.Logic.TierZero.Certification.Framework
public import Mettapedia.Logic.TierZero.Certification.DeBruijn
public import Mettapedia.Logic.TierZero.Certification.Systems.TransformKernel
public import Mettapedia.Logic.TierZero.Adequacy.HOLWorlds
public import Mettapedia.Logic.TierZero.Adequacy.RhoPresAdequacy
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresComplete
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresControls
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Soundness

/-!
# The logics hosted on the tier-0 kernel

The tier-0 kernel meets the criterion on its own terms in both styles, a sealed store and the
proof lists it checks (`Systems.TransformKernel`): every rule table of the logical framework
(rules as data, side conditions decided by the kernel) is a signature whose provability the
kernel's walk decides (`table_accepts_iff_provable`). This file takes the logics the kernel hosts
as rule tables, and asks how their signatures relate to independent references. Hosting is a
property of the kernel and of the encoding, not of the hosted system: the hosted logic's own
checker does not enter (`Criterion`).

## The hosted logics

* HOL Light's kernel with `T_DEF`, as rules (`Adequacy.HOL.Controls.worldRules`), is a rule table
  with determined rules (`hol_determined`, `hol_accepts_iff_provable`).
* The rho calculus as rules (`Adequacy.Rho.rhoRules`) is an instance with **two-way adequacy at
  the level of provability** against the in-tree reference semantics: a step is provable from
  cited terms in its signature exactly when the reference steps (`rho_step_iff_provable`), and the
  checker accepts a certificate exactly then (`rho_accepts_iff_step`). Both sides are
  propositions, so this is an equivalence of truncations; derivation-level adequacy
  (`SignatureMap.equiv`) would need the reference's derivations as data.
* **HOL Light elaborates to OpenTheory's rules**: every theorem the logical framework's walk
  accepts under an owner's HOL declarations is, as a sequent, provable in the signature of the
  nine pinned OpenTheory primitive rules under the receiver's axiom policy
  (`hol_walk_provable_openTheory`, from `Adequacy.HOL.owner_walk_sound`). This is the elaboration
  of an LCF-style kernel to an independent reference, in the tree.
* Lean's logic as rules (`Adequacy.LeanCore.leanRules`) is an instance in the same sense: the
  encoding of `Γ ⊢ e ≡ e' : A` is provable from cited terms in its signature exactly when
  lean4lean's declarative judgment holds (`lean_isDefEq_iff_provable`).

## Derivation level: exactly where the references stop it

Both references are propositions (`VEnv.IsDefEq`, and the rho calculus's congruence, equivalence,
substitution and step relations), so their proofs carry no structure to be in bijection with.
Derivation-level adequacy against a proposition holds exactly at the judgments with at most one
derivation, provable exactly when the proposition holds (`Signature.equiv_prop_iff`).
Syntax-directed signatures have at most one derivation per judgment
(`Signature.derivation_subsingleton`; positive control `Controls.evenSig_equiv`). Derivations
multiply at a rule that asks for its own conclusion (`Signature.loop_ne`), and along two rules
that ask for each other's conclusions, as symmetry does (`Signature.cycle_ne`), by the
well-foundedness of subderivations (`Signature.child_acc`). The symmetry rule of each
presentation (`rhoSymm`, `leanSymm`) has one premise position, which reads the swapped judgment
(`rhoSymm_premise`, `leanSymm_premise`). So derivation-level adequacy fails at every provable
structural congruence of the rho presentation (`rho_sc_no_equiv_prop`) and at every provable
judgment `lean.eq g e e' t` of the Lean presentation, typing included (`lean_eq_no_equiv_prop`),
from any cited terms; neither is vacuous (`rho_sc0_provable`, `lean_polyId_no_equiv_prop`).
Derivation-level adequacy needs a proof-relevant reference whose rules correspond one to one
(`SignatureMap.Adequate`); the tree's proof-relevant rho reduction `Reduction.Reduces` is not one,
since its `equiv` case carries congruence as a proposition and its `par` cases have no
counterpart among the framework's rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification

open Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.Logic.TierZero

/-! ## HOL Light as a rule table -/

section Tables

open Mettapedia.Logic.TierZero.LogicalFramework

/-- HOL Light's kernel and `T_DEF`, as a rule table, are determined. -/
theorem hol_determined : EnvDetermined (envOf Adequacy.HOL.Controls.worldRules) :=
  envOf_determined Adequacy.HOL.Controls.worldRules_determined

/-- **HOL Light on the logical framework**: the checker accepts a certificate of a goal exactly
when it is provable in the signature of HOL Light's rules. -/
theorem hol_accepts_iff_provable (fr : Frame) (hyps : List Tm) (goal : Tm) :
    (∃ proof root, ProofReconstruction.checkImplicit (matcherOf (envOf Adequacy.HOL.Controls.worldRules) fr
      hol_determined) hyps proof root goal = true) ↔
      (ofPresentation (presOf (envOf Adequacy.HOL.Controls.worldRules) fr) hyps).signature.Provable
        goal :=
  table_accepts_iff_provable _ fr hol_determined hyps goal

end Tables

/-! ## HOL Light against OpenTheory's primitive rules -/

section OpenTheory

open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

/-- **A walked HOL theorem is provable in the signature of OpenTheory's primitive rules**: the
walk's root sequent is the encoding of a theorem in the least closure of the nine pinned
primitives under the receiver's axiom policy. -/
theorem hol_walk_provable_openTheory {sig ds p fr hs g c}
    (s : ArticleReceiver sig) (lic : OwnerLicensed sig ds) (det : EnvDetermined (OwnerEnv ds))
    (start : ∀ j ∈ hs, SourceAtom sig p j)
    {proof root done} (run : runT (OwnerEnv ds) fr hs [] proof = some done)
    (atRoot : lookupT hs done root = some (jd "hol.thm" [g, c])) :
    ∃ th, (ofRules (PolicyPrimitiveRule p)).signature.Provable th ∧
      encCT th.sequent.concl = c := by
  obtain ⟨th, derived, concl, -⟩ := owner_walk_sound s lic det start run atRoot
  exact ⟨th, (derives_iff _ th).mp derived, concl⟩

end OpenTheory

/-! ## The rho calculus: two-way adequacy at the level of provability -/

section Rho

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.Rho
open Mettapedia.GSLT.Contracts.PaperRho
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT

/-- **A rho step is provable from cited terms exactly when the reference semantics steps.** -/
theorem rho_step_iff_provable (fr : Frame) {p q : Process} (sp : sealedP 0 p = true)
    (sq : sealedP 0 q = true) :
    (∃ gs, (∀ g ∈ gs, IsGiven g) ∧
      (ofPresentation (rhoPres fr) gs).signature.Provable (stepT (procT p) (procT q))) ↔
      rhoLanguageDefGSLT.Step (closedProc p sp) (closedProc q sq) := by
  rw [← step_iff (fr := fr) sp sq]
  constructor
  · rintro ⟨gs, given, h⟩
    exact ⟨gs, given, (derivable_iff_provable _ gs _).mpr h⟩
  · rintro ⟨gs, given, h⟩
    exact ⟨gs, given, (derivable_iff_provable _ gs _).mp h⟩

/-- **The checker accepts a certificate of a rho step exactly when the reference steps.** -/
theorem rho_accepts_iff_step (fr : Frame) {p q : Process} (sp : sealedP 0 p = true)
    (sq : sealedP 0 q = true) :
    (∃ gs, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
      ProofReconstruction.checkImplicit (matcherOf rhoTable fr rhoTable_determined) gs proof root
        (stepT (procT p) (procT q)) = true) ↔
      rhoLanguageDefGSLT.Step (closedProc p sp) (closedProc q sq) :=
  accepts_step_iff fr sp sq

end Rho

/-! ## Lean's logic: two-way adequacy at the level of provability -/

section LeanLogic

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Lean4Lean

/-- **Lean's definitional equality is provable from cited terms in the signature of its rules
exactly when lean4lean derives it**, for an environment with closed terms. -/
theorem lean_isDefEq_iff_provable {env : VEnv} [DecidablePred env.defeqs] {U : ℕ}
    (closed : EnvClosed env) (fr : Frame) {ns : List ℕ} {Γ : List VExpr} (nodup : ns.Nodup)
    (len : ns.length = Γ.length) (e e' A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      (ofPresentation (leanPres env U fr) gs).signature.Provable (encEq ns Γ e e' A)) ↔
      env.IsDefEq U Γ e e' A := by
  refine Iff.trans ?_ (derivable_iff_isDefEq closed fr nodup len e e' A)
  constructor
  · rintro ⟨gs, given, h⟩
    exact ⟨gs, given,
      (derivable_iff_provable (leanPres env U fr) gs (encEq ns Γ e e' A)).mpr h⟩
  · rintro ⟨gs, given, h⟩
    exact ⟨gs, given,
      (derivable_iff_provable (leanPres env U fr) gs (encEq ns Γ e e' A)).mp h⟩

end LeanLogic

/-! ## Derivation level: the hosted logics -/

section RhoLoop

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.Rho

/-- `rho:sc.symm` at `p, q`: from `rho.sc p q`, conclude `rho.sc q p`. -/
def rhoSymm (fr : Frame) (gs : List Tm) (p q : Tm) :
    (ofPresentation (rhoPres fr) gs).signature.Rule (scT q p) :=
  ⟨.inl ⟨("rho:sc.symm", [p, q], [scT p q], scT q p), rfl⟩, rfl⟩

/-- Every premise position of `rhoSymm` at `p, q` reads `rho.sc p q`: its filtered premise list
is `[rho.sc p q]`. -/
theorem rhoSymm_premise (fr : Frame) (gs : List Tm) (p q : Tm)
    (s : (ofPresentation (rhoPres fr) gs).signature.Premise (rhoSymm fr gs p q)) :
    (ofPresentation (rhoPres fr) gs).signature.hypothesis (rhoSymm fr gs p q) s = scT p q :=
  List.mem_singleton.mp (List.get_mem _ s.down)

/-- **Rho: no derivation-level adequacy against a propositional reference at any provable
structural congruence**, from any cited terms: symmetry there and back gives a second derivation.
In particular there is none against the reference's congruence. -/
theorem rho_sc_no_equiv_prop (fr : Frame) (gs : List Tm) (p q : Tm)
    (provable : (ofPresentation (rhoPres fr) gs).signature.Provable (scT p q)) (P : Prop) :
    ¬ Nonempty ((ofPresentation (rhoPres fr) gs).Derivation (scT p q) ≃ PLift P) :=
  Signature.cycle_no_equiv_prop _ (rhoSymm fr gs p q) (rhoSymm fr gs q p)
    (rhoSymm_premise fr gs p q) (rhoSymm_premise fr gs q p) ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩
    provable P

/-- `rho.sc 0 0` is provable from the cited term `0`, by `rho:sc.refl`: the obstruction is not
vacuous. -/
theorem rho_sc0_provable (fr : Frame) :
    (ofPresentation (rhoPres fr) [givenTm nilT]).signature.Provable (scT nilT nilT) :=
  Signature.Provable.rule _
    ⟨.inl ⟨("rho:sc.refl", [nilT], [givenTm nilT], scT nilT nilT), rfl⟩, rfl⟩
    fun p => Signature.Provable.rule _ ⟨.inr ⟨_, List.get_mem _ p.down⟩, rfl⟩
      fun e => e.down.elim0

end RhoLoop

section LeanLoop

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Mettapedia.Logic.TierZero.Adequacy.LeanCore.Controls
open Lean4Lean

/-- `lean:symm` at `g, e, e', t`: from `lean.eq g e e' t`, conclude `lean.eq g e' e t`. -/
def leanSymm (env : VEnv) [DecidablePred env.defeqs] (U : ℕ) (fr : Frame) (gs : List Tm)
    (g e e' t : Tm) :
    (ofPresentation (leanPres env U fr) gs).signature.Rule (eqT g e' e t) :=
  ⟨.inl ⟨(.core "lean:symm", [g, e, e', t], [eqT g e e' t], eqT g e' e t), rfl⟩, rfl⟩

/-- Every premise position of `leanSymm` at `g, e, e', t` reads `lean.eq g e e' t`: its filtered
premise list is `[lean.eq g e e' t]`. -/
theorem leanSymm_premise (env : VEnv) [DecidablePred env.defeqs] (U : ℕ) (fr : Frame)
    (gs : List Tm) (g e e' t : Tm)
    (s : (ofPresentation (leanPres env U fr) gs).signature.Premise
      (leanSymm env U fr gs g e e' t)) :
    (ofPresentation (leanPres env U fr) gs).signature.hypothesis
      (leanSymm env U fr gs g e e' t) s = eqT g e e' t :=
  List.mem_singleton.mp (List.get_mem _ s.down)

/-- **Lean: no derivation-level adequacy against a propositional reference at any provable
judgment** `lean.eq g e e' t`, in every environment and from any cited terms; typing is the
diagonal `e = e'`. In particular there is none against lean4lean's `VEnv.IsDefEq`. -/
theorem lean_eq_no_equiv_prop (env : VEnv) [DecidablePred env.defeqs] (U : ℕ) (fr : Frame)
    (gs : List Tm) (g e e' t : Tm)
    (provable : (ofPresentation (leanPres env U fr) gs).signature.Provable (eqT g e e' t))
    (P : Prop) :
    ¬ Nonempty ((ofPresentation (leanPres env U fr) gs).Derivation (eqT g e e' t) ≃
      PLift P) :=
  Signature.cycle_no_equiv_prop _ (leanSymm env U fr gs g e e' t) (leanSymm env U fr gs g e' e t)
    (leanSymm_premise env U fr gs g e e' t) (leanSymm_premise env U fr gs g e' e t)
    ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ provable P

/-- The obstruction is not vacuous: the typing of the polymorphic identity is provable, so its
derivations are in bijection with the proofs of no proposition. -/
theorem lean_polyId_no_equiv_prop (fr : Frame) :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ ∀ P : Prop,
      ¬ Nonempty ((ofPresentation (leanPres VEnv.empty 1 fr) gs).Derivation
        (encJ [] polyId polyId polyIdType) ≃ PLift P) := by
  obtain ⟨gs, given, d⟩ := polyId_derivable fr
  exact ⟨gs, given, lean_eq_no_equiv_prop VEnv.empty 1 fr gs _ _ _ _
    ((derivable_iff_provable (leanPres VEnv.empty 1 fr) gs
      (encJ [] polyId polyId polyIdType)).mp d)⟩

end LeanLoop

end Mettapedia.Logic.TierZero.Certification
