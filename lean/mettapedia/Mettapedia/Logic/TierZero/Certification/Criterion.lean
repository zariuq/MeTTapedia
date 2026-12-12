module

public import Mettapedia.Logic.TierZero.Certification.Computation
public import Mettapedia.Logic.TierZero.Certification.DeBruijn
public import Mettapedia.Logic.TierZero.Certification.Framework

/-!
# What a tier-0 kernel is: a criterion each proof system meets or fails on its own terms

A proof system is judged against **its own logic**, a judgment signature presenting its own
rules, and against **its own artifacts**: the theorems its kernel builds or the certificates it
writes. Tier 0 is a property that a system, or a named part of it, has by itself. It is not
defined by translation into a distinguished checker. A kernel meets the criterion in one of two
styles; it is then placed on two orthogonal axes: tier 0 or tier 1 by whether a step may run a
declared computation, and read or verified by what its trust rests on.

Checkers are the tree's executable checkers (`KernelAuthority.Checker`): a judgment and an
untrusted certificate go in, a Boolean comes out. Exact authority for a meaning
(`Checker.Authority`) is soundness on every certificate with certificate completeness.

## Two styles

* **LCF** (trust by construction): the kernel's theorem values are the reachable values of a rule
  algebra of the system's own signature, behind a barrier (`Algebra.Reachable`). Every reachable
  theorem is provable (`Algebra.Reachable.provable`) and every provable judgment is reached
  (`Algebra.exists_reachable`): reachable = provable. As built, an LCF kernel leaves no artifact
  to recheck.
* **De Bruijn** (trust by recheck): the system writes certificates, and a checker of its own logic
  on those certificates has exact authority for the provability of that logic's signature:
  accepts = provable. Its proofs *are* certificates when the checker reads each accepted
  certificate back as a derivation of its judgment, and every derivation is read from some
  accepted certificate (`ReadBack`; sharing may make the reading many-to-one). A read-back gives
  exact authority (`ReadBack.authority`). The trusted base of such a checker is its local test and
  its walk (`DeBruijn.checkWith_accepts`).

The two styles meet in two theorems. Replaying a certificate through an LCF kernel is the de Bruijn
check: it succeeds exactly when the certificate is valid, and yields the theorem of its conclusion
(`DeBruijn.replay_eq`). And an LCF kernel, which as built does not meet the de Bruijn criterion
because it writes nothing, meets it by recording its inferences: every reachable theorem of the
recording algebra carries a certificate the checker accepts, whose reading interprets to the
theorem (`DeBruijn.record_elaborates`). This is HOL Light's route to OpenTheory.

## Two orthogonal axes

* **The Poincaré axis: tier 0 and tier 1.** A tier-0 checker accepts a certificate node by
  testing one rule instance. A tier-1 checker may accept a node by running a declared
  computation; it then has authority for an extension of the tier-0 logic by computed axioms.
  Such an extension is conservative (`Computation.tier1_conservative`), and for a conservative
  extension a checker has exact authority for the extension exactly when it has it for the
  original logic (`authority_extension_iff`, `tier1_authority_iff`): computing adds certificates,
  never theorems. An extension by an axiom that is not provable is the opposite case: its exact
  checker is unsound for the original logic (`Controls.forced_unsound`).
* **The trust axis: read and verified.** A read kernel or checker is trusted because its code is
  small enough to read. A verified one is trusted because its authority is a machine-checked
  theorem, or its soundness alone when completeness is not proved; its trusted base then holds the
  meta-logic that checked the theorem. Verification applies to either style, and what it verifies
  is the same predicate as the style's own: for LCF, reachable = provable; for de Bruijn,
  accepts = provable. All four cells are inhabited: HOL Light's kernel is LCF and read; Candle,
  HOL Light's logic in CakeML verified in HOL4, is LCF and verified; mm0-c, metamath.exe and
  Megalodon's checker are de Bruijn and read; the Lean-verified Metamath checker mm-lean4,
  CakeML's OpenTheory article checker and MetaCoq's checker are de Bruijn and verified.

## Hosting and bridges derive checkers; they do not define tier 0

A translation `F : SignatureMap S T` turns a checker of `T` into a checker of `S`: a certificate
of `j` is a certificate of the encoding of `j` (`through`).

* It is complete whenever the host's checker is (`through_complete`), because translation
  preserves provability.
* Given exact authority for the host, it has exact authority **exactly when the translation
  reflects provability** (`through_authority_iff`). The translation `Controls.collapse` preserves
  provability without reflecting it, and the derived checker accepts a certificate of an
  unprovable judgment (`Controls.collapse_through_unsound`).
* An adequate translation (`SignatureMap.Adequate`) carries read-backs: the host's certificates
  read back as derivations of `S` (`ReadBack.through`; positive control `Controls.swap_through`).
  A translation adequate only for provability gives exact authority while accepting host
  certificates that encode no derivation of `S` (`Controls.inclusion_through_authority`,
  `Controls.inclusion_through_accepts_foreign`).

So hosting a logic in a framework kernel and bridging two systems are one construction, a
translation composed with a checker. The derived checker is exactly as good as the host's checker
and the translation's reflection of provability; it gives the logic another checker without
changing whether the logic's own system meets the criterion. Only a logic without a checker of its
own, such as a signature written for a framework, has the derived checker as its only one.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Reflection of provability -/

namespace Mettapedia.TypeTheory.JudgmentDerivation.SignatureMap

universe u

variable {S T : Signature.{u}}

/-- A translation **reflects provability** when every judgment whose encoding is provable is
itself provable. Preservation always holds (`SignatureMap.provable`). -/
def Reflects (F : SignatureMap S T) : Prop :=
  ∀ j, T.Provable (F.judgment j) → S.Provable j

theorem reflects_iff (F : SignatureMap S T) :
    F.Reflects ↔ ∀ j, S.Provable j ↔ T.Provable (F.judgment j) :=
  ⟨fun reflects j => ⟨F.provable, reflects j⟩, fun same j => (same j).mpr⟩

/-- An adequate translation reflects provability. -/
theorem Adequate.reflects {F : SignatureMap S T} (adequate : F.Adequate) : F.Reflects :=
  fun _ provable => provable.elim fun t => ⟨(F.equiv adequate).symm t⟩

end Mettapedia.TypeTheory.JudgmentDerivation.SignatureMap

namespace Mettapedia.Logic.TierZero.Certification.DeBruijn

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)

universe u w

variable {S : Signature.{u}} {Cert : Type w}

/-! ## Read-backs: proofs that are certificates -/

/-- Authority depends only on the meaning, read pointwise. -/
theorem authority_congr {J : Type u} {C : Checker J Cert} {M N : J → Prop}
    (same : ∀ j, M j ↔ N j) : C.Authority M ↔ C.Authority N :=
  ⟨fun a => ⟨fun j x h => (same j).mp (a.sound j x h), fun j h => a.complete j ((same j).mpr h)⟩,
    fun a => ⟨fun j x h => (same j).mpr (a.sound j x h), fun j h => a.complete j ((same j).mp h)⟩⟩

/-- A **read-back** of a checker for the provability of `S`: each accepted certificate of a
judgment is read as a derivation of that judgment, and every derivation is the reading of some
accepted certificate. The reading may identify certificates, as sharing does. -/
structure ReadBack (S : Signature.{u}) (C : Checker S.Judgment Cert) where
  read : (j : S.Judgment) → (x : Cert) → C.check j x = true → JudgmentDerivation.Derivation S j
  onto : ∀ {j : S.Judgment} (d : JudgmentDerivation.Derivation S j),
    ∃ x, ∃ accepted : C.check j x = true, read j x accepted = d

/-- **A checker with a read-back has exact authority for provability.** -/
theorem ReadBack.authority {C : Checker S.Judgment Cert} (R : ReadBack S C) :
    C.Authority S.Provable where
  sound j x accepted := ⟨R.read j x accepted⟩
  complete j provable := by
    obtain ⟨d⟩ := provable
    obtain ⟨x, accepted, -⟩ := R.onto d
    exact ⟨x, accepted⟩

/-- The checker whose certificates are derivations, with the judgment they prove. -/
def derivationChecker (S : Signature.{u}) [DecidableEq S.Judgment] :
    Checker S.Judgment (Σ j, JudgmentDerivation.Derivation S j) where
  check j x := decide (x.1 = j)

/-- The certificates of `derivationChecker` read back as themselves. -/
def derivationReadBack (S : Signature.{u}) [DecidableEq S.Judgment] :
    ReadBack S (derivationChecker S) where
  read _ x accepted :=
    cast (congrArg (JudgmentDerivation.Derivation S) (of_decide_eq_true accepted)) x.2
  onto {j} d := ⟨⟨j, d⟩, decide_eq_true rfl, cast_eq _ _⟩

theorem derivationChecker_authority (S : Signature.{u}) [DecidableEq S.Judgment] :
    (derivationChecker S).Authority S.Provable :=
  (derivationReadBack S).authority

/-! ## The Poincaré axis: checkers of conservative extensions -/

/-- **Computation adds certificates, never theorems.** For a conservative extension, a checker has
exact authority for the extension exactly when it has it for the original signature. -/
theorem authority_extension_iff {E : Extension S}
    (conservative : ∀ j, E.signature.Provable j → S.Provable j) (C : Checker S.Judgment Cert) :
    C.Authority E.signature.Provable ↔ C.Authority S.Provable :=
  authority_congr fun j => ⟨conservative j, E.provable_mono⟩

open Mettapedia.Logic.TierZero.ComputedConversion in
/-- **A tier-1 checker is a tier-0 checker.** A checker with exact authority for tier 1 (tier 0
with every computed conversion as an axiom) has it for tier 0. -/
theorem tier1_authority_iff (D : DeclaredComputation.{u}) [DecidableEq D.T]
    (C : Checker (D.T × D.T) Cert) :
    C.Authority (Computation.tier1 D).Provable ↔ C.Authority (Computation.tier0 D).Provable :=
  authority_congr (Computation.tier1_conservative D)

/-! ## Checkers through a translation -/

variable {T : Signature.{u}}

/-- **A checker through a translation**: a certificate of `j` is a certificate of the host for
the encoding of `j`. -/
def through (C : Checker T.Judgment Cert) (F : SignatureMap S T) : Checker S.Judgment Cert where
  check j x := C.check (F.judgment j) x

/-- The derived checker is sound when the host's checker is sound and the translation reflects
provability. -/
theorem through_sound {C : Checker T.Judgment Cert} (sound : C.Sound T.Provable)
    {F : SignatureMap S T} (reflects : F.Reflects) : (through C F).Sound S.Provable :=
  fun j x accepted => reflects j (sound _ x accepted)

/-- The derived checker is complete when the host's checker is: translation preserves
provability. -/
theorem through_complete {C : Checker T.Judgment Cert}
    (complete : C.CertificateComplete T.Provable) (F : SignatureMap S T) :
    (through C F).CertificateComplete S.Provable :=
  fun j provable => complete (F.judgment j) (F.provable provable)

/-- **Hosting yields exact authority exactly when the encoding reflects provability**, given a
host checker with exact authority. -/
theorem through_authority_iff {C : Checker T.Judgment Cert} (authority : C.Authority T.Provable)
    (F : SignatureMap S T) : (through C F).Authority S.Provable ↔ F.Reflects := by
  constructor
  · intro derived j provable
    obtain ⟨x, accepted⟩ := authority.complete _ provable
    exact derived.sound j x accepted
  · intro reflects
    exact ⟨through_sound authority.sound reflects, through_complete authority.complete F⟩

/-- **An adequate translation carries a read-back**: the host's accepted certificates, read back
by the host, are derivations of the hosted logic through the inverse of the translation. -/
noncomputable def ReadBack.through {C : Checker T.Judgment Cert} (R : ReadBack T C)
    {F : SignatureMap S T} (adequate : F.Adequate) : ReadBack S (DeBruijn.through C F) where
  read j x accepted := (F.equiv adequate).symm (R.read (F.judgment j) x accepted)
  onto {j} d := by
    obtain ⟨x, accepted, same⟩ := R.onto (F.translate d)
    refine ⟨x, accepted, ?_⟩
    rw [same]
    exact (F.equiv adequate).symm_apply_apply d

end Mettapedia.Logic.TierZero.Certification.DeBruijn

/-! ## Controls -/

namespace Mettapedia.Logic.TierZero.Certification.Controls

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.Logic.TierZero.Certification.DeBruijn
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)
open JudgmentDerivation.Controls (oneRule twoRules inclusion swap swap_adequate)

/-- The only derivation of `oneRule`. -/
def oneRuleProof : JudgmentDerivation.Derivation oneRule () :=
  .node (S := oneRule) (judgment := ()) () fun e => e.elim

/-- **Hosting along a translation that does not reflect provability is unsound**: through
`collapse`, the exact checker of `oneRule` accepts a certificate of `false`, which `split` does
not prove. -/
theorem collapse_through_unsound :
    ¬ (through (derivationChecker oneRule) collapse).Sound split.Provable := by
  intro sound
  exact split_false_unprovable (sound false ⟨(), oneRuleProof⟩ rfl)

/-- **Adequacy only for provability**: the derived checker along the inclusion of one rule as the
first of two has exact authority. -/
theorem inclusion_through_authority :
    (through (derivationChecker twoRules) inclusion).Authority oneRule.Provable :=
  (through_authority_iff (derivationChecker_authority twoRules) inclusion).mpr
    fun j _ => match j with | () => ⟨oneRuleProof⟩

/-- The second rule's derivation of `twoRules`. -/
def secondRule : JudgmentDerivation.Derivation twoRules () :=
  .node (S := twoRules) (judgment := ()) false fun e => e.elim

/-- ... yet it accepts a host certificate that encodes no derivation of `oneRule`: the host's
proof by the second rule. -/
theorem inclusion_through_accepts_foreign :
    (through (derivationChecker twoRules) inclusion).check () ⟨(), secondRule⟩ = true ∧
      ∀ d : JudgmentDerivation.Derivation oneRule (), inclusion.translate d ≠ secondRule := by
  refine ⟨rfl, fun d same => ?_⟩
  obtain ⟨r, premises, rfl⟩ := JudgmentDerivation.Derivation.eq_node d
  have rule := congrArg
    (fun t : JudgmentDerivation.Derivation twoRules () => match t with | .node r _ => r) same
  simp [SignatureMap.translate_node, secondRule, inclusion] at rule

/-- **Positive control**: along the adequate swap of the two rules, the read-back of the host's
certificates carries over. -/
noncomputable def swap_through : ReadBack twoRules (through (derivationChecker twoRules) swap) :=
  (derivationReadBack twoRules).through swap_adequate

/-- `split` with an axiom at `false`. -/
abbrev forced : Signature.{0} := (split.axioms fun j => PLift (j = false)).signature

instance : DecidableEq forced.Judgment := inferInstanceAs (DecidableEq Bool)

/-- **A non-conservative extension**: the exact checker of `split` with an axiom at `false` is
unsound for `split`. -/
theorem forced_unsound : ¬ (derivationChecker forced).Sound split.Provable := by
  intro sound
  exact split_false_unprovable
    (sound false ⟨false, .node (S := forced) (judgment := false) (.inr ⟨rfl⟩) fun e => e.elim⟩ rfl)

end Mettapedia.Logic.TierZero.Certification.Controls
