module

public import Mettapedia.Logic.TierZero.Adequacy.RhoPresSteps
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.ParameterizedRewriteSystem
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalMatch

/-!
# The rho calculus as a tier-0 presentation: adequacy against the in-tree rho calculus

The reference is the closed rho GSLT of `Languages/ProcessCalculi/RhoCalculus`
(`LanguageDefGSLT.rhoLanguageDefGSLT`), the semantics the tree derives from its authored rho
language: its terms are the closed, well-sorted, quote-sealed processes (`RhoProcess`); its
equations are canonical equality, which is the raw `StructuralCongruence` there
(`rhoProcessEquations_iff_structuralCongruence`); its step is one authored COMM, read up to the
equations on both sides. Names are compared by the raw `NameEquiv`.

A sealed closed paper process `p` is such a process, `closedProc p` (its encoding `encodeProcess p`),
and for sealed closed processes and names:

* `sc_iff`: derivable `(rho.sc ⟦p⟧ ⟦q⟧)` ⇔ `StructuralCongruence (encodeProcess p) (encodeProcess q)`;
* `ne_iff`: derivable `(rho.ne ⟦x⟧ ⟦y⟧)` ⇔ `NameEquiv (encodeName x) (encodeName y)`;
* `subst_iff`: derivable `(rho.subst ⟦q⟧ (bind rho:name ⟦b⟧) ⟦r⟧)` ⇔ the paper's `Subst q 0 b r`;
* `step_iff`: derivable `(rho.step ⟦p⟧ ⟦q⟧)` ⇔ `rhoLanguageDefGSLT.Step (closedProc p) (closedProc q)`;
* `run_iff`: derivable `(rho.run ⟦p⟧ ⟦q⟧)` ⇔ some `Q'` with
  `ReflTransGen rhoLanguageDefGSLT.Step (closedProc p) Q'` equal to `closedProc q` up to the
  equations;
* `step_raw_sound`: a derivable step is a raw `Reduction.Reduces` of the encodings;
* `accepts_step_iff`: the tier-0 kernel accepts a proof of `(rho.step ⟦p⟧ ⟦q⟧)` from cited terms
  exactly when the reference steps.

Here "derivable" is from cited terms (`given` facts) in any frame. Sealed means: no binder reaches
into a quotation (`sealedP`), which is the reference's scope discipline (`binderSafe_encodeProcess`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.Rho

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.GSLT.Contracts.PaperRho
open Mettapedia.GSLT.Contracts.PaperRho.Adequacy
open Mettapedia.GSLT.Contracts.PaperRho.PatternBoundary
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ScopedPattern
open Mettapedia.OSLF.MeTTaIL.DerivedPresentationSyntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefRewriteSystem
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedContextualStep
open Mettapedia.OSLF.Framework.ConstructorCategory (rhoProc)

/-! ## Sealing is the reference's scope discipline -/

mutual

theorem binderSafe_encodeName : ∀ (d : ℕ) (x : Name),
    binderSafeAt "NQuote" d (encodeName x) = sealedN d x
  | d, .bound i => by simp [encodeName, binderSafeAt, sealedN]
  | d, .quote c => by
      simp [encodeName, binderSafeAt, sealedN, binderSafe_encodeProcess 0 c]

theorem binderSafe_encodeProcess : ∀ (d : ℕ) (p : Process),
    binderSafeAt "NQuote" d (encodeProcess p) = sealedP d p
  | d, .zero => by simp [encodeProcess, binderSafeAt, binderSafeListAt, sealedP]
  | d, .par a b => by
      simp [encodeProcess, binderSafeAt, binderSafeListAt, sealedP, binderSafe_encodeProcess d a,
        binderSafe_encodeProcess d b]
  | d, .send x a => by
      simp [encodeProcess, binderSafeAt, binderSafeListAt, sealedP, binderSafe_encodeName d x,
        binderSafe_encodeProcess d a]
  | d, .receive x b => by
      simp [encodeProcess, binderSafeAt, binderSafeListAt, sealedP, binderSafe_encodeName d x,
        binderSafe_encodeProcess (d + 1) b]
  | d, .drop x => by
      simp [encodeProcess, binderSafeAt, binderSafeListAt, sealedP, binderSafe_encodeName d x]

end

theorem replicate_name_get {d i : ℕ} (h : i < d) :
    (List.replicate d "Name")[i]? = some rhoReflectivePresentation.nameSort := by
  rw [List.getElem?_replicate]
  simp [h]
  rfl

mutual

theorem nameWellSorted_of_sealed : ∀ {d : ℕ} {x : Name}, sealedN d x = true →
    NameWellSorted rhoReflectivePresentation FreeSortContext.empty (List.replicate d "Name") (encodeName x)
  | d, .bound i, h => .bvar (replicate_name_get (by simpa [sealedN] using h))
  | d, .quote c, h => by
      have typed := procWellSorted_of_sealed (d := 0) (p := c) (by simpa [sealedN] using h)
      have weak := typed.weakenBoundRight (List.replicate d "Name")
      exact .quote (by simpa using weak)

theorem procWellSorted_of_sealed : ∀ {d : ℕ} {p : Process}, sealedP d p = true →
    ProcWellSorted rhoReflectivePresentation FreeSortContext.empty (List.replicate d "Name") (encodeProcess p)
  | _, .zero, _ => .unit
  | d, .par a b, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      exact .parallel (.cons (procWellSorted_of_sealed h.1) (.cons (procWellSorted_of_sealed h.2) .nil))
  | d, .send x a, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      exact .output (nameWellSorted_of_sealed h.1) (procWellSorted_of_sealed h.2)
  | d, .receive x b, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      have body := procWellSorted_of_sealed (d := d + 1) (p := b) h.2
      rw [List.replicate_succ] at body
      exact .input (nameWellSorted_of_sealed h.1) body
  | d, .drop x, h => .drop (nameWellSorted_of_sealed (by simpa [sealedP] using h))

end

/-- **A sealed closed process is a process of the reference.** -/
theorem closed_of_sealed {p : Process} (sp : sealedP 0 p = true) :
    RhoClosedTermWellSorted rhoProc (encodeProcess p) :=
  (rhoClosedTermWellSorted_process_iff _).mpr
    ⟨procWellSorted_of_sealed sp, by rw [binderSafe_encodeProcess]; exact sp⟩

/-- A sealed closed process as a term of the reference GSLT. -/
def closedProc (p : Process) (sp : sealedP 0 p = true) : RhoProcess := ⟨encodeProcess p, closed_of_sealed sp⟩

/-- A process of the reference whose encoding is sealed is a sealed process. -/
theorem sealed_of_closed {p : Process} (h : RhoClosedTermWellSorted rhoProc (encodeProcess p)) :
    sealedP 0 p = true := by
  rw [← binderSafe_encodeProcess]
  exact ((rhoClosedTermWellSorted_process_iff _).mp h).2

/-! ## The two canonical forms -/

theorem canon_eq {P : Pattern} :
    Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.canonicalize rhoReflectivePresentation P =
      Canonical.canonicalize P :=
  CanonicalMatch.derivedCanonicalize_eq P

theorem canonical_of_congruence {p q : Process} (c : Congruence p q) :
    Canonical.canonicalize (encodeProcess p) = Canonical.canonicalize (encodeProcess q) := by
  rw [← canon_eq, ← canon_eq]
  exact Congruence.canonicalize_eq c

theorem congruence_of_canonical {p q : Process}
    (h : Canonical.canonicalize (encodeProcess p) = Canonical.canonicalize (encodeProcess q)) :
    Congruence p q := by
  rw [← canon_eq, ← canon_eq] at h
  exact (canonicalize_encodeProcess_eq_iff p q).mp h

/-! ## Structural congruence -/

/-- **The paper's congruence of sealed closed processes is the reference's structural congruence.** -/
theorem congruence_iff_structuralCongruence {p q : Process} (sp : sealedP 0 p = true)
    (sq : sealedP 0 q = true) :
    Congruence p q ↔ StructuralCongruence (encodeProcess p) (encodeProcess q) := by
  change Congruence p q ↔ StructuralCongruence (closedProc p sp).1 (closedProc q sq).1
  rw [← rhoProcessEquations_iff_structuralCongruence (closedProc p sp) (closedProc q sq)]
  exact ⟨canonical_of_congruence, congruence_of_canonical⟩

/-- **Adequacy of structural congruence.** -/
theorem sc_iff {fr : Frame} {p q : Process} (sp : sealedP 0 p = true) (sq : sealedP 0 q = true) :
    DerivG fr (scT (procT p) (procT q)) ↔ StructuralCongruence (encodeProcess p) (encodeProcess q) := by
  rw [← congruence_iff_structuralCongruence sp sq]
  exact ⟨fun ⟨_, given, d⟩ => sc_sound given d, fun c => sc_complete c sp sq⟩

/-- The same, as the reference's equations. -/
theorem sc_iff_equations {fr : Frame} {p q : Process} (sp : sealedP 0 p = true) (sq : sealedP 0 q = true) :
    DerivG fr (scT (procT p) (procT q)) ↔ rhoProcessEquations.r (closedProc p sp) (closedProc q sq) := by
  rw [sc_iff sp sq, rhoProcessEquations_iff_structuralCongruence]
  rfl

/-! ## Name equivalence -/

theorem structuralCongruence_of_congruence {p q : Process} (c : Congruence p q) :
    StructuralCongruence (encodeProcess p) (encodeProcess q) :=
  Canonical.structuralCongruence_of_canonicalize_eq (canonical_of_congruence c)

theorem nameEquiv_of_nameEquivalence : ∀ {x y : Name}, NameEquivalence x y →
    NameEquiv (encodeName x) (encodeName y)
  | _, _, .refl _ => .refl _
  | _, _, .symm h => .symm _ _ (nameEquiv_of_nameEquivalence h)
  | _, _, .trans h₁ h₂ => .trans _ _ _ (nameEquiv_of_nameEquivalence h₁) (nameEquiv_of_nameEquivalence h₂)
  | _, _, .quote_drop z => .quote_drop (encodeName z)
  | _, _, .quote (p := p) (q := q) c => .struct_equiv (encodeProcess p) (encodeProcess q) (structuralCongruence_of_congruence c)

theorem nameEquivalence_of_nameEquiv {x y : Name} (sx : sealedN 0 x = true) (sy : sealedN 0 y = true)
    (h : NameEquiv (encodeName x) (encodeName y)) : NameEquivalence x y := by
  have fx := PureBoundary.rhoNameWellSorted_hashSetFree (nameWellSorted_of_sealed sx)
  have fy := PureBoundary.rhoNameWellSorted_hashSetFree (nameWellSorted_of_sealed sy)
  have canon := (Canonical.structuralCongruence_iff_canonicalize_eq fx fy).mp (nameEquiv_implies_struct h)
  rw [← canon_eq, ← canon_eq] at canon
  exact (canonicalize_encodeName_eq_iff x y).mp canon

/-- **Adequacy of name equivalence.** -/
theorem ne_iff {fr : Frame} {x y : Name} (sx : sealedN 0 x = true) (sy : sealedN 0 y = true) :
    DerivG fr (neT (nameT x) (nameT y)) ↔ NameEquiv (encodeName x) (encodeName y) :=
  ⟨fun ⟨_, given, d⟩ => nameEquiv_of_nameEquivalence (ne_sound given d),
    fun h => ne_complete (nameEquivalence_of_nameEquiv sx sy h) sx sy⟩

/-! ## Substitution -/

/-- **Adequacy of the substitution judgment**: at a sealed closed payload and a sealed body it is the
paper's COMM substitution. -/
theorem subst_iff {fr : Frame} {q b r : Process} (sq : sealedP 0 q = true) (sb : sealedP 1 b = true) :
    DerivG fr (subT (procT q) (absT (procT b)) (procT r)) ↔ Subst q 0 b r := by
  rw [subst_iff_substitute]
  constructor
  · rintro ⟨_, given, d⟩
    exact (procT_inj ((good_of_derivable given d).sub q b rfl rfl sq sb)).symm
  · rintro rfl
    obtain ⟨ha, ho, hs⟩ := subst_fires sq sb
    exact dsub ha ho hs

/-! ## Steps -/

/-- **A paper reduction between sealed closed processes is a step of the reference.** -/
theorem reduction_iff_gsltStep {p q : Process} (sp : sealedP 0 p = true) (sq : sealedP 0 q = true) :
    Reduction p q ↔ rhoLanguageDefGSLT.Step (closedProc p sp) (closedProc q sq) := by
  constructor
  · intro red
    obtain ⟨r, step, same⟩ := rhoStep_of_reduction red
    rw [canon_eq] at step
    rw [canon_eq, canon_eq] at same
    let redex := (closedProc p sp).canonicalize
    have step' : RhoStep redex.1 r := step
    exact ⟨redex, redex.stepTarget step', (Canonical.canonicalize_idempotent _).symm, step', same⟩
  · intro step
    obtain ⟨c, fired, same⟩ :=
      ParameterizedRewriteSystem.step_iff_canonical_communication.mp
        (ParameterizedRewriteSystem.closed_step_iff.mpr step)
    refine (reduction_iff_rhoStep (sealedP_scoped sp)).mpr ⟨c, ?_, ?_⟩
    · rw [canon_eq]; exact ⟨1, fired⟩
    · rw [canon_eq, canon_eq]; exact same

/-- **Adequacy of steps.** -/
theorem step_iff {fr : Frame} {p q : Process} (sp : sealedP 0 p = true) (sq : sealedP 0 q = true) :
    DerivG fr (stepT (procT p) (procT q)) ↔ rhoLanguageDefGSLT.Step (closedProc p sp) (closedProc q sq) := by
  rw [← reduction_iff_gsltStep sp sq]
  exact ⟨fun ⟨_, given, d⟩ => (step_sound given sp d).1, fun red => step_complete red sp sq⟩

/-- **A derivable step is a raw `COMM`/`PAR`/`EQUIV` reduction of the encodings.** -/
theorem step_raw_sound {fr : Frame} {p q : Process} (sp : sealedP 0 p = true) (sq : sealedP 0 q = true)
    (d : DerivG fr (stepT (procT p) (procT q))) :
    Nonempty (Reduction.Reduces (encodeProcess p) (encodeProcess q)) :=
  rhoLanguageDefGSLT_step_sound ((step_iff sp sq).mp d)

/-! ## Runs -/

theorem equations_of_congruence {p q : Process} (sp : sealedP 0 p = true) (sq : sealedP 0 q = true)
    (c : Congruence p q) : rhoProcessEquations.r (closedProc p sp) (closedProc q sq) :=
  canonical_of_congruence c

/-- **Runs between sealed closed processes are runs of the reference, up to its equations.** -/
theorem runs_iff_gslt {p q : Process} (sp : sealedP 0 p = true) (sq : sealedP 0 q = true) :
    Runs p q ↔ ∃ Q', Relation.ReflTransGen rhoLanguageDefGSLT.Step (closedProc p sp) Q' ∧
      rhoProcessEquations.r Q' (closedProc q sq) := by
  constructor
  · rintro ⟨p'', chain, cong⟩
    have claim : ∀ b, Relation.ReflTransGen Reduction p b →
        ∃ s, ∃ ss : sealedP 0 s = true, Congruence s b ∧
          Relation.ReflTransGen rhoLanguageDefGSLT.Step (closedProc p sp) (closedProc s ss) := by
      intro b steps
      induction steps with
      | refl => exact ⟨p, sp, .refl _, .refl⟩
      | @tail b c _ red ih =>
          obtain ⟨s, ss, cs, gchain⟩ := ih
          have redS : Reduction s c := .equiv cs red (.refl _)
          have scopedC : ScopedProcess 0 c := redS.preserves_closed_scope (sealedP_scoped ss)
          have sc' := dealiasP_sealed scopedC
          have red' : Reduction s (dealiasP c) := .equiv (.refl _) redS (congruence_dealiasP c)
          exact ⟨dealiasP c, sc', .symm (congruence_dealiasP c),
            gchain.tail ((reduction_iff_gsltStep ss sc').mp red')⟩
    obtain ⟨s, ss, cs, gchain⟩ := claim p'' chain
    exact ⟨closedProc s ss, gchain, equations_of_congruence ss sq (cs.trans cong)⟩
  · rintro ⟨Q', gchain, eqv⟩
    have claim : ∀ X, Relation.ReflTransGen rhoLanguageDefGSLT.Step (closedProc p sp) X →
        ∃ x, sealedP 0 x = true ∧ Relation.ReflTransGen Reduction p x ∧
          Canonical.canonicalize (encodeProcess x) = Canonical.canonicalize X.1 := by
      intro X steps
      induction steps with
      | refl => exact ⟨p, sp, .refl, rfl⟩
      | @tail X Y _ gstep ih =>
          obtain ⟨x, sx, rchain, hx⟩ := ih
          obtain ⟨c, fired, same⟩ :=
            ParameterizedRewriteSystem.step_iff_canonical_communication.mp
              (ParameterizedRewriteSystem.closed_step_iff.mpr gstep)
          change RhoStepAt 1 (Canonical.canonicalize X.1) c at fired
          rw [← hx, ← canon_eq] at fired
          obtain ⟨y, red, hy⟩ := rhoStep_canonicalForm_reduction (sealedP_scoped sx) ⟨1, fired⟩
          have scopedY : ScopedProcess 0 y := red.preserves_closed_scope (sealedP_scoped sx)
          refine ⟨dealiasP y, dealiasP_sealed scopedY, rchain.tail (.equiv (.refl _) red (congruence_dealiasP y)), ?_⟩
          rw [← canonical_of_congruence (congruence_dealiasP y), ← canon_eq, ← hy, canon_eq]
          exact same
    obtain ⟨x, sx, rchain, hx⟩ := claim Q' gchain
    exact ⟨x, rchain, congruence_of_canonical (hx.trans eqv)⟩

/-- **Adequacy of runs.** -/
theorem run_iff {fr : Frame} {p q : Process} (sp : sealedP 0 p = true) (sq : sealedP 0 q = true) :
    DerivG fr (runT (procT p) (procT q)) ↔
      ∃ Q', Relation.ReflTransGen rhoLanguageDefGSLT.Step (closedProc p sp) Q' ∧
        rhoProcessEquations.r Q' (closedProc q sq) := by
  rw [← runs_iff_gslt sp sq]
  exact ⟨fun ⟨_, given, d⟩ => (run_sound given sp d).1, fun runs => run_complete runs sp sq⟩

/-! ## The kernel -/

/-- Every rule of the table is determined. -/
theorem rhoTable_determined : EnvDetermined rhoTable := envOf_determined Controls.rhoRules_determined

/-- **The tier-0 kernel accepts exactly the derivable judgments**, from cited terms. -/
theorem accepts_iff_derivG (fr : Frame) (j : Tm) :
    (∃ gs, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
      ProofReconstruction.checkImplicit (matcherOf rhoTable fr rhoTable_determined) gs proof root j = true) ↔
      DerivG fr j := by
  constructor
  · rintro ⟨gs, given, acc⟩
    exact ⟨gs, given, (accepts_iff_derivable rhoTable fr rhoTable_determined gs j).mp acc⟩
  · rintro ⟨gs, given, d⟩
    exact ⟨gs, given, (accepts_iff_derivable rhoTable fr rhoTable_determined gs j).mpr d⟩

/-- **The tier-0 kernel accepts a step exactly when the reference steps.** -/
theorem accepts_step_iff (fr : Frame) {p q : Process} (sp : sealedP 0 p = true) (sq : sealedP 0 q = true) :
    (∃ gs, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
      ProofReconstruction.checkImplicit (matcherOf rhoTable fr rhoTable_determined) gs proof root
        (stepT (procT p) (procT q)) = true) ↔
      rhoLanguageDefGSLT.Step (closedProc p sp) (closedProc q sq) :=
  (accepts_iff_derivG fr _).trans (step_iff sp sq)

end Mettapedia.Logic.TierZero.Adequacy.Rho
