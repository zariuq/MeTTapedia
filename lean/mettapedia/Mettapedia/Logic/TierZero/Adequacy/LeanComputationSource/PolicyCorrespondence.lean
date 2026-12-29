module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PropextAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ChoiceAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Permission map from local authored `Policy` to `Spec.AxiomPolicy`

This module derives the exact permission correspondence between the local
authored admission policy (`Articles.Policy`) and the session-level reference
policy (`Spec.AxiomPolicy`) for all three canonical Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) plus `DeclareQuotient`, including repeated
and mixed multi-axiom sessions across both kernel revisions (`Revision.v436`
and `Revision.v438`):

* **Local-to-session permission algebra**:
  `specPolicyOf : Policy → Spec.AxiomPolicy`, the policy subsumption preorder
  `PolicyLe`, and the session join `sessionPolicyOf : List Policy → Spec.AxiomPolicy`
  for mixed and repeated sequences of local declarations, together with exact
  membership (`sessionPolicyOf_allows_iff`), idempotence under repetition
  (`sessionPolicyOf_dedup`, `sessionPolicyOf_subset`), and exact equivalence of
  `Spec.AxiomPolicy.standard` with `sessionPolicyOf [.propext, .sound, .choose]`.
* **Monotonicity across both revisions**:
  `PolicyLe` transports `Revision.Single`, `Revision.Mutual`, `Revision.Family`,
  `Revision.Step`, `Revision.History`, and `Relation.ReflTransGen (Revision.Step _)`
  on `.v438`, as well as `TypedDeclStep` and `TypedEnvExt` on `.v436`.
* **Deriving `Spec.AxiomPolicy` permission directly from authored admission**:
  `derived_perm_propext`, `derived_perm_choice`, `derived_perm_sound`, and
  `derived_perm_quotient` discharge `Spec.axiomAllowed` directly from the local
  authored `Allows C p old S` judgment, eliminating manual policy assumptions.
* **Mixed & repeated multi-axiom sessions and separating controls**:
  end-to-end mixed sessions (`DeclareQuotient` + `propext` + `Quot.sound` +
  `Classical.choice` under local policies lifted to `sessionPolicyOf` and
  `AxiomPolicy.standard`) on both `.v438` and `.v436`, repeated `.require`-style
  checks under repeated mixed policies, and refusal controls for duplicate
  publications, omitted policies, arbitrary non-canonical axioms, and `Policy.sealed`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation
open ParametricSource (ParameterTerms)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme Policy policy admitted)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open UnseenValues (expr level head value saying assumed declared atLevel)
open AppliedFamily (field)
open Elimination (oneAt)
open Ordinary (From params)
open DeclarationOrder (Library Allows)
open Files (Names Issued)
open QuotientAgreement (answer)
open QuotientMembers (soundType)
open QuotientAdmission (nameConst u0 SafeEqDecl
  equalClasses_iff equalClasses_published_iff
  quotient_step_v438 quotient_step_v436
  quotSound_step_v438 quotSound_step_v436)
open PropextAdmission (propextType equalPropositions_iff equalPropositions_published_iff
  policy_excludes_propext_assumption propext_step_v438 propext_step_v436)
open ChoiceAdmission (choiceType choice_iff choice_published_iff
  policy_excludes_choice_assumption choose_excludes_propext
  choice_step_v438 choice_step_v436)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec

namespace PolicyCorrespondence

set_option smartUnfolding true

/-! ## Local-to-session permission map and `PolicyLe` preorder -/

section PermissionAlgebra

/-- Decidable equality on authored `Articles.Policy`. -/
def policyEq : Policy → Policy → Bool
  | .sealed, .sealed => true
  | .open, .open => true
  | .propext, .propext => true
  | .choose, .choose => true
  | .sound, .sound => true
  | _, _ => false

theorem policyEq_iff (p q : Policy) : policyEq p q = true ↔ p = q := by
  cases p <;> cases q <;> simp [policyEq]

/-- Exact minimal `Spec.AxiomPolicy` corresponding to a single local authored `Policy`. -/
def specPolicyOf : Policy → AxiomPolicy
  | .sealed  => { allowUnsafe := false, allowPartial := false, allowedAxioms := some [] }
  | .propext => { allowUnsafe := false, allowPartial := false, allowedAxioms := some [propextName] }
  | .choose  => { allowUnsafe := false, allowPartial := false, allowedAxioms := some [choiceName] }
  | .sound   => { allowUnsafe := false, allowPartial := false, allowedAxioms := some [quotSoundName] }
  | .open    => { allowUnsafe := false, allowPartial := false, allowedAxioms := none }

/-- Compatibility of `specPolicyOf p` with `OriginalArticle`'s open-policy requirement. -/
theorem specPolicyOf_open_compatible (p : Policy) :
    p = .open → (specPolicyOf p).allowedAxioms = none := by
  rintro rfl; rfl

/-- Exact minimal `Spec.AxiomPolicy` for a session containing a (possibly repeated, mixed)
list of local authored policies `ps`. -/
def sessionPolicyOf (ps : List Policy) : AxiomPolicy :=
  if ps.any (policyEq · .open) then
    { allowUnsafe := false, allowPartial := false, allowedAxioms := none }
  else
    { allowUnsafe := false, allowPartial := false,
      allowedAxioms := some (ps.filterMap fun
        | .propext => some propextName
        | .choose  => some choiceName
        | .sound   => some quotSoundName
        | _        => none) }

/-- Session policy subsumption `α ≤ β`: every declaration admitted under `α` remains
admitted under `β` (monotone in unsafe/partial/axiom permissions, and whenever `β` requires
canonical standard axioms, `α` already required them). -/
structure PolicyLe (α β : AxiomPolicy) : Prop where
  unsafeMono : α.allowUnsafe = true → β.allowUnsafe = true
  partialMono : α.allowPartial = true → β.allowPartial = true
  axiomMono : ∀ nm isUnsafe, axiomAllowed α nm isUnsafe → axiomAllowed β nm isUnsafe
  canonicalMono : β.allowedAxioms.isSome = true → α.allowedAxioms.isSome = true

theorem PolicyLe.refl (α : AxiomPolicy) : PolicyLe α α :=
  ⟨id, id, fun _ _ h => h, id⟩

theorem PolicyLe.trans {α β γ : AxiomPolicy} (h1 : PolicyLe α β) (h2 : PolicyLe β γ) :
    PolicyLe α γ :=
  ⟨fun h => h2.unsafeMono (h1.unsafeMono h),
   fun h => h2.partialMono (h1.partialMono h),
   fun nm u h => h2.axiomMono nm u (h1.axiomMono nm u h),
   fun h => h1.canonicalMono (h2.canonicalMono h)⟩

private theorem propext_not_quot : isQuotFamily propextName = false := by
  simp [isQuotFamily, propextName, quotName, quotMkName, quotLiftName, quotIndName]

private theorem choice_not_quot : isQuotFamily choiceName = false := by
  simp [isQuotFamily, choiceName, quotName, quotMkName, quotLiftName, quotIndName]

private theorem sound_not_quot : isQuotFamily quotSoundName = false := by
  simp [isQuotFamily, quotSoundName, quotName, quotMkName, quotLiftName, quotIndName]

/-- Exact single-policy axiom permission for `propext`. -/
theorem specPolicyOf_propext_iff (p : Policy) :
    axiomAllowed (specPolicyOf p) propextName false ↔ p = .propext ∨ p = .open := by
  cases p <;>
    simp [specPolicyOf, axiomAllowed, isQuotFamily, propextName, choiceName, quotSoundName,
      quotName, quotMkName, quotLiftName, quotIndName]

/-- Exact single-policy axiom permission for `Classical.choice`. -/
theorem specPolicyOf_choice_iff (p : Policy) :
    axiomAllowed (specPolicyOf p) choiceName false ↔ p = .choose ∨ p = .open := by
  cases p <;>
    simp [specPolicyOf, axiomAllowed, isQuotFamily, propextName, choiceName, quotSoundName,
      quotName, quotMkName, quotLiftName, quotIndName]

/-- Exact single-policy axiom permission for `Quot.sound`. -/
theorem specPolicyOf_sound_iff (p : Policy) :
    axiomAllowed (specPolicyOf p) quotSoundName false ↔ p = .sound ∨ p = .open := by
  cases p <;>
    simp [specPolicyOf, axiomAllowed, isQuotFamily, propextName, choiceName, quotSoundName,
      quotName, quotMkName, quotLiftName, quotIndName]

/-- Any non-canonical safe name is allowed under `specPolicyOf p` iff `p = .open`. -/
theorem specPolicyOf_other_iff (p : Policy) {nm : Name}
    (hNotQ : isQuotFamily nm = false)
    (h1 : nm ≠ propextName) (h2 : nm ≠ choiceName) (h3 : nm ≠ quotSoundName) :
    axiomAllowed (specPolicyOf p) nm false ↔ p = .open := by
  cases p <;> simp [specPolicyOf, axiomAllowed, hNotQ, h1, h2, h3]

private theorem any_open_iff (ps : List Policy) :
    ps.any (policyEq · .open) = true ↔ .open ∈ ps := by
  simp only [List.any_eq_true, policyEq_iff]
  exact ⟨fun ⟨p, hp, heq⟩ => heq ▸ hp, fun h => ⟨.open, h, rfl⟩⟩

private theorem mem_filterMap_session (ps : List Policy) (nm : Name) :
    nm ∈ ps.filterMap (fun
        | .propext => some propextName
        | .choose  => some choiceName
        | .sound   => some quotSoundName
        | _        => none) ↔
      (nm = propextName ∧ .propext ∈ ps) ∨
      (nm = choiceName ∧ .choose ∈ ps) ∨
      (nm = quotSoundName ∧ .sound ∈ ps) := by
  constructor
  · intro h
    obtain ⟨p, hp, hmap⟩ := List.mem_filterMap.mp h
    cases p <;> simp at hmap
    · exact .inl ⟨hmap.symm, hp⟩
    · exact .inr (.inl ⟨hmap.symm, hp⟩)
    · exact .inr (.inr ⟨hmap.symm, hp⟩)
  · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩)
    · exact List.mem_filterMap.mpr ⟨.propext, hp, rfl⟩
    · exact List.mem_filterMap.mpr ⟨.choose, hp, rfl⟩
    · exact List.mem_filterMap.mpr ⟨.sound, hp, rfl⟩

/-- Exact bidirectional characterization of `axiomAllowed (sessionPolicyOf ps) nm false`
for any non-quotient-family name `nm` and any (possibly repeated, mixed) policy list `ps`. -/
theorem sessionPolicyOf_allows_iff (ps : List Policy) {nm : Name}
    (hNotQ : isQuotFamily nm = false) :
    axiomAllowed (sessionPolicyOf ps) nm false ↔
      .open ∈ ps ∨
      (nm = propextName ∧ .propext ∈ ps) ∨
      (nm = choiceName ∧ .choose ∈ ps) ∨
      (nm = quotSoundName ∧ .sound ∈ ps) := by
  unfold sessionPolicyOf
  by_cases hOpen : ps.any (policyEq · .open) = true
  · rw [ite_eq_left hOpen]
    have hMem : .open ∈ ps := (any_open_iff ps).mp hOpen
    simp [axiomAllowed, hNotQ, hMem]
  · have hF : ps.any (policyEq · .open) = false := Bool.eq_false_iff.mpr hOpen
    rw [ite_eq_right (by simp [hF])]
    have hNotOpen : .open ∉ ps := fun hm => hOpen ((any_open_iff ps).mpr hm)
    simp only [axiomAllowed, hNotQ, Bool.false_eq_true, false_implies, true_and, hNotOpen, false_or]
    exact mem_filterMap_session ps nm

theorem sessionPolicyOf_isSome_iff (ps : List Policy) :
    (sessionPolicyOf ps).allowedAxioms.isSome = true ↔ .open ∉ ps := by
  unfold sessionPolicyOf
  by_cases hOpen : ps.any (policyEq · .open) = true
  · rw [ite_eq_left hOpen]
    have hMem : .open ∈ ps := (any_open_iff ps).mp hOpen
    simp [hMem]
  · have hF : ps.any (policyEq · .open) = false := Bool.eq_false_iff.mpr hOpen
    rw [ite_eq_right (by simp [hF])]
    have hNotOpen : .open ∉ ps := fun hm => hOpen ((any_open_iff ps).mpr hm)
    simp [hNotOpen]

/-- Every local policy `p ∈ ps` embeds monotonically into `sessionPolicyOf ps`. -/
theorem specPolicyOf_le_sessionPolicyOf {p : Policy} {ps : List Policy} (hp : p ∈ ps) :
    PolicyLe (specPolicyOf p) (sessionPolicyOf ps) := by
  refine ⟨(fun h => by cases p <;> cases h), (fun h => by cases p <;> cases h), ?_, ?_⟩
  · intro nm isUnsafe hAllow
    cases isUnsafe
    · have hNotQ := hAllow.1
      rw [sessionPolicyOf_allows_iff ps hNotQ]
      cases p
      · simp [specPolicyOf, axiomAllowed] at hAllow
      · exact .inl hp
      · simp [specPolicyOf, axiomAllowed] at hAllow
        exact .inr (.inl ⟨hAllow.2, hp⟩)
      · simp [specPolicyOf, axiomAllowed] at hAllow
        exact .inr (.inr (.inl ⟨hAllow.2, hp⟩))
      · simp [specPolicyOf, axiomAllowed] at hAllow
        exact .inr (.inr (.inr ⟨hAllow.2, hp⟩))
    · have hU := hAllow.2.1 rfl
      cases p <;> cases hU
  · intro hSome
    have hNotOpen : .open ∉ ps := (sessionPolicyOf_isSome_iff ps).mp hSome
    cases p
    · rfl
    · exact False.elim (hNotOpen hp)
    · rfl
    · rfl
    · rfl

/-- Inclusion of policy sets (including deduplication and reordering of repeated mixed
policies) induces `PolicyLe` between their session policies. -/
theorem sessionPolicyOf_subset {ps qs : List Policy} (hsub : ∀ p ∈ ps, p ∈ qs) :
    PolicyLe (sessionPolicyOf ps) (sessionPolicyOf qs) := by
  have hFalseU : (sessionPolicyOf ps).allowUnsafe = false := by
    unfold sessionPolicyOf; split <;> rfl
  have hFalseP : (sessionPolicyOf ps).allowPartial = false := by
    unfold sessionPolicyOf; split <;> rfl
  refine ⟨(fun h => by rw [hFalseU] at h; cases h), (fun h => by rw [hFalseP] at h; cases h), ?_, ?_⟩
  · intro nm isUnsafe hAllow
    cases isUnsafe
    · have hNotQ := hAllow.1
      rw [sessionPolicyOf_allows_iff qs hNotQ]
      rcases (sessionPolicyOf_allows_iff ps hNotQ).mp hAllow with
        hO | ⟨hE, hP⟩ | ⟨hE, hC⟩ | ⟨hE, hS⟩
      · exact .inl (hsub .open hO)
      · exact .inr (.inl ⟨hE, hsub .propext hP⟩)
      · exact .inr (.inr (.inl ⟨hE, hsub .choose hC⟩))
      · exact .inr (.inr (.inr ⟨hE, hsub .sound hS⟩))
    · have hU := hAllow.2.1 rfl
      rw [hFalseU] at hU; cases hU
  · intro hSome
    have hNotOpenQ : .open ∉ qs := (sessionPolicyOf_isSome_iff qs).mp hSome
    exact (sessionPolicyOf_isSome_iff ps).mpr (fun hm => hNotOpenQ (hsub .open hm))

/-- Repeated policies in a session list collapse to the exact same `PolicyLe` equivalence class. -/
theorem sessionPolicyOf_dedup (p : Policy) (ps : List Policy) :
    PolicyLe (sessionPolicyOf (p :: p :: ps)) (sessionPolicyOf (p :: ps)) ∧
    PolicyLe (sessionPolicyOf (p :: ps)) (sessionPolicyOf (p :: p :: ps)) :=
  ⟨sessionPolicyOf_subset (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact List.mem_cons_self
      · exact hq'),
   sessionPolicyOf_subset (fun q hq => List.mem_cons_of_mem p hq)⟩

/-- `sessionPolicyOf ps ≤ AxiomPolicy.standard` if and only if `.open ∉ ps`. -/
theorem sessionPolicyOf_le_standard_iff (ps : List Policy) :
    PolicyLe (sessionPolicyOf ps) AxiomPolicy.standard ↔ .open ∉ ps := by
  constructor
  · intro hLe
    exact (sessionPolicyOf_isSome_iff ps).mp (hLe.canonicalMono rfl)
  · intro hNotOpen
    have hFalseU : (sessionPolicyOf ps).allowUnsafe = false := by
      unfold sessionPolicyOf; split <;> rfl
    have hFalseP : (sessionPolicyOf ps).allowPartial = false := by
      unfold sessionPolicyOf; split <;> rfl
    refine ⟨(fun h => by rw [hFalseU] at h; cases h), (fun h => by rw [hFalseP] at h; cases h), ?_, ?_⟩
    · intro nm isUnsafe hAllow
      cases isUnsafe
      · have hNotQ := hAllow.1
        rcases (sessionPolicyOf_allows_iff ps hNotQ).mp hAllow with
          hO | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact False.elim (hNotOpen hO)
        · simp [axiomAllowed, hNotQ, AxiomPolicy.standard]
        · simp [axiomAllowed, hNotQ, AxiomPolicy.standard]
        · simp [axiomAllowed, hNotQ, AxiomPolicy.standard]
      · have hU := hAllow.2.1 rfl
        rw [hFalseU] at hU; cases hU
    · intro _
      exact (sessionPolicyOf_isSome_iff ps).mpr hNotOpen

/-- `Spec.AxiomPolicy.standard` is mutually `PolicyLe`-equivalent to
`sessionPolicyOf [.propext, .sound, .choose]`. -/
theorem standard_equiv_sessionPolicyOf :
    PolicyLe (sessionPolicyOf [.propext, .sound, .choose]) AxiomPolicy.standard ∧
    PolicyLe AxiomPolicy.standard (sessionPolicyOf [.propext, .sound, .choose]) := by
  refine ⟨(sessionPolicyOf_le_standard_iff _).mpr (by simp), ?_⟩
  refine ⟨(fun h => by cases h), (fun h => by cases h), ?_, fun _ => rfl⟩
  intro nm isUnsafe hAllow
  cases isUnsafe
  · have hNotQ := hAllow.1
    rw [sessionPolicyOf_allows_iff _ hNotQ]
    simp only [axiomAllowed, AxiomPolicy.standard, List.mem_cons, List.not_mem_nil, or_false] at hAllow
    rcases hAllow.2.2 with rfl | rfl | rfl
    · exact .inr (.inl ⟨rfl, by simp⟩)
    · exact .inr (.inr (.inr ⟨rfl, by simp⟩))
    · exact .inr (.inr (.inl ⟨rfl, by simp⟩))
  · exact False.elim (by cases hAllow.2.1 rfl)

end PermissionAlgebra

/-! ## `PolicyLe` monotonicity across `.v438` (`Revision.*`) and `.v436` (`TypedDeclStep`) -/

section Monotonicity

open Revision

theorem PolicyLe.single {α β : AxiomPolicy} (hLe : PolicyLe α β) {t : Revision.Theory} {ci : ConstInfo}
    (h : Revision.Single α t ci) : Revision.Single β t ci := by
  cases h with
  | assumption hPol hCan hWF hTy =>
    exact .assumption (hLe.axiomMono _ _ hPol) (fun hs => hCan (hLe.canonicalMono hs)) hWF hTy
  | definition hSafe hPart hWFT hWFV hTy hVal =>
    exact .definition hSafe (fun hp => hLe.partialMono (hPart hp)) hWFT hWFV hTy hVal
  | proof hWFT hWFV hTy hProp hVal =>
    exact .proof hWFT hWFV hTy hProp hVal
  | opaqueValue hUns hWFT hWFV hTy hVal =>
    exact .opaqueValue (fun hu => hLe.unsafeMono (hUns hu)) hWFT hWFV hTy hVal

theorem PolicyLe.mutual {α β : AxiomPolicy} (hLe : PolicyLe α β) {t : Revision.Theory}
    {U : Nat} {s : DefinitionSafety} {defs : List MutualDef}
    (h : Revision.Mutual α t U s defs) : Revision.Mutual β t U s defs :=
  { h with
    allowUnsafe := fun hu => hLe.unsafeMono (h.allowUnsafe hu)
    allowPartial := fun hp => hLe.partialMono (h.allowPartial hp) }

theorem PolicyLe.family {α β : AxiomPolicy} (hLe : PolicyLe α β) {t : Revision.Theory}
    {r : Revision.Layout.Request}
    (h : Revision.Family α t r) : Revision.Family β t r :=
  { h with permitted := fun hu => hLe.unsafeMono (h.permitted hu) }

theorem PolicyLe.step {α β : AxiomPolicy} (hLe : PolicyLe α β) {t u : Revision.Theory}
    (h : Revision.Step α t u) : Revision.Step β t u := by
  cases h with
  | single hF hQ hS => exact .single hF hQ (hLe.single hS)
  | mutualDefs hM => exact .mutualDefs (hLe.mutual hM)
  | quotient hR hL => exact .quotient hR hL
  | inductiveBlock hF hLaws => exact .inductiveBlock (hLe.family hF) hLaws

theorem PolicyLe.steps {α β : AxiomPolicy} (hLe : PolicyLe α β) {t u : Revision.Theory}
    (h : Relation.ReflTransGen (Revision.Step α) t u) :
    Relation.ReflTransGen (Revision.Step β) t u := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact .tail ih (hLe.step st)

theorem PolicyLe.history {α β : AxiomPolicy} (hLe : PolicyLe α β) {t : Revision.Theory}
    (h : Revision.History α t) : Revision.History β t := by
  induction h with
  | empty => exact .empty
  | step _ st ih => exact .step ih (hLe.step st)

theorem PolicyLe.typedDeclStep {ext : Bool} {pg : ProjGuardPolicy} {α β : AxiomPolicy}
    (hLe : PolicyLe α β) {st st' : Spec.Env × (Spec.Equation → Prop)}
    (h : TypedDeclStep ext pg α st st') : TypedDeclStep ext pg β st st' := by
  cases h with
  | addAxiom nm U ty isUnsafe u hFresh hPol hStd hWF hTy =>
    exact .addAxiom nm U ty isUnsafe u hFresh (hLe.axiomMono _ _ hPol)
      (fun hs => hStd (hLe.canonicalMono hs)) hWF hTy
  | addDef nm U ty val s u hFresh hNotQ hSafe hPol hWFT hWFV hTy hVal =>
    exact .addDef nm U ty val s u hFresh hNotQ hSafe (fun hp => hLe.partialMono (hPol hp))
      hWFT hWFV hTy hVal
  | addThm nm U ty val u hFresh hNotQ hWFT hWFV hTy hProp hVal =>
    exact .addThm nm U ty val u hFresh hNotQ hWFT hWFV hTy hProp hVal
  | addOpaque nm U ty val isUnsafe u hFresh hNotQ hPol hWFT hTy hVal =>
    exact .addOpaque nm U ty val isUnsafe u hFresh hNotQ (fun hu => hLe.unsafeMono (hPol hu))
      hWFT hTy hVal
  | addMutual U s defs hNe hSafe hPol hNotQ hFresh hNodup hWFT hWFV hClosed hTy hVal =>
    exact .addMutual U s defs hNe hSafe
      ⟨fun hu => hLe.unsafeMono (hPol.1 hu), fun hp => hLe.partialMono (hPol.2 hp)⟩
      hNotQ hFresh hNodup hWFT hWFV hClosed hTy hVal
  | addQuot hInit hEq hFresh => exact .addQuot hInit hEq hFresh
  | addInductive isUnsafe decl hPol hNotQ hFresh hNodup hWF hLaid =>
    exact .addInductive isUnsafe decl (fun hu => hLe.unsafeMono (hPol hu))
      hNotQ hFresh hNodup hWF hLaid

theorem PolicyLe.typedEnvExt {ext : Bool} {pg : ProjGuardPolicy} {α β : AxiomPolicy}
    (hLe : PolicyLe α β) {st st' : Spec.Env × (Spec.Equation → Prop)}
    (h : TypedEnvExt ext pg α st st') : TypedEnvExt ext pg β st st' := by
  induction h with
  | refl => exact .refl _
  | step _ st ih => exact .step ih (hLe.typedDeclStep st)

end Monotonicity

/-! ## Deriving `Spec.AxiomPolicy` permission directly from local authored admission -/

section DerivedPermissions

set_option smartUnfolding false in
/-- `Policy.propext` and `Policy.choose` both refuse `soundType`. -/
theorem policy_excludes_sound_other {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (old : Library N) (q e : T (Names N) (params 1) head) (u v : T (Names N) (params 1) level) :
    (¬ Allows C .propext old (LevelTransport.publish (n := 1) (saying (soundType q e u v) assumed))) ∧
    (¬ Allows C .choose old (LevelTransport.publish (n := 1) (saying (soundType q e u v) assumed))) := by
  have stripPiBoth : ∀ {Γ : List (Ty H Empty)} {d₁ d₂ : T (Names N) Γ expr}
      {b₁ b₂ : T (Names N) (expr :: Γ) expr},
      field d₁ b₁ = field d₂ b₂ → d₁ = d₂ ∧ b₁ = b₂ := by
    intro _ _ _ _ _ h; cases h; exact ⟨rfl, rfl⟩
  constructor
  · intro hProp
    rw [TelescopePublication.allows C, Ordinary.open_levels C,
      equalPropositions_iff Ordinary.issued_clear (Ordinary.context_clear 1)] at hProp
    obtain ⟨_, _, hEq, _, _⟩ := hProp
    -- `soundType` has 2nd domain `A → A → Prop`, whereas `propextType` has 2nd domain `Sort 0`:
    have hDom2 := (stripPiBoth (stripPiBoth hEq).2).1
    cases hDom2
  · intro hCh
    rw [choice_published_iff C old] at hCh
    obtain ⟨_, _, hEq, _, _, _⟩ := hCh
    -- `soundType` has 3rd Pi binder, whereas `choiceType` has body `.var (.succ .zero)`:
    have hB := (stripPiBoth (stripPiBoth hEq).2).2
    cases hB

/-- **Derived `propext` permission from authored admission**:
if `Allows C p old (publish (saying (propextType i e) assumed))` holds for ANY local authored
policy `p : Policy`, then `p = .propext ∨ p = .open`, and therefore
`axiomAllowed (specPolicyOf p) propextName false` holds automatically (and likewise for any
`α` with `PolicyLe (specPolicyOf p) α`). -/
theorem derived_perm_propext {N : Type} (C : GuardedPremises.Interpretation (Names N))
    {p : Policy} {old : Library N} {i e : T (Names N) (params 0) head}
    (yes : Allows C p old (LevelTransport.publish (n := 0) (saying (propextType i e) assumed))) :
    (p = .propext ∨ p = .open) ∧
    axiomAllowed (specPolicyOf p) propextName false ∧
    ∀ {α : AxiomPolicy}, PolicyLe (specPolicyOf p) α → axiomAllowed α propextName false := by
  have hCase : p = .propext ∨ p = .open := by
    cases p with
    | sealed => exact False.elim ((policy_excludes_propext_assumption C old i e).1 yes)
    | sound => exact False.elim ((policy_excludes_propext_assumption C old i e).2 yes)
    | choose => exact False.elim (choose_excludes_propext C old i e yes)
    | propext => exact .inl rfl
    | «open» => exact .inr rfl
  have hAllow : axiomAllowed (specPolicyOf p) propextName false :=
    (specPolicyOf_propext_iff p).mpr hCase
  exact ⟨hCase, hAllow, fun hLe => hLe.axiomMono _ _ hAllow⟩

/-- **Derived `Classical.choice` permission from authored admission**:
if `Allows C p old (publish (saying (choiceType n u) assumed))` holds for ANY local authored
policy `p : Policy`, then `p = .choose ∨ p = .open`, and therefore
`axiomAllowed (specPolicyOf p) choiceName false` holds automatically. -/
theorem derived_perm_choice {N : Type} (C : GuardedPremises.Interpretation (Names N))
    {p : Policy} {old : Library N} {n : T (Names N) (params 1) head} {u : T (Names N) (params 1) level}
    (yes : Allows C p old (LevelTransport.publish (n := 1) (saying (choiceType n u) assumed))) :
    (p = .choose ∨ p = .open) ∧
    axiomAllowed (specPolicyOf p) choiceName false ∧
    ∀ {α : AxiomPolicy}, PolicyLe (specPolicyOf p) α → axiomAllowed α choiceName false := by
  have hCase : p = .choose ∨ p = .open := by
    cases p with
    | sealed => exact False.elim ((policy_excludes_choice_assumption C old n u).1 yes)
    | propext => exact False.elim ((policy_excludes_choice_assumption C old n u).2.1 yes)
    | sound => exact False.elim ((policy_excludes_choice_assumption C old n u).2.2 yes)
    | choose => exact .inl rfl
    | «open» => exact .inr rfl
  have hAllow : axiomAllowed (specPolicyOf p) choiceName false :=
    (specPolicyOf_choice_iff p).mpr hCase
  exact ⟨hCase, hAllow, fun hLe => hLe.axiomMono _ _ hAllow⟩

/-- **Derived `Quot.sound` permission from authored admission**:
if `Allows C p old (publish (saying (soundType q e u v) assumed))` holds for ANY local authored
policy `p : Policy`, then `p = .sound ∨ p = .open`, and therefore
`axiomAllowed (specPolicyOf p) quotSoundName false` holds automatically. -/
theorem derived_perm_sound {N : Type} (C : GuardedPremises.Interpretation (Names N))
    {p : Policy} {old : Library N} {q e : T (Names N) (params 1) head}
    {u v : T (Names N) (params 1) level}
    (yes : Allows C p old (LevelTransport.publish (n := 1) (saying (soundType q e u v) assumed))) :
    (p = .sound ∨ p = .open) ∧
    axiomAllowed (specPolicyOf p) quotSoundName false ∧
    ∀ {α : AxiomPolicy}, PolicyLe (specPolicyOf p) α → axiomAllowed α quotSoundName false := by
  have hCase : p = .sound ∨ p = .open := by
    cases p with
    | sealed => exact False.elim (QuotientAdmission.policy_excludes_sound_assumption C old _ yes)
    | propext => exact False.elim ((policy_excludes_sound_other C old q e u v).1 yes)
    | choose => exact False.elim ((policy_excludes_sound_other C old q e u v).2 yes)
    | sound => exact .inl rfl
    | «open» => exact .inr rfl
  have hAllow : axiomAllowed (specPolicyOf p) quotSoundName false :=
    (specPolicyOf_sound_iff p).mpr hCase
  exact ⟨hCase, hAllow, fun hLe => hLe.axiomMono _ _ hAllow⟩

/-- **`DeclareQuotient` needs no axiom permission on either side**:
for ANY local authored `p : Policy` (including `Policy.sealed`) and ANY session
`α : Spec.AxiomPolicy` (including sealed `specPolicyOf .sealed`), quotient admission
succeeds on both `.v438` and `.v436`. -/
theorem derived_perm_quotient (p : Policy) {t : Revision.Theory}
    (ok : t.Valid) (hEq : SafeEqDecl t.env)
    (uninit : t.env.quotInit = false)
    (fresh : ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none) :
    Revision.Step (specPolicyOf p) t (Revision.addQuotient t) ∧
    ∀ α : AxiomPolicy, Revision.Step α t (Revision.addQuotient t) := by
  let h := (quotient_step_v438 ok hEq uninit fresh).2.2.2.2.1
  exact ⟨h (specPolicyOf p), h⟩

end DerivedPermissions

/-! ## Mixed & repeated multi-axiom sessions across `.v438` and `.v436` -/

section MixedRepeatedSessions

open Revision

/-- **Mixed canonical session (`.v438`)**:
given local authored admissions for `DeclareQuotient` (under any local `pQ`), `propext`
(under `pP`), `Quot.sound` (under `pS`), and `Classical.choice` (under `pC`), derives all
four `Spec` admission steps using ONLY the local authored policies, lifts them into a single
4-step `Relation.ReflTransGen (Revision.Step (sessionPolicyOf [pQ, pP, pS, pC]))` sequence
preserving `Valid` and `Grows`, AND whenever none of the local policies is `.open`, lifts
the entire session into `Spec.AxiomPolicy.standard`. -/
theorem mixed_session_v438 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    {oldP oldS oldC : Library N} {pQ pP pS pC : Policy}
    {iP eP : T (Names N) (params 0) head}
    {qS eS : T (Names N) (params 1) head} {uS vS : T (Names N) (params 1) level}
    {nC : T (Names N) (params 1) head} {uC : T (Names N) (params 1) level}
    (yesP : Allows C pP oldP (LevelTransport.publish (n := 0) (saying (propextType iP eP) assumed)))
    (yesS : Allows C pS oldS (LevelTransport.publish (n := 1) (saying (soundType qS eS uS vS) assumed)))
    (yesC : Allows C pC oldC (LevelTransport.publish (n := 1) (saying (choiceType nC uC) assumed)))
    {t : Revision.Theory} (ok : t.Valid)
    (hEq : SafeEqDecl t.env) (hIff : IffInstalled t.env) (hNe : NonemptyInstalled t.env)
    (uninit : t.env.quotInit = false)
    (freshQ : ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none)
    (freshP : t.env.lookup propextName = none)
    (freshS : t.env.lookup quotSoundName = none)
    (freshC : t.env.lookup choiceName = none) :
    let ps := [pQ, pP, pS, pC]
    let t1 := Revision.addQuotient t
    let t2 := t1.append [.axiomInfo propextName 0 canonicalPropextType false]
    let t3 := t2.append [.axiomInfo quotSoundName 1 (Revision.v438.soundType) false]
    let t4 := t3.append [.axiomInfo choiceName 1 canonicalChoiceType false]
    Relation.ReflTransGen (Revision.Step (sessionPolicyOf ps)) t t4 ∧
    t4.Valid ∧ Revision.Grows t t4 ∧
    (.open ∉ ps → Relation.ReflTransGen (Revision.Step AxiomPolicy.standard) t t4) := by
  intro ps t1 t2 t3 t4
  have hPermP := (derived_perm_propext C yesP).2.1
  have hPermS := (derived_perm_sound C yesS).2.1
  have hPermC := (derived_perm_choice C yesC).2.1
  -- Step 1: Quotient (policy-independent)
  obtain ⟨hRdy, hInst1, hEqA1, _, hStpQ, hVal1, _⟩ := quotient_step_v438 ok hEq uninit freshQ
  have hStp1 : Revision.Step (specPolicyOf pQ) t t1 := hStpQ (specPolicyOf pQ)
  have hGrows1 : Revision.Grows t t1 := (hStp1.preserves ok).1
  have hEq1 : SafeEqDecl t1.env := hEq.mono hGrows1.names
  have hIff1 : IffInstalled t1.env := ⟨hGrows1.names.lookup hIff.1, hGrows1.names.lookup hIff.2⟩
  have hNe1 : NonemptyInstalled t1.env := ChoiceAdmission.NonemptyInstalled.mono hNe hGrows1.names
  have hFreshP1 : t1.env.lookup propextName = none := by
    change (t.revision.install t.env).lookup propextName = none
    rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact freshP
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, propextName,
        quotName, quotMkName, quotLiftName, quotIndName]
  -- Step 2: propext under `specPolicyOf pP`
  obtain ⟨_, hStp2, hVal2⟩ := propext_step_v438 hVal1 hEq1 hIff1 hFreshP1 hPermP
  have hGrows2 : Revision.Grows t1 t2 := (hStp2.preserves hVal1).1
  have hInst2 : t2.revision.Installed t2.env := by
    rw [← hGrows2.revision]; exact hInst1.mono hGrows2.names
  have hEqA2 : QuotientReduction.EqAllowedAt t2 .safe := by
    intro ci hLook
    have hEq2 : SafeEqDecl t2.env := hEq1.mono hGrows2.names
    exact hEq2.eqAllowed .safe ci hLook
  have hFreshS1 : t1.env.lookup quotSoundName = none := by
    change (t.revision.install t.env).lookup quotSoundName = none
    rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact freshS
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, quotSoundName,
        quotName, quotMkName, quotLiftName, quotIndName]
  have hFreshS2 : t2.env.lookup quotSoundName = none := by
    change (t1.env.extend _).lookup quotSoundName = none
    rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, quotSoundName, propextName])]
    exact hFreshS1
  -- Step 3: Quot.sound under `specPolicyOf pS`
  have hRev2 : t2.revision = .v438 := hVal2.revision
  obtain ⟨uSound, hSoundTy⟩ := QuotientAdmission.soundType_typed hInst2 hEqA2
  rw [hRev2] at hSoundTy hInst2
  have hSingle3 : Revision.Single (specPolicyOf pS) t2
      (.axiomInfo quotSoundName 1 (Revision.v438.soundType) false) :=
    .assumption hPermS
      (fun _ => by
        rw [Revision.canonical, ite_eq_left rfl, hRev2]
        exact ⟨rfl, rfl, hInst2⟩)
      (QuotientAdmission.soundType_levelWF .v438) hSoundTy
  have hStp3 : Revision.Step (specPolicyOf pS) t2 t3 := .single hFreshS2 sound_not_quot hSingle3
  have hGrows3 : Revision.Grows t2 t3 := (hStp3.preserves hVal2).1
  have hVal3 : t3.Valid := (hStp3.preserves hVal2).2
  -- Step 4: Classical.choice under `specPolicyOf pC`
  have hNe3 : NonemptyInstalled t3.env :=
    ChoiceAdmission.NonemptyInstalled.mono (ChoiceAdmission.NonemptyInstalled.mono hNe1 hGrows2.names) hGrows3.names
  have hFreshC1 : t1.env.lookup choiceName = none := by
    change (t.revision.install t.env).lookup choiceName = none
    rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact freshC
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, choiceName,
        quotName, quotMkName, quotLiftName, quotIndName]
  have hFreshC2 : t2.env.lookup choiceName = none := by
    change (t1.env.extend _).lookup choiceName = none
    rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, choiceName, propextName])]
    exact hFreshC1
  have hFreshC3 : t3.env.lookup choiceName = none := by
    change (t2.env.extend _).lookup choiceName = none
    rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, choiceName, quotSoundName])]
    exact hFreshC2
  obtain ⟨_, hStp4, hVal4⟩ := choice_step_v438 hVal3 hNe3 hFreshC3 hPermC
  have hGrows4 : Revision.Grows t3 t4 := (hStp4.preserves hVal3).1
  -- Lift every step into `sessionPolicyOf ps`:
  have hL1 := (specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).step hStp1
  have hL2 := (specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).step hStp2
  have hL3 := (specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).step hStp3
  have hL4 := (specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).step hStp4
  have hSeq : Relation.ReflTransGen (Revision.Step (sessionPolicyOf ps)) t t4 :=
    .tail (.tail (.tail (.tail .refl hL1) hL2) hL3) hL4
  refine ⟨hSeq, hVal4, hGrows1.trans (hGrows2.trans (hGrows3.trans hGrows4)), ?_⟩
  intro hNotOpen
  exact ((sessionPolicyOf_le_standard_iff ps).mpr hNotOpen).steps hSeq

/-- **Mixed canonical session (`.v436`)**:
exact counterpart on `.v436` (`TypedEnvExt true pg (sessionPolicyOf [pQ, pP, pS, pC])`),
preserving `EnvClosed` and lifting to `AxiomPolicy.standard` whenever `.open ∉ ps`. -/
theorem mixed_session_v436 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    {oldP oldS oldC : Library N} {pQ pP pS pC : Policy}
    {iP eP : T (Names N) (params 0) head}
    {qS eS : T (Names N) (params 1) head} {uS vS : T (Names N) (params 1) level}
    {nC : T (Names N) (params 1) head} {uC : T (Names N) (params 1) level}
    (yesP : Allows C pP oldP (LevelTransport.publish (n := 0) (saying (propextType iP eP) assumed)))
    (yesS : Allows C pS oldS (LevelTransport.publish (n := 1) (saying (soundType qS eS uS vS) assumed)))
    (yesC : Allows C pC oldC (LevelTransport.publish (n := 1) (saying (choiceType nC uC) assumed)))
    {pg : ProjGuardPolicy} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed E eqs)
    (hEq : SafeEqDecl E) (hIff : IffInstalled E) (hNe : NonemptyInstalled E)
    (uninit : E.quotInit = false)
    (freshQ : ∀ ci ∈ Revision.v436.quotientConstants, E.lookup ci.name = none)
    (freshP : E.lookup propextName = none)
    (freshS : E.lookup quotSoundName = none)
    (freshC : E.lookup choiceName = none) :
    let ps := [pQ, pP, pS, pC]
    let eqs' := fun df => eqs df ∨ df = quotEqn
    let E1 := Revision.install .v436 E
    let E2 := E1.extend (.axiomInfo propextName 0 canonicalPropextType false)
    let E3 := E2.extend (.axiomInfo quotSoundName 1 (Revision.v436.soundType) false)
    let E4 := E3.extend (.axiomInfo choiceName 1 canonicalChoiceType false)
    TypedEnvExt true pg (sessionPolicyOf ps) (E, eqs) (E4, eqs') ∧
    EnvClosed E4 eqs' ∧
    (.open ∉ ps → TypedEnvExt true pg AxiomPolicy.standard (E, eqs) (E4, eqs')) := by
  intro ps eqs' E1 E2 E3 E4
  have hPermP := (derived_perm_propext C yesP).2.1
  have hPermS := (derived_perm_sound C yesS).2.1
  have hPermC := (derived_perm_choice C yesC).2.1
  obtain ⟨hRdy, hInst1, hStp1, hCl1, _⟩ :=
    quotient_step_v436 (ext := true) (pg := pg) (policy := specPolicyOf pQ) closed hEq uninit freshQ
  have hLe1 : E.LE E1 := hRdy.grows
  have hEq1 : SafeEqDecl E1 := hEq.mono hLe1
  have hIff1 : IffInstalled E1 := ⟨hLe1.lookup hIff.1, hLe1.lookup hIff.2⟩
  have hNe1 : NonemptyInstalled E1 := ChoiceAdmission.NonemptyInstalled.mono hNe hLe1
  have hFreshP1 : E1.lookup propextName = none := by
    dsimp only [E1]
    rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact freshP
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, propextName,
        quotName, quotMkName, quotLiftName, quotIndName]
  obtain ⟨hStp2, hCl2⟩ := propext_step_v436 (pg := pg) hCl1 hEq1 hIff1 hFreshP1 hPermP
  have hLe2 : E1.LE E2 := Env.LE.extend hFreshP1
  have hInst2 : Revision.Installed .v436 E2 := hInst1.mono hLe2
  have hEqA2 : QuotientReduction.EqAllowedAt (Revision.Theory.legacy pg E2 eqs') .safe :=
    (hEq1.mono hLe2).eqAllowed .safe
  have hFreshS1 : E1.lookup quotSoundName = none := by
    dsimp only [E1]
    rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact freshS
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, quotSoundName,
        quotName, quotMkName, quotLiftName, quotIndName]
  have hFreshS2 : E2.lookup quotSoundName = none := by
    dsimp only [E2]
    rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, quotSoundName, propextName])]
    exact hFreshS1
  let tL2 := Revision.Theory.legacy pg E2 eqs'
  obtain ⟨uS', hSoundTy⟩ := QuotientAdmission.soundType_typed (t := tL2) hInst2 hEqA2
  have hClosedVis2 : EnvClosed tL2.visible tL2.equations := by
    change EnvClosed E2 tL2.equations
    rw [Revision.Theory.legacy_equations]
    exact hCl2
  have hSoundTyped : TypedHasType true pg E2 eqs' 1 .safe [] (Revision.v436.soundType) (.sort uS') := by
    have hF := hSoundTy.forget (fun _ => hClosedVis2)
    rwa [Revision.Theory.legacy_equations] at hF
  have hStp3 : TypedDeclStep true pg (specPolicyOf pS) (E2, eqs') (E3, eqs') :=
    .addAxiom quotSoundName 1 (Revision.v436.soundType) false uS' hFreshS2 hPermS
      (fun _ => (Revision.legacy_sound_iff _ _ _).mp ⟨rfl, rfl, hInst2⟩)
      (QuotientAdmission.soundType_levelWF .v436) hSoundTyped
  have hCl3 : EnvClosed E3 eqs' :=
    hCl2.extend (by simp [ConstInfo.type, Revision.soundType, Spec.Expr.forallTel, Spec.Expr.ClosedN])
      (fun _ h => by simp [ConstInfo.deltaValue?] at h)
  have hLe3 : E2.LE E3 := Env.LE.extend hFreshS2
  have hNe3 : NonemptyInstalled E3 :=
    ChoiceAdmission.NonemptyInstalled.mono (ChoiceAdmission.NonemptyInstalled.mono hNe1 hLe2) hLe3
  have hFreshC1 : E1.lookup choiceName = none := by
    dsimp only [E1]
    rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact freshC
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, choiceName,
        quotName, quotMkName, quotLiftName, quotIndName]
  have hFreshC2 : E2.lookup choiceName = none := by
    dsimp only [E2]
    rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, choiceName, propextName])]
    exact hFreshC1
  have hFreshC3 : E3.lookup choiceName = none := by
    dsimp only [E3]
    rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, choiceName, quotSoundName])]
    exact hFreshC2
  obtain ⟨hStp4, hCl4⟩ := choice_step_v436 (pg := pg) hCl3 hNe3 hFreshC3 hPermC
  have hL1 := (specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).typedDeclStep hStp1
  have hL2 := (specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).typedDeclStep hStp2
  have hL3 := (specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).typedDeclStep hStp3
  have hL4 := (specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).typedDeclStep hStp4
  have hExt : TypedEnvExt true pg (sessionPolicyOf ps) (E, eqs) (E4, eqs') :=
    .step (.step (.step (.step (.refl _) hL1) hL2) hL3) hL4
  refine ⟨hExt, hCl4, ?_⟩
  intro hNotOpen
  exact ((sessionPolicyOf_le_standard_iff ps).mpr hNotOpen).typedEnvExt hExt

/-- **Repeated mixed axiom checks (`.require`-style non-binding checks)**:
under a repeated mixed local policy sequence `[.propext, .sound, .propext, .choose, .sound]`,
`sessionPolicyOf` collapses to `AxiomPolicy.standard` (without admitting any extra names)
and permits repeated checks of `propext`, `Quot.sound`, and `Classical.choice` at the same
installed prefix. -/
theorem repeated_mixed_require_checks {t : Revision.Theory}
    (ok : t.Valid) (hEq : SafeEqDecl t.env) (hIff : IffInstalled t.env) (hNe : NonemptyInstalled t.env)
    (uninit : t.env.quotInit = false)
    (freshQ : ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none) :
    let ps := [Policy.propext, .sound, .propext, .choose, .sound]
    let tQ := Revision.addQuotient t
    PolicyLe (sessionPolicyOf ps) AxiomPolicy.standard ∧
    PolicyLe AxiomPolicy.standard (sessionPolicyOf ps) ∧
    Revision.Single (sessionPolicyOf ps) tQ (.axiomInfo propextName 0 canonicalPropextType false) ∧
    Revision.Single (sessionPolicyOf ps) tQ (.axiomInfo quotSoundName 1 (Revision.v438.soundType) false) ∧
    Revision.Single (sessionPolicyOf ps) tQ (.axiomInfo choiceName 1 canonicalChoiceType false) := by
  intro ps tQ
  have hLeStd : PolicyLe (sessionPolicyOf ps) AxiomPolicy.standard :=
    (sessionPolicyOf_le_standard_iff ps).mpr (by simp [ps])
  have hStdLe : PolicyLe AxiomPolicy.standard (sessionPolicyOf ps) :=
    standard_equiv_sessionPolicyOf.2.trans (sessionPolicyOf_subset (fun p hp => by
      simp [ps] at hp ⊢; tauto))
  obtain ⟨_, hInst, hEqA, _, hStpQ, hValQ, _⟩ := quotient_step_v438 ok hEq uninit freshQ
  have hGrows : Revision.Grows t tQ := ((hStpQ .standard).preserves ok).1
  have hEqQ : SafeEqDecl tQ.env := hEq.mono hGrows.names
  have hIffQ : IffInstalled tQ.env := ⟨hGrows.names.lookup hIff.1, hGrows.names.lookup hIff.2⟩
  have hNeQ : NonemptyInstalled tQ.env := ChoiceAdmission.NonemptyInstalled.mono hNe hGrows.names
  have hAllowP : axiomAllowed (sessionPolicyOf ps) propextName false :=
    (sessionPolicyOf_allows_iff ps propext_not_quot).mpr (.inr (.inl ⟨rfl, by simp [ps]⟩))
  have hAllowS : axiomAllowed (sessionPolicyOf ps) quotSoundName false :=
    (sessionPolicyOf_allows_iff ps sound_not_quot).mpr (.inr (.inr (.inr ⟨rfl, by simp [ps]⟩)))
  have hAllowC : axiomAllowed (sessionPolicyOf ps) choiceName false :=
    (sessionPolicyOf_allows_iff ps choice_not_quot).mpr (.inr (.inr (.inl ⟨rfl, by simp [ps]⟩)))
  have hSngP : Revision.Single (sessionPolicyOf ps) tQ (.axiomInfo propextName 0 canonicalPropextType false) :=
    .assumption hAllowP
      (fun _ => by
        rw [Revision.canonical, ite_eq_right (by simp [propextName, quotSoundName])]
        exact ⟨fun _ => ⟨rfl, rfl, hEqQ.eqInstalled, hIffQ⟩,
          fun h => absurd h (by simp [propextName, choiceName]),
          fun h => absurd h (by simp [propextName, quotSoundName])⟩)
      PropextAdmission.propextType_levelWF (PropextAdmission.propextType_typed hEqQ hIffQ)
  have hRevQ : tQ.revision = .v438 := hValQ.revision
  obtain ⟨uS, hSoundTy⟩ := QuotientAdmission.soundType_typed hInst hEqA
  rw [hRevQ] at hSoundTy hInst
  have hSngS : Revision.Single (sessionPolicyOf ps) tQ
      (.axiomInfo quotSoundName 1 (Revision.v438.soundType) false) :=
    .assumption hAllowS
      (fun _ => by rw [Revision.canonical, ite_eq_left rfl, hRevQ]; exact ⟨rfl, rfl, hInst⟩)
      (QuotientAdmission.soundType_levelWF .v438) hSoundTy
  have hSngC : Revision.Single (sessionPolicyOf ps) tQ (.axiomInfo choiceName 1 canonicalChoiceType false) :=
    .assumption hAllowC
      (fun _ => by
        rw [Revision.canonical, ite_eq_right (by simp [choiceName, quotSoundName])]
        exact ⟨fun h => absurd h (by simp [choiceName, propextName]),
          fun _ => ⟨rfl, rfl, hNeQ⟩,
          fun h => absurd h (by simp [choiceName, quotSoundName])⟩)
      ChoiceAdmission.choiceType_levelWF (ChoiceAdmission.choiceType_typed hNeQ)
  exact ⟨hLeStd, hStdLe, hSngP, hSngS, hSngC⟩

end MixedRepeatedSessions

/-! ## Separating policy controls (positive and refusal) -/

section Controls

/-- Policy refusal and boundary controls:
1. **Omitted-policy refusals**: `sessionPolicyOf [.propext, .choose]` refuses `Quot.sound`;
   `sessionPolicyOf [.propext, .sound]` refuses `Classical.choice`;
   `sessionPolicyOf [.choose, .sound]` refuses `propext`.
2. **Repeated-policy non-inflation**: repeating `[.propext, .propext, .sound, .sound, .choose, .choose]`
   still refuses an arbitrary non-canonical axiom name `` `MyExtraAxiom ``.
3. **Open-policy contrast**: including `.open` permits `` `MyExtraAxiom `` (while still
   forbidding `isUnsafe = true` and `isQuotFamily`).
4. **Duplicate publication refusal**: once `propext` is published in `t`, attempting to
   publish `propext` again fails `Revision.Step` freshness (`.single` requires `lookup = none`).
5. **Sealed policy refuses all 3 canonical axioms** (`propext`, `Classical.choice`, `Quot.sound`)
   while still allowing `DeclareQuotient`. -/
theorem controls_policy :
    (¬ axiomAllowed (sessionPolicyOf [.propext, .choose]) quotSoundName false) ∧
    (¬ axiomAllowed (sessionPolicyOf [.propext, .sound]) choiceName false) ∧
    (¬ axiomAllowed (sessionPolicyOf [.choose, .sound]) propextName false) ∧
    (¬ axiomAllowed (sessionPolicyOf [.propext, .propext, .sound, .sound, .choose, .choose])
      `MyExtraAxiom false) ∧
    (axiomAllowed (sessionPolicyOf [.propext, .open, .choose]) `MyExtraAxiom false) ∧
    (∀ (α : AxiomPolicy) (t : Revision.Theory),
      ¬ Spec.OrdinaryHistory.Sequence α t
        [.axiomInfo propextName 0 canonicalPropextType false,
         .axiomInfo propextName 0 canonicalPropextType false]) ∧
    (¬ axiomAllowed (specPolicyOf .sealed) propextName false ∧
     ¬ axiomAllowed (specPolicyOf .sealed) choiceName false ∧
     ¬ axiomAllowed (specPolicyOf .sealed) quotSoundName false) := by
  have hExtraNotQ : isQuotFamily `MyExtraAxiom = false := by
    simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sessionPolicyOf_allows_iff _ sound_not_quot]
    simp [quotSoundName, propextName, choiceName]
  · rw [sessionPolicyOf_allows_iff _ choice_not_quot]
    simp [quotSoundName, propextName, choiceName]
  · rw [sessionPolicyOf_allows_iff _ propext_not_quot]
    simp [quotSoundName, propextName, choiceName]
  · rw [sessionPolicyOf_allows_iff _ hExtraNotQ]
    simp [quotSoundName, propextName, choiceName]
  · rw [sessionPolicyOf_allows_iff _ hExtraNotQ]
    exact .inl (by simp)
  · intro α t hSeq
    cases hSeq with
    | next _ _ _ tail =>
      cases tail with
      | next hFresh2 _ _ _ =>
        have hPresent : (t.append [.axiomInfo propextName 0 canonicalPropextType false]).env.lookup propextName =
            some (.axiomInfo propextName 0 canonicalPropextType false) :=
          Env.lookup_extend_self _ _
        simp only [ConstInfo.name] at hFresh2
        rw [hPresent] at hFresh2
        cases hFresh2
  · rw [specPolicyOf_propext_iff]; simp
  · rw [specPolicyOf_choice_iff]; simp
  · rw [specPolicyOf_sound_iff]; simp

end Controls

end PolicyCorrespondence
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
