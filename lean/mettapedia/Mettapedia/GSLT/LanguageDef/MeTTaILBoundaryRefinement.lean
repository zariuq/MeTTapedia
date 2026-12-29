module

public import Mettapedia.Languages.ProcessCalculi.Common.VisibleSolutions
public import Mettapedia.GSLT.LanguageDef.MeTTaILCore
public import Mettapedia.GSLT.LanguageDef.MeTTaILLambdaSoundness

/-!
# MeTTa-IL Boundary Refinement, Cross-Language Sealing, and Subgraph Non-Interference

This module establishes three foundational soundness theorems governing MeTTa-IL execution
boundaries, reusing `Mettapedia.Languages.ProcessCalculi.VisibleSolutions`,
`Mettapedia.GSLT.LanguageDef.MeTTaILCore`, and
`Mettapedia.GSLT.LanguageDef.MeTTaILLambdaSoundness`:

1. **Private Fast-Lane Refinement & Observable Envelope Separation (Section 1)**:
   - Models split `(visible ⊕ private)` dependent assignments where a lowered fast lane
     computes private bindings deterministically from visible inputs.
   - Proves via `VisibleSolutions.agreement`, `VisibleSolutions.preserves_iff_reflects`, and
     `VisibleSolutions.possible_iff` that every visible-only observation (`ReadsOnly agreeVis p`)
     is preserved and reflected identically (`privateFastLane_preserves_iff_reflects`), and that
     visible-preserving refinements compose (`preserves_trans`).
   - Negative Control 1 (joint-visibility correlation = `tell` vs `let`): adding `x = y` on two
     visible Booleans preserves single-variable observations on `{x}` alone and `{y}` alone, yet
     refutes `Preserves` on `{x, y}` jointly (`joint_correlation_breaks_visible_preserves`).
   - Negative Control 2 (envelope precision): answer-set equivalence does NOT determine
     multiplicity, answer order, completion status (`Pending` vs `Complete`), or empty-answer
     vs refusal/fault distinction, justifying the 4-way observable boundary envelope
     `BoundaryEnvelope` (`complete | pending | unadmitted | fault`) coupled to `diagnoseMeTTaIL`.
2. **Multi-Language `lang:` Boundary Embedding–Projection & Sealing (Section 2)**:
   - Defines `BoundaryVal`, sealed `OpaqueHandle` (`opaqueQuote`, `opaqueCursor`, `opaqueStore`),
     `HostGuestBoundary`, and `WellFormedBoundary` ($\mathcal{H} \leftarrow \mathcal{B} \rightarrow \mathcal{G}$).
   - Proves retraction on shared values (`project_embed_boundary`), bidirectional round-trip
     invariance on shared values and opaque handles, strict disjointness of sealed handles from
     shared values, and explicit fail-closed rejection of unevaluated syntax
     (`project_rejects_unevaluated`) on a concrete host/guest instance carrying real
     `FullLambdaTerm 0` syntax and host object-data quotation (`opaque_quote_never_collides_with_shared_symbol`).
   - Negative Control: any boundary erasure collapsing bare symbols and sealed quotes is
     non-injective and violates sealing (`unsound_boundary_erasure_collapses_quote_and_symbol`).
3. **Disjoint-Subgraph & Space-Theory Revision Non-Interference (Section 3)**:
   - Defines symbol-occurrence analysis (`termContainsOp`, `InSubgraph`, `HeadDisjoint`,
     `BothHeadsDisjoint`), genuine symmetric, reflexive, transitive, binder-congruence-closed
     equational equivalence (`MilHOEq` / `MilHOEqArgs`), and rewriting modulo `=e`
     (`MilHOStepModEq`) for modular space theories (`SpaceTheory`) over arbitrary
     `Mettapedia.OSLF.Binding.Signature`s.
   - Proves universal capture-avoiding subgraph closure under `rename`, `bind`, and `inst`,
     disjoint equational rigidity (`milHOEq_inSubgraph_disjoint`), and universal 1-step and
     multi-step non-interference both for directed rewriting (`disjointRevision_preserves_steps`,
     `disjointRevision_preserves_multistep`) and for true rewriting modulo `=e`
     (`disjointSpaceTheoryRevision_preserves_steps_modEq`,
     `disjointSpaceTheoryRevision_preserves_multistep_modEq`).
   - Instantiates end-to-end on `FullLambda` inside a two-subgraph higher-order signature
     (`fullLambda_disjoint_revision_invariant`), paired with TWO negative controls:
     1. a directed rewrite rule whose head lies inside the reachable subgraph (`firstOrderOkToErrRule`,
        head `ok`) breaks step invariance (`interfering_revision_inside_reach_breaks_invariance`);
     2. a symmetric `=e` equation whose `lhs` is outside `Reach` (`extTag(x)`) but whose `rhs`
        lies inside `Reach` (`ok`) fires `ok ⟶_modEq extPong` under rewriting modulo `=e`
        (`interfering_eq_rhs_inside_reach_breaks_modEq`), demonstrating why bilateral
        `BothHeadsDisjoint` is mathematically necessary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.MeTTaILBoundaryRefinement

open Mettapedia.Languages.ProcessCalculi.VisibleSolutions
open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.LanguageDef.MeTTaILCore
open Mettapedia.GSLT.LanguageDef.MeTTaILLambdaSoundness

/-! ## Section 1: Private Fast-Lane Refinement via `VisibleSolutions` & Envelope Separation -/

section PrivateFastLane

universe u v w

/-- Dependent value family indexed by visible variables (`Sum.inl`) and private fast-lane
variables (`Sum.inr`). -/
def SplitField {Vis : Type u} {Priv : Type v}
    (Vvis : Vis → Type w) (Vpriv : Priv → Type w) : Vis ⊕ Priv → Type w
  | .inl i => Vvis i
  | .inr j => Vpriv j

/-- A full dependent assignment over `(Vis ⊕ Priv)`. -/
abbrev SplitAssign {Vis : Type u} {Priv : Type v}
    (Vvis : Vis → Type w) (Vpriv : Priv → Type w) : Type (max u v w) :=
  ∀ k : Vis ⊕ Priv, SplitField Vvis Vpriv k

/-- Visibility predicate selecting the public (`Sum.inl`) slots and hiding private (`Sum.inr`)
fast-lane slots. -/
def isVisible {Vis : Type u} {Priv : Type v} : Vis ⊕ Priv → Prop
  | .inl _ => True
  | .inr _ => False

/-- Agreement relation on all visible slots of a `SplitAssign`. -/
def agreeVis {Vis : Type u} {Priv : Type v}
    {Vvis : Vis → Type w} {Vpriv : Priv → Type w}
    (x y : SplitAssign Vvis Vpriv) : Prop :=
  ∀ k : Vis ⊕ Priv, isVisible k → x k = y k

/-- `agreeVis` is an equivalence relation directly via `VisibleSolutions.agreement`. -/
theorem agreeVis_equiv {Vis : Type u} {Priv : Type v}
    {Vvis : Vis → Type w} {Vpriv : Priv → Type w} :
    Equivalence (agreeVis (Vvis := Vvis) (Vpriv := Vpriv)) :=
  Mettapedia.Languages.ProcessCalculi.VisibleSolutions.agreement isVisible

/-- Project a split assignment to its visible component. -/
def visPart {Vis : Type u} {Priv : Type v}
    {Vvis : Vis → Type w} {Vpriv : Priv → Type w}
    (x : SplitAssign Vvis Vpriv) : ∀ i : Vis, Vvis i :=
  fun i => x (.inl i)

/-- Deterministically populate private fast-lane bindings from the visible component of `x`. -/
def extendPriv {Vis : Type u} {Priv : Type v}
    {Vvis : Vis → Type w} {Vpriv : Priv → Type w}
    (priv : (∀ i : Vis, Vvis i) → (∀ j : Priv, Vpriv j))
    (x : SplitAssign Vvis Vpriv) : SplitAssign Vvis Vpriv
  | .inl i => x (.inl i)
  | .inr j => priv (visPart x) j

/-- Private fast-lane refinement: retains every old assignment whose private slots match the
deterministic fast-lane function `priv` of its visible slots. -/
def fastLaneRefine {Vis : Type u} {Priv : Type v}
    {Vvis : Vis → Type w} {Vpriv : Priv → Type w}
    (old : SplitAssign Vvis Vpriv → Prop)
    (priv : (∀ i : Vis, Vvis i) → (∀ j : Priv, Vpriv j)) :
    SplitAssign Vvis Vpriv → Prop :=
  fun y => old y ∧ ∀ j : Priv, y (.inr j) = priv (visPart y) j

theorem extendPriv_agreeVis {Vis : Type u} {Priv : Type v}
    {Vvis : Vis → Type w} {Vpriv : Priv → Type w}
    (priv : (∀ i : Vis, Vvis i) → (∀ j : Priv, Vpriv j))
    (x : SplitAssign Vvis Vpriv) :
    agreeVis (extendPriv priv x) x := by
  intro k hk
  cases k with
  | inl i => rfl
  | inr j => exact False.elim hk

/-- Deterministic private fast-lane extension preserves every visible-only solution set. -/
theorem privateFastLane_preserves {Vis : Type u} {Priv : Type v}
    {Vvis : Vis → Type w} {Vpriv : Priv → Type w}
    {old : SplitAssign Vvis Vpriv → Prop}
    (hOldVis : ReadsOnly agreeVis old)
    (priv : (∀ i : Vis, Vvis i) → (∀ j : Priv, Vpriv j)) :
    Preserves agreeVis old (fastLaneRefine old priv) := by
  intro x hx
  refine ⟨extendPriv priv x, ⟨?_, fun _ => rfl⟩, extendPriv_agreeVis priv x⟩
  exact (hOldVis (extendPriv priv x) x (extendPriv_agreeVis priv x)).mpr hx

/-- **Private Fast-Lane Refinement Theorem (`privateFastLane_preserves_iff_reflects`)**:
Directly via `VisibleSolutions.preserves_iff_reflects` and `VisibleSolutions.possible_iff`,
adding deterministic private fast-lane bindings `priv` over hidden slots preserves and reflects
BOTH universal and existential visible observations (`ReadsOnly agreeVis p`). -/
theorem privateFastLane_preserves_iff_reflects {Vis : Type u} {Priv : Type v}
    {Vvis : Vis → Type w} {Vpriv : Priv → Type w}
    {old : SplitAssign Vvis Vpriv → Prop}
    (hOldVis : ReadsOnly agreeVis old)
    (priv : (∀ i : Vis, Vvis i) → (∀ j : Priv, Vpriv j)) :
    Preserves agreeVis old (fastLaneRefine old priv) ∧
    (∀ p : SplitAssign Vvis Vpriv → Prop, ReadsOnly agreeVis p →
      ((∀ y, fastLaneRefine old priv y → p y) ↔ (∀ x, old x → p x))) ∧
    (∀ p : SplitAssign Vvis Vpriv → Prop, ReadsOnly agreeVis p →
      ((∃ y, fastLaneRefine old priv y ∧ p y) ↔ (∃ x, old x ∧ p x))) := by
  have hKeep := privateFastLane_preserves hOldVis priv
  have hRestrict : ∀ y, fastLaneRefine old priv y → old y := fun _ hy => hy.1
  refine ⟨hKeep, ?_, ?_⟩
  · intro p hp
    constructor
    · exact (Mettapedia.Languages.ProcessCalculi.VisibleSolutions.preserves_iff_reflects
        agreeVis_equiv).mp hKeep p hp
    · exact fun hAll y hy => hAll y (hRestrict y hy)
  · intro p hp
    exact Mettapedia.Languages.ProcessCalculi.VisibleSolutions.possible_iff hKeep hRestrict hp

/-- Visible solution preservation composes transitively across sequential refinements. -/
theorem preserves_trans {M : Type u} {agree : M → M → Prop}
    (eqv : Equivalence agree) {s₁ s₂ s₃ : M → Prop}
    (h₁₂ : Preserves agree s₁ s₂) (h₂₃ : Preserves agree s₂ s₃) :
    Preserves agree s₁ s₃ := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := h₁₂ x hx
  obtain ⟨z, hz, hzy⟩ := h₂₃ y hy
  exact ⟨z, hz, eqv.trans hzy hyx⟩

/-! ### Negative Control 1: Joint-Visibility Correlation (`tell` vs `let`) -/

/-- Agreement on a subset `S : Fin 2 → Prop` of two Boolean variables `{0, 1}`. -/
def agreePair (S : Fin 2 → Prop) (a b : Fin 2 → Bool) : Prop :=
  ∀ i : Fin 2, S i → a i = b i

/-- **Negative Control 1 (`joint_correlation_breaks_visible_preserves`)**:
On two Boolean variables `(x₀, x₁)`, imposing the correlation constraint `x₀ = x₁`
(`new a := a 0 = a 1` restricting unconstrained `old a := True`):
- preserves EVERY observation depending only on `x₀` (`agreePair (· = 0)`),
- preserves EVERY observation depending only on `x₁` (`agreePair (· = 1)`),
- yet FAILS `Preserves` on `{x₀, x₁}` jointly (`agreePair (fun _ => True)`), and via
  `VisibleSolutions.preserves_iff_reflects` fails to reflect the jointly visible property
  `p a := a 0 = a 1` (refuted by `(false, true)`). -/
theorem joint_correlation_breaks_visible_preserves :
    let old : (Fin 2 → Bool) → Prop := fun _ => True
    let new : (Fin 2 → Bool) → Prop := fun a => a 0 = a 1
    let jointlyVisible : Fin 2 → Prop := fun _ => True
    Preserves (agreePair (· = 0)) old new ∧
    Preserves (agreePair (· = 1)) old new ∧
    ¬ Preserves (agreePair jointlyVisible) old new ∧
    (∃ p : (Fin 2 → Bool) → Prop,
      ReadsOnly (agreePair jointlyVisible) p ∧
      (∀ y, new y → p y) ∧
      ∃ x, old x ∧ ¬ p x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a _
    refine ⟨fun _ => a 0, rfl, fun i hi => ?_⟩
    subst hi; rfl
  · intro a _
    refine ⟨fun _ => a 1, rfl, fun i hi => ?_⟩
    subst hi; rfl
  · intro hPres
    let bad : Fin 2 → Bool := fun i => if i = 0 then false else true
    obtain ⟨y, hyEq, hAgree⟩ := hPres bad trivial
    have h0 : y 0 = false := hAgree 0 trivial
    have h1 : y 1 = true := hAgree 1 trivial
    rw [h0, h1] at hyEq
    cases hyEq
  · refine ⟨fun a => a 0 = a 1, ?_, fun _ hy => hy,
      ⟨fun i => if i = 0 then false else true, trivial, by decide⟩⟩
    intro a b hEq
    dsimp only
    rw [hEq 0 trivial, hEq 1 trivial]

/-! ### Negative Control 2: Answer-Set Equivalence Underdetermines the 4-Way Boundary Envelope -/

/-- MeTTa-IL's 4-way observable boundary envelope separating finite complete answer streams,
partial/pending answer streams, fail-closed admission refusals, and runtime faults. -/
inductive BoundaryEnvelope (α Reason Detail : Type) where
  | complete (answers : List α)
  | pending (partialAnswers : List α)
  | unadmitted (reason : Reason)
  | fault (detail : Detail)
  deriving DecidableEq, Repr

/-- Membership in the underlying answer set of a `BoundaryEnvelope` (forgetting multiplicity,
order, completion status, and refusal/fault causes). -/
def BoundaryEnvelope.inAnswerSet {α Reason Detail : Type}
    (e : BoundaryEnvelope α Reason Detail) (a : α) : Prop :=
  match e with
  | .complete xs => a ∈ xs
  | .pending xs => a ∈ xs
  | .unadmitted _ => False
  | .fault _ => False

/-- Two boundary envelopes have the same underlying answer set. -/
def BoundaryEnvelope.sameAnswerSet {α Reason Detail : Type}
    (e₁ e₂ : BoundaryEnvelope α Reason Detail) : Prop :=
  ∀ a : α, e₁.inAnswerSet a ↔ e₂.inAnswerSet a

/-- **Negative Control 2 (`set_equivalence_underdetermines_envelope`)**:
Answer-set equivalence (`sameAnswerSet`) is strictly coarser than MeTTa-IL's observable
boundary envelope:
1. Multiplicity: `complete [true, true]` and `complete [true]` have identical answer sets yet
   differ (`length 2 ≠ 1`).
2. Order: `complete [false, true]` and `complete [true, false]` have identical answer sets AND
   identical multisets (`List.Perm`), yet differ as ordered streams.
3. Termination: `pending [true]` and `complete [true]` have identical answer payloads and
   identical answer sets, yet differ in termination status.
4. Empty vs Refusal vs Fault: `complete []`, `unadmitted r`, and `fault d` all have empty
   answer sets yet are pairwise distinct. -/
theorem set_equivalence_underdetermines_envelope :
    let eDup : BoundaryEnvelope Bool RejectionReason String := .complete [true, true]
    let eSing : BoundaryEnvelope Bool RejectionReason String := .complete [true]
    let eOrd1 : BoundaryEnvelope Bool RejectionReason String := .complete [false, true]
    let eOrd2 : BoundaryEnvelope Bool RejectionReason String := .complete [true, false]
    let ePend : BoundaryEnvelope Bool RejectionReason String := .pending [true]
    let eEmpty : BoundaryEnvelope Bool RejectionReason String := .complete []
    let eRefuse : BoundaryEnvelope Bool RejectionReason String :=
      .unadmitted .unsealedNegationRequiresSealing
    let eFault : BoundaryEnvelope Bool RejectionReason String := .fault "runtime fault"
    (eDup.sameAnswerSet eSing ∧ eDup ≠ eSing) ∧
    (eOrd1.sameAnswerSet eOrd2 ∧ ([false, true] : List Bool).Perm [true, false] ∧ eOrd1 ≠ eOrd2) ∧
    (ePend.sameAnswerSet eSing ∧ ePend ≠ eSing) ∧
    (eEmpty.sameAnswerSet eRefuse ∧ eEmpty.sameAnswerSet eFault ∧
      eEmpty ≠ eRefuse ∧ eEmpty ≠ eFault ∧ eRefuse ≠ eFault) := by
  refine ⟨⟨?_, by decide⟩, ⟨?_, List.Perm.swap true false [], by decide⟩,
    ⟨?_, by decide⟩, ⟨?_, ?_, by decide, by decide, by decide⟩⟩
  · intro a; simp [BoundaryEnvelope.inAnswerSet]
  · intro a; simp [BoundaryEnvelope.inAnswerSet, or_comm]
  · intro a; simp [BoundaryEnvelope.inAnswerSet]
  · intro a; simp [BoundaryEnvelope.inAnswerSet]
  · intro a; simp [BoundaryEnvelope.inAnswerSet]

/-- Gate execution of a `MeTTaILItem` through `diagnoseMeTTaIL`: refused items emit
`.unadmitted r` and NEVER collapse into `.complete []`. -/
def runAdmittedEnvelope {α : Type} (item : MeTTaILItem) (exec : MAMRegion → List α) :
    BoundaryEnvelope α RejectionReason String :=
  match diagnoseMeTTaIL item with
  | .error r => .unadmitted r
  | .ok reg => .complete (exec reg)

theorem runAdmittedEnvelope_refused_distinct_from_empty {α : Type} (item : MeTTaILItem)
    (r : RejectionReason) (hErr : diagnoseMeTTaIL item = .error r)
    (exec : MAMRegion → List α) :
    runAdmittedEnvelope item exec = .unadmitted r ∧
    runAdmittedEnvelope item exec ≠ .complete [] := by
  simp [runAdmittedEnvelope, hErr]

end PrivateFastLane

/-! ## Section 2: Multi-Language `lang:` Boundary Embedding–Projection & Sealing -/

section HostGuestBoundarySection

/-- Shared cross-language observable value algebra ($\mathcal{B}$): evaluated, closed,
first-order values that cross a `lang:` boundary losslessly. -/
inductive BoundaryVal where
  | unit
  | bool (b : Bool)
  | nat (n : ℕ)
  | sym (name : String)
  | pair (fst snd : BoundaryVal)
  deriving DecidableEq, Repr

/-- Sealed opaque handles crossing a `lang:` boundary without evaluation or unwrapping:
quotation handles (`mil:quote`), live query cursors, and sealed space/store tokens. -/
inductive OpaqueHandle where
  | opaqueQuote (payload : String) (depth : ℕ)
  | opaqueCursor (cursorId : ℕ)
  | opaqueStore (storeId : ℕ)
  deriving DecidableEq, Repr

/-- A multi-language `lang:` boundary ($\mathcal{H} \leftarrow \mathcal{B} \rightarrow \mathcal{G}$)
linking a `Host` value universe and a `Guest` value universe over shared `BoundaryVal` and
sealed `OpaqueHandle`s. -/
structure HostGuestBoundary (Host Guest : Type) where
  embedHost    : BoundaryVal → Host
  projectHost  : Host → Option BoundaryVal
  embedGuest   : BoundaryVal → Guest
  projectGuest : Guest → Option BoundaryVal
  sealHost     : OpaqueHandle → Host
  unsealHost   : Host → Option OpaqueHandle
  sealGuest    : OpaqueHandle → Guest
  unsealGuest  : Guest → Option OpaqueHandle

/-- Fail-closed transport from `Host` to `Guest`: shared values project and re-embed,
sealed opaque handles transfer opaquely, and private/unevaluated values are rejected (`none`). -/
def HostGuestBoundary.hostToGuest? {Host Guest : Type} (B : HostGuestBoundary Host Guest)
    (h : Host) : Option Guest :=
  match B.projectHost h with
  | some v => some (B.embedGuest v)
  | none => (B.unsealHost h).map B.sealGuest

/-- Fail-closed transport from `Guest` to `Host`. -/
def HostGuestBoundary.guestToHost? {Host Guest : Type} (B : HostGuestBoundary Host Guest)
    (g : Guest) : Option Host :=
  match B.projectGuest g with
  | some v => some (B.embedHost v)
  | none => (B.unsealGuest g).map B.sealHost

/-- Algebraic laws of a sound `lang:` boundary: shared-value retraction, opaque-handle
retraction, and strict separation (sealed handles never project as shared values, and shared
values never unseal as opaque handles). -/
structure WellFormedBoundary {Host Guest : Type} (B : HostGuestBoundary Host Guest) : Prop where
  projectHost_embedHost   : ∀ v, B.projectHost (B.embedHost v) = some v
  projectGuest_embedGuest : ∀ v, B.projectGuest (B.embedGuest v) = some v
  unsealHost_sealHost     : ∀ o, B.unsealHost (B.sealHost o) = some o
  unsealGuest_sealGuest   : ∀ o, B.unsealGuest (B.sealGuest o) = some o
  projectHost_sealHost    : ∀ o, B.projectHost (B.sealHost o) = none
  projectGuest_sealGuest  : ∀ o, B.projectGuest (B.sealGuest o) = none
  unsealHost_embedHost    : ∀ v, B.unsealHost (B.embedHost v) = none
  unsealGuest_embedGuest  : ∀ v, B.unsealGuest (B.embedGuest v) = none

/-- **Boundary Retraction & Injectivity (`project_embed_boundary`)**:
Every well-formed `lang:` boundary retracts shared `BoundaryVal`s on both host and guest sides,
making both `embedHost` and `embedGuest` injective. -/
theorem project_embed_boundary {Host Guest : Type} {B : HostGuestBoundary Host Guest}
    (wf : WellFormedBoundary B) :
    (∀ v, B.projectHost (B.embedHost v) = some v) ∧
    (∀ v, B.projectGuest (B.embedGuest v) = some v) ∧
    Function.Injective B.embedHost ∧
    Function.Injective B.embedGuest := by
  refine ⟨wf.projectHost_embedHost, wf.projectGuest_embedGuest, ?_, ?_⟩
  · intro v₁ v₂ hEq
    have h := congrArg B.projectHost hEq
    rw [wf.projectHost_embedHost, wf.projectHost_embedHost] at h
    exact Option.some.inj h
  · intro v₁ v₂ hEq
    have h := congrArg B.projectGuest hEq
    rw [wf.projectGuest_embedGuest, wf.projectGuest_embedGuest] at h
    exact Option.some.inj h

/-- Shared boundary values round-trip faithfully between host and guest. -/
theorem roundtrip_shared_host_guest {Host Guest : Type} {B : HostGuestBoundary Host Guest}
    (wf : WellFormedBoundary B) (v : BoundaryVal) :
    B.hostToGuest? (B.embedHost v) = some (B.embedGuest v) ∧
    B.guestToHost? (B.embedGuest v) = some (B.embedHost v) := by
  simp [HostGuestBoundary.hostToGuest?, HostGuestBoundary.guestToHost?,
    wf.projectHost_embedHost, wf.projectGuest_embedGuest]

/-- Sealed opaque handles round-trip opaquely without projection or evaluation. -/
theorem roundtrip_sealed_opaque {Host Guest : Type} {B : HostGuestBoundary Host Guest}
    (wf : WellFormedBoundary B) (o : OpaqueHandle) :
    B.hostToGuest? (B.sealHost o) = some (B.sealGuest o) ∧
    B.guestToHost? (B.sealGuest o) = some (B.sealHost o) := by
  simp [HostGuestBoundary.hostToGuest?, HostGuestBoundary.guestToHost?,
    wf.projectHost_sealHost, wf.projectGuest_sealGuest,
    wf.unsealHost_sealHost, wf.unsealGuest_sealGuest]

/-- Sealed opaque handles NEVER collide with shared boundary values on either side. -/
theorem sealed_disjoint_from_shared {Host Guest : Type} {B : HostGuestBoundary Host Guest}
    (wf : WellFormedBoundary B) (o : OpaqueHandle) (v : BoundaryVal) :
    B.sealHost o ≠ B.embedHost v ∧
    B.sealGuest o ≠ B.embedGuest v := by
  constructor
  · intro hEq
    have h := congrArg B.projectHost hEq
    rw [wf.projectHost_sealHost, wf.projectHost_embedHost] at h
    cases h
  · intro hEq
    have h := congrArg B.projectGuest hEq
    rw [wf.projectGuest_sealGuest, wf.projectGuest_embedGuest] at h
    cases h

/-! ### Concrete Host–Guest Instance (`HostVal` ↔ `BoundaryVal` ↔ `GuestVal`) -/

/-- Host value universe carrying shared boundary values, sealed `mil:quote`/cursor/store
handles, host object-data quotations (`hostQuoteData`, modeling HE `(@ $x)` as host data),
and unevaluated host polarity terms from `MeTTaILCore`. -/
inductive HostVal where
  | shared (v : BoundaryVal)
  | sealed (o : OpaqueHandle)
  | hostQuoteData (inner : BoundaryVal)
  | unevaluatedPolarity (t : PolarityTerm)
  deriving DecidableEq, Repr

/-- Guest value universe carrying shared boundary values, sealed opaque handles, and
unevaluated closed `FullLambdaTerm 0` syntax from `MeTTaILLambdaSoundness`. -/
inductive GuestVal where
  | shared (v : BoundaryVal)
  | sealed (o : OpaqueHandle)
  | unevaluatedLambda (t : FullLambdaTerm 0)
  deriving DecidableEq, Repr

/-- Concrete multi-language `lang:` boundary between `HostVal` and `GuestVal`. -/
def lambdaHostGuestBoundary : HostGuestBoundary HostVal GuestVal where
  embedHost := .shared
  projectHost
    | .shared v => some v
    | _ => none
  embedGuest := .shared
  projectGuest
    | .shared v => some v
    | _ => none
  sealHost := .sealed
  unsealHost
    | .sealed o => some o
    | _ => none
  sealGuest := .sealed
  unsealGuest
    | .sealed o => some o
    | _ => none

theorem lambdaHostGuestBoundary_wf : WellFormedBoundary lambdaHostGuestBoundary where
  projectHost_embedHost _ := rfl
  projectGuest_embedGuest _ := rfl
  unsealHost_sealHost _ := rfl
  unsealGuest_sealGuest _ := rfl
  projectHost_sealHost _ := rfl
  projectGuest_sealGuest _ := rfl
  unsealHost_embedHost _ := rfl
  unsealGuest_embedGuest _ := rfl

/-- **Rejection of Unevaluated Syntax (`project_rejects_unevaluated`)**:
Neither raw unevaluated `FullLambdaTerm 0` syntax on the guest side nor unevaluated
`PolarityTerm` / host-private object-data quotations on the host side project or leak across
the `lang:` boundary. -/
theorem project_rejects_unevaluated (t : FullLambdaTerm 0) (p : PolarityTerm) (v : BoundaryVal) :
    lambdaHostGuestBoundary.projectGuest (.unevaluatedLambda t) = none ∧
    lambdaHostGuestBoundary.guestToHost? (.unevaluatedLambda t) = none ∧
    lambdaHostGuestBoundary.projectHost (.unevaluatedPolarity p) = none ∧
    lambdaHostGuestBoundary.hostToGuest? (.unevaluatedPolarity p) = none ∧
    lambdaHostGuestBoundary.projectHost (.hostQuoteData v) = none ∧
    lambdaHostGuestBoundary.hostToGuest? (.hostQuoteData v) = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Three-Way Quotation Sealing Across the Boundary (`opaque_quote_never_collides_with_shared_symbol`)**:
For EVERY spelling `s : String` and quotation depth `d : ℕ`:
- a bare shared symbol `embedHost (.sym s)`,
- a host object-data quotation `hostQuoteData (.sym s)` (HE `(@ s)`), and
- a sealed opaque `mil:quote` handle `sealHost (.opaqueQuote s d)`
are pairwise distinct on the host side, and `sealGuest (.opaqueQuote s d) ≠ embedGuest (.sym s)`
on the guest side; moreover, the opaque quote round-trips across `hostToGuest?`/`guestToHost?`
WITHOUT collapsing into `embedGuest (.sym s)`. -/
theorem opaque_quote_never_collides_with_shared_symbol (s : String) (d : ℕ) :
    let hSym := lambdaHostGuestBoundary.embedHost (.sym s)
    let hData := HostVal.hostQuoteData (.sym s)
    let hSeal := lambdaHostGuestBoundary.sealHost (.opaqueQuote s d)
    let gSym := lambdaHostGuestBoundary.embedGuest (.sym s)
    let gSeal := lambdaHostGuestBoundary.sealGuest (.opaqueQuote s d)
    hSym ≠ hData ∧ hSym ≠ hSeal ∧ hData ≠ hSeal ∧
    gSym ≠ gSeal ∧
    lambdaHostGuestBoundary.hostToGuest? hSeal = some gSeal ∧
    lambdaHostGuestBoundary.hostToGuest? hSeal ≠ some gSym := by
  refine ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
    (fun h => by cases h), rfl, ?_⟩
  intro hEq
  cases hEq

/-- **Negative Control (`unsound_boundary_erasure_collapses_quote_and_symbol`)**:
Any boundary map `f : HostVal → Option BoundaryVal` that erases quotation by mapping BOTH
`embedHost (.sym s)` and `sealHost (.opaqueQuote s 1)` to `some (.sym s)` violates
`WellFormedBoundary` (`projectHost_sealHost`) and collapses two distinct host values. -/
theorem unsound_boundary_erasure_collapses_quote_and_symbol (s : String)
    (f : HostVal → Option BoundaryVal)
    (hSym : f (lambdaHostGuestBoundary.embedHost (.sym s)) = some (.sym s))
    (hQuote : f (lambdaHostGuestBoundary.sealHost (.opaqueQuote s 1)) = some (.sym s)) :
    (∃ h₁ h₂ : HostVal, h₁ ≠ h₂ ∧ f h₁ = f h₂) ∧
    ¬ WellFormedBoundary { lambdaHostGuestBoundary with projectHost := f } := by
  refine ⟨⟨lambdaHostGuestBoundary.embedHost (.sym s),
    lambdaHostGuestBoundary.sealHost (.opaqueQuote s 1), (fun h => by cases h),
    hSym.trans hQuote.symm⟩, ?_⟩
  intro wf
  have hNone := wf.projectHost_sealHost (.opaqueQuote s 1)
  change f (lambdaHostGuestBoundary.sealHost (.opaqueQuote s 1)) = none at hNone
  rw [hQuote] at hNone
  cases hNone

end HostGuestBoundarySection

/-! ## Section 3: Disjoint-Subgraph & Space-Theory Revision Non-Interference -/

section DisjointSubgraphRevision

/-- A symbol (sort-indexed object operator) of an arbitrary binding signature `S`. -/
abbrev Sym (S : Signature) : Type := Σ s : S.Srt, S.Op s

mutual
/-- `termContainsOp t sym` holds iff object operator `sym` occurs anywhere in `t`. -/
def termContainsOp {S : Signature} :
    {Γ : Ctx S} → {s : S.Srt} → MilHOTerm S Γ s → Sym S → Prop
  | _, _, .var _, _ => False
  | _, s, .op f args, sym => (⟨s, f⟩ : Sym S) = sym ∨ argsContainsOp args sym

/-- Argument-list companion to `termContainsOp`. -/
def argsContainsOp {S : Signature} :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args S as Γ → Sym S → Prop
  | [], _, .nil, _ => False
  | _ :: _, _, .cons head tail, sym => termContainsOp head sym ∨ argsContainsOp tail sym
end

/-- A term `t` lies inside symbol subgraph `Reach : Sym S → Prop` iff every object operator
occurring in `t` belongs to `Reach`. -/
def InSubgraph {S : Signature} (Reach : Sym S → Prop) {Γ : Ctx S} {s : S.Srt}
    (t : MilHOTerm S Γ s) : Prop :=
  ∀ sym : Sym S, termContainsOp t sym → Reach sym

/-- Extract the top-level object-constructor head symbol of a `MilHOPat`, if any. -/
def patHeadOp {S : Signature} {M : List (MetaArity S)} {bs : Ctx S} {s : S.Srt} :
    MilHOPat S M bs s → Option (Sym S)
  | .op (.inl f) _ => some ⟨s, f⟩
  | _ => none

/-- A rewrite rule `r` has its LHS head symbol strictly outside `Reach`. -/
def HeadDisjoint {S : Signature} (Reach : Sym S → Prop) (r : MilHORewrite S) : Prop :=
  ∃ sym : Sym S, patHeadOp r.lhs = some sym ∧ ¬ Reach sym

/-- A rule `r` is premise-closed on `Reach`: whenever its instantiated LHS lies in `Reach`,
every premise's instantiated LHS also lies in `Reach`. -/
def PremiseClosedOn {S : Signature} (Reach : Sym S → Prop) (r : MilHORewrite S) : Prop :=
  ∀ {Γ : Ctx S} (σ : ContextualAssignment S r.metas Γ),
    InSubgraph Reach (instMeta σ [] r.lhs) →
    ∀ p ∈ r.premises, InSubgraph Reach (instMeta σ p.binders p.lhs)

/-- A rule set `rules` preserves `InSubgraph Reach` across single steps. -/
def StepPreservesSubgraph {S : Signature} (Reach : Sym S → Prop)
    (rules : List (MilHORewrite S)) : Prop :=
  ∀ {Γ : Ctx S} {s : S.Srt} {t t' : MilHOTerm S Γ s},
    InSubgraph Reach t → MilHORewriteStep rules t t' → InSubgraph Reach t'

/-! ### Universal Capture-Avoiding Subgraph Closure under `rename`, `bind`, and `inst` -/

mutual
theorem termContainsOp_rename {S : Signature} :
    ∀ {Γ Δ : Ctx S} {s : S.Srt} (ρ : Ren S Γ Δ) (t : MilHOTerm S Γ s) (sym : Sym S),
      termContainsOp (rename ρ t) sym ↔ termContainsOp t sym
  | _, _, _, _, .var _, _ => Iff.rfl
  | _, _, _, ρ, .op f args, sym => by
      simp only [rename, termContainsOp]
      exact or_congr_right (argsContainsOp_rename ρ args sym)

theorem argsContainsOp_rename {S : Signature} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (ρ : Ren S Γ Δ)
      (args : Args S as Γ) (sym : Sym S),
      argsContainsOp (renameArgs ρ args) sym ↔ argsContainsOp args sym
  | [], _, _, _, .nil, _ => Iff.rfl
  | (bs, _) :: _, _, _, ρ, .cons head tail, sym => by
      simp only [renameArgs, argsContainsOp]
      exact or_congr (termContainsOp_rename (liftRen ρ bs) head sym)
        (argsContainsOp_rename ρ tail sym)
end

private theorem termContainsOp_liftSub {S : Signature} {Γ Δ : Ctx S} (σ : Sub S Γ Δ) :
    ∀ (bs : Ctx S) {s : S.Srt} (v : Var (bs ++ Γ) s) (sym : Sym S),
      termContainsOp (liftSub σ bs s v) sym →
      ∃ (r : S.Srt) (w : Var Γ r), termContainsOp (σ r w) sym
  | [], _, v, _, h => ⟨_, v, h⟩
  | _ :: _, _, .zero, _, h => False.elim h
  | _ :: bs, s, .succ w, sym, h => by
      simp only [liftSub, weaken] at h
      have h' := (termContainsOp_rename _ _ sym).mp h
      exact termContainsOp_liftSub σ bs w sym h'

mutual
theorem termContainsOp_bind {S : Signature} :
    ∀ {Γ Δ : Ctx S} {s : S.Srt} (σ : Sub S Γ Δ) (t : MilHOTerm S Γ s) (sym : Sym S),
      termContainsOp (bind σ t) sym →
      termContainsOp t sym ∨ ∃ (r : S.Srt) (v : Var Γ r), termContainsOp (σ r v) sym
  | _, _, _, σ, .var v, _, h => Or.inr ⟨_, v, h⟩
  | _, _, _, σ, .op f args, sym, h => by
      simp only [OSLF.Binding.bind, termContainsOp] at h ⊢
      rcases h with hEq | hArgs
      · exact Or.inl (Or.inl hEq)
      · rcases argsContainsOp_bind σ args sym hArgs with hA | hSub
        · exact Or.inl (Or.inr hA)
        · exact Or.inr hSub

theorem argsContainsOp_bind {S : Signature} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (σ : Sub S Γ Δ)
      (args : Args S as Γ) (sym : Sym S),
      argsContainsOp (bindArgs σ args) sym →
      argsContainsOp args sym ∨ ∃ (r : S.Srt) (v : Var Γ r), termContainsOp (σ r v) sym
  | [], _, _, _, .nil, _, h => False.elim h
  | (bs, _) :: _, _, _, σ, .cons head tail, sym, h => by
      simp only [bindArgs, argsContainsOp] at h ⊢
      rcases h with hHead | hTail
      · rcases termContainsOp_bind (liftSub σ bs) head sym hHead with hH | ⟨r, v, hv⟩
        · exact Or.inl (Or.inl hH)
        · exact Or.inr (termContainsOp_liftSub σ bs v sym hv)
      · rcases argsContainsOp_bind σ tail sym hTail with hT | hSub
        · exact Or.inl (Or.inr hT)
        · exact Or.inr hSub
end

/-- `InSubgraph Reach` is closed under arbitrary capture-avoiding ambient substitution `bind`. -/
theorem inSubgraph_bind {S : Signature} {Reach : Sym S → Prop} {Γ Δ : Ctx S} {s : S.Srt}
    {σ : Sub S Γ Δ} {t : MilHOTerm S Γ s}
    (ht : InSubgraph Reach t) (hσ : ∀ r v, InSubgraph Reach (σ r v)) :
    InSubgraph Reach (bind σ t) := by
  intro sym hIn
  rcases termContainsOp_bind σ t sym hIn with hT | ⟨r, v, hV⟩
  · exact ht sym hT
  · exact hσ r v sym hV

/-- `InSubgraph Reach` is closed under capture-avoiding β-instantiation `inst`. -/
theorem inSubgraph_inst {S : Signature} {Reach : Sym S → Prop} {Γ : Ctx S} {a b : S.Srt}
    {body : MilHOTerm S (a :: Γ) b} {arg : MilHOTerm S Γ a}
    (hBody : InSubgraph Reach body) (hArg : InSubgraph Reach arg) :
    InSubgraph Reach (inst body arg) := by
  refine inSubgraph_bind hBody (fun r v => ?_)
  cases v with
  | zero => exact hArg
  | succ w => intro _ h; exact False.elim h

/-! ### Universal Disjoint-Revision Non-Interference Theorems -/

/-- Any top-level object head symbol of a pattern occurs in every instantiation of that pattern. -/
theorem patHeadOp_mem_instMeta {S : Signature} {M : List (MetaArity S)} {Γ : Ctx S} {s : S.Srt}
    (σ : ContextualAssignment S M Γ) :
    ∀ (p : MilHOPat S M [] s) {sym : Sym S},
      patHeadOp p = some sym → termContainsOp (instMeta σ [] p) sym
  | .var _, _, h => by cases h
  | .op (.inr _) _, _, h => by cases h
  | .op (.inl f) _, _, h => by
      cases h
      exact Or.inl rfl

/-- No rule whose LHS head symbol lies outside `Reach` can match a term in `InSubgraph Reach`. -/
theorem headDisjoint_cannot_match_inSubgraph {S : Signature} {Reach : Sym S → Prop}
    {r : MilHORewrite S} (hDisj : HeadDisjoint Reach r)
    {Γ : Ctx S} (σ : ContextualAssignment S r.metas Γ)
    (hIn : InSubgraph Reach (instMeta σ [] r.lhs)) : False := by
  rcases hDisj with ⟨sym, hHead, hNotReach⟩
  exact hNotReach (hIn sym (patHeadOp_mem_instMeta σ r.lhs hHead))

/-- Monotonicity of `MilHORewriteStep` under rule-set inclusion. -/
theorem milHORewriteStep_mono {S : Signature} {rules₁ rules₂ : List (MilHORewrite S)}
    (hSub : ∀ r, r ∈ rules₁ → r ∈ rules₂)
    {Γ : Ctx S} {s : S.Srt} {t t' : MilHOTerm S Γ s}
    (h : MilHORewriteStep rules₁ t t') :
    MilHORewriteStep rules₂ t t' := by
  induction h with
  | apply hr σ _ ih =>
      exact MilHORewriteStep.apply (hSub _ hr) σ (fun p hp => ih p hp)

/-- **Universal 1-Step Disjoint-Revision Non-Interference (`disjointRevision_preserves_steps`)**:
For ANY binding signature `S`, ANY subgraph `Reach : Sym S → Prop`, ANY base rule list
`base` whose rules are premise-closed on `Reach`, and ANY extra rule list `extra` whose heads
are disjoint from `Reach`, adding `extra` leaves 1-step `MilHORewriteStep` on every term in
`InSubgraph Reach` 100% invariant. -/
theorem disjointRevision_preserves_steps {S : Signature} {Reach : Sym S → Prop}
    {base extra : List (MilHORewrite S)}
    (hBasePrem : ∀ r ∈ base, PremiseClosedOn Reach r)
    (hExtraDisj : ∀ e ∈ extra, HeadDisjoint Reach e)
    {Γ : Ctx S} {s : S.Srt} {t t' : MilHOTerm S Γ s}
    (hIn : InSubgraph Reach t) :
    MilHORewriteStep (base ++ extra) t t' ↔ MilHORewriteStep base t t' := by
  constructor
  · intro hStep
    induction hStep with
    | @apply Γ r hr σ _ ih =>
        rw [List.mem_append] at hr
        rcases hr with hrBase | hrExtra
        · refine MilHORewriteStep.apply hrBase σ (fun p hp => ?_)
          exact ih p hp (hBasePrem r hrBase σ hIn p hp)
        · exact False.elim (headDisjoint_cannot_match_inSubgraph (hExtraDisj r hrExtra) σ hIn)
  · exact milHORewriteStep_mono (fun _ hr => List.mem_append_left extra hr)

/-- **Universal Multi-Step Disjoint-Revision Non-Interference (`disjointRevision_preserves_multistep`)**:
Under the same disjointness hypothesis plus subgraph step-preservation for `base`, arbitrary
multi-step reductions from any term in `InSubgraph Reach` are 100% invariant under `++ extra`. -/
theorem disjointRevision_preserves_multistep {S : Signature} {Reach : Sym S → Prop}
    {base extra : List (MilHORewrite S)}
    (hBasePrem : ∀ r ∈ base, PremiseClosedOn Reach r)
    (hBasePres : StepPreservesSubgraph Reach base)
    (hExtraDisj : ∀ e ∈ extra, HeadDisjoint Reach e)
    {Γ : Ctx S} {s : S.Srt} {t t' : MilHOTerm S Γ s}
    (hIn : InSubgraph Reach t) :
    Relation.ReflTransGen (MilHORewriteStep (base ++ extra)) t t' ↔
      Relation.ReflTransGen (MilHORewriteStep base) t t' := by
  constructor
  · intro hPath
    have hGen : ∀ {u u' : MilHOTerm S Γ s},
        Relation.ReflTransGen (MilHORewriteStep (base ++ extra)) u u' →
        InSubgraph Reach u →
        Relation.ReflTransGen (MilHORewriteStep base) u u' ∧ InSubgraph Reach u' := by
      intro u u' hp
      induction hp with
      | refl => intro hu; exact ⟨.refl, hu⟩
      | @tail b c _ hStep ih =>
          intro hu
          obtain ⟨hPathB, hInB⟩ := ih hu
          have hStepB := (disjointRevision_preserves_steps hBasePrem hExtraDisj hInB).mp hStep
          exact ⟨hPathB.tail hStepB, hBasePres hInB hStepB⟩
    exact (hGen hPath hIn).1
  · intro hPath
    induction hPath with
    | refl => exact .refl
    | tail _ hStep ih =>
        exact ih.tail (milHORewriteStep_mono (fun _ hr => List.mem_append_left extra hr) hStep)

/-- Argument-list companion to `InSubgraph`. -/
def ArgsInSubgraph {S : Signature} (Reach : Sym S → Prop)
    {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args S as Γ) : Prop :=
  ∀ sym : Sym S, argsContainsOp args sym → Reach sym

/-- A symmetric higher-order equational rule (`=e`) over binding signature `S`. -/
structure MilHOEqRule (S : Signature) where
  name : String
  metas : List (MetaArity S)
  sort : S.Srt
  lhs : MilHOPat S metas [] sort
  rhs : MilHOPat S metas [] sort

/-- Bilateral head disjointness for symmetric `=e` rules: BOTH `eq.lhs` AND `eq.rhs` have
top-level object constructor heads strictly outside `Reach`. Checking `lhs` alone is unsound
under symmetric rewriting modulo `=e`, as witnessed by
`interfering_eq_rhs_inside_reach_breaks_modEq`. -/
def BothHeadsDisjoint {S : Signature} (Reach : Sym S → Prop) (eq : MilHOEqRule S) : Prop :=
  (∃ s₁ : Sym S, patHeadOp eq.lhs = some s₁ ∧ ¬ Reach s₁) ∧
  (∃ s₂ : Sym S, patHeadOp eq.rhs = some s₂ ∧ ¬ Reach s₂)

/-- Bilateral subgraph preservation for an equational rule `eq` active inside `Reach`:
instantiating `eq.lhs` lies in `InSubgraph Reach` iff instantiating `eq.rhs` does. -/
def EqPreservesSubgraph {S : Signature} (Reach : Sym S → Prop) (eq : MilHOEqRule S) : Prop :=
  ∀ {Γ : Ctx S} (σ : ContextualAssignment S eq.metas Γ),
    InSubgraph Reach (instMeta σ [] eq.lhs) ↔ InSubgraph Reach (instMeta σ [] eq.rhs)

mutual
/-- Genuine reflexive, symmetric, transitive, binder-congruence-closed equational equivalence
`=e` generated by `eqs : List (MilHOEqRule S)` over arbitrary higher-order terms. -/
inductive MilHOEq {S : Signature} (eqs : List (MilHOEqRule S)) :
    {Γ : Ctx S} → {s : S.Srt} → MilHOTerm S Γ s → MilHOTerm S Γ s → Prop where
  | refl {Γ : Ctx S} {s : S.Srt} (t : MilHOTerm S Γ s) : MilHOEq eqs t t
  | symm {Γ : Ctx S} {s : S.Srt} {t u : MilHOTerm S Γ s} :
      MilHOEq eqs t u → MilHOEq eqs u t
  | trans {Γ : Ctx S} {s : S.Srt} {t u v : MilHOTerm S Γ s} :
      MilHOEq eqs t u → MilHOEq eqs u v → MilHOEq eqs t v
  | rule {Γ : Ctx S} {eq : MilHOEqRule S} (heq : eq ∈ eqs)
      (σ : ContextualAssignment S eq.metas Γ) :
      MilHOEq eqs (instMeta σ [] eq.lhs) (instMeta σ [] eq.rhs)
  | congr {Γ : Ctx S} {s : S.Srt} (f : S.Op s)
      {a₁ a₂ : Args S (S.arity f) Γ} :
      MilHOEqArgs eqs a₁ a₂ → MilHOEq eqs (.op f a₁) (.op f a₂)

/-- Argument-list congruence companion to `MilHOEq`, descending beneath each argument's
declared binders `childBs ++ Γ`. -/
inductive MilHOEqArgs {S : Signature} (eqs : List (MilHOEqRule S)) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args S as Γ → Args S as Γ → Prop where
  | nil {Γ : Ctx S} : MilHOEqArgs eqs (.nil (Γ := Γ)) .nil
  | cons {childBs : List S.Srt} {r : S.Srt} {tailAs : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {h₁ h₂ : MilHOTerm S (childBs ++ Γ) r} {t₁ t₂ : Args S tailAs Γ} :
      MilHOEq eqs h₁ h₂ → MilHOEqArgs eqs t₁ t₂ →
      MilHOEqArgs eqs (.cons h₁ t₁) (.cons h₂ t₂)
end

/-- A modular space theory pairing directed operational rewrite rules with genuine symmetric
`=e` equational rules (modeling `SpaceTheoryToken` / `MixedSubgraphs`). -/
structure SpaceTheory (S : Signature) where
  rules : List (MilHORewrite S)
  eqAliases : List (MilHOEqRule S)

/-- Genuine rewriting modulo `=e`: `t ⟶_modEq t'` iff `t =e u ⟶ u' =e t'` for some `u, u'`. -/
def MilHOStepModEq {S : Signature} (T : SpaceTheory S)
    {Γ : Ctx S} {s : S.Srt} (t t' : MilHOTerm S Γ s) : Prop :=
  ∃ u u' : MilHOTerm S Γ s,
    MilHOEq T.eqAliases t u ∧ MilHORewriteStep T.rules u u' ∧ MilHOEq T.eqAliases u' t'

mutual
/-- **Disjoint Equational Rigidity (`milHOEq_inSubgraph_disjoint`)**:
If every equation in `eqs` has BOTH heads outside `Reach` (`BothHeadsDisjoint Reach`), then
any `=e`-proof touching a term in `InSubgraph Reach` on either side collapses to syntactic
equality `t = u`. -/
theorem milHOEq_inSubgraph_disjoint {S : Signature} {Reach : Sym S → Prop}
    {eqs : List (MilHOEqRule S)}
    (hDisj : ∀ eq ∈ eqs, BothHeadsDisjoint Reach eq) :
    ∀ {Γ : Ctx S} {s : S.Srt} {t u : MilHOTerm S Γ s},
      MilHOEq eqs t u → (InSubgraph Reach t ∨ InSubgraph Reach u) → t = u
  | _, _, _, _, .refl _, _ => rfl
  | _, _, _, _, .symm h, hOr => (milHOEq_inSubgraph_disjoint hDisj h hOr.symm).symm
  | _, _, _, _, .trans h₁₂ h₂₃, hOr => by
      rcases hOr with ht | hv
      · have h1 := milHOEq_inSubgraph_disjoint hDisj h₁₂ (Or.inl ht)
        have h2 := milHOEq_inSubgraph_disjoint hDisj h₂₃ (Or.inl (h1 ▸ ht))
        exact h1.trans h2
      · have h2 := milHOEq_inSubgraph_disjoint hDisj h₂₃ (Or.inr hv)
        have h1 := milHOEq_inSubgraph_disjoint hDisj h₁₂ (Or.inr (h2.symm ▸ hv))
        exact h1.trans h2
  | _, _, _, _, .rule heq σ, hOr => by
      rcases hOr with hL | hR
      · rcases (hDisj _ heq).1 with ⟨sym, hHead, hNot⟩
        exact False.elim (hNot (hL sym (patHeadOp_mem_instMeta σ _ hHead)))
      · rcases (hDisj _ heq).2 with ⟨sym, hHead, hNot⟩
        exact False.elim (hNot (hR sym (patHeadOp_mem_instMeta σ _ hHead)))
  | _, _, _, _, .congr f hArgs, hOr => by
      refine congrArg (Term.op f) (milHOEqArgs_inSubgraph_disjoint hDisj hArgs ?_)
      rcases hOr with h1 | h2
      · exact Or.inl (fun sym hs => h1 sym (Or.inr hs))
      · exact Or.inr (fun sym hs => h2 sym (Or.inr hs))

/-- Argument-list companion to `milHOEq_inSubgraph_disjoint`. -/
theorem milHOEqArgs_inSubgraph_disjoint {S : Signature} {Reach : Sym S → Prop}
    {eqs : List (MilHOEqRule S)}
    (hDisj : ∀ eq ∈ eqs, BothHeadsDisjoint Reach eq) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {a₁ a₂ : Args S as Γ},
      MilHOEqArgs eqs a₁ a₂ → (ArgsInSubgraph Reach a₁ ∨ ArgsInSubgraph Reach a₂) → a₁ = a₂
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons hH hT, hOr => by
      have hHead := milHOEq_inSubgraph_disjoint hDisj hH (by
        rcases hOr with h1 | h2
        · exact Or.inl (fun sym hs => h1 sym (Or.inl hs))
        · exact Or.inr (fun sym hs => h2 sym (Or.inl hs)))
      have hTail := milHOEqArgs_inSubgraph_disjoint hDisj hT (by
        rcases hOr with h1 | h2
        · exact Or.inl (fun sym hs => h1 sym (Or.inr hs))
        · exact Or.inr (fun sym hs => h2 sym (Or.inr hs)))
      exact congrArg₂ Args.cons hHead hTail
end

mutual
private theorem milHOEq_disjoint_revision_dir {S : Signature} {Reach : Sym S → Prop}
    {eqs₁ eqs₂ : List (MilHOEqRule S)}
    (hPres₁ : ∀ eq ∈ eqs₁, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq)
    (hImp : ∀ eq, ¬ BothHeadsDisjoint Reach eq → eq ∈ eqs₁ → eq ∈ eqs₂) :
    ∀ {Γ : Ctx S} {s : S.Srt} {t u : MilHOTerm S Γ s},
      MilHOEq eqs₁ t u → (InSubgraph Reach t ∨ InSubgraph Reach u) →
      MilHOEq eqs₂ t u ∧ (InSubgraph Reach t ↔ InSubgraph Reach u)
  | _, _, _, _, .refl t, _ => ⟨.refl t, Iff.rfl⟩
  | _, _, _, _, .symm h, hOr => by
      obtain ⟨h₂, hIff⟩ := milHOEq_disjoint_revision_dir hPres₁ hImp h hOr.symm
      exact ⟨.symm h₂, hIff.symm⟩
  | _, _, _, _, .trans h₁₂ h₂₃, hOr => by
      rcases hOr with ht | hv
      · obtain ⟨h1, hIff1⟩ := milHOEq_disjoint_revision_dir hPres₁ hImp h₁₂ (Or.inl ht)
        obtain ⟨h2, hIff2⟩ := milHOEq_disjoint_revision_dir hPres₁ hImp h₂₃ (Or.inl (hIff1.mp ht))
        exact ⟨.trans h1 h2, hIff1.trans hIff2⟩
      · obtain ⟨h2, hIff2⟩ := milHOEq_disjoint_revision_dir hPres₁ hImp h₂₃ (Or.inr hv)
        obtain ⟨h1, hIff1⟩ := milHOEq_disjoint_revision_dir hPres₁ hImp h₁₂ (Or.inr (hIff2.mpr hv))
        exact ⟨.trans h1 h2, hIff1.trans hIff2⟩
  | _, _, _, _, @MilHOEq.rule _ _ _ eq heq σ, hOr => by
      have hND : ¬ BothHeadsDisjoint Reach eq := by
        intro hDisj
        rcases hOr with hL | hR
        · rcases hDisj.1 with ⟨sym, hHead, hNot⟩
          exact hNot (hL sym (patHeadOp_mem_instMeta σ _ hHead))
        · rcases hDisj.2 with ⟨sym, hHead, hNot⟩
          exact hNot (hR sym (patHeadOp_mem_instMeta σ _ hHead))
      exact ⟨.rule (hImp eq hND heq) σ, hPres₁ eq heq hND σ⟩
  | _, s, _, _, @MilHOEq.congr _ _ _ _ f a₁ a₂ hArgs, hOr => by
      have hF : Reach ⟨s, f⟩ := by
        rcases hOr with h1 | h2
        · exact h1 ⟨s, f⟩ (Or.inl rfl)
        · exact h2 ⟨s, f⟩ (Or.inl rfl)
      have hArgsOr : ArgsInSubgraph Reach a₁ ∨ ArgsInSubgraph Reach a₂ := by
        rcases hOr with h1 | h2
        · exact Or.inl (fun sym hs => h1 sym (Or.inr hs))
        · exact Or.inr (fun sym hs => h2 sym (Or.inr hs))
      obtain ⟨hArgs₂, hIffArgs⟩ := milHOEqArgs_disjoint_revision_dir hPres₁ hImp hArgs hArgsOr
      refine ⟨.congr f hArgs₂, ?_⟩
      constructor
      · intro h1 sym hSym
        rcases hSym with rfl | hA2
        · exact hF
        · exact hIffArgs.mp (fun s' hs' => h1 s' (Or.inr hs')) sym hA2
      · intro h2 sym hSym
        rcases hSym with rfl | hA1
        · exact hF
        · exact hIffArgs.mpr (fun s' hs' => h2 s' (Or.inr hs')) sym hA1

private theorem milHOEqArgs_disjoint_revision_dir {S : Signature} {Reach : Sym S → Prop}
    {eqs₁ eqs₂ : List (MilHOEqRule S)}
    (hPres₁ : ∀ eq ∈ eqs₁, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq)
    (hImp : ∀ eq, ¬ BothHeadsDisjoint Reach eq → eq ∈ eqs₁ → eq ∈ eqs₂) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {a₁ a₂ : Args S as Γ},
      MilHOEqArgs eqs₁ a₁ a₂ → (ArgsInSubgraph Reach a₁ ∨ ArgsInSubgraph Reach a₂) →
      MilHOEqArgs eqs₂ a₁ a₂ ∧ (ArgsInSubgraph Reach a₁ ↔ ArgsInSubgraph Reach a₂)
  | _, _, _, _, .nil, _ => ⟨.nil, Iff.rfl⟩
  | _, _, _, _, @MilHOEqArgs.cons _ _ _ _ _ _ h₁ h₂ t₁ t₂ hH hT, hOr => by
      have hHOr : InSubgraph Reach h₁ ∨ InSubgraph Reach h₂ := by
        rcases hOr with h1 | h2
        · exact Or.inl (fun sym hs => h1 sym (Or.inl hs))
        · exact Or.inr (fun sym hs => h2 sym (Or.inl hs))
      have hTOr : ArgsInSubgraph Reach t₁ ∨ ArgsInSubgraph Reach t₂ := by
        rcases hOr with h1 | h2
        · exact Or.inl (fun sym hs => h1 sym (Or.inr hs))
        · exact Or.inr (fun sym hs => h2 sym (Or.inr hs))
      obtain ⟨hH₂, hIffH⟩ := milHOEq_disjoint_revision_dir hPres₁ hImp hH hHOr
      obtain ⟨hT₂, hIffT⟩ := milHOEqArgs_disjoint_revision_dir hPres₁ hImp hT hTOr
      refine ⟨.cons hH₂ hT₂, ?_⟩
      constructor
      · intro h1 sym hSym
        rcases hSym with hHead | hTail
        · exact hIffH.mp (fun s' hs' => h1 s' (Or.inl hs')) sym hHead
        · exact hIffT.mp (fun s' hs' => h1 s' (Or.inr hs')) sym hTail
      · intro h2 sym hSym
        rcases hSym with hHead | hTail
        · exact hIffH.mpr (fun s' hs' => h2 s' (Or.inl hs')) sym hHead
        · exact hIffT.mpr (fun s' hs' => h2 s' (Or.inr hs')) sym hTail
end

/-- **Disjoint Equational Revision Invariance (`milHOEq_disjoint_revision_iff`)**:
Two equational theories agreeing on all equations not satisfying `BothHeadsDisjoint Reach`
induce the exact same `=e` relation on terms touching `InSubgraph Reach`. -/
theorem milHOEq_disjoint_revision_iff {S : Signature} {Reach : Sym S → Prop}
    {eqs₁ eqs₂ : List (MilHOEqRule S)}
    (hPres₁ : ∀ eq ∈ eqs₁, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq)
    (hPres₂ : ∀ eq ∈ eqs₂, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq)
    (hAgree : ∀ eq, ¬ BothHeadsDisjoint Reach eq → (eq ∈ eqs₁ ↔ eq ∈ eqs₂))
    {Γ : Ctx S} {s : S.Srt} {t u : MilHOTerm S Γ s}
    (hOr : InSubgraph Reach t ∨ InSubgraph Reach u) :
    MilHOEq eqs₁ t u ↔ MilHOEq eqs₂ t u :=
  ⟨fun h => (milHOEq_disjoint_revision_dir hPres₁ (fun e hND hm => (hAgree e hND).mp hm) h hOr).1,
   fun h => (milHOEq_disjoint_revision_dir hPres₂ (fun e hND hm => (hAgree e hND).mpr hm) h hOr).1⟩

private theorem directedRules_disjoint_revision_dir {S : Signature} {Reach : Sym S → Prop}
    {rs₁ rs₂ : List (MilHORewrite S)}
    (hPrem₁ : ∀ r ∈ rs₁, ¬ HeadDisjoint Reach r → PremiseClosedOn Reach r)
    (hImp : ∀ r, ¬ HeadDisjoint Reach r → r ∈ rs₁ → r ∈ rs₂)
    {Γ : Ctx S} {s : S.Srt} {u u' : MilHOTerm S Γ s}
    (hu : InSubgraph Reach u) (hStep : MilHORewriteStep rs₁ u u') :
    MilHORewriteStep rs₂ u u' := by
  induction hStep with
  | @apply Γ r hr σ _ ih =>
      have hNotDisj : ¬ HeadDisjoint Reach r :=
        fun hDisj => headDisjoint_cannot_match_inSubgraph hDisj σ hu
      refine MilHORewriteStep.apply (hImp r hNotDisj hr) σ (fun p hp => ?_)
      exact ih p hp (hPrem₁ r hr hNotDisj σ hu p hp)

/-- **1-Step Disjoint Space-Theory Revision Non-Interference Modulo `=e`
(`disjointSpaceTheoryRevision_preserves_steps_modEq`)**:
Whenever two space theories `T₁` and `T₂` agree on all directed rules not satisfying
`HeadDisjoint Reach` and all symmetric `=e` equations not satisfying `BothHeadsDisjoint Reach`
(with subgraph closure on the non-disjoint core), they induce the EXACT SAME 1-step
rewriting-modulo-`=e` relation on every term in `InSubgraph Reach`, and preserve
`InSubgraph Reach` across every step. -/
theorem disjointSpaceTheoryRevision_preserves_steps_modEq {S : Signature} {Reach : Sym S → Prop}
    {T₁ T₂ : SpaceTheory S}
    (hPrem₁ : ∀ r ∈ T₁.rules, ¬ HeadDisjoint Reach r → PremiseClosedOn Reach r)
    (hPrem₂ : ∀ r ∈ T₂.rules, ¬ HeadDisjoint Reach r → PremiseClosedOn Reach r)
    (hStepPres₁ : StepPreservesSubgraph Reach T₁.rules)
    (hStepPres₂ : StepPreservesSubgraph Reach T₂.rules)
    (hRuleAgree : ∀ r, ¬ HeadDisjoint Reach r → (r ∈ T₁.rules ↔ r ∈ T₂.rules))
    (hEqPres₁ : ∀ eq ∈ T₁.eqAliases, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq)
    (hEqPres₂ : ∀ eq ∈ T₂.eqAliases, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq)
    (hEqAgree : ∀ eq, ¬ BothHeadsDisjoint Reach eq → (eq ∈ T₁.eqAliases ↔ eq ∈ T₂.eqAliases))
    {Γ : Ctx S} {s : S.Srt} {t t' : MilHOTerm S Γ s}
    (hIn : InSubgraph Reach t) :
    (MilHOStepModEq T₁ t t' ↔ MilHOStepModEq T₂ t t') ∧
    (MilHOStepModEq T₁ t t' → InSubgraph Reach t') := by
  have hDir : ∀ (A B : SpaceTheory S),
      (∀ r ∈ A.rules, ¬ HeadDisjoint Reach r → PremiseClosedOn Reach r) →
      StepPreservesSubgraph Reach A.rules →
      (∀ r, ¬ HeadDisjoint Reach r → r ∈ A.rules → r ∈ B.rules) →
      (∀ eq ∈ A.eqAliases, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq) →
      (∀ eq, ¬ BothHeadsDisjoint Reach eq → eq ∈ A.eqAliases → eq ∈ B.eqAliases) →
      ∀ {u u' : MilHOTerm S Γ s}, InSubgraph Reach u →
        MilHOStepModEq A u u' → MilHOStepModEq B u u' ∧ InSubgraph Reach u' := by
    intro A B hPA hSA hRA hEA hEqA u u' hu hMod
    rcases hMod with ⟨w, w', hEqL, hRw, hEqR⟩
    obtain ⟨hEqL', hIffL⟩ := milHOEq_disjoint_revision_dir hEA hEqA hEqL (Or.inl hu)
    have hw : InSubgraph Reach w := hIffL.mp hu
    have hRw' := directedRules_disjoint_revision_dir hPA hRA hw hRw
    have hw' : InSubgraph Reach w' := hSA hw hRw
    obtain ⟨hEqR', hIffR⟩ := milHOEq_disjoint_revision_dir hEA hEqA hEqR (Or.inl hw')
    exact ⟨⟨w, w', hEqL', hRw', hEqR'⟩, hIffR.mp hw'⟩
  refine ⟨⟨fun h => (hDir T₁ T₂ hPrem₁ hStepPres₁ (fun r hND hm => (hRuleAgree r hND).mp hm)
      hEqPres₁ (fun e hND hm => (hEqAgree e hND).mp hm) hIn h).1,
    fun h => (hDir T₂ T₁ hPrem₂ hStepPres₂ (fun r hND hm => (hRuleAgree r hND).mpr hm)
      hEqPres₂ (fun e hND hm => (hEqAgree e hND).mpr hm) hIn h).1⟩,
    fun h => (hDir T₁ T₂ hPrem₁ hStepPres₁ (fun r hND hm => (hRuleAgree r hND).mp hm)
      hEqPres₁ (fun e hND hm => (hEqAgree e hND).mp hm) hIn h).2⟩

/-- **Multi-Step Disjoint Space-Theory Revision Non-Interference Modulo `=e`
(`disjointSpaceTheoryRevision_preserves_multistep_modEq`)**:
Under the exact same bilateral disjointness hypotheses, arbitrary multi-step reductions
modulo `=e` from any term in `InSubgraph Reach` are 100% invariant between `T₁` and `T₂`. -/
theorem disjointSpaceTheoryRevision_preserves_multistep_modEq {S : Signature} {Reach : Sym S → Prop}
    {T₁ T₂ : SpaceTheory S}
    (hPrem₁ : ∀ r ∈ T₁.rules, ¬ HeadDisjoint Reach r → PremiseClosedOn Reach r)
    (hPrem₂ : ∀ r ∈ T₂.rules, ¬ HeadDisjoint Reach r → PremiseClosedOn Reach r)
    (hStepPres₁ : StepPreservesSubgraph Reach T₁.rules)
    (hStepPres₂ : StepPreservesSubgraph Reach T₂.rules)
    (hRuleAgree : ∀ r, ¬ HeadDisjoint Reach r → (r ∈ T₁.rules ↔ r ∈ T₂.rules))
    (hEqPres₁ : ∀ eq ∈ T₁.eqAliases, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq)
    (hEqPres₂ : ∀ eq ∈ T₂.eqAliases, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq)
    (hEqAgree : ∀ eq, ¬ BothHeadsDisjoint Reach eq → (eq ∈ T₁.eqAliases ↔ eq ∈ T₂.eqAliases))
    {Γ : Ctx S} {s : S.Srt} {t t' : MilHOTerm S Γ s}
    (hIn : InSubgraph Reach t) :
    Relation.ReflTransGen (MilHOStepModEq T₁) t t' ↔
      Relation.ReflTransGen (MilHOStepModEq T₂) t t' := by
  have hDir : ∀ (A B : SpaceTheory S),
      (∀ r ∈ A.rules, ¬ HeadDisjoint Reach r → PremiseClosedOn Reach r) →
      (∀ r ∈ B.rules, ¬ HeadDisjoint Reach r → PremiseClosedOn Reach r) →
      StepPreservesSubgraph Reach A.rules →
      StepPreservesSubgraph Reach B.rules →
      (∀ r, ¬ HeadDisjoint Reach r → (r ∈ A.rules ↔ r ∈ B.rules)) →
      (∀ eq ∈ A.eqAliases, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq) →
      (∀ eq ∈ B.eqAliases, ¬ BothHeadsDisjoint Reach eq → EqPreservesSubgraph Reach eq) →
      (∀ eq, ¬ BothHeadsDisjoint Reach eq → (eq ∈ A.eqAliases ↔ eq ∈ B.eqAliases)) →
      ∀ {u u' : MilHOTerm S Γ s}, InSubgraph Reach u →
        Relation.ReflTransGen (MilHOStepModEq A) u u' →
        Relation.ReflTransGen (MilHOStepModEq B) u u' := by
    intro A B hPA hPB hSA hSB hRA hEA hEB hEqA u u' hu hPath
    have hAcc : ∀ {a b : MilHOTerm S Γ s},
        Relation.ReflTransGen (MilHOStepModEq A) a b →
        InSubgraph Reach a →
        Relation.ReflTransGen (MilHOStepModEq B) a b ∧ InSubgraph Reach b := by
      intro a b hp
      induction hp with
      | refl => intro ha; exact ⟨.refl, ha⟩
      | @tail c d _ hSt ih =>
          intro ha
          obtain ⟨hPathC, hInC⟩ := ih ha
          have hStep := disjointSpaceTheoryRevision_preserves_steps_modEq
            hPA hPB hSA hSB hRA hEA hEB hEqA (t' := d) hInC
          exact ⟨hPathC.tail (hStep.1.mp hSt), hStep.2 hSt⟩
    exact (hAcc hPath hu).1
  exact ⟨hDir T₁ T₂ hPrem₁ hPrem₂ hStepPres₁ hStepPres₂ hRuleAgree hEqPres₁ hEqPres₂ hEqAgree hIn,
    hDir T₂ T₁ hPrem₂ hPrem₁ hStepPres₂ hStepPres₁ (fun r h => (hRuleAgree r h).symm)
      hEqPres₂ hEqPres₁ (fun e h => (hEqAgree e h).symm) hIn⟩

/-! ### Concrete Instantiation on `FullLambda` Inside a Two-Subgraph Space Theory -/

/-- Extended two-subgraph signature: the `FullLambda` subgraph (`lam`, `app`, `ok`, `err`)
alongside a disjoint external space-theory subgraph (`extPing`, `extPong`, `extTag`). -/
inductive ExtLambdaOp : Unit → Type where
  | lam     : ExtLambdaOp ()
  | app     : ExtLambdaOp ()
  | ok      : ExtLambdaOp ()
  | err     : ExtLambdaOp ()
  | extPing : ExtLambdaOp ()
  | extPong : ExtLambdaOp ()
  | extTag  : ExtLambdaOp ()
  deriving DecidableEq, Repr

abbrev extLambdaSig : Signature where
  Srt := Unit
  Op := ExtLambdaOp
  arity := fun {_} o => match o with
    | .lam     => [([()], ())]
    | .app     => [([], ()), ([], ())]
    | .ok      => []
    | .err     => []
    | .extPing => []
    | .extPong => []
    | .extTag  => [([], ())]

/-- Reachable symbol support of the `FullLambda` subgraph inside `extLambdaSig`. -/
def ReachFullLambda : Sym extLambdaSig → Prop
  | ⟨(), .lam⟩     => True
  | ⟨(), .app⟩     => True
  | ⟨(), .ok⟩      => True
  | ⟨(), .err⟩     => True
  | ⟨(), .extPing⟩ => False
  | ⟨(), .extPong⟩ => False
  | ⟨(), .extTag⟩  => False

/-- Smart constructors for `MilHOTerm extLambdaSig`. -/
abbrev extLam {Γ : Ctx extLambdaSig} (b : MilHOTerm extLambdaSig (() :: Γ) ()) :
    MilHOTerm extLambdaSig Γ () :=
  .op ExtLambdaOp.lam (.cons b .nil)

abbrev extApp {Γ : Ctx extLambdaSig} (f a : MilHOTerm extLambdaSig Γ ()) :
    MilHOTerm extLambdaSig Γ () :=
  .op ExtLambdaOp.app (.cons f (.cons a .nil))

abbrev extOk {Γ : Ctx extLambdaSig} : MilHOTerm extLambdaSig Γ () :=
  .op ExtLambdaOp.ok .nil

abbrev extErr {Γ : Ctx extLambdaSig} : MilHOTerm extLambdaSig Γ () :=
  .op ExtLambdaOp.err .nil

/-- Embed any `FullLambda` MeTTa-IL term faithfully into the extended two-subgraph signature. -/
def embedExt : {Γ : Ctx fullLambdaSig} →
    MilHOTerm fullLambdaSig Γ () → MilHOTerm extLambdaSig Γ ()
  | _, .var v => .var v
  | _, .op .lam (.cons b .nil) => extLam (embedExt b)
  | _, .op .app (.cons f (.cons a .nil)) => extApp (embedExt f) (embedExt a)
  | _, .op .ok .nil => extOk
  | _, .op .err .nil => extErr
termination_by _ t => termSize t
decreasing_by all_goals (simp only [termSize, argsSize]; omega)

/-- Every embedded `FullLambda` term lies strictly inside `InSubgraph ReachFullLambda`. -/
theorem embedExt_inSubgraph :
    ∀ {Γ : Ctx fullLambdaSig} (u : MilHOTerm fullLambdaSig Γ ()),
      InSubgraph ReachFullLambda (embedExt u)
  | _, .var _ => fun _ h => by simp only [embedExt, termContainsOp] at h
  | _, .op .lam (.cons b .nil) => by
      intro sym h
      simp only [embedExt, extLam, termContainsOp, argsContainsOp] at h
      rcases h with rfl | hB | hNil
      · trivial
      · exact embedExt_inSubgraph b sym hB
      · exact False.elim hNil
  | _, .op .app (.cons f (.cons a .nil)) => by
      intro sym h
      simp only [embedExt, extApp, termContainsOp, argsContainsOp] at h
      rcases h with rfl | hF | hA | hNil
      · trivial
      · exact embedExt_inSubgraph f sym hF
      · exact embedExt_inSubgraph a sym hA
      · exact False.elim hNil
  | _, .op .ok .nil => by
      intro sym h
      simp only [embedExt, extOk, termContainsOp, argsContainsOp] at h
      rcases h with rfl | hNil
      · trivial
      · exact False.elim hNil
  | _, .op .err .nil => by
      intro sym h
      simp only [embedExt, extErr, termContainsOp, argsContainsOp] at h
      rcases h with rfl | hNil
      · trivial
      · exact False.elim hNil
termination_by _ u => termSize u
decreasing_by all_goals (simp only [termSize, argsSize]; omega)

/-- Restrict any extended-signature term inside `InSubgraph ReachFullLambda` back to
`fullLambdaSig`. -/
def restrictExt : {Γ : Ctx extLambdaSig} →
    (u : MilHOTerm extLambdaSig Γ ()) → InSubgraph ReachFullLambda u →
    MilHOTerm fullLambdaSig Γ ()
  | _, .var v, _ => .var v
  | _, .op .lam (.cons b .nil), hIn =>
      milLam (restrictExt b (fun sym hb => hIn sym (Or.inr (Or.inl hb))))
  | _, .op .app (.cons f (.cons a .nil)), hIn =>
      milApp (restrictExt f (fun sym hf => hIn sym (Or.inr (Or.inl hf))))
        (restrictExt a (fun sym ha => hIn sym (Or.inr (Or.inr (Or.inl ha)))))
  | _, .op .ok .nil, _ => milOk
  | _, .op .err .nil, _ => milErr
  | _, .op .extPing .nil, hIn =>
      False.elim (hIn ⟨(), .extPing⟩ (Or.inl rfl))
  | _, .op .extPong .nil, hIn =>
      False.elim (hIn ⟨(), .extPong⟩ (Or.inl rfl))
  | _, .op .extTag (.cons _ .nil), hIn =>
      False.elim (hIn ⟨(), .extTag⟩ (Or.inl rfl))
termination_by _ u _ => termSize u
decreasing_by all_goals (simp only [termSize, argsSize]; omega)

theorem restrictExt_embedExt :
    ∀ {Γ : Ctx fullLambdaSig} (u : MilHOTerm fullLambdaSig Γ ())
      (hIn : InSubgraph ReachFullLambda (embedExt u)),
      restrictExt (embedExt u) hIn = u
  | _, .var _, _ => by simp only [embedExt, restrictExt]
  | _, .op .lam (.cons b .nil), hIn => by
      simp only [embedExt, extLam, restrictExt]
      exact congrArg milLam (restrictExt_embedExt b _)
  | _, .op .app (.cons f (.cons a .nil)), hIn => by
      simp only [embedExt, extApp, restrictExt]
      exact congrArg₂ milApp (restrictExt_embedExt f _) (restrictExt_embedExt a _)
  | _, .op .ok .nil, _ => by simp only [embedExt, extOk, restrictExt, milOk]
  | _, .op .err .nil, _ => by simp only [embedExt, extErr, restrictExt, milErr]
termination_by _ u _ => termSize u
decreasing_by all_goals (simp only [termSize, argsSize]; omega)

theorem embedExt_restrictExt :
    ∀ {Γ : Ctx extLambdaSig} (u : MilHOTerm extLambdaSig Γ ())
      (hIn : InSubgraph ReachFullLambda u),
      embedExt (restrictExt u hIn) = u
  | _, .var _, _ => by simp only [restrictExt, embedExt]
  | _, .op .lam (.cons b .nil), hIn => by
      simp only [restrictExt, milLam, embedExt]
      exact congrArg extLam (embedExt_restrictExt b _)
  | _, .op .app (.cons f (.cons a .nil)), hIn => by
      simp only [restrictExt, milApp, embedExt]
      exact congrArg₂ extApp (embedExt_restrictExt f _) (embedExt_restrictExt a _)
  | _, .op .ok .nil, _ => by simp only [restrictExt, milOk, embedExt, extOk]
  | _, .op .err .nil, _ => by simp only [restrictExt, milErr, embedExt, extErr]
  | _, .op .extPing .nil, hIn => False.elim (hIn ⟨(), .extPing⟩ (Or.inl rfl))
  | _, .op .extPong .nil, hIn => False.elim (hIn ⟨(), .extPong⟩ (Or.inl rfl))
  | _, .op .extTag (.cons _ .nil), hIn => False.elim (hIn ⟨(), .extTag⟩ (Or.inl rfl))
termination_by _ u _ => termSize u
decreasing_by all_goals (simp only [termSize, argsSize]; omega)

theorem embedExt_injective {Γ : Ctx fullLambdaSig} :
    Function.Injective (embedExt (Γ := Γ)) := by
  intro u₁ u₂ hEq
  have h1 := restrictExt_embedExt u₁ (embedExt_inSubgraph u₁)
  have h2 := restrictExt_embedExt u₂ (embedExt_inSubgraph u₂)
  rw [← h1, ← h2]
  have hCon : ∀ {a b : MilHOTerm extLambdaSig Γ ()} (h : a = b)
      (ha : InSubgraph ReachFullLambda a) (hb : InSubgraph ReachFullLambda b),
      restrictExt a ha = restrictExt b hb := by
    intro a b h ha hb; subst h; rfl
  exact hCon hEq _ _

theorem embedExt_rename :
    ∀ {Γ Δ : Ctx fullLambdaSig} (ρ : Ren fullLambdaSig Γ Δ)
      (u : MilHOTerm fullLambdaSig Γ ()),
      embedExt (rename ρ u) = rename (S := extLambdaSig) ρ (embedExt u)
  | _, _, _, .var _ => by simp only [rename, embedExt]
  | _, _, ρ, .op .lam (.cons b .nil) => by
      simp only [rename, renameArgs, embedExt, extLam]
      exact congrArg extLam (embedExt_rename (liftRen ρ [()]) b)
  | _, _, ρ, .op .app (.cons f (.cons a .nil)) => by
      simp only [rename, renameArgs, embedExt, extApp, liftRen]
      exact congrArg₂ extApp (embedExt_rename ρ f) (embedExt_rename ρ a)
  | _, _, _, .op .ok .nil => by simp only [rename, renameArgs, embedExt, extOk]
  | _, _, _, .op .err .nil => by simp only [rename, renameArgs, embedExt, extErr]
termination_by _ _ _ u => termSize u
decreasing_by all_goals (simp only [termSize, argsSize]; omega)

theorem embedExt_bind :
    ∀ {Γ Δ : Ctx fullLambdaSig} (σ : Sub fullLambdaSig Γ Δ)
      (u : MilHOTerm fullLambdaSig Γ ()),
      embedExt (OSLF.Binding.bind σ u) =
        OSLF.Binding.bind (S := extLambdaSig)
          (fun r v => match r with | () => embedExt (σ () v)) (embedExt u)
  | _, _, _, .var _ => by simp only [OSLF.Binding.bind, embedExt]
  | _, _, σ, .op .lam (.cons b .nil) => by
      simp only [OSLF.Binding.bind, bindArgs, embedExt, extLam]
      rw [embedExt_bind (liftSub σ [()]) b]
      refine congrArg extLam (congrArg (fun τ => OSLF.Binding.bind τ (embedExt b)) ?_)
      funext r v
      cases r; cases v with
      | zero =>
          change embedExt (.var .zero) = .var .zero
          simp only [embedExt]
      | succ w =>
          exact embedExt_rename (fun _ x => .succ x) (σ () w)
  | _, _, σ, .op .app (.cons f (.cons a .nil)) => by
      simp only [OSLF.Binding.bind, bindArgs, embedExt, extApp, liftSub]
      exact congrArg₂ extApp (embedExt_bind σ f) (embedExt_bind σ a)
  | _, _, _, .op .ok .nil => by simp only [OSLF.Binding.bind, bindArgs, embedExt, extOk]
  | _, _, _, .op .err .nil => by simp only [OSLF.Binding.bind, bindArgs, embedExt, extErr]
termination_by _ _ _ u => termSize u
decreasing_by all_goals (simp only [termSize, argsSize]; omega)

theorem embedExt_inst {Γ : Ctx fullLambdaSig}
    (body : MilHOTerm fullLambdaSig (() :: Γ) ()) (arg : MilHOTerm fullLambdaSig Γ ()) :
    embedExt (inst body arg) = inst (embedExt body) (embedExt arg) := by
  unfold inst
  rw [embedExt_bind]
  congr 1
  funext r v
  cases r; cases v with
  | zero => rfl
  | succ w => simp only [extend, embedExt]

/-- Pattern smart constructors for `extLambdaSig`. -/
abbrev extPatLam {M : List (MetaArity extLambdaSig)} {Ξ : Ctx extLambdaSig}
    (b : MilHOPat extLambdaSig M (() :: Ξ) ()) : MilHOPat extLambdaSig M Ξ () :=
  .op (Sum.inl ExtLambdaOp.lam) (.cons b .nil)

abbrev extPatApp {M : List (MetaArity extLambdaSig)} {Ξ : Ctx extLambdaSig}
    (f a : MilHOPat extLambdaSig M Ξ ()) : MilHOPat extLambdaSig M Ξ () :=
  .op (Sum.inl ExtLambdaOp.app) (.cons f (.cons a .nil))

abbrev extBetaRule : MilHORewrite extLambdaSig where
  name := "Beta"
  metas := [([()], ()), ([], ())]
  sort := ()
  lhs :=
    extPatApp
      (extPatLam (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)))
      (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil)
  rhs :=
    .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩))
      (.cons (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) .nil)
  premises := []

abbrev extAppLeftRule : MilHORewrite extLambdaSig where
  name := "AppLeft"
  metas := [([], ()), ([], ()), ([], ())]
  sort := ()
  lhs := extPatApp (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil)
    (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil)
  rhs := extPatApp (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil)
    (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil)
  premises :=
    [{ binders := [], sort := (),
       lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil,
       rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil }]

abbrev extAppRightRule : MilHORewrite extLambdaSig where
  name := "AppRight"
  metas := [([], ()), ([], ()), ([], ())]
  sort := ()
  lhs := extPatApp (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil)
    (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil)
  rhs := extPatApp (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil)
    (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil)
  premises :=
    [{ binders := [], sort := (),
       lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil,
       rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil }]

abbrev extLamBodyRule : MilHORewrite extLambdaSig where
  name := "LamBody"
  metas := [([()], ()), ([()], ())]
  sort := ()
  lhs := extPatLam (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil))
  rhs := extPatLam (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil))
  premises :=
    [{ binders := [()], sort := (),
       lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil),
       rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil) }]

/-- Disjoint external rewrite rule: `extPing ~> extPong` (head `extPing ∉ ReachFullLambda`). -/
abbrev extDisjointPingRule : MilHORewrite extLambdaSig where
  name := "ExtPingToPong"
  metas := []
  sort := ()
  lhs := .op (Sum.inl ExtLambdaOp.extPing) .nil
  rhs := .op (Sum.inl ExtLambdaOp.extPong) .nil
  premises := []

/-- Disjoint symmetric `=e` equational rule: `extTag(x) =e extPong`
(BOTH heads `extTag` AND `extPong` lie strictly outside `ReachFullLambda`). -/
abbrev extDisjointTagEq : MilHOEqRule extLambdaSig where
  name := "ExtTagAliasEq"
  metas := [([], ())]
  sort := ()
  lhs := .op (Sum.inl ExtLambdaOp.extTag) (.cons (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) .nil)
  rhs := .op (Sum.inl ExtLambdaOp.extPong) .nil

/-- Base `FullLambda` rewrite rules inside `extLambdaSig`. -/
def lowerFullLambdaExt : List (MilHORewrite extLambdaSig) :=
  [extBetaRule, extAppLeftRule, extAppRightRule, extLamBodyRule]

/-- Base `FullLambda` space theory inside `extLambdaSig` (no external rules or `=e` aliases). -/
def extBaseFullLambdaTheory : SpaceTheory extLambdaSig where
  rules := lowerFullLambdaExt
  eqAliases := []

/-- Revised space theory adding BOTH a disjoint external rewrite rule (`extPing ~> extPong`)
AND a bilaterally disjoint symmetric `=e` equation (`extTag(x) =e extPong`). -/
def extSpaceTheoryWithDisjointRevisions : SpaceTheory extLambdaSig where
  rules := lowerFullLambdaExt ++ [extDisjointPingRule]
  eqAliases := [extDisjointTagEq]

private theorem ext_joinSub_one_id (Γ : Ctx extLambdaSig) :
    (ContextualAssignment.joinSub
      (argsToSub (Args.cons (bs := [])
        (Term.var (S := extLambdaSig) (Γ := [()] ++ Γ) .zero) .nil))
      (ContextualAssignment.weakenSub [()] (fun _ (v : Var Γ _) => .var v)) :
        OSLF.Binding.Sub extLambdaSig ([()] ++ Γ) ([()] ++ Γ)) =
      fun _ v => .var v := by
  funext s v; cases s; cases v <;> rfl

private theorem ext_bind_joinSub_one_id (Γ : Ctx extLambdaSig)
    (t : MilHOTerm extLambdaSig ([()] ++ Γ) ()) :
    OSLF.Binding.bind
      (ContextualAssignment.joinSub
        (argsToSub (Args.cons (bs := [])
          (Term.var (S := extLambdaSig) (Γ := [()] ++ Γ) .zero) .nil) :
            OSLF.Binding.Sub extLambdaSig [()] ([()] ++ Γ))
        (ContextualAssignment.weakenSub (S := extLambdaSig) [()]
          (fun _ (v : Var Γ _) => .var v))) t = t := by
  rw [ext_joinSub_one_id Γ, bind_id]

private theorem extInst_beta_lhs {Γ : Ctx extLambdaSig}
    (σ : ContextualAssignment extLambdaSig extBetaRule.metas Γ) :
    instMeta σ [] extBetaRule.lhs =
      extApp (extLam (σ ⟨0, by decide⟩)) (σ ⟨1, by decide⟩) :=
  congrArg₂ extApp (congrArg extLam (ext_bind_joinSub_one_id Γ (σ ⟨0, by decide⟩)))
    (bind_id (σ ⟨1, by decide⟩))

private theorem extInst_beta_rhs {Γ : Ctx extLambdaSig}
    (σ : ContextualAssignment extLambdaSig extBetaRule.metas Γ) :
    instMeta σ [] extBetaRule.rhs = inst (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩) := by
  unfold inst
  change OSLF.Binding.bind
    (ContextualAssignment.joinSub
      (argsToSub (Args.cons (bs := [])
        (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨1, by decide⟩)) .nil))
      (fun _ v => .var v))
    (σ ⟨0, by decide⟩) = _
  rw [bind_id]
  congr 1; funext s v; cases s; cases v <;> rfl

private theorem extInst_appLeft_lhs {Γ : Ctx extLambdaSig}
    (σ : ContextualAssignment extLambdaSig extAppLeftRule.metas Γ) :
    instMeta σ [] extAppLeftRule.lhs = extApp (σ ⟨0, by decide⟩) (σ ⟨2, by decide⟩) :=
  congrArg₂ extApp (bind_id (σ ⟨0, by decide⟩)) (bind_id (σ ⟨2, by decide⟩))

private theorem extInst_appLeft_rhs {Γ : Ctx extLambdaSig}
    (σ : ContextualAssignment extLambdaSig extAppLeftRule.metas Γ) :
    instMeta σ [] extAppLeftRule.rhs = extApp (σ ⟨1, by decide⟩) (σ ⟨2, by decide⟩) :=
  congrArg₂ extApp (bind_id (σ ⟨1, by decide⟩)) (bind_id (σ ⟨2, by decide⟩))

private theorem extInst_appRight_lhs {Γ : Ctx extLambdaSig}
    (σ : ContextualAssignment extLambdaSig extAppRightRule.metas Γ) :
    instMeta σ [] extAppRightRule.lhs = extApp (σ ⟨2, by decide⟩) (σ ⟨0, by decide⟩) :=
  congrArg₂ extApp (bind_id (σ ⟨2, by decide⟩)) (bind_id (σ ⟨0, by decide⟩))

private theorem extInst_appRight_rhs {Γ : Ctx extLambdaSig}
    (σ : ContextualAssignment extLambdaSig extAppRightRule.metas Γ) :
    instMeta σ [] extAppRightRule.rhs = extApp (σ ⟨2, by decide⟩) (σ ⟨1, by decide⟩) :=
  congrArg₂ extApp (bind_id (σ ⟨2, by decide⟩)) (bind_id (σ ⟨1, by decide⟩))

private theorem extInst_lamBody_lhs {Γ : Ctx extLambdaSig}
    (σ : ContextualAssignment extLambdaSig extLamBodyRule.metas Γ) :
    instMeta σ [] extLamBodyRule.lhs = extLam (σ ⟨0, by decide⟩) :=
  congrArg extLam (ext_bind_joinSub_one_id Γ (σ ⟨0, by decide⟩))

private theorem extInst_lamBody_rhs {Γ : Ctx extLambdaSig}
    (σ : ContextualAssignment extLambdaSig extLamBodyRule.metas Γ) :
    instMeta σ [] extLamBodyRule.rhs = extLam (σ ⟨1, by decide⟩) :=
  congrArg extLam (ext_bind_joinSub_one_id Γ (σ ⟨1, by decide⟩))

private theorem lowerFullLambdaExt_premiseClosed :
    ∀ r ∈ lowerFullLambdaExt, PremiseClosedOn ReachFullLambda r := by
  intro r hr Γ σ hIn p hp
  simp only [lowerFullLambdaExt, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact nomatch hp
  · simp only [List.mem_singleton] at hp; subst hp
    rw [extInst_appLeft_lhs] at hIn
    change InSubgraph ReachFullLambda (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨0, by decide⟩))
    rw [bind_id]
    exact fun sym h => hIn sym (Or.inr (Or.inl h))
  · simp only [List.mem_singleton] at hp; subst hp
    rw [extInst_appRight_lhs] at hIn
    change InSubgraph ReachFullLambda (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨0, by decide⟩))
    rw [bind_id]
    exact fun sym h => hIn sym (Or.inr (Or.inr (Or.inl h)))
  · simp only [List.mem_singleton] at hp; subst hp
    rw [extInst_lamBody_lhs] at hIn
    have hId : instMeta σ [()]
        (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)) =
        σ ⟨0, by decide⟩ := ext_bind_joinSub_one_id Γ (σ ⟨0, by decide⟩)
    rw [hId]
    exact fun sym h => hIn sym (Or.inr (Or.inl h))

private theorem lowerFullLambdaExt_stepPreserves :
    StepPreservesSubgraph ReachFullLambda lowerFullLambdaExt := by
  intro Γ s t t' hIn hStep
  induction hStep with
  | @apply Γ r hr σ _ ih =>
      simp only [lowerFullLambdaExt, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [extInst_beta_lhs] at hIn
        rw [extInst_beta_rhs]
        refine inSubgraph_inst (fun sym h => hIn sym (Or.inr (Or.inl (Or.inr (Or.inl h)))))
          (fun sym h => hIn sym (Or.inr (Or.inr (Or.inl h))))
      · rw [extInst_appLeft_lhs] at hIn
        rw [extInst_appLeft_rhs]
        have hF' := ih _ (List.mem_singleton.mpr rfl) (by
          change InSubgraph ReachFullLambda (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨0, by decide⟩))
          rw [bind_id]
          exact fun sym h => hIn sym (Or.inr (Or.inl h)))
        change InSubgraph ReachFullLambda (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨1, by decide⟩)) at hF'
        rw [bind_id] at hF'
        intro sym h
        simp only [termContainsOp, argsContainsOp] at h
        rcases h with rfl | h1 | h2 | hNil
        · trivial
        · exact hF' sym h1
        · exact hIn sym (Or.inr (Or.inr (Or.inl h2)))
        · exact False.elim hNil
      · rw [extInst_appRight_lhs] at hIn
        rw [extInst_appRight_rhs]
        have hA' := ih _ (List.mem_singleton.mpr rfl) (by
          change InSubgraph ReachFullLambda (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨0, by decide⟩))
          rw [bind_id]
          exact fun sym h => hIn sym (Or.inr (Or.inr (Or.inl h))))
        change InSubgraph ReachFullLambda (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨1, by decide⟩)) at hA'
        rw [bind_id] at hA'
        intro sym h
        simp only [termContainsOp, argsContainsOp] at h
        rcases h with rfl | h2 | h1 | hNil
        · trivial
        · exact hIn sym (Or.inr (Or.inl h2))
        · exact hA' sym h1
        · exact False.elim hNil
      · rw [extInst_lamBody_lhs] at hIn
        rw [extInst_lamBody_rhs]
        have hB' := ih _ (List.mem_singleton.mpr rfl) (by
          have hId : instMeta σ [()]
              (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)) =
              σ ⟨0, by decide⟩ := ext_bind_joinSub_one_id Γ (σ ⟨0, by decide⟩)
          rw [hId]
          exact fun sym h => hIn sym (Or.inr (Or.inl h)))
        have hId1 : instMeta σ [()]
            (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil)) =
            σ ⟨1, by decide⟩ := ext_bind_joinSub_one_id Γ (σ ⟨1, by decide⟩)
        rw [hId1] at hB'
        intro sym h
        simp only [termContainsOp, argsContainsOp] at h
        rcases h with rfl | h1 | hNil
        · trivial
        · exact hB' sym h1
        · exact False.elim hNil

private theorem full_bind_joinSub_one_id (Γ : Ctx fullLambdaSig)
    (t : MilHOTerm fullLambdaSig ([()] ++ Γ) ()) :
    OSLF.Binding.bind
      (ContextualAssignment.joinSub
        (argsToSub (Args.cons (bs := [])
          (Term.var (S := fullLambdaSig) (Γ := [()] ++ Γ) .zero) .nil) :
            OSLF.Binding.Sub fullLambdaSig [()] ([()] ++ Γ))
        (ContextualAssignment.weakenSub (S := fullLambdaSig) [()]
          (fun _ (v : Var Γ _) => .var v))) t = t := by
  have hJ : (ContextualAssignment.joinSub
      (argsToSub (Args.cons (bs := [])
        (Term.var (S := fullLambdaSig) (Γ := [()] ++ Γ) .zero) .nil))
      (ContextualAssignment.weakenSub [()] (fun _ (v : Var Γ _) => .var v)) :
        OSLF.Binding.Sub fullLambdaSig ([()] ++ Γ) ([()] ++ Γ)) = fun _ v => .var v := by
    funext s v; cases s; cases v <;> rfl
  rw [hJ, bind_id]

private theorem embedExt_step_iff {n : ℕ} (t t' : FullLambdaTerm n) :
    MilHORewriteStep lowerFullLambdaExt
      (embedExt (encodeFullLambda t)) (embedExt (encodeFullLambda t')) ↔
      FullLambdaStep t t' := by
  constructor
  · intro hStep
    have hGen : ∀ {Γ : Ctx extLambdaSig} {s : Unit}
        {u u' : MilHOTerm extLambdaSig Γ s},
        MilHORewriteStep lowerFullLambdaExt u u' →
        InSubgraph ReachFullLambda u →
        ∃ v v' : MilHOTerm fullLambdaSig Γ (),
          embedExt v = (match s, u with | (), u => u) ∧
          embedExt v' = (match s, u' with | (), u' => u') ∧
          MilHORewriteStep lowerFullLambda v v' := by
      intro Γ s u u' hS
      induction hS with
      | @apply Γ r hr σ _ ih =>
          intro hIn
          simp only [lowerFullLambdaExt, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · have hBodyIn : InSubgraph ReachFullLambda (σ ⟨0, by decide⟩) := by
              rw [extInst_beta_lhs] at hIn
              exact fun sym h => hIn sym (Or.inr (Or.inl (Or.inr (Or.inl h))))
            have hArgIn : InSubgraph ReachFullLambda (σ ⟨1, by decide⟩) := by
              rw [extInst_beta_lhs] at hIn
              exact fun sym h => hIn sym (Or.inr (Or.inr (Or.inl h)))
            let body₀ := restrictExt (σ ⟨0, by decide⟩) hBodyIn
            let arg₀ := restrictExt (σ ⟨1, by decide⟩) hArgIn
            let σ0 : ContextualAssignment fullLambdaSig betaRule.metas Γ
              | ⟨0, _⟩ => body₀
              | ⟨1, _⟩ => arg₀
            have hStep0 := MilHORewriteStep.apply (rules := lowerFullLambda) (r := betaRule)
              (by simp [lowerFullLambda]) σ0 (fun _ hp => nomatch hp)
            have hL0 : instMeta σ0 [] betaRule.lhs = milApp (milLam body₀) arg₀ :=
              congrArg₂ milApp (congrArg milLam (full_bind_joinSub_one_id Γ body₀)) (bind_id arg₀)
            have hR0 : instMeta σ0 [] betaRule.rhs = inst body₀ arg₀ := by
              unfold inst
              change OSLF.Binding.bind
                (ContextualAssignment.joinSub
                  (argsToSub (Args.cons (bs := [])
                    (OSLF.Binding.bind (fun _ v => .var v) arg₀) .nil))
                  (fun _ v => .var v)) body₀ = _
              rw [bind_id]; congr 1; funext s v; cases s; cases v <;> rfl
            rw [hL0, hR0] at hStep0
            refine ⟨milApp (milLam body₀) arg₀, inst body₀ arg₀, ?_, ?_, hStep0⟩
            · rw [extInst_beta_lhs]
              simp only [milApp, milLam, embedExt, body₀, arg₀, embedExt_restrictExt]
            · rw [extInst_beta_rhs, embedExt_inst]
              simp only [body₀, arg₀, embedExt_restrictExt]
          · have hFIn : InSubgraph ReachFullLambda (σ ⟨0, by decide⟩) := by
              rw [extInst_appLeft_lhs] at hIn
              exact fun sym h => hIn sym (Or.inr (Or.inl h))
            have hAIn : InSubgraph ReachFullLambda (σ ⟨2, by decide⟩) := by
              rw [extInst_appLeft_lhs] at hIn
              exact fun sym h => hIn sym (Or.inr (Or.inr (Or.inl h)))
            have hP0 : instMeta σ [] (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) =
                σ ⟨0, by decide⟩ := bind_id _
            have hP1 : instMeta σ [] (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) =
                σ ⟨1, by decide⟩ := bind_id _
            obtain ⟨f₀, f₀', hf0, hf0', hStepF⟩ :=
              ih _ (List.mem_singleton.mpr rfl) (by rw [hP0]; exact hFIn)
            let a₀ := restrictExt (σ ⟨2, by decide⟩) hAIn
            let σ0 : ContextualAssignment fullLambdaSig appLeftRule.metas Γ
              | ⟨0, _⟩ => f₀
              | ⟨1, _⟩ => f₀'
              | ⟨2, _⟩ => a₀
            have hStep0 := MilHORewriteStep.apply (rules := lowerFullLambda) (r := appLeftRule)
              (by simp [lowerFullLambda]) σ0 (by
                intro p hp; simp only [List.mem_singleton] at hp; subst hp
                change MilHORewriteStep lowerFullLambda
                  (OSLF.Binding.bind (fun _ v => .var v) f₀)
                  (OSLF.Binding.bind (fun _ v => .var v) f₀')
                rw [bind_id, bind_id]; exact hStepF)
            have hL0 : instMeta σ0 [] appLeftRule.lhs = milApp f₀ a₀ :=
              congrArg₂ milApp (bind_id f₀) (bind_id a₀)
            have hR0 : instMeta σ0 [] appLeftRule.rhs = milApp f₀' a₀ :=
              congrArg₂ milApp (bind_id f₀') (bind_id a₀)
            rw [hL0, hR0] at hStep0
            refine ⟨milApp f₀ a₀, milApp f₀' a₀, ?_, ?_, hStep0⟩
            · rw [extInst_appLeft_lhs, ← hP0]
              simp only [milApp, embedExt, hf0, a₀, embedExt_restrictExt]
            · rw [extInst_appLeft_rhs, ← hP1]
              simp only [milApp, embedExt, hf0', a₀, embedExt_restrictExt]
          · have hAIn : InSubgraph ReachFullLambda (σ ⟨0, by decide⟩) := by
              rw [extInst_appRight_lhs] at hIn
              exact fun sym h => hIn sym (Or.inr (Or.inr (Or.inl h)))
            have hFIn : InSubgraph ReachFullLambda (σ ⟨2, by decide⟩) := by
              rw [extInst_appRight_lhs] at hIn
              exact fun sym h => hIn sym (Or.inr (Or.inl h))
            have hP0 : instMeta σ [] (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) =
                σ ⟨0, by decide⟩ := bind_id _
            have hP1 : instMeta σ [] (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) =
                σ ⟨1, by decide⟩ := bind_id _
            obtain ⟨a₀, a₀', ha0, ha0', hStepA⟩ :=
              ih _ (List.mem_singleton.mpr rfl) (by rw [hP0]; exact hAIn)
            let f₀ := restrictExt (σ ⟨2, by decide⟩) hFIn
            let σ0 : ContextualAssignment fullLambdaSig appRightRule.metas Γ
              | ⟨0, _⟩ => a₀
              | ⟨1, _⟩ => a₀'
              | ⟨2, _⟩ => f₀
            have hStep0 := MilHORewriteStep.apply (rules := lowerFullLambda) (r := appRightRule)
              (by simp [lowerFullLambda]) σ0 (by
                intro p hp; simp only [List.mem_singleton] at hp; subst hp
                change MilHORewriteStep lowerFullLambda
                  (OSLF.Binding.bind (fun _ v => .var v) a₀)
                  (OSLF.Binding.bind (fun _ v => .var v) a₀')
                rw [bind_id, bind_id]; exact hStepA)
            have hL0 : instMeta σ0 [] appRightRule.lhs = milApp f₀ a₀ :=
              congrArg₂ milApp (bind_id f₀) (bind_id a₀)
            have hR0 : instMeta σ0 [] appRightRule.rhs = milApp f₀ a₀' :=
              congrArg₂ milApp (bind_id f₀) (bind_id a₀')
            rw [hL0, hR0] at hStep0
            refine ⟨milApp f₀ a₀, milApp f₀ a₀', ?_, ?_, hStep0⟩
            · rw [extInst_appRight_lhs, ← hP0]
              simp only [milApp, embedExt, ha0, f₀, embedExt_restrictExt]
            · rw [extInst_appRight_rhs, ← hP1]
              simp only [milApp, embedExt, ha0', f₀, embedExt_restrictExt]
          · have hBIn : InSubgraph ReachFullLambda (σ ⟨0, by decide⟩) := by
              rw [extInst_lamBody_lhs] at hIn
              exact fun sym h => hIn sym (Or.inr (Or.inl h))
            have hP0 : instMeta σ [()]
                (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)) =
                σ ⟨0, by decide⟩ := ext_bind_joinSub_one_id Γ (σ ⟨0, by decide⟩)
            have hP1 : instMeta σ [()]
                (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil)) =
                σ ⟨1, by decide⟩ := ext_bind_joinSub_one_id Γ (σ ⟨1, by decide⟩)
            obtain ⟨b₀, b₀', hb0, hb0', hStepB⟩ :=
              ih _ (List.mem_singleton.mpr rfl) (by rw [hP0]; exact hBIn)
            let σ0 : ContextualAssignment fullLambdaSig lamBodyRule.metas Γ
              | ⟨0, _⟩ => b₀
              | ⟨1, _⟩ => b₀'
            have hStep0 := MilHORewriteStep.apply (rules := lowerFullLambda) (r := lamBodyRule)
              (by simp [lowerFullLambda]) σ0 (by
                intro p hp; simp only [List.mem_singleton] at hp; subst hp
                have hL : instMeta σ0 [()]
                    (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)) =
                    b₀ := full_bind_joinSub_one_id Γ b₀
                have hR : instMeta σ0 [()]
                    (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil)) =
                    b₀' := full_bind_joinSub_one_id Γ b₀'
                rw [hL, hR]; exact hStepB)
            have hL0 : instMeta σ0 [] lamBodyRule.lhs = milLam b₀ :=
              congrArg milLam (full_bind_joinSub_one_id Γ b₀)
            have hR0 : instMeta σ0 [] lamBodyRule.rhs = milLam b₀' :=
              congrArg milLam (full_bind_joinSub_one_id Γ b₀')
            rw [hL0, hR0] at hStep0
            refine ⟨milLam b₀, milLam b₀', ?_, ?_, hStep0⟩
            · rw [extInst_lamBody_lhs, ← hP0]
              simp only [milLam, embedExt, hb0]
            · rw [extInst_lamBody_rhs, ← hP1]
              simp only [milLam, embedExt, hb0']
    obtain ⟨v, v', hv, hv', hBack⟩ := hGen hStep (embedExt_inSubgraph (encodeFullLambda t))
    have hvEq : v = encodeFullLambda t := embedExt_injective hv
    have hv'Eq : v' = encodeFullLambda t' := embedExt_injective hv'
    rw [hvEq, hv'Eq] at hBack
    exact fullLambda_lowering_complete hBack
  · intro hSrc
    induction hSrc with
    | @beta n body arg =>
        let σ : ContextualAssignment extLambdaSig extBetaRule.metas (ctxOf n)
          | ⟨0, _⟩ => embedExt (encodeFullLambda body)
          | ⟨1, _⟩ => embedExt (encodeFullLambda arg)
        have hStep := MilHORewriteStep.apply (rules := lowerFullLambdaExt) (r := extBetaRule)
          (by simp [lowerFullLambdaExt]) σ (fun _ hp => nomatch hp)
        rw [extInst_beta_lhs, extInst_beta_rhs] at hStep
        simpa only [encodeFullLambda, milApp, milLam, embedExt, encodeFullLambda_subst0,
          embedExt_inst] using hStep
    | @appLeft n f f' a _ ih =>
        let σ : ContextualAssignment extLambdaSig extAppLeftRule.metas (ctxOf n)
          | ⟨0, _⟩ => embedExt (encodeFullLambda f)
          | ⟨1, _⟩ => embedExt (encodeFullLambda f')
          | ⟨2, _⟩ => embedExt (encodeFullLambda a)
        have hStep := MilHORewriteStep.apply (rules := lowerFullLambdaExt) (r := extAppLeftRule)
          (by simp [lowerFullLambdaExt]) σ (by
            intro p hp; simp only [List.mem_singleton] at hp; subst hp
            change MilHORewriteStep lowerFullLambdaExt
              (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨0, by decide⟩))
              (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨1, by decide⟩))
            rw [bind_id, bind_id]; exact ih)
        rw [extInst_appLeft_lhs, extInst_appLeft_rhs] at hStep
        simpa only [encodeFullLambda, milApp, embedExt] using hStep
    | @appRight n f a a' _ ih =>
        let σ : ContextualAssignment extLambdaSig extAppRightRule.metas (ctxOf n)
          | ⟨0, _⟩ => embedExt (encodeFullLambda a)
          | ⟨1, _⟩ => embedExt (encodeFullLambda a')
          | ⟨2, _⟩ => embedExt (encodeFullLambda f)
        have hStep := MilHORewriteStep.apply (rules := lowerFullLambdaExt) (r := extAppRightRule)
          (by simp [lowerFullLambdaExt]) σ (by
            intro p hp; simp only [List.mem_singleton] at hp; subst hp
            change MilHORewriteStep lowerFullLambdaExt
              (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨0, by decide⟩))
              (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨1, by decide⟩))
            rw [bind_id, bind_id]; exact ih)
        rw [extInst_appRight_lhs, extInst_appRight_rhs] at hStep
        simpa only [encodeFullLambda, milApp, embedExt] using hStep
    | @lamBody n b b' _ ih =>
        let σ : ContextualAssignment extLambdaSig extLamBodyRule.metas (ctxOf n)
          | ⟨0, _⟩ => embedExt (encodeFullLambda b)
          | ⟨1, _⟩ => embedExt (encodeFullLambda b')
        have hStep := MilHORewriteStep.apply (rules := lowerFullLambdaExt) (r := extLamBodyRule)
          (by simp [lowerFullLambdaExt]) σ (by
            intro p hp; simp only [List.mem_singleton] at hp; subst hp
            have h0 : instMeta σ [()]
                (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)) =
                σ ⟨0, by decide⟩ := ext_bind_joinSub_one_id (ctxOf n) (σ ⟨0, by decide⟩)
            have h1 : instMeta σ [()]
                (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil)) =
                σ ⟨1, by decide⟩ := ext_bind_joinSub_one_id (ctxOf n) (σ ⟨1, by decide⟩)
            rw [h0, h1]; exact ih)
        rw [extInst_lamBody_lhs, extInst_lamBody_rhs] at hStep
        simpa only [encodeFullLambda, milLam, embedExt] using hStep

/-- **End-to-End `FullLambda` Disjoint-Revision Non-Interference Modulo `=e`
(`fullLambda_disjoint_revision_invariant`)**:
Directly via `disjointSpaceTheoryRevision_preserves_steps_modEq` and
`disjointSpaceTheoryRevision_preserves_multistep_modEq`, adding BOTH a disjoint external
rewrite rule (`extPing ~> extPong`) AND a bilaterally disjoint symmetric `=e` equation
(`extTag(x) =e extPong`) outside `ReachFullLambda` leaves the exact 1-step and multi-step
rewriting-modulo-`=e` semantics of `FullLambda` 100% invariant. -/
theorem fullLambda_disjoint_revision_invariant {n : ℕ} (t t' : FullLambdaTerm n) :
    (MilHOStepModEq extSpaceTheoryWithDisjointRevisions
      (embedExt (encodeFullLambda t)) (embedExt (encodeFullLambda t')) ↔
      FullLambdaStep t t') ∧
    (Relation.ReflTransGen (MilHOStepModEq extSpaceTheoryWithDisjointRevisions)
      (embedExt (encodeFullLambda t)) (embedExt (encodeFullLambda t')) ↔
      Relation.ReflTransGen FullLambdaStep t t') := by
  have hPingDisj : HeadDisjoint ReachFullLambda extDisjointPingRule :=
    ⟨⟨(), .extPing⟩, rfl, id⟩
  have hTagBothDisj : BothHeadsDisjoint ReachFullLambda extDisjointTagEq :=
    ⟨⟨⟨(), .extTag⟩, rfl, id⟩, ⟨⟨(), .extPong⟩, rfl, id⟩⟩
  have hPremRev : ∀ r ∈ extSpaceTheoryWithDisjointRevisions.rules,
      ¬ HeadDisjoint ReachFullLambda r → PremiseClosedOn ReachFullLambda r := by
    intro r hr hND
    simp only [extSpaceTheoryWithDisjointRevisions, List.mem_append, List.mem_singleton] at hr
    rcases hr with hrBase | rfl
    · exact lowerFullLambdaExt_premiseClosed r hrBase
    · exact False.elim (hND hPingDisj)
  have hPremBase : ∀ r ∈ extBaseFullLambdaTheory.rules,
      ¬ HeadDisjoint ReachFullLambda r → PremiseClosedOn ReachFullLambda r :=
    fun r hr _ => lowerFullLambdaExt_premiseClosed r hr
  have hStepPresRev : StepPreservesSubgraph ReachFullLambda extSpaceTheoryWithDisjointRevisions.rules := by
    intro Γ s u u' hu hSt
    have hBaseSt := (disjointRevision_preserves_steps lowerFullLambdaExt_premiseClosed
      (fun e he => by simp only [List.mem_singleton] at he; subst he; exact hPingDisj) hu).mp hSt
    exact lowerFullLambdaExt_stepPreserves hu hBaseSt
  have hRuleAgree : ∀ r, ¬ HeadDisjoint ReachFullLambda r →
      (r ∈ extSpaceTheoryWithDisjointRevisions.rules ↔ r ∈ extBaseFullLambdaTheory.rules) := by
    intro r hND
    simp only [extSpaceTheoryWithDisjointRevisions, extBaseFullLambdaTheory,
      List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun heq => False.elim (hND (heq ▸ hPingDisj))), Or.inl⟩
  have hEqPresRev : ∀ eq ∈ extSpaceTheoryWithDisjointRevisions.eqAliases,
      ¬ BothHeadsDisjoint ReachFullLambda eq → EqPreservesSubgraph ReachFullLambda eq := by
    intro eq heq hND
    simp only [extSpaceTheoryWithDisjointRevisions, List.mem_singleton] at heq
    subst heq; exact False.elim (hND hTagBothDisj)
  have hEqPresBase : ∀ eq ∈ extBaseFullLambdaTheory.eqAliases,
      ¬ BothHeadsDisjoint ReachFullLambda eq → EqPreservesSubgraph ReachFullLambda eq :=
    fun _ heq _ => nomatch heq
  have hEqAgree : ∀ eq, ¬ BothHeadsDisjoint ReachFullLambda eq →
      (eq ∈ extSpaceTheoryWithDisjointRevisions.eqAliases ↔ eq ∈ extBaseFullLambdaTheory.eqAliases) := by
    intro eq hND
    simp only [extSpaceTheoryWithDisjointRevisions, extBaseFullLambdaTheory,
      List.mem_singleton, List.not_mem_nil]
    exact ⟨fun heq => False.elim (hND (heq ▸ hTagBothDisj)), False.elim⟩
  have hBaseModEqIff : ∀ {u u' : MilHOTerm extLambdaSig (ctxOf n) ()},
      InSubgraph ReachFullLambda u →
      (MilHOStepModEq extBaseFullLambdaTheory u u' ↔ MilHORewriteStep lowerFullLambdaExt u u') := by
    intro u u' hu
    constructor
    · rintro ⟨w, w', hEqL, hRw, hEqR⟩
      have h1 : u = w :=
        milHOEq_inSubgraph_disjoint (fun _ h => False.elim (List.not_mem_nil h)) hEqL (Or.inl hu)
      subst h1
      have hw' : InSubgraph ReachFullLambda w' := lowerFullLambdaExt_stepPreserves hu hRw
      have h2 : w' = u' :=
        milHOEq_inSubgraph_disjoint (fun _ h => False.elim (List.not_mem_nil h)) hEqR (Or.inl hw')
      subst h2
      exact hRw
    · intro hRw
      exact ⟨u, u', .refl u, hRw, .refl u'⟩
  have hIn : InSubgraph ReachFullLambda (embedExt (encodeFullLambda t)) :=
    embedExt_inSubgraph (encodeFullLambda t)
  constructor
  · have hMod := (disjointSpaceTheoryRevision_preserves_steps_modEq
      hPremRev hPremBase hStepPresRev lowerFullLambdaExt_stepPreserves
      hRuleAgree hEqPresRev hEqPresBase hEqAgree
      (t' := embedExt (encodeFullLambda t')) hIn).1
    exact hMod.trans ((hBaseModEqIff hIn).trans (embedExt_step_iff t t'))
  · have hMulti := disjointSpaceTheoryRevision_preserves_multistep_modEq
      hPremRev hPremBase hStepPresRev lowerFullLambdaExt_stepPreserves
      hRuleAgree hEqPresRev hEqPresBase hEqAgree
      (t' := embedExt (encodeFullLambda t')) hIn
    refine hMulti.trans ?_
    have hPresPath : ∀ {u u' : MilHOTerm extLambdaSig (ctxOf n) ()},
        Relation.ReflTransGen (MilHOStepModEq extBaseFullLambdaTheory) u u' →
        InSubgraph ReachFullLambda u → InSubgraph ReachFullLambda u' := by
      intro u u' hp hu
      induction hp with
      | refl => exact hu
      | tail _ hSt ih => exact lowerFullLambdaExt_stepPreserves ih ((hBaseModEqIff ih).mp hSt)
    constructor
    · intro hPath
      have hGen : ∀ {u u' : MilHOTerm extLambdaSig (ctxOf n) ()}
          (hp : Relation.ReflTransGen (MilHOStepModEq extBaseFullLambdaTheory) u u')
          (hu : InSubgraph ReachFullLambda u),
          Relation.ReflTransGen FullLambdaStep (decodeFullLambda (restrictExt u hu))
            (decodeFullLambda (restrictExt u' (hPresPath hp hu))) := by
        intro u u' hp
        induction hp with
        | refl => intro _; exact .refl
        | @tail b c hpB hSt ih =>
            intro hu
            have hInB : InSubgraph ReachFullLambda b := hPresPath hpB hu
            have hRwBC := (hBaseModEqIff hInB).mp hSt
            have hInC : InSubgraph ReachFullLambda c := lowerFullLambdaExt_stepPreserves hInB hRwBC
            have hStepSrc : FullLambdaStep (decodeFullLambda (restrictExt b hInB))
                (decodeFullLambda (restrictExt c hInC)) := by
              refine (embedExt_step_iff _ _).mp ?_
              rw [encode_decodeFullLambda, encode_decodeFullLambda,
                embedExt_restrictExt, embedExt_restrictExt]
              exact hRwBC
            exact (ih hu).tail hStepSrc
      have hRes := hGen hPath hIn
      simpa only [restrictExt_embedExt, decode_encodeFullLambda] using hRes
    · intro hPath
      clear hMulti
      induction hPath with
      | refl => exact .refl
      | @tail b c _ hSt ih =>
          have hRw := (embedExt_step_iff b c).mpr hSt
          exact ih.tail ((hBaseModEqIff (embedExt_inSubgraph (encodeFullLambda b))).mpr hRw)

/-- **Negative Control 1 (`interfering_revision_inside_reach_breaks_invariance`)**:
When an added directed rule's head lies INSIDE `Reach` — specifically `firstOrderOkToErrRule`
(`ok ~> err`) whose head `ok` is in `FullLambda`'s signature — step invariance FAILS: `ok` has
NO step in `lowerFullLambda` (via `Controls.neg_ok_normal_form`), yet `ok ⟶ err` fires in
`lowerFullLambda ++ [firstOrderOkToErrRule]`. -/
theorem interfering_revision_inside_reach_breaks_invariance :
    ¬ MilHORewriteStep lowerFullLambda (encodeFullLambda (.ok : FullLambdaTerm 0))
        (encodeFullLambda (.err : FullLambdaTerm 0)) ∧
    MilHORewriteStep (lowerFullLambda ++ [firstOrderOkToErrRule])
      (encodeFullLambda (.ok : FullLambdaTerm 0))
      (encodeFullLambda (.err : FullLambdaTerm 0)) := by
  refine ⟨Controls.neg_ok_normal_form.2.1 (encodeFullLambda (.err : FullLambdaTerm 0)), ?_⟩
  let σ : ContextualAssignment fullLambdaSig firstOrderOkToErrRule.metas (ctxOf 0) :=
    fun i => Fin.elim0 i
  have hStep := MilHORewriteStep.apply (rules := lowerFullLambda ++ [firstOrderOkToErrRule])
    (r := firstOrderOkToErrRule) (by simp) σ (fun _ hp => nomatch hp)
  exact hStep

/-- External directed rule `extTag(x) ~> extPong` whose `lhs` head `extTag` is strictly
outside `ReachFullLambda`. -/
abbrev extTagToPongRule : MilHORewrite extLambdaSig where
  name := "ExtTagToPong"
  metas := [([], ())]
  sort := ()
  lhs := .op (Sum.inl ExtLambdaOp.extTag)
    (.cons (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) .nil)
  rhs := .op (Sum.inl ExtLambdaOp.extPong) .nil
  premises := []

/-- One-sided-disjoint symmetric equation `extTag(x) =e ok`: `lhs` head `extTag` is outside
`ReachFullLambda`, while `rhs` head `ok` lies INSIDE `ReachFullLambda`. -/
abbrev extBadTagEqOk : MilHOEqRule extLambdaSig where
  name := "BadExtTagEqOk"
  metas := [([], ())]
  sort := ()
  lhs := .op (Sum.inl ExtLambdaOp.extTag)
    (.cons (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) .nil)
  rhs := .op (Sum.inl ExtLambdaOp.ok) .nil

/-- Space theory combining `extTag(x) ~> extPong` (`lhs` outside `ReachFullLambda`) with
`extTag(x) =e ok` (`lhs` outside `ReachFullLambda`, `rhs` inside `ReachFullLambda`). -/
def interferingEqTheory : SpaceTheory extLambdaSig where
  rules := lowerFullLambdaExt ++ [extTagToPongRule]
  eqAliases := [extBadTagEqOk]

/-- **Negative Control 2 (`interfering_eq_rhs_inside_reach_breaks_modEq`)**:
Proves why bilateral `BothHeadsDisjoint` (NOT `lhs`-only `HeadDisjoint`) is mathematically
necessary for rewriting modulo `=e`:
- `extTagToPongRule` has `lhs` head `extTag ∉ ReachFullLambda`,
- `extBadTagEqOk` ALSO has `lhs` head `extTag ∉ ReachFullLambda`, yet FAILS
  `BothHeadsDisjoint` because its `rhs` head is `ok ∈ ReachFullLambda`,
- Under the base `FullLambda` theory `extBaseFullLambdaTheory`, `ok` CANNOT step modulo `=e`
  to `extPong`,
- YET under `interferingEqTheory`, symmetry of `=e` rewrites `ok =e extTag(ok) ~> extPong`,
  firing `MilHOStepModEq interferingEqTheory extOk extPong` and breaking `FullLambda`
  invariance! -/
theorem interfering_eq_rhs_inside_reach_breaks_modEq :
    let ok0 : MilHOTerm extLambdaSig (ctxOf 0) () := embedExt (encodeFullLambda (.ok : FullLambdaTerm 0))
    let pong0 : MilHOTerm extLambdaSig (ctxOf 0) () := .op ExtLambdaOp.extPong .nil
    HeadDisjoint ReachFullLambda extTagToPongRule ∧
    (∃ sym : Sym extLambdaSig, patHeadOp extBadTagEqOk.lhs = some sym ∧ ¬ ReachFullLambda sym) ∧
    ¬ BothHeadsDisjoint ReachFullLambda extBadTagEqOk ∧
    ¬ MilHOStepModEq extBaseFullLambdaTheory ok0 pong0 ∧
    MilHOStepModEq interferingEqTheory ok0 pong0 := by
  refine ⟨⟨⟨(), .extTag⟩, rfl, id⟩, ⟨⟨(), .extTag⟩, rfl, id⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, ⟨sym, hRhs, hNot⟩⟩
    simp only [extBadTagEqOk, patHeadOp, Option.some.injEq] at hRhs
    subst hRhs
    exact hNot trivial
  · rintro ⟨w, w', hEqL, hRw, hEqR⟩
    have hOkIn : InSubgraph ReachFullLambda (embedExt (encodeFullLambda (.ok : FullLambdaTerm 0))) :=
      embedExt_inSubgraph (encodeFullLambda (.ok : FullLambdaTerm 0))
    have h1 := milHOEq_inSubgraph_disjoint (fun _ h => False.elim (List.not_mem_nil h))
      hEqL (Or.inl hOkIn)
    subst h1
    have hw'In := lowerFullLambdaExt_stepPreserves hOkIn hRw
    have h2 := milHOEq_inSubgraph_disjoint (fun _ h => False.elim (List.not_mem_nil h))
      hEqR (Or.inl hw'In)
    rw [h2] at hw'In
    exact hw'In ⟨(), .extPong⟩ (Or.inl rfl)
  · let σ : ContextualAssignment extLambdaSig extBadTagEqOk.metas (ctxOf 0) :=
      fun _ => extOk
    have hEqL : MilHOEq interferingEqTheory.eqAliases
        (embedExt (encodeFullLambda (.ok : FullLambdaTerm 0)))
        (.op ExtLambdaOp.extTag (.cons extOk .nil)) := by
      have hRule := MilHOEq.rule (eqs := interferingEqTheory.eqAliases) (eq := extBadTagEqOk)
        (by simp [interferingEqTheory]) σ
      have hLhs : instMeta σ [] extBadTagEqOk.lhs =
          .op ExtLambdaOp.extTag (.cons extOk .nil) :=
        congrArg (fun x => Term.op (S := extLambdaSig) ExtLambdaOp.extTag (Args.cons x Args.nil))
          (bind_id (extOk (Γ := ctxOf 0)))
      have hRhs : instMeta σ [] extBadTagEqOk.rhs = extOk := rfl
      rw [hLhs, hRhs] at hRule
      have hOkEq : embedExt (encodeFullLambda (.ok : FullLambdaTerm 0)) = extOk := by
        simp only [encodeFullLambda, milOk, embedExt]
      rw [hOkEq]
      exact .symm hRule
    have hStep : MilHORewriteStep (Γ := ctxOf 0) interferingEqTheory.rules
        (.op ExtLambdaOp.extTag (.cons extOk .nil))
        (.op ExtLambdaOp.extPong .nil) := by
      have hApp := MilHORewriteStep.apply (rules := interferingEqTheory.rules)
        (r := extTagToPongRule) (by simp [interferingEqTheory]) σ (fun _ hp => nomatch hp)
      have hLhs : instMeta σ [] extTagToPongRule.lhs =
          .op ExtLambdaOp.extTag (.cons extOk .nil) :=
        congrArg (fun x => Term.op (S := extLambdaSig) ExtLambdaOp.extTag (Args.cons x Args.nil))
          (bind_id (extOk (Γ := ctxOf 0)))
      have hRhs : instMeta σ [] extTagToPongRule.rhs = .op ExtLambdaOp.extPong .nil := rfl
      rwa [hLhs, hRhs] at hApp
    exact ⟨.op ExtLambdaOp.extTag (.cons extOk .nil), .op ExtLambdaOp.extPong .nil,
      hEqL, hStep, .refl _⟩

end DisjointSubgraphRevision

end Mettapedia.GSLT.LanguageDef.MeTTaILBoundaryRefinement
