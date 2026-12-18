module

public import Mettapedia.GSLT.Compilation.Correctness.TheoryMaps
public import Mettapedia.TypeTheory.TelescopeJudgment

/-!
# Telescope maps: carrying hypothetical derivations into GSLT presentations

A **telescope map** (`TMap`) maps a telescope signature (`TelescopeJudgment.TSignature`), whose
premises bind variables and assume hypotheses, into an inductive GSLT `Presentation` (`TheoryMaps`).
Hypotheses are flattened into target context representations (`Ctx`), each hypothesis use is realized
by a target derivation (`realizeHyp`, e.g. a `here`/`there` lookup chain), and each rule schema is
realized by an open derivation tree (`DerivFrom`) from its slot premises to its conclusion
(`realizeRule`).

## Key components
* **Open derivation trees (`DerivFrom`)**: proof-relevant derivation trees over a `Presentation`
  at ambient frame `B` with open premise leaves in a `Type`-valued family `P`. Unlike
  `DependentDerivations.OpenProof` (`Prop`-valued and specific to dependent judgments), `DerivFrom`
  is `Type`-valued over any inductive GSLT `Presentation`; it is the `Presentation`-level counterpart
  of `Mettapedia.Logic.TierZero.Certification.Derived`'s `Signature.Free` (for plain
  `JudgmentDerivation.Signature`s). Every closed `DerivFrom` tree yields `H.Holds`
  (`DerivFrom.holds`), every `DerivFrom` whose leaves hold yields `H.Holds`
  (`DerivFrom.holds_of_leaves`), and any `DerivFrom` tree pushes along any plain `TheoryMap H K`
  (`holds_of_derivFrom`).
* **Derivable theory maps (`DerivableTheoryMap`)**: strengthen `TheoryMap` from closed admissibility
  (`H.Holds → H.Holds`) to derivability (`DerivFrom`). Every `JudgmentMap.toTheoryMap` and
  `JudgmentMap.toImage` is derivable, and every `DerivableTheoryMap` forgets to a plain `TheoryMap`
  (`DerivableTheoryMap.toTheoryMap`).
* **Signature-level context algebras (`ContextAlgebra`, `ScopeCtx`)**: build context terms
  generically from a binding signature's own `empty` and `push` templates (not tied to any one
  object logic), with functorial transport along any `DerivedSigMor` (`ContextAlgebra.map`,
  `ScopeCtx.map`, `ScopeCtx.term_map`).
* **Core `TMap` and `TMap.Natural`**:
  - Core `TMap` carries only what generic `transport` (`TMap.transport`, `TMap.transport_holds`) and
    composition need: `Ctx`, `objCtx`, `ctxFrame`, `ctxAssign`, `openJ` (with derived `transJ`),
    `slotCtx`, `realizeHyp`, `realizeRule`.
  - `TMap.Natural` packages the naturality laws (`extraObjCtx`, `baseSlotCtx`, `dropCtx`,
    `openJ_ext`, `baseSlotCtx_transJ`, `weakenHyp`, `realizeHyp_nat`) separately, preserved under
    composition (`TMap.Natural.compDerivable`) and characterizing hypothesis weakening
    (`TMap.Natural.transport_hyp_weaken`).
* **Relation to `TheoryMaps` (`AdmissibleTMap`)**:
  - Every `DerivableTheoryMap G H` embeds as a `TMap` with `Ctx := Unit` and no assumptions
    (`DerivableTheoryMap.toTMap`); every plain `TheoryMap G H` embeds as an `AdmissibleTMap` with
    `Ctx := Unit` and no assumptions (`TheoryMap.toAdmissibleTMap`).
  - A `TMap` followed by a `DerivableTheoryMap` is a `TMap` (`TMap.compDerivable`); a `TMap`
    followed by any plain `TheoryMap` is an `AdmissibleTMap` (`TMap.compTheoryMap`).
  - Plain admissibility (`TheoryMap`) is not closed under theory extension:
    `Controls.AdmissibleNotComposable` exhibits `G = { P ⊢ Q }`, `H = ∅`, `K = { ⊢ P }` where
    `G → H` and `H → K` are plain `TheoryMap`s yet `P ⊢ Q` is not admissible in `K` (and `G → H`
    is not derivable).

## Controls (`Controls`)
* `DoublingTMap` (positive): lifts `TheoryMaps.Controls.Doubling.doubling` into `DerivableTheoryMap`
  and `TMap` (with `Ctx := Unit`), transporting `nat(twice(twice(zero)))` to
  `nat(step(step(step(step(nil)))))`.
* `HypImp` (positive): a minimal hypothetical implication telescope signature flattened into a
  context-term GSLT via `ContextAlgebra` / `ScopeCtx`, with `TMap`, `TMap.Natural`, generic
  `transport` of `⊢ A → A` and `A ⊢ B → A`, and post-composition along a `DerivableTheoryMap`.
* `AdmissibleNotComposable` (negative): `G = { P ⊢ Q }`, `H = ∅`, `K = { ⊢ P }`, proving why
  `DerivFrom` is required for local composition with arbitrary `TheoryMap`s.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps

open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity DerivedSigMor mapArities
  mapVar VarMap liftVarMap withMetas MetaOp castArgsArity rename renameArgs bind bindArgs
  weakenVar liftRen liftSub Ren Sub ContextualAssignment argsToSub)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator selfArgs instantiate
  instantiateArgs instantiate_generator instantiate_comp instantiateArgs_comp Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
  (extend copair)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.GSLT.Compilation.Correctness.TheoryMaps (JudgmentMap Admissible TheoryMap)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.TypeTheory.ParametricJudgment (Contexts Judgments PSignature)
open Mettapedia.TypeTheory.TelescopeJudgment (Weakening Sequent TSignature weakenHyps)

/-! ## Open derivation trees over a `Presentation` -/

section DerivFromSection

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}

/-- **An open derivation tree** in `H` at ambient frame `B`, with open premise leaves in `P`.
Proof-relevant (`Type`-valued) counterpart of `Presentation.Holds` with premise leaves. -/
inductive DerivFrom (H : Presentation arity) (B : Frame S) (P : Judgment arity B → Type) :
    Judgment arity B → Type where
  | prem {j : Judgment arity B} : P j → DerivFrom H B P j
  | rule (site : H.Site) (assignment : Assignment (H.rule site).frame.arity B.arity) :
      ((p : Fin (H.rule site).premises.length) →
        DerivFrom H B P (((H.rule site).premises.get p).instantiate assignment)) →
      DerivFrom H B P ((H.rule site).conclusion.instantiate assignment)

namespace DerivFrom

variable {H : Presentation arity} {B : Frame S}

/-- **Grafting (cut) of open derivation trees**: replace every premise leaf by a derivation tree. -/
def bind {P Q : Judgment arity B → Type} {j : Judgment arity B}
    (d : DerivFrom H B P j) (f : ∀ {k}, P k → DerivFrom H B Q k) : DerivFrom H B Q j :=
  match d with
  | .prem hp => f hp
  | .rule site σ prems => .rule site σ fun p => (prems p).bind f

theorem bind_prem {P Q : Judgment arity B → Type} {j : Judgment arity B}
    (hp : P j) (f : ∀ {k}, P k → DerivFrom H B Q k) :
    (DerivFrom.prem (H := H) (B := B) hp).bind f = f hp := rfl

theorem bind_rule {P Q : Judgment arity B → Type}
    (site : H.Site) (σ : Assignment (H.rule site).frame.arity B.arity)
    (prems : (p : Fin (H.rule site).premises.length) →
      DerivFrom H B P (((H.rule site).premises.get p).instantiate σ))
    (f : ∀ {k}, P k → DerivFrom H B Q k) :
    (DerivFrom.rule site σ prems).bind f = .rule site σ (fun p => (prems p).bind f) := rfl

theorem bind_assoc {P Q R : Judgment arity B → Type} {j : Judgment arity B}
    (d : DerivFrom H B P j)
    (f : ∀ {k}, P k → DerivFrom H B Q k)
    (g : ∀ {k}, Q k → DerivFrom H B R k) :
    (d.bind f).bind g = d.bind (fun hp => (f hp).bind g) := by
  induction d with
  | prem hp => rfl
  | rule site σ prems ih =>
      simp only [bind]
      congr 1
      funext p
      exact ih p

theorem bind_cast {P Q : Judgment arity B → Type} {j₁ j₂ : Judgment arity B}
    (h : j₁ = j₂) (d : DerivFrom H B P j₁) (f : ∀ {k}, P k → DerivFrom H B Q k) :
    (h ▸ d).bind f = h ▸ (d.bind f) := by
  subst h
  rfl

/-- **Soundness of open derivations**: a `DerivFrom` tree whose leaves all hold in `H`
gives `H.Holds` of its root. -/
theorem holds_of_leaves {P : Judgment arity B → Type}
    (hP : ∀ {k}, P k → H.Holds (B := B) k) {j : Judgment arity B}
    (d : DerivFrom H B P j) : H.Holds (B := B) j := by
  induction d with
  | prem hp => exact hP hp
  | rule site σ _ ih =>
      refine Presentation.Holds.rule site σ fun premise member => ?_
      obtain ⟨p, rfl⟩ := List.mem_iff_get.mp member
      exact ih p

/-- Every closed `DerivFrom` tree yields `H.Holds`. -/
theorem holds {j : Judgment arity B} (d : DerivFrom H B (fun _ => PEmpty) j) :
    H.Holds (B := B) j :=
  d.holds_of_leaves (fun hp => PEmpty.elim hp)

/-- Transporting `DerivFrom` along a map of premise families. -/
def mapPrem {P Q : Judgment arity B → Type} (f : ∀ {k}, P k → Q k) {j : Judgment arity B}
    (d : DerivFrom H B P j) : DerivFrom H B Q j :=
  d.bind (fun hp => .prem (f hp))

/-- One-step rule application from indexed premise leaves. -/
def singleRule (site : H.Site) (σ : Assignment (H.rule site).frame.arity B.arity) :
    DerivFrom H B
      (fun k => Σ p : Fin (H.rule site).premises.length,
        PLift (((H.rule site).premises.get p).instantiate σ = k))
      ((H.rule site).conclusion.instantiate σ) :=
  .rule site σ fun p => .prem ⟨p, ⟨rfl⟩⟩

end DerivFrom

end DerivFromSection

/-- **Pushing an open derivation tree along any plain `TheoryMap`**: if every leaf of
`d : DerivFrom H B P j` has its `ψ`-image derived in `K`, then `K` derives `ψ.judgment j`. -/
theorem holds_of_derivFrom {S T : Signature} {Head Head' : Type}
    {arity : Head → List (MetaArity S)} {arity' : Head' → List (MetaArity T)}
    {H : Presentation arity} {K : Presentation arity'} (ψ : TheoryMap H K)
    {B : Frame S} {P : Judgment arity B → Type}
    (hP : ∀ {k}, P k → K.Holds (B := ψ.frame B) (ψ.judgment k))
    {j : Judgment arity B} (d : DerivFrom H B P j) :
    K.Holds (B := ψ.frame B) (ψ.judgment j) := by
  induction d with
  | prem hp => exact hP hp
  | rule site σ _ ih =>
      rw [ψ.judgment_instantiate]
      refine ψ.admissible site (ψ.frame B) (ψ.assignment σ) ?_
      intro premise member
      obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨p, rfl⟩ := List.mem_iff_get.mp inside
      have h := ih p
      rw [ψ.judgment_instantiate] at h
      exact h

/-! ## Derivable theory maps -/

section DerivableTheoryMapSection

variable {S T : Signature} {Head Head' : Type}
  {arity : Head → List (MetaArity S)} {arity' : Head' → List (MetaArity T)}

/-- **A derivable theory map** from `G` to `H`: a `JudgmentMap` under which every instance
of every rule of `G` has a finite open derivation tree (`DerivFrom`) in `H` from its mapped
premises to its mapped conclusion. -/
structure DerivableTheoryMap (G : Presentation arity) (H : Presentation arity') extends
    JudgmentMap arity arity' where
  derivable : ∀ (site : G.Site) (B : Frame T)
      (σ : Assignment (toJudgmentMap.frame (G.rule site).frame).arity B.arity),
    DerivFrom H B
      (fun k => Σ p : Fin (G.rule site).premises.length,
        PLift ((toJudgmentMap.judgment ((G.rule site).premises.get p)).instantiate σ = k))
      ((toJudgmentMap.judgment (G.rule site).conclusion).instantiate σ)

namespace DerivableTheoryMap

/-- Every derivable theory map is a plain `TheoryMap`. -/
def toTheoryMap {G : Presentation arity} {H : Presentation arity'}
    (φ : DerivableTheoryMap G H) : TheoryMap G H where
  toJudgmentMap := φ.toJudgmentMap
  admissible site B σ premises := by
    refine (φ.derivable site B σ).holds_of_leaves ?_
    rintro k ⟨p, ⟨rfl⟩⟩
    exact premises _ (List.mem_map.mpr ⟨_, List.get_mem _ p, rfl⟩)

/-- Push any open derivation tree `DerivFrom G B P j` along a derivable theory map `φ : G → H`. -/
def mapDerivFrom {G : Presentation arity} {H : Presentation arity'}
    (φ : DerivableTheoryMap G H) {B : Frame S} {P : Judgment arity B → Type}
    {j : Judgment arity B} (d : DerivFrom G B P j) :
    DerivFrom H (φ.frame B) (fun k => Σ j₀ : Judgment arity B, PLift (φ.judgment j₀ = k) × P j₀)
      (φ.judgment j) :=
  match d with
  | .prem hp => .prem ⟨_, ⟨rfl⟩, hp⟩
  | .rule site σ prems =>
      (φ.judgment_instantiate σ (G.rule site).conclusion).symm ▸
        (φ.derivable site (φ.frame B) (φ.assignment σ)).bind fun ⟨p, ⟨heq⟩⟩ =>
          (heq.symm.trans (φ.judgment_instantiate σ ((G.rule site).premises.get p)).symm) ▸
            φ.mapDerivFrom (prems p)

/-- Closed `DerivFrom` trees map to closed `DerivFrom` trees. -/
def mapClosedDeriv {G : Presentation arity} {H : Presentation arity'}
    (φ : DerivableTheoryMap G H) {B : Frame S} {j : Judgment arity B}
    (d : DerivFrom G B (fun _ => PEmpty) j) :
    DerivFrom H (φ.frame B) (fun _ => PEmpty) (φ.judgment j) :=
  (φ.mapDerivFrom d).bind fun ⟨_, _, hp⟩ => PEmpty.elim hp

/-- Grafting commutes with `mapDerivFrom`. -/
theorem mapDerivFrom_bind {G : Presentation arity} {H : Presentation arity'}
    (φ : DerivableTheoryMap G H) {B : Frame S}
    {P Q : Judgment arity B → Type} {j : Judgment arity B}
    (d : DerivFrom G B P j) (f : ∀ {k}, P k → DerivFrom G B Q k) :
    φ.mapDerivFrom (d.bind f) =
      (φ.mapDerivFrom d).bind (fun ⟨_, ⟨heq⟩, hp⟩ => heq ▸ φ.mapDerivFrom (f hp)) := by
  induction d with
  | prem hp => rfl
  | rule site σ prems ih =>
      simp only [DerivFrom.bind, mapDerivFrom]
      rw [DerivFrom.bind_cast]
      congr 1
      rw [DerivFrom.bind_assoc]
      congr 1
      funext k x
      rcases x with ⟨p, ⟨hprem⟩⟩
      rw [DerivFrom.bind_cast]
      congr 1
      exact ih p

theorem mapClosedDeriv_bind {G : Presentation arity} {H : Presentation arity'}
    (φ : DerivableTheoryMap G H) {B : Frame S}
    {P : Judgment arity B → Type} {j : Judgment arity B}
    (d : DerivFrom G B P j) (f : ∀ {k}, P k → DerivFrom G B (fun _ => PEmpty) k) :
    φ.mapClosedDeriv (d.bind f) =
      (φ.mapDerivFrom d).bind (fun ⟨_, ⟨heq⟩, hp⟩ => heq ▸ φ.mapClosedDeriv (f hp)) := by
  unfold mapClosedDeriv
  rw [φ.mapDerivFrom_bind d f, DerivFrom.bind_assoc]
  congr 1
  funext k x
  rcases x with ⟨j₀, ⟨heq⟩, hp⟩
  cases heq
  rfl

end DerivableTheoryMap

def derivFrom_of_rule_eq {H : Presentation arity'} {B : Frame T}
    {r : ContextualInference arity'} (tsite : H.Site) (hrule : H.rule tsite = r)
    (σ : Assignment r.frame.arity B.arity) :
    DerivFrom H B
      (fun k => Σ p : Fin r.premises.length, PLift ((r.premises.get p).instantiate σ = k))
      (r.conclusion.instantiate σ) := by
  subst hrule
  exact DerivFrom.singleRule tsite σ

/-- Rules-to-rules: a `Presentation.Hom` from `φ.presentation G` into `H` makes `φ` a
`DerivableTheoryMap`. -/
def toDerivableTheoryMap (φ : JudgmentMap arity arity') {G : Presentation arity}
    {H : Presentation arity'} (sites : Presentation.Hom (φ.presentation G) H) :
    DerivableTheoryMap G H where
  toJudgmentMap := φ
  derivable site B σ :=
    (derivFrom_of_rule_eq (sites.map site) (sites.rule_map site) σ).mapPrem fun ⟨p, ⟨hp⟩⟩ =>
      ⟨⟨p.val, by
        have hlt := p.isLt
        simpa [JudgmentMap.presentation, JudgmentMap.inference] using hlt⟩,
        ⟨by
          rw [← hp]
          congr 1
          change φ.judgment ((G.rule site).premises.get ⟨p.val, _⟩) =
            (List.map φ.judgment (G.rule site).premises).get ⟨p.val, by simpa [JudgmentMap.presentation, JudgmentMap.inference] using p.isLt⟩
          rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]⟩⟩

/-- Every `JudgmentMap` is a `DerivableTheoryMap` onto its image presentation. -/
def toDerivableImage (φ : JudgmentMap arity arity') (G : Presentation arity) :
    DerivableTheoryMap G (φ.presentation G) :=
  toDerivableTheoryMap φ (Presentation.Hom.id _)

end DerivableTheoryMapSection

/-! ## Object-context weakening and frame helpers -/

section WeakeningHelpers

variable {S T : Signature} {Head Head' : Type}
  {arity : Head → List (MetaArity S)} {arity' : Head' → List (MetaArity T)}

/-- The identity assignment on a frame `F`. -/
def idAssign (F : Frame S) : Assignment F.arity F.arity :=
  fun name => generator F.arity name

theorem instantiateArgs_idAssign {F : Frame S} {as : List (MetaArity S)} {Γ : Ctx S}
    (args : Args (signature S F.arity) as Γ) :
    instantiateArgs (idAssign F) args = args :=
  Mettapedia.OSLF.Binding.ContextualFamily.instantiateArgs_identity args

theorem judgment_instantiate_idAssign {F : Frame S} (j : Judgment arity F) :
    j.instantiate (idAssign F) = j := by
  obtain ⟨h, ctx, args⟩ := j
  exact congrArg (Judgment.mk h ctx) (instantiateArgs_idAssign args)

/-- The empty frame (zero schematic unknowns). -/
abbrev emptyFrame (S : Signature) : Frame S := ⟨PEmpty, PEmpty.elim⟩

/-- Prepend object-context variables `Δ` to a judgment. -/
def weakenJudgment {F : Frame S} (Δ : Ctx S) (j : Judgment arity F) : Judgment arity F :=
  ⟨j.head, Δ ++ j.context, renameArgs (S := signature S F.arity) (fun _ => weakenVar Δ) j.arguments⟩

theorem weakenJudgment_nil {F : Frame S} (j : Judgment arity F) :
    weakenJudgment [] j = j := by
  obtain ⟨h, ctx, args⟩ := j
  exact congrArg (Judgment.mk h ctx) (Mettapedia.OSLF.Binding.renameArgs_id args)

theorem weakenJudgment_cons {F : Frame S} (s : S.Srt) (Δ : Ctx S) (j : Judgment arity F) :
    weakenJudgment (s :: Δ) j = weakenJudgment [s] (weakenJudgment Δ j) := by
  obtain ⟨h, ctx, args⟩ := j
  simp only [weakenJudgment, List.cons_append, List.nil_append]
  congr 1
  rw [Mettapedia.OSLF.Binding.renameArgs_comp]
  rfl

/-- Substitution into filled argument templates substitutes into their slot values. -/
theorem bindArgs_fillArgs {U : Signature} {slotArities : List (MetaArity U)} {Δ Δ' : Ctx U}
    (values : ContextualAssignment U slotArities Δ) (substitution : Sub U Δ Δ')
    {arities : List (MetaArity U)} (templates : Args (withMetas U slotArities) arities []) :
    bindArgs substitution (DerivedSigMor.fillArgs values templates) =
      DerivedSigMor.fillArgs (ContextualAssignment.mapSub substitution values) templates := by
  unfold DerivedSigMor.fillArgs
  rw [ContextualAssignment.bindArgs_instantiateArgs, ContextualAssignment.instantiateArgs_mapSub]
  have ambient : (fun sort index => bind (fun _ index' => Term.var index') (substitution sort index)) =
      substitution := funext fun sort => funext fun index =>
        Mettapedia.OSLF.Binding.bind_id (substitution sort index)
  rw [ambient, DerivedSigMor.emptySub_unique
    (fun sort index => bind substitution (DerivedSigMor.emptySub (U := U) sort index))]
  rfl

/-- Renaming filled argument templates renames their slot values. -/
theorem renameArgs_fillArgs {U : Signature} {slotArities : List (MetaArity U)} {Δ Δ' : Ctx U}
    (values : ContextualAssignment U slotArities Δ) (rho : Ren U Δ Δ')
    {arities : List (MetaArity U)} (templates : Args (withMetas U slotArities) arities []) :
    renameArgs rho (DerivedSigMor.fillArgs values templates) =
      DerivedSigMor.fillArgs (ContextualAssignment.mapRen rho values) templates := by
  rw [← ContextualAssignment.mapSub_var, ← bindArgs_fillArgs,
    Mettapedia.OSLF.Binding.bindArgs_var_eq_renameArgs]

/-- `JudgmentMap.judgment` commutes with single-binder object-context weakening. -/
theorem judgmentMap_weaken_singleton (φ : JudgmentMap arity arity') {B : Frame S}
    (s : S.Srt) (j : Judgment arity B) :
    φ.judgment (weakenJudgment [s] j) =
      weakenJudgment [φ.morphism.sortMap s] (φ.judgment j) := by
  obtain ⟨hd, ctx, args⟩ := j
  simp only [JudgmentMap.judgment, weakenJudgment, List.singleton_append]
  congr 1
  unfold DerivedSigMor.applyArgs
  rw [renameArgs_fillArgs, ← DerivedSigMor.slots_renameArgs_fun,
    φ.morphism.mapArgs_rename, φ.morphism.renameArgs_mapArgs]
  rfl

/-- `JudgmentMap.judgment` commutes with arbitrary object-context weakening. -/
theorem judgmentMap_weaken (φ : JudgmentMap arity arity') {B : Frame S}
    (Δ : Ctx S) (j : Judgment arity B) :
    φ.judgment (weakenJudgment Δ j) =
      weakenJudgment (Δ.map φ.morphism.sortMap) (φ.judgment j) := by
  induction Δ with
  | nil => simp [weakenJudgment_nil]
  | cons s Δ ih =>
      rw [weakenJudgment_cons, judgmentMap_weaken_singleton, ih, List.map_cons,
        ← weakenJudgment_cons]

/-- `JudgmentMap.frame` distributes over frame extension `extend`. -/
theorem frame_extend (φ : JudgmentMap arity arity') (B N : Frame S) :
    φ.frame (extend S B N) = extend T (φ.frame B) (φ.frame N) := by
  cases B with | mk BN Ba =>
  cases N with | mk NN Na =>
  simp only [JudgmentMap.frame, extend]
  congr 1
  funext x
  cases x <;> rfl

/-- `Judgment.instantiate` respects casts on the ambient frame. -/
theorem judgment_cast_instantiate {F F' G : Frame S} (hF : F = F')
    (σ : Assignment F'.arity G.arity) (j : Judgment arity F) :
    (cast (congrArg (Judgment arity) hF) j).instantiate σ =
      j.instantiate (cast (congrArg (fun X : Frame S => Assignment X.arity G.arity) hF.symm) σ) := by
  subst hF
  rfl

/-- `weakenJudgment` respects casts on the ambient frame. -/
theorem weakenJudgment_cast {F F' : Frame S} (hF : F = F') (Δ : Ctx S) (j : Judgment arity F) :
    weakenJudgment Δ (cast (congrArg (Judgment arity) hF) j) =
      cast (congrArg (Judgment arity) hF) (weakenJudgment Δ j) := by
  subst hF
  rfl

/-- Mapping `selfArgs` under a `DerivedSigMor` yields `selfArgs` on the mapped context. -/
theorem mapArgs_selfArgs (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S) :
    ∀ (bs : Ctx S),
      castArgsArity (T := signature T (F.mapDeclaration declaration))
        (Mettapedia.OSLF.Binding.mapFlatArity F.sortMap bs)
        (F.mapArgs declaration (mapVar F.sortMap) (selfArgs (T := signature S declaration) bs)) =
      selfArgs (T := signature T (F.mapDeclaration declaration)) (bs.map F.sortMap)
  | [] => rfl
  | s :: rest => by
      simp only [selfArgs]
      rw [F.mapArgs_flat_cons, F.mapArgs_rename]
      have htail :
          castArgsArity (T := signature T (F.mapDeclaration declaration))
            (Mettapedia.OSLF.Binding.mapFlatArity F.sortMap rest)
            (F.mapArgs declaration (Δ := (s :: rest).map F.sortMap)
              (fun r y => mapVar F.sortMap r (Var.succ (t := s) y))
              (selfArgs (T := signature S declaration) rest)) =
          renameArgs (S := signature T (F.mapDeclaration declaration))
            (Δ := (s :: rest).map F.sortMap) (fun _ i => Var.succ (t := F.sortMap s) i)
            (selfArgs (T := signature T (F.mapDeclaration declaration)) (rest.map F.sortMap)) := by
        rw [← mapArgs_selfArgs F declaration rest,
          Mettapedia.OSLF.Binding.renameArgs_castArgsArity, F.renameArgs_mapArgs]
        rfl
      exact congrArg (Args.cons (bs := []) (Term.var Var.zero)) htail

/-- Mapping a frame generator under `DerivedSigMor.mapTerm` yields the mapped frame generator. -/
theorem mapTerm_generator (F : DerivedSigMor S T) {V : Type} (declaration : V → MetaArity S)
    (v : V) :
    F.mapTerm declaration (mapVar F.sortMap) (generator declaration v) =
      generator (F.mapDeclaration declaration) v := by
  simp only [generator, DerivedSigMor.mapTerm]
  exact congrArg (Term.op (S := signature T (F.mapDeclaration declaration)) (Sum.inr (.mk v)))
    (mapArgs_selfArgs F declaration (declaration v).1)

/-- `JudgmentMap.assignment` of `copair (idAssign B) g` matches
`copair (idAssign (φ.frame B)) (φ.assignment g)` across `frame_extend`. -/
theorem assignment_copair_idAssign (φ : JudgmentMap arity arity') {B N : Frame S}
    (g : Assignment N.arity B.arity) :
    cast (congrArg (fun X : Frame T => Assignment X.arity (φ.frame B).arity) (frame_extend φ B N).symm)
      (copair T (idAssign (φ.frame B)) (φ.assignment g)) =
      φ.assignment (copair S (idAssign B) g) := by
  have hcast : ∀ {F F' : Frame T} (hF : F = F') (τ₁ : Assignment F'.arity (φ.frame B).arity)
      (τ₂ : Assignment F.arity (φ.frame B).arity),
      (∀ (x : F.Names) (x' : F'.Names), HEq x x' → HEq (τ₁ x') (τ₂ x)) →
      cast (congrArg (fun X : Frame T => Assignment X.arity (φ.frame B).arity) hF.symm) τ₁ = τ₂ := by
    intro F F' hF τ₁ τ₂ hall
    subst hF
    funext x
    exact eq_of_heq (hall x x HEq.rfl)
  refine hcast (frame_extend φ B N) _ _ ?_
  intro x x' hx
  have hxeq : x = x' := eq_of_heq hx
  subst hxeq
  cases x with
  | inl b => exact heq_of_eq (mapTerm_generator φ.morphism B.arity b).symm
  | inr n => exact HEq.rfl

/-- Cast an assignment across equal source and target frames. -/
def castAssign {F₁ F₂ G₁ G₂ : Frame S} (hF : F₁ = F₂) (hG : G₁ = G₂)
    (σ : Assignment F₁.arity G₁.arity) : Assignment F₂.arity G₂.arity :=
  cast (congrArg₂ (fun X Y : Frame S => Assignment X.arity Y.arity) hF hG) σ

theorem judgment_cast_instantiate_both {F₁ F₂ G₁ G₂ : Frame S} (hF : F₁ = F₂) (hG : G₁ = G₂)
    (σ : Assignment F₁.arity G₁.arity) (j : Judgment arity F₁) :
    (cast (congrArg (Judgment arity) hF) j).instantiate (castAssign hF hG σ) =
      cast (congrArg (Judgment arity) hG) (j.instantiate σ) := by
  subst hF hG
  rfl

end WeakeningHelpers

/-! ## Generic signature-level context algebras (`ContextAlgebra` and `ScopeCtx`) -/

section ContextAlgebraSection

/-- **A signature-level context algebra** over any binding signature `T`:
a sort for context terms, a closed `empty` context term, and a `push` operation template
built from `T`'s own syntax (with slot 0 as the existing scope and remaining slots as
`entryArity e`). -/
structure ContextAlgebra (T : Signature) where
  scopeSort : T.Srt
  empty : Term (signature T PEmpty.elim) [] scopeSort
  Entry : Type
  entryArity : Entry → List (MetaArity T)
  push : (e : Entry) →
    Term (withMetas T (([], scopeSort) :: entryArity e)) [] scopeSort

namespace ContextAlgebra

/-- Lift a closed term over `T` (empty frame) into any frame `B` and object context `Δ`. -/
def embedClosed {T : Signature} {B : Frame T} {Δ : Ctx T} {s : T.Srt}
    (t : Term (signature T PEmpty.elim) [] s) : Term (signature T B.arity) Δ s :=
  rename (S := signature T B.arity) (fun _ (v : Var [] _) => nomatch v)
    (instantiate (S := T) (source := PEmpty.elim) (target := B.arity) (fun e => PEmpty.elim e) t)

theorem rename_embedClosed {T : Signature} {B : Frame T} {Δ Δ' : Ctx T} {s : T.Srt}
    (ρ : Ren T Δ Δ') (t : Term (signature T PEmpty.elim) [] s) :
    rename (S := signature T B.arity) ρ (embedClosed (B := B) (Δ := Δ) t) =
      embedClosed (B := B) (Δ := Δ') t := by
  unfold embedClosed
  rw [Mettapedia.OSLF.Binding.rename_comp]
  congr 1
  funext _ v
  exact nomatch v

theorem mapTerm_embedClosed {S T : Signature} (F : DerivedSigMor S T) {B : Frame S}
    {Δ : Ctx S} {s : S.Srt} (t : Term (signature S PEmpty.elim) [] s) :
    F.mapTerm B.arity (mapVar F.sortMap) (embedClosed (B := B) (Δ := Δ) t) =
      embedClosed (B := ⟨B.Names, F.mapDeclaration B.arity⟩) (Δ := Δ.map F.sortMap)
        (cast (congrArg (fun d => Term (signature T d) [] (F.sortMap s))
          (funext fun e : PEmpty => PEmpty.elim e))
          (F.mapTerm PEmpty.elim (mapVar F.sortMap) t)) := by
  have hdecl : F.mapDeclaration (PEmpty.elim : PEmpty → MetaArity S) = PEmpty.elim :=
    funext fun e => PEmpty.elim e
  have hcast : ∀ {d : PEmpty → MetaArity T} (hd : d = PEmpty.elim)
      (u : Term (signature T d) [] (F.sortMap s)),
      instantiate (S := T) (source := PEmpty.elim) (target := F.mapDeclaration B.arity)
          (fun e => PEmpty.elim e)
          (cast (congrArg (fun d' => Term (signature T d') [] (F.sortMap s)) hd) u) =
        instantiate (S := T) (source := d) (target := F.mapDeclaration B.arity)
          (fun e => PEmpty.elim e) u := by
    intro d hd u
    subst hd
    rfl
  unfold embedClosed
  rw [hcast hdecl]
  have hassign : F.mapAssignment (source := PEmpty.elim) (target := B.arity)
      (fun e : PEmpty => PEmpty.elim e) = (fun e => PEmpty.elim e) :=
    funext fun e => PEmpty.elim e
  have hinst :
      instantiate (S := T) (source := F.mapDeclaration PEmpty.elim) (target := F.mapDeclaration B.arity)
          (fun e => PEmpty.elim e) (F.mapTerm PEmpty.elim (mapVar F.sortMap) t) =
        F.mapTerm B.arity (mapVar F.sortMap)
          (instantiate (S := S) (source := PEmpty.elim) (target := B.arity) (fun e => PEmpty.elim e) t) := by
    rw [← hassign, F.instantiate_mapTerm (source := PEmpty.elim) (target := B.arity) (fun e => PEmpty.elim e)]
  rw [hinst, F.rename_mapTerm, F.mapTerm_rename]
  congr 1
  funext _ v
  exact nomatch v

mutual
/-- Relabel a template `Term (withMetas U N) Ξ s` into `Term (withMetas (withMetas U M) N) Ξ s`. -/
def relabelIntoWithMetas {U : Signature} (M : List (MetaArity U)) {N : List (MetaArity U)} :
    {Ξ : Ctx U} → {s : U.Srt} → Term (withMetas U N) Ξ s →
      Term (withMetas (withMetas U M) N) Ξ s
  | _, _, .var v => .var v
  | _, _, .op (.inl f) args => .op (.inl (.inl f)) (relabelIntoWithMetasArgs M args)
  | _, _, .op (.inr (.mk i)) args =>
      .op (.inr (MetaOp.mk (S := withMetas U M) (M := N) i)) (relabelIntoWithMetasArgs M args)

def relabelIntoWithMetasArgs {U : Signature} (M : List (MetaArity U)) {N : List (MetaArity U)} :
    {as : List (MetaArity U)} → {Ξ : Ctx U} → Args (withMetas U N) as Ξ →
      Args (withMetas (withMetas U M) N) as Ξ
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (relabelIntoWithMetas M h) (relabelIntoWithMetasArgs M t)
end

/-- Index correspondence for `mapArities`. -/
def mapSlotIdx {S T : Signature} (f : S.Srt → T.Srt) {M : List (MetaArity S)}
    (i : Fin M.length) : Fin (mapArities f M).length :=
  ⟨i.val, by simp [mapArities]⟩

theorem mapArities_get {S T : Signature} (f : S.Srt → T.Srt) {M : List (MetaArity S)}
    (i : Fin M.length) :
    (mapArities f M).get (mapSlotIdx f i) = ((M.get i).1.map f, f (M.get i).2) := by
  simp [mapArities, mapSlotIdx, List.get_eq_getElem]
  rfl

mutual
/-- Map a template over `withMetas S M` along a `DerivedSigMor S T`. -/
def mapTemplate {S T : Signature} (F : DerivedSigMor S T) {M : List (MetaArity S)} :
    {Γ : Ctx S} → {Δ : Ctx T} → VarMap F.sortMap Γ Δ → {s : S.Srt} →
      Term (withMetas S M) Γ s →
        Term (withMetas T (mapArities F.sortMap M)) Δ (F.sortMap s)
  | _, _, ν, _, .var v => .var (ν _ v)
  | _, _, ν, _, .op (.inl f) args =>
      DerivedSigMor.fill (DerivedSigMor.slots (mapTemplateArgs F ν args))
        (relabelIntoWithMetas (mapArities F.sortMap M) (F.template f))
  | _, _, ν, _, .op (.inr (.mk i)) args =>
      let j := mapSlotIdx F.sortMap i
      have hj : ((mapArities F.sortMap M).get j).2 = F.sortMap (M.get i).2 :=
        congrArg Prod.snd (mapArities_get F.sortMap i)
      have har : ((mapArities F.sortMap M).get j).1.map (fun b => ([], b)) =
          mapArities F.sortMap ((M.get i).1.map (fun b => ([], b))) := by
        rw [congrArg Prod.fst (mapArities_get F.sortMap i)]
        exact (Mettapedia.OSLF.Binding.mapFlatArity F.sortMap (M.get i).1).symm
      hj ▸ .op (.inr (MetaOp.mk (M := mapArities F.sortMap M) j))
        (castArgsArity (T := withMetas T (mapArities F.sortMap M)) har.symm
          (mapTemplateArgs F ν args))

def mapTemplateArgs {S T : Signature} (F : DerivedSigMor S T) {M : List (MetaArity S)} :
    {as : List (MetaArity S)} → {Γ : Ctx S} → {Δ : Ctx T} → VarMap F.sortMap Γ Δ →
      Args (withMetas S M) as Γ →
        Args (withMetas T (mapArities F.sortMap M)) (mapArities F.sortMap as) Δ
  | _, _, _, _, .nil => .nil
  | _, _, _, ν, .cons (bs := bs) h t =>
      .cons (mapTemplate F (liftVarMap F.sortMap ν bs) h) (mapTemplateArgs F ν t)
end

/-- **Functoriality of `ContextAlgebra`** along any `DerivedSigMor S T`. -/
abbrev map {S T : Signature} (F : DerivedSigMor S T) (alg : ContextAlgebra S) : ContextAlgebra T where
  scopeSort := F.sortMap alg.scopeSort
  empty :=
    cast (congrArg (fun d => Term (signature T d) [] (F.sortMap alg.scopeSort))
      (funext fun e : PEmpty => PEmpty.elim e))
      (F.mapTerm PEmpty.elim (mapVar F.sortMap) alg.empty)
  Entry := alg.Entry
  entryArity e := mapArities F.sortMap (alg.entryArity e)
  push e := mapTemplate F (mapVar F.sortMap) (alg.push e)

end ContextAlgebra

/-- **Inductive signature-built context** over `alg : ContextAlgebra T` at ambient frame `B`:
tracks the target object context `Δ : Ctx T` and builds a concrete scope term purely from
`alg.empty`, object-variable weakening (`weaken`), and `alg.push`. -/
inductive ScopeCtx {T : Signature} (alg : ContextAlgebra T) (B : Frame T) : Ctx T → Type where
  | empty : ScopeCtx alg B []
  | weaken {Δ : Ctx T} (s : T.Srt) (c : ScopeCtx alg B Δ) : ScopeCtx alg B (s :: Δ)
  | push {Δ : Ctx T} (e : alg.Entry) (c : ScopeCtx alg B Δ)
      (args : Args (signature T B.arity) (alg.entryArity e) Δ) : ScopeCtx alg B Δ

namespace ScopeCtx

/-- Evaluate a `ScopeCtx` to its concrete scope term of sort `alg.scopeSort` in `Δ`. -/
def term {T : Signature} {alg : ContextAlgebra T} {B : Frame T} :
    {Δ : Ctx T} → ScopeCtx alg B Δ → Term (signature T B.arity) Δ alg.scopeSort
  | _, .empty => ContextAlgebra.embedClosed alg.empty
  | _, .weaken _ c => Mettapedia.OSLF.Binding.weaken c.term
  | _, .push e c args =>
      DerivedSigMor.fill (DerivedSigMor.slots (.cons c.term args))
        (DerivedSigMor.relabel B.arity (alg.push e))

/-- Map a `ScopeCtx` functorially along any `DerivedSigMor S T`. -/
def map {S T : Signature} (F : DerivedSigMor S T) {alg : ContextAlgebra S} {B : Frame S} :
    {Δ : Ctx S} → ScopeCtx alg B Δ →
      ScopeCtx (alg.map F) ⟨B.Names, F.mapDeclaration B.arity⟩ (Δ.map F.sortMap)
  | _, .empty => .empty
  | _, .weaken s c => .weaken (F.sortMap s) (c.map F)
  | _, .push e c args =>
      .push e (c.map F) (F.mapArgs B.arity (mapVar F.sortMap) args)

end ScopeCtx

/-! ### `mapTerm` commutes with `ScopeCtx.term` (`ScopeCtx.term_map`) -/

section MapTemplateCommutes

mutual
private theorem relabel_rename {U : Signature} {W : Type} (decl : W → MetaArity U)
    {M : List (MetaArity U)} {P Q : Ctx U} (ρ : Ren U P Q) :
    ∀ {s : U.Srt} (t : Term (withMetas U M) P s),
      DerivedSigMor.relabel decl (rename (S := withMetas U M) ρ t) =
        rename (S := withMetas (signature U decl) M) ρ (DerivedSigMor.relabel decl t)
  | _, .var _ => rfl
  | _, .op (.inl _) args => congrArg _ (relabelArgs_rename decl ρ args)
  | _, .op (.inr (.mk _)) args => congrArg _ (relabelArgs_rename decl ρ args)

private theorem relabelArgs_rename {U : Signature} {W : Type} (decl : W → MetaArity U)
    {M : List (MetaArity U)} {P Q : Ctx U} (ρ : Ren U P Q) :
    ∀ {as : List (MetaArity U)} (args : Args (withMetas U M) as P),
      DerivedSigMor.relabelArgs decl (renameArgs (S := withMetas U M) ρ args) =
        renameArgs (S := withMetas (signature U decl) M) ρ (DerivedSigMor.relabelArgs decl args)
  | _, .nil => rfl
  | _, .cons h tl => congrArg₂ Args.cons (relabel_rename decl _ h) (relabelArgs_rename decl ρ tl)
end

private theorem relabel_liftSub {U : Signature} {W : Type} (decl : W → MetaArity U)
    {M : List (MetaArity U)} {A B : Ctx U} (τ : Sub (withMetas U M) A B) :
    ∀ (bs : Ctx U) (r : U.Srt) (v : Var (bs ++ A) r),
      DerivedSigMor.relabel decl (liftSub τ bs r v) =
        liftSub (fun r' w => DerivedSigMor.relabel decl (τ r' w)) bs r v
  | [], _, _ => rfl
  | _ :: _, _, .zero => rfl
  | _ :: bs, r, .succ v => by
      simp only [liftSub, Mettapedia.OSLF.Binding.weaken]
      rw [relabel_rename, relabel_liftSub decl τ bs r v]

mutual
private theorem relabel_bind {U : Signature} {W : Type} (decl : W → MetaArity U)
    {M : List (MetaArity U)} {A B : Ctx U} (τ : Sub (withMetas U M) A B) :
    ∀ {s : U.Srt} (t : Term (withMetas U M) A s),
      DerivedSigMor.relabel decl (bind τ t) =
        bind (fun r v => DerivedSigMor.relabel decl (τ r v)) (DerivedSigMor.relabel decl t)
  | _, .var _ => rfl
  | _, .op (.inl _) args => congrArg _ (relabelArgs_bind decl τ args)
  | _, .op (.inr (.mk _)) args => congrArg _ (relabelArgs_bind decl τ args)

private theorem relabelArgs_bind {U : Signature} {W : Type} (decl : W → MetaArity U)
    {M : List (MetaArity U)} {A B : Ctx U} (τ : Sub (withMetas U M) A B) :
    ∀ {as : List (MetaArity U)} (args : Args (withMetas U M) as A),
      DerivedSigMor.relabelArgs decl (bindArgs τ args) =
        bindArgs (fun r v => DerivedSigMor.relabel decl (τ r v)) (DerivedSigMor.relabelArgs decl args)
  | _, .nil => rfl
  | _, .cons (bs := bs) h tl => by
      simp only [bindArgs, DerivedSigMor.relabelArgs]
      refine congrArg₂ Args.cons ?_ (relabelArgs_bind decl τ tl)
      rw [relabel_bind]
      congr 1
      funext r v
      exact relabel_liftSub decl τ bs r v
end

private theorem relabel_joinSub {U : Signature} {W : Type} (decl : W → MetaArity U)
    {M : List (MetaArity U)} :
    ∀ {bs Γ Δ : Ctx U} (σ₁ : Sub (withMetas U M) bs Δ) (σ₂ : Sub (withMetas U M) Γ Δ)
      (r : U.Srt) (v : Var (bs ++ Γ) r),
      DerivedSigMor.relabel decl (ContextualAssignment.joinSub σ₁ σ₂ r v) =
        ContextualAssignment.joinSub
          (fun r' w => DerivedSigMor.relabel decl (σ₁ r' w))
          (fun r' w => DerivedSigMor.relabel decl (σ₂ r' w)) r v
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, _, _, _, _, _, .zero => rfl
  | _ :: bs, _, _, σ₁, σ₂, r, .succ v =>
      relabel_joinSub decl (fun r' w => σ₁ r' (.succ w)) σ₂ r v

private theorem liftSub_weakenVar_eq {U : Signature} {Δ Γ : Ctx U} (val : Sub U Δ Γ) :
    ∀ (cs : Ctx U) (r : U.Srt) (v : Var Δ r),
      liftSub val cs r (weakenVar cs v) = rename (fun _ w => weakenVar cs w) (val r v)
  | [], _, v => (Mettapedia.OSLF.Binding.rename_id (val _ v)).symm
  | c :: cs, r, v => by
      simp only [weakenVar, liftSub, Mettapedia.OSLF.Binding.weaken]
      rw [liftSub_weakenVar_eq val cs r v, Mettapedia.OSLF.Binding.rename_comp]

mutual
private theorem inst_relabel_inst_relabelIntoWithMetas_goT
    {U : Signature} {W : Type} (decl : W → MetaArity U) {M N : List (MetaArity U)}
    {Θ Δ Γ₀ : Ctx U} (bodyM : ContextualAssignment (signature U decl) M Θ)
    (bodyN : ContextualAssignment (withMetas U M) N Δ)
    (ambM₀ : Sub (signature U decl) Θ Γ₀) (valM₀ : Sub (signature U decl) Δ Γ₀) :
    ∀ {Ξ Γ' Γ : Ctx U}
      (ambM : Sub (signature U decl) Θ Γ) (valM : Sub (signature U decl) Γ' Γ)
      (ambN : Sub (withMetas U M) Δ Γ') (valN : Sub (withMetas U M) Ξ Γ')
      (ambR : Sub (signature U decl) Γ₀ Γ)
      (_hamb : ∀ r v, bind ambR (ambM₀ r v) = ambM r v)
      (_hval : ∀ r v, ContextualAssignment.instantiate bodyM ambM valM
        (DerivedSigMor.relabel decl (ambN r v)) = bind ambR (valM₀ r v))
      {s : U.Srt} (t : Term (withMetas U N) Ξ s),
      ContextualAssignment.instantiate bodyM ambM valM
          (DerivedSigMor.relabel decl
            (ContextualAssignment.instantiate bodyN ambN valN
              (ContextAlgebra.relabelIntoWithMetas M t))) =
        ContextualAssignment.instantiate
          (fun i => ContextualAssignment.instantiate bodyM
            (ContextualAssignment.weakenSub (S := signature U decl) (N.get i).1 ambM₀)
            (liftSub valM₀ (N.get i).1)
            (DerivedSigMor.relabel decl (bodyN i)))
          ambR
          (fun r v => ContextualAssignment.instantiate bodyM ambM valM
            (DerivedSigMor.relabel decl (valN r v)))
          (DerivedSigMor.relabel decl t)
  | _, _, _, _, _, _, _, _, _, _, _, .var _ => rfl
  | _, _, _, ambM, valM, ambN, valN, ambR, hamb, hval, _, .op (.inl f) args =>
      congrArg (Term.op (S := signature U decl) (.inl f))
        (inst_relabel_inst_relabelIntoWithMetas_goA decl bodyM bodyN ambM₀ valM₀
          ambM valM ambN valN ambR hamb hval args)
  | _, _, _, ambM, valM, ambN, valN, ambR, hamb, hval, _, .op (.inr (.mk i)) args => by
      let body' : ContextualAssignment (signature U decl) N Γ₀ :=
        fun k => ContextualAssignment.instantiate bodyM
          (ContextualAssignment.weakenSub (S := signature U decl) (N.get k).1 ambM₀)
          (liftSub valM₀ (N.get k).1)
          (DerivedSigMor.relabel decl (bodyN k))
      simp only [ContextAlgebra.relabelIntoWithMetas, ContextualAssignment.instantiate,
        ContextualAssignment.apply, DerivedSigMor.relabel]
      rw [relabel_bind, ContextualAssignment.instantiate_bind,
        ContextualAssignment.bind_instantiate]
      have hambEq :
          (fun r v => bind (ContextualAssignment.joinSub
            (argsToSub (ContextualAssignment.instantiateArgs body' ambR
              (fun r' v' => ContextualAssignment.instantiate bodyM ambM valM
                (DerivedSigMor.relabel decl (valN r' v')))
              (DerivedSigMor.relabelArgs decl args))) ambR)
            (ContextualAssignment.weakenSub (S := signature U decl) (N.get i).1 ambM₀ r v)) = ambM := by
        funext r v
        simp only [ContextualAssignment.weakenSub, Mettapedia.OSLF.Binding.bind_rename]
        have h1 : ∀ (ps : Ctx U) (sub : Sub (signature U decl) ps _) (r' : (signature U decl).Srt) (w : Var Γ₀ r'),
            ContextualAssignment.joinSub sub ambR r' (weakenVar (S := signature U decl) ps w) = ambR r' w := by
          intro ps sub r' w
          induction ps with
          | nil => rfl
          | cons _ _ ih => exact ih (fun r₀ v₀ => sub r₀ (.succ v₀))
        have h1' : (fun (s : (signature U decl).Srt) (w : Var Γ₀ s) => ContextualAssignment.joinSub
            (argsToSub (ContextualAssignment.instantiateArgs body' ambR
              (fun r' v' => ContextualAssignment.instantiate bodyM ambM valM
                (DerivedSigMor.relabel decl (valN r' v')))
              (DerivedSigMor.relabelArgs decl args))) ambR s (weakenVar (S := signature U decl) (N.get i).1 w)) = ambR := by
          funext s w
          exact h1 (N.get i).1 _ s w
        exact (congrArg (fun f => bind f (ambM₀ r v)) h1').trans (hamb r v)
      rw [hambEq]
      congr 1
      funext r v
      rw [relabel_joinSub]
      have hjoin : ∀ {ps : Ctx U} (s₁ : Sub (withMetas (signature U decl) M) ps _)
          (s₂ : Sub (withMetas (signature U decl) M) Δ _) (r' : U.Srt) (w : Var (ps ++ Δ) r'),
          ContextualAssignment.instantiate bodyM ambM valM
              (ContextualAssignment.joinSub s₁ s₂ r' w) =
            ContextualAssignment.joinSub
              (fun r₀ v₀ => ContextualAssignment.instantiate bodyM ambM valM (s₁ r₀ v₀))
              (fun r₀ v₀ => ContextualAssignment.instantiate bodyM ambM valM (s₂ r₀ v₀)) r' w := by
        intro ps s₁ s₂ r' w
        induction ps with
        | nil => rfl
        | cons _ _ ih =>
            cases w with
            | zero => rfl
            | succ w => exact ih (fun r₀ v₀ => s₁ r₀ (.succ v₀)) w
      rw [hjoin]
      have hsub : ∀ {ps : Ctx U} (a : Args (withMetas U M) (ps.map fun b => ([], b)) _)
          (r' : U.Srt) (w : Var ps r'),
          ContextualAssignment.instantiate bodyM ambM valM
              (DerivedSigMor.relabel decl (argsToSub a r' w)) =
            argsToSub (ContextualAssignment.instantiateArgs bodyM ambM valM
              (DerivedSigMor.relabelArgs decl a)) r' w := by
        intro ps a r' w
        induction ps with
        | nil => exact nomatch w
        | cons _ _ ih =>
            cases a with
            | cons _ tl =>
                cases w with
                | zero =>
                    simp only [DerivedSigMor.relabelArgs, ContextualAssignment.instantiateArgs,
                      argsToSub, liftSub]
                    have hwk : ContextualAssignment.weakenSub (S := signature U decl) [] ambM = ambM := by
                      funext r₀ v₀
                      exact Mettapedia.OSLF.Binding.rename_id _
                    rw [hwk]
                | succ w => exact ih tl w
      have hargs := inst_relabel_inst_relabelIntoWithMetas_goA decl bodyM bodyN ambM₀ valM₀
        ambM valM ambN valN ambR hamb hval args
      have hlift : ∀ (ps : Ctx U) (sub : Sub (signature U decl) ps _)
          (r' : U.Srt) (w : Var (ps ++ Δ) r'),
          bind (ContextualAssignment.joinSub sub ambR) (liftSub valM₀ ps r' w) =
            ContextualAssignment.joinSub sub (fun r₀ v₀ => bind ambR (valM₀ r₀ v₀)) r' w := by
        intro ps sub r' w
        induction ps with
        | nil => rfl
        | cons _ _ ih =>
            cases w with
            | zero => rfl
            | succ w =>
                simp only [liftSub, Mettapedia.OSLF.Binding.weaken,
                  Mettapedia.OSLF.Binding.bind_rename]
                exact ih (fun r₀ v₀ => sub r₀ (.succ v₀)) w
      rw [hlift]
      congr 1
      · funext r' w
        rw [hsub, hargs]
      · funext r' w
        exact hval r' w

private theorem inst_relabel_inst_relabelIntoWithMetas_goA
    {U : Signature} {W : Type} (decl : W → MetaArity U) {M N : List (MetaArity U)}
    {Θ Δ Γ₀ : Ctx U} (bodyM : ContextualAssignment (signature U decl) M Θ)
    (bodyN : ContextualAssignment (withMetas U M) N Δ)
    (ambM₀ : Sub (signature U decl) Θ Γ₀) (valM₀ : Sub (signature U decl) Δ Γ₀) :
    ∀ {Ξ Γ' Γ : Ctx U}
      (ambM : Sub (signature U decl) Θ Γ) (valM : Sub (signature U decl) Γ' Γ)
      (ambN : Sub (withMetas U M) Δ Γ') (valN : Sub (withMetas U M) Ξ Γ')
      (ambR : Sub (signature U decl) Γ₀ Γ)
      (_hamb : ∀ r v, bind ambR (ambM₀ r v) = ambM r v)
      (_hval : ∀ r v, ContextualAssignment.instantiate bodyM ambM valM
        (DerivedSigMor.relabel decl (ambN r v)) = bind ambR (valM₀ r v))
      {as : List (MetaArity U)} (args : Args (withMetas U N) as Ξ),
      ContextualAssignment.instantiateArgs bodyM ambM valM
          (DerivedSigMor.relabelArgs decl
            (ContextualAssignment.instantiateArgs bodyN ambN valN
              (ContextAlgebra.relabelIntoWithMetasArgs M args))) =
        ContextualAssignment.instantiateArgs
          (fun i => ContextualAssignment.instantiate bodyM
            (ContextualAssignment.weakenSub (S := signature U decl) (N.get i).1 ambM₀)
            (liftSub valM₀ (N.get i).1)
            (DerivedSigMor.relabel decl (bodyN i)))
          ambR
          (fun r v => ContextualAssignment.instantiate bodyM ambM valM
            (DerivedSigMor.relabel decl (valN r v)))
          (DerivedSigMor.relabelArgs decl args)
  | _, _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, Γ', _, ambM, valM, ambN, valN, ambR, hamb, hval, _, .cons (bs := cs) h tl => by
      simp only [ContextAlgebra.relabelIntoWithMetasArgs, ContextualAssignment.instantiateArgs,
        DerivedSigMor.relabelArgs]
      refine congrArg₂ Args.cons ?_
        (inst_relabel_inst_relabelIntoWithMetas_goA decl bodyM bodyN ambM₀ valM₀
          ambM valM ambN valN ambR hamb hval tl)
      have hamb' : ∀ r v,
          bind (ContextualAssignment.weakenSub (S := signature U decl) cs ambR) (ambM₀ r v) =
            ContextualAssignment.weakenSub (S := signature U decl) cs ambM r v := by
        intro r v
        unfold ContextualAssignment.weakenSub
        rw [← Mettapedia.OSLF.Binding.rename_bind, hamb r v]
      have hval' : ∀ r v,
          ContextualAssignment.instantiate bodyM
            (ContextualAssignment.weakenSub (S := signature U decl) cs ambM)
            (liftSub valM cs)
            (DerivedSigMor.relabel decl
              (ContextualAssignment.weakenSub (S := withMetas U M) cs ambN r v)) =
          bind (ContextualAssignment.weakenSub (S := signature U decl) cs ambR) (valM₀ r v) := by
        intro r v
        unfold ContextualAssignment.weakenSub
        rw [relabel_rename, ContextualAssignment.instantiate_rename,
          ← Mettapedia.OSLF.Binding.rename_bind, ← hval r v,
          ContextualAssignment.rename_instantiate]
        congr 1
        funext r' w
        have hwkEq : ∀ (ds : Ctx U) (r₀ : U.Srt) (u : Var Γ' r₀),
            weakenVar (S := withMetas U M) ds u = weakenVar (S := signature U decl) ds u := by
          intro ds r₀ u
          induction ds with
          | nil => rfl
          | cons _ _ ih => exact congrArg Var.succ ih
        rw [hwkEq]
        exact liftSub_weakenVar_eq valM cs r' w
      have hstep := inst_relabel_inst_relabelIntoWithMetas_goT decl bodyM bodyN ambM₀ valM₀
        (ContextualAssignment.weakenSub (S := signature U decl) cs ambM) (liftSub valM cs)
        (ContextualAssignment.weakenSub (S := withMetas U M) cs ambN) (liftSub valN cs)
        (ContextualAssignment.weakenSub (S := signature U decl) cs ambR) hamb' hval' h
      rw [hstep]
      congr 1
      funext r v
      clear hamb' hval' hstep h
      induction cs with
      | nil =>
          have hwkNil : ContextualAssignment.weakenSub (S := signature U decl) [] ambM = ambM := by
            funext r' w
            exact Mettapedia.OSLF.Binding.rename_id (ambM r' w)
          rw [hwkNil]
          rfl
      | cons c cs ih =>
          cases v with
          | zero => rfl
          | succ v =>
              simp only [liftSub, Mettapedia.OSLF.Binding.weaken]
              rw [relabel_rename, ContextualAssignment.instantiate_rename]
              have h1 : (fun r' w => liftSub valM (c :: cs) r' (.succ w)) =
                  fun r' w => rename (fun _ x => .succ x) (liftSub valM cs r' w) := rfl
              have hwkCons : ContextualAssignment.weakenSub (S := signature U decl) (c :: cs) ambM =
                  fun r' w => rename (fun _ x => .succ x)
                    (ContextualAssignment.weakenSub (S := signature U decl) cs ambM r' w) := by
                funext r' w
                unfold ContextualAssignment.weakenSub
                rw [Mettapedia.OSLF.Binding.rename_comp]
                rfl
              rw [h1, hwkCons]
              exact (ContextualAssignment.rename_instantiate (body := bodyM)
                (ambient := ContextualAssignment.weakenSub (S := signature U decl) cs ambM)
                (valuation := liftSub valM cs)
                (rho := fun _ x => Var.succ x)
                (DerivedSigMor.relabel decl (liftSub valN cs r v))).symm.trans
                (congrArg (rename (fun _ x => Var.succ x)) (ih v))
end

private theorem slots_instantiateArgs {U : Signature} {W : Type} (decl : W → MetaArity U)
    {M : List (MetaArity U)} {Θ Δ Γ : Ctx U}
    (body : ContextualAssignment (signature U decl) M Θ)
    (amb : Sub (signature U decl) Θ Γ) (val : Sub (signature U decl) Δ Γ) :
    ∀ {as : List (MetaArity U)} (a : Args (withMetas U M) as Δ) (i : Fin as.length),
      ContextualAssignment.instantiate body
        (ContextualAssignment.weakenSub (S := signature U decl) (as.get i).1 amb)
        (liftSub val (as.get i).1)
        (DerivedSigMor.relabel decl (DerivedSigMor.slots a i)) =
      DerivedSigMor.slots
        (ContextualAssignment.instantiateArgs body amb val (DerivedSigMor.relabelArgs decl a)) i
  | [], .nil, i => Fin.elim0 i
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ tl, ⟨n + 1, h⟩ =>
      slots_instantiateArgs decl body amb val tl ⟨n, Nat.lt_of_succ_lt_succ h⟩

private theorem slots_mapArgs_get {S T : Signature} (F : DerivedSigMor S T) {V : Type}
    (decl : V → MetaArity S) {Γ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Γ Δ) :
    ∀ {M : List (MetaArity S)} (args : Args (signature S decl) M Γ) (i : Fin M.length),
      HEq (DerivedSigMor.slots (F.mapArgs decl ν args) (ContextAlgebra.mapSlotIdx F.sortMap i))
        (F.mapTerm decl (liftVarMap F.sortMap ν (M.get i).1) (DerivedSigMor.slots args i))
  | [], .nil, i => Fin.elim0 i
  | _ :: _, .cons _ _, ⟨0, _⟩ => HEq.rfl
  | _ :: _, .cons _ tl, ⟨n + 1, h⟩ =>
      slots_mapArgs_get F decl ν tl ⟨n, Nat.lt_of_succ_lt_succ h⟩

mutual
private theorem mapTerm_inst_relabel_goT {S T : Signature} (F : DerivedSigMor S T)
    {V : Type} (decl : V → MetaArity S) {M : List (MetaArity S)} {Θ : Ctx S} {Θ' : Ctx T}
    (νΘ : VarMap F.sortMap Θ Θ') (args : Args (signature S decl) M Θ) :
    ∀ {Ξ Γ : Ctx S} {Ξ' Γ' : Ctx T}
      (νΞ : VarMap F.sortMap Ξ Ξ') (νΓ : VarMap F.sortMap Γ Γ')
      (amb : Sub (signature S decl) Θ Γ) (amb' : Sub (signature T (F.mapDeclaration decl)) Θ' Γ')
      (val : Sub (signature S decl) Ξ Γ) (val' : Sub (signature T (F.mapDeclaration decl)) Ξ' Γ')
      (_hamb : ∀ r v, amb' (F.sortMap r) (νΘ r v) = F.mapTerm decl νΓ (amb r v))
      (_hval : ∀ r v, val' (F.sortMap r) (νΞ r v) = F.mapTerm decl νΓ (val r v))
      {s : S.Srt} (tmpl : Term (withMetas S M) Ξ s),
      F.mapTerm decl νΓ (ContextualAssignment.instantiate (DerivedSigMor.slots args) amb val
        (DerivedSigMor.relabel decl tmpl)) =
      ContextualAssignment.instantiate (DerivedSigMor.slots (F.mapArgs decl νΘ args)) amb' val'
        (DerivedSigMor.relabel (F.mapDeclaration decl) (ContextAlgebra.mapTemplate F νΞ tmpl))
  | _, _, _, _, _, _, _, _, _, _, _, hval, _, .var v => (hval _ v).symm
  | _, _, _, _, νΞ, νΓ, amb, amb', val, val', hamb, hval, _, .op (.inl f) targs => by
      simp only [DerivedSigMor.relabel, ContextualAssignment.instantiate, DerivedSigMor.mapTerm,
        ContextAlgebra.mapTemplate, DerivedSigMor.fill]
      rw [inst_relabel_inst_relabelIntoWithMetas_goT (F.mapDeclaration decl)
        (DerivedSigMor.slots (F.mapArgs decl νΘ args))
        (DerivedSigMor.slots (ContextAlgebra.mapTemplateArgs F νΞ targs))
        amb' val' (ambM := amb') (valM := val') (ambN := fun _ w => .var w)
        (valN := DerivedSigMor.emptySub) (ambR := fun _ w => .var w)
        (fun _ _ => Mettapedia.OSLF.Binding.bind_id _)
        (fun _ _ => (Mettapedia.OSLF.Binding.bind_id _).symm)]
      have hslots : (fun i => ContextualAssignment.instantiate
            (DerivedSigMor.slots (F.mapArgs decl νΘ args))
            (ContextualAssignment.weakenSub (S := signature T (F.mapDeclaration decl))
              ((mapArities F.sortMap (S.arity f)).get i).1 amb')
            (liftSub val' ((mapArities F.sortMap (S.arity f)).get i).1)
            (DerivedSigMor.relabel (F.mapDeclaration decl)
              (DerivedSigMor.slots (ContextAlgebra.mapTemplateArgs F νΞ targs) i))) =
          DerivedSigMor.slots (F.mapArgs decl νΓ (ContextualAssignment.instantiateArgs
            (DerivedSigMor.slots args) amb val (DerivedSigMor.relabelArgs decl targs))) := by
        funext i
        rw [mapTerm_inst_relabel_goA F decl νΘ args νΞ νΓ amb amb' val val' hamb hval targs]
        exact slots_instantiateArgs (F.mapDeclaration decl)
          (DerivedSigMor.slots (F.mapArgs decl νΘ args)) amb' val'
          (ContextAlgebra.mapTemplateArgs F νΞ targs) i
      rw [hslots]
      congr 1
      funext r v
      exact nomatch v
  | _, _, Ξ', _, νΞ, νΓ, amb, amb', val, val', hamb, hval, _, .op (.inr (.mk i)) targs => by
      simp only [DerivedSigMor.relabel, ContextualAssignment.instantiate, ContextAlgebra.mapTemplate]
      have hget := ContextAlgebra.mapArities_get F.sortMap i
      have hj : ((mapArities F.sortMap M).get (ContextAlgebra.mapSlotIdx F.sortMap i)).2 =
          F.sortMap (M.get i).2 := congrArg Prod.snd hget
      have hcast : ∀ {s₁ s₂ : T.Srt} (hs : s₁ = s₂)
          (u : Term (withMetas T (mapArities F.sortMap M)) _ s₁),
          ContextualAssignment.instantiate (DerivedSigMor.slots (F.mapArgs decl νΘ args)) amb' val'
            (DerivedSigMor.relabel (F.mapDeclaration decl) (hs ▸ u)) =
          hs ▸ ContextualAssignment.instantiate (DerivedSigMor.slots (F.mapArgs decl νΘ args))
            amb' val' (DerivedSigMor.relabel (F.mapDeclaration decl) u) := by
        intro _ _ hs _; subst hs; rfl
      rw [hcast hj]
      simp only [DerivedSigMor.relabel, ContextualAssignment.instantiate, ContextualAssignment.apply]
      have hbody := slots_mapArgs_get F decl νΘ args i
      have hps : ((mapArities F.sortMap M).get (ContextAlgebra.mapSlotIdx F.sortMap i)).1 =
          (M.get i).1.map F.sortMap := congrArg Prod.fst hget
      have hargsEq := mapTerm_inst_relabel_goA F decl νΘ args νΞ νΓ amb amb' val val' hamb hval targs
      have hjoinMap : ∀ (bs : Ctx S)
          (a : Args (signature S decl) (bs.map fun b => ([], b)) _)
          (r : S.Srt) (v : Var (bs ++ Θ) r),
          ContextualAssignment.joinSub
            (argsToSub (castArgsArity (T := signature T (F.mapDeclaration decl))
              (Mettapedia.OSLF.Binding.mapFlatArity F.sortMap bs)
              (F.mapArgs decl νΓ a))) amb'
            (F.sortMap r) (liftVarMap F.sortMap νΘ bs r v) =
          F.mapTerm decl νΓ (ContextualAssignment.joinSub (argsToSub a) amb r v) := by
        intro bs a r v
        induction bs with
        | nil => exact hamb r v
        | cons b bs ih =>
            cases a with
            | cons hd tl =>
                cases v with
                | zero => simp [ContextualAssignment.joinSub, argsToSub, liftVarMap, F.mapArgs_flat_cons]
                | succ v =>
                    simp only [ContextualAssignment.joinSub, argsToSub, liftVarMap, F.mapArgs_flat_cons]
                    exact ih tl v
      have hrelCast : ∀ {as₁ as₂ : List (MetaArity T)} (has : as₁ = as₂)
          (u : Args (withMetas T (mapArities F.sortMap M)) as₁ Ξ'),
          DerivedSigMor.relabelArgs (F.mapDeclaration decl)
              (castArgsArity (T := withMetas T (mapArities F.sortMap M)) has u) =
            castArgsArity (T := withMetas (signature T (F.mapDeclaration decl)) (mapArities F.sortMap M))
              has (DerivedSigMor.relabelArgs (F.mapDeclaration decl) u) := by
        intro _ _ has _; subst has; rfl
      have hinstCast : ∀ {as₁ as₂ : List (MetaArity T)} (has : as₁ = as₂)
          (u : Args (withMetas (signature T (F.mapDeclaration decl)) (mapArities F.sortMap M)) as₁ Ξ'),
          ContextualAssignment.instantiateArgs
            (DerivedSigMor.slots (F.mapArgs decl νΘ args)) amb' val'
            (castArgsArity (T := withMetas (signature T (F.mapDeclaration decl)) (mapArities F.sortMap M))
              has u) =
          castArgsArity (T := signature T (F.mapDeclaration decl)) has
            (ContextualAssignment.instantiateArgs
              (DerivedSigMor.slots (F.mapArgs decl νΘ args)) amb' val' u) := by
        intro _ _ has _; subst has; rfl
      have hfinal : ∀ {ps : Ctx T} {s' : T.Srt}
          (hps' : ps = (M.get i).1.map F.sortMap) (hs' : s' = F.sortMap (M.get i).2)
          (tval : Term (signature T (F.mapDeclaration decl)) (ps ++ Θ') s')
          (htval : HEq tval (F.mapTerm decl (liftVarMap F.sortMap νΘ (M.get i).1)
            (DerivedSigMor.slots args i)))
          (har' : ps.map (fun b => ([], b)) = mapArities F.sortMap ((M.get i).1.map fun b => ([], b))),
          F.mapTerm decl νΓ
            (bind (ContextualAssignment.joinSub
              (argsToSub (ContextualAssignment.instantiateArgs (DerivedSigMor.slots args) amb val
                (DerivedSigMor.relabelArgs decl targs))) amb)
              (DerivedSigMor.slots args i)) =
          hs' ▸ bind (ContextualAssignment.joinSub
            (argsToSub (ContextualAssignment.instantiateArgs
              (DerivedSigMor.slots (F.mapArgs decl νΘ args)) amb' val'
              (DerivedSigMor.relabelArgs (F.mapDeclaration decl)
                (castArgsArity (T := withMetas T (mapArities F.sortMap M)) har'.symm
          (ContextAlgebra.mapTemplateArgs F νΞ targs))))) amb')
            tval := by
        intro ps s' hps' hs' tval htval har'
        subst hps' hs'
        obtain rfl := eq_of_heq htval
        rw [hrelCast, hinstCast, ← hargsEq]
        exact F.mapTerm_bind decl (liftVarMap F.sortMap νΘ (M.get i).1) νΓ _ _
          (hjoinMap (M.get i).1 _) _
      exact hfinal hps hj _ hbody
        (by rw [hps]; exact (Mettapedia.OSLF.Binding.mapFlatArity F.sortMap (M.get i).1).symm)

private theorem mapTerm_inst_relabel_goA {S T : Signature} (F : DerivedSigMor S T)
    {V : Type} (decl : V → MetaArity S) {M : List (MetaArity S)} {Θ : Ctx S} {Θ' : Ctx T}
    (νΘ : VarMap F.sortMap Θ Θ') (args : Args (signature S decl) M Θ) :
    ∀ {Ξ Γ : Ctx S} {Ξ' Γ' : Ctx T}
      (νΞ : VarMap F.sortMap Ξ Ξ') (νΓ : VarMap F.sortMap Γ Γ')
      (amb : Sub (signature S decl) Θ Γ) (amb' : Sub (signature T (F.mapDeclaration decl)) Θ' Γ')
      (val : Sub (signature S decl) Ξ Γ) (val' : Sub (signature T (F.mapDeclaration decl)) Ξ' Γ')
      (_hamb : ∀ r v, amb' (F.sortMap r) (νΘ r v) = F.mapTerm decl νΓ (amb r v))
      (_hval : ∀ r v, val' (F.sortMap r) (νΞ r v) = F.mapTerm decl νΓ (val r v))
      {as : List (MetaArity S)} (targs : Args (withMetas S M) as Ξ),
      F.mapArgs decl νΓ (ContextualAssignment.instantiateArgs (DerivedSigMor.slots args) amb val
        (DerivedSigMor.relabelArgs decl targs)) =
      ContextualAssignment.instantiateArgs (DerivedSigMor.slots (F.mapArgs decl νΘ args)) amb' val'
        (DerivedSigMor.relabelArgs (F.mapDeclaration decl) (ContextAlgebra.mapTemplateArgs F νΞ targs))
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, Γ, _, _, νΞ, νΓ, amb, amb', val, val', hamb, hval, _, .cons (bs := bs) h tl => by
      simp only [DerivedSigMor.relabelArgs, ContextualAssignment.instantiateArgs,
        DerivedSigMor.mapArgs, ContextAlgebra.mapTemplateArgs]
      refine congrArg₂ Args.cons ?_
        (mapTerm_inst_relabel_goA F decl νΘ args νΞ νΓ amb amb' val val' hamb hval tl)
      refine mapTerm_inst_relabel_goT F decl νΘ args
        (liftVarMap F.sortMap νΞ bs) (liftVarMap F.sortMap νΓ bs)
        (ContextualAssignment.weakenSub (S := signature S decl) bs amb)
        (ContextualAssignment.weakenSub (S := signature T (F.mapDeclaration decl)) (bs.map F.sortMap) amb')
        (liftSub val bs) (liftSub val' (bs.map F.sortMap)) ?_ ?_ h
      · intro r v
        simp only [ContextualAssignment.weakenSub]
        rw [hamb r v, F.rename_mapTerm, F.mapTerm_rename]
        congr 1
        funext r' w
        have hlv : ∀ (ds : Ctx S) (r₀ : S.Srt) (u : Var Γ r₀),
            weakenVar (S := signature T (F.mapDeclaration decl)) (ds.map F.sortMap) (νΓ r₀ u) =
              liftVarMap F.sortMap νΓ ds r₀ (weakenVar (S := signature S decl) ds u) := by
          intro ds r₀ u
          induction ds with
          | nil => rfl
          | cons _ _ ih => exact congrArg Var.succ ih
        exact hlv bs r' w
      · intro r v
        exact (F.liftSub_compat decl νΞ νΓ val val' (fun r' w => hval r' w) bs r v)
end

/-- **`ScopeCtx.term` commutes with `DerivedSigMor.mapTerm`**: mapping a signature-built
context along any `DerivedSigMor` and evaluating it yields the mapped scope term. -/
theorem ScopeCtx.term_map {S T : Signature} (F : DerivedSigMor S T) {alg : ContextAlgebra S}
    {B : Frame S} :
    ∀ {Δ : Ctx S} (c : ScopeCtx alg B Δ),
      (c.map F).term = F.mapTerm B.arity (mapVar F.sortMap) c.term
  | _, .empty => (ContextAlgebra.mapTerm_embedClosed F (B := B) (Δ := []) alg.empty).symm
  | _, .weaken s c => by
      simp only [ScopeCtx.map, ScopeCtx.term, Mettapedia.OSLF.Binding.weaken]
      rw [ScopeCtx.term_map F c, F.rename_mapTerm, F.mapTerm_rename]
      rfl
  | _, .push e c args => by
      simp only [ScopeCtx.map, ScopeCtx.term, ContextAlgebra.map, DerivedSigMor.fill]
      rw [ScopeCtx.term_map F c]
      have hargs : Args.cons (bs := []) (F.mapTerm B.arity (mapVar F.sortMap) c.term)
          (F.mapArgs B.arity (mapVar F.sortMap) args) =
          F.mapArgs B.arity (mapVar F.sortMap) (Args.cons (bs := []) c.term args) := rfl
      rw [hargs]
      exact (mapTerm_inst_relabel_goT F B.arity (mapVar F.sortMap) (Args.cons (bs := []) c.term args)
        (mapVar F.sortMap) (mapVar F.sortMap) (fun _ v => .var v) (fun _ v => .var v)
        DerivedSigMor.emptySub DerivedSigMor.emptySub
        (fun _ _ => rfl) (fun _ v => nomatch v) (alg.push e)).symm

end MapTemplateCommutes

end ContextAlgebraSection

/-! ## Telescope weakening helpers and `Presentation` as a `TSignature` -/

section TelescopeHelpers

/-- Weakening inclusion into an extension by a list of binders. -/
def wkAll {C : Contexts.{0}} (W : Weakening C) :
    (Γ : C.Ctx) → (bs : List C.Binder) → C.Hom Γ (C.extAll Γ bs)
  | Γ, [] => C.id Γ
  | Γ, b :: bs => C.comp (W.wk Γ b) (wkAll W (C.ext Γ b) bs)

theorem weakenHyps_eq_map {C : Contexts.{0}} {Jd : Judgments C} (W : Weakening C) :
    ∀ {Γ : C.Ctx} (bs : List C.Binder) (Hs : List (Jd.J Γ)),
      weakenHyps W.wk bs Hs = Hs.map (Jd.act (wkAll W Γ bs))
  | Γ, [], Hs => by
      simp only [weakenHyps, wkAll]
      exact (List.map_id' _).symm.trans (List.map_congr_left fun j _ => (Jd.act_id j).symm)
  | Γ, b :: bs, Hs => by
      simp only [weakenHyps, wkAll]
      rw [weakenHyps_eq_map W bs, List.map_map]
      exact List.map_congr_left fun j _ => (Jd.act_comp (W.wk Γ b) (wkAll W (C.ext Γ b) bs) j).symm

/-- A hypothesis position weakened past a list of binders. -/
def weakenHypVar {C : Contexts.{0}} {Jd : Judgments C} (W : Weakening C)
    {Γ : C.Ctx} (bs : List C.Binder) {Hs : List (Jd.J Γ)} {j : Jd.J Γ}
    (x : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j) :
    Mettapedia.TypeTheory.TelescopeJudgment.Var (weakenHyps W.wk bs Hs)
      (Jd.act (wkAll W Γ bs) j) :=
  Mettapedia.TypeTheory.TelescopeJudgment.Var.transport (weakenHyps_eq_map W bs Hs).symm rfl
    (x.map (Jd.act (wkAll W Γ bs)))

/-- Trivial single-context category with no binders (for plain `Presentation`s). -/
def unitContexts : Contexts.{0} where
  Ctx := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  Binder := PEmpty
  ext _ b := PEmpty.elim b
  lift b _ := PEmpty.elim b
  lift_id _ b := PEmpty.elim b
  lift_comp b _ _ := PEmpty.elim b

/-- Trivial weakening on `unitContexts`. -/
def unitWeakening : Weakening unitContexts where
  wk _ b := PEmpty.elim b
  natural b _ := PEmpty.elim b

/-- Plain judgment type viewed as a `Judgments` family over `unitContexts`. -/
def flatJudgments (J : Type) : Judgments unitContexts where
  J _ := J
  act _ j := j
  act_id _ := rfl
  act_comp _ _ _ := rfl

/-- **Any `Presentation` at ambient frame `B` as a binder-free, assumption-free `TSignature`**. -/
def presentationToTSignature {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    (G : Presentation arity) (B : Frame S) :
    TSignature unitContexts (flatJudgments (Judgment arity B)) where
  Op := G.Site
  Slot site := Fin (G.rule site).premises.length
  binds _ _ := []
  Inst site _ j :=
    { assignment : Assignment (G.rule site).frame.arity B.arity //
      (G.rule site).conclusion.instantiate assignment = j }
  premise {site} {_} {_} i s := ((G.rule site).premises.get s).instantiate i.1
  instAct _ _ i := i
  premise_act _ _ _ _ := rfl
  instAct_id _ := HEq.rfl
  instAct_comp _ _ _ _ := HEq.rfl
  assumes _ _ := []
  assumes_act _ _ _ := by intros; rfl

def derivFromOfTSignatureAux {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    {G : Presentation arity} {B : Frame S} :
    {p : Sequent (flatJudgments (Judgment arity B))} →
    Derivation ((presentationToTSignature G B).signature unitWeakening.wk) p →
    p.hyps = [] →
    DerivFrom G B (fun _ => PEmpty) p.concl
  | ⟨(), [], _⟩, .node (.inl x) _, _ => nomatch x
  | ⟨(), _ :: _, _⟩, .node (.inl _) _, h => nomatch h
  | ⟨(), _, _⟩, .node (.inr ⟨site, ⟨σ, hconcl⟩⟩) prems, hnil =>
      have hconcl' : (G.rule site).conclusion.instantiate σ = _ := hconcl
      hconcl' ▸ DerivFrom.rule (H := G) (B := B) site σ fun p =>
        derivFromOfTSignatureAux (prems p) (by simpa [presentationToTSignature, hnil])

/-- Derivations of `presentationToTSignature G B` with no assumptions coincide with closed
`DerivFrom G B` trees. -/
def derivFromOfTSignature {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    {G : Presentation arity} {B : Frame S} {j : Judgment arity B}
    (d : Derivation ((presentationToTSignature G B).signature unitWeakening.wk) ⟨(), [], j⟩) :
    DerivFrom G B (fun _ => PEmpty) j :=
  derivFromOfTSignatureAux d rfl

/-- Closed `DerivFrom G B` trees embed into derivations of `presentationToTSignature G B`. -/
def tSignatureOfDerivFrom {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    {G : Presentation arity} {B : Frame S} {j : Judgment arity B}
    (d : DerivFrom G B (fun _ => PEmpty) j) :
    Derivation ((presentationToTSignature G B).signature unitWeakening.wk) ⟨(), [], j⟩ :=
  match d with
  | .prem hp => PEmpty.elim hp
  | .rule site σ prems =>
      .node (.inr ⟨site, ⟨σ, rfl⟩⟩) fun p => tSignatureOfDerivFrom (prems p)

end TelescopeHelpers

/-! ## Core `TMap`, `TMap.Natural`, and `AdmissibleTMap` -/

section TMapSection

variable {C : Contexts.{0}} {Jd : Judgments C} {σ : TSignature C Jd} {W : Weakening C}
  {T U : Signature} {Head' Head'' : Type}
  {arity' : Head' → List (MetaArity T)} {arity'' : Head'' → List (MetaArity U)}

/-- **A telescope map** from a telescope signature `(σ, W)` into an inductive GSLT presentation `H`
at ambient frame `B`. Core minimal fields needed for generic derivation `transport` and composition
with `DerivableTheoryMap` / `TheoryMap`. -/
structure TMap (σ : TSignature C Jd) (W : Weakening C)
    (H : Presentation arity') (B : Frame T) where
  /-- Context representations for `(Γ, Hs)`. -/
  Ctx : (Γ : C.Ctx) → List (Jd.J Γ) → Type
  /-- Target object context carried by a context representation. -/
  objCtx : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → Ctx Γ Hs → Mettapedia.OSLF.Binding.Ctx T
  /-- Context-hole frame (`emptyFrame T` for `Ctx := Unit`; single scope hole for `ScopeCtx`). -/
  ctxFrame : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → Ctx Γ Hs → Frame T
  /-- Concrete assignment filling `ctxFrame c` into `B` (e.g. `c.term` for `ScopeCtx`). -/
  ctxAssign : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} →
      (c : Ctx Γ Hs) → Assignment (ctxFrame c).arity B.arity
  /-- Open target judgment image with context term left in the `ctxFrame c` hole. -/
  openJ : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} →
      (c : Ctx Γ Hs) → Jd.J Γ → Judgment arity' (extend T B (ctxFrame c))
  /-- Extend a context representation along any rule slot `(o, i, s)`. -/
  slotCtx : {o : σ.Op} → {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j₀ : Jd.J Γ} →
      Ctx Γ Hs → (i : σ.Inst o j₀) → (s : σ.Slot o) →
      Ctx (C.extAll Γ (σ.binds o s))
          (σ.assumes i s ++ weakenHyps W.wk (σ.binds o s) Hs)
  /-- Realize each hypothesis position of `Hs` by a closed `DerivFrom` tree in `H`. -/
  realizeHyp : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j : Jd.J Γ} →
      (c : Ctx Γ Hs) →
      Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j →
      DerivFrom H B (fun _ => PEmpty)
        ((openJ c j).instantiate (copair T (idAssign B) (ctxAssign c)))
  /-- Realize each schema instance by an open `DerivFrom` tree from its slot premises. -/
  realizeRule : {o : σ.Op} → {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j : Jd.J Γ} →
      (c : Ctx Γ Hs) → (i : σ.Inst o j) →
      DerivFrom H B
        (fun k => Σ s : σ.Slot o,
          PLift (((openJ (slotCtx c i s) (σ.premise i s)).instantiate
            (copair T (idAssign B) (ctxAssign (slotCtx c i s)))) = k))
        ((openJ c j).instantiate (copair T (idAssign B) (ctxAssign c)))

namespace TMap

/-- The concrete target judgment of `j` under context representation `c`: instantiate
`openJ c j`'s context hole with `ctxAssign c`. -/
abbrev transJ {H : Presentation arity'} {B : Frame T} (φ : TMap σ W H B)
    {Γ : C.Ctx} {Hs : List (Jd.J Γ)} (c : φ.Ctx Γ Hs) (j : Jd.J Γ) : Judgment arity' B :=
  (φ.openJ c j).instantiate (copair T (idAssign B) (φ.ctxAssign c))

/-- **Generic derivation transport**: for every source derivation `d` of `p` and every context
representation `c` of `p`'s context, produces a closed `DerivFrom` tree in `H` concluding
`φ.transJ c p.concl`. -/
def transport {H : Presentation arity'} {B : Frame T} (φ : TMap σ W H B) :
    {p : Sequent Jd} → Derivation (σ.signature W.wk) p → (c : φ.Ctx p.vars p.hyps) →
      DerivFrom H B (fun _ => PEmpty) (φ.transJ c p.concl)
  | _, .node (.inl x) _, c => φ.realizeHyp c x
  | _, .node (.inr ⟨_, i⟩) prems, c =>
      (φ.realizeRule c i).bind fun ⟨s, ⟨heq⟩⟩ =>
        heq ▸ φ.transport (prems s) (φ.slotCtx c i s)

/-- Provability corollary of generic `transport`: `H` derives `φ.transJ c p.concl`. -/
theorem transport_holds {H : Presentation arity'} {B : Frame T} (φ : TMap σ W H B)
    {p : Sequent Jd} (d : Derivation (σ.signature W.wk) p) (c : φ.Ctx p.vars p.hyps) :
    H.Holds (B := B) (φ.transJ c p.concl) :=
  (φ.transport d c).holds

/-- **Naturality laws for a `TMap`**, packaged separately so theorems that do not need
weakening/instantiation naturality stay minimal. -/
structure Natural {H : Presentation arity'} {B : Frame T} (φ : TMap σ W H B) where
  /-- Extra target object variables introduced by slot `(o, i, s)`. -/
  extraObjCtx : {o : σ.Op} → {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j₀ : Jd.J Γ} →
      φ.Ctx Γ Hs → σ.Inst o j₀ → σ.Slot o → Mettapedia.OSLF.Binding.Ctx T
  /-- Base context at the slot's extended target object context (before pushing assumed hyps). -/
  baseSlotCtx : {o : σ.Op} → {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j₀ : Jd.J Γ} →
      φ.Ctx Γ Hs → σ.Inst o j₀ → σ.Slot o → φ.Ctx Γ Hs
  /-- Assignment replacing `slotCtx`'s context hole by the weakened context hole of `c`. -/
  dropCtx : {o : σ.Op} → {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j₀ : Jd.J Γ} →
      (c : φ.Ctx Γ Hs) → (i : σ.Inst o j₀) → (s : σ.Slot o) →
      Assignment (extend T B (φ.ctxFrame (φ.slotCtx c i s))).arity
        (extend T B (φ.ctxFrame c)).arity
  /-- Naturality of `openJ` under slot extension. -/
  openJ_ext : ∀ {o : σ.Op} {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {j₀ : Jd.J Γ}
      (c : φ.Ctx Γ Hs) (i : σ.Inst o j₀) (s : σ.Slot o) (j : Jd.J Γ),
      (φ.openJ (φ.slotCtx c i s) (Jd.act (wkAll W Γ (σ.binds o s)) j)).instantiate (dropCtx c i s) =
        weakenJudgment (extraObjCtx c i s) (φ.openJ c j)
  /-- `baseSlotCtx` acts on judgments purely by object-context weakening. -/
  baseSlotCtx_transJ : ∀ {o : σ.Op} {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {j₀ : Jd.J Γ}
      (c : φ.Ctx Γ Hs) (i : σ.Inst o j₀) (s : σ.Slot o) (j : Jd.J Γ),
      φ.transJ (baseSlotCtx c i s) j = weakenJudgment (extraObjCtx c i s) (φ.transJ c j)
  /-- Open weakening derivation carrying a hypothesis realization from `baseSlotCtx` to `slotCtx`. -/
  weakenHyp : {o : σ.Op} → {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j₀ j : Jd.J Γ} →
      (c : φ.Ctx Γ Hs) → (i : σ.Inst o j₀) → (s : σ.Slot o) →
      Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j →
      DerivFrom H B (fun k => PLift (φ.transJ (baseSlotCtx c i s) j = k))
        (φ.transJ (φ.slotCtx c i s) (Jd.act (wkAll W Γ (σ.binds o s)) j))
  /-- Non-vacuous `Type`-level naturality of `realizeHyp`: realizing a weakened hypothesis
  inside `slotCtx` equals grafting `weakenHyp` onto the realization at `baseSlotCtx`. -/
  realizeHyp_nat : ∀ {o : σ.Op} {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {j₀ j : Jd.J Γ}
      (c : φ.Ctx Γ Hs) (i : σ.Inst o j₀) (s : σ.Slot o)
      (x : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j),
      φ.realizeHyp (φ.slotCtx c i s)
          (Mettapedia.TypeTheory.TelescopeJudgment.Var.inr (weakenHypVar W (σ.binds o s) x)) =
        (weakenHyp c i s x).bind (fun ⟨h⟩ => h ▸ φ.realizeHyp (baseSlotCtx c i s) x)

/-- Naturality characterizes transporting a weakened hypothesis inside a slot. -/
theorem Natural.transport_hyp_weaken {H : Presentation arity'} {B : Frame T} {φ : TMap σ W H B}
    (nat : φ.Natural) {o : σ.Op} {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {j₀ j : Jd.J Γ}
    (c : φ.Ctx Γ Hs) (i : σ.Inst o j₀) (s : σ.Slot o)
    (x : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j) :
    φ.transport (p := ⟨C.extAll Γ (σ.binds o s),
        σ.assumes i s ++ weakenHyps W.wk (σ.binds o s) Hs,
        Jd.act (wkAll W Γ (σ.binds o s)) j⟩)
        (σ.hyp (wk := W.wk)
          (Mettapedia.TypeTheory.TelescopeJudgment.Var.inr (weakenHypVar W (σ.binds o s) x)))
        (φ.slotCtx c i s) =
      (nat.weakenHyp c i s x).bind (fun ⟨h⟩ => h ▸ φ.transport (p := ⟨Γ, Hs, j⟩)
        (σ.hyp (wk := W.wk) x) (nat.baseSlotCtx c i s)) :=
  nat.realizeHyp_nat c i s x

/-- **Composing a `TMap` with a `DerivableTheoryMap`**: a `TMap` into `H` followed by
a `DerivableTheoryMap H K` is a `TMap` into `K` at `ψ.frame B`. -/
def compDerivable {H : Presentation arity'} {K : Presentation arity''} {B : Frame T}
    (φ : TMap σ W H B) (ψ : DerivableTheoryMap H K) : TMap σ W K (ψ.frame B) where
  Ctx := φ.Ctx
  objCtx c := (φ.objCtx c).map ψ.morphism.sortMap
  ctxFrame c := ψ.frame (φ.ctxFrame c)
  ctxAssign c := ψ.assignment (φ.ctxAssign c)
  openJ c j :=
    cast (congrArg (Judgment arity'') (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)))
      (ψ.judgment (φ.openJ c j))
  slotCtx := φ.slotCtx
  realizeHyp {Γ Hs j} c x := by
    have htr :
        (cast (congrArg (Judgment arity'') (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)))
          (ψ.judgment (φ.openJ c j))).instantiate
          (copair U (idAssign (ψ.frame B)) (ψ.assignment (φ.ctxAssign c))) =
        ψ.judgment (φ.transJ c j) := by
      rw [judgment_cast_instantiate (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)),
        assignment_copair_idAssign, ← ψ.judgment_instantiate]
    exact htr.symm ▸ ψ.mapClosedDeriv (φ.realizeHyp c x)
  realizeRule {o Γ Hs j} c i := by
    have hconcl :
        (cast (congrArg (Judgment arity'') (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)))
          (ψ.judgment (φ.openJ c j))).instantiate
          (copair U (idAssign (ψ.frame B)) (ψ.assignment (φ.ctxAssign c))) =
        ψ.judgment (φ.transJ c j) := by
      rw [judgment_cast_instantiate (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)),
        assignment_copair_idAssign, ← ψ.judgment_instantiate]
    refine hconcl.symm ▸ (ψ.mapDerivFrom (φ.realizeRule c i)).mapPrem ?_
    rintro k ⟨j₀, ⟨hj₀⟩, ⟨s, ⟨hs⟩⟩⟩
    refine ⟨s, ⟨?_⟩⟩
    have hslot :
        (cast (congrArg (Judgment arity'') (frame_extend ψ.toJudgmentMap B (φ.ctxFrame (φ.slotCtx c i s))))
          (ψ.judgment (φ.openJ (φ.slotCtx c i s) (σ.premise i s)))).instantiate
          (copair U (idAssign (ψ.frame B)) (ψ.assignment (φ.ctxAssign (φ.slotCtx c i s)))) =
        ψ.judgment (φ.transJ (φ.slotCtx c i s) (σ.premise i s)) := by
      rw [judgment_cast_instantiate (frame_extend ψ.toJudgmentMap B (φ.ctxFrame (φ.slotCtx c i s))),
        assignment_copair_idAssign, ← ψ.judgment_instantiate]
    exact hslot.trans ((congrArg ψ.judgment hs).trans hj₀)

theorem compDerivable_transJ {H : Presentation arity'} {K : Presentation arity''} {B : Frame T}
    (φ : TMap σ W H B) (ψ : DerivableTheoryMap H K)
    {Γ : C.Ctx} {Hs : List (Jd.J Γ)} (c : φ.Ctx Γ Hs) (j : Jd.J Γ) :
    (φ.compDerivable ψ).transJ c j = ψ.judgment (φ.transJ c j) := by
  simp only [transJ, compDerivable]
  rw [judgment_cast_instantiate (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)),
    assignment_copair_idAssign, ← ψ.judgment_instantiate]

/-- **Generic transport commutes with post-composition along a `DerivableTheoryMap`**. -/
theorem transport_compDerivable {H : Presentation arity'} {K : Presentation arity''} {B : Frame T}
    (φ : TMap σ W H B) (ψ : DerivableTheoryMap H K) :
    ∀ {p : Sequent Jd} (d : Derivation (σ.signature W.wk) p) (c : φ.Ctx p.vars p.hyps),
      (φ.compDerivable ψ).transport d c =
        (φ.compDerivable_transJ ψ c p.concl).symm ▸ ψ.mapClosedDeriv (φ.transport d c)
  | _, .node (.inl x) _, c => rfl
  | _, .node (.inr ⟨o, i⟩) prems, c => by
      change (((φ.compDerivable_transJ ψ c _).symm ▸
        (ψ.mapDerivFrom (φ.realizeRule c i)).mapPrem
          (Q := fun k => Σ s : σ.Slot o, PLift ((φ.compDerivable ψ).transJ (φ.slotCtx c i s) (σ.premise i s) = k))
          (fun {k} (x : Σ j₀ : Judgment arity' B,
              PLift (ψ.judgment j₀ = k) ×
                Σ s : σ.Slot o, PLift (φ.transJ (φ.slotCtx c i s) (σ.premise i s) = j₀)) =>
            match x with
            | Sigma.mk _ (PLift.up hj₀, Sigma.mk s (PLift.up hs)) =>
                Sigma.mk s (PLift.up ((φ.compDerivable_transJ ψ (φ.slotCtx c i s) (σ.premise i s)).trans
                  ((congrArg ψ.judgment hs).trans hj₀))))).bind
        fun {_k} y => match y with
          | Sigma.mk s (PLift.up heq) => heq ▸ (φ.compDerivable ψ).transport (prems s) (φ.slotCtx c i s)) =
        (φ.compDerivable_transJ ψ c _).symm ▸
          ψ.mapClosedDeriv ((φ.realizeRule c i).bind fun {_k} y => match y with
            | Sigma.mk s (PLift.up heq) => heq ▸ φ.transport (prems s) (φ.slotCtx c i s))
      rw [DerivFrom.bind_cast, ψ.mapClosedDeriv_bind]
      congr 1
      simp only [DerivFrom.mapPrem, DerivFrom.bind_assoc]
      congr 1
      funext k x
      rcases x with ⟨j₀, h1, s, h2⟩
      rcases h1 with ⟨rfl⟩
      rcases h2 with ⟨rfl⟩
      simp only [DerivFrom.bind_prem]
      rw [φ.transport_compDerivable ψ (prems s) (φ.slotCtx c i s)]
      have hcast2 : ∀ {j₁ j₂ : Judgment arity'' (ψ.frame B)} (h : j₁ = j₂)
          (d : DerivFrom K (ψ.frame B) (fun _ => PEmpty) j₂),
          h ▸ (h.symm ▸ d) = d := by
        intro _ _ h _; subst h; rfl
      exact hcast2 _ _

theorem compDerivable_openJ_ext {H : Presentation arity'} {K : Presentation arity''}
    {B : Frame T} {φ : TMap σ W H B} (nat : φ.Natural) (ψ : DerivableTheoryMap H K)
    {o : σ.Op} {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {j₀ : Jd.J Γ}
    (c : φ.Ctx Γ Hs) (i : σ.Inst o j₀) (s : σ.Slot o) (j : Jd.J Γ) :
    (cast (congrArg (Judgment arity'') (frame_extend ψ.toJudgmentMap B (φ.ctxFrame (φ.slotCtx c i s))))
      (ψ.judgment (φ.openJ (φ.slotCtx c i s) (Jd.act (wkAll W Γ (σ.binds o s)) j)))).instantiate
      (castAssign (frame_extend ψ.toJudgmentMap B (φ.ctxFrame (φ.slotCtx c i s)))
        (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c))
        (ψ.assignment (nat.dropCtx c i s))) =
      weakenJudgment ((nat.extraObjCtx c i s).map ψ.morphism.sortMap)
        (cast (congrArg (Judgment arity'') (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)))
          (ψ.judgment (φ.openJ c j))) := by
  rw [judgment_cast_instantiate_both, ← ψ.judgment_instantiate, nat.openJ_ext,
    judgmentMap_weaken, weakenJudgment_cast (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c))]

theorem compDerivable_baseSlotCtx_transJ {H : Presentation arity'} {K : Presentation arity''}
    {B : Frame T} {φ : TMap σ W H B} (nat : φ.Natural) (ψ : DerivableTheoryMap H K)
    {o : σ.Op} {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {j₀ : Jd.J Γ}
    (c : φ.Ctx Γ Hs) (i : σ.Inst o j₀) (s : σ.Slot o) (j : Jd.J Γ) :
    (φ.compDerivable ψ).transJ (nat.baseSlotCtx c i s) j =
      weakenJudgment ((nat.extraObjCtx c i s).map ψ.morphism.sortMap)
        ((φ.compDerivable ψ).transJ c j) := by
  rw [φ.compDerivable_transJ ψ (nat.baseSlotCtx c i s) j, φ.compDerivable_transJ ψ c j,
    nat.baseSlotCtx_transJ, judgmentMap_weaken]

theorem compDerivable_realizeHyp_nat {H : Presentation arity'} {K : Presentation arity''}
    {B : Frame T} {φ : TMap σ W H B} (nat : φ.Natural) (ψ : DerivableTheoryMap H K)
    {o : σ.Op} {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {j₀ j : Jd.J Γ}
    (c : φ.Ctx Γ Hs) (i : σ.Inst o j₀) (s : σ.Slot o)
    (x : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j) :
    ((φ.compDerivable_transJ ψ (φ.slotCtx c i s) (Jd.act (wkAll W Γ (σ.binds o s)) j)).symm ▸
      ψ.mapClosedDeriv (φ.realizeHyp (φ.slotCtx c i s)
        (Mettapedia.TypeTheory.TelescopeJudgment.Var.inr (weakenHypVar W (σ.binds o s) x)))) =
    (((φ.compDerivable_transJ ψ (φ.slotCtx c i s) (Jd.act (wkAll W Γ (σ.binds o s)) j)).symm ▸
      (ψ.mapDerivFrom (nat.weakenHyp c i s x)).mapPrem
        (Q := fun k => PLift ((φ.compDerivable ψ).transJ (nat.baseSlotCtx c i s) j = k))
        (fun {k} (y : Σ j₁ : Judgment arity' B,
            PLift (ψ.judgment j₁ = k) × PLift (φ.transJ (nat.baseSlotCtx c i s) j = j₁)) =>
          match y with
          | Sigma.mk _j₁ (PLift.up hj₁, PLift.up heq) =>
              PLift.up ((φ.compDerivable_transJ ψ (nat.baseSlotCtx c i s) j).trans
                ((congrArg ψ.judgment heq).trans hj₁)))).bind
      fun {_k} y =>
        match y with
        | PLift.up h =>
            h ▸ ((φ.compDerivable_transJ ψ (nat.baseSlotCtx c i s) j).symm ▸
              ψ.mapClosedDeriv (φ.realizeHyp (nat.baseSlotCtx c i s) x))) := by
  have hnat := congrArg ψ.mapClosedDeriv (nat.realizeHyp_nat c i s x)
  rw [ψ.mapClosedDeriv_bind] at hnat
  rw [hnat, DerivFrom.bind_cast]
  congr 1
  simp only [DerivFrom.mapPrem, DerivFrom.bind_assoc]
  congr 1
  funext k y
  rcases y with ⟨j₁, h1, h2⟩
  rcases h1 with ⟨rfl⟩
  rcases h2 with ⟨rfl⟩
  simp only [DerivFrom.bind_prem]
  have hcast2 : ∀ {j₁ j₂ : Judgment arity'' (ψ.frame B)} (h : j₁ = j₂)
      (d : DerivFrom K (ψ.frame B) (fun _ => PEmpty) j₂),
      h ▸ (h.symm ▸ d) = d := by
    intro _ _ h _; subst h; rfl
  exact (hcast2 _ _).symm

/-- **`TMap.Natural` is preserved under composition with any `DerivableTheoryMap`**. -/
def Natural.compDerivable {H : Presentation arity'} {K : Presentation arity''} {B : Frame T}
    {φ : TMap σ W H B} (nat : φ.Natural) (ψ : DerivableTheoryMap H K) :
    (φ.compDerivable ψ).Natural where
  extraObjCtx c i s := (nat.extraObjCtx c i s).map ψ.morphism.sortMap
  baseSlotCtx := nat.baseSlotCtx
  dropCtx c i s :=
    castAssign (frame_extend ψ.toJudgmentMap B (φ.ctxFrame (φ.slotCtx c i s)))
      (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c))
      (ψ.assignment (nat.dropCtx c i s))
  openJ_ext c i s j := compDerivable_openJ_ext nat ψ c i s j
  baseSlotCtx_transJ c i s j := compDerivable_baseSlotCtx_transJ nat ψ c i s j
  weakenHyp {o Γ _Hs _j₀ j} c i s x :=
    (φ.compDerivable_transJ ψ (φ.slotCtx c i s) (Jd.act (wkAll W Γ (σ.binds o s)) j)).symm ▸
      (ψ.mapDerivFrom (nat.weakenHyp c i s x)).mapPrem
        (Q := fun k => PLift ((φ.compDerivable ψ).transJ (nat.baseSlotCtx c i s) j = k))
        fun {k} (y : Σ j₁ : Judgment arity' B,
            PLift (ψ.judgment j₁ = k) × PLift (φ.transJ (nat.baseSlotCtx c i s) j = j₁)) =>
          match y with
          | Sigma.mk _j₁ (PLift.up hj₁, PLift.up heq) =>
              PLift.up ((φ.compDerivable_transJ ψ (nat.baseSlotCtx c i s) j).trans
                ((congrArg ψ.judgment heq).trans hj₁))
  realizeHyp_nat c i s x := compDerivable_realizeHyp_nat nat ψ c i s x

end TMap

/-! ## `AdmissibleTMap` and embeddings of `TheoryMap` / `DerivableTheoryMap` -/

/-- **An admissible telescope map**: `H.Holds` (`Prop`-valued) relaxation of `TMap`, used to
embed existing admissibility-based `TheoryMap`s (with `Ctx := Unit`) and to receive
post-composition of any `TMap` by an arbitrary plain `TheoryMap`. -/
structure AdmissibleTMap (σ : TSignature C Jd) (W : Weakening C)
    (H : Presentation arity') (B : Frame T) where
  Ctx : (Γ : C.Ctx) → List (Jd.J Γ) → Type
  objCtx : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → Ctx Γ Hs → Mettapedia.OSLF.Binding.Ctx T
  ctxFrame : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → Ctx Γ Hs → Frame T
  ctxAssign : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} →
      (c : Ctx Γ Hs) → Assignment (ctxFrame c).arity B.arity
  openJ : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} →
      (c : Ctx Γ Hs) → Jd.J Γ → Judgment arity' (extend T B (ctxFrame c))
  slotCtx : {o : σ.Op} → {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j₀ : Jd.J Γ} →
      Ctx Γ Hs → (i : σ.Inst o j₀) → (s : σ.Slot o) →
      Ctx (C.extAll Γ (σ.binds o s))
          (σ.assumes i s ++ weakenHyps W.wk (σ.binds o s) Hs)
  realizeHyp : {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j : Jd.J Γ} →
      (c : Ctx Γ Hs) →
      Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j →
      H.Holds (B := B) ((openJ c j).instantiate (copair T (idAssign B) (ctxAssign c)))
  realizeRule : {o : σ.Op} → {Γ : C.Ctx} → {Hs : List (Jd.J Γ)} → {j : Jd.J Γ} →
      (c : Ctx Γ Hs) → (i : σ.Inst o j) →
      (∀ s : σ.Slot o,
        H.Holds (B := B) ((openJ (slotCtx c i s) (σ.premise i s)).instantiate
          (copair T (idAssign B) (ctxAssign (slotCtx c i s))))) →
      H.Holds (B := B) ((openJ c j).instantiate (copair T (idAssign B) (ctxAssign c)))

namespace AdmissibleTMap

def transJ {H : Presentation arity'} {B : Frame T} (φ : AdmissibleTMap σ W H B)
    {Γ : C.Ctx} {Hs : List (Jd.J Γ)} (c : φ.Ctx Γ Hs) (j : Jd.J Γ) : Judgment arity' B :=
  (φ.openJ c j).instantiate (copair T (idAssign B) (φ.ctxAssign c))

/-- Generic transport for `AdmissibleTMap` into `H.Holds`. -/
theorem transport {H : Presentation arity'} {B : Frame T} (φ : AdmissibleTMap σ W H B) :
    ∀ {p : Sequent Jd} (_ : Derivation (σ.signature W.wk) p) (c : φ.Ctx p.vars p.hyps),
      H.Holds (B := B) (φ.transJ c p.concl)
  | _, .node (.inl x) _, c => φ.realizeHyp c x
  | _, .node (.inr ⟨_, i⟩) prems, c =>
      φ.realizeRule c i fun s => φ.transport (prems s) (φ.slotCtx c i s)

end AdmissibleTMap

/-- Every `TMap` forgets to an `AdmissibleTMap`. -/
def TMap.toAdmissible {H : Presentation arity'} {B : Frame T} (φ : TMap σ W H B) :
    AdmissibleTMap σ W H B where
  Ctx := φ.Ctx
  objCtx := φ.objCtx
  ctxFrame := φ.ctxFrame
  ctxAssign := φ.ctxAssign
  openJ := φ.openJ
  slotCtx := φ.slotCtx
  realizeHyp c x := (φ.realizeHyp c x).holds
  realizeRule c i prems := (φ.realizeRule c i).holds_of_leaves fun ⟨s, ⟨heq⟩⟩ => heq ▸ prems s

/-- **A `TMap` followed by ANY plain `TheoryMap H K` is an `AdmissibleTMap` into `K`**,
proved via `holds_of_derivFrom`. -/
def TMap.compTheoryMap {H : Presentation arity'} {K : Presentation arity''} {B : Frame T}
    (φ : TMap σ W H B) (ψ : TheoryMap H K) : AdmissibleTMap σ W K (ψ.frame B) where
  Ctx := φ.Ctx
  objCtx c := (φ.objCtx c).map ψ.morphism.sortMap
  ctxFrame c := ψ.frame (φ.ctxFrame c)
  ctxAssign c := ψ.assignment (φ.ctxAssign c)
  openJ c j :=
    cast (congrArg (Judgment arity'') (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)))
      (ψ.judgment (φ.openJ c j))
  slotCtx := φ.slotCtx
  realizeHyp c x := by
    rw [judgment_cast_instantiate (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)),
      assignment_copair_idAssign, ← ψ.judgment_instantiate]
    exact ψ.holds (φ.realizeHyp c x).holds
  realizeRule c i prems := by
    rw [judgment_cast_instantiate (frame_extend ψ.toJudgmentMap B (φ.ctxFrame c)),
      assignment_copair_idAssign, ← ψ.judgment_instantiate]
    refine holds_of_derivFrom ψ ?_ (φ.realizeRule c i)
    rintro k ⟨s, ⟨rfl⟩⟩
    have h := prems s
    rw [judgment_cast_instantiate (frame_extend ψ.toJudgmentMap B (φ.ctxFrame (φ.slotCtx c i s))),
      assignment_copair_idAssign, ← ψ.judgment_instantiate] at h
    exact h

end TMapSection

/-! ## Embedding plain `DerivableTheoryMap` and `TheoryMap` with `Ctx := Unit` -/

section PlainEmbeddings

variable {S T : Signature} {Head Head' : Type}
  {arity : Head → List (MetaArity S)} {arity' : Head' → List (MetaArity T)}

/-- Lift a judgment over `B` into `extend T B (emptyFrame T)`. -/
def liftEmptyFrame {B : Frame T} (j : Judgment arity' B) :
    Judgment arity' (extend T B (emptyFrame T)) :=
  j.instantiate (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.weakenNames
    T B (emptyFrame T))

theorem instantiate_liftEmptyFrame {B : Frame T} (j : Judgment arity' B) :
    (liftEmptyFrame j).instantiate (copair T (idAssign B) (fun e => PEmpty.elim e)) = j := by
  unfold liftEmptyFrame
  obtain ⟨hd, ctx, args⟩ := j
  simp only [Judgment.instantiate]
  congr 1
  rw [instantiateArgs_comp]
  have hid : (fun name => instantiate (copair T (N := emptyFrame T) (idAssign B) (fun e => PEmpty.elim e))
      (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.weakenNames
        T B (emptyFrame T) name)) = idAssign B := by
    funext name
    exact instantiate_generator (copair T (N := emptyFrame T) (idAssign B) (fun e => PEmpty.elim e)) (.inl name)
  rw [hid]
  exact instantiateArgs_idAssign args

/-- Context family for assumption-free `Presentation`s: `Unit` at `[]`, empty otherwise. -/
def emptyOnlyCtx {J : Type} : Unit → List J → Type
  | (), [] => Unit
  | (), _ :: _ => PEmpty

/-- **Every `DerivableTheoryMap G H` embeds as a `TMap`** with `Ctx := Unit` at empty
assumptions and no assumptions. -/
def DerivableTheoryMap.toTMap {G : Presentation arity} {H : Presentation arity'}
    (φ : DerivableTheoryMap G H) (B : Frame S) :
    TMap (presentationToTSignature G B) unitWeakening H (φ.frame B) where
  Ctx := emptyOnlyCtx
  objCtx _ := []
  ctxFrame _ := emptyFrame T
  ctxAssign _ e := PEmpty.elim e
  openJ _ j := liftEmptyFrame (φ.judgment j)
  slotCtx c _ _ := c
  realizeHyp {Γ Hs j} c x := by
    cases Hs with
    | nil => exact nomatch x
    | cons _ _ => exact PEmpty.elim c
  realizeRule {site Γ Hs j} c i := by
    dsimp only [presentationToTSignature] at *
    cases Hs with
    | cons _ _ => exact PEmpty.elim c
    | nil =>
        rcases i with ⟨σ, rfl⟩
        rw [instantiate_liftEmptyFrame, φ.judgment_instantiate]
        refine (φ.derivable site (φ.frame B) (φ.assignment σ)).mapPrem ?_
        rintro k ⟨p, ⟨hp⟩⟩
        refine ⟨p, ⟨?_⟩⟩
        rw [instantiate_liftEmptyFrame, φ.judgment_instantiate]
        exact hp

theorem DerivableTheoryMap.toTMap_transJ {G : Presentation arity} {H : Presentation arity'}
    (φ : DerivableTheoryMap G H) (B : Frame S) (j : Judgment arity B) :
    (φ.toTMap B).transJ (Γ := ()) (Hs := []) () j = φ.judgment j :=
  instantiate_liftEmptyFrame (φ.judgment j)

/-- **Every plain `TheoryMap G H` embeds as an `AdmissibleTMap`** with `Ctx := Unit` at empty
assumptions and no assumptions. -/
def TheoryMap.toAdmissibleTMap {G : Presentation arity} {H : Presentation arity'}
    (φ : TheoryMap G H) (B : Frame S) :
    AdmissibleTMap (presentationToTSignature G B) unitWeakening H (φ.frame B) where
  Ctx := emptyOnlyCtx
  objCtx _ := []
  ctxFrame _ := emptyFrame T
  ctxAssign _ e := PEmpty.elim e
  openJ _ j := liftEmptyFrame (φ.judgment j)
  slotCtx c _ _ := c
  realizeHyp {Γ Hs j} c x := by
    cases Hs with
    | nil => exact nomatch x
    | cons _ _ => exact PEmpty.elim c
  realizeRule {site Γ Hs j} c i prems := by
    dsimp only [presentationToTSignature] at *
    cases Hs with
    | cons _ _ => exact PEmpty.elim c
    | nil =>
        rcases i with ⟨σ, rfl⟩
        rw [instantiate_liftEmptyFrame, φ.judgment_instantiate]
        refine φ.admissible site (φ.frame B) (φ.assignment σ) ?_
        intro premise member
        obtain ⟨orig, inside, rfl⟩ := List.mem_map.mp member
        obtain ⟨p, rfl⟩ := List.mem_iff_get.mp inside
        have hp := prems p
        dsimp only [presentationToTSignature] at hp
        rw [instantiate_liftEmptyFrame, φ.judgment_instantiate] at hp
        exact hp

theorem TheoryMap.toAdmissibleTMap_transJ {G : Presentation arity} {H : Presentation arity'}
    (φ : TheoryMap G H) (B : Frame S) (j : Judgment arity B) :
    (TheoryMap.toAdmissibleTMap φ B).transJ (Γ := ()) (Hs := []) () j = φ.judgment j :=
  instantiate_liftEmptyFrame (φ.judgment j)

end PlainEmbeddings

/-! ## Controls -/

namespace Controls

/-! ### Positive Control 1: `Doubling` as a `DerivableTheoryMap` and `TMap` (`Ctx := Unit`) -/

namespace DoublingTMap

open TheoryMaps.Controls.Doubling

/-- `Doubling.doubling` lifted to a `DerivableTheoryMap`: `twice` takes 2 steps of `step`. -/
def doublingDerivable : DerivableTheoryMap source target where
  toJudgmentMap := doubleJ
  derivable site B σ :=
    match site with
    | .zero =>
        DerivFrom.rule (H := target) (B := B) TargetSite.nil (fun name => Empty.elim name)
          fun p => Fin.elim0 p
    | .twice => by
        let t : Term (signature tgt B.arity) [] () := σ ()
        have hstep1 :
            ((target.rule TargetSite.step).conclusion.instantiate (fun _ => stepQ t)) =
              natQ (stepQ (stepQ t)) := by
          show natQ (stepQ (instantiate (fun _ => stepQ t : Assignment singleQ.arity B.arity)
            (generator singleQ.arity ()))) = _
          rw [target_generator]
        have hstep2 :
            ((target.rule TargetSite.step).conclusion.instantiate (fun _ => t)) =
              natQ (stepQ t) := by
          show natQ (stepQ (instantiate (fun _ => t : Assignment singleQ.arity B.arity)
            (generator singleQ.arity ()))) = _
          rw [target_generator]
        have hprem1 :
            (((target.rule TargetSite.step).premises.get ⟨0, Nat.zero_lt_one⟩).instantiate
              (fun _ => stepQ t)) = natQ (stepQ t) := by
          show natQ (instantiate (fun _ => stepQ t : Assignment singleQ.arity B.arity)
            (generator singleQ.arity ())) = _
          rw [target_generator]
        have hprem2 :
            (((target.rule TargetSite.step).premises.get ⟨0, Nat.zero_lt_one⟩).instantiate
              (fun _ => t)) = natQ t := by
          show natQ (instantiate (fun _ => t : Assignment singleQ.arity B.arity)
            (generator singleQ.arity ())) = _
          rw [target_generator]
        have hsrcPrem :
            (doubleJ.judgment ((source.rule SourceSite.twice).premises.get ⟨0, Nat.zero_lt_one⟩)).instantiate σ =
              natQ t :=
          congrArg natQ (instantiate_generator (S := tgt) (source := singleQ.arity) (target := B.arity) σ ())
        have hsrcConcl :
            (doubleJ.judgment (source.rule SourceSite.twice).conclusion).instantiate σ =
              natQ (stepQ (stepQ t)) :=
          congrArg (fun u => natQ (stepQ (stepQ u)))
            (instantiate_generator (S := tgt) (source := singleQ.arity) (target := B.arity) σ ())
        change DerivFrom target B _ ((doubleJ.judgment (source.rule SourceSite.twice).conclusion).instantiate σ)
        rw [hsrcConcl, ← hstep1]
        refine DerivFrom.rule (H := target) (B := B) TargetSite.step (fun _ => stepQ t) fun p => ?_
        obtain rfl : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt)
        rw [hprem1, ← hstep2]
        refine DerivFrom.rule (H := target) (B := B) TargetSite.step (fun _ => t) fun q => ?_
        obtain rfl : q = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp q.isLt)
        change DerivFrom target B _ (((target.rule TargetSite.step).premises.get ⟨0, Nat.zero_lt_one⟩).instantiate (fun _ => t))
        rw [hprem2]
        exact DerivFrom.prem ⟨⟨0, Nat.zero_lt_one⟩, ⟨hsrcPrem⟩⟩

/-- Source closed derivation of `nat(twice(twice(zero)))`. -/
def srcDeriv :
    Derivation ((presentationToTSignature source closed).signature unitWeakening.wk)
      ⟨(), [], natP (F := closed) (twiceP (twiceP zeroP))⟩ :=
  let d0 : DerivFrom source closed (fun _ => PEmpty) (natP zeroP) :=
    DerivFrom.rule (H := source) (B := closed) SourceSite.zero (fun name => Empty.elim name)
      fun p => Fin.elim0 p
  let mkTwice {t : Term (signature src closed.arity) [] ()}
      (d : DerivFrom source closed (fun _ => PEmpty) (natP t)) :
      DerivFrom source closed (fun _ => PEmpty) (natP (twiceP t)) := by
    have hconcl : (source.rule SourceSite.twice).conclusion.instantiate (fun _ => t) = natP (twiceP t) := by
      show natP (twiceP (instantiate (fun _ => t : Assignment single.arity closed.arity)
        (generator single.arity ()))) = _
      rw [source_generator]
    rw [← hconcl]
    refine DerivFrom.rule (H := source) (B := closed) SourceSite.twice (fun _ => t) fun p => ?_
    obtain rfl : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt)
    have hprem : ((source.rule SourceSite.twice).premises.get ⟨0, Nat.zero_lt_one⟩).instantiate (fun _ => t) =
        natP t := by
      show natP (instantiate (fun _ => t : Assignment single.arity closed.arity)
        (generator single.arity ())) = _
      rw [source_generator]
    rw [hprem]; exact d
  tSignatureOfDerivFrom (mkTwice (mkTwice d0))

/-- Positive: generic `TMap.transport` on `doublingDerivable.toTMap` derives
`nat(step(step(step(step(nil)))))`. -/
theorem doubling_transported :
    target.Holds (B := doubleJ.frame closed) (natQ (stepQ (stepQ (stepQ (stepQ nilQ))))) := by
  have h := (doublingDerivable.toTMap closed).transport_holds srcDeriv ()
  rw [DerivableTheoryMap.toTMap_transJ] at h
  exact h

end DoublingTMap

/-! ### Positive Control 2: Hypothetical implication flattened via `ContextAlgebra` / `ScopeCtx` -/

namespace HypImp

/-- Minimal propositional formulas: atom `a`, atom `b`, and implication `imp`. -/
inductive Form where
  | atomA
  | atomB
  | imp (A B : Form)

/-- Source telescope signature: one schema `impI` discharging a hypothesis `A` to conclude `A → B`. -/
def impTSig : TSignature unitContexts (flatJudgments Form) where
  Op := Unit
  Slot _ := Unit
  binds _ _ := []
  Inst _ _ j := { p : Form × Form // j = .imp p.1 p.2 }
  premise i _ := i.1.2
  instAct _ _ i := i
  premise_act _ _ _ _ := rfl
  instAct_id _ := HEq.rfl
  instAct_comp _ _ _ _ := HEq.rfl
  assumes i _ := [i.1.1]
  assumes_act _ _ _ := by intros; rfl

/-- Source derivations of `⊢ a → a` and `a ⊢ b → a`. -/
def idDeriv : Derivation (impTSig.signature unitWeakening.wk) ⟨(), [], .imp .atomA .atomA⟩ :=
  .node (.inr ⟨(), ⟨(.atomA, .atomA), rfl⟩⟩) fun () =>
    impTSig.hyp (wk := unitWeakening.wk) .here

def kDeriv : Derivation (impTSig.signature unitWeakening.wk) ⟨(), [.atomA], .imp .atomB .atomA⟩ :=
  .node (.inr ⟨(), ⟨(.atomB, .atomA), rfl⟩⟩) fun () =>
    impTSig.hyp (wk := unitWeakening.wk) (.there .here)

/-- Target two-sorted binding signature: formulas `form` and context lists `scope`. -/
inductive TSrt where
  | form
  | scope
  deriving DecidableEq

inductive TOp : TSrt → Type where
  | atomA : TOp .form
  | atomB : TOp .form
  | imp : TOp .form
  | empty : TOp .scope
  | push : TOp .scope

abbrev tSig : Signature := ⟨TSrt, TOp, fun {_} o => match o with
  | .atomA => []
  | .atomB => []
  | .imp => [([], TSrt.form), ([], TSrt.form)]
  | .empty => []
  | .push => [([], TSrt.scope), ([], TSrt.form)]⟩

/-- Signature-level `ContextAlgebra` for `tSig`: `empty` and `push(G, A)`. -/
abbrev tAlg : ContextAlgebra tSig where
  scopeSort := TSrt.scope
  empty := .op (.inl TOp.empty) .nil
  Entry := Unit
  entryArity _ := [([], TSrt.form)]
  push _ :=
    let M : List (MetaArity tSig) := [([], TSrt.scope), ([], TSrt.form)]
    let slot0 : Term (withMetas tSig M) [] TSrt.scope :=
      .op (.inr (MetaOp.mk (M := M) ⟨0, by decide⟩)) .nil
    let slot1 : Term (withMetas tSig M) [] TSrt.form :=
      .op (.inr (MetaOp.mk (M := M) ⟨1, by decide⟩)) .nil
    .op (.inl TOp.push) (.cons slot0 (.cons slot1 .nil))

/-- Target judgment head `prov(G, A)`. -/
inductive THead where
  | prov

def tJudgeArity : THead → List (MetaArity tSig)
  | .prov => [([], TSrt.scope), ([], TSrt.form)]

abbrev closedB : Frame tSig := emptyFrame tSig

def encForm {F : Frame tSig} : Form → Term (signature tSig F.arity) [] TSrt.form
  | .atomA => .op (.inl TOp.atomA) .nil
  | .atomB => .op (.inl TOp.atomB) .nil
  | .imp A B => .op (.inl TOp.imp) (.cons (encForm A) (.cons (encForm B) .nil))

def provJ {F : Frame tSig} (G : Term (signature tSig F.arity) [] TSrt.scope)
    (A : Term (signature tSig F.arity) [] TSrt.form) : Judgment tJudgeArity F :=
  ⟨.prov, [], .cons G (.cons A .nil)⟩

def pushT {F : Frame tSig} (G : Term (signature tSig F.arity) [] TSrt.scope)
    (A : Term (signature tSig F.arity) [] TSrt.form) : Term (signature tSig F.arity) [] TSrt.scope :=
  .op (.inl TOp.push) (.cons G (.cons A .nil))

def impT {F : Frame tSig} (A B : Term (signature tSig F.arity) [] TSrt.form) :
    Term (signature tSig F.arity) [] TSrt.form :=
  .op (.inl TOp.imp) (.cons A (.cons B .nil))

/-- Target rules: `here`, `there`, `impI`. -/
inductive TSite where
  | here
  | there
  | impI

abbrev hereFrame : Frame tSig := ⟨Bool, fun | true => ([], TSrt.scope) | false => ([], TSrt.form)⟩
abbrev threeFrame : Frame tSig :=
  ⟨Fin 3, fun | ⟨0, _⟩ => ([], TSrt.scope) | ⟨1, _⟩ => ([], TSrt.form) | ⟨2, _⟩ => ([], TSrt.form)⟩

def tRule : TSite → ContextualInference (S := tSig) tJudgeArity
  | .here =>
      ⟨hereFrame, [], provJ (pushT (generator hereFrame.arity true) (generator hereFrame.arity false))
        (generator hereFrame.arity false)⟩
  | .there =>
      ⟨threeFrame,
        [provJ (generator threeFrame.arity ⟨0, by decide⟩) (generator threeFrame.arity ⟨1, by decide⟩)],
        provJ (pushT (generator threeFrame.arity ⟨0, by decide⟩) (generator threeFrame.arity ⟨2, by decide⟩))
          (generator threeFrame.arity ⟨1, by decide⟩)⟩
  | .impI =>
      ⟨threeFrame,
        [provJ (pushT (generator threeFrame.arity ⟨0, by decide⟩) (generator threeFrame.arity ⟨1, by decide⟩))
          (generator threeFrame.arity ⟨2, by decide⟩)],
        provJ (generator threeFrame.arity ⟨0, by decide⟩)
          (impT (generator threeFrame.arity ⟨1, by decide⟩) (generator threeFrame.arity ⟨2, by decide⟩))⟩

def tPres : Presentation tJudgeArity := ⟨TSite, tRule⟩

/-- Tracked `ScopeCtx` for `Hs : List Form` in `tAlg`. -/
inductive ImpCtx : List Form → Type where
  | empty : ImpCtx []
  | push {Hs : List Form} (A : Form) (c : ImpCtx Hs) : ImpCtx (A :: Hs)

def ImpCtx.toScope : {Hs : List Form} → ImpCtx Hs → ScopeCtx tAlg closedB []
  | _, .empty => .empty
  | _, .push A c => .push () c.toScope (.cons (encForm A) .nil)

abbrev scopeHoleFrame : Frame tSig := ⟨Unit, fun _ => ([], TSrt.scope)⟩

def hereDeriv {G : Term (signature tSig closedB.arity) [] TSrt.scope}
    {A : Term (signature tSig closedB.arity) [] TSrt.form} :
    DerivFrom tPres closedB (fun _ => PEmpty) (provJ (pushT G A) A) :=
  let σ : Assignment hereFrame.arity closedB.arity := fun | true => G | false => A
  have hconcl : (tPres.rule TSite.here).conclusion.instantiate σ = provJ (pushT G A) A := by
    change provJ (pushT (instantiate σ (generator hereFrame.arity true))
      (instantiate σ (generator hereFrame.arity false)))
      (instantiate σ (generator hereFrame.arity false)) = _
    rw [instantiate_generator, instantiate_generator]
  hconcl ▸ DerivFrom.rule (H := tPres) (B := closedB) TSite.here σ fun p => Fin.elim0 p

def thereStep (G : Term (signature tSig closedB.arity) [] TSrt.scope)
    (A B : Term (signature tSig closedB.arity) [] TSrt.form) :
    DerivFrom tPres closedB (fun k => PLift (provJ G A = k)) (provJ (pushT G B) A) :=
  let σ : Assignment threeFrame.arity closedB.arity := fun
    | ⟨0, _⟩ => G | ⟨1, _⟩ => A | ⟨2, _⟩ => B
  have hconcl : (tPres.rule TSite.there).conclusion.instantiate σ = provJ (pushT G B) A := by
    change provJ (pushT (instantiate σ (generator threeFrame.arity ⟨0, by decide⟩))
      (instantiate σ (generator threeFrame.arity ⟨2, by decide⟩)))
      (instantiate σ (generator threeFrame.arity ⟨1, by decide⟩)) = _
    rw [instantiate_generator, instantiate_generator, instantiate_generator]
  have hprem : ((tPres.rule TSite.there).premises.get ⟨0, Nat.zero_lt_one⟩).instantiate σ = provJ G A := by
    change provJ (instantiate σ (generator threeFrame.arity ⟨0, by decide⟩))
      (instantiate σ (generator threeFrame.arity ⟨1, by decide⟩)) = _
    rw [instantiate_generator, instantiate_generator]
  hconcl ▸ DerivFrom.rule (H := tPres) (B := closedB) TSite.there σ fun p => by
    obtain rfl : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt)
    exact DerivFrom.prem ⟨hprem.symm⟩

theorem ImpCtx.toScope_term_push {Hs : List Form} (A : Form) (c : ImpCtx Hs) :
    (ImpCtx.push A c).toScope.term = pushT c.toScope.term (encForm A) := by
  simp only [ImpCtx.toScope, ScopeCtx.term, tAlg, DerivedSigMor.fill, DerivedSigMor.relabel,
    DerivedSigMor.relabelArgs, ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs,
    ContextualAssignment.apply, DerivedSigMor.slots, pushT]
  congr 1
  have hsub : ContextualAssignment.joinSub
      (argsToSub (S := signature tSig closedB.arity) (bs := []) (Γ := []) .nil)
      (ContextualAssignment.weakenSub (S := signature tSig closedB.arity) []
        (fun _ (idx : Var [] _) => Term.var (S := signature tSig closedB.arity) idx)) =
      fun _ (idx : Var [] _) => Term.var (S := signature tSig closedB.arity) idx := by
    funext _ v
    exact nomatch v
  refine congrArg₂ Args.cons ?_ (congrArg₂ Args.cons ?_ rfl)
  · change bind (ContextualAssignment.joinSub
      (argsToSub (S := signature tSig closedB.arity) (bs := []) (Γ := []) .nil)
      (ContextualAssignment.weakenSub (S := signature tSig closedB.arity) []
        (fun _ (idx : Var [] _) => Term.var (S := signature tSig closedB.arity) idx)))
      c.toScope.term = c.toScope.term
    rw [hsub]
    exact Mettapedia.OSLF.Binding.bind_id c.toScope.term
  · change bind (ContextualAssignment.joinSub
      (argsToSub (S := signature tSig closedB.arity) (bs := []) (Γ := []) .nil)
      (ContextualAssignment.weakenSub (S := signature tSig closedB.arity) []
        (fun _ (idx : Var [] _) => Term.var (S := signature tSig closedB.arity) idx)))
      (encForm A) = encForm A
    rw [hsub]
    exact Mettapedia.OSLF.Binding.bind_id (encForm A)

def realizeImpHyp : {Hs : List Form} → (c : ImpCtx Hs) → {A : Form} →
    Mettapedia.TypeTheory.TelescopeJudgment.Var Hs A →
    DerivFrom tPres closedB (fun _ => PEmpty) (provJ c.toScope.term (encForm A))
  | _, .empty, _, x => nomatch x
  | _, .push A c, _, .here =>
      (congrArg (fun g => provJ g (encForm A)) (ImpCtx.toScope_term_push A c)).symm ▸ hereDeriv
  | _, .push B c, A, .there x =>
      (congrArg (fun g => provJ g (encForm A)) (ImpCtx.toScope_term_push B c)).symm ▸
        ((thereStep c.toScope.term (encForm A) (encForm B)).bind fun ⟨h⟩ =>
          h ▸ realizeImpHyp c x)

theorem instantiate_encForm {F : Frame tSig}
    (g : Assignment F.arity closedB.arity) :
    ∀ (X : Form), instantiate g (encForm X) = encForm X
  | .atomA => rfl
  | .atomB => rfl
  | .imp A B => by
      simp only [encForm, instantiate, instantiateArgs, instantiate_encForm g A,
        instantiate_encForm g B]

theorem instantiate_openImp {Hs : List Form} (c : ImpCtx Hs) (A : Form) :
    (provJ (generator (extend tSig closedB scopeHoleFrame).arity (Sum.inr ()))
      (encForm A)).instantiate
        (copair tSig (N := scopeHoleFrame) (idAssign closedB) (fun _ => c.toScope.term)) =
    provJ c.toScope.term (encForm A) :=
  congrArg₂ provJ
    (instantiate_generator (S := tSig)
      (source := (extend tSig closedB scopeHoleFrame).arity)
      (target := closedB.arity)
      (copair tSig (N := scopeHoleFrame) (idAssign closedB) (fun _ => c.toScope.term))
      (Sum.inr ()))
    (instantiate_encForm _ A)

/-- **Full `TMap` from `impTSig` into `tPres`**, built over `ContextAlgebra` / `ScopeCtx`. -/
def impTMap : TMap impTSig unitWeakening tPres closedB where
  Ctx _ Hs := ImpCtx Hs
  objCtx _ := []
  ctxFrame _ := scopeHoleFrame
  ctxAssign c := (fun _ => c.toScope.term : Assignment scopeHoleFrame.arity closedB.arity)
  openJ _ A := provJ (generator (extend tSig closedB scopeHoleFrame).arity (Sum.inr ())) (encForm A)
  slotCtx c i _ := .push i.1.1 c
  realizeHyp {Γ Hs A} c x :=
    (instantiate_openImp c A).symm ▸ realizeImpHyp c x
  realizeRule {o Γ Hs j} c i := by
    cases o
    rcases i with ⟨⟨A, B⟩, hAB⟩
    change j = .imp A B at hAB
    subst hAB
    let σ : Assignment threeFrame.arity closedB.arity := fun
      | ⟨0, _⟩ => c.toScope.term | ⟨1, _⟩ => encForm A | ⟨2, _⟩ => encForm B
    have htrConcl :
        (provJ (generator (extend tSig closedB scopeHoleFrame).arity (Sum.inr ()))
          (encForm (.imp A B))).instantiate (copair tSig (idAssign closedB) (fun _ => c.toScope.term)) =
        provJ c.toScope.term (impT (encForm A) (encForm B)) :=
      instantiate_openImp c (.imp A B)
    have htrPrem :
        (provJ (generator (extend tSig closedB scopeHoleFrame).arity (Sum.inr ()))
          (encForm B)).instantiate (copair tSig (idAssign closedB) (fun _ => (ImpCtx.push A c).toScope.term)) =
        provJ (pushT c.toScope.term (encForm A)) (encForm B) :=
      (instantiate_openImp (.push A c) B).trans
        (congrArg (fun g => provJ g (encForm B)) (ImpCtx.toScope_term_push A c))
    have hruleConcl : (tPres.rule TSite.impI).conclusion.instantiate σ =
        provJ c.toScope.term (impT (encForm A) (encForm B)) := by
      change provJ (instantiate σ (generator threeFrame.arity ⟨0, by decide⟩))
        (impT (instantiate σ (generator threeFrame.arity ⟨1, by decide⟩))
          (instantiate σ (generator threeFrame.arity ⟨2, by decide⟩))) = _
      rw [instantiate_generator, instantiate_generator, instantiate_generator]
    have hrulePrem : ((tPres.rule TSite.impI).premises.get ⟨0, Nat.zero_lt_one⟩).instantiate σ =
        provJ (pushT c.toScope.term (encForm A)) (encForm B) := by
      change provJ (pushT (instantiate σ (generator threeFrame.arity ⟨0, by decide⟩))
        (instantiate σ (generator threeFrame.arity ⟨1, by decide⟩)))
        (instantiate σ (generator threeFrame.arity ⟨2, by decide⟩)) = _
      rw [instantiate_generator, instantiate_generator, instantiate_generator]
    exact (htrConcl.trans hruleConcl.symm).symm ▸
      DerivFrom.rule (H := tPres) (B := closedB) TSite.impI σ fun p => by
        obtain rfl : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt)
        exact DerivFrom.prem ⟨(), PLift.up (htrPrem.trans hrulePrem.symm)⟩

/-- **`TMap.Natural` witness for `impTMap`**: `realizeHyp_nat` holds literally on `DerivFrom` trees
via `thereStep`. -/
def impTMapNatural : impTMap.Natural where
  extraObjCtx _ _ _ := []
  baseSlotCtx c _ _ := c
  dropCtx _ _ _ := idAssign (extend tSig closedB scopeHoleFrame)
  openJ_ext _ _ _ j := by
    change (provJ (generator (extend tSig closedB scopeHoleFrame).arity (Sum.inr ()))
      (encForm j)).instantiate (idAssign (extend tSig closedB scopeHoleFrame)) =
      weakenJudgment [] (provJ (generator (extend tSig closedB scopeHoleFrame).arity (Sum.inr ()))
        (encForm j))
    rw [judgment_instantiate_idAssign, weakenJudgment_nil]
  baseSlotCtx_transJ _ _ _ j := (weakenJudgment_nil _).symm
  weakenHyp {o Γ Hs j₀ A} c i _ x :=
    have hpre : impTMap.transJ (Γ := Γ) c A = provJ c.toScope.term (encForm A) := instantiate_openImp c A
    have hpost : impTMap.transJ (Γ := Γ) (ImpCtx.push i.1.1 c) A =
        provJ (pushT c.toScope.term (encForm i.1.1)) (encForm A) :=
      (instantiate_openImp (ImpCtx.push i.1.1 c) A).trans
        (congrArg (fun g => provJ g (encForm A)) (ImpCtx.toScope_term_push i.1.1 c))
    hpost.symm ▸ (thereStep c.toScope.term (encForm A) (encForm i.1.1)).mapPrem
      (Q := fun k => PLift (impTMap.transJ (Γ := Γ) c A = k))
      fun ⟨h⟩ => PLift.up (hpre.trans h)
  realizeHyp_nat {o Γ Hs j₀ A} c i s x := by
    cases o; cases s
    have hmapId : ∀ {L : List Form} {X : Form} (y : Mettapedia.TypeTheory.TelescopeJudgment.Var L X),
        HEq (y.map id) y := by
      intro L X y
      induction y with
      | here =>
          rename_i xs x
          change HEq (Mettapedia.TypeTheory.TelescopeJudgment.Var.here (L := xs.map id) (a := x))
            (Mettapedia.TypeTheory.TelescopeJudgment.Var.here (L := xs) (a := x))
          rw [List.map_id]
      | there y ih =>
          rename_i xs x y₀
          change HEq (Mettapedia.TypeTheory.TelescopeJudgment.Var.there (b := y₀) (y.map id))
            (Mettapedia.TypeTheory.TelescopeJudgment.Var.there (b := y₀) y)
          have hthere : ∀ {L₁ L₂ : List Form} (hL : L₁ = L₂) {a b : Form}
              (u : Mettapedia.TypeTheory.TelescopeJudgment.Var L₁ a)
              (v : Mettapedia.TypeTheory.TelescopeJudgment.Var L₂ a),
              HEq u v → HEq (Mettapedia.TypeTheory.TelescopeJudgment.Var.there (b := b) u)
                (Mettapedia.TypeTheory.TelescopeJudgment.Var.there (b := b) v) := by
            intro _ _ hL _ _ u v huv
            subst hL
            obtain rfl := eq_of_heq huv
            exact HEq.rfl
          exact hthere (List.map_id xs) _ _ ih
    have hweq : Mettapedia.TypeTheory.TelescopeJudgment.Var.inr
        (As := [i.1.1]) (weakenHypVar unitWeakening (Jd := flatJudgments Form) [] x) =
        Mettapedia.TypeTheory.TelescopeJudgment.Var.there x := by
      change Mettapedia.TypeTheory.TelescopeJudgment.Var.there _ = _
      refine congrArg Mettapedia.TypeTheory.TelescopeJudgment.Var.there (eq_of_heq ?_)
      exact (cast_heq _ _).trans (hmapId x)
    have hstep : ∀ {j₁ j₂ j₃ : Judgment tJudgeArity closedB}
        (e₁ : j₁ = provJ c.toScope.term (encForm A))
        (e₂ : j₂ = j₃)
        (e₃ : j₃ = provJ (pushT c.toScope.term (encForm i.1.1)) (encForm A)),
        (e₂.symm ▸ (e₃.symm ▸ (thereStep c.toScope.term (encForm A) (encForm i.1.1)).bind
          fun {k} y => match y with | PLift.up h => h ▸ realizeImpHyp c x)) =
        ((e₂.trans e₃).symm ▸ (thereStep c.toScope.term (encForm A) (encForm i.1.1)).mapPrem
          (Q := fun k => PLift (j₁ = k)) fun {k} y => match y with | PLift.up h => PLift.up (e₁.trans h)).bind
          fun {k} y => match y with | PLift.up h => h ▸ (e₁.symm ▸ realizeImpHyp c x) := by
      intro j₁ j₂ j₃ e₁ e₂ e₃
      subst e₁ e₂ e₃
      simp only [DerivFrom.mapPrem, DerivFrom.bind_assoc, DerivFrom.bind_prem]
    have hlhs : impTMap.realizeHyp (Γ := Γ) (ImpCtx.push i.1.1 c)
        (Mettapedia.TypeTheory.TelescopeJudgment.Var.inr (As := [i.1.1])
          (weakenHypVar unitWeakening (Jd := flatJudgments Form) [] x)) =
        (instantiate_openImp (ImpCtx.push i.1.1 c) A).symm ▸
          ((congrArg (fun g => provJ g (encForm A)) (ImpCtx.toScope_term_push i.1.1 c)).symm ▸
            ((thereStep c.toScope.term (encForm A) (encForm i.1.1)).bind
              fun {k} y => match y with | PLift.up h => h ▸ realizeImpHyp c x)) :=
      congrArg (impTMap.realizeHyp (Γ := Γ) (ImpCtx.push i.1.1 c)) hweq
    exact hlhs.trans (hstep (instantiate_openImp c A) (instantiate_openImp (ImpCtx.push i.1.1 c) A)
      (congrArg (fun g => provJ g (encForm A)) (ImpCtx.toScope_term_push i.1.1 c)))

/-- Positive: generic `TMap.transport` carries `⊢ a → a` and `a ⊢ b → a` into `tPres`. -/
theorem id_transported :
    tPres.Holds (B := closedB) (provJ (ImpCtx.empty.toScope.term) (encForm (.imp .atomA .atomA))) := by
  have h := impTMap.transport_holds idDeriv .empty
  have htr : impTMap.transJ (Γ := ()) ImpCtx.empty (.imp .atomA .atomA) =
      provJ (ImpCtx.empty.toScope.term) (encForm (.imp .atomA .atomA)) :=
    instantiate_openImp ImpCtx.empty (.imp .atomA .atomA)
  exact htr ▸ h

theorem k_transported :
    tPres.Holds (B := closedB)
      (provJ (ImpCtx.push .atomA .empty).toScope.term (encForm (.imp .atomB .atomA))) := by
  have h := impTMap.transport_holds kDeriv (.push .atomA .empty)
  have htr : impTMap.transJ (Γ := ()) (ImpCtx.push .atomA .empty) (.imp .atomB .atomA) =
      provJ (ImpCtx.push .atomA .empty).toScope.term (encForm (.imp .atomB .atomA)) :=
    instantiate_openImp (ImpCtx.push .atomA .empty) (.imp .atomB .atomA)
  exact htr ▸ h

/-- Positive: post-composing `impTMap` and `impTMapNatural` with a `DerivableTheoryMap`
(`toDerivableImage`) preserves both transport and naturality. -/
def idTSigMor : DerivedSigMor tSig tSig where
  sortMap := id
  template {s} o :=
    match o with
    | .atomA => .op (.inl TOp.atomA) .nil
    | .atomB => .op (.inl TOp.atomB) .nil
    | .imp =>
        let M : List (MetaArity tSig) := [([], TSrt.form), ([], TSrt.form)]
        .op (.inl TOp.imp)
          (.cons (.op (.inr (MetaOp.mk (S := tSig) (M := M) ⟨0, by decide⟩)) .nil)
            (.cons (.op (.inr (MetaOp.mk (S := tSig) (M := M) ⟨1, by decide⟩)) .nil) .nil))
    | .empty => .op (.inl TOp.empty) .nil
    | .push =>
        let M : List (MetaArity tSig) := [([], TSrt.scope), ([], TSrt.form)]
        .op (.inl TOp.push)
          (.cons (.op (.inr (MetaOp.mk (S := tSig) (M := M) ⟨0, by decide⟩)) .nil)
            (.cons (.op (.inr (MetaOp.mk (S := tSig) (M := M) ⟨1, by decide⟩)) .nil) .nil))

def idTMapJ : JudgmentMap tJudgeArity tJudgeArity where
  morphism := idTSigMor
  head := id
  arguments
    | .prov =>
        let M : List (MetaArity tSig) := [([], TSrt.scope), ([], TSrt.form)]
        .cons (.op (.inr (MetaOp.mk (S := tSig) (M := M) ⟨0, by decide⟩)) .nil)
          (.cons (.op (.inr (MetaOp.mk (S := tSig) (M := M) ⟨1, by decide⟩)) .nil) .nil)

noncomputable abbrev impTMapComposed :
    TMap impTSig unitWeakening (idTMapJ.presentation tPres) ((toDerivableImage idTMapJ tPres).frame closedB) :=
  impTMap.compDerivable (toDerivableImage idTMapJ tPres)

noncomputable def impTMapComposedNatural : impTMapComposed.Natural :=
  impTMapNatural.compDerivable (toDerivableImage idTMapJ tPres)

theorem k_transported_composed :
    (idTMapJ.presentation tPres).Holds (B := (toDerivableImage idTMapJ tPres).frame closedB)
      ((toDerivableImage idTMapJ tPres).judgment
        (provJ (ImpCtx.push .atomA .empty).toScope.term (encForm (.imp .atomB .atomA)))) := by
  have h := (impTMap.compDerivable (toDerivableImage idTMapJ tPres)).transport_holds kDeriv
    (ImpCtx.push .atomA .empty)
  have hc := TMap.compDerivable_transJ impTMap (toDerivableImage idTMapJ tPres)
    (Γ := ()) (ImpCtx.push .atomA .empty) (.imp .atomB .atomA)
  have htr : impTMap.transJ (Γ := ()) (ImpCtx.push .atomA .empty) (.imp .atomB .atomA) =
      provJ (ImpCtx.push .atomA .empty).toScope.term (encForm (.imp .atomB .atomA)) :=
    instantiate_openImp (ImpCtx.push .atomA .empty) (.imp .atomB .atomA)
  exact (hc.trans (congrArg (toDerivableImage idTMapJ tPres).judgment htr)) ▸ h

end HypImp

/-! ### Negative Control: plain `TheoryMap`s do not compose locally (`G = { P ⊢ Q }, H = ∅, K = { ⊢ P }`) -/

namespace AdmissibleNotComposable

/-- One sort, no operations. -/
abbrev sig : Signature := ⟨Unit, fun _ => Empty, fun e => Empty.elim e⟩

/-- Two nullary judgment heads: `P` and `Q`. -/
inductive Head where
  | P
  | Q

def judgeArity : Head → List (MetaArity sig)
  | _ => []

abbrev closedF : Frame sig := emptyFrame sig

def pJ {F : Frame sig} : Judgment judgeArity F := ⟨.P, [], .nil⟩
def qJ {F : Frame sig} : Judgment judgeArity F := ⟨.Q, [], .nil⟩

/-- `G = { P ⊢ Q }`. -/
def presG : Presentation judgeArity := ⟨Unit, fun _ => ⟨closedF, [pJ], qJ⟩⟩

/-- `H = ∅` (empty presentation). -/
def presH : Presentation judgeArity := ⟨Empty, fun e => Empty.elim e⟩

/-- `K = { ⊢ P }`. -/
def presK : Presentation judgeArity := ⟨Unit, fun _ => ⟨closedF, [], pJ⟩⟩

/-- Identity `JudgmentMap` on `judgeArity`. -/
def idJMap : JudgmentMap judgeArity judgeArity where
  morphism := { sortMap := id, template := fun o => Empty.elim o }
  head := id
  arguments _ := .nil

/-- `H` derives nothing. -/
theorem presH_empty {F : Frame sig} {j : Judgment judgeArity F} : ¬ presH.Holds j := by
  intro h
  cases h with
  | rule site _ _ => exact Empty.elim site

/-- `K` derives `P`. -/
theorem presK_P {F : Frame sig} : presK.Holds (B := F) pJ :=
  Presentation.Holds.rule (G := presK) (B := F) () (fun e => PEmpty.elim e) fun _ h => nomatch h

/-- `K` does not derive `Q`. -/
theorem presK_not_Q {F : Frame sig} : ¬ presK.Holds (B := F) qJ := by
  intro h
  cases h

/-- Positive: `idJMap` is a plain `TheoryMap` from `G = { P ⊢ Q }` to `H = ∅` (vacuously). -/
def theoryMap_GH : TheoryMap presG presH where
  toJudgmentMap := idJMap
  admissible _ _B _ premises :=
    False.elim (presH_empty (premises (idJMap.judgment pJ) (List.mem_singleton_self _)))

/-- Positive: `idJMap` is a plain `TheoryMap` from `H = ∅` to `K = { ⊢ P }`. -/
def theoryMap_HK : TheoryMap presH presK where
  toJudgmentMap := idJMap
  admissible site := Empty.elim site

/-- **Negative: `P ⊢ Q` is NOT admissible in `K = { ⊢ P }`**: plain `TheoryMap`s do not compose
locally, even when the second map is a theory extension (`H ↪ K`). -/
theorem not_admissible_GK : ¬ Admissible presK (idJMap.inference (presG.rule ())) := by
  intro hadm
  have hq : presK.Holds (B := closedF) qJ :=
    hadm closedF (fun e => PEmpty.elim e) fun prem hmem => by
      obtain rfl := List.mem_singleton.mp hmem
      exact presK_P
  exact presK_not_Q hq

/-- **Negative: no `TheoryMap presG presK` has `idJMap` as its underlying `JudgmentMap`**. -/
theorem no_theoryMap_GK : ¬ ∃ φ : TheoryMap presG presK, φ.toJudgmentMap = idJMap := by
  rintro ⟨φ, h⟩
  have hadm := φ.admissible ()
  rw [h] at hadm
  exact not_admissible_GK hadm

/-- **Negative: `G → H` is NOT a `DerivableTheoryMap`**: `DerivFrom` correctly refuses the
vacuously admissible rule `P ⊢ Q` in `H = ∅`. -/
theorem not_derivable_GH : ¬ ∃ φ : DerivableTheoryMap presG presH, φ.toJudgmentMap = idJMap := by
  rintro ⟨⟨jmap, hderiv⟩, h⟩
  dsimp only at h
  subst h
  have hd := hderiv () closedF (fun e => PEmpty.elim e)
  have hfail : ∀ {j : Judgment judgeArity closedF},
      DerivFrom presH closedF
        (fun k => Σ p : Fin (presG.rule ()).premises.length,
          PLift ((idJMap.judgment ((presG.rule ()).premises.get p)).instantiate (fun e => PEmpty.elim e) = k))
        j →
      j = qJ → False := by
    intro j d hj
    match d with
    | .prem ⟨p, ⟨hp⟩⟩ =>
        obtain rfl : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt)
        rw [hj] at hp
        exact nomatch hp
    | .rule site _ _ => exact Empty.elim site
  exact hfail hd rfl

end AdmissibleNotComposable

end Controls

end Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps

/-! ## Axiom audit -/

#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.DerivFrom.holds_of_leaves
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.holds_of_derivFrom
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.DerivableTheoryMap.mapDerivFrom_bind
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.ScopeCtx.term_map
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TMap.transport
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TMap.transport_holds
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TMap.compDerivable
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TMap.transport_compDerivable
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TMap.Natural.compDerivable
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TMap.compTheoryMap
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.DerivableTheoryMap.toTMap
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TheoryMap.toAdmissibleTMap
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.DoublingTMap.doubling_transported
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.HypImp.id_transported
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.HypImp.k_transported
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.HypImp.k_transported_composed
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.HypImp.impTMapComposedNatural
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.AdmissibleNotComposable.no_theoryMap_GK
#print axioms Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.AdmissibleNotComposable.not_derivable_GH
