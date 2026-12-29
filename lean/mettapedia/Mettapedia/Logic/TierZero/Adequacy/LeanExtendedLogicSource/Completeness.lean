module

public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Soundness

/-!
# The page derives all of typed equality

Every typed equality of the specification is derivable on the page with the inferences of the environment
(`derivable_of_typedDefEq`): each constructor of `TypedDefEq` is one inference, with the same premises. The types of
the fields that the specification finds by its walk along the constructor's telescope are the substituted ones
(`Walk.parts`, `Walk.final`).

The environment's types, values and equations have to be closed (`EnvClosed`), since the inferences of the environment
hold under every renaming of the variables. They are closed in every environment that Lean's admission of declarations
builds from the empty one (`TypedEnvExt.envClosed_of_empty`).

With `means_of_derivable` this gives `derivable_iff_typedDefEq`, and for the other judgments `derivable_iff_means`: in
every context the page derives exactly the judgments that hold in it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean (DefinitionSafety)
open Lean4Lean (VLevel)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.Languages.Lean.Spec
open Mettapedia.TypeTheory.TelescopeJudgment

variable (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : ℕ) (safety : DefinitionSafety)

/-- **The extended page in an environment**: inferences of the page beside those of the environment. -/
def theory (rules : List Inference) : TSignature contexts (judgments (model Expr) extendedDecls) :=
  sum (signature (model Expr) extendedDecls rules) (environment pg E eqs U safety)

/-- What the sixteen inferences and the environment derive. -/
abbrev Derives : Sequents (model Expr) extendedDecls := Derivable (theory pg E eqs U safety extendedRows)

variable {pg E eqs U safety}

theorem derives_core : SaysCore (Derives pg E eqs U safety) :=
  (obeys_extended_iff.mp (respects_signature.mp (respects_sum.mp derivable_respects).1)).1

theorem derives_extended : SaysExtended (Derives pg E eqs U safety) :=
  (obeys_extended_iff.mp (respects_signature.mp (respects_sum.mp derivable_respects).1)).2

theorem derives_added {n : ℕ} {H ps : List J} {j : J} (h : Added pg E eqs U safety ps j)
    (premises : ∀ p ∈ ps, Derives pg E eqs U safety n H p) : Derives pg E eqs U safety n H j :=
  respects_environment.mp (respects_sum.mp derivable_respects).2 n H ps j h premises

theorem derives_level {n : ℕ} {H : List J} {l m : VLevel} (wf : l.WF U) (wf' : m.WF U) (same : l ≈ m) :
    Derives pg E eqs U safety n H (levelJ l m) :=
  derives_added (.level wf wf' same) nofun

/-- The level premises of a constant. -/
theorem derives_zip {n : ℕ} {H : List J} : ∀ {ls ms : List VLevel}, (∀ l ∈ ls, l.WF U) → (∀ m ∈ ms, m.WF U) →
    List.Forall₂ (· ≈ ·) ls ms → ∀ p ∈ (List.zipWith levelJ ls ms : List J), Derives pg E eqs U safety n H p
  | [], [], _, _, _ => nofun
  | l :: _, m :: _, wf, wf', .cons same sames => List.forall_mem_cons.mpr
      ⟨derives_level (wf l (.head _)) (wf' m (.head _)) same,
        derives_zip (fun k member => wf k (.tail _ member)) (fun k member => wf' k (.tail _ member)) sames⟩

theorem derives_levels {n : ℕ} {H : List J} {ls : List VLevel} (wf : ∀ l ∈ ls, l.WF U) :
    ∀ p ∈ (ls.map fun l => levelJ l l : List J), Derives pg E eqs U safety n H p := by
  intro p member
  obtain ⟨l, listed, rfl⟩ := List.mem_map.mp member
  exact derives_level (wf l listed) (wf l listed) rfl

/-- **Every typed equality is derivable** on the page. -/
theorem derivable_of_typedDefEq (closed : EnvClosed E eqs) {Γ : List LocalDecl} {e e' A : Expr}
    (h : TypedDefEq true pg E eqs U safety Γ e e' A) :
    Derives pg E eqs U safety Γ.length (hyps Γ) (e ≡ e' : A) := by
  induction h with
  | bvar found => exact derives_core.var (derivable_assumes _ _ _ (lookup_mem found))
  | symm _ ih => exact derives_core.symm ih
  | trans _ _ ih ih' => exact derives_core.trans ih ih'
  | sortDF wf wf' same => exact derives_core.sortEq (derives_level wf wf' same)
  | constDF found allowed wf wfs wfs' length same =>
    exact derives_added (.constant found allowed (closed.type_closed found) wf length (same.length_eq ▸ length))
      (derives_zip wfs wfs' same)
  | appDF _ _ ih ih' => exact derives_core.app ih ih'
  | @lamDF Γ A A' u b b' B _ _ ih ih' =>
    rw [hyps, lift_eq] at ih'
    exact derives_core.lam ih ih'
  | @forallEDF Γ A A' u b b' v _ _ ih ih' =>
    rw [hyps, lift_eq] at ih'
    exact derives_core.pi ih ih'
  | defeqDF _ _ ih ih' => exact derives_core.conv ih ih'
  | @beta Γ A e e' B _ _ ih ih' =>
    rw [hyps, lift_eq] at ih
    exact derives_core.beta ih ih'
  | @eta Γ A B e _ ih =>
    rw [lift_eq]
    exact derives_core.eta ih
  | proofIrrel _ _ _ ih ih' ih'' => exact derives_core.proofIrrel ih ih' ih''
  | delta found allowed value wf wf' wfs length =>
    exact derives_added (.unfolding found allowed value (closed.type_closed found) (closed.value_closed found value)
      wf wf' length) (derives_levels wfs)
  | extra holds allowed wf₁ wf₂ wf₃ wfs length =>
    obtain ⟨closed₁, closed₂, closed₃⟩ := closed.eqn_closed holds
    exact derives_added (.equation holds allowed closed₁ closed₂ closed₃ wf₁ wf₂ wf₃ length) (derives_levels wfs)
  | bvarZeta _ found => exact derives_extended.varZeta (derivable_assumes _ _ _ (vlookup_mem found))
  | letDF _ _ _ _ ih ih' ih'' => exact derives_extended.letE ih ih' ih''
  | zeta _ _ _ ih ih' => exact derives_extended.zeta ih ih'
  | natLitDF _ found _ ih => exact derives_added (.natLiteral found) (List.forall_mem_singleton.mpr ih)
  | strLitDF _ found _ ih =>
    obtain ⟨ci, found, allowed⟩ := found
    exact derives_added (.strLiteral found allowed) (List.forall_mem_singleton.mpr ih)
  | @projDF Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor i ls params indices s s' l F ΓT ΔC lT vT
      BC types domains bodies rest _ former ctor stands _ telescope inside hp hi hl hl' wf' wf _ _ hTypes hDomains
      hBodies start step next _ last _ allowed ihUnfolded ihType ihElement ihEarlier ihField =>
    let S : StructureDecl := ⟨tn, indU, nP, nI, ΓT, lT, isRec, ctorNm, ctorU, nF, ΔC, BC, T⟩
    have declared : S.DeclaredIn E :=
      ⟨⟨_, _, _, _, former⟩, ⟨_, ctor⟩, telescope, closed.type_closed former, closed.type_closed ctor⟩
    have walk : Walk ls ΔC BC (params ++ S.projections s i) (nP + i) types domains bodies :=
      ⟨hTypes, hDomains, hBodies, start, step, next⟩
    have inArgs : nP + i ≤ (params ++ S.projections s i).length := by
      rw [List.length_append, StructureDecl.length_projections, hp]
    obtain rfl : F = S.fieldType ls params s i :=
      (walk.final (by omega) inArgs last).trans (StructureDecl.fieldType_eq (S := S) hp le_rfl).symm
    have common : ∀ p ∈ [typed (S.app ls (params ++ indices)) (.sort (S.sort.inst ls)),
        s ≡ s' : S.app ls (params ++ indices), typed (S.fieldType ls params s i) (.sort l)] ++ S.unfolded ls vT,
        Derives pg E eqs U safety Γ.length (hyps Γ) p :=
      List.forall_mem_append.mpr
        ⟨List.forall_mem_cons.mpr ⟨ihType, List.forall_mem_cons.mpr ⟨ihElement, List.forall_mem_singleton.mpr ihField⟩⟩,
          fun p member => by
            obtain ⟨hidden, rfl⟩ := StructureDecl.mem_unfolded.mp member
            exact ihUnfolded hidden⟩
    by_cases never : projStructNeverProp pg (lT.inst ls)
    · exact derives_added (.field (S := S) declared stands wf inside hp hi hl hl' wf' never) common
    · refine derives_added
        (.proofField (S := S) declared stands wf inside hp hi hl hl' wf' (allowed.resolve_left never))
        (List.forall_mem_append.mpr ⟨common, fun p member => ?_⟩)
      obtain ⟨k, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨small, mentioned⟩ := StructureDecl.mem_mentionedBefore.mp listed
      obtain ⟨domain, body⟩ := walk.parts (k := nP + k) (by omega) inArgs (by omega)
      have earlier := ihEarlier ⟨nP + k, by omega⟩ (Nat.le_add_right _ _) never
        (by rw [body, bodyAt_depends]; exact mentioned)
      rw [domain, ← StructureDecl.fieldType_eq (S := S) hp small.le] at earlier
      exact earlier
  | @projBeta Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor i ls args F a ΔC BC
      types domains bodies _ former ctor telescope hl inside length here hTypes hDomains hBodies start step
      next _ _ _ ihArgs ihProjection ihArgument =>
    let S : StructureDecl := ⟨tn, indU, nP, nI, [], .zero, isRec, ctorNm, ctorU, nF, ΔC, BC, T⟩
    have declared : S.DeclaredIn E :=
      ⟨⟨_, _, _, _, former⟩, ⟨_, ctor⟩, telescope, closed.type_closed former, closed.type_closed ctor⟩
    have walk : Walk ls ΔC BC args (nP + nF) types domains bodies := ⟨hTypes, hDomains, hBodies, start, step, next⟩
    refine derives_added (.constructed (S := S) declared inside length here hl)
      (List.forall_mem_append.mpr ⟨List.forall_mem_cons.mpr ⟨ihProjection, List.forall_mem_singleton.mpr ihArgument⟩,
        fun p member => ?_⟩)
    obtain ⟨k, small, rfl⟩ := List.mem_mapIdx.mp member
    have argument := ihArgs ⟨k, by omega⟩
    rw [(walk.parts telescope.ge length.ge (by omega)).1, ← StructureDecl.argType_eq (S := S) small.le,
      show args.getD k (.sort .zero) = args[k] by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem small, Option.getD_some]] at argument
    exact argument
  | @structEta Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e ΔC BC _ former ctor telescope hl
      hp _ _ ih ih' =>
    let S : StructureDecl := ⟨tn, indU, nP, 0, [], .zero, false, ctorNm, ctorU, nF, ΔC, BC, T⟩
    have declared : S.DeclaredIn E :=
      ⟨⟨_, _, _, _, former⟩, ⟨_, ctor⟩, telescope, closed.type_closed former, closed.type_closed ctor⟩
    exact derives_added (.eta (S := S) declared rfl rfl hp hl)
      (List.forall_mem_cons.mpr ⟨ih, List.forall_mem_singleton.mpr ih'⟩)

/-- **The page derives exactly typed equality**: the fourteen inferences and those of the environment derive
`e ≡ e' : A` from the hypotheses of `Γ` exactly when the specification has it. -/
theorem derivable_iff_typedDefEq (closed : EnvClosed E eqs) (Γ : List LocalDecl) (e e' A : Expr) :
    Derives pg E eqs U safety Γ.length (hyps Γ) (e ≡ e' : A) ↔ TypedDefEq true pg E eqs U safety Γ e e' A :=
  ⟨means_of_derivable, derivable_of_typedDefEq closed⟩

/-- **In every context the page derives exactly the judgments that hold**, whatever their form. -/
theorem derivable_iff_means (closed : EnvClosed E eqs) (Γ : List LocalDecl) (j : J) :
    Derives pg E eqs U safety Γ.length (hyps Γ) j ↔ Means pg E eqs U safety Γ j := by
  refine ⟨means_of_derivable, fun h => ?_⟩
  unfold Means at h
  split at h
  · exact derivable_of_typedDefEq closed h
  · obtain ⟨i, rfl, found⟩ := h
    exact derivable_assumes _ _ _ (lookup_mem found)
  · exact derives_level h.1 h.2.1 h.2.2
  · obtain ⟨i, rfl, found⟩ := h
    exact derivable_assumes _ _ _ (vlookup_mem found)
  · exact h.elim

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
