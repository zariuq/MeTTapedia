module

public import Mettapedia.Languages.Lean.ConLecheModel.CheckedHistory
public import Mettapedia.Languages.Lean.ConLecheModel.TraceProducts
public import Mettapedia.Logic.TierZero.Adequacy.LeanSourceAgreement
public import Mettapedia.Languages.MM0.LeanLogic.Compiler
public import Mettapedia.Languages.MM0.LeanLogic.ArenaReplay

/-!
# Set-model soundness for authored Lean judgments

A model of an ordered environment interprets every successful source call.
This includes the source judgments carried by successful MM0 translations.
The latter statement is about the image of translation. An arbitrary MM0
proof has no such source witness.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel
open Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Logic.TierZero.Adequacy
open VModel LeanHypothetical

universe u v
variable {V : Type u} [SetTheory V] {M : VModel V} {env : VEnv} {U : Nat}

theorem answer_sound (ord : env.Ordered) (modelled : M.Models env)
    {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U))
    {a b A : VExpr} (answer : LeanLogicSource.answers env U LeanLogicSource.source
      ⟨Γ.length, hyps Γ, eqJ a b A⟩)
    {ns : List Nat} {ρ : List V} (sat : M.CtxSat ns Γ ρ) :
    M.eval ns ρ a = M.eval ns ρ b ∧ M.eval ns ρ a ∈ˢ M.eval ns ρ A :=
  IsDefEq.sound_of_ordered ord modelled formed
    ((LeanLogicSource.transform_iff env U (.of_ordered ord) Γ a b A).mp answer) sat

theorem no_false_hit [DecidablePred env.defeqs] (ord : env.Ordered)
    (modelled : M.Models env) (hints : LeanLogicSearch.Hints) (e : VExpr) (n : Nat) :
    (LeanLogicSearch.compare (.of_ordered ord) U hints [] e e vFalse).run n = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact no_false_of_model ord modelled U
    ⟨e, (LeanLogicSearch.found_iff (.of_ordered ord) U hints [] e e vFalse).mp ⟨n, hit⟩⟩

theorem wf_alone_is_insufficient :
    ∃ E : VEnv, E.WF ∧ ∃ e, LeanLogicSource.answers E 0 LeanLogicSource.source
      ⟨(0 : Nat), [], eqJ e e vFalse⟩ := by
  obtain ⟨E, wf, e, h⟩ := raw_VEnv_WF_inconsistent_via_axiom
  exact ⟨E, wf, e, (LeanLogicSource.transform_iff E 0 (.of_wf wf) [] e e vFalse).mpr h⟩


theorem cycles_also_suffice :
    ∃ E : VEnv, E.WF ∧ ∃ e, LeanLogicSource.answers E 0 LeanLogicSource.source
      ⟨(0 : Nat), [], eqJ e e vFalse⟩ := by
  obtain ⟨E, wf, e, h⟩ := raw_VEnv_WF_inconsistent_via_mutualDef
  exact ⟨E, wf, e, (LeanLogicSource.transform_iff E 0 (.of_wf wf) [] e e vFalse).mpr h⟩

open Mettapedia.Logic.TierZero.LogicalFramework (Frame)
open LeanExt.Owner Spec

variable {Γ : List VExpr} {a b T : VExpr} {ns : List Nat} {ρ : List V}

theorem replay_sound {E : Env} {eqs : Equation → Prop} [DecidablePred eqs]
    (closed : EnvClosed E eqs) (r : Realization E eqs env M)
    (formed : OnCtx Γ (env.IsType U)) (sat : M.CtxSat ns Γ ρ)
    {fr : Frame} {pg : ProjGuardPolicy} {cert : Certificate}
    (checked : Certificate.replay false pg E eqs fr
      (LeanSourceAgreement.coreClaim .safe U Γ a b T) cert = true) :
    M.eval ns ρ a = M.eval ns ρ b ∧ M.eval ns ρ a ∈ˢ M.eval ns ρ T :=
  answer_sound r.erasure.1 r.models formed
    ((LeanSourceAgreement.certificate_iff_logic (pg := pg) closed r.erasure fr).mp
      ⟨cert,checked⟩) sat

open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.LeanLogic

theorem translation_sound [DecidablePred env.defeqs] (ord : env.Ordered)
    (modelled : M.Models env) (formed : OnCtx Γ (env.IsType U)) (sat : M.CtxSat ns Γ ρ)
    {hints : LeanLogicSearch.Hints} {n : Nat} {hs : List Term}
    {sig : Kernel.TermSignature} {rules : Kernel.TheoremSignature} {ctx : Kernel.Context}
    (hit : (translate (.of_ordered ord) U hints n hs Γ a b T sig rules ctx).isSome) :
    Kernel.Derives sig (fun _ => none) rules ctx hs (judgment U Γ a b T) ∧
    M.eval ns ρ a = M.eval ns ρ b ∧ M.eval ns ρ a ∈ˢ M.eval ns ρ T := by
  obtain ⟨⟨_,src,tgt⟩,_⟩ := Option.isSome_iff_exists.mp hit
  exact ⟨tgt.derives,IsDefEq.sound_of_ordered ord modelled formed src sat⟩

/-- Model existence is proved separately for the concrete history. -/
theorem propext_consistency (hω : OmegaInaccessibles.{u}) (pg : ProjGuardPolicy) (U : Nat) :
    ¬ ∃ e, TypedHasType false pg
      (StdAxioms.env.extend (.axiomInfo propextName 0 canonicalPropextType false))
      StdAxioms.eqs U .safe [] e falseExpr := by
  obtain ⟨κ,mono,inacc⟩ := hω
  let _inst : SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ mono inacc
  obtain ⟨_,_,r⟩ := IffBlock.with_propext (V := ZFSet.{u})
  exact typedSpec_no_false_of_model r.erasure.1 r.models r.erasure.2.1

/-- A successful core admission history with the canonical blocks
supplies a single ordered erasure and a model for all later source calls.
In particular, no result of the checked MM0 producer can witness falsehood
in this environment. -/
theorem admitted_source {ds : List Check.Decl} {pg : ProjGuardPolicy} {fuel : Nat}
    (supported : CheckedHistory.supported ds)
    (admitted : Check.checkDecls false pg .standard fuel [] false [] ds = true) :
    ∃ v, ∃ N : VModel V, Realization (CheckedHistory.result ds).1
      (CheckedHistory.result ds).2 v N ∧
      (∀ U Γ a b T ns ρ, OnCtx Γ (v.IsType U) → N.CtxSat ns Γ ρ →
        LeanLogicSource.answers v U LeanLogicSource.source ⟨Γ.length,hyps Γ,eqJ a b T⟩ →
        N.eval ns ρ a = N.eval ns ρ b ∧ N.eval ns ρ a ∈ˢ N.eval ns ρ T) ∧
      (∀ U, ¬ ∃ e, v.HasType U [] e vFalse) := by
  obtain ⟨v,N,r⟩ := CheckedHistory.model (V := V) supported admitted
  exact ⟨v,N,r,fun _ _ _ _ _ _ _ formed sat answer =>
    answer_sound r.erasure.1 r.models formed answer sat,
    fun U => no_false_of_model r.erasure.1 r.models U⟩

theorem no_false_translation (ord : env.Ordered) (modelled : M.Models env)
    [DecidablePred env.defeqs] (U : Nat) (e : VExpr) (hints : LeanLogicSearch.Hints)
    (n : Nat) (hs : List Term) (sig : Kernel.TermSignature) (rules : Kernel.TheoremSignature)
    (ctx : Kernel.Context) :
    (translate (.of_ordered ord) U hints n hs [] e e vFalse sig rules ctx).isNone = true := by
  cases h : translate (.of_ordered ord) U hints n hs [] e e vFalse sig rules ctx with
  | none => rfl
  | some accepted => exact (no_false_of_model ord modelled U ⟨e,accepted.property.1⟩).elim

/-- A source equality at a dependent function type determines a unique
trace over any equivalent input domain and corresponding output fibres.
The codomain formation needed for transport follows from lean4lean's
inversion theorem. Both functions give the same answer at every input. -/
theorem answer_trace {W : Type v} [SetTheory W] {C : W} {D : W → W}
    (ord : env.Ordered) (modelled : M.Models env)
    (formed : OnCtx Γ (env.IsType U)) (sat : M.CtxSat ns Γ ρ)
    {A B f g : VExpr} (answer : LeanLogicSource.answers env U LeanLogicSource.source
      ⟨Γ.length,hyps Γ,eqJ f g (.forallE A B)⟩)
    (domain : Trace.Members (M.eval ns ρ A) ≃ Trace.Members C)
    (codomain : ∀ x : Trace.Members (M.eval ns ρ A),
      Trace.Members (M.eval ns (x.val :: ρ) B) ≃ Trace.Members (D (domain x).val)) :
    ∃! t : Trace.Members (Trace.product C D),
      ∀ x : Trace.Members (M.eval ns ρ A), ∃ y : Trace.Members (M.eval ns (x.val :: ρ) B),
        app (M.eval ns ρ f) x.val = y.val ∧ app (M.eval ns ρ g) x.val = y.val ∧
        Trace.fibre t.val (domain x).val = (codomain x y).val := by
  have src := (LeanLogicSource.transform_iff env U (.of_ordered ord) Γ f g (.forallE A B)).mp answer
  obtain ⟨dom,_,body⟩ := (src.isType ord formed).forallE_inv ord
  have types (x : V) (hx : x ∈ˢ M.eval ns ρ A) : IsTy (M.eval ns (x :: ρ) B) :=
    IsTy_of_mem_univ (IsDefEq.sound_of_ordered ord modelled
      (Γ := A :: Γ) ⟨formed,dom⟩ body (.cons sat hx)).2
  obtain ⟨same,typed⟩ := IsDefEq.sound_of_ordered ord modelled formed src sat
  let F : Trace.Members (piV (M.eval ns ρ A) (fun x => M.eval ns (x :: ρ) B)) :=
    ⟨M.eval ns ρ f,typed⟩
  let T := Trace.transport (D := D) types domain codomain F
  refine ⟨T,fun x => ?_,fun t agrees => ?_⟩
  · exact ⟨_,rfl,congrArg (fun z => app z x.val) same.symm,
      Trace.application (D := D) types domain codomain F x⟩
  · apply Subtype.ext
    rw [← Trace.eta t.property,← Trace.eta T.property]
    apply sigmaPairs_congr
    intro w hw
    obtain ⟨x,eq⟩ := domain.surjective ⟨w,hw⟩
    change Trace.fibre t.val (Subtype.val (⟨w,hw⟩ : Trace.Members C)) =
      Trace.fibre T.val (Subtype.val (⟨w,hw⟩ : Trace.Members C))
    rw [← eq]
    obtain ⟨y,ey,_,hy⟩ := agrees x
    rw [hy]
    refine Eq.trans ?_ (Trace.application (D := D) types domain codomain F x).symm
    exact congrArg (fun z => (codomain x z).val) (Subtype.ext ey.symm)

section Arena

open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (ArenaTheorem)
open ArenaReconstruct (envOfHistory reconstructTheorem)
open ArenaReplay (history history_closed opaqueTheorem)

/-- Installing only opaque declarations with checked bodies extends a
model at each step. No interpretation of extra axioms is required. -/
theorem opaque_history_model {decls : List VDefVal}
    (wf : env.WF' (decls.map VDecl.opaque)) :
    ∃ model : VModel V, model.Models env := by
  induction decls generalizing env with
  | nil =>
    cases wf
    exact ⟨VModel.empty, Models.empty⟩
  | cons ci ds ih =>
    rw [List.map_cons] at wf
    cases wf with
    | decl step prior =>
      obtain ⟨model, models⟩ := ih prior
      cases step with
      | «opaque» typed installed =>
        obtain ⟨next, valid, _⟩ :=
          Models.extend_opaque (VEnv.WF.ordered ⟨_,prior⟩) models typed installed
        exact ⟨next,valid⟩

/-- An export of successfully reconstructed theorems has a model in
any supplied set universe. Earlier declarations are available as opaque
constants with their actual types. This uses the reconstruction result
at every prefix, beyond replay of the public MMB equalities. -/
theorem arena_history_model {ds : List ArenaTheorem} {ss : List ArenaStatement.PublicStatement}
    (built : ArenaStatement.buildStatements ds = .ok ss)
    (checks : ∀ earlier d later, ds = earlier ++ d :: later →
      ∃ fuel deriv, reconstructTheorem (history earlier) (history_closed earlier) d fuel = .ok deriv) :
    (envOfHistory (history ds)).Ordered ∧
      ∃ model : VModel V, model.Models (envOfHistory (history ds)) := by
  have nd := (ArenaReplay.names_nodup (hist := []) (seen := []) (ds := ds) built).1
  have wf := ArenaReplay.history_wf nd checks
  refine ⟨VEnv.WF.ordered ⟨_,wf⟩, opaque_history_model (decls := ds.reverse.map opaqueTheorem) ?_⟩
  simpa only [List.map_map, Function.comp_def] using wf

end Arena

#print axioms arena_history_model

#print axioms answer_trace

#print axioms admitted_source
#print axioms no_false_translation

#print axioms answer_sound
#print axioms replay_sound
#print axioms translation_sound
#print axioms propext_consistency
#print axioms wf_alone_is_insufficient
#print axioms cycles_also_suffice

end Mettapedia.Languages.Lean.ConLecheModel
