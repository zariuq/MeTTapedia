module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.DelimitedControl
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic

/-!
# Constructive Compilation of Higher-Order Conditional Ind(GSLT) to Reflective Transform

This module formalizes the general, constructive compilation from Higher-Order Conditional
Ind(GSLT) theories (combining arbitrary-shape conditional equations under native object
binders, conditional rewrite rules, arbitrary pointwise `each` premises, unified `step`
(`~>`) and `path` (`~>*`) premises modulo equations, transitive local-assumption cones
`hypLive`, and stratified negation `absent`) directly into nondeterministic higher-order
constraint multiset rewriting (`RuleSyntax.Transition`) with first-class quotation (`@`),
activation (`*`), and acting transforms (`RuleSyntax.Reflection.Acting`).

Core design principle: nondeterministic `RuleSyntax.Transition` carries rewrite branching,
bidirectional equational exchange, and rule choice directly without a monolithic global
normalizer or global backtracking wrapper, reserving explicit delimited control (`all`/`one`)
exclusively for scoped reflection and exhaustive lower-stratum absence queries.

## Architecture

1. **Section 1 (`GuardedBridge`)**: Generalized context-indexed and guarded strong
   bisimulation for `RuleSyntax.Transition` over `Frames.contextual S`, supporting arbitrary
   native binder contexts `Γ : Ctx S`, weakened/renamed metavariable patterns under binders
   (`GuardedMatchable`), `tell` equations (both equality guards and pattern-binding tells),
   and native `Check.predicate .none` (`absent`) guards with check-only pattern variables.
2. **Section 2 (`ReflectionSeparation`)**: Native HO reflective target signature `TargetSig`,
   quoted inertness (`quoted_rule_inert`, `quoted_continuation_inert`), genuine capture-avoiding
   activation (`activation_fires_continuation`, `activation_capture_avoiding`), quotation
   cancellation bridge, and strict mathematical separation against finite dead-data tag-dispatch
   embeddings (`abstract_embedding_vs_reflection_separation`,
   `no_finite_dead_data_table_captures_ho_activation`).
3. **Section 3 (`HOGSLT`)**: General Higher-Order Conditional Ind(GSLT) specification over
   arbitrary constructors, native binders, and a single unified `HOPremise` type; transitive
   context-dependency cone `hypLive` with exact preservation (`hypLive_cone_adequate`);
   stratified negation fixpoint semantics, uniqueness (`stratified_model_unique`),
   stratification independence (`stratified_rank_independent`), and delimited `all`-scope
   absence bridge (`delimited_all_empty_iff_absent`).
4. **Section 4 (`Compilation`)**: Unified CPS compilation `compileHOGSLT` onto genuine
   `RuleSyntax.Program (Terms TargetSig)` with single-pass generic `$mode` congruence,
   bidirectional `(same)`/`(exchange)`/`(step)` focus, 2-rule `reach` (`~>*`), native HO
   continuation-passing `each`, context-free pruning outside `hypLive`, and on-demand
   query-scoped finite lower backgrounds (`ScopedLowerBackground`, `onDemandBg`,
   `onDemandBg_from_delimited_exhaustion`); exact soundness and completeness
   (`condEq_nondet_focus_adequate`, `each_ho_continuation_adequate`,
   `unified_step_and_path_adequate`, `stratified_absent_adequate`,
   `stratified_absent_global_finite_corollary`, `hypLive_compiled_adequate`).
5. **Section 5 (`TableCollapse`)**: `O(1)` 2-rule table-driven head dispatch (`tableHitRule` +
   `tableMissRule` using `tell` and `absent`) vs `O(N)` `2N + 1`-rule per-head expansion
   (`table_mismatch_collapse_equiv`).
6. **Section 6 (`InfiniteSearchBoundary`, `SiteFinitenessAudit`, `SimplePaths`, `Controls`)**:
   - Honest boundary for recursively enumerable / unbounded-search lower strata
     (`finite_termination_certifies_absent`, `unbounded_witness_depth_no_uniform_fuel`,
     `uniform_fuel_absent_unsound_on_unbounded_stratum`);
   - Compiled `RuleSyntax` site-set finiteness audit (`compileHOGSLTDepth_finite`,
     `compileHOGSLT_fo_finite_adequate`, `compileHOGSLT_depth_infinite_when_binders`);
   - Simple-path visited-continuation `~>*` (`simplePath_iff_reflTransGen`,
     `simplePath_length_lt_card`, `path_simple_visited_adequate`);
   - Eight positive and six negative separating controls proved constructively end-to-end
     on `RuleSyntax.Transition`, including a nonzero-stratum (`k = 1`) infinite-carrier
     application (`posControl_nonzero_stratum_infinite_carrier`) where no global finite
     lower background exists and a cyclic simple-path control (`posControl_simple_path_breaks_cycle`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.GSLTCompilation

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Interface (Frames)
open Interface.Frames (Frame contextual)
open Contextual (Terms declarations canonical canonicalOpening canonical_fresh copair)
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)
open DelimitedControl.GroundBridge (ground label label_injective label_at
  unincludeTerm unincludeArgs includeTerm_unincludeTerm includeArgs_unincludeArgs
  unincludeTerm_includeTerm unincludeArgs_includeArgs unincludeTerm_bind
  argsToSub_unincludeArgs MentionsMeta MentionsMetaArgs mentionsMeta_rename
  mentionsMetaArgs_renameArgs mentionsMeta_generator_iff
  instantiate_rigid_of_agree instantiateArgs_rigid_of_agree)

/-! ## Section 1: Generalized Context-Indexed & Guarded Ground Bridge -/

namespace GuardedBridge

section Generic

variable {S : Signature}

/-- A closed-or-scoped ground atom carrying its native binder context `Γ`. -/
abbrev ScopedAtom (S : Signature) (atomSort : S.Srt) : Type :=
  Σ Γ : Ctx S, Term S Γ atomSort

/-- Embed a scoped ground atom into any declaration frame as a rigid observation. -/
def scopedLabel (a : Frame S) {atomSort : S.Srt} (x : ScopedAtom S atomSort) : Terms S a :=
  label a x.2

theorem scopedLabel_injective (a : Frame S) {atomSort : S.Srt} :
    Function.Injective (fun x : ScopedAtom S atomSort => scopedLabel a x) := by
  intro ⟨Γ₁, t₁⟩ ⟨Γ₂, t₂⟩ h
  have hΓ : Γ₁ = Γ₂ := (Sigma.mk.inj h).1
  subst hΓ
  have ht : label a t₁ = label a t₂ := h
  exact Sigma.ext rfl (heq_of_eq (label_injective a ht))

theorem scopedLabel_at {a b : Frame S} (σ : Assignment a.arity b.arity)
    {atomSort : S.Srt} (x : ScopedAtom S atomSort) :
    instantiateObservation σ (scopedLabel a x) = scopedLabel b x :=
  label_at σ x.2

/-- Injectivity of lifted renamings preserves injectivity under binders. -/
theorem liftRen_injective {Srt : Type} {Γ Δ : List Srt}
    {ρ : (s : Srt) → Var Γ s → Var Δ s}
    (hInj : ∀ s, Function.Injective (ρ s)) :
    ∀ (bs : List Srt) (s : Srt), Function.Injective (liftRen ρ bs s)
  | [], s => hInj s
  | _ :: bs, s => by
      intro v₁ v₂ hEq
      cases v₁ with
      | zero =>
          cases v₂ with
          | zero => rfl
          | succ _ => cases hEq
      | succ w₁ =>
          cases v₂ with
          | zero => cases hEq
          | succ w₂ =>
              exact congrArg Var.succ (liftRen_injective hInj bs s (Var.succ.inj hEq))

mutual
/-- Injective renamings act injectively on terms. -/
theorem rename_injective {Γ Δ : Ctx S} {s : S.Srt} {ρ : Ren S Γ Δ}
    (hInj : ∀ srt, Function.Injective (ρ srt)) :
    ∀ {t₁ t₂ : Term S Γ s}, rename ρ t₁ = rename ρ t₂ → t₁ = t₂
  | .var v₁, .var v₂, h =>
      congrArg Term.var (hInj s (Term.var.inj h))
  | .var _, .op _ _, h => nomatch h
  | .op _ _, .var _, h => nomatch h
  | .op o₁ args₁, .op o₂ args₂, h => by
      have hO : o₁ = o₂ := (Term.op.inj h).1
      subst hO
      exact congrArg (Term.op o₁) (renameArgs_injective hInj (eq_of_heq (Term.op.inj h).2))

theorem renameArgs_injective {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} {ρ : Ren S Γ Δ}
    (hInj : ∀ srt, Function.Injective (ρ srt)) :
    ∀ {args₁ args₂ : Args S as Γ}, renameArgs ρ args₁ = renameArgs ρ args₂ → args₁ = args₂
  | .nil, .nil, _ => rfl
  | .cons (bs := bs) h₁ t₁, .cons h₂ t₂, h => by
      have hp := Args.cons.inj h
      exact congrArg₂ Args.cons
        (rename_injective (liftRen_injective hInj bs) hp.1)
        (renameArgs_injective hInj hp.2)
end

mutual
/-- If renaming a contextual term lands in the rigid ground image, then the original
term was already in the rigid ground image and its ground preimage renames to the target. -/
theorem rigid_of_rename_rigid {B : Frame S} :
    ∀ {Γ Δ : Ctx S} {s : S.Srt} (ρ : Ren S Γ Δ)
      (u : Term (signature S B.arity) Γ s) (t : Term S Δ s),
      rename (S := signature S B.arity) ρ u = Rigid.includeTerm B.arity t →
      ∃ g : Term S Γ s, u = Rigid.includeTerm B.arity g ∧ rename ρ g = t
  | _, _, _, ρ, .var v, t, h => by
      cases t with
      | var w =>
          cases h
          exact ⟨.var v, rfl, rfl⟩
      | op _ _ => cases h
  | _, _, _, ρ, .op (.inl o) args, t, h => by
      cases t with
      | var _ => cases h
      | op o' targs =>
          have hO : o = o' := Sum.inl.inj (Term.op.inj h).1
          subst hO
          obtain ⟨gArgs, hU, hR⟩ := rigidArgs_of_renameArgs_rigid ρ args targs (eq_of_heq (Term.op.inj h).2)
          exact ⟨.op o gArgs, congrArg (Term.op (S := signature S B.arity) (.inl o)) hU,
            congrArg (Term.op o) hR⟩
  | _, _, _, _, .op (.inr _) _, t, h => by
      cases t with
      | var _ => cases h
      | op _ _ => cases (Term.op.inj h).1

theorem rigidArgs_of_renameArgs_rigid {B : Frame S} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (ρ : Ren S Γ Δ)
      (args : Args (signature S B.arity) as Γ) (targs : Args S as Δ),
      renameArgs (S := signature S B.arity) ρ args = Rigid.includeArgs B.arity targs →
      ∃ gArgs : Args S as Γ, args = Rigid.includeArgs B.arity gArgs ∧ renameArgs ρ gArgs = targs
  | _, _, _, _, .nil, .nil, _ => ⟨.nil, rfl, rfl⟩
  | _, _, _, ρ, .cons (bs := bs) hd tl, .cons thd ttl, h => by
      have hp := Args.cons.inj h
      obtain ⟨ghd, hUhd, hRhd⟩ := rigid_of_rename_rigid (liftRen ρ bs) hd thd hp.1
      obtain ⟨gtl, hUtl, hRtl⟩ := rigidArgs_of_renameArgs_rigid ρ tl ttl hp.2
      exact ⟨.cons ghd gtl, congrArg₂ Args.cons hUhd hUtl, congrArg₂ Args.cons hRhd hRtl⟩
end

mutual
/-- Pattern terms that invert uniquely against rigid ground terms: object variables,
rigid operators, schematic generators, AND injectively renamed generators (such as
weakened outer metavariables occurring beneath object binders). -/
inductive GuardedMatchable {F : Frame S} :
    {Γ : Ctx S} → {sort : S.Srt} → Term (signature S F.arity) Γ sort → Prop where
  | var {Γ : Ctx S} {sort : S.Srt} (i : Var Γ sort) : GuardedMatchable (.var i)
  | op {Γ : Ctx S} {sort : S.Srt} (o : S.Op sort)
      {args : Args (signature S F.arity) (S.arity o) Γ} :
      GuardedMatchableArgs args → GuardedMatchable (.op (.inl o) args)
  | gen (v : F.Names) : GuardedMatchable (generator F.arity v)
  | renGen {Γ : Ctx S} (v : F.Names) (ρ : Ren S (F.arity v).1 Γ)
      (hInj : ∀ s, Function.Injective (ρ s)) :
      GuardedMatchable (rename ρ (generator F.arity v))

inductive GuardedMatchableArgs {F : Frame S} :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
      Args (signature S F.arity) as Γ → Prop where
  | nil {Γ : Ctx S} : GuardedMatchableArgs (Args.nil (S := signature S F.arity) (Γ := Γ))
  | cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {h : Term (signature S F.arity) (bs ++ Γ) s}
      {t : Args (signature S F.arity) as Γ} :
      GuardedMatchable h → GuardedMatchableArgs t → GuardedMatchableArgs (.cons h t)
end

/-- Helper: weakening a matchable generator under an extra binder stays `GuardedMatchable`. -/
theorem guardedMatchable_weaken_gen {F : Frame S} (v : F.Names) (t : S.Srt) :
    GuardedMatchable (weaken (S := signature S F.arity) (t := t) (generator F.arity v)) :=
  GuardedMatchable.renGen v (fun _ i => .succ i) (fun _ _ _ h => Var.succ.inj h)

mutual
/-- Any two assignments mapping the same `GuardedMatchable` pattern to the same ground
term agree with a unique ground image on every metavariable mentioned in the pattern. -/
theorem guardedMatch_invert_unique {F B B' : Frame S}
    {σ : Assignment F.arity B.arity} {σ' : Assignment F.arity B'.arity} :
    ∀ {Γ : Ctx S} {sort : S.Srt} {pat : Term (signature S F.arity) Γ sort},
      GuardedMatchable pat →
      ∀ {t : Term S Γ sort},
        instantiate σ pat = Rigid.includeTerm B.arity t →
        instantiate σ' pat = Rigid.includeTerm B'.arity t →
        ∀ v, MentionsMeta v pat →
          ∃ g : Term S (F.arity v).1 (F.arity v).2,
            σ v = Rigid.includeTerm B.arity g ∧ σ' v = Rigid.includeTerm B'.arity g
  | _, _, _, .var _, _, _, _, _, hm => nomatch hm
  | _, _, _, .gen w, t, h1, h2, v, hm => by
      obtain rfl := (mentionsMeta_generator_iff v w).mp hm
      rw [instantiate_generator] at h1 h2
      exact ⟨t, h1, h2⟩
  | _, _, _, .renGen w ρ hInj, t, h1, h2, v, hm => by
      have hvw : v = w := (mentionsMeta_generator_iff v w).mp (mentionsMeta_rename v ρ _ hm)
      subst hvw
      rw [ContextualFamily.instantiate_rename, instantiate_generator] at h1 h2
      obtain ⟨g1, hg1, hr1⟩ := rigid_of_rename_rigid ρ (σ v) t h1
      obtain ⟨g2, hg2, hr2⟩ := rigid_of_rename_rigid ρ (σ' v) t h2
      have hEqG : g1 = g2 := rename_injective hInj (hr1.trans hr2.symm)
      subst hEqG
      exact ⟨g1, hg1, hg2⟩
  | _, _, _, .op o hargs, t, h1, h2, v, hm => by
      cases t with
      | var => cases h1
      | op o' targs =>
          have hEqO : o = o' := Sum.inl.inj (Term.op.inj h1).1
          subst hEqO
          have h1' : instantiateArgs σ _ = Rigid.includeArgs B.arity targs :=
            eq_of_heq (Term.op.inj h1).2
          have h2' : instantiateArgs σ' _ = Rigid.includeArgs B'.arity targs :=
            eq_of_heq (Term.op.inj h2).2
          exact guardedMatch_invertArgs_unique hargs targs h1' h2' v hm

theorem guardedMatch_invertArgs_unique {F B B' : Frame S}
    {σ : Assignment F.arity B.arity} {σ' : Assignment F.arity B'.arity} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {pats : Args (signature S F.arity) as Γ},
      GuardedMatchableArgs pats →
      ∀ (ts : Args S as Γ),
        instantiateArgs σ pats = Rigid.includeArgs B.arity ts →
        instantiateArgs σ' pats = Rigid.includeArgs B'.arity ts →
        ∀ v, MentionsMetaArgs v pats →
          ∃ g : Term S (F.arity v).1 (F.arity v).2,
            σ v = Rigid.includeTerm B.arity g ∧ σ' v = Rigid.includeTerm B'.arity g
  | _, _, _, .nil, _, _, _, _, hm => nomatch hm
  | _, _, _, .cons hp hps, .cons _ _, h1, h2, v, hm => by
      have p1 := Args.cons.inj h1
      have p2 := Args.cons.inj h2
      rcases hm with hHead | hTail
      · exact guardedMatch_invert_unique hp p1.1 p2.1 v hHead
      · exact guardedMatch_invertArgs_unique hps _ p1.2 p2.2 v hTail
end

/-- Metavariables covered by `take` or `read` patterns. -/
def TakeReadVar (r : Rule (Terms S)) (v : r.locals.Names) : Prop :=
  ∃ obs ∈ r.body.take ++ r.body.read, MentionsMeta v obs.2.2

/-- Metavariables covered by the RHS of a `tell` equation. -/
def TellRhsVar (r : Rule (Terms S)) (v : r.locals.Names) : Prop :=
  ∃ e ∈ r.body.tell, MentionsMeta v e.2.2.2

/-- Metavariables determined by `take`, `read`, or `tell` information. -/
def InfoVar (r : Rule (Terms S)) (v : r.locals.Names) : Prop :=
  TakeReadVar r v ∨ TellRhsVar r v

/-- A guarded well-formed `RuleSyntax.Rule`:
* rigid/renamed-generator `take` and `read` patterns of sort `atomSort` (at any binder context `Γ`);
* `tell` equations `(observe tL, observe tR)` where `tL` mentions only `TakeReadVar`s and
  `tR` is `GuardedMatchable` (supporting both equality checks `(= $s $t)` and pattern-binding
  tells `(= $a (app $h $v))`);
* `checks` consisting of covered equalities or `Check.predicate .none` (`absent`) over
  `GuardedMatchable` patterns of sort `atomSort` (allowing uncovered check-only pattern vars);
* `produce` atoms of sort `atomSort` mentioning only `InfoVar`s. -/
structure GuardedWellFormedRule (atomSort : S.Srt) (r : Rule (Terms S)) : Prop where
  noCollect : r.collect = []
  atMostOneRead : r.body.read.length ≤ 1
  takeShape : ∀ obs ∈ r.body.take,
    ∃ (Γ : Ctx S) (t : Term (signature S r.locals.arity) Γ atomSort),
      obs = observe t ∧ GuardedMatchable t
  readShape : ∀ obs ∈ r.body.read,
    ∃ (Γ : Ctx S) (t : Term (signature S r.locals.arity) Γ atomSort),
      obs = observe t ∧ GuardedMatchable t
  tellShape : ∀ e ∈ r.body.tell,
    ∃ (Γ : Ctx S) (srt : S.Srt)
      (tL tR : Term (signature S r.locals.arity) Γ srt),
      e = (observe tL, observe tR) ∧
      (∀ v, MentionsMeta v tL → TakeReadVar r v) ∧
      GuardedMatchable tR
  checkShape : ∀ c ∈ r.body.checks,
    (∃ (Γ : Ctx S) (srt : S.Srt)
      (tL tR : Term (signature S r.locals.arity) Γ srt),
      c = .equal (observe tL) (observe tR) ∧
      (∀ v, MentionsMeta v tL → InfoVar r v) ∧
      (∀ v, MentionsMeta v tR → InfoVar r v)) ∨
    (∃ (Γ : Ctx S) (pat : Term (signature S r.locals.arity) Γ atomSort),
      c = .predicate .none (observe pat) ∧ GuardedMatchable pat)
  prodShape : ∀ obs ∈ r.body.produce,
    ∃ (Γ : Ctx S) (t : Term (signature S r.locals.arity) Γ atomSort),
      obs = observe t ∧ (∀ v, MentionsMeta v t → InfoVar r v)
  checkVarInhabited : ∀ v : r.locals.Names,
    ¬ InfoVar r v → Nonempty (Term S (r.locals.arity v).1 (r.locals.arity v).2)

/-- Ground check satisfaction for a guarded rule against a ground multiset `M`:
* `.equal l r` holds under `hG`;
* `.predicate .none pat` (`absent`) holds iff NO ground extension `hExt` agreeing with
  `hG` on `InfoVar r` matches ANY atom `m ∈ M`. -/
def GroundChecksHold (atomSort : S.Srt) (r : Rule (Terms S))
    (M : Multiset (ScopedAtom S atomSort))
    (hG : Assignment r.locals.arity (ground S).arity) : Prop :=
  ∀ c ∈ r.body.checks,
    match c with
    | .equal l rhs => instantiateObservation hG l = instantiateObservation hG rhs
    | .predicate .none pat =>
        ∀ (hExt : Assignment r.locals.arity (ground S).arity),
          (∀ v, InfoVar r v → hExt v = hG v) →
          ∀ m ∈ M, instantiateObservation hExt pat ≠ scopedLabel (ground S) m
    | _ => False

/-- Ground firing of a guarded `RuleSyntax.Rule` on a multiset `M`. -/
def GuardedGroundFires (atomSort : S.Srt) (r : Rule (Terms S))
    (M : Multiset (ScopedAtom S atomSort))
    (taken read made : List (ScopedAtom S atomSort)) : Prop :=
  ∃ hG : Assignment r.locals.arity (ground S).arity,
    r.body.take.map (instantiateObservation hG) = taken.map (scopedLabel (ground S)) ∧
    r.body.read.map (instantiateObservation hG) = read.map (scopedLabel (ground S)) ∧
    (∀ e ∈ r.body.tell, instantiateObservation hG e.1 = instantiateObservation hG e.2) ∧
    GroundChecksHold atomSort r M hG ∧
    r.body.produce.map (instantiateObservation hG) = made.map (scopedLabel (ground S))

/-- Guarded multiset rewriting step induced by a `RuleSyntax.Program` on scoped atoms. -/
def GuardedMultisetStep (atomSort : S.Srt) (P : RuleSyntax.Program (Terms S))
    (M M' : Multiset (ScopedAtom S atomSort)) : Prop :=
  open scoped Classical in
  ∃ r ∈ P, ∃ taken read made : List (ScopedAtom S atomSort),
    GuardedGroundFires atomSort r M taken read made ∧
    Multiset.ofList taken + Multiset.ofList read ≤ M ∧
    M' = M - Multiset.ofList taken + Multiset.ofList made

/-- Exact `n`-step relation for step-indexed soundness proofs. -/
inductive StepN {α : Type} (R : α → α → Prop) : ℕ → α → α → Prop where
  | zero {x : α} : StepN R 0 x x
  | succ {n : ℕ} {x y z : α} : R x y → StepN R n y z → StepN R (n + 1) x z

theorem stepN_to_reflTransGen {α : Type} {R : α → α → Prop} {n : ℕ} {x y : α}
    (h : StepN R n x y) : Relation.ReflTransGen R x y := by
  induction h with
  | zero => exact .refl
  | succ h1 _ ih => exact .head h1 ih

theorem reflTransGen_to_stepN {α : Type} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) : ∃ n, StepN R n x y := by
  induction h with
  | refl => exact ⟨0, .zero⟩
  | tail _ hLast ih =>
      obtain ⟨n, hn⟩ := ih
      have hApp : ∀ {k : ℕ} {a b c : α}, StepN R k a b → R b c → StepN R (k + 1) a c := by
        intro k a b c hab hbc
        induction hab with
        | zero => exact .succ hbc .zero
        | succ h1 _ ih' => exact .succ h1 (ih' hbc)
      exact ⟨n + 1, hApp hn hLast⟩

/-- Every solution of `w.knowledge` evaluates occurrence `o` to the scoped ground atom `a`. -/
def ScopedCarries {O : Type} {atomSort : S.Srt}
    (w : RuleSyntax.State (Terms S) O) (o : O) (a : ScopedAtom S atomSort) : Prop :=
  ∀ (b : Frame S) (σ : Assignment w.frame.arity b.arity),
    (contextual S).Models σ w.knowledge →
    instantiateObservation σ (w.label o) = scopedLabel b a

/-- A `RuleSyntax.State` carries a scoped ground multiset `M` when its knowledge is
solvable and every present occurrence denotes a scoped ground atom whose bag is `M`. -/
def ScopedCarriesBag {O : Type} {atomSort : S.Srt}
    (w : RuleSyntax.State (Terms S) O) (M : Multiset (ScopedAtom S atomSort)) : Prop :=
  (contextual S).Solvable w.knowledge ∧
  ∃ term : O → ScopedAtom S atomSort,
    (∀ o ∈ w.present, ScopedCarries w o (term o)) ∧
    w.present.val.map term = M

/-- Construct a grounded initial `RuleSyntax.State` over `Nat` from a list of scoped atoms. -/
def initScopedState {atomSort : S.Srt} (defaultAtom : ScopedAtom S atomSort)
    (atoms : List (ScopedAtom S atomSort)) : RuleSyntax.State (Terms S) Nat where
  frame := ground S
  knowledge := []
  present := Finset.range atoms.length
  label i := scopedLabel (ground S) (atoms[i]?.getD defaultAtom)

theorem carriesBag_initScopedState {atomSort : S.Srt}
    (defaultAtom : ScopedAtom S atomSort) (atoms : List (ScopedAtom S atomSort)) :
    ScopedCarriesBag (initScopedState defaultAtom atoms) (Multiset.ofList atoms) := by
  have hSolv : (contextual S).Solvable (initScopedState defaultAtom atoms).knowledge :=
    ⟨ground S, (fun e : Empty => nomatch e), fun _ h => nomatch h⟩
  refine ⟨hSolv, fun i => atoms[i]?.getD defaultAtom, ?_, ?_⟩
  · intro o _ b σ _
    exact scopedLabel_at σ _
  · have hVal : (Finset.range atoms.length).val = Multiset.ofList (List.range atoms.length) := rfl
    rw [initScopedState, hVal]
    change Multiset.ofList ((List.range atoms.length).map (fun i => atoms[i]?.getD defaultAtom)) =
      Multiset.ofList atoms
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [hi2]

/-! ### Private combinatorial helpers for occurrence selection and relabeling -/

private theorem exists_occs_of_le_map {O α : Type} [DecidableEq O]
    {s : Finset O} {f : O → α} :
    ∀ {l : List α}, Multiset.ofList l ≤ s.val.map f →
      ∃ os : List O, os.Nodup ∧ (∀ o ∈ os, o ∈ s) ∧ os.map f = l
  | [], _ => ⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl⟩
  | b :: bs, hle => by
      have hb : b ∈ s.val.map f := Multiset.mem_of_le hle (by simp)
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      have hErase : s.val = a ::ₘ (s.erase a).val := (Multiset.cons_erase ha).symm
      rw [hErase, Multiset.map_cons] at hle
      have hle' : Multiset.ofList bs ≤ (s.erase a).val.map f :=
        (Multiset.cons_le_cons_iff (f a)).mp hle
      obtain ⟨os, hnd, hsub, hmap⟩ := exists_occs_of_le_map hle'
      refine ⟨a :: os,
        List.nodup_cons.mpr ⟨fun hmem => (Finset.mem_erase.mp (hsub a hmem)).1 rfl, hnd⟩,
        fun o ho => ?_, by simp [hmap]⟩
      rcases List.mem_cons.mp ho with rfl | hrest
      · exact ha
      · exact Finset.mem_of_mem_erase (hsub o hrest)

private theorem reserve_fresh {O : Type} [DecidableEq O] [Infinite O]
    (avoid : Finset O) :
    ∀ n : Nat, ∃ os : List O, os.length = n ∧ os.Nodup ∧ ∀ o ∈ os, o ∉ avoid
  | 0 => ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | n + 1 => by
      obtain ⟨os, hlen, hnd, hfree⟩ := reserve_fresh avoid n
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (avoid ∪ os.toFinset)
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hx
      refine ⟨x :: os, by simp [hlen], List.nodup_cons.mpr ⟨hx.2, hnd⟩, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact hx.1
      · exact hfree y hrest

private theorem map_zip_eq_iff {α β γ : Type} (f : α → γ) (g : β → γ) :
    ∀ (xs : List α) (ys : List β),
      xs.map f = ys.map g →
      xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, f p.1 = g p.2
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      have hcons := List.cons.inj h
      have ih := map_zip_eq_iff f g xs ys hcons.2
      refine ⟨congrArg Nat.succ ih.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact hcons.1
      · exact ih.2 p hrest

private def relabelScoped {O α : Type} [DecidableEq O]
    (term : O → α) (made : List O) (madeVals : List α) (o : O) : α :=
  match (made.zip madeVals).find? (fun p => p.1 == o) with
  | some (_, v) => v
  | none => term o

private theorem relabel_scoped_bag {O α : Type} [DecidableEq O]
    {present : Finset O} {taken made : List O}
    (term : O → α) {madeVals : List α}
    (hTakenNd : taken.Nodup) (hTakenSub : ∀ o ∈ taken, o ∈ present)
    (hMadeNd : made.Nodup) (hMadeFresh : ∀ o ∈ made, o ∉ present)
    (hMadeLen : made.length = madeVals.length) :
    open scoped Classical in
    (∀ o ∈ present, o ∉ made → relabelScoped term made madeVals o = term o) ∧
    (∀ p ∈ made.zip madeVals, relabelScoped term made madeVals p.1 = p.2) ∧
    ((present \ taken.toFinset) ∪ made.toFinset).val.map (relabelScoped term made madeVals) =
      present.val.map term - Multiset.ofList (taken.map term) + Multiset.ofList madeVals := by
  classical
  let nextPresent := (present \ taken.toFinset) ∪ made.toFinset
  let term' := relabelScoped term made madeVals
  change (∀ o ∈ present, o ∉ made → term' o = term o) ∧
    (∀ p ∈ made.zip madeVals, term' p.1 = p.2) ∧
    nextPresent.val.map term' =
      present.val.map term - Multiset.ofList (taken.map term) + Multiset.ofList madeVals
  have hFindNone : ∀ {o : O}, o ∉ made →
      (made.zip madeVals).find? (fun p => p.1 == o) = none := by
    intro o ho
    rw [List.find?_eq_none]
    intro p hp
    simp only [beq_iff_eq]
    intro heq
    exact ho (heq ▸ (List.of_mem_zip hp).1)
  have hFindSome : ∀ {l : List O} {vs : List α}, l.Nodup → l.length = vs.length →
      ∀ p ∈ l.zip vs, (l.zip vs).find? (fun q => q.1 == p.1) = some p := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hp; simp at hp
    | cons a as ih =>
        intro vs hnd hlen p hp
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            rcases List.mem_cons.mp hp with rfl | hrest
            · simp
            · have hne : (a == p.1) = false := by
                simp only [beq_eq_false_iff_ne]
                intro hEq
                exact (List.nodup_cons.mp hnd).1 (hEq ▸ (List.of_mem_zip hrest).1)
              simp only [List.zip_cons_cons, List.find?_cons, hne]
              exact ih (List.nodup_cons.mp hnd).2 (Nat.succ.inj hlen) p hrest
  have hOld : ∀ o ∈ present, o ∉ made → term' o = term o := by
    intro o _ hnm
    simp [term', relabelScoped, hFindNone hnm]
  have hNew : ∀ p ∈ made.zip madeVals, term' p.1 = p.2 := by
    intro p hp
    simp [term', relabelScoped, hFindSome hMadeNd hMadeLen p hp]
  refine ⟨hOld, hNew, ?_⟩
  have hDisj : Disjoint (present \ taken.toFinset) made.toFinset := by
    rw [Finset.disjoint_left]
    intro o ho hmade
    exact hMadeFresh o (List.mem_toFinset.mp hmade) (Finset.mem_sdiff.mp ho).1
  have hUnion : nextPresent.val = (present \ taken.toFinset).val + made.toFinset.val := by
    rw [show nextPresent = (present \ taken.toFinset).disjUnion made.toFinset hDisj from
      (Finset.disjUnion_eq_union _ _ hDisj).symm]
    rfl
  have hTakenSub' : taken.toFinset ⊆ present := fun o ho => hTakenSub o (List.mem_toFinset.mp ho)
  have hTakenVal : taken.toFinset.val = Multiset.ofList taken := by
    simp [List.dedup_eq_self.mpr hTakenNd]
  have hDiffAdd : (present \ taken.toFinset).val + Multiset.ofList taken = present.val := by
    rw [← hTakenVal]
    have hEq := congrArg Finset.val (Finset.sdiff_union_of_subset hTakenSub')
    rw [← Finset.disjUnion_eq_union _ _ Finset.sdiff_disjoint] at hEq
    exact hEq
  have hDiffMap : (present \ taken.toFinset).val.map term' =
      (present \ taken.toFinset).val.map term := by
    apply Multiset.map_congr rfl
    intro o ho
    have hp : o ∈ present := (Finset.mem_sdiff.mp ho).1
    exact hOld o hp (fun hm => hMadeFresh o hm hp)
  have hLeft : (present \ taken.toFinset).val.map term =
      present.val.map term - Multiset.ofList (taken.map term) := by
    have hEq : (present \ taken.toFinset).val.map term + (Multiset.ofList taken).map term =
        present.val.map term := by
      rw [← Multiset.map_add, hDiffAdd]
    have hEq' : (present \ taken.toFinset).val.map term + Multiset.ofList (taken.map term) =
        present.val.map term := by simpa using hEq
    exact (tsub_eq_of_eq_add hEq'.symm).symm
  have hMadeVal : made.toFinset.val = Multiset.ofList made := by
    simp [List.dedup_eq_self.mpr hMadeNd]
  have hRight : made.toFinset.val.map term' = Multiset.ofList madeVals := by
    rw [hMadeVal]
    change Multiset.ofList (made.map term') = Multiset.ofList madeVals
    congr 1
    apply List.ext_getElem
    · rw [List.length_map, hMadeLen]
    · intro i hi1 hi2
      rw [List.getElem_map]
      have hMem : (made[i]'(by simpa using hi1), madeVals[i]'hi2) ∈ made.zip madeVals := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi2, hMadeLen], by simp⟩
      exact hNew _ hMem
  rw [hUnion, Multiset.map_add, hDiffMap, hLeft, hRight]

private theorem enabled_selection_iff {O : Type} [DecidableEq O]
    (present : Finset O) (sel : Selection O) :
    Enabled (fun _ : O => ()) present (sel.commit (T := Unit)) ↔
      (∀ o ∈ sel.taken, o ∈ present) ∧
      (∀ o ∈ sel.read, o ∈ present) ∧
      (∀ o ∈ sel.taken, o ∉ sel.read) ∧
      (∀ o ∈ sel.made, o ∉ present) := by
  constructor
  · intro h
    refine ⟨fun o ho => h.taken_subset (by simp [Selection.commit, ho]),
      fun o ho => h.kept_subset (by simp [Selection.commit, ho]),
      fun o ht hr => ?_,
      fun o hm hp => ?_⟩
    · have h1 : o ∈ (sel.commit (T := Unit)).taken := by simp [Selection.commit, ht]
      have h2 : o ∈ (sel.commit (T := Unit)).kept := by simp [Selection.commit, hr]
      exact Finset.disjoint_left.mp h.apart h1 h2
    · have h1 : o ∈ (sel.commit (T := Unit)).made := by simp [Selection.commit, hm]
      exact Finset.disjoint_left.mp h.fresh h1 hp
  · rintro ⟨ht, hr, hap, hfr⟩
    refine ⟨fun o ho => ht o (by simpa [Selection.commit] using ho),
      fun o ho => hr o (by simpa [Selection.commit] using ho),
      Finset.disjoint_left.mpr (fun o ho1 ho2 =>
        hap o (by simpa [Selection.commit] using ho1) (by simpa [Selection.commit] using ho2)),
      Finset.disjoint_left.mpr (fun o ho1 ho2 =>
        hfr o (by simpa [Selection.commit] using ho1) ho2),
      fun _ hq => nomatch hq⟩

/-- Extract equality of underlying terms when two observations of the same sort agree. -/
private theorem observe_eq_scopedLabel_mk {b : Frame S} {Γ Γ' : Ctx S} {atomSort : S.Srt}
    {t : Term (signature S b.arity) Γ atomSort} {t' : Term S Γ' atomSort}
    (h : observe t = scopedLabel b ⟨Γ', t'⟩) :
    ∃ hΓ : Γ = Γ', hΓ ▸ t = Rigid.includeTerm b.arity t' := by
  have hΓ : Γ = Γ' := (Sigma.mk.inj h).1
  subst hΓ
  exact ⟨rfl, observe_injective h⟩

/-- Lift a ground assignment `hG` to any target frame `b`. -/
private def liftGroundAssign {F b : Frame S}
    (hG : Assignment F.arity (ground S).arity) : Assignment F.arity b.arity :=
  fun v => Rigid.includeTerm b.arity (unincludeTerm (hG v))

private theorem argsToSub_rigid {B : Frame S} :
    ∀ (params : Ctx S) {Γ : Ctx S}
      (as : Args S (params.map fun s => ([], s)) Γ) (s : S.Srt) (i : Var params s),
      argsToSub (S := signature S B.arity) (Rigid.includeArgs B.arity as) s i =
        Rigid.includeTerm B.arity (argsToSub (S := S) as s i)
  | [], _, _, _, i => nomatch i
  | _ :: _, _, .cons _ _, _, .zero => rfl
  | _ :: rest, _, .cons _ tl, s, .succ i => argsToSub_rigid rest tl s i

mutual
/-- If every metavariable mentioned in `u` maps under `σ` to a rigid ground term, then
`instantiate σ u` is itself a rigid ground term. -/
theorem instantiate_exists_rigid {F B : Frame S} {σ : Assignment F.arity B.arity} :
    ∀ {Γ : Ctx S} {sort : S.Srt} (u : Term (signature S F.arity) Γ sort),
      (∀ v, MentionsMeta v u →
        ∃ g : Term S (F.arity v).1 (F.arity v).2, σ v = Rigid.includeTerm B.arity g) →
      ∃ g : Term S Γ sort, instantiate σ u = Rigid.includeTerm B.arity g
  | _, _, .var i, _ => ⟨.var i, rfl⟩
  | _, _, .op (.inl o) args, hM => by
      obtain ⟨gArgs, hArgs⟩ := instantiateArgs_exists_rigid args hM
      exact ⟨.op o gArgs, congrArg (Term.op (S := signature S B.arity) (.inl o)) hArgs⟩
  | _, _, .op (.inr (.mk w)) args, hM => by
      obtain ⟨gw, hgw⟩ := hM w (.inl rfl)
      obtain ⟨gArgs, hArgs⟩ := instantiateArgs_exists_rigid args (fun v hv => hM v (.inr hv))
      refine ⟨OSLF.Binding.bind (argsToSub (S := S) gArgs) gw, ?_⟩
      simp only [instantiate, hgw, hArgs]
      rw [Rigid.include_bind]
      congr 1
      funext s i
      exact argsToSub_rigid _ gArgs s i

theorem instantiateArgs_exists_rigid {F B : Frame S} {σ : Assignment F.arity B.arity} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      (args : Args (signature S F.arity) as Γ),
      (∀ v, MentionsMetaArgs v args →
        ∃ g : Term S (F.arity v).1 (F.arity v).2, σ v = Rigid.includeTerm B.arity g) →
      ∃ gArgs : Args S as Γ, instantiateArgs σ args = Rigid.includeArgs B.arity gArgs
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | _, _, .cons hd tl, hM => by
      obtain ⟨ghd, hhd⟩ := instantiate_exists_rigid hd (fun v hv => hM v (.inl hv))
      obtain ⟨gtl, htl⟩ := instantiateArgs_exists_rigid tl (fun v hv => hM v (.inr hv))
      exact ⟨.cons ghd gtl, congrArg₂ Args.cons hhd htl⟩
end

private theorem instantiateObservation_liftGround {F b : Frame S}
    (hG : Assignment F.arity (ground S).arity) (obs : Terms S F) :
    instantiateObservation (liftGroundAssign (b := b) hG) obs =
      observe (Rigid.includeTerm b.arity (unincludeTerm (instantiate hG obs.2.2))) := by
  rcases obs with ⟨Γ, srt, u⟩
  apply congrArg observe
  exact instantiate_rigid_of_agree (h := hG) u (fun _ _ => rfl)

/-- **Forward strong bisimulation (guarded, context-indexed)**: every `GuardedMultisetStep`
lifts to a genuine admitted `RuleSyntax.Transition` over `Frames.contextual S`, preserving
`ScopedCarriesBag`. -/
theorem guarded_bisim_forward {O : Type} [DecidableEq O] [Infinite O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, GuardedWellFormedRule atomSort r)
    {w : RuleSyntax.State (Terms S) O} {M M' : Multiset (ScopedAtom S atomSort)}
    (hCarry : ScopedCarriesBag w M) (hStep : GuardedMultisetStep atomSort P M M') :
    ∃ w', RuleSyntax.Transition (contextual S) O (declarations S) P w w' ∧
      ScopedCarriesBag w' M' := by
  classical
  obtain ⟨⟨b0, g0, hg0⟩, term, hTerm, rfl⟩ := hCarry
  obtain ⟨r, ⟨site, hSite⟩, taken, read, made,
    ⟨hG, hTakeEq, hReadEq, hTellEq, hChecksG, hProdEq⟩, hLe, rfl⟩ := hStep
  have wf : GuardedWellFormedRule atomSort r := hWF r ⟨site, hSite⟩
  have hLeApp : Multiset.ofList (taken ++ read) ≤ w.present.val.map term := by
    simpa [Multiset.coe_add] using hLe
  obtain ⟨allOccs, hAllNd, hAllSub, hAllMap⟩ := exists_occs_of_le_map hLeApp
  let takenOccs := allOccs.take taken.length
  let readOccs := allOccs.drop taken.length
  have hAllEq : takenOccs ++ readOccs = allOccs := List.take_append_drop _ _
  have hTakenMap : takenOccs.map term = taken := by
    have := congrArg (List.take taken.length) hAllMap
    rw [← List.map_take, List.take_left] at this
    exact this
  have hReadMap : readOccs.map term = read := by
    have := congrArg (List.drop taken.length) hAllMap
    rw [← List.map_drop, List.drop_left] at this
    exact this
  have hTakenNd : takenOccs.Nodup := (List.nodup_append.mp (hAllEq.symm ▸ hAllNd)).1
  have hApart : ∀ o ∈ takenOccs, o ∉ readOccs :=
    fun o ht hr => (List.nodup_append.mp (hAllEq.symm ▸ hAllNd)).2.2 o ht o hr rfl
  have hTakenSub : ∀ o ∈ takenOccs, o ∈ w.present :=
    fun o ho => hAllSub o (hAllEq ▸ List.mem_append_left _ ho)
  have hReadSub : ∀ o ∈ readOccs, o ∈ w.present :=
    fun o ho => hAllSub o (hAllEq ▸ List.mem_append_right _ ho)
  obtain ⟨madeOccs, hMadeLen, hMadeNd, hMadeFresh⟩ := reserve_fresh w.present made.length
  let sel : Selection O := ⟨takenOccs, readOccs, madeOccs⟩
  let f : Firing O (declarations S) P w.frame := canonical r ⟨site, hSite⟩ sel []
  have hTakeZip := map_zip_eq_iff (instantiateObservation hG) (scopedLabel (ground S)) r.body.take taken hTakeEq
  have hReadZip := map_zip_eq_iff (instantiateObservation hG) (scopedLabel (ground S)) r.body.read read hReadEq
  have hProdZip := map_zip_eq_iff (instantiateObservation hG) (scopedLabel (ground S)) r.body.produce made hProdEq
  have hTakenLen : r.body.take.length = takenOccs.length := by
    rw [hTakeZip.1, ← hTakenMap, List.length_map]
  have hReadLen : r.body.read.length = readOccs.length := by
    rw [hReadZip.1, ← hReadMap, List.length_map]
  have hProdLen : r.body.produce.length = madeOccs.length := by
    rw [hProdZip.1, hMadeLen]
  let h0 : Assignment r.locals.arity b0.arity := liftGroundAssign hG
  have hEvalLift : ∀ (obs : Terms S r.locals) (a : ScopedAtom S atomSort),
      instantiateObservation hG obs = scopedLabel (ground S) a →
      instantiateObservation h0 obs = scopedLabel b0 a := by
    intro ⟨Γ, srt, u⟩ ⟨Γa, ta⟩ hEq
    have hΓ : Γ = Γa := (Sigma.mk.inj hEq).1
    subst hΓ
    have hSrt : srt = atomSort := (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hEq).2)).1
    subst hSrt
    have hUn : unincludeTerm (instantiate hG u) = ta := by
      have h1 := observe_injective hEq
      have h2 := congrArg (unincludeTerm (S := S)) h1
      exact h2.trans (unincludeTerm_includeTerm ta)
    change observe (instantiate h0 u) = observe (Rigid.includeTerm b0.arity ta)
    apply congrArg observe
    exact (instantiate_rigid_of_agree (h := hG) u (fun _ _ => rfl)).trans
      (congrArg (Rigid.includeTerm b0.arity) hUn)
  let joint := copair S g0 h0
  have hJointModels : (contextual S).Models joint (f.information (contextual S) w) := by
    intro e he
    unfold Firing.information at he
    rcases List.mem_append.mp he with hKTR | hTellM
    · rcases List.mem_append.mp hKTR with hKT | hReadM
      · rcases List.mem_append.mp hKT with hKnow | hTakeM
        · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hKnow
          change instantiateObservation joint (instantiateObservation (Contextual.weakenNames S w.frame r.locals) e0.1) =
            instantiateObservation joint (instantiateObservation (Contextual.weakenNames S w.frame r.locals) e0.2)
          rw [Contextual.copair_weaken, Contextual.copair_weaken]
          exact hg0 e0 he0
        · unfold Firing.matching at hTakeM
          rw [← List.map_uncurry_zip_eq_zipWith] at hTakeM
          obtain ⟨⟨pOpen, o⟩, hZip, rfl⟩ := List.mem_map.mp hTakeM
          rw [Firing.opened, RuleInstance.map, List.zip_map_left] at hZip
          obtain ⟨⟨p, o'⟩, hZip', hEqPair⟩ := List.mem_map.mp hZip
          have hEqO : o = o' := (Prod.mk.inj hEqPair).2.symm
          have hEqP : instantiateObservation (canonicalOpening S w.frame r.locals) p = pOpen :=
            (Prod.mk.inj hEqPair).1
          subst hEqO; subst hEqP
          change instantiateObservation joint (instantiateObservation (canonicalOpening S w.frame r.locals) p) =
            instantiateObservation joint (instantiateObservation (Contextual.weakenNames S w.frame r.locals) (w.label o))
          erw [Contextual.copair_opening, Contextual.copair_weaken]
          have hInPair : (p, term o) ∈ r.body.take.zip taken := by
            rw [← hTakenMap, List.zip_map_right]
            exact List.mem_map.mpr ⟨(p, o), hZip', rfl⟩
          rw [hEvalLift p (term o) (hTakeZip.2 _ hInPair)]
          exact (hTerm o (hTakenSub o (List.of_mem_zip hZip').2) b0 g0 hg0).symm
      · unfold Firing.matching at hReadM
        rw [← List.map_uncurry_zip_eq_zipWith] at hReadM
        obtain ⟨⟨pOpen, o⟩, hZip, rfl⟩ := List.mem_map.mp hReadM
        rw [Firing.opened, RuleInstance.map, List.zip_map_left] at hZip
        obtain ⟨⟨p, o'⟩, hZip', hEqPair⟩ := List.mem_map.mp hZip
        have hEqO : o = o' := (Prod.mk.inj hEqPair).2.symm
        have hEqP : instantiateObservation (canonicalOpening S w.frame r.locals) p = pOpen :=
          (Prod.mk.inj hEqPair).1
        subst hEqO; subst hEqP
        change instantiateObservation joint (instantiateObservation (canonicalOpening S w.frame r.locals) p) =
          instantiateObservation joint (instantiateObservation (Contextual.weakenNames S w.frame r.locals) (w.label o))
        erw [Contextual.copair_opening, Contextual.copair_weaken]
        have hInPair : (p, term o) ∈ r.body.read.zip read := by
          rw [← hReadMap, List.zip_map_right]
          exact List.mem_map.mpr ⟨(p, o), hZip', rfl⟩
        rw [hEvalLift p (term o) (hReadZip.2 _ hInPair)]
        exact (hTerm o (hReadSub o (List.of_mem_zip hZip').2) b0 g0 hg0).symm
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hTellM
      change instantiateObservation joint (instantiateObservation (canonicalOpening S w.frame r.locals) e0.1) =
        instantiateObservation joint (instantiateObservation (canonicalOpening S w.frame r.locals) e0.2)
      erw [Contextual.copair_opening, Contextual.copair_opening]
      obtain ⟨Γt, srt, tL, tR, hE0, _, _⟩ := wf.tellShape e0 he0
      have hGeq : instantiate hG tL = instantiate hG tR := by
        have hT := hTellEq e0 he0
        rw [hE0] at hT
        exact observe_injective hT
      rw [hE0]
      change observe (instantiate h0 tL) = observe (instantiate h0 tR)
      apply congrArg observe
      exact (instantiate_rigid_of_agree (h := hG) tL (fun _ _ => rfl)).trans
        ((congrArg (fun x => Rigid.includeTerm b0.arity (unincludeTerm x)) hGeq).trans
          (instantiate_rigid_of_agree (h := hG) tR (fun _ _ => rfl)).symm)
  -- Core agreement lemma: any solution `(b, σ)` of `f.information` pins every `InfoVar` to `hG`.
  have hInfoAgree : ∀ (b : Frame S) (σ : Assignment ((declarations S).target f.ext).arity b.arity),
      (contextual S).Models σ (f.information (contextual S) w) →
      ∀ v : r.locals.Names, InfoVar r v →
        (Assignment.compose σ f.opening) v = Rigid.includeTerm b.arity (unincludeTerm (hG v)) := by
    intro b σ hSol
    have hTR : ∀ v : r.locals.Names, TakeReadVar r v →
        (Assignment.compose σ f.opening) v = Rigid.includeTerm b.arity (unincludeTerm (hG v)) := by
      intro v ⟨patObs, hPatMem, hMent⟩
      rcases List.mem_append.mp hPatMem with hInTake | hInRead
      · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInTake
        obtain ⟨Γp, patT, hPatObsEq, hGM⟩ := wf.takeShape patObs hInTake
        have hjT : j < takenOccs.length := by omega
        have hZipTake : ((f.opened (contextual S)).take[j]'(by simpa [f, canonical, Firing.opened, RuleInstance.map] using hj),
            takenOccs[j]'hjT) ∈ (f.opened (contextual S)).take.zip f.selection.taken := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [f, canonical, sel, Firing.opened, RuleInstance.map, hj, hjT], by simp [f, canonical, sel]⟩
        have hSolved := f.take_solved hSol hZipTake
        simp only [f, canonical, Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolved
        erw [instantiateObservation_comp, instantiateObservation_comp] at hSolved
        have hRHS := hTerm (takenOccs[j]'hjT) (hTakenSub _ (List.getElem_mem hjT)) b
          (Assignment.compose σ ((declarations S).weaken f.ext)) (f.knowledge_solved hSol)
        erw [hRHS] at hSolved
        rw [hPatEq, hPatObsEq] at hSolved
        have hPairG : (r.body.take[j]'hj, taken[j]'(by omega)) ∈ r.body.take.zip taken := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [hj, show j < taken.length by omega], by simp⟩
        have hGroundEq := hTakeZip.2 _ hPairG
        rw [hPatEq, hPatObsEq] at hGroundEq
        have hTakenEq : term (takenOccs[j]'hjT) = taken[j]'(by omega) := by
          have := congrArg (fun l => l[j]?) hTakenMap
          simpa [hjT, show j < taken.length by omega] using this
        rw [hTakenEq] at hSolved
        rcases hTk : taken[j]'(by omega) with ⟨Γt, tt⟩
        rw [hTk] at hSolved hGroundEq
        obtain ⟨rfl, hSolvedT⟩ := observe_eq_scopedLabel_mk hSolved
        obtain ⟨_, hGroundT⟩ := observe_eq_scopedLabel_mk hGroundEq
        have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
        obtain ⟨gVal, hg1, hg2⟩ := guardedMatch_invert_unique hGM hSolvedT hGroundT v hMent'
        dsimp only [f, canonical]
        rw [hg1, hg2, unincludeTerm_includeTerm]
      · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInRead
        obtain ⟨Γp, patT, hPatObsEq, hGM⟩ := wf.readShape patObs hInRead
        have hjR : j < readOccs.length := by omega
        have hZipRead : ((f.opened (contextual S)).read[j]'(by simpa [f, canonical, Firing.opened, RuleInstance.map] using hj),
            readOccs[j]'hjR) ∈ (f.opened (contextual S)).read.zip f.selection.read := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [f, canonical, sel, Firing.opened, RuleInstance.map, hj, hjR], by simp [f, canonical, sel]⟩
        have hSolved := f.read_solved hSol hZipRead
        simp only [f, canonical, Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolved
        erw [instantiateObservation_comp, instantiateObservation_comp] at hSolved
        have hRHS := hTerm (readOccs[j]'hjR) (hReadSub _ (List.getElem_mem hjR)) b
          (Assignment.compose σ ((declarations S).weaken f.ext)) (f.knowledge_solved hSol)
        erw [hRHS] at hSolved
        rw [hPatEq, hPatObsEq] at hSolved
        have hPairG : (r.body.read[j]'hj, read[j]'(by omega)) ∈ r.body.read.zip read := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [hj, show j < read.length by omega], by simp⟩
        have hGroundEq := hReadZip.2 _ hPairG
        rw [hPatEq, hPatObsEq] at hGroundEq
        have hReadValEq : term (readOccs[j]'hjR) = read[j]'(by omega) := by
          have := congrArg (fun l => l[j]?) hReadMap
          simpa [hjR, show j < read.length by omega] using this
        rw [hReadValEq] at hSolved
        rcases hRd : read[j]'(by omega) with ⟨Γr, rt⟩
        rw [hRd] at hSolved hGroundEq
        obtain ⟨rfl, hSolvedT⟩ := observe_eq_scopedLabel_mk hSolved
        obtain ⟨_, hGroundT⟩ := observe_eq_scopedLabel_mk hGroundEq
        have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
        obtain ⟨gVal, hg1, hg2⟩ := guardedMatch_invert_unique hGM hSolvedT hGroundT v hMent'
        dsimp only [f, canonical]
        rw [hg1, hg2, unincludeTerm_includeTerm]
    intro v hv
    rcases hv with hTakeRead | ⟨e, he, hMent⟩
    · exact hTR v hTakeRead
    · obtain ⟨Γt, srt, tL, tR, rfl, hLcov, hRgm⟩ := wf.tellShape e he
      have hTellOpen : (instantiateObservation f.opening (observe tL),
          instantiateObservation f.opening (observe tR)) ∈ (f.opened (contextual S)).tell := by
        simp only [Firing.opened, RuleInstance.map, List.mem_map]
        exact ⟨(observe tL, observe tR), he, rfl⟩
      have hTSol := f.tell_solved hSol hTellOpen
      change instantiateObservation σ (instantiateObservation f.opening (observe tL)) =
        instantiateObservation σ (instantiateObservation f.opening (observe tR)) at hTSol
      rw [instantiateObservation_comp, instantiateObservation_comp] at hTSol
      have hEq1 : instantiate (Assignment.compose σ f.opening) tL =
          instantiate (Assignment.compose σ f.opening) tR := observe_injective hTSol
      have hLrig : instantiate (Assignment.compose σ f.opening) tL =
          Rigid.includeTerm b.arity (unincludeTerm (instantiate hG tL)) :=
        instantiate_rigid_of_agree (h := hG) tL (fun u hu => hTR u (hLcov u hu))
      have hGeq : instantiate hG tL = instantiate hG tR := observe_injective (hTellEq _ he)
      have hRsol : instantiate (Assignment.compose σ f.opening) tR =
          Rigid.includeTerm b.arity (unincludeTerm (instantiate hG tR)) := by
        rw [← hEq1, hLrig, hGeq]
      have hRground : instantiate hG tR =
          Rigid.includeTerm (ground S).arity (unincludeTerm (instantiate hG tR)) :=
        (includeTerm_unincludeTerm _).symm
      obtain ⟨gVal, hg1, hg2⟩ := guardedMatch_invert_unique hRgm hRsol hRground v hMent
      rw [hg1, hg2, unincludeTerm_includeTerm]
  have hAdmits : (RuleSyntax.step (contextual S) O (declarations S) P).Admits f := by
    refine ⟨⟨canonical_fresh w r ⟨site, hSite⟩ sel [], hTakenNd, hMadeNd, hTakenLen, hReadLen, hProdLen, ?_⟩,
      ?_, ⟨b0, joint, hJointModels⟩, ?_⟩
    · simp [f, canonical, wf.noCollect]
    · refine (enabled_selection_iff _ _).mpr ⟨hTakenSub, hReadSub, hApart, hMadeFresh⟩
    · intro b σ hSol
      refine ⟨fun c hc => ?_, fun q hq => ?_⟩
      · simp only [Firing.opened, RuleInstance.map, List.mem_map] at hc
        obtain ⟨c0, hc0, rfl⟩ := hc
        rcases wf.checkShape c0 hc0 with
          ⟨Γc, srtc, tL, tR, rfl, hLcov, hRcov⟩ | ⟨Γc, pat, rfl, hPatGM⟩
        · change instantiateObservation σ (instantiateObservation f.opening (observe tL)) =
            instantiateObservation σ (instantiateObservation f.opening (observe tR))
          rw [instantiateObservation_comp, instantiateObservation_comp]
          have hGeq : instantiate hG tL = instantiate hG tR :=
            observe_injective (hChecksG _ hc0)
          apply congrArg observe
          have hL : instantiate (Assignment.compose σ f.opening) tL =
              Rigid.includeTerm b.arity (unincludeTerm (instantiate hG tL)) :=
            instantiate_rigid_of_agree (h := hG) tL (fun v hv => hInfoAgree b σ hSol v (hLcov v hv))
          have hR : instantiate (Assignment.compose σ f.opening) tR =
              Rigid.includeTerm b.arity (unincludeTerm (instantiate hG tR)) :=
            instantiate_rigid_of_agree (h := hG) tR (fun v hv => hInfoAgree b σ hSol v (hRcov v hv))
          exact hL.trans ((congrArg (fun x => Rigid.includeTerm b.arity (unincludeTerm x)) hGeq).trans hR.symm)
        · intro o ho hMatch
          change instantiateObservation σ (instantiateObservation f.opening (observe pat)) =
            instantiateObservation σ (instantiateObservation ((declarations S).weaken f.ext) (w.label o)) at hMatch
          rw [instantiateObservation_comp, instantiateObservation_comp] at hMatch
          erw [hTerm o ho b _ (f.knowledge_solved hSol)] at hMatch
          rcases hTo : term o with ⟨Γo, toTerm⟩
          rw [hTo] at hMatch
          obtain ⟨rfl, hPatEq⟩ := observe_eq_scopedLabel_mk hMatch
          dsimp only [f, canonical] at hPatEq
          have hEx : ∀ v : r.locals.Names, MentionsMeta v pat →
              ∃ g : Term S (r.locals.arity v).1 (r.locals.arity v).2,
                (Assignment.compose σ (canonicalOpening S w.frame r.locals)) v = Rigid.includeTerm b.arity g := by
            intro v hv
            obtain ⟨g, hg, _⟩ := guardedMatch_invert_unique hPatGM hPatEq hPatEq v hv
            exact ⟨g, hg⟩
          let hExt : Assignment r.locals.arity (ground S).arity := fun v =>
            if hInfo : InfoVar r v then hG v
            else if hM : MentionsMeta v pat then
              Rigid.includeTerm (ground S).arity (Classical.choose (hEx v hM))
            else hG v
          have hExtAgree : ∀ v, InfoVar r v → hExt v = hG v := by
            intro v hv; simp [hExt, hv]
          have hExtPat : instantiateObservation hExt (observe pat) =
              scopedLabel (ground S) (term o) := by
            have hAgreePat : ∀ v, MentionsMeta v pat →
                (Assignment.compose σ (canonicalOpening S w.frame r.locals)) v =
                  Rigid.includeTerm b.arity (unincludeTerm (hExt v)) := by
              intro v hv
              by_cases hI : InfoVar r v
              · simp only [hExt, hI, ↓reduceDIte]
                exact hInfoAgree b σ hSol v hI
              · simp only [hExt, hI, hv, ↓reduceDIte]
                rw [unincludeTerm_includeTerm]
                exact Classical.choose_spec (hEx v hv)
            have hRig := instantiate_rigid_of_agree (h := hExt) pat hAgreePat
            have hEqG : unincludeTerm (instantiate hExt pat) = toTerm :=
              Rigid.include_injective b.arity _ _ (hRig.symm.trans hPatEq)
            rw [hTo]
            change observe (instantiate hExt pat) = observe (Rigid.includeTerm (ground S).arity toTerm)
            apply congrArg observe
            rw [← hEqG, includeTerm_unincludeTerm]
          have hMemM : term o ∈ w.present.val.map term := Multiset.mem_map_of_mem term ho
          exact hChecksG _ hc0 hExt hExtAgree (term o) hMemM hExtPat
      · simp [f, canonical, Firing.collectOpened, wf.noCollect] at hq
        exact nomatch hq
  let w' := f.result (contextual S) w
  refine ⟨w', ⟨f, hAdmits, rfl⟩, ⟨b0, joint, hJointModels⟩, ?_⟩
  have hRB := relabel_scoped_bag term hTakenNd hTakenSub hMadeNd hMadeFresh hMadeLen
  have hPres : w'.present = (w.present \ takenOccs.toFinset) ∪ madeOccs.toFinset := by
    ext o
    simp [w', f, canonical, Firing.result, mem_fire, Selection.commit, sel, Finset.mem_union, Finset.mem_sdiff]
  refine ⟨relabelScoped term madeOccs made, ?_, ?_⟩
  · intro o ho b σ hSol
    dsimp only [w', Firing.result] at σ hSol ⊢
    by_cases hMade : o ∈ madeOccs
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMade
      have hIdxProd : i < r.body.produce.length := by omega
      have hIdxMade : i < made.length := by omega
      have hPairProd : (madeOccs[i],
          (f.opened (contextual S)).produce[i]'(by simpa [f, canonical, Firing.opened, RuleInstance.map] using hIdxProd)) ∈
          f.selection.made.zip (f.opened (contextual S)).produce := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [f, canonical, sel, Firing.opened, RuleInstance.map, hIdxProd, hi], by simp [f, canonical, sel]⟩
      have hLbl := f.result_label_made hAdmits.1 hPairProd
      dsimp only [Firing.result] at hLbl
      rw [hLbl]
      have hTermVal : relabelScoped term madeOccs made madeOccs[i] = made[i] := by
        apply hRB.2.1 (madeOccs[i], made[i])
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi, hIdxMade], by simp⟩
      rw [hTermVal]
      let pObs := r.body.produce[i]'hIdxProd
      obtain ⟨Γp, uProd, huProd, hUcov⟩ := wf.prodShape pObs (List.getElem_mem hIdxProd)
      have hPairG : (pObs, made[i]'hIdxMade) ∈ r.body.produce.zip made := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hIdxProd, hIdxMade], by simp [pObs]⟩
      have hProdG := hProdZip.2 _ hPairG
      rw [huProd] at hProdG
      rcases hMi : made[i]'hIdxMade with ⟨Γm, tm⟩
      rw [hMi] at hProdG
      obtain ⟨rfl, hProdGT⟩ := observe_eq_scopedLabel_mk hProdG
      simp only [f, canonical, Firing.opened, RuleInstance.map, List.getElem_map, contextual]
      erw [instantiateObservation_comp]
      have hUnProd : unincludeTerm (instantiate hG uProd) = tm := by
        have := congrArg (unincludeTerm (S := S)) hProdGT
        exact this.trans (unincludeTerm_includeTerm tm)
      change instantiateObservation (Assignment.compose σ f.opening) pObs =
        observe (Rigid.includeTerm b.arity tm)
      rw [huProd]
      change observe (instantiate (Assignment.compose σ f.opening) uProd) =
        observe (Rigid.includeTerm b.arity tm)
      apply congrArg observe
      exact (instantiate_rigid_of_agree (h := hG) uProd
        (fun v hv => hInfoAgree b σ hSol v (hUcov v hv))).trans
          (congrArg (Rigid.includeTerm b.arity) hUnProd)
    · have hLbl := f.result_label_other (X := contextual S) (s := w) (by simpa [f, canonical, sel] using hMade)
      dsimp only [Firing.result] at hLbl
      rw [hLbl]
      have hOldMem : o ∈ w.present := by
        rw [hPres, Finset.mem_union, Finset.mem_sdiff] at ho
        exact ho.elim And.left (fun hm => absurd (List.mem_toFinset.mp hm) hMade)
      rw [hRB.1 o hOldMem hMade]
      dsimp only [Firing.row, contextual]
      rw [instantiateObservation_comp]
      exact hTerm o hOldMem b (Assignment.compose σ ((declarations S).weaken f.ext))
        (f.knowledge_solved hSol)
  · rw [hPres, hRB.2.2, hTakenMap]
    convert rfl

/-- **Backward strong bisimulation (guarded, context-indexed)**: every admitted
`RuleSyntax.Transition` from a grounded state corresponds to an exact `GuardedMultisetStep`,
preserving `ScopedCarriesBag`. -/
theorem guarded_bisim_backward {O : Type} [DecidableEq O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, GuardedWellFormedRule atomSort r)
    {w w' : RuleSyntax.State (Terms S) O} {M : Multiset (ScopedAtom S atomSort)}
    (hCarry : ScopedCarriesBag w M)
    (hStep : RuleSyntax.Transition (contextual S) O (declarations S) P w w') :
    ∃ M', GuardedMultisetStep atomSort P M M' ∧ ScopedCarriesBag w' M' := by
  classical
  obtain ⟨_, term, hTerm, rfl⟩ := hCarry
  obtain ⟨f, hAdmits, rfl⟩ := hStep
  have wf : GuardedWellFormedRule atomSort f.rule := hWF f.rule f.member
  obtain ⟨b0, σ0, hSol0⟩ := hAdmits.2.2.1
  have hEnabled := (enabled_selection_iff _ _).mp hAdmits.2.1
  have hTakenNd : f.selection.taken.Nodup := hAdmits.1.2.1
  have hMadeNd : f.selection.made.Nodup := hAdmits.1.2.2.1
  have hTakenLen : f.rule.body.take.length = f.selection.taken.length := hAdmits.1.2.2.2.1
  have hReadLen : f.rule.body.read.length = f.selection.read.length := hAdmits.1.2.2.2.2.1
  have hProdLen : f.rule.body.produce.length = f.selection.made.length := hAdmits.1.2.2.2.2.2.1
  -- Step 1: extract ground values for all `TakeReadVar`s from `(b0, σ0)`.
  have hTREx : ∀ v : f.rule.locals.Names, TakeReadVar f.rule v →
      ∃ g : Term S (f.rule.locals.arity v).1 (f.rule.locals.arity v).2,
        (Assignment.compose σ0 f.opening) v = Rigid.includeTerm b0.arity g := by
    intro v ⟨patObs, hPatMem, hMent⟩
    rcases List.mem_append.mp hPatMem with hInTake | hInRead
    · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInTake
      obtain ⟨Γp, patT, hPatObsEq, hGM⟩ := wf.takeShape patObs hInTake
      have hjT : j < f.selection.taken.length := by omega
      have hZip : ((f.opened (contextual S)).take[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
          f.selection.taken[j]'hjT) ∈ (f.opened (contextual S)).take.zip f.selection.taken := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [Firing.opened, RuleInstance.map, hTakenLen, hjT], by simp⟩
      have hEq := f.take_solved hSol0 hZip
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hEq
      rw [instantiateObservation_comp, instantiateObservation_comp] at hEq
      erw [hTerm _ (hEnabled.1 _ (List.getElem_mem hjT)) b0 _ (f.knowledge_solved hSol0)] at hEq
      rw [hPatEq, hPatObsEq] at hEq
      rcases hTo : term (f.selection.taken[j]'hjT) with ⟨Γo, toTerm⟩
      rw [hTo] at hEq
      obtain ⟨rfl, hPatT⟩ := observe_eq_scopedLabel_mk hEq
      have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
      obtain ⟨g, hg, _⟩ := guardedMatch_invert_unique hGM hPatT hPatT v hMent'
      exact ⟨g, hg⟩
    · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInRead
      obtain ⟨Γp, patT, hPatObsEq, hGM⟩ := wf.readShape patObs hInRead
      have hjR : j < f.selection.read.length := by omega
      have hZip : ((f.opened (contextual S)).read[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
          f.selection.read[j]'hjR) ∈ (f.opened (contextual S)).read.zip f.selection.read := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [Firing.opened, RuleInstance.map, hReadLen, hjR], by simp⟩
      have hEq := f.read_solved hSol0 hZip
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hEq
      rw [instantiateObservation_comp, instantiateObservation_comp] at hEq
      erw [hTerm _ (hEnabled.2.1 _ (List.getElem_mem hjR)) b0 _ (f.knowledge_solved hSol0)] at hEq
      rw [hPatEq, hPatObsEq] at hEq
      rcases hRo : term (f.selection.read[j]'hjR) with ⟨Γo, roTerm⟩
      rw [hRo] at hEq
      obtain ⟨rfl, hPatT⟩ := observe_eq_scopedLabel_mk hEq
      have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
      obtain ⟨g, hg, _⟩ := guardedMatch_invert_unique hGM hPatT hPatT v hMent'
      exact ⟨g, hg⟩
  -- Step 2: extract ground values for all `InfoVar`s (including `TellRhsVar`s).
  have hInfoEx : ∀ v : f.rule.locals.Names, InfoVar f.rule v →
      ∃ g : Term S (f.rule.locals.arity v).1 (f.rule.locals.arity v).2,
        (Assignment.compose σ0 f.opening) v = Rigid.includeTerm b0.arity g := by
    intro v hv
    rcases hv with hTR | ⟨e, he, hMent⟩
    · exact hTREx v hTR
    · obtain ⟨Γt, srt, tL, tR, rfl, hLcov, hRgm⟩ := wf.tellShape e he
      have hTellOpen : (instantiateObservation f.opening (observe tL),
          instantiateObservation f.opening (observe tR)) ∈ (f.opened (contextual S)).tell := by
        simp only [Firing.opened, RuleInstance.map, List.mem_map]
        exact ⟨(observe tL, observe tR), he, rfl⟩
      have hTSol := f.tell_solved hSol0 hTellOpen
      change instantiateObservation σ0 (instantiateObservation f.opening (observe tL)) =
        instantiateObservation σ0 (instantiateObservation f.opening (observe tR)) at hTSol
      rw [instantiateObservation_comp, instantiateObservation_comp] at hTSol
      have hEq1 : instantiate (Assignment.compose σ0 f.opening) tL =
          instantiate (Assignment.compose σ0 f.opening) tR := observe_injective hTSol
      obtain ⟨gL, hgL⟩ := instantiate_exists_rigid tL (fun u hu => hTREx u (hLcov u hu))
      have hRrig : instantiate (Assignment.compose σ0 f.opening) tR = Rigid.includeTerm b0.arity gL :=
        hEq1.symm.trans hgL
      obtain ⟨g, hg, _⟩ := guardedMatch_invert_unique hRgm hRrig hRrig v hMent
      exact ⟨g, hg⟩
  -- Step 3: assemble total ground assignment `hG` on `f.rule.locals`.
  let hG : Assignment f.rule.locals.arity (ground S).arity := fun v =>
    if hI : InfoVar f.rule v then
      Rigid.includeTerm (ground S).arity (Classical.choose (hInfoEx v hI))
    else
      Rigid.includeTerm (ground S).arity (Classical.choice (wf.checkVarInhabited v hI))
  have hGSpec : ∀ v, InfoVar f.rule v →
      (Assignment.compose σ0 f.opening) v =
        Rigid.includeTerm b0.arity (unincludeTerm (hG v)) := by
    intro v hI
    simp only [hG, hI, ↓reduceDIte]
    rw [unincludeTerm_includeTerm]
    exact Classical.choose_spec (hInfoEx v hI)
  let takenVals := f.selection.taken.map term
  let readVals := f.selection.read.map term
  have hProdEx : ∀ (obs : Terms S f.rule.locals), obs ∈ f.rule.body.produce →
      ∃ a : ScopedAtom S atomSort, instantiateObservation hG obs = scopedLabel (ground S) a := by
    intro obs hMem
    obtain ⟨Γp, uProd, rfl, _⟩ := wf.prodShape obs hMem
    exact ⟨⟨Γp, unincludeTerm (instantiate hG uProd)⟩, by
      change observe (instantiate hG uProd) = observe (Rigid.includeTerm (ground S).arity (unincludeTerm (instantiate hG uProd)))
      rw [includeTerm_unincludeTerm]⟩
  let madeVals : List (ScopedAtom S atomSort) :=
    f.rule.body.produce.attach.map fun ⟨obs, hMem⟩ => Classical.choose (hProdEx obs hMem)
  have hTakeEq : f.rule.body.take.map (instantiateObservation hG) =
      takenVals.map (scopedLabel (ground S)) := by
    apply List.ext_getElem
    · simp [takenVals, hTakenLen]
    · intro j hj1 hj2
      simp only [List.getElem_map, takenVals]
      have hj : j < f.rule.body.take.length := by simpa using hj1
      have hjT : j < f.selection.taken.length := by omega
      obtain ⟨Γp, patT, hPatEq, _⟩ := wf.takeShape (f.rule.body.take[j]'hj) (List.getElem_mem hj)
      have hZip : ((f.opened (contextual S)).take[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
          f.selection.taken[j]'hjT) ∈ (f.opened (contextual S)).take.zip f.selection.taken := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [Firing.opened, RuleInstance.map, hTakenLen, hjT], by simp⟩
      have hSolEq := f.take_solved hSol0 hZip
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolEq
      rw [instantiateObservation_comp, instantiateObservation_comp] at hSolEq
      erw [hTerm _ (hEnabled.1 _ (List.getElem_mem hjT)) b0 _ (f.knowledge_solved hSol0)] at hSolEq
      rw [hPatEq] at hSolEq
      rcases hTo : term (f.selection.taken[j]'hjT) with ⟨Γo, toTerm⟩
      rw [hTo] at hSolEq
      obtain ⟨rfl, hPatSol⟩ := observe_eq_scopedLabel_mk hSolEq
      have hRig := instantiate_rigid_of_agree (h := hG) patT (fun v hv =>
        hGSpec v (.inl ⟨f.rule.body.take[j]'hj, List.mem_append_left _ (List.getElem_mem hj),
          by rw [hPatEq]; exact hv⟩))
      have hEqT : unincludeTerm (instantiate hG patT) = toTerm :=
        Rigid.include_injective b0.arity _ _ (hRig.symm.trans hPatSol)
      rw [hPatEq]
      change observe (instantiate hG patT) = observe (Rigid.includeTerm (ground S).arity toTerm)
      apply congrArg observe
      rw [← hEqT, includeTerm_unincludeTerm]
  have hReadEq : f.rule.body.read.map (instantiateObservation hG) =
      readVals.map (scopedLabel (ground S)) := by
    apply List.ext_getElem
    · simp [readVals, hReadLen]
    · intro j hj1 hj2
      simp only [List.getElem_map, readVals]
      have hj : j < f.rule.body.read.length := by simpa using hj1
      have hjR : j < f.selection.read.length := by omega
      obtain ⟨Γp, patT, hPatEq, _⟩ := wf.readShape (f.rule.body.read[j]'hj) (List.getElem_mem hj)
      have hZip : ((f.opened (contextual S)).read[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
          f.selection.read[j]'hjR) ∈ (f.opened (contextual S)).read.zip f.selection.read := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [Firing.opened, RuleInstance.map, hReadLen, hjR], by simp⟩
      have hSolEq := f.read_solved hSol0 hZip
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolEq
      rw [instantiateObservation_comp, instantiateObservation_comp] at hSolEq
      erw [hTerm _ (hEnabled.2.1 _ (List.getElem_mem hjR)) b0 _ (f.knowledge_solved hSol0)] at hSolEq
      rw [hPatEq] at hSolEq
      rcases hRo : term (f.selection.read[j]'hjR) with ⟨Γo, roTerm⟩
      rw [hRo] at hSolEq
      obtain ⟨rfl, hPatSol⟩ := observe_eq_scopedLabel_mk hSolEq
      have hRig := instantiate_rigid_of_agree (h := hG) patT (fun v hv =>
        hGSpec v (.inl ⟨f.rule.body.read[j]'hj, List.mem_append_right _ (List.getElem_mem hj),
          by rw [hPatEq]; exact hv⟩))
      have hEqT : unincludeTerm (instantiate hG patT) = roTerm :=
        Rigid.include_injective b0.arity _ _ (hRig.symm.trans hPatSol)
      rw [hPatEq]
      change observe (instantiate hG patT) = observe (Rigid.includeTerm (ground S).arity roTerm)
      apply congrArg observe
      rw [← hEqT, includeTerm_unincludeTerm]
  have hTellEq : ∀ e ∈ f.rule.body.tell,
      instantiateObservation hG e.1 = instantiateObservation hG e.2 := by
    intro e he
    obtain ⟨Γt, srt, tL, tR, rfl, hLcov, _⟩ := wf.tellShape e he
    have hTellOpen : (instantiateObservation f.opening (observe tL),
        instantiateObservation f.opening (observe tR)) ∈ (f.opened (contextual S)).tell := by
      simp only [Firing.opened, RuleInstance.map, List.mem_map]
      exact ⟨(observe tL, observe tR), he, rfl⟩
    have hTSol := f.tell_solved hSol0 hTellOpen
    change instantiateObservation σ0 (instantiateObservation f.opening (observe tL)) =
      instantiateObservation σ0 (instantiateObservation f.opening (observe tR)) at hTSol
    rw [instantiateObservation_comp, instantiateObservation_comp] at hTSol
    have hEqSol := observe_injective hTSol
    have hRigL := instantiate_rigid_of_agree (h := hG) tL (fun v hv => hGSpec v (.inl (hLcov v hv)))
    have hRigR := instantiate_rigid_of_agree (h := hG) tR (fun v hv =>
      hGSpec v (.inr ⟨(observe tL, observe tR), he, hv⟩))
    have hUnEq : unincludeTerm (instantiate hG tL) = unincludeTerm (instantiate hG tR) :=
      Rigid.include_injective b0.arity _ _ (hRigL.symm.trans (hEqSol.trans hRigR))
    change observe (instantiate hG tL) = observe (instantiate hG tR)
    apply congrArg observe
    rw [← includeTerm_unincludeTerm (instantiate hG tL),
      ← includeTerm_unincludeTerm (instantiate hG tR), hUnEq]
  have hChecksG : GroundChecksHold atomSort f.rule (w.present.val.map term) hG := by
    intro c hc
    rcases wf.checkShape c hc with
      ⟨Γc, srtc, tL, tR, rfl, hLcov, hRcov⟩ | ⟨Γc, pat, rfl, _⟩
    · have hChkOpen : Check.equal (instantiateObservation f.opening (observe tL))
          (instantiateObservation f.opening (observe tR)) ∈ (f.opened (contextual S)).checks := by
        simp only [Firing.opened, RuleInstance.map, List.mem_map]
        exact ⟨.equal (observe tL) (observe tR), hc, rfl⟩
      have hHolds0 := (hAdmits.2.2.2 b0 σ0 hSol0).1 _ hChkOpen
      change instantiateObservation σ0 (instantiateObservation f.opening (observe tL)) =
        instantiateObservation σ0 (instantiateObservation f.opening (observe tR)) at hHolds0
      rw [instantiateObservation_comp, instantiateObservation_comp] at hHolds0
      have hEqSol := observe_injective hHolds0
      have hRigL := instantiate_rigid_of_agree (h := hG) tL (fun v hv => hGSpec v (hLcov v hv))
      have hRigR := instantiate_rigid_of_agree (h := hG) tR (fun v hv => hGSpec v (hRcov v hv))
      have hUnEq : unincludeTerm (instantiate hG tL) = unincludeTerm (instantiate hG tR) :=
        Rigid.include_injective b0.arity _ _ (hRigL.symm.trans (hEqSol.trans hRigR))
      change observe (instantiate hG tL) = observe (instantiate hG tR)
      apply congrArg observe
      rw [← includeTerm_unincludeTerm (instantiate hG tL),
        ← includeTerm_unincludeTerm (instantiate hG tR), hUnEq]
    · intro hExt hExtAgree m hm hMatch
      obtain ⟨o, ho, rfl⟩ := Multiset.mem_map.mp hm
      let gBase : Assignment w.frame.arity b0.arity :=
        Assignment.compose σ0 ((declarations S).weaken f.ext)
      let hExt0 : Assignment f.rule.locals.arity b0.arity := liftGroundAssign hExt
      obtain ⟨u, huState, huRule⟩ := hAdmits.1.1 b0 gBase hExt0
      -- Show `u` models `f.information (contextual S) w`.
      have hUModels : (contextual S).Models u (f.information (contextual S) w) := by
        intro e he
        unfold Firing.information at he
        rcases List.mem_append.mp he with hKTR | hTellM
        · rcases List.mem_append.mp hKTR with hKT | hReadM
          · rcases List.mem_append.mp hKT with hKnow | hTakeM
            · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hKnow
              have h1 := huState e0.1 (.inl (List.mem_map_of_mem he0))
              have h2 := huState e0.2 (.inr (.inl (List.mem_map_of_mem he0)))
              exact h1.trans ((f.knowledge_solved hSol0 e0 he0).trans h2.symm)
            · unfold Firing.matching at hTakeM
              rw [← List.map_uncurry_zip_eq_zipWith] at hTakeM
              obtain ⟨⟨pOpen, oT⟩, hZip, rfl⟩ := List.mem_map.mp hTakeM
              rw [Firing.opened, RuleInstance.map, List.zip_map_left] at hZip
              obtain ⟨⟨p, oT'⟩, hZip', hEqPair⟩ := List.mem_map.mp hZip
              have hEqO : oT = oT' := (Prod.mk.inj hEqPair).2.symm
              have hEqP : instantiateObservation f.opening p = pOpen := (Prod.mk.inj hEqPair).1
              subst hEqO; subst hEqP
              have hpMem : p ∈ f.rule.body.take := (List.of_mem_zip hZip').1
              have hpTerms : p ∈ f.rule.terms := by
                unfold Rule.terms; simp [hpMem]
              have hL := huRule p hpTerms
              have hR := huState (w.label oT) (.inr (.inr ⟨oT, hEnabled.1 oT (List.of_mem_zip hZip').2, rfl⟩))
              have hTakeZip := map_zip_eq_iff (instantiateObservation hG) (scopedLabel (ground S))
                f.rule.body.take takenVals hTakeEq
              have hInPair : (p, term oT) ∈ f.rule.body.take.zip takenVals := by
                change (p, term oT) ∈ f.rule.body.take.zip (f.selection.taken.map term)
                rw [List.zip_map_right]
                exact List.mem_map.mpr ⟨(p, oT), hZip', rfl⟩
              have hGMatch := hTakeZip.2 _ hInPair
              obtain ⟨Γp, patT, rfl, _⟩ := wf.takeShape p hpMem
              have hExtOnP : instantiate hExt0 patT =
                  Rigid.includeTerm b0.arity (unincludeTerm (instantiate hG patT)) :=
                instantiate_rigid_of_agree (h := hG) patT (fun v hv => by
                  simp only [hExt0, liftGroundAssign]
                  rw [hExtAgree v (.inl ⟨observe patT, List.mem_append_left _ hpMem, hv⟩)])
              rcases hToT : term oT with ⟨Γt, tt⟩
              rw [hToT] at hGMatch
              obtain ⟨rfl, hGM⟩ := observe_eq_scopedLabel_mk hGMatch
              have hUn : unincludeTerm (instantiate hG patT) = tt := by
                have := congrArg (unincludeTerm (S := S)) hGM
                exact this.trans (unincludeTerm_includeTerm tt)
              have hLHS : instantiateObservation hExt0 (observe patT) = scopedLabel b0 (term oT) := by
                rw [hToT]
                change observe (instantiate hExt0 patT) = observe (Rigid.includeTerm b0.arity tt)
                rw [hExtOnP, hUn]
              have hRHS : instantiateObservation gBase (w.label oT) = scopedLabel b0 (term oT) :=
                hTerm oT (hEnabled.1 oT (List.of_mem_zip hZip').2) b0 gBase (f.knowledge_solved hSol0)
              exact hL.trans (hLHS.trans (hRHS.symm.trans hR.symm))
          · unfold Firing.matching at hReadM
            rw [← List.map_uncurry_zip_eq_zipWith] at hReadM
            obtain ⟨⟨pOpen, oR⟩, hZip, rfl⟩ := List.mem_map.mp hReadM
            rw [Firing.opened, RuleInstance.map, List.zip_map_left] at hZip
            obtain ⟨⟨p, oR'⟩, hZip', hEqPair⟩ := List.mem_map.mp hZip
            have hEqO : oR = oR' := (Prod.mk.inj hEqPair).2.symm
            have hEqP : instantiateObservation f.opening p = pOpen := (Prod.mk.inj hEqPair).1
            subst hEqO; subst hEqP
            have hpMem : p ∈ f.rule.body.read := (List.of_mem_zip hZip').1
            have hpTerms : p ∈ f.rule.terms := by
              unfold Rule.terms; simp [hpMem]
            have hL := huRule p hpTerms
            have hR := huState (w.label oR) (.inr (.inr ⟨oR, hEnabled.2.1 oR (List.of_mem_zip hZip').2, rfl⟩))
            have hReadZip := map_zip_eq_iff (instantiateObservation hG) (scopedLabel (ground S))
              f.rule.body.read readVals hReadEq
            have hInPair : (p, term oR) ∈ f.rule.body.read.zip readVals := by
              change (p, term oR) ∈ f.rule.body.read.zip (f.selection.read.map term)
              rw [List.zip_map_right]
              exact List.mem_map.mpr ⟨(p, oR), hZip', rfl⟩
            have hGMatch := hReadZip.2 _ hInPair
            obtain ⟨Γp, patT, rfl, _⟩ := wf.readShape p hpMem
            have hExtOnP : instantiate hExt0 patT =
                Rigid.includeTerm b0.arity (unincludeTerm (instantiate hG patT)) :=
              instantiate_rigid_of_agree (h := hG) patT (fun v hv => by
                simp only [hExt0, liftGroundAssign]
                rw [hExtAgree v (.inl ⟨observe patT, List.mem_append_right _ hpMem, hv⟩)])
            rcases hRoR : term oR with ⟨Γr, rt⟩
            rw [hRoR] at hGMatch
            obtain ⟨rfl, hGM⟩ := observe_eq_scopedLabel_mk hGMatch
            have hUn : unincludeTerm (instantiate hG patT) = rt := by
              have := congrArg (unincludeTerm (S := S)) hGM
              exact this.trans (unincludeTerm_includeTerm rt)
            have hLHS : instantiateObservation hExt0 (observe patT) = scopedLabel b0 (term oR) := by
              rw [hRoR]
              change observe (instantiate hExt0 patT) = observe (Rigid.includeTerm b0.arity rt)
              rw [hExtOnP, hUn]
            have hRHS : instantiateObservation gBase (w.label oR) = scopedLabel b0 (term oR) :=
              hTerm oR (hEnabled.2.1 oR (List.of_mem_zip hZip').2) b0 gBase (f.knowledge_solved hSol0)
            exact hL.trans (hLHS.trans (hRHS.symm.trans hR.symm))
        · simp only [Firing.opened, RuleInstance.map, List.mem_map] at hTellM
          obtain ⟨e0, he0, rfl⟩ := hTellM
          obtain ⟨Γt, srt, tL, tR, hE0, hLcov, _⟩ := wf.tellShape e0 he0
          have h1Mem : observe tL ∈ f.rule.terms := by
            unfold Rule.terms; simp only [List.mem_append, List.mem_map]
            exact .inl (.inl (.inl (.inl (.inr ⟨e0, he0, by rw [hE0]⟩))))
          have h2Mem : observe tR ∈ f.rule.terms := by
            unfold Rule.terms; simp only [List.mem_append, List.mem_map]
            exact .inl (.inl (.inl (.inr ⟨e0, he0, by rw [hE0]⟩)))
          rw [hE0]
          have hL := huRule _ h1Mem
          have hR := huRule _ h2Mem
          have hGeq : instantiate hG tL = instantiate hG tR := by
            have hT := hTellEq e0 he0; rw [hE0] at hT; exact observe_injective hT
          have hExtEq : instantiateObservation hExt0 (observe tL) =
              instantiateObservation hExt0 (observe tR) := by
            change observe (instantiate hExt0 tL) = observe (instantiate hExt0 tR)
            apply congrArg observe
            rw [instantiate_rigid_of_agree (h := hG) tL (fun v hv => by
                  simp only [hExt0, liftGroundAssign]; rw [hExtAgree v (.inl (hLcov v hv))]),
                instantiate_rigid_of_agree (h := hG) tR (fun v hv => by
                  simp only [hExt0, liftGroundAssign]
                  rw [hExtAgree v (.inr ⟨e0, he0, by rw [hE0]; exact hv⟩)]),
                hGeq]
          exact hL.trans (hExtEq.trans hR.symm)
      -- Apply `Admits`'s `Entails` at `(b0, u)` to derive contradiction with `hMatch`!
      have hChkOpen : Check.predicate .none (instantiateObservation f.opening (observe pat)) ∈
          (f.opened (contextual S)).checks := by
        simp only [Firing.opened, RuleInstance.map, List.mem_map]
        exact ⟨.predicate .none (observe pat), hc, rfl⟩
      have hNone := (hAdmits.2.2.2 b0 u hUModels).1 _ hChkOpen
      simp only [checkHolds, Quantifier.holds_none] at hNone
      have hPatTerms : observe pat ∈ f.rule.terms := by
        unfold Rule.terms
        simp only [List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inr ⟨.predicate .none (observe pat), hc, by simp [checkTerms]⟩))
      have hPatU := huRule (observe pat) hPatTerms
      have hLblU := huState (w.label o) (.inr (.inr ⟨o, ho, rfl⟩))
      have hLblG : instantiateObservation gBase (w.label o) = scopedLabel b0 (term o) :=
        hTerm o ho b0 gBase (f.knowledge_solved hSol0)
      rcases hTo : term o with ⟨Γo, toTerm⟩
      rw [hTo] at hMatch
      obtain ⟨rfl, hMatchT⟩ := observe_eq_scopedLabel_mk hMatch
      have hPatExt0 : instantiateObservation hExt0 (observe pat) = scopedLabel b0 (term o) := by
        have hUn : unincludeTerm (instantiate hExt pat) = toTerm := by
          have := congrArg (unincludeTerm (S := S)) hMatchT
          exact this.trans (unincludeTerm_includeTerm toTerm)
        rw [hTo]
        change observe (instantiate hExt0 pat) = observe (Rigid.includeTerm b0.arity toTerm)
        apply congrArg observe
        exact (instantiate_rigid_of_agree (h := hExt) pat (fun _ _ => rfl)).trans
          (congrArg (Rigid.includeTerm b0.arity) hUn)
      exact hNone o ho (hPatU.trans (hPatExt0.trans (hLblG.symm.trans hLblU.symm)))
  have hProdEq : f.rule.body.produce.map (instantiateObservation hG) =
      madeVals.map (scopedLabel (ground S)) := by
    apply List.ext_getElem
    · simp [madeVals]
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_attach, madeVals]
      have hj : j < f.rule.body.produce.length := by simpa using hj1
      exact Classical.choose_spec (hProdEx (f.rule.body.produce[j]'hj) (List.getElem_mem hj))
  -- Check `Multiset.ofList takenVals + Multiset.ofList readVals ≤ w.present.val.map term`.
  have hReadNd : f.selection.read.Nodup := by
    have hLen : f.selection.read.length ≤ 1 := hReadLen ▸ wf.atMostOneRead
    cases hr : f.selection.read with
    | nil => exact List.nodup_nil
    | cons x xs =>
        cases xs with
        | nil => exact List.nodup_singleton x
        | cons y ys => simp [hr] at hLen
  have hCombNd : (f.selection.taken ++ f.selection.read).Nodup :=
    List.nodup_append.mpr ⟨hTakenNd, hReadNd, fun a ha b hb hEq => hEnabled.2.2.1 a ha (hEq ▸ hb)⟩
  have hCombSub : Multiset.ofList (f.selection.taken ++ f.selection.read) ≤ w.present.val := by
    rw [Multiset.le_iff_count]
    intro o
    have hNodupM : (Multiset.ofList (f.selection.taken ++ f.selection.read)).Nodup :=
      Multiset.coe_nodup.mpr hCombNd
    by_cases ho : o ∈ f.selection.taken ++ f.selection.read
    · have hMem : o ∈ w.present := by
        rcases List.mem_append.mp ho with ht | hr
        · exact hEnabled.1 o ht
        · exact hEnabled.2.1 o hr
      rw [Multiset.count_eq_one_of_mem hNodupM (Multiset.mem_coe.mpr ho),
        Multiset.count_eq_one_of_mem w.present.nodup hMem]
    · rw [Multiset.count_eq_zero.mpr (by simpa using ho)]
      exact Nat.zero_le _
  have hLeBag : Multiset.ofList takenVals + Multiset.ofList readVals ≤ w.present.val.map term := by
    have hMap := Multiset.map_le_map (f := term) hCombSub
    simpa [takenVals, readVals, Multiset.coe_add] using hMap
  have hMadeLen' : f.selection.made.length = madeVals.length := by
    simp [madeVals, hProdLen]
  have hRB := relabel_scoped_bag term hTakenNd hEnabled.1 hMadeNd hEnabled.2.2.2 hMadeLen'
  let M' := w.present.val.map term - Multiset.ofList takenVals + Multiset.ofList madeVals
  refine ⟨M', ⟨f.rule, f.member, takenVals, readVals, madeVals,
    ⟨hG, hTakeEq, hReadEq, hTellEq, hChecksG, hProdEq⟩, hLeBag, rfl⟩, ?_⟩
  rw [RuleSyntax.result_eq]
  refine ⟨⟨b0, σ0, hSol0⟩, ?_⟩
  have hPres : (f.result (contextual S) w).present =
      (w.present \ f.selection.taken.toFinset) ∪ f.selection.made.toFinset := by
    ext o
    simp [Firing.result, mem_fire, Selection.commit, Finset.mem_union, Finset.mem_sdiff]
  have hTakeZip := map_zip_eq_iff (instantiateObservation hG) (scopedLabel (ground S)) f.rule.body.take takenVals hTakeEq
  have hReadZip := map_zip_eq_iff (instantiateObservation hG) (scopedLabel (ground S)) f.rule.body.read readVals hReadEq
  -- Any solution `(b, σ)` of `f.information` agrees with `hG` on every `InfoVar`.
  have hSolAgree : ∀ (b : Frame S) (σ : Assignment ((declarations S).target f.ext).arity b.arity),
      (contextual S).Models σ (f.information (contextual S) w) →
      ∀ v : f.rule.locals.Names, InfoVar f.rule v →
        (Assignment.compose σ f.opening) v = Rigid.includeTerm b.arity (unincludeTerm (hG v)) := by
    intro b σ hSol
    have hTR : ∀ v : f.rule.locals.Names, TakeReadVar f.rule v →
        (Assignment.compose σ f.opening) v = Rigid.includeTerm b.arity (unincludeTerm (hG v)) := by
      intro v ⟨patObs, hPatMem, hMent⟩
      rcases List.mem_append.mp hPatMem with hInTake | hInRead
      · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInTake
        obtain ⟨Γp, patT, hPatObsEq, hGM⟩ := wf.takeShape patObs hInTake
        have hjT : j < f.selection.taken.length := by omega
        have hZip : ((f.opened (contextual S)).take[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
            f.selection.taken[j]'hjT) ∈ (f.opened (contextual S)).take.zip f.selection.taken := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [Firing.opened, RuleInstance.map, hj, hjT], by simp⟩
        have hSolved := f.take_solved hSol hZip
        simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolved
        rw [instantiateObservation_comp, instantiateObservation_comp] at hSolved
        erw [hTerm _ (hEnabled.1 _ (List.getElem_mem hjT)) b _ (f.knowledge_solved hSol)] at hSolved
        rw [hPatEq, hPatObsEq] at hSolved
        have hPairG : (f.rule.body.take[j]'hj, takenVals[j]'(by simp [takenVals, hjT])) ∈
            f.rule.body.take.zip takenVals := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [hj, takenVals, hjT], by simp⟩
        have hGroundEq := hTakeZip.2 _ hPairG
        rw [hPatEq, hPatObsEq] at hGroundEq
        simp only [takenVals, List.getElem_map] at hGroundEq
        rcases hTo : term (f.selection.taken[j]'hjT) with ⟨Γt, tt⟩
        rw [hTo] at hSolved hGroundEq
        obtain ⟨rfl, hSolvedT⟩ := observe_eq_scopedLabel_mk hSolved
        have hGroundT : instantiate hG patT = Rigid.includeTerm (ground S).arity tt :=
          observe_injective hGroundEq
        have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
        obtain ⟨gVal, hg1, hg2⟩ := guardedMatch_invert_unique hGM hSolvedT hGroundT v hMent'
        rw [hg1, hg2, unincludeTerm_includeTerm]
      · obtain ⟨j, hj, hPatEq⟩ := List.mem_iff_getElem.mp hInRead
        obtain ⟨Γp, patT, hPatObsEq, hGM⟩ := wf.readShape patObs hInRead
        have hjR : j < f.selection.read.length := by omega
        have hZip : ((f.opened (contextual S)).read[j]'(by simpa [Firing.opened, RuleInstance.map] using hj),
            f.selection.read[j]'hjR) ∈ (f.opened (contextual S)).read.zip f.selection.read := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [Firing.opened, RuleInstance.map, hj, hjR], by simp⟩
        have hSolved := f.read_solved hSol hZip
        simp only [Firing.opened, RuleInstance.map, List.getElem_map, Firing.row, contextual] at hSolved
        rw [instantiateObservation_comp, instantiateObservation_comp] at hSolved
        erw [hTerm _ (hEnabled.2.1 _ (List.getElem_mem hjR)) b _ (f.knowledge_solved hSol)] at hSolved
        rw [hPatEq, hPatObsEq] at hSolved
        have hPairG : (f.rule.body.read[j]'hj, readVals[j]'(by simp [readVals, hjR])) ∈
            f.rule.body.read.zip readVals := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [hj, readVals, hjR], by simp⟩
        have hGroundEq := hReadZip.2 _ hPairG
        rw [hPatEq, hPatObsEq] at hGroundEq
        simp only [readVals, List.getElem_map] at hGroundEq
        rcases hRo : term (f.selection.read[j]'hjR) with ⟨Γr, rt⟩
        rw [hRo] at hSolved hGroundEq
        obtain ⟨rfl, hSolvedT⟩ := observe_eq_scopedLabel_mk hSolved
        have hGroundT : instantiate hG patT = Rigid.includeTerm (ground S).arity rt :=
          observe_injective hGroundEq
        have hMent' : MentionsMeta v patT := by rw [hPatObsEq] at hMent; exact hMent
        obtain ⟨gVal, hg1, hg2⟩ := guardedMatch_invert_unique hGM hSolvedT hGroundT v hMent'
        rw [hg1, hg2, unincludeTerm_includeTerm]
    intro v hv
    rcases hv with hTakeRead | ⟨e, he, hMent⟩
    · exact hTR v hTakeRead
    · obtain ⟨Γt, srt, tL, tR, rfl, hLcov, hRgm⟩ := wf.tellShape e he
      have hTellOpen : (instantiateObservation f.opening (observe tL),
          instantiateObservation f.opening (observe tR)) ∈ (f.opened (contextual S)).tell := by
        simp only [Firing.opened, RuleInstance.map, List.mem_map]
        exact ⟨(observe tL, observe tR), he, rfl⟩
      have hTSol := f.tell_solved hSol hTellOpen
      change instantiateObservation σ (instantiateObservation f.opening (observe tL)) =
        instantiateObservation σ (instantiateObservation f.opening (observe tR)) at hTSol
      rw [instantiateObservation_comp, instantiateObservation_comp] at hTSol
      have hEq1 := observe_injective hTSol
      have hLrig := instantiate_rigid_of_agree (h := hG) tL (fun u hu => hTR u (hLcov u hu))
      have hGeq : instantiate hG tL = instantiate hG tR := observe_injective (hTellEq _ he)
      have hRsol : instantiate (Assignment.compose σ f.opening) tR =
          Rigid.includeTerm b.arity (unincludeTerm (instantiate hG tR)) := by
        rw [← hEq1, hLrig, hGeq]
      have hRground : instantiate hG tR =
          Rigid.includeTerm (ground S).arity (unincludeTerm (instantiate hG tR)) :=
        (includeTerm_unincludeTerm _).symm
      obtain ⟨gVal, hg1, hg2⟩ := guardedMatch_invert_unique hRgm hRsol hRground v hMent
      rw [hg1, hg2, unincludeTerm_includeTerm]
  refine ⟨relabelScoped term f.selection.made madeVals, ?_, ?_⟩
  · intro o ho b σ hSol
    dsimp only [Firing.result] at σ hSol ⊢
    by_cases hMade : o ∈ f.selection.made
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMade
      have hIdxProd : i < f.rule.body.produce.length := by omega
      have hIdxMade : i < madeVals.length := by omega
      have hPairProd : (f.selection.made[i],
          (f.opened (contextual S)).produce[i]'(by simpa [Firing.opened, RuleInstance.map] using hIdxProd)) ∈
          f.selection.made.zip (f.opened (contextual S)).produce := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [Firing.opened, RuleInstance.map, hIdxProd, hi], by simp⟩
      have hLbl := f.result_label_made hAdmits.1 hPairProd
      dsimp only [Firing.result] at hLbl
      rw [hLbl]
      have hTermVal : relabelScoped term f.selection.made madeVals f.selection.made[i] = madeVals[i] := by
        apply hRB.2.1 (f.selection.made[i], madeVals[i])
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi, hIdxMade], by simp⟩
      rw [hTermVal]
      have hProdSpec := Classical.choose_spec (hProdEx (f.rule.body.produce[i]'hIdxProd) (List.getElem_mem hIdxProd))
      obtain ⟨Γp, uProd, huProd, hUcov⟩ := wf.prodShape (f.rule.body.produce[i]'hIdxProd) (List.getElem_mem hIdxProd)
      have hMiEq : madeVals[i]'hIdxMade = Classical.choose (hProdEx (f.rule.body.produce[i]'hIdxProd) (List.getElem_mem hIdxProd)) := by
        simp [madeVals]
      have hProdSpec' : instantiateObservation hG (observe uProd) = scopedLabel (ground S) (madeVals[i]'hIdxMade) := by
        rw [← huProd, hMiEq]; exact hProdSpec
      rcases hMi : madeVals[i]'hIdxMade with ⟨Γm, tm⟩
      rw [hMi] at hProdSpec'
      obtain ⟨rfl, hProdGT⟩ := observe_eq_scopedLabel_mk hProdSpec'
      have hUnProd : unincludeTerm (instantiate hG uProd) = tm := by
        have := congrArg (unincludeTerm (S := S)) hProdGT
        exact this.trans (unincludeTerm_includeTerm tm)
      simp only [Firing.opened, RuleInstance.map, List.getElem_map, contextual]
      rw [instantiateObservation_comp, huProd]
      change observe (instantiate (Assignment.compose σ f.opening) uProd) =
        observe (Rigid.includeTerm b.arity tm)
      apply congrArg observe
      rw [instantiate_rigid_of_agree (h := hG) uProd (fun v hv => hSolAgree b σ hSol v (hUcov v hv)), hUnProd]
    · have hLbl := f.result_label_other (X := contextual S) (s := w) hMade
      dsimp only [Firing.result] at hLbl
      rw [hLbl]
      have hOldMem : o ∈ w.present := by
        rw [hPres, Finset.mem_union, Finset.mem_sdiff] at ho
        exact ho.elim And.left (fun hm => absurd (List.mem_toFinset.mp hm) hMade)
      rw [hRB.1 o hOldMem hMade]
      dsimp only [Firing.row, contextual]
      rw [instantiateObservation_comp]
      exact hTerm o hOldMem b (Assignment.compose σ ((declarations S).weaken f.ext))
        (f.knowledge_solved hSol)
  · rw [hPres, hRB.2.2]
    convert rfl

/-- Multi-step forward bisimulation along `Relation.ReflTransGen`. -/
theorem guarded_bisim_runs_forward {O : Type} [DecidableEq O] [Infinite O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, GuardedWellFormedRule atomSort r)
    {w : RuleSyntax.State (Terms S) O} {M M' : Multiset (ScopedAtom S atomSort)}
    (hCarry : ScopedCarriesBag w M)
    (hRun : Relation.ReflTransGen (GuardedMultisetStep atomSort P) M M') :
    ∃ w', Relation.ReflTransGen (RuleSyntax.Transition (contextual S) O (declarations S) P) w w' ∧
      ScopedCarriesBag w' M' := by
  induction hRun generalizing w with
  | refl => exact ⟨w, .refl, hCarry⟩
  | tail _ hLast ih =>
      obtain ⟨w1, hRun1, hCarry1⟩ := ih hCarry
      obtain ⟨w2, hStep2, hCarry2⟩ := guarded_bisim_forward hWF hCarry1 hLast
      exact ⟨w2, hRun1.tail hStep2, hCarry2⟩

/-- Multi-step backward bisimulation along `Relation.ReflTransGen`. -/
theorem guarded_bisim_runs_backward {O : Type} [DecidableEq O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, GuardedWellFormedRule atomSort r)
    {w w' : RuleSyntax.State (Terms S) O} {M : Multiset (ScopedAtom S atomSort)}
    (hCarry : ScopedCarriesBag w M)
    (hRun : Relation.ReflTransGen (RuleSyntax.Transition (contextual S) O (declarations S) P) w w') :
    ∃ M', Relation.ReflTransGen (GuardedMultisetStep atomSort P) M M' ∧
      ScopedCarriesBag w' M' := by
  induction hRun with
  | refl => exact ⟨M, .refl, hCarry⟩
  | tail _ hLast ih =>
      obtain ⟨M1, hRun1, hCarry1⟩ := ih
      obtain ⟨M2, hStep2, hCarry2⟩ := guarded_bisim_backward hWF hCarry1 hLast
      exact ⟨M2, hRun1.tail hStep2, hCarry2⟩

/-- Exact correspondence between terminal `RuleSyntax.Transition` states and terminal
guarded multiset bags. -/
theorem guarded_terminal_iff {O : Type} [DecidableEq O] [Infinite O] {atomSort : S.Srt}
    {P : RuleSyntax.Program (Terms S)} (hWF : ∀ r ∈ P, GuardedWellFormedRule atomSort r)
    {w : RuleSyntax.State (Terms S) O} {M : Multiset (ScopedAtom S atomSort)}
    (hCarry : ScopedCarriesBag w M) :
    (∀ w', ¬ RuleSyntax.Transition (contextual S) O (declarations S) P w w') ↔
    (∀ M', ¬ GuardedMultisetStep atomSort P M M') := by
  constructor
  · intro hNo M' hStep
    obtain ⟨w', hTr, _⟩ := guarded_bisim_forward hWF hCarry hStep
    exact hNo w' hTr
  · intro hNo w' hTr
    obtain ⟨M', hStep, _⟩ := guarded_bisim_backward hWF hCarry hTr
    exact hNo M' hStep

end Generic

end GuardedBridge

/-! ## Section 2: Native Higher-Order Reflective Target Signature & Reflection Separation (Pillar 1) -/

/-- A general higher-order object signature supporting arbitrary constants, unary and
binary constructors, arbitrary 1-variable binder constructors (e.g. `λ`, `ν`), and
2-argument value+binder constructors (e.g. `let`, `recv`), plus built-in collection
constructors (`cNil`, `cCons`). -/
structure HOSig where
  Const : Type
  Unary : Type
  Binary : Type
  Binder : Type
  BindBin : Type

/-- Object operators of an `HOSig`. -/
inductive ObjOp (Sg : HOSig) : Unit → Type where
  | const (c : Sg.Const) : ObjOp Sg ()
  | unary (u : Sg.Unary) : ObjOp Sg ()
  | binary (b : Sg.Binary) : ObjOp Sg ()
  | binder (l : Sg.Binder) : ObjOp Sg ()
  | bindBin (bb : Sg.BindBin) : ObjOp Sg ()
  | cNil : ObjOp Sg ()
  | cCons : ObjOp Sg ()

/-- Binding arities of object operators (native `OSLF.Binding` binders). -/
def objArity {Sg : HOSig} : {s : Unit} → ObjOp Sg s → List (List Unit × Unit)
  | _, .const _ => []
  | _, .unary _ => [([], ())]
  | _, .binary _ => [([], ()), ([], ())]
  | _, .binder _ => [([()], ())]
  | _, .bindBin _ => [([], ()), ([()], ())]
  | _, .cNil => []
  | _, .cCons => [([], ()), ([], ())]

/-- The native binding signature of object terms for an `HOSig`. -/
abbrev objSig (Sg : HOSig) : Signature where
  Srt := Unit
  Op := ObjOp Sg
  arity := objArity

/-- An object term of `Sg` at native binder depth `Γ : List Unit`. -/
abbrev ObjTerm (Sg : HOSig) (Γ : Ctx (objSig Sg)) : Type :=
  Term (objSig Sg) Γ ()

/-- Sorts of the Higher-Order Reflective Transform target signature. -/
inductive TargetSrt where
  | tm     -- object terms with native binders
  | mode   -- focus mode: same | rawStep | step
  | hyp    -- local hypothesis stack
  | cont0  -- 0-arg quoted continuation `@0(atom)`
  | cont1  -- 1-arg quoted HO continuation `@1(x. atom)`
  | pred   -- 2-arg pointwise HO continuation `@P(x. k. atom)`
  | atom   -- space atoms (active CPS atoms, inert quoted atoms, table rows)
  | head   -- head symbol tag for O(1) table dispatch
deriving DecidableEq

/-- Operators of the Higher-Order Reflective Transform target signature. -/
inductive TargetOp (Sg : HOSig) (Judg : Type) : TargetSrt → Type where
  -- Object terms
  | tConst (c : Sg.Const) : TargetOp Sg Judg .tm
  | tUnary (u : Sg.Unary) : TargetOp Sg Judg .tm
  | tBinary (b : Sg.Binary) : TargetOp Sg Judg .tm
  | tBinder (l : Sg.Binder) : TargetOp Sg Judg .tm
  | tBindBin (bb : Sg.BindBin) : TargetOp Sg Judg .tm
  | tCNil : TargetOp Sg Judg .tm
  | tCCons : TargetOp Sg Judg .tm
  | tAppHead : TargetOp Sg Judg .tm
  -- Focus modes
  | mSame : TargetOp Sg Judg .mode
  | mRawStep : TargetOp Sg Judg .mode
  | mStep : TargetOp Sg Judg .mode
  -- Local hypothesis stacks
  | hNil : TargetOp Sg Judg .hyp
  | hCons (j : Judg) : TargetOp Sg Judg .hyp
  -- First-class HO quotation (`@`)
  | qCont0 : TargetOp Sg Judg .cont0
  | qCont1 : TargetOp Sg Judg .cont1
  | qPred : TargetOp Sg Judg .pred
  -- Head tags
  | hSym (id : ℕ) : TargetOp Sg Judg .head
  -- Space atoms: reflection (`@` inert vs `*` activation)
  | aQuotedCont0 : TargetOp Sg Judg .atom
  | aQuotedCont1 : TargetOp Sg Judg .atom
  | aAct0 : TargetOp Sg Judg .atom
  | aAct1 : TargetOp Sg Judg .atom
  -- Space atoms: nondeterministic focus, exchange, reachability, binders
  | aFocus : TargetOp Sg Judg .atom
  | aFocusH : TargetOp Sg Judg .atom
  | aExchange : TargetOp Sg Judg .atom
  | aExchangeH : TargetOp Sg Judg .atom
  | aReach : TargetOp Sg Judg .atom
  | aReachH : TargetOp Sg Judg .atom
  | aUnderBinder (l : Sg.Binder) : TargetOp Sg Judg .atom
  | aUnderBindBin (bb : Sg.BindBin) : TargetOp Sg Judg .atom
  | aRet : TargetOp Sg Judg .atom
  -- Space atoms: equality, pointwise `each`, judgments, local lookup, stratified `absent`
  | aEq : TargetOp Sg Judg .atom
  | aEach : TargetOp Sg Judg .atom
  | aJudg (j : Judg) : TargetOp Sg Judg .atom
  | aJudgH (j : Judg) : TargetOp Sg Judg .atom
  | aHypLookup (j : Judg) : TargetOp Sg Judg .atom
  | aAbsent (j : Judg) : TargetOp Sg Judg .atom
  | aAbsentH (j : Judg) : TargetOp Sg Judg .atom
  | aDerived (j : Judg) : TargetOp Sg Judg .atom
  | aDerivedH (j : Judg) : TargetOp Sg Judg .atom
  -- Space atoms: terminal results
  | aDone : TargetOp Sg Judg .atom
  | aOk : TargetOp Sg Judg .atom
  -- Space atoms: O(1) table-driven dispatch vs O(N) scan
  | aHeadEntry : TargetOp Sg Judg .atom
  | aDispatch : TargetOp Sg Judg .atom
  | aMissScan (idx : ℕ) : TargetOp Sg Judg .atom
  | aHitOut : TargetOp Sg Judg .atom
  | aMissOut : TargetOp Sg Judg .atom

/-- Binding arities of `TargetOp`. -/
def targetArity {Sg : HOSig} {Judg : Type} :
    {s : TargetSrt} → TargetOp Sg Judg s → List (List TargetSrt × TargetSrt)
  | _, .tConst _ => []
  | _, .tUnary _ => [([], .tm)]
  | _, .tBinary _ => [([], .tm), ([], .tm)]
  | _, .tBinder _ => [([.tm], .tm)]
  | _, .tBindBin _ => [([], .tm), ([.tm], .tm)]
  | _, .tCNil => []
  | _, .tCCons => [([], .tm), ([], .tm)]
  | _, .tAppHead => [([], .head), ([], .tm)]
  | _, .mSame => []
  | _, .mRawStep => []
  | _, .mStep => []
  | _, .hNil => []
  | _, .hCons _ => [([], .tm), ([], .hyp)]
  | _, .qCont0 => [([], .atom)]
  | _, .qCont1 => [([.tm], .atom)]
  | _, .qPred => [([.tm, .cont0], .atom)]
  | _, .hSym _ => []
  | _, .aQuotedCont0 => [([], .cont0)]
  | _, .aQuotedCont1 => [([], .cont1)]
  | _, .aAct0 => [([], .cont0)]
  | _, .aAct1 => [([], .cont1), ([], .tm)]
  | _, .aFocus => [([], .mode), ([], .tm), ([], .cont1)]
  | _, .aFocusH => [([], .mode), ([], .tm), ([], .hyp), ([], .cont1)]
  | _, .aExchange => [([], .tm), ([], .cont1)]
  | _, .aExchangeH => [([], .tm), ([], .hyp), ([], .cont1)]
  | _, .aReach => [([], .tm), ([], .tm), ([], .cont0)]
  | _, .aReachH => [([], .tm), ([], .tm), ([], .hyp), ([], .cont0)]
  | _, .aUnderBinder _ => [([], .cont1)]
  | _, .aUnderBindBin _ => [([], .tm), ([], .cont1)]
  | _, .aRet => [([], .tm)]
  | _, .aEq => [([], .tm), ([], .tm), ([], .cont0)]
  | _, .aEach => [([], .tm), ([], .pred), ([], .cont0)]
  | _, .aJudg _ => [([], .tm), ([], .cont0)]
  | _, .aJudgH _ => [([], .tm), ([], .hyp), ([], .cont0)]
  | _, .aHypLookup _ => [([], .tm), ([], .hyp), ([], .cont0)]
  | _, .aAbsent _ => [([], .tm), ([], .cont0)]
  | _, .aAbsentH _ => [([], .tm), ([], .hyp), ([], .cont0)]
  | _, .aDerived _ => [([], .tm)]
  | _, .aDerivedH _ => [([], .tm), ([], .hyp)]
  | _, .aDone => [([], .tm)]
  | _, .aOk => []
  | _, .aHeadEntry => [([], .tm), ([], .head)]
  | _, .aDispatch => [([], .tm), ([], .cont1)]
  | _, .aMissScan _ => [([], .tm), ([], .cont1)]
  | _, .aHitOut => [([], .tm), ([], .tm)]
  | _, .aMissOut => [([], .tm)]

/-- The native Higher-Order Reflective Transform target binding signature. -/
abbrev targetSig (Sg : HOSig) (Judg : Type) : Signature where
  Srt := TargetSrt
  Op := TargetOp Sg Judg
  arity := targetArity

/-! ### Finite-frame & higher-order metavariable helpers on `targetSig` -/

section TargetHelpers

variable {Sg : HOSig} {Judg : Type}

local notation "TSig" => targetSig Sg Judg

/-- A finite declaration frame built from a list of metavariable arities. -/
abbrev tFrameOf (arities : List (MetaArity TSig)) : Frame TSig where
  Names := Fin arities.length
  arity i := arities[i]

/-- Lift a `TargetOp` into any declaration frame `F`. -/
abbrev top {F : Frame TSig} {Γ : Ctx TSig} {s : TargetSrt}
    (o : TargetOp Sg Judg s)
    (args : Args (signature TSig F.arity) (targetArity o) Γ) :
    Term (signature TSig F.arity) Γ s :=
  .op (.inl o) args

/-- A schematic metavariable generator in `tFrameOf arities`. -/
abbrev tmv {arities : List (MetaArity TSig)} (i : Fin arities.length) :
    Term (signature TSig (tFrameOf arities).arity) arities[i].1 arities[i].2 :=
  generator (tFrameOf arities).arity i

/-- Apply any contextual metavariable `v` of arity `(params, srt)` to arguments. -/
def tAppMeta {F : Frame TSig} {Γ : Ctx TSig} {params : Ctx TSig} {srt : TargetSrt}
    (v : F.Names) (hv : F.arity v = (params, srt))
    (args : Args (signature TSig F.arity) (params.map fun s => ([], s)) Γ) :
    Term (signature TSig F.arity) Γ srt :=
  cast (congrArg (Term (signature TSig F.arity) Γ) (congrArg Prod.snd hv))
    (Term.op (S := signature TSig F.arity) (.inr (.mk v))
      (cast (congrArg (fun ps : Ctx TSig => Args (signature TSig F.arity) (ps.map fun s => ([], s)) Γ)
        (congrArg Prod.fst hv).symm) args))

/-- Build an argument list matching `params` by passing `selfArgs` on the tail `Γ`. -/
def selfArgsAt {T : Signature} : (Γ : Ctx T) →
    Args T (Γ.map fun s => ([], s)) Γ :=
  fun Γ => selfArgs (T := T) Γ

/-- Apply a 1-arg HO continuation metavariable `v` of arity `(.tm :: Γ, .atom)`
to an argument `arg : Term ... Γ .tm` and the ambient context variables `selfArgs Γ`. -/
def tAppCont1 {F : Frame TSig} {Γ : Ctx TSig}
    (v : F.Names) (hv : F.arity v = (.tm :: Γ, .atom))
    (arg : Term (signature TSig F.arity) Γ .tm) :
    Term (signature TSig F.arity) Γ .atom :=
  tAppMeta v hv (.cons arg (selfArgs (T := signature TSig F.arity) Γ))

/-- Apply a 2-arg pointwise HO continuation metavariable `v` of arity `(.tm :: .cont0 :: Γ, .atom)`
to `(arg, kNext)` and the ambient context variables `selfArgs Γ`. -/
def tAppPred {F : Frame TSig} {Γ : Ctx TSig}
    (v : F.Names) (hv : F.arity v = (.tm :: .cont0 :: Γ, .atom))
    (arg : Term (signature TSig F.arity) Γ .tm)
    (kNext : Term (signature TSig F.arity) Γ .cont0) :
    Term (signature TSig F.arity) Γ .atom :=
  tAppMeta v hv (.cons arg (.cons kNext (selfArgs (T := signature TSig F.arity) Γ)))

/-- Lift a ground assignment into `ground TSig`. -/
def mkTAssign {F : Frame TSig}
    (g : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2) :
    Assignment F.arity (ground TSig).arity :=
  fun v => Rigid.includeTerm (ground TSig).arity (g v)

private theorem tArgsToSub_include {F : Frame TSig} :
    ∀ (params : Ctx TSig) {Γ : Ctx TSig}
      (argsG : Args TSig (params.map fun s => ([], s)) Γ) (s : TargetSrt) (idx : Var params s),
      argsToSub (S := signature TSig F.arity) (Rigid.includeArgs F.arity argsG) s idx =
        Rigid.includeTerm F.arity (argsToSub (S := TSig) argsG s idx)
  | [], _, _, _, idx => nomatch idx
  | _ :: _, _, .cons _ _, _, .zero => rfl
  | _ :: rest, _, .cons _ tl, s, .succ idx => tArgsToSub_include rest tl s idx

mutual
private theorem includeTerm_rename {F : Frame TSig} :
    ∀ {Δ Θ : Ctx TSig} {s : TargetSrt} (ρ : Ren TSig Δ Θ) (t : Term TSig Δ s),
      Rigid.includeTerm F.arity (rename ρ t) =
        rename (S := signature TSig F.arity) ρ (Rigid.includeTerm F.arity t)
  | _, _, _, _, .var _ => rfl
  | _, _, _, ρ, .op o args =>
      congrArg (Term.op (S := signature TSig F.arity) (.inl o)) (includeArgs_rename ρ args)

private theorem includeArgs_rename {F : Frame TSig} :
    ∀ {as : List (List TargetSrt × TargetSrt)} {Δ Θ : Ctx TSig}
      (ρ : Ren TSig Δ Θ) (args : Args TSig as Δ),
      Rigid.includeArgs F.arity (renameArgs ρ args) =
        renameArgs (S := signature TSig F.arity) ρ (Rigid.includeArgs F.arity args)
  | _, _, _, _, .nil => rfl
  | _, _, _, ρ, .cons (bs := bs) hd tl =>
      congrArg₂ Args.cons (includeTerm_rename (liftRen ρ bs) hd) (includeArgs_rename ρ tl)
end

private theorem includeArgs_selfArgs {F : Frame TSig} :
    ∀ (Γ : Ctx TSig),
      Rigid.includeArgs F.arity (selfArgs (T := TSig) Γ) = selfArgs (T := signature TSig F.arity) Γ
  | [] => rfl
  | _ :: rest => by
      simp only [selfArgs, Rigid.includeArgs, Rigid.includeTerm, ← includeArgs_selfArgs rest]
      congr 1
      exact includeArgs_rename _ _

theorem instantiate_tAppMeta {F : Frame TSig} {Γ : Ctx TSig}
    {params : Ctx TSig} {srt : TargetSrt}
    (g : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2)
    (v : F.Names) (hv : F.arity v = (params, srt))
    (args : Args (signature TSig F.arity) (params.map fun s => ([], s)) Γ)
    (argsG : Args TSig (params.map fun s => ([], s)) Γ)
    (hArgs : instantiateArgs (mkTAssign g) args = Rigid.includeArgs (ground TSig).arity argsG) :
    instantiate (mkTAssign g) (tAppMeta v hv args) =
      Rigid.includeTerm (ground TSig).arity
        (OSLF.Binding.bind (argsToSub (S := TSig) argsG)
          (cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2) hv) (g v))) := by
  unfold tAppMeta
  have hPair : ∀ (p : MetaArity TSig) (hp : F.arity v = p)
      (a : Args (signature TSig F.arity) (p.1.map fun s => ([], s)) Γ)
      (aG : Args TSig (p.1.map fun s => ([], s)) Γ),
      instantiateArgs (mkTAssign g) a = Rigid.includeArgs (ground TSig).arity aG →
      instantiate (mkTAssign g)
        (cast (congrArg (Term (signature TSig F.arity) Γ) (congrArg Prod.snd hp))
          (Term.op (S := signature TSig F.arity) (.inr (.mk v))
            (cast (congrArg (fun ps : Ctx TSig => Args (signature TSig F.arity) (ps.map fun s => ([], s)) Γ)
              (congrArg Prod.fst hp).symm) a))) =
        Rigid.includeTerm (ground TSig).arity
          (OSLF.Binding.bind (argsToSub (S := TSig) aG)
            (cast (congrArg (fun q : MetaArity TSig => Term TSig q.1 q.2) hp) (g v))) := by
    rintro _ rfl a aG hA
    simp only [cast_eq, instantiate, hA, mkTAssign]
    rw [Rigid.include_bind]
    congr 1
    funext s idx
    exact tArgsToSub_include (F := ground TSig) _ aG s idx
  exact hPair (params, srt) hv args argsG hArgs

/-- Ground 1-arg HO continuation instantiation `k[v / var 0]` at any ambient context `Γ`. -/
def instCont1 {Γ : Ctx TSig} (k : Term TSig (.tm :: Γ) .atom) (v : Term TSig Γ .tm) :
    Term TSig Γ .atom :=
  OSLF.Binding.inst k v

/-- Ground 2-arg pointwise HO continuation instantiation `B[x / var 0, k / var 1]` at context `Γ`. -/
def instPred {Γ : Ctx TSig} (b : Term TSig (.tm :: .cont0 :: Γ) .atom)
    (x : Term TSig Γ .tm) (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  OSLF.Binding.bind
    (argsToSub (S := TSig) (bs := .tm :: .cont0 :: Γ)
      (Args.cons (bs := []) x (Args.cons (bs := []) k (selfArgs (T := TSig) Γ)))) b

theorem argsToSub_cons_selfArgs {Γ : Ctx TSig} (v : Term TSig Γ .tm) :
    argsToSub (S := TSig) (bs := .tm :: Γ)
      (Args.cons (bs := []) v (selfArgs (T := TSig) Γ)) = extend v := by
  funext s idx
  cases idx with
  | zero => rfl
  | succ i => exact argsToSub_selfArgs Γ s i

theorem instantiate_tAppCont1 {F : Frame TSig} {Γ : Ctx TSig}
    {g : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2}
    {v : F.Names} {hv : F.arity v = (.tm :: Γ, .atom)}
    {arg : Term (signature TSig F.arity) Γ .tm} (argG : Term TSig Γ .tm)
    (hArg : instantiate (mkTAssign g) arg = Rigid.includeTerm (ground TSig).arity argG) :
    instantiate (mkTAssign g) (tAppCont1 v hv arg) =
      Rigid.includeTerm (ground TSig).arity
        (instCont1 (cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2) hv) (g v)) argG) := by
  have hSelf : instantiateArgs (mkTAssign g) (selfArgs (T := signature TSig F.arity) Γ) =
      Rigid.includeArgs (ground TSig).arity (selfArgs (T := TSig) Γ) := by
    rw [instantiateArgs_selfArgs, includeArgs_selfArgs]
  have h := instantiate_tAppMeta g v hv
    (Args.cons (bs := []) arg (selfArgs (T := signature TSig F.arity) Γ))
    (Args.cons (bs := []) argG (selfArgs (T := TSig) Γ))
    (by simp [instantiateArgs, Rigid.includeArgs, hArg, hSelf])
  simpa only [tAppCont1, instCont1, OSLF.Binding.inst, argsToSub_cons_selfArgs] using h

theorem instantiate_tAppPred {F : Frame TSig} {Γ : Ctx TSig}
    {g : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2}
    {v : F.Names} {hv : F.arity v = (.tm :: .cont0 :: Γ, .atom)}
    {arg : Term (signature TSig F.arity) Γ .tm} (argG : Term TSig Γ .tm)
    {kNext : Term (signature TSig F.arity) Γ .cont0} (kG : Term TSig Γ .cont0)
    (hArg : instantiate (mkTAssign g) arg = Rigid.includeTerm (ground TSig).arity argG)
    (hK : instantiate (mkTAssign g) kNext = Rigid.includeTerm (ground TSig).arity kG) :
    instantiate (mkTAssign g) (tAppPred v hv arg kNext) =
      Rigid.includeTerm (ground TSig).arity
        (instPred (cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2) hv) (g v)) argG kG) := by
  have hSelf : instantiateArgs (mkTAssign g) (selfArgs (T := signature TSig F.arity) Γ) =
      Rigid.includeArgs (ground TSig).arity (selfArgs (T := TSig) Γ) := by
    rw [instantiateArgs_selfArgs, includeArgs_selfArgs]
  exact instantiate_tAppMeta g v hv
    (Args.cons (bs := []) arg (Args.cons (bs := []) kNext (selfArgs (T := signature TSig F.arity) Γ)))
    (Args.cons (bs := []) argG (Args.cons (bs := []) kG (selfArgs (T := TSig) Γ)))
    (by simp [instantiateArgs, Rigid.includeArgs, hArg, hK, hSelf])

-- Ground term constructors
def gConst {Γ : Ctx TSig} (c : Sg.Const) : Term TSig Γ .tm := .op (.tConst c) .nil
def gUnary {Γ : Ctx TSig} (u : Sg.Unary) (a : Term TSig Γ .tm) : Term TSig Γ .tm :=
  .op (.tUnary u) (.cons a .nil)
def gBinary {Γ : Ctx TSig} (b : Sg.Binary) (a c : Term TSig Γ .tm) : Term TSig Γ .tm :=
  .op (.tBinary b) (.cons a (.cons c .nil))
def gBinder {Γ : Ctx TSig} (l : Sg.Binder) (body : Term TSig (.tm :: Γ) .tm) : Term TSig Γ .tm :=
  .op (.tBinder l) (.cons body .nil)
def gBindBin {Γ : Ctx TSig} (bb : Sg.BindBin) (e : Term TSig Γ .tm)
    (body : Term TSig (.tm :: Γ) .tm) : Term TSig Γ .tm :=
  .op (.tBindBin bb) (.cons e (.cons body .nil))
def gCNil {Γ : Ctx TSig} : Term TSig Γ .tm := .op .tCNil .nil
def gCCons {Γ : Ctx TSig} (hd tl : Term TSig Γ .tm) : Term TSig Γ .tm :=
  .op .tCCons (.cons hd (.cons tl .nil))
def gAppHead {Γ : Ctx TSig} (h : Term TSig Γ .head) (v : Term TSig Γ .tm) : Term TSig Γ .tm :=
  .op .tAppHead (.cons h (.cons v .nil))
def gHSym {Γ : Ctx TSig} (id : ℕ) : Term TSig Γ .head := .op (.hSym id) .nil

def gMSame {Γ : Ctx TSig} : Term TSig Γ .mode := .op .mSame .nil
def gMRawStep {Γ : Ctx TSig} : Term TSig Γ .mode := .op .mRawStep .nil
def gMStep {Γ : Ctx TSig} : Term TSig Γ .mode := .op .mStep .nil

def gHNil {Γ : Ctx TSig} : Term TSig Γ .hyp := .op .hNil .nil
def gHCons {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp) :
    Term TSig Γ .hyp :=
  .op (.hCons j) (.cons a (.cons g .nil))

def gQCont0 {Γ : Ctx TSig} (body : Term TSig Γ .atom) : Term TSig Γ .cont0 :=
  .op .qCont0 (.cons body .nil)
def gQCont1 {Γ : Ctx TSig} (body : Term TSig (.tm :: Γ) .atom) : Term TSig Γ .cont1 :=
  .op .qCont1 (.cons body .nil)
def gQPred {Γ : Ctx TSig} (body : Term TSig (.tm :: .cont0 :: Γ) .atom) : Term TSig Γ .pred :=
  .op .qPred (.cons body .nil)

def gQuotedCont0 {Γ : Ctx TSig} (q : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op .aQuotedCont0 (.cons q .nil)
def gQuotedCont1 {Γ : Ctx TSig} (q : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  .op .aQuotedCont1 (.cons q .nil)
def gAct0 {Γ : Ctx TSig} (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op .aAct0 (.cons k .nil)
def gAct1 {Γ : Ctx TSig} (k : Term TSig Γ .cont1) (v : Term TSig Γ .tm) : Term TSig Γ .atom :=
  .op .aAct1 (.cons k (.cons v .nil))
def gDone {Γ : Ctx TSig} (t : Term TSig Γ .tm) : Term TSig Γ .atom :=
  .op .aDone (.cons t .nil)
def gOk {Γ : Ctx TSig} : Term TSig Γ .atom := .op .aOk .nil

-- Frame-lifted pattern constructors
abbrev fQCont0 {F : Frame TSig} {Γ : Ctx TSig}
    (body : Term (signature TSig F.arity) Γ .atom) : Term (signature TSig F.arity) Γ .cont0 :=
  top .qCont0 (.cons body .nil)
abbrev fQCont1 {F : Frame TSig} {Γ : Ctx TSig}
    (body : Term (signature TSig F.arity) (.tm :: Γ) .atom) : Term (signature TSig F.arity) Γ .cont1 :=
  top .qCont1 (.cons body .nil)
abbrev fQPred {F : Frame TSig} {Γ : Ctx TSig}
    (body : Term (signature TSig F.arity) (.tm :: .cont0 :: Γ) .atom) : Term (signature TSig F.arity) Γ .pred :=
  top .qPred (.cons body .nil)
abbrev fAct0 {F : Frame TSig} {Γ : Ctx TSig}
    (k : Term (signature TSig F.arity) Γ .cont0) : Term (signature TSig F.arity) Γ .atom :=
  top .aAct0 (.cons k .nil)
abbrev fAct1 {F : Frame TSig} {Γ : Ctx TSig}
    (k : Term (signature TSig F.arity) Γ .cont1) (v : Term (signature TSig F.arity) Γ .tm) :
    Term (signature TSig F.arity) Γ .atom :=
  top .aAct1 (.cons k (.cons v .nil))

/-- Unary natural numbers encoded in `.tm` via `gCNil` / `gCCons gCNil _` (available for every `HOSig`). -/
def natTm {Γ : Ctx TSig} : ℕ → Term TSig Γ .tm
  | 0 => gCNil
  | n + 1 => gCCons gCNil (natTm n)

theorem natTm_injective {Γ : Ctx TSig} :
    Function.Injective (natTm (Sg := Sg) (Judg := Judg) (Γ := Γ)) := by
  intro m n h
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ _ => cases h
  | succ m ih =>
      cases n with
      | zero => cases h
      | succ n =>
          have hArgs := eq_of_heq (Term.op.inj h).2
          have hTail := (Args.cons.inj (Args.cons.inj hArgs).2).1
          exact congrArg Nat.succ (ih hTail)

end TargetHelpers

/-! ### Pillar 1: True Higher-Order Reflection (`@`/`*`/`Known`) vs Dead-Data Embedding -/

namespace ReflectionSeparation

open RuleSyntax.Reflection.Acting
open GuardedBridge

section ReflectionTheorems

variable {Sg : HOSig} {Judg : Type}

local notation "TSig" => targetSig Sg Judg

/-- Empty-frame rule producing one ground atom `res`. -/
def groundEmitRule (res : Term TSig [] .atom) : Rule (Terms TSig) where
  locals := ground TSig
  body := ⟨[], [], [], [], [label (ground TSig) res]⟩
  collect := []

/-- Higher-order reflective reader on `targetSig`:
* Active `*` atoms (`gAct0 (gQCont0 body)` and `gAct1 (gQCont1 body) v`) are read as
  live `await` acting transforms firing `body` / `instCont1 body v`;
* Quoted atoms (`gQuotedCont0 _`, `gQuotedCont1 _`) and all passive data return `none`
  and remain completely inert. -/
def reflectReader : HigherOrder.Reader TSig .atom
  | .op .aAct0 (.cons (.op .qCont0 (.cons body .nil)) .nil) =>
      some (.await, groundEmitRule body)
  | .op .aAct1 (.cons (.op .qCont1 (.cons body .nil)) (.cons v .nil)) =>
      some (.await, groundEmitRule (instCont1 body v))
  | _ => none

/-- The reflective acting-transform language induced by `reflectReader`. -/
def reflectLang : Acting.Language (contextual TSig) :=
  HigherOrder.language (reflectReader (Sg := Sg) (Judg := Judg))

/-- Single universal 0-arg activation rule at context `Γ`: `(take (* (@0 $B))) (make $B)`. -/
def ruleAct0At (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .atom)]
  { locals := tFrameOf ar
    body := ⟨[observe (fAct0 (fQCont0 (tmv ⟨0, by simp [ar]⟩)))],
      [], [], [], [observe (tmv ⟨0, by simp [ar]⟩)]⟩
    collect := [] }

/-- Single universal 1-arg HO activation rule at context `Γ`:
`(take (* (@apply (@1 (x. $B[x])) $v))) (make $B[$v])`. -/
def ruleAct1At (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(.tm :: Γ, .atom), (Γ, .tm)]
  { locals := tFrameOf ar
    body := ⟨[observe (fAct1 (fQCont1 (tmv ⟨0, by simp [ar]⟩)) (tmv ⟨1, by simp [ar]⟩))],
      [], [], [], [observe (tAppCont1 ⟨0, by simp [ar]⟩ rfl (tmv ⟨1, by simp [ar]⟩))]⟩
    collect := [] }

/-- Single-rule closed 1-arg HO activation program `{ruleAct1At []}`. -/
def hoActivationProgram : RuleSyntax.Program (Terms TSig) :=
  Program.ofList [ruleAct0At [], ruleAct1At []]

theorem ruleAct0At_wf (Γ : Ctx TSig) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom (ruleAct0At (Sg := Sg) (Judg := Judg) Γ) := by
  refine ⟨rfl, by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct0At], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    dsimp only [ruleAct0At] at hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γ, fAct0 (fQCont0 (tmv (arities := [(Γ, .atom)]) ⟨0, by simp⟩)), rfl,
      .op (F := tFrameOf [(Γ, .atom)]) TargetOp.aAct0
        (.cons (.op (F := tFrameOf [(Γ, .atom)]) TargetOp.qCont0
          (.cons (.gen (F := tFrameOf [(Γ, .atom)]) ⟨0, by simp⟩) .nil)) .nil)⟩
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro obs hMem
    dsimp only [ruleAct0At] at hMem
    obtain rfl := List.mem_singleton.mp hMem
    refine ⟨Γ, _, rfl, fun v _ => .inl ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩⟩
    match v with
    | ⟨0, _⟩ => exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
  · intro v hNot
    exfalso
    apply hNot
    refine .inl ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩
    match v with
    | ⟨0, _⟩ => exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))

theorem ruleAct1At_wf (Γ : Ctx TSig) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom (ruleAct1At (Sg := Sg) (Judg := Judg) Γ) := by
  refine ⟨rfl, by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    dsimp only [ruleAct1At] at hMem
    obtain rfl := List.mem_singleton.mp hMem
    let ar : List (MetaArity TSig) := [(.tm :: Γ, .atom), (Γ, .tm)]
    exact ⟨Γ, fAct1 (fQCont1 (tmv (arities := ar) ⟨0, by simp [ar]⟩))
        (tmv (arities := ar) ⟨1, by simp [ar]⟩), rfl,
      .op (F := tFrameOf ar) TargetOp.aAct1
        (.cons (.op (F := tFrameOf ar) TargetOp.qCont1
          (.cons (.gen (F := tFrameOf ar) ⟨0, by simp [ar]⟩) .nil))
        (.cons (.gen (F := tFrameOf ar) ⟨1, by simp [ar]⟩) .nil))⟩
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro obs hMem
    dsimp only [ruleAct1At] at hMem
    obtain rfl := List.mem_singleton.mp hMem
    refine ⟨Γ, _, rfl, fun v _ => .inl ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩⟩
    match v with
    | ⟨0, _⟩ => exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
    | ⟨1, _⟩ => exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
  · intro v hNot
    exfalso
    apply hNot
    refine .inl ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩
    match v with
    | ⟨0, _⟩ => exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
    | ⟨1, _⟩ => exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))

theorem hoActivationProgram_wf :
    ∀ r ∈ hoActivationProgram (Sg := Sg) (Judg := Judg),
      GuardedWellFormedRule (S := TSig) TargetSrt.atom r := by
  intro r hr
  simp only [hoActivationProgram, Program.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ruleAct0At_wf []
  · exact ruleAct1At_wf []

/-- **Theorem 1a (Quoted rule inertness)**: a quoted rule/thunk `@0(r)` sitting in any
solvable `RuleSyntax.State` is NEVER `Known` as any acting transform in `reflectLang`,
and produces ZERO `Acting.Step` and ZERO `RuleSyntax.Transition` steps under
`hoActivationProgram`. -/
theorem quoted_rule_inert (q : Term TSig [] .cont0) :
    (∀ {O : Type} {s : RuleSyntax.State (Terms TSig) O} {o : O},
      s.label o = HigherOrder.atom (gQuotedCont0 q) s.frame →
      (contextual TSig).Solvable s.knowledge →
      ∀ t ∈ reflectLang.reads, ¬ t.Known s o) ∧
    (∀ w', ¬ Acting.Step (declarations TSig) (∅ : RuleSyntax.Program (Terms TSig))
      reflectLang.reads (initScopedState ⟨[], gOk⟩ [⟨[], gQuotedCont0 q⟩]) w') ∧
    (∀ w', ¬ RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
      hoActivationProgram (initScopedState ⟨[], gOk⟩ [⟨[], gQuotedCont0 q⟩]) w') := by
  refine ⟨?_, ?_, ?_⟩
  · intro O s o hLit hSolv t ht
    exact HigherOrder.inert (read := reflectReader) (tree := gQuotedCont0 q) rfl hLit hSolv t ht
  · intro w' hStep
    rcases hStep with ⟨f, _, _⟩ | ⟨t, ht, d, hKnown, hAd, _⟩
    · exact Program.notMem_empty f.member
    · have hPres : d.own ∈ (initScopedState (⟨[], gOk⟩ : ScopedAtom TSig .atom)
          [⟨[], gQuotedCont0 q⟩]).present := d.present hAd
      simp only [initScopedState, List.length_singleton, Finset.mem_range] at hPres
      have hZero : d.own = 0 := by omega
      rw [hZero] at hKnown
      have hLit : (initScopedState (⟨[], gOk⟩ : ScopedAtom TSig .atom)
          [⟨[], gQuotedCont0 q⟩]).label 0 =
          HigherOrder.atom (gQuotedCont0 q) (ground TSig) := rfl
      have hSolv : (contextual TSig).Solvable
          (initScopedState (⟨[], gOk⟩ : ScopedAtom TSig .atom) [⟨[], gQuotedCont0 q⟩]).knowledge :=
        ⟨ground TSig, (fun e : Empty => nomatch e), fun _ h => nomatch h⟩
      exact HigherOrder.inert (read := reflectReader) (tree := gQuotedCont0 q) rfl hLit hSolv t ht hKnown
  · intro w' hTr
    obtain ⟨M', hStep, _⟩ := guarded_bisim_backward hoActivationProgram_wf
      (carriesBag_initScopedState ⟨[], gOk⟩ [⟨[], gQuotedCont0 q⟩]) hTr
    obtain ⟨r, hr, taken, read, made, ⟨hG, hTakeEq, _, _, _, _⟩, hLe, _⟩ := hStep
    simp only [hoActivationProgram, Program.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · cases taken with
      | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct0At] at hTakeEq
      | cons a rest =>
          cases rest with
          | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct0At] at hTakeEq
          | nil =>
              have haMem : a ∈ Multiset.ofList ([⟨[], gQuotedCont0 q⟩] : List (ScopedAtom TSig .atom)) :=
                Multiset.mem_of_le hLe (by simp)
              simp only [Multiset.mem_coe, List.mem_singleton] at haMem
              subst haMem
              have hEq := (List.cons.inj hTakeEq).1
              have hOp : instantiate hG (fAct0 (fQCont0 (tmv (arities := [([], .atom)]) ⟨0, by simp⟩))) =
                  Rigid.includeTerm (ground TSig).arity (gQuotedCont0 q) :=
                observe_injective hEq
              cases hOp
    · cases taken with
      | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At] at hTakeEq
      | cons a rest =>
          cases rest with
          | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At] at hTakeEq
          | nil =>
              have haMem : a ∈ Multiset.ofList ([⟨[], gQuotedCont0 q⟩] : List (ScopedAtom TSig .atom)) :=
                Multiset.mem_of_le hLe (by simp)
              simp only [Multiset.mem_coe, List.mem_singleton] at haMem
              subst haMem
              have hEq := (List.cons.inj hTakeEq).1
              have hOp : instantiate hG (fAct1 (fQCont1 (tmv (arities := [([.tm], .atom), ([], .tm)]) ⟨0, by simp⟩))
                  (tmv (arities := [([.tm], .atom), ([], .tm)]) ⟨1, by simp⟩)) =
                  Rigid.includeTerm (ground TSig).arity (gQuotedCont0 q) :=
                observe_injective hEq
              cases hOp

/-- **Theorem 1a' (Quoted continuation inertness)**: a quoted 1-arg HO continuation
`@1(x. body)` sitting in the space cannot fire any `Acting.Step` or `RuleSyntax.Transition`. -/
theorem quoted_continuation_inert (k : Term TSig [] .cont1) :
    (∀ {O : Type} {s : RuleSyntax.State (Terms TSig) O} {o : O},
      s.label o = HigherOrder.atom (gQuotedCont1 k) s.frame →
      (contextual TSig).Solvable s.knowledge →
      ∀ t ∈ reflectLang.reads, ¬ t.Known s o) ∧
    (∀ w', ¬ Acting.Step (declarations TSig) (∅ : RuleSyntax.Program (Terms TSig))
      reflectLang.reads (initScopedState ⟨[], gOk⟩ [⟨[], gQuotedCont1 k⟩]) w') ∧
    (∀ w', ¬ RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
      hoActivationProgram (initScopedState ⟨[], gOk⟩ [⟨[], gQuotedCont1 k⟩]) w') := by
  refine ⟨?_, ?_, ?_⟩
  · intro O s o hLit hSolv t ht
    exact HigherOrder.inert (read := reflectReader) (tree := gQuotedCont1 k) rfl hLit hSolv t ht
  · intro w' hStep
    rcases hStep with ⟨f, _, _⟩ | ⟨t, ht, d, hKnown, hAd, _⟩
    · exact Program.notMem_empty f.member
    · have hPres : d.own ∈ (initScopedState (⟨[], gOk⟩ : ScopedAtom TSig .atom)
          [⟨[], gQuotedCont1 k⟩]).present := d.present hAd
      simp only [initScopedState, List.length_singleton, Finset.mem_range] at hPres
      have hZero : d.own = 0 := by omega
      rw [hZero] at hKnown
      have hLit : (initScopedState (⟨[], gOk⟩ : ScopedAtom TSig .atom)
          [⟨[], gQuotedCont1 k⟩]).label 0 =
          HigherOrder.atom (gQuotedCont1 k) (ground TSig) := rfl
      have hSolv : (contextual TSig).Solvable
          (initScopedState (⟨[], gOk⟩ : ScopedAtom TSig .atom) [⟨[], gQuotedCont1 k⟩]).knowledge :=
        ⟨ground TSig, (fun e : Empty => nomatch e), fun _ h => nomatch h⟩
      exact HigherOrder.inert (read := reflectReader) (tree := gQuotedCont1 k) rfl hLit hSolv t ht hKnown
  · intro w' hTr
    obtain ⟨M', hStep, _⟩ := guarded_bisim_backward hoActivationProgram_wf
      (carriesBag_initScopedState ⟨[], gOk⟩ [⟨[], gQuotedCont1 k⟩]) hTr
    obtain ⟨r, hr, taken, read, made, ⟨hG, hTakeEq, _, _, _, _⟩, hLe, _⟩ := hStep
    simp only [hoActivationProgram, Program.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · cases taken with
      | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct0At] at hTakeEq
      | cons a rest =>
          cases rest with
          | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct0At] at hTakeEq
          | nil =>
              have haMem : a ∈ Multiset.ofList ([⟨[], gQuotedCont1 k⟩] : List (ScopedAtom TSig .atom)) :=
                Multiset.mem_of_le hLe (by simp)
              simp only [Multiset.mem_coe, List.mem_singleton] at haMem
              subst haMem
              have hEq := (List.cons.inj hTakeEq).1
              have hOp : instantiate hG (fAct0 (fQCont0 (tmv (arities := [([], .atom)]) ⟨0, by simp⟩))) =
                  Rigid.includeTerm (ground TSig).arity (gQuotedCont1 k) :=
                observe_injective hEq
              cases hOp
    · cases taken with
      | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At] at hTakeEq
      | cons a rest =>
          cases rest with
          | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At] at hTakeEq
          | nil =>
              have haMem : a ∈ Multiset.ofList ([⟨[], gQuotedCont1 k⟩] : List (ScopedAtom TSig .atom)) :=
                Multiset.mem_of_le hLe (by simp)
              simp only [Multiset.mem_coe, List.mem_singleton] at haMem
              subst haMem
              have hEq := (List.cons.inj hTakeEq).1
              have hOp : instantiate hG (fAct1 (fQCont1 (tmv (arities := [([.tm], .atom), ([], .tm)]) ⟨0, by simp⟩))
                  (tmv (arities := [([.tm], .atom), ([], .tm)]) ⟨1, by simp⟩)) =
                  Rigid.includeTerm (ground TSig).arity (gQuotedCont1 k) :=
                observe_injective hEq
              cases hOp

/-- **Theorem 1b (Genuine HO activation via `RuleSyntax.Transition` and `Acting.Step`)**:
activating `* (@apply (@1 (x. body)) v)` fires in ONE step under BOTH the single-rule
program `{ruleAct1At []}` AND `Acting.Step reflectLang` (with genuine `Transform.Known`
entailment), producing the exact capture-avoiding instantiation `instCont1 body v`. -/
theorem activation_fires_continuation
    (body : Term TSig [.tm] .atom) (v : Term TSig [] .tm) :
    (∃ w', RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
      {ruleAct1At []} (initScopedState ⟨[], gOk⟩ [⟨[], gAct1 (gQCont1 body) v⟩]) w' ∧
      ScopedCarriesBag w' (Multiset.ofList [⟨[], instCont1 body v⟩])) ∧
    (∀ w', RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
      {ruleAct1At []} (initScopedState ⟨[], gOk⟩ [⟨[], gAct1 (gQCont1 body) v⟩]) w' →
      ScopedCarriesBag w' (Multiset.ofList [⟨[], instCont1 body v⟩])) ∧
    (∃ w', Acting.Step (declarations TSig) (∅ : RuleSyntax.Program (Terms TSig))
      reflectLang.reads (initScopedState ⟨[], gOk⟩ [⟨[], gAct1 (gQCont1 body) v⟩]) w' ∧
      ScopedCarriesBag w' (Multiset.ofList [⟨[], instCont1 body v⟩])) := by
  have hWF1 : ∀ r ∈ ({ruleAct1At (Sg := Sg) (Judg := Judg) []} : RuleSyntax.Program (Terms TSig)),
      GuardedWellFormedRule (S := TSig) TargetSrt.atom r := by
    intro r hr
    rw [Program.mem_singleton] at hr
    subst hr
    exact ruleAct1At_wf []
  have hInitCarry := carriesBag_initScopedState (⟨[], gOk⟩ : ScopedAtom TSig .atom)
    [⟨[], gAct1 (gQCont1 body) v⟩]
  refine ⟨?_, ?_, ?_⟩
  · -- Forward step under `{ruleAct1At []}`
    let gFun : (i : (tFrameOf [([.tm], .atom), ([], .tm)]).Names) →
        Term TSig ((tFrameOf [([.tm], .atom), ([], .tm)]).arity i).1
                  ((tFrameOf [([.tm], .atom), ([], .tm)]).arity i).2
      | ⟨0, _⟩ => body
      | ⟨1, _⟩ => v
    have hMStep : GuardedMultisetStep (S := TSig) TargetSrt.atom
        ({ruleAct1At []} : RuleSyntax.Program (Terms TSig))
        (Multiset.ofList [⟨[], gAct1 (gQCont1 body) v⟩])
        (Multiset.ofList [⟨[], instCont1 body v⟩]) := by
      refine ⟨ruleAct1At [], Program.mem_singleton.mpr rfl,
        [⟨[], gAct1 (gQCont1 body) v⟩], [], [⟨[], instCont1 body v⟩], ?_, by simp, by simp⟩
      refine ⟨mkTAssign gFun, ?_, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
      · simp only [ruleAct1At, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        show observe (top TargetOp.aAct1 (.cons (top TargetOp.qCont1 (.cons (instantiate (mkTAssign gFun) (tmv ⟨0, by simp⟩)) .nil))
          (.cons (instantiate (mkTAssign gFun) (tmv ⟨1, by simp⟩)) .nil))) =
          observe (Rigid.includeTerm (ground TSig).arity (gAct1 (gQCont1 body) v))
        apply congrArg observe
        rw [instantiate_generator, instantiate_generator]
        rfl
      · simp only [ruleAct1At, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        show observe (instantiate (mkTAssign gFun) (tAppCont1 ⟨0, by simp⟩ rfl (tmv ⟨1, by simp⟩))) =
          observe (Rigid.includeTerm (ground TSig).arity (instCont1 body v))
        apply congrArg observe
        exact instantiate_tAppCont1 v (instantiate_generator (mkTAssign gFun) ⟨1, by simp⟩)
    exact guarded_bisim_forward hWF1 hInitCarry hMStep
  · -- Uniqueness of post-state bag for any `{ruleAct1At []}` transition
    intro w' hTr
    obtain ⟨M', hStep, hCarry'⟩ := guarded_bisim_backward hWF1 hInitCarry hTr
    obtain ⟨r, hr, taken, read, made, ⟨hG, hTakeEq, hReadEq, _, _, hProdEq⟩, hLe, rfl⟩ := hStep
    rw [Program.mem_singleton] at hr
    subst hr
    cases read with
    | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At] at hReadEq
    | nil =>
        cases taken with
        | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At] at hTakeEq
        | cons a rest =>
            cases rest with
            | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At] at hTakeEq
            | nil =>
                have haMem : a ∈ Multiset.ofList ([⟨[], gAct1 (gQCont1 body) v⟩] : List (ScopedAtom TSig .atom)) :=
                  Multiset.mem_of_le hLe (by simp)
                simp only [Multiset.mem_coe, List.mem_singleton] at haMem
                subst haMem
                have hT1 := observe_injective (List.cons.inj hTakeEq).1
                have hArgs := Args.cons.inj (eq_of_heq (Term.op.inj hT1).2)
                have hQ := Args.cons.inj (eq_of_heq (Term.op.inj hArgs.1).2)
                have h0 : hG ⟨0, by simp⟩ = Rigid.includeTerm (ground TSig).arity body :=
                  (instantiate_generator hG ⟨0, by simp⟩).symm.trans hQ.1
                have h1 : hG ⟨1, by simp⟩ = Rigid.includeTerm (ground TSig).arity v :=
                  (instantiate_generator hG ⟨1, by simp⟩).symm.trans (Args.cons.inj hArgs.2).1
                cases made with
                | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At] at hProdEq
                | cons m mrest =>
                    cases mrest with
                    | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At] at hProdEq
                    | nil =>
                        let gFun : (i : (tFrameOf [([.tm], .atom), ([], .tm)]).Names) →
                            Term TSig ((tFrameOf [([.tm], .atom), ([], .tm)]).arity i).1
                                      ((tFrameOf [([.tm], .atom), ([], .tm)]).arity i).2
                          | ⟨0, _⟩ => body
                          | ⟨1, _⟩ => v
                        have hGeq : hG = mkTAssign gFun := by
                          funext i
                          match i with
                          | ⟨0, _⟩ => exact h0
                          | ⟨1, _⟩ => exact h1
                        have hP1 := (List.cons.inj hProdEq).1
                        rw [hGeq] at hP1
                        have hInst : instantiateObservation (mkTAssign gFun)
                            (observe (tAppCont1 (Γ := []) ⟨0, by simp⟩ rfl (tmv ⟨1, by simp⟩))) =
                            scopedLabel (ground TSig) ⟨[], instCont1 body v⟩ := by
                          show observe (instantiate (mkTAssign gFun) (tAppCont1 ⟨0, by simp⟩ rfl (tmv ⟨1, by simp⟩))) =
                            observe (Rigid.includeTerm (ground TSig).arity (instCont1 body v))
                          apply congrArg observe
                          exact instantiate_tAppCont1 v (instantiate_generator (mkTAssign gFun) ⟨1, by simp⟩)
                        have hmEq : m = ⟨[], instCont1 body v⟩ :=
                          scopedLabel_injective (ground TSig) (hP1.symm.trans hInst)
                        subst hmEq
                        simpa using hCarry'
  · -- Genuine `Acting.Step` firing via `Transform.Known` in `reflectLang`
    let tr : Transform (contextual TSig) :=
      HigherOrder.description (gAct1 (gQCont1 body) v) .await (groundEmitRule (instCont1 body v))
    have hInReads : tr ∈ reflectLang.reads :=
      ⟨gAct1 (gQCont1 body) v, .await, groundEmitRule (instCont1 body v), rfl, rfl⟩
    let s0 := initScopedState (⟨[], gOk⟩ : ScopedAtom TSig .atom) [⟨[], gAct1 (gQCont1 body) v⟩]
    let d : tr.Choice Nat (declarations TSig) s0.frame :=
      HigherOrder.choose tr s0 0 ⟨[], [], [1]⟩ []
    have hKnown : tr.Known s0 0 := tr.literal rfl
    have hAd : d.firing.Admits (contextual TSig) s0 := by
      have hCommit : d.firing.selection = ⟨[0], [], [1]⟩ := rfl
      refine ⟨⟨HigherOrder.fresh tr s0 0 ⟨[], [], [1]⟩ [], List.nodup_singleton _,
        List.nodup_singleton _, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, fun _ hq => nomatch hq⟩
        · intro o ho
          rw [hCommit] at ho
          simp only [Selection.commit, List.mem_toFinset, List.mem_singleton] at ho
          subst ho
          simp [s0, initScopedState]
        · intro o ho
          rw [hCommit] at ho
          simp [Selection.commit] at ho
        · rw [hCommit, Finset.disjoint_left]
          intro o _ ho2
          simp [Selection.commit] at ho2
        · rw [hCommit, Finset.disjoint_left]
          intro o ho1 ho2
          simp only [Selection.commit, List.mem_toFinset, List.mem_singleton] at ho1
          subst ho1
          simp [s0, initScopedState] at ho2
      · let z : Assignment (ground TSig).arity (ground TSig).arity := fun e => nomatch e
        refine ⟨ground TSig, copair TSig z z, ?_⟩
        intro e he
        have hInfo : d.firing.information (contextual TSig) s0 =
            [(instantiateObservation (canonicalOpening TSig (ground TSig) (ground TSig))
                (label (ground TSig) (gAct1 (gQCont1 body) v)),
              instantiateObservation (Contextual.weakenNames TSig (ground TSig) (ground TSig))
                (label (ground TSig) (gAct1 (gQCont1 body) v)))] := rfl
        rw [hInfo] at he
        obtain rfl := List.mem_singleton.mp he
        have h1 := Contextual.copair_opening TSig z z (label (ground TSig) (gAct1 (gQCont1 body) v))
        have h2 := Contextual.copair_weaken TSig z z (label (ground TSig) (gAct1 (gQCont1 body) v))
        exact h1.trans h2.symm
      · intro _ _ _
        refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    have hPresEq : (d.firing.result (contextual TSig) s0).present = {1} := by
      ext x
      have hCommit : d.firing.selection = ⟨[0], [], [1]⟩ := rfl
      change x ∈ fire (Finset.range 1) (d.firing.selection.commit (T := Unit)) ↔ x ∈ ({1} : Finset Nat)
      rw [hCommit, mem_fire]
      simp only [Selection.commit, Finset.mem_range, List.mem_toFinset, List.mem_singleton,
        Finset.mem_singleton]
      omega
    refine ⟨d.firing.result (contextual TSig) s0, .inr ⟨tr, hInReads, d, hKnown, hAd, rfl⟩,
      hAd.2.2.1, fun _ => ⟨[], instCont1 body v⟩, ?_, ?_⟩
    · intro o ho b σ _
      rw [hPresEq, Finset.mem_singleton] at ho
      subst ho
      have hPair : (1, instantiateObservation (canonicalOpening TSig (ground TSig) (ground TSig))
          (label (ground TSig) (instCont1 body v))) ∈
          d.firing.selection.made.zip (d.firing.opened (contextual TSig)).produce :=
        List.mem_cons_self
      rw [d.firing.result_label_made hAd.1 hPair]
      change instantiateObservation σ (instantiateObservation (canonicalOpening TSig (ground TSig) (ground TSig))
        (label (ground TSig) (instCont1 body v))) = label b (instCont1 body v)
      erw [label_at, label_at]
    · rw [hPresEq]
      rfl

/-- **Theorem 1b' (Capture-avoiding native HO binder activation)**: activating the
continuation `x. done (λy. bin(x, y))` at `v` lifts `v` past binder `y` without
capturing `y = .var .zero`. -/
theorem activation_capture_avoiding (l : Sg.Binder) (b : Sg.Binary) (v : Term TSig [] .tm) :
    let body : Term TSig [.tm] .atom :=
      gDone (gBinder l (gBinary b (.var (.succ .zero)) (.var .zero)))
    ∃ w', RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
      {ruleAct1At []} (initScopedState ⟨[], gOk⟩ [⟨[], gAct1 (gQCont1 body) v⟩]) w' ∧
      ScopedCarriesBag w' (Multiset.ofList
        [⟨[], gDone (gBinder l (gBinary b (weaken v) (.var .zero)))⟩]) := by
  intro body
  have hInst : instCont1 body v =
      gDone (gBinder l (gBinary b (weaken v) (.var .zero))) := rfl
  rw [← hInst]
  exact (activation_fires_continuation body v).1

/-- **Quotation cancellation bridge**: directly inherits both native cancellation laws
`@(* n) = n` and `*(@ p) = p` inside arbitrary one-hole contexts from `Reflection.Quotation`. -/
theorem quotation_cancellation_connect (kind : Mettapedia.OSLF.MeTTaIL.Syntax.CollType)
    (unit : Option String) (c : Mettapedia.OSLF.MeTTaIL.DerivedContexts.OneHoleContext)
    (p : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) :
    (Quotation.laws kind unit).canonical (c.fill (Quotation.quoted (Quotation.dropped p))) =
      (Quotation.laws kind unit).canonical (c.fill p) ∧
    (Quotation.laws kind unit).canonical (c.fill (Quotation.dropped (Quotation.quoted p))) =
      (Quotation.laws kind unit).canonical (c.fill p) :=
  ⟨Quotation.quote_drop kind unit c p, Quotation.drop_quote kind unit c p⟩

/-- A passive finite dead-data relational dispatch table: a finite set of ground rule tags
interpreted by one fixed meta-dispatch function `dispatch : Tag → Val → Out`. -/
structure DeadDataTable (Tag Val Out : Type) [Fintype Tag] where
  dispatch : Tag → Val → Out

/-- **No finite dead-data table captures native HO activation**: any finite tag-dispatch
table can realize only finitely many distinct outputs on a fixed input `v₀`, whereas a
SINGLE 1-rule native HO `RuleSyntax.Program` (`{ruleAct1At []}`) realizes infinitely many
pairwise-distinct continuation behaviors on `v₀`. -/
theorem no_finite_dead_data_table_captures_ho_activation
    {Tag : Type} [Fintype Tag]
    (tbl : DeadDataTable Tag (Term TSig [] .tm) (ScopedAtom TSig .atom))
    (v₀ : Term TSig [] .tm) :
    let bodyOf : ℕ → Term TSig [.tm] .atom := fun n => gDone (natTm n)
    (∀ n, ∃ w', RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
      {ruleAct1At []} (initScopedState ⟨[], gOk⟩ [⟨[], gAct1 (gQCont1 (bodyOf n)) v₀⟩]) w' ∧
      ScopedCarriesBag w' (Multiset.ofList [⟨[], gDone (natTm n)⟩])) ∧
    (¬ ∃ encode : ℕ → Tag, ∀ n, tbl.dispatch (encode n) v₀ = ⟨[], gDone (natTm n)⟩) := by
  intro bodyOf
  refine ⟨fun n => ?_, ?_⟩
  · have hEq : instCont1 (bodyOf n) v₀ = gDone (natTm n) := by
      have hNatBind : ∀ (k : ℕ), OSLF.Binding.bind (extend v₀) (natTm (Sg := Sg) (Judg := Judg) (Γ := [.tm]) k) =
          natTm k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
            change gCCons gCNil (OSLF.Binding.bind (extend v₀) (natTm k)) = gCCons gCNil (natTm k)
            rw [ih]
      change gDone (OSLF.Binding.bind (extend v₀) (natTm n)) = gDone (natTm n)
      rw [hNatBind]
    rw [← hEq]
    exact (activation_fires_continuation (bodyOf n) v₀).1
  · rintro ⟨encode, hEnc⟩
    obtain ⟨m, n, hNe, hTagEq⟩ := Finite.exists_ne_map_eq_of_infinite encode
    have hOutEq : (⟨[], gDone (natTm m)⟩ : ScopedAtom TSig .atom) = ⟨[], gDone (natTm n)⟩ := by
      rw [← hEnc m, ← hEnc n, hTagEq]
    have hDoneEq : gDone (natTm (Sg := Sg) (Judg := Judg) (Γ := []) m) = gDone (natTm n) :=
      eq_of_heq (Sigma.mk.inj hOutEq).2
    have hTmEq : natTm (Sg := Sg) (Judg := Judg) (Γ := []) m = natTm n :=
      (Args.cons.inj (eq_of_heq (Term.op.inj hDoneEq).2)).1
    exact hNe (natTm_injective hTmEq)

/-- **Theorem 1c (Reflection Separation Theorem)**: inside the single uniform term algebra
`targetSig`, quotation (`@`) and activation (`*`) are separated internally by `RuleSyntax.Transition`
itself (zero transitions while quoted vs exact unique HO instantiation when activated, across
infinitely many distinct continuation bodies from ONE fixed rule), strictly separating native
HO reflection from any finite dead-data tag-dispatch embedding. -/
theorem abstract_embedding_vs_reflection_separation (v₀ : Term TSig [] .tm) :
    let bodyOf : ℕ → Term TSig [.tm] .atom := fun n => gDone (natTm n)
    -- 1. Every quoted continuation is completely inert inside `RuleSyntax.Transition` and `Acting.Step`.
    (∀ n w', ¬ RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
      hoActivationProgram (initScopedState ⟨[], gOk⟩ [⟨[], gQuotedCont1 (gQCont1 (bodyOf n))⟩]) w') ∧
    -- 2. Activating the exact same continuation fires uniquely to `gDone (natTm n)` under ONE rule.
    (∀ n, (∃ w', RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
        {ruleAct1At []} (initScopedState ⟨[], gOk⟩ [⟨[], gAct1 (gQCont1 (bodyOf n)) v₀⟩]) w' ∧
        ScopedCarriesBag w' (Multiset.ofList [⟨[], gDone (natTm n)⟩])) ∧
      (∀ w', RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
        {ruleAct1At []} (initScopedState ⟨[], gOk⟩ [⟨[], gAct1 (gQCont1 (bodyOf n)) v₀⟩]) w' →
        ScopedCarriesBag w' (Multiset.ofList [⟨[], gDone (natTm n)⟩]))) ∧
    -- 3. No finite dead-data tag-dispatch table can realize all activation behaviors on `v₀`.
    (∀ (Tag : Type) [Fintype Tag] (tbl : DeadDataTable Tag (Term TSig [] .tm) (ScopedAtom TSig .atom)),
      ¬ ∃ encode : ℕ → Tag, ∀ n, tbl.dispatch (encode n) v₀ = ⟨[], gDone (natTm n)⟩) := by
  intro bodyOf
  have hNatInst : ∀ n, instCont1 (bodyOf n) v₀ = gDone (natTm n) := by
    intro n
    have hNatBind : ∀ k, OSLF.Binding.bind (extend v₀) (natTm (Sg := Sg) (Judg := Judg) (Γ := [.tm]) k) =
        natTm k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          change gCCons gCNil (OSLF.Binding.bind (extend v₀) (natTm k)) = gCCons gCNil (natTm k)
          rw [ih]
    change gDone (OSLF.Binding.bind (extend v₀) (natTm n)) = gDone (natTm n)
    rw [hNatBind]
  refine ⟨fun n => (quoted_continuation_inert (gQCont1 (bodyOf n))).2.2,
    fun n => ?_, fun Tag _ tbl => (no_finite_dead_data_table_captures_ho_activation tbl v₀).2⟩
  have hAct := activation_fires_continuation (bodyOf n) v₀
  rw [hNatInst n] at hAct
  exact ⟨hAct.1, hAct.2.1⟩

end ReflectionTheorems

end ReflectionSeparation

/-! ## Section 3: Higher-Order Conditional Ind(GSLT), `hypLive` Cone, and Stratified Negation -/

namespace HOGSLT

open GuardedBridge

section SyntaxAndSemantics

variable {Sg : HOSig} {Judg : Type}

local notation "TSig" => targetSig Sg Judg

/-- Prefix variable lookup: index `i : Fin δ` inside `List.replicate δ .tm ++ Γ`. -/
def finToVarPrefix : {δ : ℕ} → {Γ : Ctx TSig} → Fin δ →
    Var (List.replicate δ TargetSrt.tm ++ Γ) TargetSrt.tm
  | _ + 1, _, ⟨0, _⟩ => .zero
  | _ + 1, _, ⟨k + 1, h⟩ => .succ (finToVarPrefix ⟨k, Nat.lt_of_succ_lt_succ h⟩)

/-- Weakening a variable in `Γ` past `δ` extra `.tm` binders. -/
def weakenVarBy : (δ : ℕ) → {Γ : Ctx TSig} → {s : TargetSrt} →
    Var Γ s → Var (List.replicate δ TargetSrt.tm ++ Γ) s
  | 0, _, _, v => v
  | δ + 1, _, _, v => .succ (weakenVarBy δ v)

theorem weakenVarBy_injective (δ : ℕ) {Γ : Ctx TSig} (s : TargetSrt) :
    Function.Injective (weakenVarBy (Sg := Sg) (Judg := Judg) δ (Γ := Γ) (s := s)) := by
  induction δ with
  | zero => intro _ _ h; exact h
  | succ δ ih => intro _ _ h; exact ih (Var.succ.inj h)

/-- Rename any term in `Γ` into `List.replicate δ .tm ++ Γ`. -/
def weakenTermBy (δ : ℕ) {Γ : Ctx TSig} {s : TargetSrt} (t : Term TSig Γ s) :
    Term TSig (List.replicate δ TargetSrt.tm ++ Γ) s :=
  rename (fun _ v => weakenVarBy δ v) t

/-- Higher-order schematic object patterns with local metavariable arities `arities : List ℕ`
(0 = first-order metavariable `$x`, 1 = 1-binder HO metavariable `$B[y]`) at local binder depth `δ`. -/
inductive HOPat (Sg : HOSig) (arities : List ℕ) : ℕ → Type where
  | bvar {δ} (i : Fin δ) : HOPat Sg arities δ
  | meta0 {δ} (m : Fin arities.length) (h0 : arities[m] = 0) : HOPat Sg arities δ
  | meta1 {δ} (m : Fin arities.length) (h1 : arities[m] = 1) (arg : HOPat Sg arities δ) :
      HOPat Sg arities δ
  | const {δ} (c : Sg.Const) : HOPat Sg arities δ
  | unary {δ} (u : Sg.Unary) (a : HOPat Sg arities δ) : HOPat Sg arities δ
  | binary {δ} (b : Sg.Binary) (a c : HOPat Sg arities δ) : HOPat Sg arities δ
  | binder {δ} (l : Sg.Binder) (body : HOPat Sg arities (δ + 1)) : HOPat Sg arities δ
  | bindBin {δ} (bb : Sg.BindBin) (e : HOPat Sg arities δ) (body : HOPat Sg arities (δ + 1)) :
      HOPat Sg arities δ
  | cNil {δ} : HOPat Sg arities δ
  | cCons {δ} (hd tl : HOPat Sg arities δ) : HOPat Sg arities δ

/-- Matchable patterns: any combination of variables, constructors, `meta0` (at ANY binder
depth `δ`, invertible via capture-avoiding `renGen`), and `meta1` applied directly to `bvar 0`
at depth `δ = 1`. -/
inductive PatMatchable {arities : List ℕ} : {δ : ℕ} → HOPat Sg arities δ → Prop where
  | bvar {δ : ℕ} (i : Fin δ) : PatMatchable (.bvar i)
  | meta0 {δ : ℕ} (m : Fin arities.length) (h0 : arities[m] = 0) : PatMatchable (.meta0 m h0)
  | meta1 {m : Fin arities.length} (h1 : arities[m] = 1) :
      PatMatchable (δ := 1) (.meta1 m h1 (.bvar ⟨0, by simp⟩))
  | const {δ : ℕ} (c : Sg.Const) : PatMatchable (δ := δ) (.const c)
  | unary {δ : ℕ} (u : Sg.Unary) {a : HOPat Sg arities δ} :
      PatMatchable a → PatMatchable (δ := δ) (.unary u a)
  | binary {δ : ℕ} (b : Sg.Binary) {a c : HOPat Sg arities δ} :
      PatMatchable a → PatMatchable c → PatMatchable (δ := δ) (.binary b a c)
  | binder {δ : ℕ} (l : Sg.Binder) {body : HOPat Sg arities (δ + 1)} :
      PatMatchable body → PatMatchable (δ := δ) (.binder l body)
  | bindBin {δ : ℕ} (bb : Sg.BindBin) {e : HOPat Sg arities δ} {body : HOPat Sg arities (δ + 1)} :
      PatMatchable e → PatMatchable body → PatMatchable (δ := δ) (.bindBin bb e body)
  | cNil {δ : ℕ} : PatMatchable (δ := δ) .cNil
  | cCons {δ : ℕ} {hd tl : HOPat Sg arities δ} :
      PatMatchable hd → PatMatchable tl → PatMatchable (δ := δ) (.cCons hd tl)

/-- Whether metavariable `m` occurs in pattern `p`. -/
def PatMentions {arities : List ℕ} (m : Fin arities.length) : {δ : ℕ} → HOPat Sg arities δ → Prop
  | _, .bvar _ => False
  | _, .meta0 w _ => m = w
  | _, .meta1 w _ arg => m = w ∨ PatMentions m arg
  | _, .const _ => False
  | _, .unary _ a => PatMentions m a
  | _, .binary _ a c => PatMentions m a ∨ PatMentions m c
  | _, .binder _ body => PatMentions m body
  | _, .bindBin _ e body => PatMentions m e ∨ PatMentions m body
  | _, .cNil => False
  | _, .cCons hd tl => PatMentions m hd ∨ PatMentions m tl

/-- Every local metavariable in `arities` is bound by `p`. -/
def PatCovers {arities : List ℕ} {δ : ℕ} (p : HOPat Sg arities δ) : Prop :=
  ∀ m : Fin arities.length, PatMentions m p

/-- Ground environment for metavariables `arities` at ambient context `Γ`. -/
abbrev PatEnv (Sg : HOSig) (Judg : Type) (arities : List ℕ) (Γ : Ctx (targetSig Sg Judg)) : Type :=
  (m : Fin arities.length) →
    Term (targetSig Sg Judg) (List.replicate arities[m] TargetSrt.tm ++ Γ) TargetSrt.tm

/-- Evaluate a schematic `HOPat` under ground metavariable environment `env` at ambient `Γ`. -/
def evalHOPat {arities : List ℕ} {Γ : Ctx TSig} (env : PatEnv Sg Judg arities Γ) :
    {δ : ℕ} → HOPat Sg arities δ → Term TSig (List.replicate δ TargetSrt.tm ++ Γ) TargetSrt.tm
  | _, .bvar i => .var (finToVarPrefix i)
  | δ, .meta0 m h0 =>
      weakenTermBy δ (cast (congrArg (fun k => Term TSig (List.replicate k TargetSrt.tm ++ Γ) TargetSrt.tm) h0) (env m))
  | δ, .meta1 m h1 arg =>
      let body : Term TSig (TargetSrt.tm :: Γ) TargetSrt.tm :=
        cast (congrArg (fun k => Term TSig (List.replicate k TargetSrt.tm ++ Γ) TargetSrt.tm) h1) (env m)
      let ren : Ren TSig Γ (List.replicate δ TargetSrt.tm ++ Γ) :=
        fun _ v => weakenVarBy (Sg := Sg) (Judg := Judg) δ v
      let bodyLifted : Term TSig (TargetSrt.tm :: (List.replicate δ TargetSrt.tm ++ Γ)) TargetSrt.tm :=
        rename (liftRen ren [.tm]) body
      OSLF.Binding.inst bodyLifted (evalHOPat env arg)
  | _, .const c => gConst c
  | _, .unary u a => gUnary u (evalHOPat env a)
  | _, .binary b a c => gBinary b (evalHOPat env a) (evalHOPat env c)
  | _, .binder l body => gBinder l (evalHOPat env body)
  | _, .bindBin bb e body => gBindBin bb (evalHOPat env e) (evalHOPat env body)
  | _, .cNil => gCNil
  | _, .cCons hd tl => gCCons (evalHOPat env hd) (evalHOPat env tl)

/-- Lift an environment `env` from `Γ` into `Δ := .tm :: Γ` by weakening every image. -/
def weakenPatEnv {arities : List ℕ} {Γ : Ctx TSig} (env : PatEnv Sg Judg arities Γ) :
    PatEnv Sg Judg arities (TargetSrt.tm :: Γ) :=
  fun m => rename (liftRen (fun _ v => Var.succ v) (List.replicate arities[m] TargetSrt.tm)) (env m)

/-- Unified generalized premises shared across conditional equations, rewrite rules, and
inferences: equality, equational equivalence, 1-step `~>` modulo equations (with or without
existential output binding), multi-step `~>*` path modulo equations, judgment calls,
arbitrary pointwise `each` over collections, local `assuming` blocks, and stratified `absent`. -/
inductive HOPremise (Sg : HOSig) (Judg : Type) (arities : List ℕ) : ℕ → Type where
  | ok {δ} : HOPremise Sg Judg arities δ
  | eq {δ} (s t : HOPat Sg arities δ) (rest : HOPremise Sg Judg arities δ) :
      HOPremise Sg Judg arities δ
  | equiv {δ} (s t : HOPat Sg arities δ) (rest : HOPremise Sg Judg arities δ) :
      HOPremise Sg Judg arities δ
  | step {δ} (s t : HOPat Sg arities δ) (rest : HOPremise Sg Judg arities δ) :
      HOPremise Sg Judg arities δ
  | stepBind {δ} (s : HOPat Sg arities δ) (rest : HOPremise Sg Judg arities (δ + 1)) :
      HOPremise Sg Judg arities δ
  | path {δ} (s t : HOPat Sg arities δ) (rest : HOPremise Sg Judg arities δ) :
      HOPremise Sg Judg arities δ
  | judg {δ} (j : Judg) (arg : HOPat Sg arities δ) (rest : HOPremise Sg Judg arities δ) :
      HOPremise Sg Judg arities δ
  | each {δ} (coll : HOPat Sg arities δ) (body : HOPremise Sg Judg arities (δ + 1))
      (rest : HOPremise Sg Judg arities δ) :
      HOPremise Sg Judg arities δ
  | assuming {δ} (j : Judg) (arg : HOPat Sg arities δ)
      (scopedBody : HOPremise Sg Judg arities δ) (rest : HOPremise Sg Judg arities δ) :
      HOPremise Sg Judg arities δ
  | absent {δ} (j : Judg) (arg : HOPat Sg arities δ) (rest : HOPremise Sg Judg arities δ) :
      HOPremise Sg Judg arities δ

/-- A general conditional equation `if premises then lhs = rhs` of arbitrary shape
(including non-terminating / non-confluent equations like AC and equations under binders). -/
structure EqDecl (Sg : HOSig) (Judg : Type) where
  arities : List ℕ
  lhs : HOPat Sg arities 0
  rhs : HOPat Sg arities 0
  premises : HOPremise Sg Judg arities 0
  lhsMatch : PatMatchable lhs
  rhsMatch : PatMatchable rhs
  lhsCov : PatCovers lhs
  rhsCov : PatCovers rhs

/-- A conditional rewrite rule `if premises then lhs ~> rhs`. -/
structure RewriteDecl (Sg : HOSig) (Judg : Type) where
  arities : List ℕ
  lhs : HOPat Sg arities 0
  rhs : HOPat Sg arities 0
  premises : HOPremise Sg Judg arities 0
  lhsMatch : PatMatchable lhs
  lhsCov : PatCovers lhs

/-- An inference rule `head(arg) :- premises`. -/
structure InfDecl (Sg : HOSig) (Judg : Type) where
  head : Judg
  arities : List ℕ
  arg : HOPat Sg arities 0
  premises : HOPremise Sg Judg arities 0
  argMatch : PatMatchable arg
  argCov : PatCovers arg

/-- A Higher-Order Conditional Ind(GSLT) specification. -/
structure Theory (Sg : HOSig) (Judg : Type) where
  equations : List (EqDecl Sg Judg)
  rewrites : List (RewriteDecl Sg Judg)
  inferences : List (InfDecl Sg Judg)

/-! ### Dependency graph, transitive `hypLive` cone, and stratification -/

/-- Nodes of the dependency graph of a `Theory`: judgment families, guarded rewrites,
and conditional equations. -/
inductive DepNode (Judg : Type) where
  | judg (j : Judg)
  | rewriteStep
  | eqStep
deriving DecidableEq

/-- Positive dependency mentions of a premise. -/
def PremisePosMentions {arities : List ℕ} :
    {δ : ℕ} → HOPremise Sg Judg arities δ → DepNode Judg → Prop
  | _, .ok, _ => False
  | _, .eq _ _ rest, v => PremisePosMentions rest v
  | _, .equiv _ _ rest, v => v = .eqStep ∨ PremisePosMentions rest v
  | _, .step _ _ rest, v => v = .rewriteStep ∨ v = .eqStep ∨ PremisePosMentions rest v
  | _, .stepBind _ rest, v => v = .rewriteStep ∨ v = .eqStep ∨ PremisePosMentions rest v
  | _, .path _ _ rest, v => v = .rewriteStep ∨ v = .eqStep ∨ PremisePosMentions rest v
  | _, .judg j _ rest, v => v = .judg j ∨ PremisePosMentions rest v
  | _, .each _ body rest, v => PremisePosMentions body v ∨ PremisePosMentions rest v
  | _, .assuming _ _ sb rest, v => PremisePosMentions sb v ∨ PremisePosMentions rest v
  | _, .absent _ _ rest, v => PremisePosMentions rest v

/-- Negative (`absent`) dependency mentions of a premise. -/
def PremiseNegMentions {arities : List ℕ} :
    {δ : ℕ} → HOPremise Sg Judg arities δ → DepNode Judg → Prop
  | _, .ok, _ => False
  | _, .eq _ _ rest, v => PremiseNegMentions rest v
  | _, .equiv _ _ rest, v => PremiseNegMentions rest v
  | _, .step _ _ rest, v => PremiseNegMentions rest v
  | _, .stepBind _ rest, v => PremiseNegMentions rest v
  | _, .path _ _ rest, v => PremiseNegMentions rest v
  | _, .judg _ _ rest, v => PremiseNegMentions rest v
  | _, .each _ body rest, v => PremiseNegMentions body v ∨ PremiseNegMentions rest v
  | _, .assuming _ _ sb rest, v => PremiseNegMentions sb v ∨ PremiseNegMentions rest v
  | _, .absent j _ rest, v => v = .judg j ∨ PremiseNegMentions rest v

/-- Whether a premise contains an `assuming` block. -/
def PremiseHasAssuming {arities : List ℕ} : {δ : ℕ} → HOPremise Sg Judg arities δ → Prop
  | _, .ok => False
  | _, .eq _ _ rest => PremiseHasAssuming rest
  | _, .equiv _ _ rest => PremiseHasAssuming rest
  | _, .step _ _ rest => PremiseHasAssuming rest
  | _, .stepBind _ rest => PremiseHasAssuming rest
  | _, .path _ _ rest => PremiseHasAssuming rest
  | _, .judg _ _ rest => PremiseHasAssuming rest
  | _, .each _ body rest => PremiseHasAssuming body ∨ PremiseHasAssuming rest
  | _, .assuming _ _ _ _ => True
  | _, .absent _ _ rest => PremiseHasAssuming rest

/-- Whether judgment family `j` is assumed inside some `assuming` block of the premise. -/
def PremiseAssumedHead {arities : List ℕ} : {δ : ℕ} → HOPremise Sg Judg arities δ → Judg → Prop
  | _, .ok, _ => False
  | _, .eq _ _ rest, j => PremiseAssumedHead rest j
  | _, .equiv _ _ rest, j => PremiseAssumedHead rest j
  | _, .step _ _ rest, j => PremiseAssumedHead rest j
  | _, .stepBind _ rest, j => PremiseAssumedHead rest j
  | _, .path _ _ rest, j => PremiseAssumedHead rest j
  | _, .judg _ _ rest, j => PremiseAssumedHead rest j
  | _, .each _ body rest, j => PremiseAssumedHead body j ∨ PremiseAssumedHead rest j
  | _, .assuming j' _ sb rest, j => j = j' ∨ PremiseAssumedHead sb j ∨ PremiseAssumedHead rest j
  | _, .absent _ _ rest, j => PremiseAssumedHead rest j

/-- Positive dependency edges `PosEdge T u v` ("evaluating `u` may positively call `v`"). -/
def PosEdge (T : Theory Sg Judg) : DepNode Judg → DepNode Judg → Prop
  | .judg j, v => ∃ inf ∈ T.inferences, inf.head = j ∧ PremisePosMentions inf.premises v
  | .rewriteStep, v => v = .eqStep ∨ ∃ rw ∈ T.rewrites, PremisePosMentions rw.premises v
  | .eqStep, v => ∃ eq ∈ T.equations, PremisePosMentions eq.premises v

/-- Negative dependency edges `NegEdge T u v` ("evaluating `u` may negatively check `absent v`"). -/
def NegEdge (T : Theory Sg Judg) : DepNode Judg → DepNode Judg → Prop
  | .judg j, v => ∃ inf ∈ T.inferences, inf.head = j ∧ PremiseNegMentions inf.premises v
  | .rewriteStep, v => ∃ rw ∈ T.rewrites, PremiseNegMentions rw.premises v
  | .eqStep, v => ∃ eq ∈ T.equations, PremiseNegMentions eq.premises v

/-- All dependency edges (both positive and negative). -/
def CallsEdge (T : Theory Sg Judg) (u v : DepNode Judg) : Prop :=
  PosEdge T u v ∨ NegEdge T u v

/-- Nodes containing an `assuming` block (the forward seeds of `hypLive`). -/
def HypSeed (T : Theory Sg Judg) : DepNode Judg → Prop
  | .judg j => ∃ inf ∈ T.inferences, inf.head = j ∧ PremiseHasAssuming inf.premises
  | .rewriteStep => ∃ rw ∈ T.rewrites, PremiseHasAssuming rw.premises
  | .eqStep => ∃ eq ∈ T.equations, PremiseHasAssuming eq.premises

/-- Judgment families assumed by some `assuming` block in `T` (the backward seeds of `hypLive`). -/
def AssumedHead (T : Theory Sg Judg) : DepNode Judg → Prop
  | .judg j =>
      (∃ inf ∈ T.inferences, PremiseAssumedHead inf.premises j) ∨
      (∃ rw ∈ T.rewrites, PremiseAssumedHead rw.premises j) ∨
      (∃ eq ∈ T.equations, PremiseAssumedHead eq.premises j)
  | .rewriteStep => False
  | .eqStep => False

/-- Forward reachability from `assuming` blocks. -/
def FwdCone (T : Theory Sg Judg) (u : DepNode Judg) : Prop :=
  ∃ s, HypSeed T s ∧ Relation.ReflTransGen (CallsEdge T) s u

/-- Backward reachability to assumed judgment families. -/
def BwdCone (T : Theory Sg Judg) (u : DepNode Judg) : Prop :=
  ∃ a, AssumedHead T a ∧ Relation.ReflTransGen (CallsEdge T) u a

/-- **The exact transitive local-assumption dependency cone `hypLive`**:
forward-reachable from `assuming` blocks AND backward-reachable to assumed judgment families,
closed over judgments, guarded rewrites, conditional equations, `each`, `step`, `path`, and `absent`. -/
def hypLive (T : Theory Sg Judg) (u : DepNode Judg) : Prop :=
  FwdCone T u ∧ BwdCone T u

/-- A valid stratification rank for `T`: positive calls do not increase rank, and every
negative (`absent`) call strictly decreases rank (forbidding cycles through `absent`). -/
structure ValidStratification (T : Theory Sg Judg) (rank : DepNode Judg → ℕ) : Prop where
  pos_le : ∀ u v, PosEdge T u v → rank v ≤ rank u
  neg_lt : ∀ u v, NegEdge T u v → rank v < rank u

/-! ### Grounded hypotheses, substitution into premises, and stratified operational semantics -/

/-- Local hypothesis stack membership `j(a) ∈ g`. -/
inductive HypMem {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) : Term TSig Γ .hyp → Prop where
  | here {g} : HypMem j a (gHCons j a g)
  | there {j' b g} : HypMem j a g → HypMem j a (gHCons j' b g)

theorem not_hypMem_nil {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) :
    ¬ HypMem j a (gHNil (Sg := Sg) (Judg := Judg) (Γ := Γ)) := fun h => nomatch h

/-- Lower-stratum judgment relation passed into stratum `k`. -/
abbrev LowerRel (Sg : HOSig) (Judg : Type) : Type :=
  (j : Judg) → {Γ : Ctx (targetSig Sg Judg)} →
    Term (targetSig Sg Judg) Γ .hyp → Term (targetSig Sg Judg) Γ .tm → Prop

/-- Filter a hypothesis stack according to a context-threading mask `mask`:
retains `g` iff `mask u` holds, otherwise drops to the context-free empty stack `gHNil`. -/
noncomputable def maskHyp (mask : DepNode Judg → Prop) (u : DepNode Judg)
    {Γ : Ctx TSig} (g : Term TSig Γ .hyp) : Term TSig Γ .hyp :=
  open scoped Classical in if mask u then g else gHNil

/-- Ground substitution for the `δ` local pattern binders (`bvar 0 .. δ-1`) into ambient `Γ`. -/
def localSub {δ : ℕ} {Γ : Ctx TSig} (vals : Fin δ → Term TSig Γ .tm) :
    Sub TSig (List.replicate δ TargetSrt.tm ++ Γ) Γ :=
  match δ with
  | 0 => fun _ v => .var v
  | δ' + 1 =>
      fun s v => match v with
        | .zero => vals ⟨0, Nat.zero_lt_succ δ'⟩
        | .succ w => localSub (fun i => vals ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) s w

/-- Evaluate a pattern `p : HOPat Sg arities δ` to a term at ambient context `Γ`, given
both metavariable environment `env` and local binder values `vals : Fin δ → Term TSig Γ .tm`. -/
def evalPatAt {arities : List ℕ} {Γ : Ctx TSig} {δ : ℕ}
    (env : PatEnv Sg Judg arities Γ) (vals : Fin δ → Term TSig Γ .tm)
    (p : HOPat Sg arities δ) : Term TSig Γ .tm :=
  OSLF.Binding.bind (localSub vals) (evalHOPat env p)

/-- Extend a local binder valuation `vals : Fin δ → Term TSig Γ .tm` with a new bound value `x`. -/
def consVal {δ : ℕ} {Γ : Ctx TSig} (x : Term TSig Γ .tm)
    (vals : Fin δ → Term TSig Γ .tm) : Fin (δ + 1) → Term TSig Γ .tm
  | ⟨0, _⟩ => x
  | ⟨k + 1, h⟩ => vals ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem evalPatAt_zero {arities : List ℕ} {Γ : Ctx TSig}
    (env : PatEnv Sg Judg arities Γ) (vals : Fin 0 → Term TSig Γ .tm)
    (p : HOPat Sg arities 0) :
    evalPatAt env vals p = evalHOPat env p := by
  unfold evalPatAt localSub
  exact OSLF.Binding.bind_id _

/-- Unified semantic judgment goal for single-stratum operational semantics of `Theory`.
Packaging all 8 mutually dependent judgments into one indexed inductive `Derives` gives
standard structural `induction` across every meta-theorem (`congr_rank`, `noBwd_irrel`,
`hypLive_cone_adequate`, and `compile_complete`). -/
inductive SemGoal (Sg : HOSig) (Judg : Type) : Type where
  | premise {arities : List ℕ} {Γ : Ctx (targetSig Sg Judg)} {δ : ℕ}
      (env : PatEnv Sg Judg arities Γ) (vals : Fin δ → Term (targetSig Sg Judg) Γ .tm)
      (g : Term (targetSig Sg Judg) Γ .hyp) (p : HOPremise Sg Judg arities δ) :
      SemGoal Sg Judg
  | each {arities : List ℕ} {Γ : Ctx (targetSig Sg Judg)} {δ : ℕ}
      (env : PatEnv Sg Judg arities Γ) (vals : Fin δ → Term (targetSig Sg Judg) Γ .tm)
      (g : Term (targetSig Sg Judg) Γ .hyp) (coll : Term (targetSig Sg Judg) Γ .tm)
      (body : HOPremise Sg Judg arities (δ + 1)) :
      SemGoal Sg Judg
  | oneEq {Γ : Ctx (targetSig Sg Judg)} (g : Term (targetSig Sg Judg) Γ .hyp)
      (s t : Term (targetSig Sg Judg) Γ .tm) : SemGoal Sg Judg
  | eqEquiv {Γ : Ctx (targetSig Sg Judg)} (g : Term (targetSig Sg Judg) Γ .hyp)
      (s t : Term (targetSig Sg Judg) Γ .tm) : SemGoal Sg Judg
  | oneRaw {Γ : Ctx (targetSig Sg Judg)} (g : Term (targetSig Sg Judg) Γ .hyp)
      (s t : Term (targetSig Sg Judg) Γ .tm) : SemGoal Sg Judg
  | stepMod {Γ : Ctx (targetSig Sg Judg)} (g : Term (targetSig Sg Judg) Γ .hyp)
      (s t : Term (targetSig Sg Judg) Γ .tm) : SemGoal Sg Judg
  | pathMod {Γ : Ctx (targetSig Sg Judg)} (g : Term (targetSig Sg Judg) Γ .hyp)
      (s t : Term (targetSig Sg Judg) Γ .tm) : SemGoal Sg Judg
  | judg {Γ : Ctx (targetSig Sg Judg)} (g : Term (targetSig Sg Judg) Γ .hyp)
      (j : Judg) (a : Term (targetSig Sg Judg) Γ .tm) : SemGoal Sg Judg

/-- Strictly positive single-stratum operational semantics of a `Theory`, parameterized by
context-threading mask `mask` and closed lower-stratum relation `Lower`. -/
inductive Derives (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (Lower : LowerRel Sg Judg) : SemGoal Sg Judg → Prop where
  -- Premise rules
  | pOk {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g} :
      Derives T mask Lower (.premise env vals g .ok)
  | pEq {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g}
      {s t : HOPat Sg arities δ} {rest} :
      evalPatAt env vals s = evalPatAt env vals t →
      Derives T mask Lower (.premise env vals g rest) →
      Derives T mask Lower (.premise env vals g (.eq s t rest))
  | pEquiv {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g}
      {s t : HOPat Sg arities δ} {rest} :
      Derives T mask Lower (.eqEquiv (maskHyp mask .eqStep g) (evalPatAt env vals s) (evalPatAt env vals t)) →
      Derives T mask Lower (.premise env vals g rest) →
      Derives T mask Lower (.premise env vals g (.equiv s t rest))
  | pStep {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g}
      {s t : HOPat Sg arities δ} {rest} :
      Derives T mask Lower (.stepMod (maskHyp mask .rewriteStep g) (evalPatAt env vals s) (evalPatAt env vals t)) →
      Derives T mask Lower (.premise env vals g rest) →
      Derives T mask Lower (.premise env vals g (.step s t rest))
  | pStepBind {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g}
      {s : HOPat Sg arities δ} {y : Term TSig Γ .tm} {rest} :
      Derives T mask Lower (.stepMod (maskHyp mask .rewriteStep g) (evalPatAt env vals s) y) →
      Derives T mask Lower (.premise env (consVal y vals) g rest) →
      Derives T mask Lower (.premise env vals g (.stepBind s rest))
  | pPath {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g}
      {s t : HOPat Sg arities δ} {rest} :
      Derives T mask Lower (.pathMod (maskHyp mask .rewriteStep g) (evalPatAt env vals s) (evalPatAt env vals t)) →
      Derives T mask Lower (.premise env vals g rest) →
      Derives T mask Lower (.premise env vals g (.path s t rest))
  | pJudg {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g}
      {j : Judg} {arg : HOPat Sg arities δ} {rest} :
      Derives T mask Lower (.judg (maskHyp mask (.judg j) g) j (evalPatAt env vals arg)) →
      Derives T mask Lower (.premise env vals g rest) →
      Derives T mask Lower (.premise env vals g (.judg j arg rest))
  | pEach {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g}
      {coll : HOPat Sg arities δ} {body rest} :
      Derives T mask Lower (.each env vals g (evalPatAt env vals coll) body) →
      Derives T mask Lower (.premise env vals g rest) →
      Derives T mask Lower (.premise env vals g (.each coll body rest))
  | pAssuming {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g}
      {j : Judg} {arg : HOPat Sg arities δ} {sb rest} :
      Derives T mask Lower (.premise env vals (gHCons j (evalPatAt env vals arg) g) sb) →
      Derives T mask Lower (.premise env vals g rest) →
      Derives T mask Lower (.premise env vals g (.assuming j arg sb rest))
  | pAbsent {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g}
      {j : Judg} {arg : HOPat Sg arities δ} {rest} :
      ¬ Lower j (maskHyp mask (.judg j) g) (evalPatAt env vals arg) →
      Derives T mask Lower (.premise env vals g rest) →
      Derives T mask Lower (.premise env vals g (.absent j arg rest))
  -- Pointwise `each` rules
  | eNil {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g body} :
      Derives T mask Lower (.each env vals g gCNil body)
  | eCons {arities Γ δ} {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm} {g hd tl body} :
      Derives T mask Lower (.premise env (consVal hd vals) g body) →
      Derives T mask Lower (.each env vals g tl body) →
      Derives T mask Lower (.each env vals g (gCCons hd tl) body)
  -- Bidirectional conditional equation rules (`OneEqStep`)
  | eqFwd {Γ} {g : Term TSig Γ .hyp} (eq : EqDecl Sg Judg) (hMem : eq ∈ T.equations)
      (env : PatEnv Sg Judg eq.arities Γ) :
      Derives T mask Lower (.premise env Fin.elim0 (maskHyp mask .eqStep g) eq.premises) →
      Derives T mask Lower (.oneEq g (evalHOPat env eq.lhs) (evalHOPat env eq.rhs))
  | eqRev {Γ} {g : Term TSig Γ .hyp} (eq : EqDecl Sg Judg) (hMem : eq ∈ T.equations)
      (env : PatEnv Sg Judg eq.arities Γ) :
      Derives T mask Lower (.premise env Fin.elim0 (maskHyp mask .eqStep g) eq.premises) →
      Derives T mask Lower (.oneEq g (evalHOPat env eq.rhs) (evalHOPat env eq.lhs))
  | eqCongUnary {Γ} {g : Term TSig Γ .hyp} (u : Sg.Unary) {a a'} :
      Derives T mask Lower (.oneEq g a a') →
      Derives T mask Lower (.oneEq g (gUnary u a) (gUnary u a'))
  | eqCongBinL {Γ} {g : Term TSig Γ .hyp} (b : Sg.Binary) {a a' c} :
      Derives T mask Lower (.oneEq g a a') →
      Derives T mask Lower (.oneEq g (gBinary b a c) (gBinary b a' c))
  | eqCongBinR {Γ} {g : Term TSig Γ .hyp} (b : Sg.Binary) {a c c'} :
      Derives T mask Lower (.oneEq g c c') →
      Derives T mask Lower (.oneEq g (gBinary b a c) (gBinary b a c'))
  | eqCongBinder {Γ} {g : Term TSig Γ .hyp} (l : Sg.Binder) {body body'} :
      Derives T mask Lower (.oneEq (weaken g) body body') →
      Derives T mask Lower (.oneEq g (gBinder l body) (gBinder l body'))
  | eqCongBindBinL {Γ} {g : Term TSig Γ .hyp} (bb : Sg.BindBin) {e e' body} :
      Derives T mask Lower (.oneEq g e e') →
      Derives T mask Lower (.oneEq g (gBindBin bb e body) (gBindBin bb e' body))
  | eqCongBindBinR {Γ} {g : Term TSig Γ .hyp} (bb : Sg.BindBin) {e body body'} :
      Derives T mask Lower (.oneEq (weaken g) body body') →
      Derives T mask Lower (.oneEq g (gBindBin bb e body) (gBindBin bb e body'))
  | eqCongCConsHd {Γ} {g : Term TSig Γ .hyp} {hd hd' tl} :
      Derives T mask Lower (.oneEq g hd hd') →
      Derives T mask Lower (.oneEq g (gCCons hd tl) (gCCons hd' tl))
  | eqCongCConsTl {Γ} {g : Term TSig Γ .hyp} {hd tl tl'} :
      Derives T mask Lower (.oneEq g tl tl') →
      Derives T mask Lower (.oneEq g (gCCons hd tl) (gCCons hd tl'))
  -- Equational equivalence (`EqEquiv`)
  | eqRefl {Γ} {g : Term TSig Γ .hyp} (s : Term TSig Γ .tm) :
      Derives T mask Lower (.eqEquiv g s s)
  | eqStep {Γ} {g : Term TSig Γ .hyp} {s u t : Term TSig Γ .tm} :
      Derives T mask Lower (.oneEq g s u) →
      Derives T mask Lower (.eqEquiv g u t) →
      Derives T mask Lower (.eqEquiv g s t)
  -- Raw rewrite step (`OneRawStep`)
  | rwRule {Γ} {g : Term TSig Γ .hyp} (rw : RewriteDecl Sg Judg) (hMem : rw ∈ T.rewrites)
      (env : PatEnv Sg Judg rw.arities Γ) :
      Derives T mask Lower (.premise env Fin.elim0 (maskHyp mask .rewriteStep g) rw.premises) →
      Derives T mask Lower (.oneRaw g (evalHOPat env rw.lhs) (evalHOPat env rw.rhs))
  | rwCongUnary {Γ} {g : Term TSig Γ .hyp} (u : Sg.Unary) {a a'} :
      Derives T mask Lower (.oneRaw g a a') →
      Derives T mask Lower (.oneRaw g (gUnary u a) (gUnary u a'))
  | rwCongBinL {Γ} {g : Term TSig Γ .hyp} (b : Sg.Binary) {a a' c} :
      Derives T mask Lower (.oneRaw g a a') →
      Derives T mask Lower (.oneRaw g (gBinary b a c) (gBinary b a' c))
  | rwCongBinR {Γ} {g : Term TSig Γ .hyp} (b : Sg.Binary) {a c c'} :
      Derives T mask Lower (.oneRaw g c c') →
      Derives T mask Lower (.oneRaw g (gBinary b a c) (gBinary b a c'))
  | rwCongBinder {Γ} {g : Term TSig Γ .hyp} (l : Sg.Binder) {body body'} :
      Derives T mask Lower (.oneRaw (weaken g) body body') →
      Derives T mask Lower (.oneRaw g (gBinder l body) (gBinder l body'))
  | rwCongBindBinL {Γ} {g : Term TSig Γ .hyp} (bb : Sg.BindBin) {e e' body} :
      Derives T mask Lower (.oneRaw g e e') →
      Derives T mask Lower (.oneRaw g (gBindBin bb e body) (gBindBin bb e' body))
  | rwCongBindBinR {Γ} {g : Term TSig Γ .hyp} (bb : Sg.BindBin) {e body body'} :
      Derives T mask Lower (.oneRaw (weaken g) body body') →
      Derives T mask Lower (.oneRaw g (gBindBin bb e body) (gBindBin bb e body'))
  | rwCongCConsHd {Γ} {g : Term TSig Γ .hyp} {hd hd' tl} :
      Derives T mask Lower (.oneRaw g hd hd') →
      Derives T mask Lower (.oneRaw g (gCCons hd tl) (gCCons hd' tl))
  | rwCongCConsTl {Γ} {g : Term TSig Γ .hyp} {hd tl tl'} :
      Derives T mask Lower (.oneRaw g tl tl') →
      Derives T mask Lower (.oneRaw g (gCCons hd tl) (gCCons hd tl'))
  -- Rewrite step modulo conditional equations (`StepModEq`)
  | stepModMk {Γ} {g : Term TSig Γ .hyp} {s s1 s2 t : Term TSig Γ .tm} :
      Derives T mask Lower (.eqEquiv (maskHyp mask .eqStep g) s s1) →
      Derives T mask Lower (.oneRaw g s1 s2) →
      Derives T mask Lower (.eqEquiv (maskHyp mask .eqStep g) s2 t) →
      Derives T mask Lower (.stepMod g s t)
  -- Reflexive-transitive reachability modulo equations (`PathModEq`)
  | pathRefl {Γ} {g : Term TSig Γ .hyp} (s : Term TSig Γ .tm) :
      Derives T mask Lower (.pathMod g s s)
  | pathStep {Γ} {g : Term TSig Γ .hyp} {s y t : Term TSig Γ .tm} :
      Derives T mask Lower (.stepMod g s y) →
      Derives T mask Lower (.pathMod g y t) →
      Derives T mask Lower (.pathMod g s t)
  -- Judgment derivations (`JudgDerives`)
  | jHyp {Γ} {g : Term TSig Γ .hyp} {j : Judg} {a : Term TSig Γ .tm} :
      HypMem j a (maskHyp mask (.judg j) g) →
      Derives T mask Lower (.judg g j a)
  | jInf {Γ} {g : Term TSig Γ .hyp} (inf : InfDecl Sg Judg) (hMem : inf ∈ T.inferences)
      (env : PatEnv Sg Judg inf.arities Γ) :
      Derives T mask Lower (.premise env Fin.elim0 (maskHyp mask (.judg inf.head) g) inf.premises) →
      Derives T mask Lower (.judg g inf.head (evalHOPat env inf.arg))

abbrev PremiseHolds (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    {arities : List ℕ} {Γ : Ctx TSig} {δ : ℕ}
    (env : PatEnv Sg Judg arities Γ) (vals : Fin δ → Term TSig Γ .tm)
    (g : Term TSig Γ .hyp) (p : HOPremise Sg Judg arities δ) : Prop :=
  Derives T mask Lower (.premise env vals g p)

abbrev EachHolds (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    {arities : List ℕ} {Γ : Ctx TSig} {δ : ℕ}
    (env : PatEnv Sg Judg arities Γ) (vals : Fin δ → Term TSig Γ .tm)
    (g : Term TSig Γ .hyp) (coll : Term TSig Γ .tm) (body : HOPremise Sg Judg arities (δ + 1)) : Prop :=
  Derives T mask Lower (.each env vals g coll body)

abbrev OneEqStep (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    {Γ : Ctx TSig} (g : Term TSig Γ .hyp) (s t : Term TSig Γ .tm) : Prop :=
  Derives T mask Lower (.oneEq g s t)

abbrev EqEquiv (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    {Γ : Ctx TSig} (g : Term TSig Γ .hyp) (s t : Term TSig Γ .tm) : Prop :=
  Derives T mask Lower (.eqEquiv g s t)

abbrev OneRawStep (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    {Γ : Ctx TSig} (g : Term TSig Γ .hyp) (s t : Term TSig Γ .tm) : Prop :=
  Derives T mask Lower (.oneRaw g s t)

abbrev StepModEq (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    {Γ : Ctx TSig} (g : Term TSig Γ .hyp) (s t : Term TSig Γ .tm) : Prop :=
  Derives T mask Lower (.stepMod g s t)

abbrev PathModEq (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    {Γ : Ctx TSig} (g : Term TSig Γ .hyp) (s t : Term TSig Γ .tm) : Prop :=
  Derives T mask Lower (.pathMod g s t)

abbrev JudgDerives (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    {Γ : Ctx TSig} (g : Term TSig Γ .hyp) (j : Judg) (a : Term TSig Γ .tm) : Prop :=
  Derives T mask Lower (.judg g j a)

/-- Helper: `EqEquiv` is transitive by single structural induction on `Derives`. -/
private theorem eqEquiv_trans_one {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {goal : SemGoal Sg Judg} (h : Derives T mask Lower goal) :
    match goal with
    | .eqEquiv g s u => ∀ t, OneEqStep T mask Lower g u t → EqEquiv T mask Lower g s t
    | _ => True := by
  induction h with
  | eqRefl _ => intro t ht; exact .eqStep ht (.eqRefl _)
  | eqStep h1 _ _ ih => intro t ht; exact .eqStep h1 (ih t ht)
  | _ => trivial

/-- `EqEquiv` is identically `Relation.ReflTransGen (OneEqStep ...)`. -/
theorem eqEquiv_iff_reflTransGen (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (Lower : LowerRel Sg Judg) {Γ : Ctx TSig} (g : Term TSig Γ .hyp) (s t : Term TSig Γ .tm) :
    EqEquiv T mask Lower g s t ↔ Relation.ReflTransGen (OneEqStep T mask Lower g) s t := by
  constructor
  · intro h
    suffices ∀ {goal}, Derives T mask Lower goal →
        match goal with
        | .eqEquiv g' s' t' => Relation.ReflTransGen (OneEqStep T mask Lower g') s' t'
        | _ => True from this h
    intro goal hd
    induction hd with
    | eqRefl _ => exact .refl
    | eqStep h1 _ _ ih => exact .head h1 ih
    | _ => trivial
  · intro h
    induction h with
    | refl => exact .eqRefl _
    | tail _ hLast ih => exact eqEquiv_trans_one ih _ hLast

/-- Helper: `PathModEq` extends on the right by single structural induction on `Derives`. -/
private theorem pathModEq_trans_one {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {goal : SemGoal Sg Judg} (h : Derives T mask Lower goal) :
    match goal with
    | .pathMod g s u => ∀ t, StepModEq T mask Lower g u t → PathModEq T mask Lower g s t
    | _ => True := by
  induction h with
  | pathRefl _ => intro t ht; exact .pathStep ht (.pathRefl _)
  | pathStep h1 _ _ ih => intro t ht; exact .pathStep h1 (ih t ht)
  | _ => trivial

/-- `PathModEq` is identically `Relation.ReflTransGen (StepModEq ...)`. -/
theorem pathModEq_iff_reflTransGen (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (Lower : LowerRel Sg Judg) {Γ : Ctx TSig} (g : Term TSig Γ .hyp) (s t : Term TSig Γ .tm) :
    PathModEq T mask Lower g s t ↔ Relation.ReflTransGen (StepModEq T mask Lower g) s t := by
  constructor
  · intro h
    suffices ∀ {goal}, Derives T mask Lower goal →
        match goal with
        | .pathMod g' s' t' => Relation.ReflTransGen (StepModEq T mask Lower g') s' t'
        | _ => True from this h
    intro goal hd
    induction hd with
    | pathRefl _ => exact .refl
    | pathStep h1 _ _ ih => exact .head h1 ih
    | _ => trivial
  · intro h
    induction h with
    | refl => exact .pathRefl _
    | tail _ hLast ih => exact pathModEq_trans_one ih _ hLast

/-- Congruence closure of `EqEquiv` under any constructor via `eqEquiv_iff_reflTransGen`. -/
private theorem eqEquiv_cong_map {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ₁ Γ₂ : Ctx TSig}
    {g₁ : Term TSig Γ₁ .hyp} {g₂ : Term TSig Γ₂ .hyp}
    (f : Term TSig Γ₁ .tm → Term TSig Γ₂ .tm)
    (hf : ∀ a a', OneEqStep T mask Lower g₁ a a' → OneEqStep T mask Lower g₂ (f a) (f a'))
    {s t : Term TSig Γ₁ .tm} (h : EqEquiv T mask Lower g₁ s t) :
    EqEquiv T mask Lower g₂ (f s) (f t) := by
  rw [eqEquiv_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hLast ih => exact ih.tail (hf _ _ hLast)

theorem eqEquiv_congUnary {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (u : Sg.Unary)
    {a a' : Term TSig Γ .tm} (h : EqEquiv T mask Lower g a a') :
    EqEquiv T mask Lower g (gUnary u a) (gUnary u a') :=
  eqEquiv_cong_map (gUnary u) (fun _ _ => .eqCongUnary u) h

theorem eqEquiv_congBinL {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (b : Sg.Binary)
    {a a' c : Term TSig Γ .tm} (h : EqEquiv T mask Lower g a a') :
    EqEquiv T mask Lower g (gBinary b a c) (gBinary b a' c) :=
  eqEquiv_cong_map (fun x => gBinary b x c) (fun _ _ => .eqCongBinL b) h

theorem eqEquiv_congBinR {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (b : Sg.Binary)
    {a c c' : Term TSig Γ .tm} (h : EqEquiv T mask Lower g c c') :
    EqEquiv T mask Lower g (gBinary b a c) (gBinary b a c') :=
  eqEquiv_cong_map (fun x => gBinary b a x) (fun _ _ => .eqCongBinR b) h

theorem eqEquiv_congBinder {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (l : Sg.Binder)
    {body body' : Term TSig (.tm :: Γ) .tm} (h : EqEquiv T mask Lower (weaken g) body body') :
    EqEquiv T mask Lower g (gBinder l body) (gBinder l body') :=
  eqEquiv_cong_map (gBinder l) (fun _ _ => .eqCongBinder l) h

theorem eqEquiv_congBindBinL {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (bb : Sg.BindBin)
    {e e' : Term TSig Γ .tm} {body : Term TSig (.tm :: Γ) .tm}
    (h : EqEquiv T mask Lower g e e') :
    EqEquiv T mask Lower g (gBindBin bb e body) (gBindBin bb e' body) :=
  eqEquiv_cong_map (fun x => gBindBin bb x body) (fun _ _ => .eqCongBindBinL bb) h

theorem eqEquiv_congBindBinR {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (bb : Sg.BindBin)
    {e : Term TSig Γ .tm} {body body' : Term TSig (.tm :: Γ) .tm}
    (h : EqEquiv T mask Lower (weaken g) body body') :
    EqEquiv T mask Lower g (gBindBin bb e body) (gBindBin bb e body') :=
  eqEquiv_cong_map (fun x => gBindBin bb e x) (fun _ _ => .eqCongBindBinR bb) h

theorem eqEquiv_congCConsHd {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp}
    {hd hd' tl : Term TSig Γ .tm} (h : EqEquiv T mask Lower g hd hd') :
    EqEquiv T mask Lower g (gCCons hd tl) (gCCons hd' tl) :=
  eqEquiv_cong_map (fun x => gCCons x tl) (fun _ _ => .eqCongCConsHd) h

theorem eqEquiv_congCConsTl {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp}
    {hd tl tl' : Term TSig Γ .tm} (h : EqEquiv T mask Lower g tl tl') :
    EqEquiv T mask Lower g (gCCons hd tl) (gCCons hd tl') :=
  eqEquiv_cong_map (fun x => gCCons hd x) (fun _ _ => .eqCongCConsTl) h

theorem weaken_maskHyp (mask : DepNode Judg → Prop) (u : DepNode Judg)
    {Γ : Ctx TSig} (g : Term TSig Γ .hyp) :
    weaken (t := TargetSrt.tm) (maskHyp mask u g) = maskHyp mask u (weaken (t := TargetSrt.tm) g) := by
  classical
  unfold maskHyp
  split_ifs <;> rfl

/-- `StepModEq` is closed under EVERY constructor and native binder congruence, which
justifies compiling every congruence slot ONCE with generic `$mode ∈ {same, rawStep, step}`. -/
theorem stepModEq_congUnary {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (u : Sg.Unary)
    {a a' : Term TSig Γ .tm} (h : StepModEq T mask Lower g a a') :
    StepModEq T mask Lower g (gUnary u a) (gUnary u a') := by
  cases h with
  | stepModMk h1 h2 h3 => exact .stepModMk (eqEquiv_congUnary u h1) (.rwCongUnary u h2) (eqEquiv_congUnary u h3)

theorem stepModEq_congBinL {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (b : Sg.Binary)
    {a a' c : Term TSig Γ .tm} (h : StepModEq T mask Lower g a a') :
    StepModEq T mask Lower g (gBinary b a c) (gBinary b a' c) := by
  cases h with
  | stepModMk h1 h2 h3 => exact .stepModMk (eqEquiv_congBinL b h1) (.rwCongBinL b h2) (eqEquiv_congBinL b h3)

theorem stepModEq_congBinR {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (b : Sg.Binary)
    {a c c' : Term TSig Γ .tm} (h : StepModEq T mask Lower g c c') :
    StepModEq T mask Lower g (gBinary b a c) (gBinary b a c') := by
  cases h with
  | stepModMk h1 h2 h3 => exact .stepModMk (eqEquiv_congBinR b h1) (.rwCongBinR b h2) (eqEquiv_congBinR b h3)

theorem stepModEq_congBinder {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (l : Sg.Binder)
    {body body' : Term TSig (.tm :: Γ) .tm}
    (h : StepModEq T mask Lower (weaken g) body body') :
    StepModEq T mask Lower g (gBinder l body) (gBinder l body') := by
  cases h with
  | stepModMk h1 h2 h3 =>
      rw [← weaken_maskHyp] at h1 h3
      exact .stepModMk (eqEquiv_congBinder l h1) (.rwCongBinder l h2) (eqEquiv_congBinder l h3)

theorem stepModEq_congBindBinL {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (bb : Sg.BindBin)
    {e e' : Term TSig Γ .tm} {body : Term TSig (.tm :: Γ) .tm}
    (h : StepModEq T mask Lower g e e') :
    StepModEq T mask Lower g (gBindBin bb e body) (gBindBin bb e' body) := by
  cases h with
  | stepModMk h1 h2 h3 => exact .stepModMk (eqEquiv_congBindBinL bb h1) (.rwCongBindBinL bb h2) (eqEquiv_congBindBinL bb h3)

theorem stepModEq_congBindBinR {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (bb : Sg.BindBin)
    {e : Term TSig Γ .tm} {body body' : Term TSig (.tm :: Γ) .tm}
    (h : StepModEq T mask Lower (weaken g) body body') :
    StepModEq T mask Lower g (gBindBin bb e body) (gBindBin bb e body') := by
  cases h with
  | stepModMk h1 h2 h3 =>
      rw [← weaken_maskHyp] at h1 h3
      exact .stepModMk (eqEquiv_congBindBinR bb h1) (.rwCongBindBinR bb h2) (eqEquiv_congBindBinR bb h3)

theorem stepModEq_congCConsHd {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp}
    {hd hd' tl : Term TSig Γ .tm} (h : StepModEq T mask Lower g hd hd') :
    StepModEq T mask Lower g (gCCons hd tl) (gCCons hd' tl) := by
  cases h with
  | stepModMk h1 h2 h3 => exact .stepModMk (eqEquiv_congCConsHd h1) (.rwCongCConsHd h2) (eqEquiv_congCConsHd h3)

theorem stepModEq_congCConsTl {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp}
    {hd tl tl' : Term TSig Γ .tm} (h : StepModEq T mask Lower g tl tl') :
    StepModEq T mask Lower g (gCCons hd tl) (gCCons hd tl') := by
  cases h with
  | stepModMk h1 h2 h3 => exact .stepModMk (eqEquiv_congCConsTl h1) (.rwCongCConsTl h2) (eqEquiv_congCConsTl h3)

/-! ### Stratified fixpoint model, uniqueness, and rank independence (Pillar 5) -/

/-- Canonical stratified fixpoint hierarchy for `T` under mask `mask`:
stratum `0` has empty lower relation; stratum `k + 1` evaluates all negative (`absent`)
premises against the closed stratum `k`. -/
def StratLower (T : Theory Sg Judg) (mask : DepNode Judg → Prop) : ℕ → LowerRel Sg Judg
  | 0 => fun _ _ _ _ => False
  | k + 1 => fun j _ g a => JudgDerives T mask (StratLower T mask k) g j a

/-- A model family `M : ℕ → LowerRel Sg Judg` satisfies the stratified least-fixpoint
equations of `(T, mask)`. -/
def IsStratifiedFixpoint (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (M : ℕ → LowerRel Sg Judg) : Prop :=
  (∀ j {Γ} g a, M 0 j (Γ := Γ) g a ↔ False) ∧
  (∀ k j {Γ} g a, M (k + 1) j (Γ := Γ) g a ↔ JudgDerives T mask (M k) g j a)

/-- Rank bound condition on any `SemGoal` at stratum ceiling `R`. -/
def GoalRankLe (rank : DepNode Judg → ℕ) (R : ℕ) : SemGoal Sg Judg → Prop
  | .premise _ _ _ p => (∀ v, PremisePosMentions p v → rank v ≤ R) ∧ (∀ v, PremiseNegMentions p v → rank v < R)
  | .each _ _ _ _ body => (∀ v, PremisePosMentions body v → rank v ≤ R) ∧ (∀ v, PremiseNegMentions body v → rank v < R)
  | .oneEq _ _ _ => rank .eqStep ≤ R
  | .eqEquiv _ _ _ => rank .eqStep ≤ R
  | .oneRaw _ _ _ => rank .rewriteStep ≤ R
  | .stepMod _ _ _ => rank .rewriteStep ≤ R
  | .pathMod _ _ _ => rank .rewriteStep ≤ R
  | .judg _ j _ => rank (.judg j) ≤ R

/-- Single structural induction transport lemma: if `L₁, L₂` agree on all judgment families
at rank `< R`, then `Derives` agrees on every `SemGoal` bounded by `R`. -/
private theorem derives_congr_rank
    {T : Theory Sg Judg} {rank : DepNode Judg → ℕ} (hStrat : ValidStratification T rank)
    {mask : DepNode Judg → Prop} {L₁ L₂ : LowerRel Sg Judg} {R : ℕ}
    (hAgree : ∀ j, rank (.judg j) < R → ∀ {Γ} g a, L₁ j (Γ := Γ) g a ↔ L₂ j (Γ := Γ) g a)
    {goal : SemGoal Sg Judg} (h : Derives T mask L₁ goal) (hR : GoalRankLe rank R goal) :
    Derives T mask L₂ goal := by
  induction h with
  | pOk => exact .pOk
  | pEq hEq _ ih => exact .pEq hEq (ih hR)
  | pEquiv _ _ ih1 ih2 =>
      exact .pEquiv (ih1 (hR.1 .eqStep (.inl rfl))) (ih2 ⟨fun v hv => hR.1 v (.inr hv), hR.2⟩)
  | pStep _ _ ih1 ih2 =>
      exact .pStep (ih1 (hR.1 .rewriteStep (.inl rfl))) (ih2 ⟨fun v hv => hR.1 v (.inr (.inr hv)), hR.2⟩)
  | pStepBind _ _ ih1 ih2 =>
      exact .pStepBind (ih1 (hR.1 .rewriteStep (.inl rfl))) (ih2 ⟨fun v hv => hR.1 v (.inr (.inr hv)), hR.2⟩)
  | pPath _ _ ih1 ih2 =>
      exact .pPath (ih1 (hR.1 .rewriteStep (.inl rfl))) (ih2 ⟨fun v hv => hR.1 v (.inr (.inr hv)), hR.2⟩)
  | pJudg _ _ ih1 ih2 =>
      exact .pJudg (ih1 (hR.1 (.judg _) (.inl rfl))) (ih2 ⟨fun v hv => hR.1 v (.inr hv), hR.2⟩)
  | pEach _ _ ih1 ih2 =>
      exact .pEach
        (ih1 ⟨fun v hv => hR.1 v (.inl hv), fun v hv => hR.2 v (.inl hv)⟩)
        (ih2 ⟨fun v hv => hR.1 v (.inr hv), fun v hv => hR.2 v (.inr hv)⟩)
  | pAssuming _ _ ih1 ih2 =>
      exact .pAssuming
        (ih1 ⟨fun v hv => hR.1 v (.inl hv), fun v hv => hR.2 v (.inl hv)⟩)
        (ih2 ⟨fun v hv => hR.1 v (.inr hv), fun v hv => hR.2 v (.inr hv)⟩)
  | pAbsent hAbs _ ih =>
      exact .pAbsent
        (fun hL2 => hAbs ((hAgree _ (hR.2 (.judg _) (.inl rfl)) _ _).mpr hL2))
        (ih ⟨hR.1, fun v hv => hR.2 v (.inr hv)⟩)
  | eNil => exact .eNil
  | eCons _ _ ih1 ih2 => exact .eCons (ih1 hR) (ih2 hR)
  | eqFwd eq hMem env _ ih =>
      exact .eqFwd eq hMem env (ih
        ⟨fun v hv => (hStrat.pos_le .eqStep v ⟨eq, hMem, hv⟩).trans hR,
         fun v hv => Nat.lt_of_lt_of_le (hStrat.neg_lt .eqStep v ⟨eq, hMem, hv⟩) hR⟩)
  | eqRev eq hMem env _ ih =>
      exact .eqRev eq hMem env (ih
        ⟨fun v hv => (hStrat.pos_le .eqStep v ⟨eq, hMem, hv⟩).trans hR,
         fun v hv => Nat.lt_of_lt_of_le (hStrat.neg_lt .eqStep v ⟨eq, hMem, hv⟩) hR⟩)
  | eqCongUnary u _ ih => exact .eqCongUnary u (ih hR)
  | eqCongBinL b _ ih => exact .eqCongBinL b (ih hR)
  | eqCongBinR b _ ih => exact .eqCongBinR b (ih hR)
  | eqCongBinder l _ ih => exact .eqCongBinder l (ih hR)
  | eqCongBindBinL bb _ ih => exact .eqCongBindBinL bb (ih hR)
  | eqCongBindBinR bb _ ih => exact .eqCongBindBinR bb (ih hR)
  | eqCongCConsHd _ ih => exact .eqCongCConsHd (ih hR)
  | eqCongCConsTl _ ih => exact .eqCongCConsTl (ih hR)
  | eqRefl _ => exact .eqRefl _
  | eqStep _ _ ih1 ih2 => exact .eqStep (ih1 hR) (ih2 hR)
  | rwRule rw hMem env _ ih =>
      exact .rwRule rw hMem env (ih
        ⟨fun v hv => (hStrat.pos_le .rewriteStep v (.inr ⟨rw, hMem, hv⟩)).trans hR,
         fun v hv => Nat.lt_of_lt_of_le (hStrat.neg_lt .rewriteStep v ⟨rw, hMem, hv⟩) hR⟩)
  | rwCongUnary u _ ih => exact .rwCongUnary u (ih hR)
  | rwCongBinL b _ ih => exact .rwCongBinL b (ih hR)
  | rwCongBinR b _ ih => exact .rwCongBinR b (ih hR)
  | rwCongBinder l _ ih => exact .rwCongBinder l (ih hR)
  | rwCongBindBinL bb _ ih => exact .rwCongBindBinL bb (ih hR)
  | rwCongBindBinR bb _ ih => exact .rwCongBindBinR bb (ih hR)
  | rwCongCConsHd _ ih => exact .rwCongCConsHd (ih hR)
  | rwCongCConsTl _ ih => exact .rwCongCConsTl (ih hR)
  | stepModMk _ _ _ ih1 ih2 ih3 =>
      have hEqR : rank .eqStep ≤ R := (hStrat.pos_le .rewriteStep .eqStep (.inl rfl)).trans hR
      exact .stepModMk (ih1 hEqR) (ih2 hR) (ih3 hEqR)
  | pathRefl _ => exact .pathRefl _
  | pathStep _ _ ih1 ih2 => exact .pathStep (ih1 hR) (ih2 hR)
  | jHyp hM => exact .jHyp hM
  | jInf inf hMem env _ ih =>
      exact .jInf inf hMem env (ih
        ⟨fun v hv => (hStrat.pos_le (.judg inf.head) v ⟨inf, hMem, rfl, hv⟩).trans hR,
         fun v hv => Nat.lt_of_lt_of_le (hStrat.neg_lt (.judg inf.head) v ⟨inf, hMem, rfl, hv⟩) hR⟩)

/-- **Stratification stability**: for any valid stratification `rank`, the truth value of
every judgment family `j` stabilizes permanently once stratum index `k > rank (.judg j)`. -/
theorem stratLower_stable (T : Theory Sg Judg) (rank : DepNode Judg → ℕ)
    (hStrat : ValidStratification T rank) (mask : DepNode Judg → Prop) :
    ∀ R j {Γ} g a k₁ k₂,
      rank (.judg j) ≤ R → R < k₁ → R < k₂ →
      (StratLower T mask k₁ j (Γ := Γ) g a ↔ StratLower T mask k₂ j (Γ := Γ) g a) := by
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
      intro j Γ g a k₁ k₂ hRj hk1 hk2
      cases k₁ with
      | zero => omega
      | succ k₁' =>
          cases k₂ with
          | zero => omega
          | succ k₂' =>
              have hAgree : ∀ j', rank (.judg j') < R → ∀ {Γ'} g' a',
                  StratLower T mask k₁' j' (Γ := Γ') g' a' ↔
                  StratLower T mask k₂' j' (Γ := Γ') g' a' := by
                intro j' hj' Γ' g' a'
                exact ih (rank (.judg j')) hj' j' g' a' k₁' k₂' le_rfl (by omega) (by omega)
              constructor
              · intro h1; exact derives_congr_rank hStrat hAgree h1 hRj
              · intro h2
                exact derives_congr_rank hStrat
                  (fun j' hj' Γ' g' a' => (hAgree j' hj' g' a').symm) h2 hRj

/-- **Theorem (Stratified fixpoint uniqueness)**: any two models satisfying the stratified
least-fixpoint equations of `(T, mask)` coincide identically at every stratum. -/
theorem stratified_model_unique (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (M₁ M₂ : ℕ → LowerRel Sg Judg)
    (h₁ : IsStratifiedFixpoint T mask M₁) (h₂ : IsStratifiedFixpoint T mask M₂) :
    ∀ k j {Γ} g a, M₁ k j (Γ := Γ) g a ↔ M₂ k j (Γ := Γ) g a := by
  intro k
  induction k with
  | zero => intro j Γ g a; rw [h₁.1, h₂.1]
  | succ k ih =>
      have hFunEq : M₁ k = M₂ k := by
        funext j Γ g a; exact propext (ih j g a)
      intro j Γ g a
      rw [h₁.2, h₂.2, hFunEq]

/-- **Theorem (Stratification independence)**: any two valid stratifications `rank₁, rank₂`
of the same theory `T` define the EXACT SAME canonical truth value on every judgment query! -/
theorem stratified_rank_independent (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (rank₁ rank₂ : DepNode Judg → ℕ)
    (h₁ : ValidStratification T rank₁) (h₂ : ValidStratification T rank₂)
    (j : Judg) {Γ : Ctx TSig} (g : Term TSig Γ .hyp) (a : Term TSig Γ .tm) :
    StratLower T mask (rank₁ (.judg j) + 1) j g a ↔
    StratLower T mask (rank₂ (.judg j) + 1) j g a := by
  have h1 := stratLower_stable T rank₁ h₁ mask (rank₁ (.judg j)) j g a
    (rank₁ (.judg j) + 1) (max (rank₁ (.judg j)) (rank₂ (.judg j)) + 1) le_rfl (by omega) (by omega)
  have h2 := stratLower_stable T rank₂ h₂ mask (rank₂ (.judg j)) j g a
    (rank₂ (.judg j) + 1) (max (rank₁ (.judg j)) (rank₂ (.judg j)) + 1) le_rfl (by omega) (by omega)
  exact h1.trans h2.symm

/-! ### Exact Transitive Context-Cone Preservation (`hypLive_cone_adequate`, Pillar 5) -/

/-- Hypothesis stacks whose entries all belong to `AssumedHead T`. -/
inductive StackOnlyAssumed (T : Theory Sg Judg) {Γ : Ctx TSig} : Term TSig Γ .hyp → Prop where
  | nil : StackOnlyAssumed T gHNil
  | cons {j a g} : AssumedHead T (.judg j) → StackOnlyAssumed T g →
      StackOnlyAssumed T (gHCons j a g)

theorem stackOnlyAssumed_weaken {T : Theory Sg Judg} {Γ : Ctx TSig} {g : Term TSig Γ .hyp}
    (h : StackOnlyAssumed T g) : StackOnlyAssumed T (weaken (t := TargetSrt.tm) g) := by
  induction h with
  | nil => exact .nil
  | cons hj _ ih => exact .cons hj ih

theorem stackOnlyAssumed_maskHyp {T : Theory Sg Judg} (mask : DepNode Judg → Prop)
    (u : DepNode Judg) {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (h : StackOnlyAssumed T g) :
    StackOnlyAssumed T (maskHyp mask u g) := by
  classical
  unfold maskHyp
  split_ifs
  · exact h
  · exact .nil

theorem assumedHead_of_hypMem {T : Theory Sg Judg} {Γ : Ctx TSig} {j : Judg}
    {a : Term TSig Γ .tm} {g : Term TSig Γ .hyp}
    (hStk : StackOnlyAssumed T g) (hMem : HypMem j a g) :
    AssumedHead T (.judg j) := by
  induction hMem with
  | here => cases hStk with | cons hj _ => exact hj
  | there _ ih => cases hStk with | cons _ hRest => exact ih hRest

theorem not_bwdCone_step {T : Theory Sg Judg} {u v : DepNode Judg}
    (hNot : ¬ BwdCone T u) (hEdge : CallsEdge T u v) : ¬ BwdCone T v := by
  rintro ⟨a, ha, hPath⟩
  exact hNot ⟨a, ha, .head hEdge hPath⟩

/-- Replace the hypothesis stack inside any `SemGoal` by `g₂`. -/
def SemGoal.withHyp : (goal : SemGoal Sg Judg) →
    (match goal with
     | .premise (Γ := Γ) .. => Term TSig Γ .hyp
     | .each (Γ := Γ) .. => Term TSig Γ .hyp
     | .oneEq (Γ := Γ) .. => Term TSig Γ .hyp
     | .eqEquiv (Γ := Γ) .. => Term TSig Γ .hyp
     | .oneRaw (Γ := Γ) .. => Term TSig Γ .hyp
     | .stepMod (Γ := Γ) .. => Term TSig Γ .hyp
     | .pathMod (Γ := Γ) .. => Term TSig Γ .hyp
     | .judg (Γ := Γ) .. => Term TSig Γ .hyp) → SemGoal Sg Judg
  | .premise env vals _ p, g₂ => .premise env vals g₂ p
  | .each env vals _ coll body, g₂ => .each env vals g₂ coll body
  | .oneEq _ s t, g₂ => .oneEq g₂ s t
  | .eqEquiv _ s t, g₂ => .eqEquiv g₂ s t
  | .oneRaw _ s t, g₂ => .oneRaw g₂ s t
  | .stepMod _ s t, g₂ => .stepMod g₂ s t
  | .pathMod _ s t, g₂ => .pathMod g₂ s t
  | .judg _ j a, g₂ => .judg g₂ j a

/-- Stack irrelevance outside `BwdCone T`: ONE single structural induction on `Derives`! -/
private theorem derives_noBwd_irrel
    {T : Theory Sg Judg} {mask : DepNode Judg → Prop} {L : LowerRel Sg Judg}
    (hL : ∀ j, ¬ BwdCone T (.judg j) → ∀ {Γ} g₁ g₂ a,
      StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ →
      (L j (Γ := Γ) g₁ a ↔ L j (Γ := Γ) g₂ a))
    {goal : SemGoal Sg Judg} (h : Derives T mask L goal) :
    match goal with
    | .premise env vals g₁ p =>
        ∀ g₂, StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ →
          (∀ v, PremisePosMentions p v → ¬ BwdCone T v) →
          (∀ v, PremiseNegMentions p v → ¬ BwdCone T v) →
          (∀ j, PremiseAssumedHead p j → AssumedHead T (.judg j)) →
          Derives T mask L (.premise env vals g₂ p)
    | .each env vals g₁ coll body =>
        ∀ g₂, StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ →
          (∀ v, PremisePosMentions body v → ¬ BwdCone T v) →
          (∀ v, PremiseNegMentions body v → ¬ BwdCone T v) →
          (∀ j, PremiseAssumedHead body j → AssumedHead T (.judg j)) →
          Derives T mask L (.each env vals g₂ coll body)
    | .oneEq g₁ s t =>
        ∀ g₂, StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ → ¬ BwdCone T .eqStep →
          Derives T mask L (.oneEq g₂ s t)
    | .eqEquiv g₁ s t =>
        ∀ g₂, StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ → ¬ BwdCone T .eqStep →
          Derives T mask L (.eqEquiv g₂ s t)
    | .oneRaw g₁ s t =>
        ∀ g₂, StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ → ¬ BwdCone T .rewriteStep →
          Derives T mask L (.oneRaw g₂ s t)
    | .stepMod g₁ s t =>
        ∀ g₂, StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ → ¬ BwdCone T .rewriteStep →
          Derives T mask L (.stepMod g₂ s t)
    | .pathMod g₁ s t =>
        ∀ g₂, StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ → ¬ BwdCone T .rewriteStep →
          Derives T mask L (.pathMod g₂ s t)
    | .judg g₁ j a =>
        ∀ g₂, StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ → ¬ BwdCone T (.judg j) →
          Derives T mask L (.judg g₂ j a) := by
  induction h with
  | pOk => intro _ _ _ _ _ _; exact .pOk
  | pEq hEq _ ih => intro g₂ hS1 hS2 hP hN hA; exact .pEq hEq (ih g₂ hS1 hS2 hP hN hA)
  | pEquiv _ _ ih1 ih2 =>
      intro g₂ hS1 hS2 hP hN hA
      exact .pEquiv
        (ih1 (maskHyp mask .eqStep g₂) (stackOnlyAssumed_maskHyp mask .eqStep hS1)
          (stackOnlyAssumed_maskHyp mask .eqStep hS2) (hP .eqStep (.inl rfl)))
        (ih2 g₂ hS1 hS2 (fun v hv => hP v (.inr hv)) hN hA)
  | pStep _ _ ih1 ih2 =>
      intro g₂ hS1 hS2 hP hN hA
      exact .pStep
        (ih1 (maskHyp mask .rewriteStep g₂) (stackOnlyAssumed_maskHyp mask .rewriteStep hS1)
          (stackOnlyAssumed_maskHyp mask .rewriteStep hS2) (hP .rewriteStep (.inl rfl)))
        (ih2 g₂ hS1 hS2 (fun v hv => hP v (.inr (.inr hv))) hN hA)
  | pStepBind _ _ ih1 ih2 =>
      intro g₂ hS1 hS2 hP hN hA
      exact .pStepBind
        (ih1 (maskHyp mask .rewriteStep g₂) (stackOnlyAssumed_maskHyp mask .rewriteStep hS1)
          (stackOnlyAssumed_maskHyp mask .rewriteStep hS2) (hP .rewriteStep (.inl rfl)))
        (ih2 g₂ hS1 hS2 (fun v hv => hP v (.inr (.inr hv))) hN hA)
  | pPath _ _ ih1 ih2 =>
      intro g₂ hS1 hS2 hP hN hA
      exact .pPath
        (ih1 (maskHyp mask .rewriteStep g₂) (stackOnlyAssumed_maskHyp mask .rewriteStep hS1)
          (stackOnlyAssumed_maskHyp mask .rewriteStep hS2) (hP .rewriteStep (.inl rfl)))
        (ih2 g₂ hS1 hS2 (fun v hv => hP v (.inr (.inr hv))) hN hA)
  | pJudg _ _ ih1 ih2 =>
      intro g₂ hS1 hS2 hP hN hA
      exact .pJudg
        (ih1 (maskHyp mask (.judg _) g₂) (stackOnlyAssumed_maskHyp mask (.judg _) hS1)
          (stackOnlyAssumed_maskHyp mask (.judg _) hS2) (hP (.judg _) (.inl rfl)))
        (ih2 g₂ hS1 hS2 (fun v hv => hP v (.inr hv)) hN hA)
  | pEach _ _ ih1 ih2 =>
      intro g₂ hS1 hS2 hP hN hA
      exact .pEach
        (ih1 g₂ hS1 hS2 (fun v hv => hP v (.inl hv)) (fun v hv => hN v (.inl hv)) (fun j hj => hA j (.inl hj)))
        (ih2 g₂ hS1 hS2 (fun v hv => hP v (.inr hv)) (fun v hv => hN v (.inr hv)) (fun j hj => hA j (.inr hj)))
  | pAssuming _ _ ih1 ih2 =>
      intro g₂ hS1 hS2 hP hN hA
      have hjAss : AssumedHead T (.judg _) := hA _ (.inl rfl)
      exact .pAssuming
        (ih1 (gHCons _ _ g₂) (.cons hjAss hS1) (.cons hjAss hS2)
          (fun v hv => hP v (.inl hv)) (fun v hv => hN v (.inl hv)) (fun j hj => hA j (.inr (.inl hj))))
        (ih2 g₂ hS1 hS2
          (fun v hv => hP v (.inr hv)) (fun v hv => hN v (.inr hv)) (fun j hj => hA j (.inr (.inr hj))))
  | pAbsent hAbs _ ih =>
      intro g₂ hS1 hS2 hP hN hA
      exact .pAbsent
        (fun hL2 => hAbs ((hL _ (hN (.judg _) (.inl rfl))
          (maskHyp mask (.judg _) _) (maskHyp mask (.judg _) g₂) _
          (stackOnlyAssumed_maskHyp mask (.judg _) hS1)
          (stackOnlyAssumed_maskHyp mask (.judg _) hS2)).mpr hL2))
        (ih g₂ hS1 hS2 hP (fun v hv => hN v (.inr hv)) hA)
  | eNil => intro _ _ _ _ _ _; exact .eNil
  | eCons _ _ ih1 ih2 =>
      intro g₂ hS1 hS2 hP hN hA
      exact .eCons (ih1 g₂ hS1 hS2 hP hN hA) (ih2 g₂ hS1 hS2 hP hN hA)
  | eqFwd eq hMem env _ ih =>
      intro g₂ hS1 hS2 hNo
      exact .eqFwd eq hMem env (ih (maskHyp mask .eqStep g₂)
        (stackOnlyAssumed_maskHyp mask .eqStep hS1) (stackOnlyAssumed_maskHyp mask .eqStep hS2)
        (fun v hv => not_bwdCone_step hNo (.inl ⟨eq, hMem, hv⟩))
        (fun v hv => not_bwdCone_step hNo (.inr ⟨eq, hMem, hv⟩))
        (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩)))
  | eqRev eq hMem env _ ih =>
      intro g₂ hS1 hS2 hNo
      exact .eqRev eq hMem env (ih (maskHyp mask .eqStep g₂)
        (stackOnlyAssumed_maskHyp mask .eqStep hS1) (stackOnlyAssumed_maskHyp mask .eqStep hS2)
        (fun v hv => not_bwdCone_step hNo (.inl ⟨eq, hMem, hv⟩))
        (fun v hv => not_bwdCone_step hNo (.inr ⟨eq, hMem, hv⟩))
        (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩)))
  | eqCongUnary u _ ih => intro g₂ hS1 hS2 hNo; exact .eqCongUnary u (ih g₂ hS1 hS2 hNo)
  | eqCongBinL b _ ih => intro g₂ hS1 hS2 hNo; exact .eqCongBinL b (ih g₂ hS1 hS2 hNo)
  | eqCongBinR b _ ih => intro g₂ hS1 hS2 hNo; exact .eqCongBinR b (ih g₂ hS1 hS2 hNo)
  | eqCongBinder l _ ih =>
      intro g₂ hS1 hS2 hNo
      exact .eqCongBinder l (ih (weaken g₂) (stackOnlyAssumed_weaken hS1) (stackOnlyAssumed_weaken hS2) hNo)
  | eqCongBindBinL bb _ ih => intro g₂ hS1 hS2 hNo; exact .eqCongBindBinL bb (ih g₂ hS1 hS2 hNo)
  | eqCongBindBinR bb _ ih =>
      intro g₂ hS1 hS2 hNo
      exact .eqCongBindBinR bb (ih (weaken g₂) (stackOnlyAssumed_weaken hS1) (stackOnlyAssumed_weaken hS2) hNo)
  | eqCongCConsHd _ ih => intro g₂ hS1 hS2 hNo; exact .eqCongCConsHd (ih g₂ hS1 hS2 hNo)
  | eqCongCConsTl _ ih => intro g₂ hS1 hS2 hNo; exact .eqCongCConsTl (ih g₂ hS1 hS2 hNo)
  | eqRefl _ => intro _ _ _ _; exact .eqRefl _
  | eqStep _ _ ih1 ih2 => intro g₂ hS1 hS2 hNo; exact .eqStep (ih1 g₂ hS1 hS2 hNo) (ih2 g₂ hS1 hS2 hNo)
  | rwRule rw hMem env _ ih =>
      intro g₂ hS1 hS2 hNo
      exact .rwRule rw hMem env (ih (maskHyp mask .rewriteStep g₂)
        (stackOnlyAssumed_maskHyp mask .rewriteStep hS1) (stackOnlyAssumed_maskHyp mask .rewriteStep hS2)
        (fun v hv => not_bwdCone_step hNo (.inl (.inr ⟨rw, hMem, hv⟩)))
        (fun v hv => not_bwdCone_step hNo (.inr ⟨rw, hMem, hv⟩))
        (fun j hj => .inr (.inl ⟨rw, hMem, hj⟩)))
  | rwCongUnary u _ ih => intro g₂ hS1 hS2 hNo; exact .rwCongUnary u (ih g₂ hS1 hS2 hNo)
  | rwCongBinL b _ ih => intro g₂ hS1 hS2 hNo; exact .rwCongBinL b (ih g₂ hS1 hS2 hNo)
  | rwCongBinR b _ ih => intro g₂ hS1 hS2 hNo; exact .rwCongBinR b (ih g₂ hS1 hS2 hNo)
  | rwCongBinder l _ ih =>
      intro g₂ hS1 hS2 hNo
      exact .rwCongBinder l (ih (weaken g₂) (stackOnlyAssumed_weaken hS1) (stackOnlyAssumed_weaken hS2) hNo)
  | rwCongBindBinL bb _ ih => intro g₂ hS1 hS2 hNo; exact .rwCongBindBinL bb (ih g₂ hS1 hS2 hNo)
  | rwCongBindBinR bb _ ih =>
      intro g₂ hS1 hS2 hNo
      exact .rwCongBindBinR bb (ih (weaken g₂) (stackOnlyAssumed_weaken hS1) (stackOnlyAssumed_weaken hS2) hNo)
  | rwCongCConsHd _ ih => intro g₂ hS1 hS2 hNo; exact .rwCongCConsHd (ih g₂ hS1 hS2 hNo)
  | rwCongCConsTl _ ih => intro g₂ hS1 hS2 hNo; exact .rwCongCConsTl (ih g₂ hS1 hS2 hNo)
  | stepModMk _ _ _ ih1 ih2 ih3 =>
      intro g₂ hS1 hS2 hNo
      have hNoEq : ¬ BwdCone T .eqStep := not_bwdCone_step hNo (.inl (.inl rfl))
      exact .stepModMk
        (ih1 (maskHyp mask .eqStep g₂) (stackOnlyAssumed_maskHyp mask .eqStep hS1)
          (stackOnlyAssumed_maskHyp mask .eqStep hS2) hNoEq)
        (ih2 g₂ hS1 hS2 hNo)
        (ih3 (maskHyp mask .eqStep g₂) (stackOnlyAssumed_maskHyp mask .eqStep hS1)
          (stackOnlyAssumed_maskHyp mask .eqStep hS2) hNoEq)
  | pathRefl _ => intro _ _ _ _; exact .pathRefl _
  | pathStep _ _ ih1 ih2 => intro g₂ hS1 hS2 hNo; exact .pathStep (ih1 g₂ hS1 hS2 hNo) (ih2 g₂ hS1 hS2 hNo)
  | jHyp hM =>
      intro _ hS1 _ hNo
      exfalso
      exact hNo ⟨.judg _, assumedHead_of_hypMem (stackOnlyAssumed_maskHyp mask (.judg _) hS1) hM, .refl⟩
  | jInf inf hMem env _ ih =>
      intro g₂ hS1 hS2 hNo
      exact .jInf inf hMem env (ih (maskHyp mask (.judg inf.head) g₂)
        (stackOnlyAssumed_maskHyp mask (.judg inf.head) hS1)
        (stackOnlyAssumed_maskHyp mask (.judg inf.head) hS2)
        (fun v hv => not_bwdCone_step hNo (.inl ⟨inf, hMem, rfl, hv⟩))
        (fun v hv => not_bwdCone_step hNo (.inr ⟨inf, hMem, rfl, hv⟩))
        (fun j' hj' => .inl ⟨inf, hMem, hj'⟩))

theorem stratLower_noBwd_irrel (T : Theory Sg Judg) (mask : DepNode Judg → Prop) :
    ∀ k j, ¬ BwdCone T (.judg j) → ∀ {Γ} g₁ g₂ a,
      StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ →
      (StratLower T mask k j (Γ := Γ) g₁ a ↔ StratLower T mask k j (Γ := Γ) g₂ a) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _; exact Iff.rfl
  | succ k ih =>
      intro j hNo Γ g₁ g₂ a hS1 hS2
      exact ⟨fun h => derives_noBwd_irrel ih h g₂ hS1 hS2 hNo,
             fun h => derives_noBwd_irrel ih h g₁ hS2 hS1 hNo⟩

private theorem maskHyp_full {u : DepNode Judg} {Γ : Ctx TSig} (g : Term TSig Γ .hyp) :
    maskHyp (fun _ : DepNode Judg => True) u g = g := by
  classical simp [maskHyp]

private theorem maskHyp_nil (mask : DepNode Judg → Prop) (u : DepNode Judg) {Γ : Ctx TSig} :
    maskHyp mask u (gHNil (Sg := Sg) (Judg := Judg) (Γ := Γ)) = gHNil := by
  classical unfold maskHyp; split_ifs <;> rfl

private theorem maskHyp_idem (mask : DepNode Judg → Prop) (u : DepNode Judg)
    {Γ : Ctx TSig} (g : Term TSig Γ .hyp) :
    maskHyp mask u (maskHyp mask u g) = maskHyp mask u g := by
  classical unfold maskHyp; split_ifs <;> rfl

private theorem maskHyp_of_cone {T : Theory Sg Judg} {u : DepNode Judg} {Γ : Ctx TSig}
    {g : Term TSig Γ .hyp} (hFwd : ¬ FwdCone T u → g = gHNil) (hBwd : BwdCone T u) :
    maskHyp (hypLive T) u g = g := by
  classical
  unfold maskHyp
  by_cases hF : FwdCone T u
  · have hLive : hypLive T u := ⟨hF, hBwd⟩; simp [hLive]
  · rw [hFwd hF]; split_ifs <;> rfl

private theorem fwdCone_weaken {T : Theory Sg Judg} {u : DepNode Judg} {Γ : Ctx TSig}
    {g : Term TSig Γ .hyp} (hFwd : ¬ FwdCone T u → g = gHNil) :
    ¬ FwdCone T u → weaken (t := TargetSrt.tm) g = gHNil := by
  intro hNot; rw [hFwd hNot]; rfl

/-- Single structural induction proving Forward Cone Preservation (Full → Pruned `hypLive T`). -/
private theorem derives_cone_fwd
    {T : Theory Sg Judg} {LF LP : LowerRel Sg Judg}
    (hLNoBwdP : ∀ j, ¬ BwdCone T (.judg j) → ∀ {Γ} g₁ g₂ a,
      StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ →
      (LP j (Γ := Γ) g₁ a ↔ LP j (Γ := Γ) g₂ a))
    (hL : ∀ j {Γ} g a, StackOnlyAssumed T g → (¬ FwdCone T (.judg j) → g = gHNil) →
      (LF j (Γ := Γ) g a ↔ LP j (Γ := Γ) (maskHyp (hypLive T) (.judg j) g) a))
    {goal : SemGoal Sg Judg} (h : Derives T (fun _ => True) LF goal) :
    match goal with
    | .premise env vals g p =>
        StackOnlyAssumed T g →
        (∀ v, PremisePosMentions p v → ¬ FwdCone T v → g = gHNil) →
        (∀ v, PremiseNegMentions p v → ¬ FwdCone T v → g = gHNil) →
        (PremiseHasAssuming p → ∀ v, (PremisePosMentions p v ∨ PremiseNegMentions p v) → FwdCone T v) →
        (∀ j, PremiseAssumedHead p j → AssumedHead T (.judg j)) →
        Derives T (hypLive T) LP (.premise env vals g p)
    | .each env vals g coll body =>
        StackOnlyAssumed T g →
        (∀ v, PremisePosMentions body v → ¬ FwdCone T v → g = gHNil) →
        (∀ v, PremiseNegMentions body v → ¬ FwdCone T v → g = gHNil) →
        (PremiseHasAssuming body → ∀ v, (PremisePosMentions body v ∨ PremiseNegMentions body v) → FwdCone T v) →
        (∀ j, PremiseAssumedHead body j → AssumedHead T (.judg j)) →
        Derives T (hypLive T) LP (.each env vals g coll body)
    | .oneEq g s t =>
        StackOnlyAssumed T g → (¬ FwdCone T .eqStep → g = gHNil) →
        Derives T (hypLive T) LP (.oneEq (maskHyp (hypLive T) .eqStep g) s t)
    | .eqEquiv g s t =>
        StackOnlyAssumed T g → (¬ FwdCone T .eqStep → g = gHNil) →
        Derives T (hypLive T) LP (.eqEquiv (maskHyp (hypLive T) .eqStep g) s t)
    | .oneRaw g s t =>
        StackOnlyAssumed T g → (¬ FwdCone T .rewriteStep → g = gHNil) →
        Derives T (hypLive T) LP (.oneRaw (maskHyp (hypLive T) .rewriteStep g) s t)
    | .stepMod g s t =>
        StackOnlyAssumed T g → (¬ FwdCone T .rewriteStep → g = gHNil) →
        Derives T (hypLive T) LP (.stepMod (maskHyp (hypLive T) .rewriteStep g) s t)
    | .pathMod g s t =>
        StackOnlyAssumed T g → (¬ FwdCone T .rewriteStep → g = gHNil) →
        Derives T (hypLive T) LP (.pathMod (maskHyp (hypLive T) .rewriteStep g) s t)
    | .judg g j a =>
        StackOnlyAssumed T g → (¬ FwdCone T (.judg j) → g = gHNil) →
        Derives T (hypLive T) LP (.judg (maskHyp (hypLive T) (.judg j) g) j a) := by
  induction h with
  | pOk => intro _ _ _ _ _; exact .pOk
  | pEq hEq _ ih => intro hStk hPF hNF hAS hAH; exact .pEq hEq (ih hStk hPF hNF hAS hAH)
  | pEquiv _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      have h1 := ih1 (by rw [maskHyp_full]; exact hStk) (by rw [maskHyp_full]; exact hPF .eqStep (.inl rfl))
      rw [maskHyp_full] at h1
      exact .pEquiv h1
        (ih2 hStk (fun v hv => hPF v (.inr hv)) hNF (fun hA v hv => hAS hA v (hv.imp Or.inr id)) hAH)
  | pStep _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      have h1 := ih1 (by rw [maskHyp_full]; exact hStk) (by rw [maskHyp_full]; exact hPF .rewriteStep (.inl rfl))
      rw [maskHyp_full] at h1
      exact .pStep h1
        (ih2 hStk (fun v hv => hPF v (.inr (.inr hv))) hNF
          (fun hA v hv => hAS hA v (hv.imp (fun x => .inr (.inr x)) id)) hAH)
  | pStepBind _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      have h1 := ih1 (by rw [maskHyp_full]; exact hStk) (by rw [maskHyp_full]; exact hPF .rewriteStep (.inl rfl))
      rw [maskHyp_full] at h1
      exact .pStepBind h1
        (ih2 hStk (fun v hv => hPF v (.inr (.inr hv))) hNF
          (fun hA v hv => hAS hA v (hv.imp (fun x => .inr (.inr x)) id)) hAH)
  | pPath _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      have h1 := ih1 (by rw [maskHyp_full]; exact hStk) (by rw [maskHyp_full]; exact hPF .rewriteStep (.inl rfl))
      rw [maskHyp_full] at h1
      exact .pPath h1
        (ih2 hStk (fun v hv => hPF v (.inr (.inr hv))) hNF
          (fun hA v hv => hAS hA v (hv.imp (fun x => .inr (.inr x)) id)) hAH)
  | pJudg _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      have h1 := ih1 (by rw [maskHyp_full]; exact hStk) (by rw [maskHyp_full]; exact hPF (.judg _) (.inl rfl))
      rw [maskHyp_full] at h1
      exact .pJudg h1
        (ih2 hStk (fun v hv => hPF v (.inr hv)) hNF (fun hA v hv => hAS hA v (hv.imp Or.inr id)) hAH)
  | pEach _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      exact .pEach
        (ih1 hStk (fun v hv => hPF v (.inl hv)) (fun v hv => hNF v (.inl hv))
          (fun hA v hv => hAS (.inl hA) v (hv.imp Or.inl Or.inl)) (fun j hj => hAH j (.inl hj)))
        (ih2 hStk (fun v hv => hPF v (.inr hv)) (fun v hv => hNF v (.inr hv))
          (fun hA v hv => hAS (.inr hA) v (hv.imp Or.inr Or.inr)) (fun j hj => hAH j (.inr hj)))
  | pAssuming _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      have hjAss : AssumedHead T (.judg _) := hAH _ (.inl rfl)
      exact .pAssuming
        (ih1 (.cons hjAss hStk)
          (fun v hv hNot => absurd (hAS trivial v (.inl (.inl hv))) hNot)
          (fun v hv hNot => absurd (hAS trivial v (.inr (.inl hv))) hNot)
          (fun _ v hv => hAS trivial v (hv.imp Or.inl Or.inl))
          (fun j hj => hAH j (.inr (.inl hj))))
        (ih2 hStk
          (fun v hv => hPF v (.inr hv)) (fun v hv => hNF v (.inr hv))
          (fun _ v hv => hAS trivial v (hv.imp Or.inr Or.inr))
          (fun j hj => hAH j (.inr (.inr hj))))
  | pAbsent hAbs _ ih =>
      intro hStk hPF hNF hAS hAH
      rw [maskHyp_full] at hAbs
      exact .pAbsent
        (fun hLP => hAbs ((hL _ _ _ hStk (hNF (.judg _) (.inl rfl))).mpr hLP))
        (ih hStk hPF (fun v hv => hNF v (.inr hv)) (fun hA v hv => hAS hA v (hv.imp id Or.inr)) hAH)
  | eNil => intro _ _ _ _ _; exact .eNil
  | eCons _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      exact .eCons (ih1 hStk hPF hNF hAS hAH) (ih2 hStk hPF hNF hAS hAH)
  | eqFwd eq hMem env _ ih =>
      intro hStk hFwd
      have hP : Derives T (hypLive T) LP (.premise env Fin.elim0 _ eq.premises) :=
        ih (by rw [maskHyp_full]; exact hStk)
          (fun v hv hNot => by rw [maskHyp_full]; exact hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl ⟨eq, hMem, hv⟩)⟩))
          (fun v hv hNot => by rw [maskHyp_full]; exact hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inr ⟨eq, hMem, hv⟩)⟩))
          (fun hA v hv => ⟨.eqStep, ⟨eq, hMem, hA⟩, .single (hv.imp (fun x => ⟨eq, hMem, x⟩) (fun x => ⟨eq, hMem, x⟩))⟩)
          (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩))
      rw [maskHyp_full] at hP
      refine .eqFwd eq hMem env ?_
      rw [maskHyp_idem]
      by_cases hBwd : BwdCone T .eqStep
      · rw [maskHyp_of_cone hFwd hBwd]; exact hP
      · exact derives_noBwd_irrel hLNoBwdP hP (maskHyp (hypLive T) .eqStep _)
          hStk (stackOnlyAssumed_maskHyp (hypLive T) .eqStep hStk)
          (fun v hv => not_bwdCone_step hBwd (.inl ⟨eq, hMem, hv⟩))
          (fun v hv => not_bwdCone_step hBwd (.inr ⟨eq, hMem, hv⟩))
          (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩))
  | eqRev eq hMem env _ ih =>
      intro hStk hFwd
      have hP : Derives T (hypLive T) LP (.premise env Fin.elim0 _ eq.premises) :=
        ih (by rw [maskHyp_full]; exact hStk)
          (fun v hv hNot => by rw [maskHyp_full]; exact hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl ⟨eq, hMem, hv⟩)⟩))
          (fun v hv hNot => by rw [maskHyp_full]; exact hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inr ⟨eq, hMem, hv⟩)⟩))
          (fun hA v hv => ⟨.eqStep, ⟨eq, hMem, hA⟩, .single (hv.imp (fun x => ⟨eq, hMem, x⟩) (fun x => ⟨eq, hMem, x⟩))⟩)
          (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩))
      rw [maskHyp_full] at hP
      refine .eqRev eq hMem env ?_
      rw [maskHyp_idem]
      by_cases hBwd : BwdCone T .eqStep
      · rw [maskHyp_of_cone hFwd hBwd]; exact hP
      · exact derives_noBwd_irrel hLNoBwdP hP (maskHyp (hypLive T) .eqStep _)
          hStk (stackOnlyAssumed_maskHyp (hypLive T) .eqStep hStk)
          (fun v hv => not_bwdCone_step hBwd (.inl ⟨eq, hMem, hv⟩))
          (fun v hv => not_bwdCone_step hBwd (.inr ⟨eq, hMem, hv⟩))
          (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩))
  | eqCongUnary u _ ih => intro hStk hFwd; exact .eqCongUnary u (ih hStk hFwd)
  | eqCongBinL b _ ih => intro hStk hFwd; exact .eqCongBinL b (ih hStk hFwd)
  | eqCongBinR b _ ih => intro hStk hFwd; exact .eqCongBinR b (ih hStk hFwd)
  | eqCongBinder l _ ih =>
      intro hStk hFwd
      have h1 := ih (stackOnlyAssumed_weaken hStk) (fwdCone_weaken hFwd)
      rw [← weaken_maskHyp] at h1; exact .eqCongBinder l h1
  | eqCongBindBinL bb _ ih => intro hStk hFwd; exact .eqCongBindBinL bb (ih hStk hFwd)
  | eqCongBindBinR bb _ ih =>
      intro hStk hFwd
      have h1 := ih (stackOnlyAssumed_weaken hStk) (fwdCone_weaken hFwd)
      rw [← weaken_maskHyp] at h1; exact .eqCongBindBinR bb h1
  | eqCongCConsHd _ ih => intro hStk hFwd; exact .eqCongCConsHd (ih hStk hFwd)
  | eqCongCConsTl _ ih => intro hStk hFwd; exact .eqCongCConsTl (ih hStk hFwd)
  | eqRefl _ => intro _ _; exact .eqRefl _
  | eqStep _ _ ih1 ih2 => intro hStk hFwd; exact .eqStep (ih1 hStk hFwd) (ih2 hStk hFwd)
  | rwRule rw hMem env _ ih =>
      intro hStk hFwd
      have hP : Derives T (hypLive T) LP (.premise env Fin.elim0 _ rw.premises) :=
        ih (by rw [maskHyp_full]; exact hStk)
          (fun v hv hNot => by rw [maskHyp_full]; exact hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl (.inr ⟨rw, hMem, hv⟩))⟩))
          (fun v hv hNot => by rw [maskHyp_full]; exact hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inr ⟨rw, hMem, hv⟩)⟩))
          (fun hA v hv => ⟨.rewriteStep, ⟨rw, hMem, hA⟩, .single (hv.imp (fun x => .inr ⟨rw, hMem, x⟩) (fun x => ⟨rw, hMem, x⟩))⟩)
          (fun j hj => .inr (.inl ⟨rw, hMem, hj⟩))
      rw [maskHyp_full] at hP
      refine .rwRule rw hMem env ?_
      rw [maskHyp_idem]
      by_cases hBwd : BwdCone T .rewriteStep
      · rw [maskHyp_of_cone hFwd hBwd]; exact hP
      · exact derives_noBwd_irrel hLNoBwdP hP (maskHyp (hypLive T) .rewriteStep _)
          hStk (stackOnlyAssumed_maskHyp (hypLive T) .rewriteStep hStk)
          (fun v hv => not_bwdCone_step hBwd (.inl (.inr ⟨rw, hMem, hv⟩)))
          (fun v hv => not_bwdCone_step hBwd (.inr ⟨rw, hMem, hv⟩))
          (fun j hj => .inr (.inl ⟨rw, hMem, hj⟩))
  | rwCongUnary u _ ih => intro hStk hFwd; exact .rwCongUnary u (ih hStk hFwd)
  | rwCongBinL b _ ih => intro hStk hFwd; exact .rwCongBinL b (ih hStk hFwd)
  | rwCongBinR b _ ih => intro hStk hFwd; exact .rwCongBinR b (ih hStk hFwd)
  | rwCongBinder l _ ih =>
      intro hStk hFwd
      have h1 := ih (stackOnlyAssumed_weaken hStk) (fwdCone_weaken hFwd)
      rw [← weaken_maskHyp] at h1; exact .rwCongBinder l h1
  | rwCongBindBinL bb _ ih => intro hStk hFwd; exact .rwCongBindBinL bb (ih hStk hFwd)
  | rwCongBindBinR bb _ ih =>
      intro hStk hFwd
      have h1 := ih (stackOnlyAssumed_weaken hStk) (fwdCone_weaken hFwd)
      rw [← weaken_maskHyp] at h1; exact .rwCongBindBinR bb h1
  | rwCongCConsHd _ ih => intro hStk hFwd; exact .rwCongCConsHd (ih hStk hFwd)
  | rwCongCConsTl _ ih => intro hStk hFwd; exact .rwCongCConsTl (ih hStk hFwd)
  | stepModMk _ _ _ ih1 ih2 ih3 =>
      intro hStk hFwd
      have hFwdEq : ∀ {Γ : Ctx TSig} (g : Term TSig Γ .hyp), (¬ FwdCone T .rewriteStep → g = gHNil) →
          (¬ FwdCone T .eqStep → g = gHNil) :=
        fun _ hF hNot => hF (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl (.inl rfl))⟩)
      have hMaskEq : ∀ {Γ : Ctx TSig} (g : Term TSig Γ .hyp), (¬ FwdCone T .rewriteStep → g = gHNil) →
          maskHyp (hypLive T) .eqStep (maskHyp (hypLive T) .rewriteStep g) =
          maskHyp (hypLive T) .eqStep g := by
        intro Γ g hF
        classical
        unfold maskHyp
        by_cases hE : hypLive T .eqStep
        · by_cases hFR : FwdCone T .rewriteStep
          · have hBwdR : BwdCone T .rewriteStep := by
              obtain ⟨a, ha, hp⟩ := hE.2; exact ⟨a, ha, .head (.inl (.inl rfl)) hp⟩
            have hR : hypLive T .rewriteStep := ⟨hFR, hBwdR⟩
            simp [hE, hR]
          · rw [hF hFR]; split_ifs <;> rfl
        · simp [hE]
      refine .stepModMk ?_ (ih2 hStk hFwd) ?_
      · rw [hMaskEq _ hFwd]
        have h1 := ih1 (by rw [maskHyp_full]; exact hStk) (by rw [maskHyp_full]; exact hFwdEq _ hFwd)
        rwa [maskHyp_full] at h1
      · rw [hMaskEq _ hFwd]
        have h3 := ih3 (by rw [maskHyp_full]; exact hStk) (by rw [maskHyp_full]; exact hFwdEq _ hFwd)
        rwa [maskHyp_full] at h3
  | pathRefl _ => intro _ _; exact .pathRefl _
  | pathStep _ _ ih1 ih2 => intro hStk hFwd; exact .pathStep (ih1 hStk hFwd) (ih2 hStk hFwd)
  | jHyp hM =>
      intro hStk hFwd
      rw [maskHyp_full] at hM
      have hBwd : BwdCone T (.judg _) := ⟨.judg _, assumedHead_of_hypMem hStk hM, .refl⟩
      refine .jHyp ?_
      rw [maskHyp_idem, maskHyp_of_cone hFwd hBwd]
      exact hM
  | jInf inf hMem env _ ih =>
      intro hStk hFwd
      have hP : Derives T (hypLive T) LP (.premise env Fin.elim0 _ inf.premises) :=
        ih (by rw [maskHyp_full]; exact hStk)
          (fun v hv hNot => by rw [maskHyp_full]; exact hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl ⟨inf, hMem, rfl, hv⟩)⟩))
          (fun v hv hNot => by rw [maskHyp_full]; exact hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inr ⟨inf, hMem, rfl, hv⟩)⟩))
          (fun hA v hv => ⟨.judg inf.head, ⟨inf, hMem, rfl, hA⟩, .single (hv.imp (fun x => ⟨inf, hMem, rfl, x⟩) (fun x => ⟨inf, hMem, rfl, x⟩))⟩)
          (fun j' hj' => .inl ⟨inf, hMem, hj'⟩)
      rw [maskHyp_full] at hP
      refine .jInf inf hMem env ?_
      rw [maskHyp_idem]
      by_cases hBwd : BwdCone T (.judg inf.head)
      · rw [maskHyp_of_cone hFwd hBwd]; exact hP
      · exact derives_noBwd_irrel hLNoBwdP hP (maskHyp (hypLive T) (.judg inf.head) _)
          hStk (stackOnlyAssumed_maskHyp (hypLive T) (.judg inf.head) hStk)
          (fun v hv => not_bwdCone_step hBwd (.inl ⟨inf, hMem, rfl, hv⟩))
          (fun v hv => not_bwdCone_step hBwd (.inr ⟨inf, hMem, rfl, hv⟩))
          (fun j' hj' => .inl ⟨inf, hMem, hj'⟩)

/-- Single structural induction proving Backward Cone Preservation (Pruned `hypLive T` → Full). -/
private theorem derives_cone_bwd
    {T : Theory Sg Judg} {LF LP : LowerRel Sg Judg}
    (hLNoBwdF : ∀ j, ¬ BwdCone T (.judg j) → ∀ {Γ} g₁ g₂ a,
      StackOnlyAssumed T g₁ → StackOnlyAssumed T g₂ →
      (LF j (Γ := Γ) g₁ a ↔ LF j (Γ := Γ) g₂ a))
    (hL : ∀ j {Γ} g a, StackOnlyAssumed T g → (¬ FwdCone T (.judg j) → g = gHNil) →
      (LF j (Γ := Γ) g a ↔ LP j (Γ := Γ) (maskHyp (hypLive T) (.judg j) g) a))
    {goal : SemGoal Sg Judg} (h : Derives T (hypLive T) LP goal) :
    match goal with
    | .premise env vals g p =>
        StackOnlyAssumed T g →
        (∀ v, PremisePosMentions p v → ¬ FwdCone T v → g = gHNil) →
        (∀ v, PremiseNegMentions p v → ¬ FwdCone T v → g = gHNil) →
        (PremiseHasAssuming p → ∀ v, (PremisePosMentions p v ∨ PremiseNegMentions p v) → FwdCone T v) →
        (∀ j, PremiseAssumedHead p j → AssumedHead T (.judg j)) →
        Derives T (fun _ => True) LF (.premise env vals g p)
    | .each env vals g coll body =>
        StackOnlyAssumed T g →
        (∀ v, PremisePosMentions body v → ¬ FwdCone T v → g = gHNil) →
        (∀ v, PremiseNegMentions body v → ¬ FwdCone T v → g = gHNil) →
        (PremiseHasAssuming body → ∀ v, (PremisePosMentions body v ∨ PremiseNegMentions body v) → FwdCone T v) →
        (∀ j, PremiseAssumedHead body j → AssumedHead T (.judg j)) →
        Derives T (fun _ => True) LF (.each env vals g coll body)
    | .oneEq g s t =>
        ∀ g₀, g = maskHyp (hypLive T) .eqStep g₀ →
        StackOnlyAssumed T g₀ → (¬ FwdCone T .eqStep → g₀ = gHNil) →
        Derives T (fun _ => True) LF (.oneEq g₀ s t)
    | .eqEquiv g s t =>
        ∀ g₀, g = maskHyp (hypLive T) .eqStep g₀ →
        StackOnlyAssumed T g₀ → (¬ FwdCone T .eqStep → g₀ = gHNil) →
        Derives T (fun _ => True) LF (.eqEquiv g₀ s t)
    | .oneRaw g s t =>
        ∀ g₀, g = maskHyp (hypLive T) .rewriteStep g₀ →
        StackOnlyAssumed T g₀ → (¬ FwdCone T .rewriteStep → g₀ = gHNil) →
        Derives T (fun _ => True) LF (.oneRaw g₀ s t)
    | .stepMod g s t =>
        ∀ g₀, g = maskHyp (hypLive T) .rewriteStep g₀ →
        StackOnlyAssumed T g₀ → (¬ FwdCone T .rewriteStep → g₀ = gHNil) →
        Derives T (fun _ => True) LF (.stepMod g₀ s t)
    | .pathMod g s t =>
        ∀ g₀, g = maskHyp (hypLive T) .rewriteStep g₀ →
        StackOnlyAssumed T g₀ → (¬ FwdCone T .rewriteStep → g₀ = gHNil) →
        Derives T (fun _ => True) LF (.pathMod g₀ s t)
    | .judg g j a =>
        ∀ g₀, g = maskHyp (hypLive T) (.judg j) g₀ →
        StackOnlyAssumed T g₀ → (¬ FwdCone T (.judg j) → g₀ = gHNil) →
        Derives T (fun _ => True) LF (.judg g₀ j a) := by
  induction h with
  | pOk => intro _ _ _ _ _; exact .pOk
  | pEq hEq _ ih => intro hStk hPF hNF hAS hAH; exact .pEq hEq (ih hStk hPF hNF hAS hAH)
  | pEquiv _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      refine .pEquiv ?_ (ih2 hStk (fun v hv => hPF v (.inr hv)) hNF (fun hA v hv => hAS hA v (hv.imp Or.inr id)) hAH)
      rw [maskHyp_full]; exact ih1 _ rfl hStk (hPF .eqStep (.inl rfl))
  | pStep _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      refine .pStep ?_ (ih2 hStk (fun v hv => hPF v (.inr (.inr hv))) hNF
        (fun hA v hv => hAS hA v (hv.imp (fun x => .inr (.inr x)) id)) hAH)
      rw [maskHyp_full]; exact ih1 _ rfl hStk (hPF .rewriteStep (.inl rfl))
  | pStepBind _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      refine .pStepBind ?_ (ih2 hStk (fun v hv => hPF v (.inr (.inr hv))) hNF
        (fun hA v hv => hAS hA v (hv.imp (fun x => .inr (.inr x)) id)) hAH)
      rw [maskHyp_full]; exact ih1 _ rfl hStk (hPF .rewriteStep (.inl rfl))
  | pPath _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      refine .pPath ?_ (ih2 hStk (fun v hv => hPF v (.inr (.inr hv))) hNF
        (fun hA v hv => hAS hA v (hv.imp (fun x => .inr (.inr x)) id)) hAH)
      rw [maskHyp_full]; exact ih1 _ rfl hStk (hPF .rewriteStep (.inl rfl))
  | pJudg _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      refine .pJudg ?_ (ih2 hStk (fun v hv => hPF v (.inr hv)) hNF (fun hA v hv => hAS hA v (hv.imp Or.inr id)) hAH)
      rw [maskHyp_full]; exact ih1 _ rfl hStk (hPF (.judg _) (.inl rfl))
  | pEach _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      exact .pEach
        (ih1 hStk (fun v hv => hPF v (.inl hv)) (fun v hv => hNF v (.inl hv))
          (fun hA v hv => hAS (.inl hA) v (hv.imp Or.inl Or.inl)) (fun j hj => hAH j (.inl hj)))
        (ih2 hStk (fun v hv => hPF v (.inr hv)) (fun v hv => hNF v (.inr hv))
          (fun hA v hv => hAS (.inr hA) v (hv.imp Or.inr Or.inr)) (fun j hj => hAH j (.inr hj)))
  | pAssuming _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      have hjAss : AssumedHead T (.judg _) := hAH _ (.inl rfl)
      exact .pAssuming
        (ih1 (.cons hjAss hStk)
          (fun v hv hNot => absurd (hAS trivial v (.inl (.inl hv))) hNot)
          (fun v hv hNot => absurd (hAS trivial v (.inr (.inl hv))) hNot)
          (fun _ v hv => hAS trivial v (hv.imp Or.inl Or.inl))
          (fun j hj => hAH j (.inr (.inl hj))))
        (ih2 hStk
          (fun v hv => hPF v (.inr hv)) (fun v hv => hNF v (.inr hv))
          (fun _ v hv => hAS trivial v (hv.imp Or.inr Or.inr))
          (fun j hj => hAH j (.inr (.inr hj))))
  | pAbsent hAbs _ ih =>
      intro hStk hPF hNF hAS hAH
      refine .pAbsent ?_ (ih hStk hPF (fun v hv => hNF v (.inr hv)) (fun hA v hv => hAS hA v (hv.imp id Or.inr)) hAH)
      rw [maskHyp_full]
      exact fun hLF => hAbs ((hL _ _ _ hStk (hNF (.judg _) (.inl rfl))).mp hLF)
  | eNil => intro _ _ _ _ _; exact .eNil
  | eCons _ _ ih1 ih2 =>
      intro hStk hPF hNF hAS hAH
      exact .eCons (ih1 hStk hPF hNF hAS hAH) (ih2 hStk hPF hNF hAS hAH)
  | eqFwd eq hMem env _ ih =>
      intro g₀ hEq hStk hFwd
      subst hEq
      have hP0 := ih (stackOnlyAssumed_maskHyp (hypLive T) .eqStep (stackOnlyAssumed_maskHyp (hypLive T) .eqStep hStk))
          (fun v hv hNot => by
            have hEq0 : g₀ = gHNil := hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl ⟨eq, hMem, hv⟩)⟩)
            rw [hEq0, maskHyp_nil, maskHyp_nil])
          (fun v hv hNot => by
            have hEq0 : g₀ = gHNil := hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inr ⟨eq, hMem, hv⟩)⟩)
            rw [hEq0, maskHyp_nil, maskHyp_nil])
          (fun hA v hv => ⟨.eqStep, ⟨eq, hMem, hA⟩, .single (hv.imp (fun x => ⟨eq, hMem, x⟩) (fun x => ⟨eq, hMem, x⟩))⟩)
          (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩))
      rw [maskHyp_idem] at hP0
      refine .eqFwd eq hMem env ?_
      rw [maskHyp_full]
      by_cases hBwd : BwdCone T .eqStep
      · rw [maskHyp_of_cone hFwd hBwd] at hP0; exact hP0
      · exact derives_noBwd_irrel hLNoBwdF hP0 g₀ (stackOnlyAssumed_maskHyp (hypLive T) .eqStep hStk) hStk
          (fun v hv => not_bwdCone_step hBwd (.inl ⟨eq, hMem, hv⟩))
          (fun v hv => not_bwdCone_step hBwd (.inr ⟨eq, hMem, hv⟩))
          (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩))
  | eqRev eq hMem env _ ih =>
      intro g₀ hEq hStk hFwd
      subst hEq
      have hP0 := ih (stackOnlyAssumed_maskHyp (hypLive T) .eqStep (stackOnlyAssumed_maskHyp (hypLive T) .eqStep hStk))
          (fun v hv hNot => by
            have hEq0 : g₀ = gHNil := hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl ⟨eq, hMem, hv⟩)⟩)
            rw [hEq0, maskHyp_nil, maskHyp_nil])
          (fun v hv hNot => by
            have hEq0 : g₀ = gHNil := hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inr ⟨eq, hMem, hv⟩)⟩)
            rw [hEq0, maskHyp_nil, maskHyp_nil])
          (fun hA v hv => ⟨.eqStep, ⟨eq, hMem, hA⟩, .single (hv.imp (fun x => ⟨eq, hMem, x⟩) (fun x => ⟨eq, hMem, x⟩))⟩)
          (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩))
      rw [maskHyp_idem] at hP0
      refine .eqRev eq hMem env ?_
      rw [maskHyp_full]
      by_cases hBwd : BwdCone T .eqStep
      · rw [maskHyp_of_cone hFwd hBwd] at hP0; exact hP0
      · exact derives_noBwd_irrel hLNoBwdF hP0 g₀ (stackOnlyAssumed_maskHyp (hypLive T) .eqStep hStk) hStk
          (fun v hv => not_bwdCone_step hBwd (.inl ⟨eq, hMem, hv⟩))
          (fun v hv => not_bwdCone_step hBwd (.inr ⟨eq, hMem, hv⟩))
          (fun j hj => .inr (.inr ⟨eq, hMem, hj⟩))
  | eqCongUnary u _ ih => intro g₀ hEq hStk hFwd; exact .eqCongUnary u (ih g₀ hEq hStk hFwd)
  | eqCongBinL b _ ih => intro g₀ hEq hStk hFwd; exact .eqCongBinL b (ih g₀ hEq hStk hFwd)
  | eqCongBinR b _ ih => intro g₀ hEq hStk hFwd; exact .eqCongBinR b (ih g₀ hEq hStk hFwd)
  | eqCongBinder l _ ih =>
      intro g₀ hEq hStk hFwd
      exact .eqCongBinder l (ih (weaken g₀) (by rw [hEq, weaken_maskHyp]) (stackOnlyAssumed_weaken hStk) (fwdCone_weaken hFwd))
  | eqCongBindBinL bb _ ih => intro g₀ hEq hStk hFwd; exact .eqCongBindBinL bb (ih g₀ hEq hStk hFwd)
  | eqCongBindBinR bb _ ih =>
      intro g₀ hEq hStk hFwd
      exact .eqCongBindBinR bb (ih (weaken g₀) (by rw [hEq, weaken_maskHyp]) (stackOnlyAssumed_weaken hStk) (fwdCone_weaken hFwd))
  | eqCongCConsHd _ ih => intro g₀ hEq hStk hFwd; exact .eqCongCConsHd (ih g₀ hEq hStk hFwd)
  | eqCongCConsTl _ ih => intro g₀ hEq hStk hFwd; exact .eqCongCConsTl (ih g₀ hEq hStk hFwd)
  | eqRefl _ => intro _ _ _ _; exact .eqRefl _
  | eqStep _ _ ih1 ih2 => intro g₀ hEq hStk hFwd; exact .eqStep (ih1 g₀ hEq hStk hFwd) (ih2 g₀ hEq hStk hFwd)
  | rwRule rw hMem env _ ih =>
      intro g₀ hEq hStk hFwd
      subst hEq
      have hP0 := ih (stackOnlyAssumed_maskHyp (hypLive T) .rewriteStep (stackOnlyAssumed_maskHyp (hypLive T) .rewriteStep hStk))
          (fun v hv hNot => by
            have hEq0 : g₀ = gHNil := hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl (.inr ⟨rw, hMem, hv⟩))⟩)
            rw [hEq0, maskHyp_nil, maskHyp_nil])
          (fun v hv hNot => by
            have hEq0 : g₀ = gHNil := hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inr ⟨rw, hMem, hv⟩)⟩)
            rw [hEq0, maskHyp_nil, maskHyp_nil])
          (fun hA v hv => ⟨.rewriteStep, ⟨rw, hMem, hA⟩, .single (hv.imp (fun x => .inr ⟨rw, hMem, x⟩) (fun x => ⟨rw, hMem, x⟩))⟩)
          (fun j hj => .inr (.inl ⟨rw, hMem, hj⟩))
      rw [maskHyp_idem] at hP0
      refine .rwRule rw hMem env ?_
      rw [maskHyp_full]
      by_cases hBwd : BwdCone T .rewriteStep
      · rw [maskHyp_of_cone hFwd hBwd] at hP0; exact hP0
      · exact derives_noBwd_irrel hLNoBwdF hP0 g₀ (stackOnlyAssumed_maskHyp (hypLive T) .rewriteStep hStk) hStk
          (fun v hv => not_bwdCone_step hBwd (.inl (.inr ⟨rw, hMem, hv⟩)))
          (fun v hv => not_bwdCone_step hBwd (.inr ⟨rw, hMem, hv⟩))
          (fun j hj => .inr (.inl ⟨rw, hMem, hj⟩))
  | rwCongUnary u _ ih => intro g₀ hEq hStk hFwd; exact .rwCongUnary u (ih g₀ hEq hStk hFwd)
  | rwCongBinL b _ ih => intro g₀ hEq hStk hFwd; exact .rwCongBinL b (ih g₀ hEq hStk hFwd)
  | rwCongBinR b _ ih => intro g₀ hEq hStk hFwd; exact .rwCongBinR b (ih g₀ hEq hStk hFwd)
  | rwCongBinder l _ ih =>
      intro g₀ hEq hStk hFwd
      exact .rwCongBinder l (ih (weaken g₀) (by rw [hEq, weaken_maskHyp]) (stackOnlyAssumed_weaken hStk) (fwdCone_weaken hFwd))
  | rwCongBindBinL bb _ ih => intro g₀ hEq hStk hFwd; exact .rwCongBindBinL bb (ih g₀ hEq hStk hFwd)
  | rwCongBindBinR bb _ ih =>
      intro g₀ hEq hStk hFwd
      exact .rwCongBindBinR bb (ih (weaken g₀) (by rw [hEq, weaken_maskHyp]) (stackOnlyAssumed_weaken hStk) (fwdCone_weaken hFwd))
  | rwCongCConsHd _ ih => intro g₀ hEq hStk hFwd; exact .rwCongCConsHd (ih g₀ hEq hStk hFwd)
  | rwCongCConsTl _ ih => intro g₀ hEq hStk hFwd; exact .rwCongCConsTl (ih g₀ hEq hStk hFwd)
  | stepModMk _ _ _ ih1 ih2 ih3 =>
      intro g₀ hEq hStk hFwd
      subst hEq
      have hFwdEq : ¬ FwdCone T .eqStep → g₀ = gHNil :=
        fun hNot => hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl (.inl rfl))⟩)
      have hMaskEq : maskHyp (hypLive T) .eqStep (maskHyp (hypLive T) .rewriteStep g₀) =
          maskHyp (hypLive T) .eqStep g₀ := by
        classical
        unfold maskHyp
        by_cases hE : hypLive T .eqStep
        · by_cases hFR : FwdCone T .rewriteStep
          · have hBwdR : BwdCone T .rewriteStep := by
              obtain ⟨a, ha, hp⟩ := hE.2; exact ⟨a, ha, .head (.inl (.inl rfl)) hp⟩
            have hR : hypLive T .rewriteStep := ⟨hFR, hBwdR⟩
            simp [hE, hR]
          · rw [hFwd hFR]; split_ifs <;> rfl
        · simp [hE]
      refine .stepModMk ?_ (ih2 g₀ rfl hStk hFwd) ?_
      · rw [maskHyp_full]; exact ih1 g₀ hMaskEq hStk hFwdEq
      · rw [maskHyp_full]; exact ih3 g₀ hMaskEq hStk hFwdEq
  | pathRefl _ => intro _ _ _ _; exact .pathRefl _
  | pathStep _ _ ih1 ih2 => intro g₀ hEq hStk hFwd; exact .pathStep (ih1 g₀ hEq hStk hFwd) (ih2 g₀ hEq hStk hFwd)
  | jHyp hM =>
      intro g₀ hEq hStk hFwd
      subst hEq
      rw [maskHyp_idem] at hM
      have hBwd : BwdCone T (.judg _) := ⟨.judg _, assumedHead_of_hypMem (stackOnlyAssumed_maskHyp (hypLive T) (.judg _) hStk) hM, .refl⟩
      rw [maskHyp_of_cone hFwd hBwd] at hM
      refine .jHyp ?_; rw [maskHyp_full]; exact hM
  | jInf inf hMem env _ ih =>
      intro g₀ hEq hStk hFwd
      subst hEq
      have hP0 := ih (stackOnlyAssumed_maskHyp (hypLive T) (.judg inf.head) (stackOnlyAssumed_maskHyp (hypLive T) (.judg inf.head) hStk))
          (fun v hv hNot => by
            have hEq0 : g₀ = gHNil := hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inl ⟨inf, hMem, rfl, hv⟩)⟩)
            rw [hEq0, maskHyp_nil, maskHyp_nil])
          (fun v hv hNot => by
            have hEq0 : g₀ = gHNil := hFwd (fun ⟨sd, hsd, hp⟩ => hNot ⟨sd, hsd, hp.tail (.inr ⟨inf, hMem, rfl, hv⟩)⟩)
            rw [hEq0, maskHyp_nil, maskHyp_nil])
          (fun hA v hv => ⟨.judg inf.head, ⟨inf, hMem, rfl, hA⟩, .single (hv.imp (fun x => ⟨inf, hMem, rfl, x⟩) (fun x => ⟨inf, hMem, rfl, x⟩))⟩)
          (fun j' hj' => .inl ⟨inf, hMem, hj'⟩)
      rw [maskHyp_idem] at hP0
      refine .jInf inf hMem env ?_
      rw [maskHyp_full]
      by_cases hBwd : BwdCone T (.judg inf.head)
      · rw [maskHyp_of_cone hFwd hBwd] at hP0; exact hP0
      · exact derives_noBwd_irrel hLNoBwdF hP0 g₀ (stackOnlyAssumed_maskHyp (hypLive T) (.judg inf.head) hStk) hStk
          (fun v hv => not_bwdCone_step hBwd (.inl ⟨inf, hMem, rfl, hv⟩))
          (fun v hv => not_bwdCone_step hBwd (.inr ⟨inf, hMem, rfl, hv⟩))
          (fun j' hj' => .inl ⟨inf, hMem, hj'⟩)

/-- **Theorem (`hypLive_cone_adequate`, Pillar 5)**: threading the local hypothesis stack
ONLY through declarations inside `hypLive T` (leaving every declaration outside `hypLive T`
completely context-free) is **sound AND complete** at every stratum for mixed theories
combining `assuming`, guarded rewrites, conditional equations, `each`, `step`, `path`,
and stratified `absent`! -/
theorem hypLive_cone_adequate (T : Theory Sg Judg) :
    (∀ k j {Γ} g a, StackOnlyAssumed T g → (¬ FwdCone T (.judg j) → g = gHNil) →
      (StratLower T (fun _ => True) k j (Γ := Γ) g a ↔
       StratLower T (hypLive T) k j (Γ := Γ) (maskHyp (hypLive T) (.judg j) g) a)) ∧
    (∀ k j {Γ} (a : Term TSig Γ .tm),
      (StratLower T (fun _ => True) k j gHNil a ↔ StratLower T (hypLive T) k j gHNil a)) ∧
    (∀ k {Γ} (s t : Term TSig Γ .tm),
      (OneEqStep T (fun _ => True) (StratLower T (fun _ => True) k) gHNil s t ↔
       OneEqStep T (hypLive T) (StratLower T (hypLive T) k) gHNil s t) ∧
      (StepModEq T (fun _ => True) (StratLower T (fun _ => True) k) gHNil s t ↔
       StepModEq T (hypLive T) (StratLower T (hypLive T) k) gHNil s t) ∧
      (PathModEq T (fun _ => True) (StratLower T (fun _ => True) k) gHNil s t ↔
       PathModEq T (hypLive T) (StratLower T (hypLive T) k) gHNil s t)) := by
  have hMain : ∀ k j {Γ} g a, StackOnlyAssumed T g → (¬ FwdCone T (.judg j) → g = gHNil) →
      (StratLower T (fun _ => True) k j (Γ := Γ) g a ↔
       StratLower T (hypLive T) k j (Γ := Γ) (maskHyp (hypLive T) (.judg j) g) a) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _; exact Iff.rfl
    | succ k ih =>
        intro j Γ g a hStk hFwd
        exact ⟨fun h => derives_cone_fwd (stratLower_noBwd_irrel T (hypLive T) k)
            (fun j' Γ' g' a' => ih j' g' a') h hStk hFwd,
          fun h => derives_cone_bwd (stratLower_noBwd_irrel T (fun _ => True) k)
            (fun j' Γ' g' a' => ih j' g' a') h g rfl hStk hFwd⟩
  refine ⟨hMain, fun k j Γ a => ?_, fun k Γ s t => ⟨?_, ?_, ?_⟩⟩
  · simpa [maskHyp_nil] using hMain k j gHNil a .nil (fun _ => rfl)
  · constructor
    · intro h
      have h' := derives_cone_fwd (stratLower_noBwd_irrel T (hypLive T) k)
        (fun j' Γ' g' a' => hMain k j' g' a') h .nil (fun _ => rfl)
      rwa [maskHyp_nil] at h'
    · intro h
      exact derives_cone_bwd (stratLower_noBwd_irrel T (fun _ => True) k)
        (fun j' Γ' g' a' => hMain k j' g' a') h gHNil (maskHyp_nil _ _).symm .nil (fun _ => rfl)
  · constructor
    · intro h
      have h' := derives_cone_fwd (stratLower_noBwd_irrel T (hypLive T) k)
        (fun j' Γ' g' a' => hMain k j' g' a') h .nil (fun _ => rfl)
      rwa [maskHyp_nil] at h'
    · intro h
      exact derives_cone_bwd (stratLower_noBwd_irrel T (fun _ => True) k)
        (fun j' Γ' g' a' => hMain k j' g' a') h gHNil (maskHyp_nil _ _).symm .nil (fun _ => rfl)
  · constructor
    · intro h
      have h' := derives_cone_fwd (stratLower_noBwd_irrel T (hypLive T) k)
        (fun j' Γ' g' a' => hMain k j' g' a') h .nil (fun _ => rfl)
      rwa [maskHyp_nil] at h'
    · intro h
      exact derives_cone_bwd (stratLower_noBwd_irrel T (fun _ => True) k)
        (fun j' Γ' g' a' => hMain k j' g' a') h gHNil (maskHyp_nil _ _).symm .nil (fun _ => rfl)

/-- **Delimited `all`-scope absence bridge**: running a finite lower-stratum search program
`prog` inside `DelimitedControl`'s `all` scope terminates in `RuleSyntax.Transition` with
empty result list `vNil` IF AND ONLY IF `runWorlds prog s₀ = []` (zero answers exist). -/
theorem delimited_all_empty_iff_absent
    {State Answer Intent Fn : Type}
    (cfg : DelimitedControl.ControlCalculus.RuleConfig) (hEff : cfg.withEffects = true)
    (prog : Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Program State Answer Intent)
    (s₀ : State) :
    (∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn))
          Nat (declarations (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn))
          (DelimitedControl.ControlCalculus.controlProgram cfg))
        (DelimitedControl.ControlCalculus.ctrlState
          (DelimitedControl.ControlCalculus.initAllAtoms (Fn := Fn) s₀ prog)) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn))
          Nat (declarations (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn))
          (DelimitedControl.ControlCalculus.controlProgram cfg) st' st'') →
      ((DelimitedControl.GroundBridge.CarriesBag st' (Multiset.ofList
          [DelimitedControl.ControlCalculus.aOpen DelimitedControl.ControlCalculus.pRoot
              (DelimitedControl.ControlCalculus.nSucc DelimitedControl.ControlCalculus.nZero),
           DelimitedControl.ControlCalculus.aDone
              (DelimitedControl.ControlCalculus.worldOf s₀ [] [])
              DelimitedControl.ControlCalculus.vNil])) ↔
        Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.runWorlds prog s₀ = [])) := by
  intro st' hRun hTerm
  obtain ⟨acc, hPerm, hCarry⟩ := (DelimitedControl.ControlCalculus.all_soundness_and_termination
    (Fn := Fn) hEff prog s₀).2 st' hRun hTerm
  constructor
  · intro hCarryNil
    let openAtom : Term (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn) [] .atom :=
      DelimitedControl.ControlCalculus.aOpen DelimitedControl.ControlCalculus.pRoot
        (DelimitedControl.ControlCalculus.nSucc DelimitedControl.ControlCalculus.nZero)
    let doneAcc : Term (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn) [] .atom :=
      DelimitedControl.ControlCalculus.aDone
        (DelimitedControl.ControlCalculus.worldOf s₀ [] [])
        (DelimitedControl.ControlCalculus.listToVal
          (acc.map DelimitedControl.ControlCalculus.worldResultToVal))
    let doneNil : Term (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn) [] .atom :=
      DelimitedControl.ControlCalculus.aDone
        (DelimitedControl.ControlCalculus.worldOf s₀ [] [])
        DelimitedControl.ControlCalculus.vNil
    have hBagEq : Multiset.ofList [openAtom, doneAcc] = Multiset.ofList [openAtom, doneNil] := by
      obtain ⟨⟨b0, σ0, hSol0⟩, t1, ht1, hEq1⟩ := hCarry
      obtain ⟨_, t2, ht2, hEq2⟩ := hCarryNil
      rw [← hEq1, ← hEq2]
      apply Multiset.map_congr rfl
      intro o ho
      exact DelimitedControl.GroundBridge.label_injective b0
        ((ht1 o ho b0 σ0 hSol0).symm.trans (ht2 o ho b0 σ0 hSol0))
    have hDoneEq : doneAcc = doneNil := by
      have hCons : openAtom ::ₘ (doneAcc ::ₘ 0) = openAtom ::ₘ (doneNil ::ₘ 0) := hBagEq
      have hSingle : ({doneAcc} : Multiset _) = {doneNil} := (Multiset.cons_inj_right openAtom).mp hCons
      exact Multiset.singleton_inj.mp hSingle
    have hValEq : DelimitedControl.ControlCalculus.listToVal
        (acc.map DelimitedControl.ControlCalculus.worldResultToVal) =
      DelimitedControl.ControlCalculus.vNil (State := State) (Answer := Answer) (Intent := Intent) (Fn := Fn) :=
      (Args.cons.inj (Args.cons.inj (eq_of_heq (Term.op.inj hDoneEq).2)).2).1
    cases acc with
    | nil => exact hPerm.nil_eq.symm
    | cons _ _ => cases hValEq
  · intro hNil
    have hPermNil : [].Perm acc := (hNil ▸ hPerm).symm
    have hAccNil : acc = [] := hPermNil.nil_eq.symm
    subst hAccNil
    exact hCarry

end SyntaxAndSemantics

end HOGSLT

/-! ## Section 4: Unified Compilation `Ind(GSLT) → HO Reflective Transform` & Exact Adequacy -/

namespace Compilation

open GuardedBridge ReflectionSeparation HOGSLT

section AtomHelpers

variable {Sg : HOSig} {Judg : Type}

local notation "TSig" => targetSig Sg Judg

-- Ground atom constructors for all target operations
def gFocus {Γ : Ctx TSig} (m : Term TSig Γ .mode) (s : Term TSig Γ .tm)
    (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  .op .aFocus (.cons m (.cons s (.cons k .nil)))
def gFocusH {Γ : Ctx TSig} (m : Term TSig Γ .mode) (s : Term TSig Γ .tm)
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  .op .aFocusH (.cons m (.cons s (.cons g (.cons k .nil))))
def gExchange {Γ : Ctx TSig} (s : Term TSig Γ .tm) (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  .op .aExchange (.cons s (.cons k .nil))
def gExchangeH {Γ : Ctx TSig} (s : Term TSig Γ .tm) (g : Term TSig Γ .hyp)
    (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  .op .aExchangeH (.cons s (.cons g (.cons k .nil)))
def gReach {Γ : Ctx TSig} (s t : Term TSig Γ .tm) (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op .aReach (.cons s (.cons t (.cons k .nil)))
def gReachH {Γ : Ctx TSig} (s t : Term TSig Γ .tm) (g : Term TSig Γ .hyp)
    (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op .aReachH (.cons s (.cons t (.cons g (.cons k .nil))))
def gUnderBinder {Γ : Ctx TSig} (l : Sg.Binder) (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  .op (.aUnderBinder l) (.cons k .nil)
def gUnderBindBin {Γ : Ctx TSig} (bb : Sg.BindBin) (e : Term TSig Γ .tm)
    (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  .op (.aUnderBindBin bb) (.cons e (.cons k .nil))
def gRet {Γ : Ctx TSig} (r : Term TSig Γ .tm) : Term TSig Γ .atom :=
  .op .aRet (.cons r .nil)
def gEq {Γ : Ctx TSig} (s t : Term TSig Γ .tm) (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op .aEq (.cons s (.cons t (.cons k .nil)))
def gEach {Γ : Ctx TSig} (coll : Term TSig Γ .tm) (p : Term TSig Γ .pred)
    (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op .aEach (.cons coll (.cons p (.cons k .nil)))
def gJudg {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op (.aJudg j) (.cons a (.cons k .nil))
def gJudgH {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp)
    (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op (.aJudgH j) (.cons a (.cons g (.cons k .nil)))
def gHypLookup {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp)
    (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op (.aHypLookup j) (.cons a (.cons g (.cons k .nil)))
def gAbsent {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op (.aAbsent j) (.cons a (.cons k .nil))
def gAbsentH {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp)
    (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  .op (.aAbsentH j) (.cons a (.cons g (.cons k .nil)))
def gDerived {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) : Term TSig Γ .atom :=
  .op (.aDerived j) (.cons a .nil)
def gDerivedH {Γ : Ctx TSig} (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp) : Term TSig Γ .atom :=
  .op (.aDerivedH j) (.cons a (.cons g .nil))
def gHeadEntry {Γ : Ctx TSig} (n : Term TSig Γ .tm) (h : Term TSig Γ .head) : Term TSig Γ .atom :=
  .op .aHeadEntry (.cons n (.cons h .nil))
def gDispatch {Γ : Ctx TSig} (a : Term TSig Γ .tm) (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  .op .aDispatch (.cons a (.cons k .nil))
def gMissScan {Γ : Ctx TSig} (idx : ℕ) (a : Term TSig Γ .tm) (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  .op (.aMissScan idx) (.cons a (.cons k .nil))
def gHitOut {Γ : Ctx TSig} (n v : Term TSig Γ .tm) : Term TSig Γ .atom :=
  .op .aHitOut (.cons n (.cons v .nil))
def gMissOut {Γ : Ctx TSig} (a : Term TSig Γ .tm) : Term TSig Γ .atom :=
  .op .aMissOut (.cons a .nil)

-- Frame-lifted pattern abbreviations
abbrev fMSame {F : Frame TSig} {Γ : Ctx TSig} : Term (signature TSig F.arity) Γ .mode :=
  top .mSame .nil
abbrev fMRawStep {F : Frame TSig} {Γ : Ctx TSig} : Term (signature TSig F.arity) Γ .mode :=
  top .mRawStep .nil
abbrev fMStep {F : Frame TSig} {Γ : Ctx TSig} : Term (signature TSig F.arity) Γ .mode :=
  top .mStep .nil
abbrev fHNil {F : Frame TSig} {Γ : Ctx TSig} : Term (signature TSig F.arity) Γ .hyp :=
  top .hNil .nil
abbrev fHCons {F : Frame TSig} {Γ : Ctx TSig} (j : Judg)
    (a : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp) :
    Term (signature TSig F.arity) Γ .hyp :=
  top (.hCons j) (.cons a (.cons g .nil))
abbrev fFocus {F : Frame TSig} {Γ : Ctx TSig}
    (m : Term (signature TSig F.arity) Γ .mode) (s : Term (signature TSig F.arity) Γ .tm)
    (k : Term (signature TSig F.arity) Γ .cont1) : Term (signature TSig F.arity) Γ .atom :=
  top .aFocus (.cons m (.cons s (.cons k .nil)))
abbrev fFocusH {F : Frame TSig} {Γ : Ctx TSig}
    (m : Term (signature TSig F.arity) Γ .mode) (s : Term (signature TSig F.arity) Γ .tm)
    (g : Term (signature TSig F.arity) Γ .hyp) (k : Term (signature TSig F.arity) Γ .cont1) :
    Term (signature TSig F.arity) Γ .atom :=
  top .aFocusH (.cons m (.cons s (.cons g (.cons k .nil))))
abbrev fExchange {F : Frame TSig} {Γ : Ctx TSig}
    (s : Term (signature TSig F.arity) Γ .tm) (k : Term (signature TSig F.arity) Γ .cont1) :
    Term (signature TSig F.arity) Γ .atom :=
  top .aExchange (.cons s (.cons k .nil))
abbrev fExchangeH {F : Frame TSig} {Γ : Ctx TSig}
    (s : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp)
    (k : Term (signature TSig F.arity) Γ .cont1) : Term (signature TSig F.arity) Γ .atom :=
  top .aExchangeH (.cons s (.cons g (.cons k .nil)))
abbrev fReach {F : Frame TSig} {Γ : Ctx TSig}
    (s t : Term (signature TSig F.arity) Γ .tm) (k : Term (signature TSig F.arity) Γ .cont0) :
    Term (signature TSig F.arity) Γ .atom :=
  top .aReach (.cons s (.cons t (.cons k .nil)))
abbrev fReachH {F : Frame TSig} {Γ : Ctx TSig}
    (s t : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp)
    (k : Term (signature TSig F.arity) Γ .cont0) : Term (signature TSig F.arity) Γ .atom :=
  top .aReachH (.cons s (.cons t (.cons g (.cons k .nil))))
abbrev fUnderBinder {F : Frame TSig} {Γ : Ctx TSig} (l : Sg.Binder)
    (k : Term (signature TSig F.arity) Γ .cont1) : Term (signature TSig F.arity) Γ .atom :=
  top (.aUnderBinder l) (.cons k .nil)
abbrev fUnderBindBin {F : Frame TSig} {Γ : Ctx TSig} (bb : Sg.BindBin)
    (e : Term (signature TSig F.arity) Γ .tm) (k : Term (signature TSig F.arity) Γ .cont1) :
    Term (signature TSig F.arity) Γ .atom :=
  top (.aUnderBindBin bb) (.cons e (.cons k .nil))
abbrev fRet {F : Frame TSig} {Γ : Ctx TSig} (r : Term (signature TSig F.arity) Γ .tm) :
    Term (signature TSig F.arity) Γ .atom :=
  top .aRet (.cons r .nil)
abbrev fEq {F : Frame TSig} {Γ : Ctx TSig}
    (s t : Term (signature TSig F.arity) Γ .tm) (k : Term (signature TSig F.arity) Γ .cont0) :
    Term (signature TSig F.arity) Γ .atom :=
  top .aEq (.cons s (.cons t (.cons k .nil)))
abbrev fEach {F : Frame TSig} {Γ : Ctx TSig}
    (coll : Term (signature TSig F.arity) Γ .tm) (p : Term (signature TSig F.arity) Γ .pred)
    (k : Term (signature TSig F.arity) Γ .cont0) : Term (signature TSig F.arity) Γ .atom :=
  top .aEach (.cons coll (.cons p (.cons k .nil)))
abbrev fJudg {F : Frame TSig} {Γ : Ctx TSig} (j : Judg)
    (a : Term (signature TSig F.arity) Γ .tm) (k : Term (signature TSig F.arity) Γ .cont0) :
    Term (signature TSig F.arity) Γ .atom :=
  top (.aJudg j) (.cons a (.cons k .nil))
abbrev fJudgH {F : Frame TSig} {Γ : Ctx TSig} (j : Judg)
    (a : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp)
    (k : Term (signature TSig F.arity) Γ .cont0) : Term (signature TSig F.arity) Γ .atom :=
  top (.aJudgH j) (.cons a (.cons g (.cons k .nil)))
abbrev fHypLookup {F : Frame TSig} {Γ : Ctx TSig} (j : Judg)
    (a : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp)
    (k : Term (signature TSig F.arity) Γ .cont0) : Term (signature TSig F.arity) Γ .atom :=
  top (.aHypLookup j) (.cons a (.cons g (.cons k .nil)))
abbrev fAbsent {F : Frame TSig} {Γ : Ctx TSig} (j : Judg)
    (a : Term (signature TSig F.arity) Γ .tm) (k : Term (signature TSig F.arity) Γ .cont0) :
    Term (signature TSig F.arity) Γ .atom :=
  top (.aAbsent j) (.cons a (.cons k .nil))
abbrev fAbsentH {F : Frame TSig} {Γ : Ctx TSig} (j : Judg)
    (a : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp)
    (k : Term (signature TSig F.arity) Γ .cont0) : Term (signature TSig F.arity) Γ .atom :=
  top (.aAbsentH j) (.cons a (.cons g (.cons k .nil)))
abbrev fDerived {F : Frame TSig} {Γ : Ctx TSig} (j : Judg)
    (a : Term (signature TSig F.arity) Γ .tm) : Term (signature TSig F.arity) Γ .atom :=
  top (.aDerived j) (.cons a .nil)
abbrev fDerivedH {F : Frame TSig} {Γ : Ctx TSig} (j : Judg)
    (a : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp) :
    Term (signature TSig F.arity) Γ .atom :=
  top (.aDerivedH j) (.cons a (.cons g .nil))

-- Mask-aware constructors (emit context-free atoms outside `mask` and context-threaded inside `mask`)
noncomputable def fFocusM (mask : DepNode Judg → Prop) (node : DepNode Judg)
    {F : Frame TSig} {Γ : Ctx TSig}
    (m : Term (signature TSig F.arity) Γ .mode) (s : Term (signature TSig F.arity) Γ .tm)
    (g : Term (signature TSig F.arity) Γ .hyp) (k : Term (signature TSig F.arity) Γ .cont1) :
    Term (signature TSig F.arity) Γ .atom :=
  open scoped Classical in if mask node then fFocusH m s g k else fFocus m s k

noncomputable def fExchangeM (mask : DepNode Judg → Prop)
    {F : Frame TSig} {Γ : Ctx TSig}
    (s : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp)
    (k : Term (signature TSig F.arity) Γ .cont1) : Term (signature TSig F.arity) Γ .atom :=
  open scoped Classical in if mask .eqStep then fExchangeH s g k else fExchange s k

noncomputable def fReachM (mask : DepNode Judg → Prop)
    {F : Frame TSig} {Γ : Ctx TSig}
    (s t : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp)
    (k : Term (signature TSig F.arity) Γ .cont0) : Term (signature TSig F.arity) Γ .atom :=
  open scoped Classical in if mask .rewriteStep then fReachH s t g k else fReach s t k

noncomputable def fJudgM (mask : DepNode Judg → Prop) (j : Judg)
    {F : Frame TSig} {Γ : Ctx TSig}
    (a : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp)
    (k : Term (signature TSig F.arity) Γ .cont0) : Term (signature TSig F.arity) Γ .atom :=
  open scoped Classical in if mask (.judg j) then fJudgH j a g k else fJudg j a k

noncomputable def fAbsentM (mask : DepNode Judg → Prop) (j : Judg)
    {F : Frame TSig} {Γ : Ctx TSig}
    (a : Term (signature TSig F.arity) Γ .tm) (g : Term (signature TSig F.arity) Γ .hyp)
    (k : Term (signature TSig F.arity) Γ .cont0) : Term (signature TSig F.arity) Γ .atom :=
  open scoped Classical in if mask (.judg j) then fAbsentH j a g k else fAbsent j a k

noncomputable def gFocusM (mask : DepNode Judg → Prop) (node : DepNode Judg)
    {Γ : Ctx TSig} (m : Term TSig Γ .mode) (s : Term TSig Γ .tm)
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  open scoped Classical in if mask node then gFocusH m s g k else gFocus m s k

noncomputable def gExchangeM (mask : DepNode Judg → Prop)
    {Γ : Ctx TSig} (s : Term TSig Γ .tm) (g : Term TSig Γ .hyp)
    (k : Term TSig Γ .cont1) : Term TSig Γ .atom :=
  open scoped Classical in if mask .eqStep then gExchangeH s g k else gExchange s k

noncomputable def gReachM (mask : DepNode Judg → Prop)
    {Γ : Ctx TSig} (s t : Term TSig Γ .tm) (g : Term TSig Γ .hyp)
    (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  open scoped Classical in if mask .rewriteStep then gReachH s t g k else gReach s t k

noncomputable def gJudgM (mask : DepNode Judg → Prop) (j : Judg)
    {Γ : Ctx TSig} (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp)
    (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  open scoped Classical in if mask (.judg j) then gJudgH j a g k else gJudg j a k

noncomputable def gAbsentM (mask : DepNode Judg → Prop) (j : Judg)
    {Γ : Ctx TSig} (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp)
    (k : Term TSig Γ .cont0) : Term TSig Γ .atom :=
  open scoped Classical in if mask (.judg j) then gAbsentH j a g k else gAbsent j a k

/-! ### Binding & weakening lemmas on `targetSig` -/

theorem inst_weaken_tm {Γ : Ctx TSig} {s : TargetSrt}
    (t : Term TSig Γ s) (v : Term TSig Γ .tm) :
    OSLF.Binding.inst (weaken (t := TargetSrt.tm) t) v = t := by
  unfold OSLF.Binding.inst weaken
  rw [OSLF.Binding.bind_rename]
  exact OSLF.Binding.bind_id t

theorem inst_liftRen_weaken {Γ : Ctx TSig} {s : TargetSrt}
    (t : Term TSig (.tm :: Γ) s) (v : Term TSig Γ .tm) :
    OSLF.Binding.bind (liftSub (extend v) [TargetSrt.tm])
      (rename (liftRen (fun _ i => Var.succ i) [TargetSrt.tm]) t) = t := by
  rw [OSLF.Binding.bind_rename]
  refine (congrFun (congrArg OSLF.Binding.bind ?_) t).trans (OSLF.Binding.bind_id t)
  funext s' i
  cases i with
  | zero => rfl
  | succ j => rfl

/-- Lift a renaming by one `.tm` binder (definitionally compatible with `List.replicate (δ + 1)`). -/
def liftRen1 {Δ Θ : Ctx TSig} (ρ : Ren TSig Δ Θ) :
    Ren TSig (TargetSrt.tm :: Δ) (TargetSrt.tm :: Θ)
  | _, .zero => .zero
  | s, .succ v => .succ (ρ s v)

/-- Insert a `.cont0` binder at index 1 (shifting tail variables by 1 while keeping `var 0`). -/
def insertCont0Ren {Θ : Ctx TSig} : Ren TSig (.tm :: Θ) (.tm :: .cont0 :: Θ)
  | _, .zero => .zero
  | _, .succ v => .succ (.succ v)

/-- Weaken past both `.tm` and `.cont0`. -/
def weaken2TmCont0 {S : Signature} {s₁ s₂ s : S.Srt} {Γ : Ctx S} (t : Term S Γ s) :
    Term S (s₁ :: s₂ :: Γ) s :=
  weaken (t := s₁) (weaken (t := s₂) t)

/-- Extend a substitution `σ : Sub TSig Θ Γ` by one `.tm` value `x`. -/
def extendSub1 {Γ Θ : Ctx TSig} (σ : Sub TSig Θ Γ) (x : Term TSig Γ .tm) :
    Sub TSig (.tm :: Θ) Γ
  | _, .zero => x
  | s, .succ w => σ s w

/-- Extend a substitution `σ : Sub TSig Θ Γ` by a `.tm` value `x` and a `.cont0` value `k`. -/
def extendSub2 {Γ Θ : Ctx TSig} (σ : Sub TSig Θ Γ) (x : Term TSig Γ .tm)
    (k : Term TSig Γ .cont0) : Sub TSig (.tm :: .cont0 :: Θ) Γ
  | _, .zero => x
  | _, .succ .zero => k
  | s, .succ (.succ w) => σ s w

theorem bind_sub_weaken1 {Γ Θ : Ctx TSig} {s : TargetSrt}
    (σ : Sub TSig Θ Γ) (x : Term TSig Γ .tm) (t : Term TSig Θ s) :
    OSLF.Binding.bind (extendSub1 σ x) (weaken (t := TargetSrt.tm) t) =
    OSLF.Binding.bind σ t := by
  unfold weaken
  rw [OSLF.Binding.bind_rename]
  rfl

theorem bind_sub_weaken2 {Γ Θ : Ctx TSig} {s : TargetSrt}
    (σ : Sub TSig Θ Γ) (x : Term TSig Γ .tm) (k : Term TSig Γ .cont0) (t : Term TSig Θ s) :
    OSLF.Binding.bind (extendSub2 σ x k)
      (weaken2TmCont0 (s₁ := TargetSrt.tm) (s₂ := TargetSrt.cont0) t) =
    OSLF.Binding.bind σ t := by
  unfold weaken2TmCont0 weaken
  rw [OSLF.Binding.bind_rename, OSLF.Binding.bind_rename]
  congr 1
  funext s' v
  cases s' <;> rfl

theorem instPred_bind {Γ Θ : Ctx TSig}
    (σ : Sub TSig Θ Γ) (b : Term TSig (.tm :: .cont0 :: Θ) .atom)
    (x : Term TSig Γ .tm) (k : Term TSig Γ .cont0) :
    instPred (OSLF.Binding.bind (liftSub σ [.tm, .cont0]) b) x k =
    OSLF.Binding.bind (extendSub2 σ x k) b := by
  unfold instPred
  rw [OSLF.Binding.bind_comp]
  congr 1
  funext s' v
  cases v with
  | zero => rfl
  | succ v1 =>
      cases v1 with
      | zero => rfl
      | succ w =>
          have hLift : liftSub σ [.tm, .cont0] s' (.succ (.succ w)) =
              weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.cont0) (σ s' w)) := rfl
          rw [hLift]
          have hExt : extendSub2 σ x k s' (.succ (.succ w)) = σ s' w := by cases s' <;> rfl
          rw [hExt]
          unfold weaken
          rw [OSLF.Binding.bind_rename, OSLF.Binding.bind_rename]
          refine (congrFun (congrArg OSLF.Binding.bind ?_) (σ s' w)).trans (OSLF.Binding.bind_id _)
          funext s'' i
          exact argsToSub_selfArgs Γ s'' i

theorem instCont1_bind {Γ Θ : Ctx TSig}
    (σ : Sub TSig Θ Γ) (b : Term TSig (.tm :: Θ) .atom) (x : Term TSig Γ .tm) :
    instCont1 (OSLF.Binding.bind (liftSub σ [.tm]) b) x =
    OSLF.Binding.bind (extendSub1 σ x) b := by
  unfold instCont1 OSLF.Binding.inst
  rw [OSLF.Binding.bind_comp]
  congr 1
  funext s' v
  cases v with
  | zero => rfl
  | succ w =>
      change OSLF.Binding.bind (extend x) (weaken (t := TargetSrt.tm) (σ s' w)) = σ s' w
      exact inst_weaken_tm (σ s' w) x

/-! ### Compiling `HOPat` and Unified CPS Premise Lowering (`lowerPremise`) -/

/-- Metavariable arity list for a theory declaration with pattern metavariable arities `arities`
at ambient context `Γ`. -/
def patMetaArities (arities : List ℕ) (Γ : Ctx TSig) : List (MetaArity TSig) :=
  arities.map fun k => (List.replicate k TargetSrt.tm ++ Γ, TargetSrt.tm)

/-- Index of pattern metavariable `m : Fin arities.length` inside `patMetaArities arities Γ ++ extra`. -/
def patMetaIdx {arities : List ℕ} {Γ : Ctx TSig} {extra : List (MetaArity TSig)}
    (m : Fin arities.length) : Fin (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra).length :=
  ⟨m.1, by simp [patMetaArities, Nat.lt_of_lt_of_le m.2 (Nat.le_add_right _ _)]⟩

theorem patMetaIdx_arity {arities : List ℕ} {Γ : Ctx TSig} {extra : List (MetaArity TSig)}
    (m : Fin arities.length) :
    (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity (patMetaIdx m) =
      (List.replicate arities[m] TargetSrt.tm ++ Γ, TargetSrt.tm) := by
  simp [patMetaIdx, patMetaArities, List.getElem_append_left]

/-- Compile a higher-order schematic pattern `p : HOPat Sg arities δ` into a native
`RuleSyntax` contextual term at context `List.replicate δ .tm ++ Γ`. -/
def compileHOPat {arities : List ℕ} {Γ : Ctx TSig} {extra : List (MetaArity TSig)} :
    {δ : ℕ} → HOPat Sg arities δ →
    Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity)
      (List.replicate δ TargetSrt.tm ++ Γ) TargetSrt.tm
  | _, .bvar i => .var (finToVarPrefix i)
  | δ, .meta0 m h0 =>
      let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)
      let hv : F.arity (patMetaIdx m) = (Γ, TargetSrt.tm) := by
        rw [patMetaIdx_arity, h0]; rfl
      tAppMeta (F := F) (patMetaIdx m) hv
        (renameArgs (S := signature TSig F.arity) (fun _ v => weakenVarBy δ v)
          (selfArgs (T := signature TSig F.arity) Γ))
  | δ, .meta1 m h1 arg =>
      let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)
      let hv : F.arity (patMetaIdx m) = (TargetSrt.tm :: Γ, TargetSrt.tm) := by
        rw [patMetaIdx_arity, h1]; rfl
      tAppMeta (F := F) (patMetaIdx m) hv
        (.cons (compileHOPat arg)
          (renameArgs (S := signature TSig F.arity) (fun _ v => weakenVarBy δ v)
            (selfArgs (T := signature TSig F.arity) Γ)))
  | _, .const c => top (.tConst c) .nil
  | _, .unary u a => top (.tUnary u) (.cons (compileHOPat a) .nil)
  | _, .binary b a c => top (.tBinary b) (.cons (compileHOPat a) (.cons (compileHOPat c) .nil))
  | _, .binder l body => top (.tBinder l) (.cons (compileHOPat body) .nil)
  | _, .bindBin bb e body => top (.tBindBin bb) (.cons (compileHOPat e) (.cons (compileHOPat body) .nil))
  | _, .cNil => top .tCNil .nil
  | _, .cCons hd tl => top .tCCons (.cons (compileHOPat hd) (.cons (compileHOPat tl) .nil))

private theorem guardedMatchable_tAppMeta_renGen {F : Frame TSig} {Γ Δ : Ctx TSig}
    {srt : TargetSrt} (v : F.Names) (hv : F.arity v = (Γ, srt))
    (ρ : Ren TSig Γ Δ) (hInj : ∀ s, Function.Injective (ρ s)) :
    GuardedMatchable (tAppMeta (F := F) v hv
      (renameArgs (S := signature TSig F.arity) ρ (selfArgs (T := signature TSig F.arity) Γ))) := by
  unfold tAppMeta
  have hPair : ∀ (p : MetaArity TSig) (hp : F.arity v = p) (ρ' : Ren TSig p.1 Δ)
      (hI : ∀ s, Function.Injective (ρ' s)),
      GuardedMatchable (cast (congrArg (Term (signature TSig F.arity) Δ) (congrArg Prod.snd hp))
        (Term.op (S := signature TSig F.arity) (.inr (.mk v))
          (cast (congrArg (fun ps : Ctx TSig => Args (signature TSig F.arity) (ps.map fun s => ([], s)) Δ)
            (congrArg Prod.fst hp).symm)
            (renameArgs (S := signature TSig F.arity) ρ' (selfArgs (T := signature TSig F.arity) p.1))))) := by
    rintro _ rfl ρ' hI
    exact .renGen v ρ' hI
  exact hPair (Γ, srt) hv ρ hInj

private theorem guardedMatchable_tAppMeta_gen {F : Frame TSig} {Γ : Ctx TSig}
    {srt : TargetSrt} (v : F.Names) (hv : F.arity v = (Γ, srt)) :
    GuardedMatchable (tAppMeta (F := F) v hv (selfArgs (T := signature TSig F.arity) Γ)) := by
  unfold tAppMeta
  have hPair : ∀ (p : MetaArity TSig) (hp : F.arity v = p),
      GuardedMatchable (cast (congrArg (Term (signature TSig F.arity) p.1) (congrArg Prod.snd hp))
        (Term.op (S := signature TSig F.arity) (.inr (.mk v))
          (cast (congrArg (fun ps : Ctx TSig => Args (signature TSig F.arity) (ps.map fun s => ([], s)) p.1)
            (congrArg Prod.fst hp).symm) (selfArgs (T := signature TSig F.arity) p.1)))) := by
    rintro _ rfl
    exact .gen v
  exact hPair (Γ, srt) hv

theorem compileHOPat_guardedMatchable {arities : List ℕ} {Γ : Ctx TSig} {extra : List (MetaArity TSig)}
    {δ : ℕ} {p : HOPat Sg arities δ} (hM : PatMatchable p) :
    GuardedMatchable (compileHOPat (Sg := Sg) (Judg := Judg) (Γ := Γ) (extra := extra) p) := by
  let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)
  induction hM with
  | bvar i => exact .var (F := F) _
  | meta0 m h0 =>
      dsimp only [compileHOPat]
      exact guardedMatchable_tAppMeta_renGen (F := F) (patMetaIdx m)
        (by rw [patMetaIdx_arity, h0]; rfl) _ (weakenVarBy_injective _)
  | meta1 h1 =>
      dsimp only [compileHOPat]
      exact guardedMatchable_tAppMeta_gen (F := F) (patMetaIdx _)
        (by rw [patMetaIdx_arity, h1])
  | const c => exact .op (F := F) (TargetOp.tConst c) .nil
  | unary u _ ih => exact .op (F := F) (TargetOp.tUnary u) (.cons ih .nil)
  | binary b _ _ ih1 ih2 => exact .op (F := F) (TargetOp.tBinary b) (.cons ih1 (.cons ih2 .nil))
  | binder l _ ih => exact .op (F := F) (TargetOp.tBinder l) (.cons ih .nil)
  | bindBin bb _ _ ih1 ih2 => exact .op (F := F) (TargetOp.tBindBin bb) (.cons ih1 (.cons ih2 .nil))
  | cNil => exact .op (F := F) TargetOp.tCNil .nil
  | cCons _ _ ih1 ih2 => exact .op (F := F) TargetOp.tCCons (.cons ih1 (.cons ih2 .nil))

private theorem mentionsMeta_tAppMeta_self {F : Frame TSig} {Γ : Ctx TSig}
    {params : Ctx TSig} {srt : TargetSrt} (v : F.Names) (hv : F.arity v = (params, srt))
    (args : Args (signature TSig F.arity) (params.map fun s => ([], s)) Γ) :
    MentionsMeta v (tAppMeta (F := F) v hv args) := by
  unfold tAppMeta
  have hPair : ∀ (p : MetaArity TSig) (hp : F.arity v = p)
      (a : Args (signature TSig F.arity) (p.1.map fun s => ([], s)) Γ),
      MentionsMeta v (cast (congrArg (Term (signature TSig F.arity) Γ) (congrArg Prod.snd hp))
        (Term.op (S := signature TSig F.arity) (.inr (.mk v))
          (cast (congrArg (fun ps : Ctx TSig => Args (signature TSig F.arity) (ps.map fun s => ([], s)) Γ)
            (congrArg Prod.fst hp).symm) a))) := by
    rintro _ rfl a
    exact Or.inl rfl
  exact hPair (params, srt) hv args

private theorem mentionsMeta_tAppMeta_arg {F : Frame TSig} {Γ : Ctx TSig}
    {params : Ctx TSig} {srt : TargetSrt} (u v : F.Names) (hv : F.arity v = (params, srt))
    (args : Args (signature TSig F.arity) (params.map fun s => ([], s)) Γ)
    (hArg : MentionsMetaArgs u args) :
    MentionsMeta u (tAppMeta (F := F) v hv args) := by
  unfold tAppMeta
  have hPair : ∀ (p : MetaArity TSig) (hp : F.arity v = p)
      (a : Args (signature TSig F.arity) (p.1.map fun s => ([], s)) Γ),
      MentionsMetaArgs u a →
      MentionsMeta u (cast (congrArg (Term (signature TSig F.arity) Γ) (congrArg Prod.snd hp))
        (Term.op (S := signature TSig F.arity) (.inr (.mk v))
          (cast (congrArg (fun ps : Ctx TSig => Args (signature TSig F.arity) (ps.map fun s => ([], s)) Γ)
            (congrArg Prod.fst hp).symm) a))) := by
    rintro _ rfl a ha
    exact Or.inr ha
  exact hPair (params, srt) hv args hArg

theorem compileHOPat_mentions {arities : List ℕ} {Γ : Ctx TSig} {extra : List (MetaArity TSig)}
    {δ : ℕ} {m : Fin arities.length} {p : HOPat Sg arities δ} (hMent : PatMentions m p) :
    MentionsMeta (patMetaIdx (Sg := Sg) (Judg := Judg) (Γ := Γ) (extra := extra) m)
      (compileHOPat (Sg := Sg) (Judg := Judg) (Γ := Γ) (extra := extra) p) := by
  let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)
  induction p with
  | bvar _ => exact nomatch hMent
  | @meta0 δ w h0 =>
      have hEq : m = w := hMent
      subst hEq
      dsimp only [compileHOPat]
      exact mentionsMeta_tAppMeta_self (F := F) (patMetaIdx m) (by rw [patMetaIdx_arity, h0]; rfl) _
  | @meta1 δ w h1 arg ih =>
      rcases hMent with hEq | hArg
      · subst hEq
        dsimp only [compileHOPat]
        exact mentionsMeta_tAppMeta_self (F := F) (patMetaIdx m) (by rw [patMetaIdx_arity, h1]; rfl) _
      · dsimp only [compileHOPat]
        exact mentionsMeta_tAppMeta_arg (F := F) (patMetaIdx m) (patMetaIdx w)
          (by rw [patMetaIdx_arity, h1]; rfl) _ (Or.inl (ih hArg))
  | const _ => exact nomatch hMent
  | unary _ _ ih => exact Or.inl (ih hMent)
  | binary _ _ _ ih1 ih2 => exact hMent.elim (fun h => Or.inl (ih1 h)) (fun h => Or.inr (Or.inl (ih2 h)))
  | binder _ _ ih => exact Or.inl (ih hMent)
  | bindBin _ _ _ ih1 ih2 => exact hMent.elim (fun h => Or.inl (ih1 h)) (fun h => Or.inr (Or.inl (ih2 h)))
  | cNil => exact nomatch hMent
  | cCons _ _ ih1 ih2 => exact hMent.elim (fun h => Or.inl (ih1 h)) (fun h => Or.inr (Or.inl (ih2 h)))

/-- Extract the `PatEnv` from any ground assignment on `patMetaArities arities Γ ++ extra`. -/
def patEnvOfAssign {arities : List ℕ} {Γ : Ctx TSig} {extra : List (MetaArity TSig)}
    (g : (v : (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).Names) →
      Term TSig ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity v).1
        ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity v).2) :
    PatEnv Sg Judg arities Γ :=
  fun m =>
    cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2) (patMetaIdx_arity m)) (g (patMetaIdx m))

private theorem argsToSub_renameArgs_selfArgs {Δ Θ : Ctx TSig} (ρ : Ren TSig Δ Θ) :
    argsToSub (S := TSig) (renameArgs (S := TSig) ρ (selfArgs Δ)) = fun _ v => .var (ρ _ v) := by
  funext s idx
  induction Δ generalizing Θ with
  | nil => exact nomatch idx
  | cons a rest ih =>
      cases idx with
      | zero => rfl
      | succ i =>
          have hStep : renameArgs (S := TSig) ρ (selfArgs (a :: rest)) =
              .cons (.var (ρ a .zero)) (renameArgs (S := TSig) (fun s' v => ρ s' (.succ v)) (selfArgs rest)) := by
            simp only [selfArgs, renameArgs, rename, OSLF.Binding.renameArgs_comp]
            rfl
          rw [hStep]
          exact ih (fun s' v => ρ s' (.succ v)) i

private theorem instantiateArgs_renameArgs_selfArgs {F : Frame TSig} {Δ Θ : Ctx TSig}
    (a : Assignment F.arity (ground TSig).arity) (ρ : Ren TSig Δ Θ) :
    instantiateArgs a (renameArgs (S := signature TSig F.arity) ρ (selfArgs (T := signature TSig F.arity) Δ)) =
      Rigid.includeArgs (ground TSig).arity (renameArgs (S := TSig) ρ (selfArgs (T := TSig) Δ)) := by
  induction Δ generalizing Θ with
  | nil => rfl
  | cons s rest ih =>
      simp only [selfArgs, renameArgs, rename, instantiateArgs, instantiate,
        Rigid.includeArgs, Rigid.includeTerm, OSLF.Binding.renameArgs_comp]
      exact congrArg (Args.cons (S := signature TSig (ground TSig).arity) (bs := [])
        (Term.var (ρ s .zero))) (ih (fun s' v => ρ s' (.succ v)))

private theorem cast_congrArg_trans {α : Type} {P : α → Type} {x y z : α}
    (h1 : x = y) (h2 : y = z) (h3 : x = z) (t : P x) :
    cast (congrArg P h3) t = cast (congrArg P h2) (cast (congrArg P h1) t) := by
  subst h1; subst h2; rfl

theorem instantiate_compileHOPat {arities : List ℕ} {Γ : Ctx TSig} {extra : List (MetaArity TSig)}
    (g : (v : (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).Names) →
      Term TSig ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity v).1
        ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity v).2)
    {δ : ℕ} (p : HOPat Sg arities δ) :
    instantiate (mkTAssign g) (compileHOPat (Sg := Sg) (Judg := Judg) (Γ := Γ) (extra := extra) p) =
      Rigid.includeTerm (ground TSig).arity (evalHOPat (patEnvOfAssign g) p) := by
  induction p with
  | bvar i => rfl
  | @meta0 δ m h0 =>
      let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)
      let hv : F.arity (patMetaIdx m) = (Γ, TargetSrt.tm) := by rw [patMetaIdx_arity, h0]; rfl
      have hArgs := instantiateArgs_renameArgs_selfArgs (F := F) (mkTAssign g)
        (fun _ (v : Var Γ _) => weakenVarBy δ v)
      rw [compileHOPat, instantiate_tAppMeta g (patMetaIdx m) hv _ _ hArgs]
      apply congrArg (Rigid.includeTerm (ground TSig).arity)
      rw [argsToSub_renameArgs_selfArgs]
      unfold evalHOPat weakenTermBy patEnvOfAssign
      rw [← OSLF.Binding.bind_var_eq_rename]
      congr 1
      exact cast_congrArg_trans (P := fun p : MetaArity TSig => Term TSig p.1 p.2)
        (patMetaIdx_arity m) (by rw [h0]; rfl) hv (g (patMetaIdx m))
  | @meta1 δ m h1 arg ih =>
      let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)
      let hv : F.arity (patMetaIdx m) = (TargetSrt.tm :: Γ, TargetSrt.tm) := by rw [patMetaIdx_arity, h1]; rfl
      have hSelf := instantiateArgs_renameArgs_selfArgs (F := F) (mkTAssign g)
        (fun _ (v : Var Γ _) => weakenVarBy δ v)
      have hArgs : instantiateArgs (mkTAssign g)
          (Args.cons (bs := []) (compileHOPat arg)
            (renameArgs (S := signature TSig F.arity) (fun _ (v : Var Γ _) => weakenVarBy δ v)
              (selfArgs (T := signature TSig F.arity) Γ))) =
          Rigid.includeArgs (ground TSig).arity
            (Args.cons (bs := []) (evalHOPat (patEnvOfAssign g) arg)
              (renameArgs (S := TSig) (fun _ (v : Var Γ _) => weakenVarBy δ v) (selfArgs Γ))) := by
        simp only [instantiateArgs, Rigid.includeArgs, ih, hSelf]
      rw [compileHOPat, instantiate_tAppMeta g (patMetaIdx m) hv _ _ hArgs]
      apply congrArg (Rigid.includeTerm (ground TSig).arity)
      have hSub : argsToSub (S := TSig) (bs := TargetSrt.tm :: Γ)
            (Args.cons (bs := []) (evalHOPat (patEnvOfAssign g) arg)
              (renameArgs (S := TSig) (fun _ (v : Var Γ _) => weakenVarBy δ v) (selfArgs Γ))) =
          fun s v => extend (evalHOPat (patEnvOfAssign g) arg) s
            (liftRen (fun _ (w : Var Γ _) => weakenVarBy δ w) [.tm] s v) := by
        funext s v
        cases v with
        | zero => rfl
        | succ w =>
            exact congrFun (congrFun (argsToSub_renameArgs_selfArgs (fun _ (i : Var Γ _) => weakenVarBy δ i)) s) w
      rw [hSub]
      change OSLF.Binding.bind _ (cast _ (g (patMetaIdx m))) =
        OSLF.Binding.inst (rename (liftRen (fun _ (w : Var Γ _) => weakenVarBy δ w) [.tm]) _) _
      unfold OSLF.Binding.inst patEnvOfAssign
      rw [OSLF.Binding.bind_rename]
      congr 1
      exact cast_congrArg_trans (P := fun p : MetaArity TSig => Term TSig p.1 p.2)
        (patMetaIdx_arity m) (by rw [h1]; rfl) hv (g (patMetaIdx m))
  | const _ => rfl
  | unary u _ ih => simp [compileHOPat, evalHOPat, gUnary, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ih]
  | binary b _ _ ih1 ih2 => simp [compileHOPat, evalHOPat, gBinary, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ih1, ih2]
  | binder l _ ih => simp [compileHOPat, evalHOPat, gBinder, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ih]
  | bindBin bb _ _ ih1 ih2 => simp [compileHOPat, evalHOPat, gBindBin, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ih1, ih2]
  | cNil => rfl
  | cCons _ _ ih1 ih2 => simp [compileHOPat, evalHOPat, gCCons, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ih1, ih2]

/-- **ONE single unified CPS premise lowerer** shared identically across conditional equations,
rewrite rules, and inferences! Emits context-free atoms outside `mask` and context-threaded
atoms inside `mask`, and uses native HO continuations for `step`, `stepBind`, `path`, `each`,
and lexically scoped `assuming`. -/
noncomputable def lowerPremise (mask : DepNode Judg → Prop)
    {arities : List ℕ} {Γ : Ctx TSig} {extra : List (MetaArity TSig)} :
    {δ : ℕ} → {Θ : Ctx TSig} →
    Ren TSig (List.replicate δ TargetSrt.tm ++ Γ) Θ →
    Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity) Θ .hyp →
    Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity) Θ .cont0 →
    HOPremise Sg Judg arities δ →
    Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity) Θ .atom
  | _, _, _, _, k, .ok => fAct0 k
  | _, _, ρ, g, k, .eq s t rest =>
      fEq (rename ρ (compileHOPat s)) (rename ρ (compileHOPat t))
        (fQCont0 (lowerPremise mask ρ g k rest))
  | _, _, ρ, g, k, .equiv s t rest =>
      fExchangeM mask (rename ρ (compileHOPat s)) g
        (fQCont1 (fEq (.var .zero) (weaken (rename ρ (compileHOPat t)))
          (fQCont0 (weaken (lowerPremise mask ρ g k rest)))))
  | _, _, ρ, g, k, .step s t rest =>
      fFocusM mask .rewriteStep fMStep (rename ρ (compileHOPat s)) g
        (fQCont1 (fEq (.var .zero) (weaken (rename ρ (compileHOPat t)))
          (fQCont0 (weaken (lowerPremise mask ρ g k rest)))))
  | δ, _, ρ, g, k, .stepBind s rest =>
      fFocusM mask .rewriteStep fMStep (rename ρ (compileHOPat s)) g
        (fQCont1 (lowerPremise mask (δ := δ + 1) (liftRen1 ρ) (weaken g) (weaken k) rest))
  | _, _, ρ, g, k, .path s t rest =>
      fReachM mask (rename ρ (compileHOPat s)) (rename ρ (compileHOPat t)) g
        (fQCont0 (lowerPremise mask ρ g k rest))
  | _, _, ρ, g, k, .judg j arg rest =>
      fJudgM mask j (rename ρ (compileHOPat arg)) g
        (fQCont0 (lowerPremise mask ρ g k rest))
  | _, _, ρ, g, k, .each coll body rest =>
      let ρ' : Ren TSig (List.replicate (_ + 1) TargetSrt.tm ++ Γ) (.tm :: .cont0 :: _) :=
        fun s v => insertCont0Ren s (liftRen1 ρ s v)
      fEach (rename ρ (compileHOPat coll))
        (fQPred (lowerPremise mask ρ' (weaken2TmCont0 g) (.var (.succ .zero)) body))
        (fQCont0 (lowerPremise mask ρ g k rest))
  | _, _, ρ, g, k, .assuming j arg sb rest =>
      lowerPremise mask ρ (fHCons j (rename ρ (compileHOPat arg)) g)
        (fQCont0 (lowerPremise mask ρ g k rest)) sb
  | _, _, ρ, g, k, .absent j arg rest =>
      fAbsentM mask j (rename ρ (compileHOPat arg)) g
        (fQCont0 (lowerPremise mask ρ g k rest))

/-- Ground image of `lowerPremise` at arbitrary renamed context `Θ`: mirrors `lowerPremise`
constructor-by-constructor so `instantiate_lowerPremise` is a direct structural induction. -/
noncomputable def evalLowerPremise (mask : DepNode Judg → Prop)
    {arities : List ℕ} {Γ : Ctx TSig} :
    {δ : ℕ} → {Θ : Ctx TSig} →
    PatEnv Sg Judg arities Γ →
    Ren TSig (List.replicate δ TargetSrt.tm ++ Γ) Θ →
    Term TSig Θ .hyp → Term TSig Θ .cont0 →
    HOPremise Sg Judg arities δ → Term TSig Θ .atom
  | _, _, _, _, _, k, .ok => gAct0 k
  | _, _, env, ρ, g, k, .eq s t rest =>
      gEq (rename ρ (evalHOPat env s)) (rename ρ (evalHOPat env t))
        (gQCont0 (evalLowerPremise mask env ρ g k rest))
  | _, _, env, ρ, g, k, .equiv s t rest =>
      gExchangeM mask (rename ρ (evalHOPat env s)) g
        (gQCont1 (gEq (.var .zero) (weaken (rename ρ (evalHOPat env t)))
          (gQCont0 (weaken (evalLowerPremise mask env ρ g k rest)))))
  | _, _, env, ρ, g, k, .step s t rest =>
      gFocusM mask .rewriteStep gMStep (rename ρ (evalHOPat env s)) g
        (gQCont1 (gEq (.var .zero) (weaken (rename ρ (evalHOPat env t)))
          (gQCont0 (weaken (evalLowerPremise mask env ρ g k rest)))))
  | δ, _, env, ρ, g, k, .stepBind s rest =>
      gFocusM mask .rewriteStep gMStep (rename ρ (evalHOPat env s)) g
        (gQCont1 (evalLowerPremise mask env (δ := δ + 1) (liftRen1 ρ) (weaken g) (weaken k) rest))
  | _, _, env, ρ, g, k, .path s t rest =>
      gReachM mask (rename ρ (evalHOPat env s)) (rename ρ (evalHOPat env t)) g
        (gQCont0 (evalLowerPremise mask env ρ g k rest))
  | _, _, env, ρ, g, k, .judg j arg rest =>
      gJudgM mask j (rename ρ (evalHOPat env arg)) g
        (gQCont0 (evalLowerPremise mask env ρ g k rest))
  | _, _, env, ρ, g, k, .each coll body rest =>
      let ρ' : Ren TSig (List.replicate (_ + 1) TargetSrt.tm ++ Γ) (.tm :: .cont0 :: _) :=
        fun s v => insertCont0Ren s (liftRen1 ρ s v)
      gEach (rename ρ (evalHOPat env coll))
        (gQPred (evalLowerPremise mask env ρ' (weaken2TmCont0 g) (.var (.succ .zero)) body))
        (gQCont0 (evalLowerPremise mask env ρ g k rest))
  | _, _, env, ρ, g, k, .assuming j arg sb rest =>
      evalLowerPremise mask env ρ (gHCons j (rename ρ (evalHOPat env arg)) g)
        (gQCont0 (evalLowerPremise mask env ρ g k rest)) sb
  | _, _, env, ρ, g, k, .absent j arg rest =>
      gAbsentM mask j (rename ρ (evalHOPat env arg)) g
        (gQCont0 (evalLowerPremise mask env ρ g k rest))

/-- Compatibility between ground substitution `σ : Sub TSig Θ Γ`, renaming `ρ`, and
local binder values `vals : Fin δ → Term TSig Γ .tm`. -/
def SubMatchesVals {Γ Θ : Ctx TSig} {δ : ℕ}
    (ρ : Ren TSig (List.replicate δ TargetSrt.tm ++ Γ) Θ)
    (σ : Sub TSig Θ Γ) (vals : Fin δ → Term TSig Γ .tm) : Prop :=
  (∀ i : Fin δ, σ .tm (ρ .tm (finToVarPrefix i)) = vals i) ∧
  (∀ s (v : Var Γ s), σ s (ρ s (weakenVarBy δ v)) = .var v)

theorem subMatchesVals_id {Γ : Ctx TSig} :
    SubMatchesVals (Sg := Sg) (Judg := Judg) (δ := 0) (Γ := Γ) (Θ := Γ)
      (fun _ v => v) (fun _ v => .var v) Fin.elim0 :=
  ⟨fun i => Fin.elim0 i, fun _ _ => rfl⟩

theorem subMatchesVals_stepBind {Γ Θ : Ctx TSig} {δ : ℕ}
    {ρ : Ren TSig (List.replicate δ TargetSrt.tm ++ Γ) Θ}
    {σ : Sub TSig Θ Γ} {vals : Fin δ → Term TSig Γ .tm}
    (hM : SubMatchesVals ρ σ vals) (y : Term TSig Γ .tm) :
    SubMatchesVals (liftRen1 ρ) (extendSub1 σ y) (consVal y vals) := by
  constructor
  · intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, hk⟩ => exact hM.1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  · intro s v
    dsimp only [weakenVarBy, liftRen1, extendSub1]
    exact hM.2 s v

theorem subMatchesVals_each {Γ Θ : Ctx TSig} {δ : ℕ}
    {ρ : Ren TSig (List.replicate δ TargetSrt.tm ++ Γ) Θ}
    {σ : Sub TSig Θ Γ} {vals : Fin δ → Term TSig Γ .tm}
    (hM : SubMatchesVals ρ σ vals) (hd : Term TSig Γ .tm) (kNext : Term TSig Γ .cont0) :
    SubMatchesVals (fun s v => insertCont0Ren s (liftRen1 ρ s v))
      (extendSub2 σ hd kNext) (consVal hd vals) := by
  constructor
  · intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, hk⟩ => exact hM.1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  · intro s v
    cases s <;> exact hM.2 _ v

theorem bind_rename_evalHOPat {arities : List ℕ} {Γ Θ : Ctx TSig} {δ : ℕ}
    {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm}
    {ρ : Ren TSig (List.replicate δ TargetSrt.tm ++ Γ) Θ}
    {σ : Sub TSig Θ Γ} (hM : SubMatchesVals ρ σ vals)
    (p : HOPat Sg arities δ) :
    OSLF.Binding.bind σ (rename ρ (evalHOPat env p)) = evalPatAt env vals p := by
  have hSubEq : ∀ (d : ℕ) {Θ' : Ctx TSig}
      (ρ' : Ren TSig (List.replicate d TargetSrt.tm ++ Γ) Θ')
      (σ' : Sub TSig Θ' Γ) (vs : Fin d → Term TSig Γ .tm),
      SubMatchesVals ρ' σ' vs →
      (fun s v => σ' s (ρ' s v)) = localSub vs := by
    intro d
    induction d with
    | zero =>
        intro Θ' ρ' σ' vs h
        funext s v
        exact h.2 s v
    | succ d ih =>
        intro Θ' ρ' σ' vs h
        funext s v
        cases v with
        | zero => exact h.1 ⟨0, Nat.zero_lt_succ d⟩
        | succ w =>
            exact congrFun (congrFun (ih (fun s' u => ρ' s' (.succ u)) σ'
              (fun i => vs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
              ⟨fun i => h.1 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, h.2⟩) s) w
  unfold evalPatAt
  rw [OSLF.Binding.bind_rename]
  rw [hSubEq δ ρ σ vals hM]

theorem instantiate_lowerPremise (mask : DepNode Judg → Prop)
    {arities : List ℕ} {Γ : Ctx TSig} {extra : List (MetaArity TSig)}
    (assign : (v : (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).Names) →
      Term TSig ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity v).1
        ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity v).2)
    {δ : ℕ} {Θ : Ctx TSig}
    (ρ : Ren TSig (List.replicate δ TargetSrt.tm ++ Γ) Θ)
    {gP : Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity) Θ .hyp}
    {kP : Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity) Θ .cont0}
    (gG : Term TSig Θ .hyp) (kG : Term TSig Θ .cont0)
    (hg : instantiate (mkTAssign assign) gP = Rigid.includeTerm (ground TSig).arity gG)
    (hk : instantiate (mkTAssign assign) kP = Rigid.includeTerm (ground TSig).arity kG)
    (p : HOPremise Sg Judg arities δ) :
    instantiate (mkTAssign assign) (lowerPremise mask ρ gP kP p) =
      Rigid.includeTerm (ground TSig).arity (evalLowerPremise mask (patEnvOfAssign assign) ρ gG kG p) := by
  have hPat : ∀ {δ' : ℕ} {Θ' : Ctx TSig} (ρ' : Ren TSig (List.replicate δ' TargetSrt.tm ++ Γ) Θ')
      (q : HOPat Sg arities δ'),
      instantiate (mkTAssign assign) (rename ρ' (compileHOPat (extra := extra) q)) =
        Rigid.includeTerm (ground TSig).arity (rename ρ' (evalHOPat (patEnvOfAssign assign) q)) := by
    intro δ' Θ' ρ' q
    rw [ContextualFamily.instantiate_rename, instantiate_compileHOPat, includeTerm_rename]
  have hWk : ∀ {Θ' : Ctx TSig} {s : TargetSrt}
      {tP : Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ extra)).arity) Θ' s}
      {tG : Term TSig Θ' s},
      instantiate (mkTAssign assign) tP = Rigid.includeTerm (ground TSig).arity tG →
      instantiate (mkTAssign assign) (weaken (t := TargetSrt.tm) tP) =
        Rigid.includeTerm (ground TSig).arity (weaken (t := TargetSrt.tm) tG) := by
    intro Θ' s tP tG ht
    unfold weaken
    rw [ContextualFamily.instantiate_rename, ht, includeTerm_rename]
  induction p generalizing Θ with
  | ok =>
      simp only [lowerPremise, evalLowerPremise, gAct0, instantiate, instantiateArgs,
        Rigid.includeTerm, Rigid.includeArgs, hk]
  | eq s t rest ih =>
      simp only [lowerPremise, evalLowerPremise, gEq, gQCont0, instantiate, instantiateArgs,
        Rigid.includeTerm, Rigid.includeArgs, hPat, ih ρ gG kG hg hk]
  | equiv s t rest ih =>
      classical
      simp only [lowerPremise, evalLowerPremise, fExchangeM, gExchangeM]
      split_ifs
      · simp only [gExchangeH, gQCont1, gEq, gQCont0, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, hPat, hg, hWk (hPat ρ t), hWk (ih ρ gG kG hg hk)]
      · simp only [gExchange, gQCont1, gEq, gQCont0, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, hPat, hWk (hPat ρ t), hWk (ih ρ gG kG hg hk)]
  | step s t rest ih =>
      classical
      simp only [lowerPremise, evalLowerPremise, fFocusM, gFocusM]
      split_ifs
      · simp only [gFocusH, gMStep, gQCont1, gEq, gQCont0, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, hPat, hg, hWk (hPat ρ t), hWk (ih ρ gG kG hg hk)]
      · simp only [gFocus, gMStep, gQCont1, gEq, gQCont0, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, hPat, hWk (hPat ρ t), hWk (ih ρ gG kG hg hk)]
  | stepBind s rest ih =>
      classical
      simp only [lowerPremise, evalLowerPremise, fFocusM, gFocusM]
      split_ifs
      · simp only [gFocusH, gMStep, gQCont1, instantiate, instantiateArgs, Rigid.includeTerm,
          Rigid.includeArgs, hPat, hg, ih (liftRen1 ρ) (weaken gG) (weaken kG) (hWk hg) (hWk hk)]
      · simp only [gFocus, gMStep, gQCont1, instantiate, instantiateArgs, Rigid.includeTerm,
          Rigid.includeArgs, hPat, ih (liftRen1 ρ) (weaken gG) (weaken kG) (hWk hg) (hWk hk)]
  | path s t rest ih =>
      classical
      simp only [lowerPremise, evalLowerPremise, fReachM, gReachM]
      split_ifs
      · simp only [gReachH, gQCont0, instantiate, instantiateArgs, Rigid.includeTerm,
          Rigid.includeArgs, hPat, hg, ih ρ gG kG hg hk]
      · simp only [gReach, gQCont0, instantiate, instantiateArgs, Rigid.includeTerm,
          Rigid.includeArgs, hPat, ih ρ gG kG hg hk]
  | judg j arg rest ih =>
      classical
      simp only [lowerPremise, evalLowerPremise, fJudgM, gJudgM]
      split_ifs
      · simp only [gJudgH, gQCont0, instantiate, instantiateArgs, Rigid.includeTerm,
          Rigid.includeArgs, hPat, hg, ih ρ gG kG hg hk]
      · simp only [gJudg, gQCont0, instantiate, instantiateArgs, Rigid.includeTerm,
          Rigid.includeArgs, hPat, ih ρ gG kG hg hk]
  | each coll body rest ihB ihR =>
      have hWk2 : instantiate (mkTAssign assign) (weaken2TmCont0 (s₁ := TargetSrt.tm) (s₂ := TargetSrt.cont0) gP) =
          Rigid.includeTerm (ground TSig).arity (weaken2TmCont0 (s₁ := TargetSrt.tm) (s₂ := TargetSrt.cont0) gG) := by
        unfold weaken2TmCont0 weaken
        rw [ContextualFamily.instantiate_rename, ContextualFamily.instantiate_rename, hg,
          includeTerm_rename, includeTerm_rename]
      have hVar1 : instantiate (mkTAssign assign) (Term.var (S := signature TSig _) (Γ := .tm :: .cont0 :: Θ) (.succ .zero)) =
          Rigid.includeTerm (ground TSig).arity (.var (.succ .zero)) := rfl
      simp only [lowerPremise, evalLowerPremise, gEach, gQPred, gQCont0,
        instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, hPat,
        ihB (fun s v => insertCont0Ren s (liftRen1 ρ s v)) (weaken2TmCont0 gG) (.var (.succ .zero)) hWk2 hVar1,
        ihR ρ gG kG hg hk]
  | assuming j arg sb rest ihS ihR =>
      have hGCons : instantiate (mkTAssign assign) (fHCons j (rename ρ (compileHOPat arg)) gP) =
          Rigid.includeTerm (ground TSig).arity (gHCons j (rename ρ (evalHOPat (patEnvOfAssign assign) arg)) gG) := by
        simp only [gHCons, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, hPat, hg]
      have hKRest : instantiate (mkTAssign assign) (fQCont0 (lowerPremise mask ρ gP kP rest)) =
          Rigid.includeTerm (ground TSig).arity (gQCont0 (evalLowerPremise mask (patEnvOfAssign assign) ρ gG kG rest)) := by
        simp only [gQCont0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ihR ρ gG kG hg hk]
      exact ihS ρ _ _ hGCons hKRest
  | absent j arg rest ih =>
      classical
      simp only [lowerPremise, evalLowerPremise, fAbsentM, gAbsentM]
      split_ifs
      · simp only [gAbsentH, gQCont0, instantiate, instantiateArgs, Rigid.includeTerm,
          Rigid.includeArgs, hPat, hg, ih ρ gG kG hg hk]
      · simp only [gAbsent, gQCont0, instantiate, instantiateArgs, Rigid.includeTerm,
          Rigid.includeArgs, hPat, ih ρ gG kG hg hk]

end AtomHelpers

/-! ### Compiled Reflective Transform Rules & `GuardedWellFormedRule` Verification -/

section CompiledRules

variable {Sg : HOSig} {Judg : Type}

local notation "TSig" => targetSig Sg Judg

private abbrev gmOp {F : Frame TSig} {Γ : Ctx TSig} {s : TargetSrt}
    (o : TargetOp Sg Judg s) {args : Args (signature TSig F.arity) (targetArity o) Γ}
    (hArgs : GuardedMatchableArgs (S := TSig) (F := F) args) :
    GuardedMatchable (S := TSig) (F := F) (top o args) :=
  GuardedMatchable.op (S := TSig) (F := F) o hArgs

-- Generic WF constructors for our 4 rule shapes (eliminates repetitive boilerplate!)
private theorem mk1Rule_wf {F : Frame TSig} {Γ : Ctx TSig}
    (pat : Term (signature TSig F.arity) Γ .atom)
    (prods : List (Σ Δ : Ctx TSig, Term (signature TSig F.arity) Δ .atom))
    (hGM : GuardedMatchable pat) (hCov : ∀ v : F.Names, MentionsMeta v pat) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom
      { locals := F
        body := ⟨[observe pat], [], [], [], prods.map fun ⟨_, u⟩ => observe u⟩
        collect := [] } := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γ, pat, rfl, hGM⟩
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro obs hMem
    obtain ⟨⟨Δ, u⟩, _, rfl⟩ := List.mem_map.mp hMem
    exact ⟨Δ, u, rfl, fun v _ => .inl ⟨observe pat, List.mem_append_left _ List.mem_cons_self, hCov v⟩⟩
  · intro v hNot
    exact absurd (.inl ⟨observe pat, List.mem_append_left _ List.mem_cons_self, hCov v⟩) hNot

private theorem mkEqTellRule_wf {F : Frame TSig} {Γ Γt : Ctx TSig} {srt : TargetSrt} {Γp : Ctx TSig}
    (pat : Term (signature TSig F.arity) Γ .atom)
    (tL tR : Term (signature TSig F.arity) Γt srt)
    (prod : Term (signature TSig F.arity) Γp .atom)
    (hGM : GuardedMatchable pat) (hGMr : GuardedMatchable tR)
    (hCov : ∀ v : F.Names, MentionsMeta v pat) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom
      { locals := F
        body := ⟨[observe pat], [], [(observe tL, observe tR)], [], [observe prod]⟩
        collect := [] } := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γ, pat, rfl, hGM⟩
  · intro _ hMem; exact nomatch hMem
  · intro e hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γt, srt, tL, tR, rfl,
      fun v _ => ⟨observe pat, List.mem_append_left _ List.mem_cons_self, hCov v⟩, hGMr⟩
  · intro _ hMem; exact nomatch hMem
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γp, prod, rfl, fun v _ => .inl ⟨observe pat, List.mem_append_left _ List.mem_cons_self, hCov v⟩⟩
  · intro v hNot
    exact absurd (.inl ⟨observe pat, List.mem_append_left _ List.mem_cons_self, hCov v⟩) hNot

private theorem mkAbsentRule_wf {F : Frame TSig} {Γ Γc Γp : Ctx TSig}
    (pat : Term (signature TSig F.arity) Γ .atom)
    (chk : Term (signature TSig F.arity) Γc .atom)
    (prod : Term (signature TSig F.arity) Γp .atom)
    (hGM : GuardedMatchable pat) (hGMc : GuardedMatchable chk)
    (hCov : ∀ v : F.Names, MentionsMeta v pat) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom
      { locals := F
        body := ⟨[observe pat], [], [], [Check.predicate .none (observe chk)], [observe prod]⟩
        collect := [] } := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γ, pat, rfl, hGM⟩
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro c hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact Or.inr ⟨Γc, chk, rfl, hGMc⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γp, prod, rfl, fun v _ => .inl ⟨observe pat, List.mem_append_left _ List.mem_cons_self, hCov v⟩⟩
  · intro v hNot
    exact absurd (.inl ⟨observe pat, List.mem_append_left _ List.mem_cons_self, hCov v⟩) hNot

private theorem mk2TakeRule_wf {F : Frame TSig} {Γ₁ Γ₂ Γp : Ctx TSig}
    (pat1 : Term (signature TSig F.arity) Γ₁ .atom)
    (pat2 : Term (signature TSig F.arity) Γ₂ .atom)
    (prod : Term (signature TSig F.arity) Γp .atom)
    (hGM1 : GuardedMatchable pat1) (hGM2 : GuardedMatchable pat2)
    (hCov : ∀ v : F.Names, MentionsMeta v pat1 ∨ MentionsMeta v pat2) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom
      { locals := F
        body := ⟨[observe pat1, observe pat2], [], [], [], [observe prod]⟩
        collect := [] } := by
  have hInfo : ∀ v : F.Names, InfoVar (S := TSig)
      { locals := F
        body := ⟨[observe pat1, observe pat2], [], [], [], [observe prod]⟩
        collect := [] } v := by
    intro v
    rcases hCov v with h1 | h2
    · exact .inl ⟨observe pat1, List.mem_append_left _ List.mem_cons_self, h1⟩
    · exact .inl ⟨observe pat2, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), h2⟩
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact ⟨Γ₁, pat1, rfl, hGM1⟩
    · exact ⟨Γ₂, pat2, rfl, hGM2⟩
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γp, prod, rfl, fun v _ => hInfo v⟩
  · intro v hNot; exact absurd (hInfo v) hNot

-- Helper for proving `MentionsMeta` of generator `i`
private theorem ment_gen {ar : List (MetaArity TSig)} (i : Fin ar.length) :
    MentionsMeta (F := tFrameOf ar) i (tmv i) :=
  (mentionsMeta_generator_iff (F := tFrameOf ar) i i).mpr rfl

/-- Syntactic equality guard rule: `(take (eq $s $t $k)) (tell (= $s $t)) (make (* $k))`. -/
def ruleEqAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .cont0)]
  { locals := tFrameOf ar
    body := ⟨[observe (fEq (tmv ⟨0, by simp [ar]⟩) (tmv ⟨1, by simp [ar]⟩) (tmv ⟨2, by simp [ar]⟩))],
      [], [(observe (tmv ⟨0, by simp [ar]⟩), observe (tmv ⟨1, by simp [ar]⟩))],
      [], [observe (fAct0 (tmv ⟨2, by simp [ar]⟩))]⟩
    collect := [] }

/-- Pointwise `each` base rule (empty collection): `(take (each nil $p $k)) (make (* $k))`. -/
def ruleEachEmptyAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .pred), (Γ, .cont0)]
  { locals := tFrameOf ar
    body := ⟨[observe (fEach (top .tCNil .nil) (tmv ⟨0, by simp [ar]⟩) (tmv ⟨1, by simp [ar]⟩))],
      [], [], [], [observe (fAct0 (tmv ⟨1, by simp [ar]⟩))]⟩
    collect := [] }

/-- Pointwise `each` step rule via native HO continuation passing:
`(take (each (cons $hd $tl) (@pred (x k. $B)) $k)) (make $B[$hd, (@ (each $tl (@pred (x k. $B)) $k))])`. -/
def ruleEachConsAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (.tm :: .cont0 :: Γ, .atom), (Γ, .cont0)]
  let hd := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let tl := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let body := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fEach (top .tCCons (.cons hd (.cons tl .nil))) (fQPred body) k)],
      [], [], [],
      [observe (tAppPred (F := tFrameOf ar) ⟨2, by simp [ar]⟩ rfl hd
        (fQCont0 (fEach tl (fQPred body) k)))]⟩
    collect := [] }

-- Generic single-pass `$mode` congruence rules (context-free `aFocus`)
def ruleFocusUnaryAt (Γ : Ctx TSig) (u : Sg.Unary) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let a := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocus m (top (.tUnary u) (.cons a .nil)) k)],
      [], [], [],
      [observe (fFocus m a (fQCont1 (fAct1 (weaken k) (top (.tUnary u) (.cons (.var .zero) .nil)))))]⟩
    collect := [] }

def ruleFocusBinLAt (Γ : Ctx TSig) (b : Sg.Binary) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let a := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let c := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocus m (top (.tBinary b) (.cons a (.cons c .nil))) k)],
      [], [], [],
      [observe (fFocus m a (fQCont1 (fAct1 (weaken k)
        (top (.tBinary b) (.cons (.var .zero) (.cons (weaken c) .nil))))))]⟩
    collect := [] }

def ruleFocusBinRAt (Γ : Ctx TSig) (b : Sg.Binary) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let a := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let c := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocus m (top (.tBinary b) (.cons a (.cons c .nil))) k)],
      [], [], [],
      [observe (fFocus m c (fQCont1 (fAct1 (weaken k)
        (top (.tBinary b) (.cons (weaken a) (.cons (.var .zero) .nil))))))]⟩
    collect := [] }

def ruleFocusCConsHdAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let hd := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let tl := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocus m (top .tCCons (.cons hd (.cons tl .nil))) k)],
      [], [], [],
      [observe (fFocus m hd (fQCont1 (fAct1 (weaken k)
        (top .tCCons (.cons (.var .zero) (.cons (weaken tl) .nil))))))]⟩
    collect := [] }

def ruleFocusCConsTlAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let hd := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let tl := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocus m (top .tCCons (.cons hd (.cons tl .nil))) k)],
      [], [], [],
      [observe (fFocus m tl (fQCont1 (fAct1 (weaken k)
        (top .tCCons (.cons (weaken hd) (.cons (.var .zero) .nil))))))]⟩
    collect := [] }

def ruleFocusBinderEnterAt (Γ : Ctx TSig) (l : Sg.Binder) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (.tm :: Γ, .tm), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let body := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocus m (top (.tBinder l) (.cons body .nil)) k)],
      [], [], [],
      [observe (fUnderBinder l k),
       observe (fFocus (weaken m) body (fQCont1 (fRet (.var .zero))))]⟩
    collect := [] }

def ruleFocusBindBinLAt (Γ : Ctx TSig) (bb : Sg.BindBin) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (.tm :: Γ, .tm), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let e := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let body := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocus m (top (.tBindBin bb) (.cons e (.cons body .nil))) k)],
      [], [], [],
      [observe (fFocus m e (fQCont1 (fAct1 (weaken k)
        (top (.tBindBin bb) (.cons (.var .zero)
          (.cons (rename (liftRen (fun _ v => Var.succ v) [TargetSrt.tm]) body) .nil))))))]⟩
    collect := [] }

def ruleFocusBindBinREnterAt (Γ : Ctx TSig) (bb : Sg.BindBin) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (.tm :: Γ, .tm), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let e := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let body := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocus m (top (.tBindBin bb) (.cons e (.cons body .nil))) k)],
      [], [], [],
      [observe (fUnderBindBin bb e k),
       observe (fFocus (weaken m) body (fQCont1 (fRet (.var .zero))))]⟩
    collect := [] }

-- Generic single-pass `$mode` congruence rules (context-threaded `aFocusH`)
def ruleFocusHUnaryAt (Γ : Ctx TSig) (u : Sg.Unary) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let a := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocusH m (top (.tUnary u) (.cons a .nil)) g k)],
      [], [], [],
      [observe (fFocusH m a g (fQCont1 (fAct1 (weaken k) (top (.tUnary u) (.cons (.var .zero) .nil)))))]⟩
    collect := [] }

def ruleFocusHBinLAt (Γ : Ctx TSig) (b : Sg.Binary) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let a := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let c := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨3, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨4, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocusH m (top (.tBinary b) (.cons a (.cons c .nil))) g k)],
      [], [], [],
      [observe (fFocusH m a g (fQCont1 (fAct1 (weaken k)
        (top (.tBinary b) (.cons (.var .zero) (.cons (weaken c) .nil))))))]⟩
    collect := [] }

def ruleFocusHBinRAt (Γ : Ctx TSig) (b : Sg.Binary) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let a := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let c := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨3, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨4, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocusH m (top (.tBinary b) (.cons a (.cons c .nil))) g k)],
      [], [], [],
      [observe (fFocusH m c g (fQCont1 (fAct1 (weaken k)
        (top (.tBinary b) (.cons (weaken a) (.cons (.var .zero) .nil))))))]⟩
    collect := [] }

def ruleFocusHCConsHdAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let hd := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let tl := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨3, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨4, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocusH m (top .tCCons (.cons hd (.cons tl .nil))) g k)],
      [], [], [],
      [observe (fFocusH m hd g (fQCont1 (fAct1 (weaken k)
        (top .tCCons (.cons (.var .zero) (.cons (weaken tl) .nil))))))]⟩
    collect := [] }

def ruleFocusHCConsTlAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let hd := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let tl := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨3, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨4, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocusH m (top .tCCons (.cons hd (.cons tl .nil))) g k)],
      [], [], [],
      [observe (fFocusH m tl g (fQCont1 (fAct1 (weaken k)
        (top .tCCons (.cons (weaken hd) (.cons (.var .zero) .nil))))))]⟩
    collect := [] }

def ruleFocusHBinderEnterAt (Γ : Ctx TSig) (l : Sg.Binder) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (.tm :: Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let body := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocusH m (top (.tBinder l) (.cons body .nil)) g k)],
      [], [], [],
      [observe (fUnderBinder l k),
       observe (fFocusH (weaken m) body (weaken g) (fQCont1 (fRet (.var .zero))))]⟩
    collect := [] }

def ruleFocusHBindBinLAt (Γ : Ctx TSig) (bb : Sg.BindBin) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (.tm :: Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let e := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let body := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨3, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨4, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocusH m (top (.tBindBin bb) (.cons e (.cons body .nil))) g k)],
      [], [], [],
      [observe (fFocusH m e g (fQCont1 (fAct1 (weaken k)
        (top (.tBindBin bb) (.cons (.var .zero)
          (.cons (rename (liftRen (fun _ v => Var.succ v) [TargetSrt.tm]) body) .nil))))))]⟩
    collect := [] }

def ruleFocusHBindBinREnterAt (Γ : Ctx TSig) (bb : Sg.BindBin) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (.tm :: Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let m := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let e := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let body := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨3, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨4, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocusH m (top (.tBindBin bb) (.cons e (.cons body .nil))) g k)],
      [], [], [],
      [observe (fUnderBindBin bb e k),
       observe (fFocusH (weaken m) body (weaken g) (fQCont1 (fRet (.var .zero))))]⟩
    collect := [] }

-- Shared native binder exit rules
def ruleFocusBinderExitAt (Γ : Ctx TSig) (l : Sg.Binder) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .cont1), (.tm :: Γ, .tm)]
  let k := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let body' := tmv (arities := ar) ⟨1, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fUnderBinder l k), observe (fRet body')],
      [], [], [],
      [observe (fAct1 k (top (.tBinder l) (.cons body' .nil)))]⟩
    collect := [] }

def ruleFocusBindBinRExitAt (Γ : Ctx TSig) (bb : Sg.BindBin) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1), (.tm :: Γ, .tm)]
  let e := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let body' := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fUnderBindBin bb e k), observe (fRet body')],
      [], [], [],
      [observe (fAct1 k (top (.tBindBin bb) (.cons e (.cons body' .nil))))]⟩
    collect := [] }

-- Equational exchange (`(same)` zero-or-more times)
def ruleExchangeStayAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨1, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fExchange s k)], [], [], [], [observe (fAct1 k s)]⟩
    collect := [] }

def ruleExchangeStepAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨1, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fExchange s k)], [], [], [],
      [observe (fFocus fMSame s (fQCont1 (fExchange (.var .zero) (weaken k))))]⟩
    collect := [] }

def ruleExchangeHStayAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fExchangeH s g k)], [], [], [], [observe (fAct1 k s)]⟩
    collect := [] }

def ruleExchangeHStepAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fExchangeH s g k)], [], [], [],
      [observe (fFocusH fMSame s g (fQCont1 (fExchangeH (.var .zero) (weaken g) (weaken k))))]⟩
    collect := [] }

-- Step modulo conditional equations (`(step)` = `(exchange) ; (rawStep) ; (exchange)`)
noncomputable def ruleFocusStepModAt (mask : DepNode Judg → Prop) (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨1, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocus fMStep s k)], [], [], [],
      [observe (fExchangeM mask s fHNil
        (fQCont1 (fFocus fMRawStep (.var .zero)
          (fQCont1 (fExchangeM mask (.var .zero) fHNil (weaken (weaken k)))))))]⟩
    collect := [] }

noncomputable def ruleFocusHStepModAt (mask : DepNode Judg → Prop) (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fFocusH fMStep s g k)], [], [], [],
      [observe (fExchangeM mask s g
        (fQCont1 (fFocusH fMRawStep (.var .zero) (weaken g)
          (fQCont1 (fExchangeM mask (.var .zero) (weaken (weaken g)) (weaken (weaken k)))))))]⟩
    collect := [] }

-- 2-rule nondeterministic `reach` (`~>*`) modulo equations (Pillar 4)
def ruleReachStayAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .cont0)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let t := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fReach s t k)], [], [(observe s, observe t)], [], [observe (fAct0 k)]⟩
    collect := [] }

def ruleReachStepAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .cont0)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let z := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fReach s z k)], [], [], [],
      [observe (fFocus fMStep s (fQCont1 (fReach (.var .zero) (weaken z) (weaken k))))]⟩
    collect := [] }

def ruleReachHStayAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let t := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fReachH s t g k)], [], [(observe s, observe t)], [], [observe (fAct0 k)]⟩
    collect := [] }

def ruleReachHStepAt (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
  let s := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let z := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fReachH s z g k)], [], [], [],
      [observe (fFocusH fMStep s g (fQCont1 (fReachH (.var .zero) (weaken z) (weaken g) (weaken k))))]⟩
    collect := [] }

-- Local assumption lookup rules (only emitted for `mask (.judg j)`)
def ruleJudgToHypAt (Γ : Ctx TSig) (j : Judg) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
  let a := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fJudgH j a g k)], [], [], [], [observe (fHypLookup j a g k)]⟩
    collect := [] }

def ruleHypHitAt (Γ : Ctx TSig) (j : Judg) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
  let a := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let b := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fHypLookup j a (fHCons j b g) k)], [], [(observe a, observe b)], [],
      [observe (fAct0 k)]⟩
    collect := [] }

def ruleHypSkipAt (Γ : Ctx TSig) (j j' : Judg) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
  let a := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let b := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fHypLookup j a (fHCons j' b g) k)], [], [], [],
      [observe (fHypLookup j a g k)]⟩
    collect := [] }

-- Stratified `absent` rules via native `Check.predicate .none` on lower-stratum `aDerived`/`aDerivedH`
def ruleAbsentAt (Γ : Ctx TSig) (j : Judg) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont0)]
  let a := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨1, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fAbsent j a k)], [], [], [Check.predicate .none (observe (fDerived j a))],
      [observe (fAct0 k)]⟩
    collect := [] }

def ruleAbsentHAt (Γ : Ctx TSig) (j : Judg) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
  let a := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let g := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨2, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fAbsentH j a g k)], [], [], [Check.predicate .none (observe (fDerivedH j a g))],
      [observe (fAct0 k)]⟩
    collect := [] }

-- Theory declaration compilation (conditional equations in BOTH orientations, rewrites, inferences)
-- ALL lowered through ONE single `lowerPremise`!
def extraIdx0 {arities : List ℕ} {Γ : Ctx TSig} (e0 : MetaArity TSig) (es : List (MetaArity TSig)) :
    Fin (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es)).length :=
  ⟨arities.length, by simp [patMetaArities]⟩

def extraIdx1 {arities : List ℕ} {Γ : Ctx TSig} (e0 e1 : MetaArity TSig) :
    Fin (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1]).length :=
  ⟨arities.length + 1, by simp [patMetaArities]⟩

theorem extraIdx0_arity {arities : List ℕ} {Γ : Ctx TSig} (e0 : MetaArity TSig) (es : List (MetaArity TSig)) :
    (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es))).arity
      (extraIdx0 e0 es) = e0 := by
  have hLen : (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ).length = arities.length := by
    simp [patMetaArities]
  simp [extraIdx0, List.getElem_append_right (by omega : (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ).length ≤ arities.length), hLen]

theorem extraIdx1_arity {arities : List ℕ} {Γ : Ctx TSig} (e0 e1 : MetaArity TSig) :
    (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])).arity
      (extraIdx1 e0 e1) = e1 := by
  have hLen : (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ).length = arities.length := by
    simp [patMetaArities]
  simp [extraIdx1, List.getElem_append_right (by omega : (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ).length ≤ arities.length + 1), hLen]

def extraGen0 {arities : List ℕ} {Γ : Ctx TSig} (e0 : MetaArity TSig) (es : List (MetaArity TSig)) :
    Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es))).arity)
      e0.1 e0.2 :=
  cast (congrArg (fun p : MetaArity TSig =>
      Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es))).arity) p.1 p.2)
    (extraIdx0_arity e0 es)) (tmv (extraIdx0 e0 es))

def extraGen1 {arities : List ℕ} {Γ : Ctx TSig} (e0 e1 : MetaArity TSig) :
    Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])).arity)
      e1.1 e1.2 :=
  cast (congrArg (fun p : MetaArity TSig =>
      Term (signature TSig (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])).arity) p.1 p.2)
    (extraIdx1_arity e0 e1)) (tmv (extraIdx1 e0 e1))

private theorem extraGen0_gm {arities : List ℕ} {Γ : Ctx TSig} (e0 : MetaArity TSig) (es : List (MetaArity TSig)) :
    GuardedMatchable (extraGen0 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) e0 es) := by
  let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es))
  have h : ∀ (p : MetaArity TSig) (hp : F.arity (extraIdx0 e0 es) = p),
      GuardedMatchable (cast (congrArg (fun q : MetaArity TSig => Term (signature TSig F.arity) q.1 q.2) hp)
        (tmv (extraIdx0 e0 es))) := by
    rintro _ rfl; exact .gen _
  exact h e0 (extraIdx0_arity e0 es)

private theorem extraGen1_gm {arities : List ℕ} {Γ : Ctx TSig} (e0 e1 : MetaArity TSig) :
    GuardedMatchable (extraGen1 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) e0 e1) := by
  let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])
  have h : ∀ (p : MetaArity TSig) (hp : F.arity (extraIdx1 e0 e1) = p),
      GuardedMatchable (cast (congrArg (fun q : MetaArity TSig => Term (signature TSig F.arity) q.1 q.2) hp)
        (tmv (extraIdx1 e0 e1))) := by
    rintro _ rfl; exact .gen _
  exact h e1 (extraIdx1_arity e0 e1)

private theorem extraGen0_ment {arities : List ℕ} {Γ : Ctx TSig} (e0 : MetaArity TSig) (es : List (MetaArity TSig)) :
    MentionsMeta (extraIdx0 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) e0 es)
      (extraGen0 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) e0 es) := by
  let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es))
  have h : ∀ (p : MetaArity TSig) (hp : F.arity (extraIdx0 e0 es) = p),
      MentionsMeta (extraIdx0 e0 es)
        (cast (congrArg (fun q : MetaArity TSig => Term (signature TSig F.arity) q.1 q.2) hp)
          (tmv (extraIdx0 e0 es))) := by
    rintro _ rfl; exact ment_gen _
  exact h e0 (extraIdx0_arity e0 es)

private theorem extraGen1_ment {arities : List ℕ} {Γ : Ctx TSig} (e0 e1 : MetaArity TSig) :
    MentionsMeta (extraIdx1 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) e0 e1)
      (extraGen1 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) e0 e1) := by
  let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])
  have h : ∀ (p : MetaArity TSig) (hp : F.arity (extraIdx1 e0 e1) = p),
      MentionsMeta (extraIdx1 e0 e1)
        (cast (congrArg (fun q : MetaArity TSig => Term (signature TSig F.arity) q.1 q.2) hp)
          (tmv (extraIdx1 e0 e1))) := by
    rintro _ rfl; exact ment_gen _
  exact h e1 (extraIdx1_arity e0 e1)

private theorem instantiate_extraGen0 {arities : List ℕ} {Γ : Ctx TSig}
    (e0 : MetaArity TSig) (es : List (MetaArity TSig))
    (assign : (v : (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es))).Names) →
      Term TSig ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es))).arity v).1
        ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es))).arity v).2) :
    instantiate (mkTAssign assign) (extraGen0 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) e0 es) =
      Rigid.includeTerm (ground TSig).arity
        (cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2) (extraIdx0_arity e0 es))
          (assign (extraIdx0 e0 es))) := by
  let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ (e0 :: es))
  have h : ∀ (p : MetaArity TSig) (hp : F.arity (extraIdx0 e0 es) = p),
      instantiate (mkTAssign assign)
        (cast (congrArg (fun q : MetaArity TSig => Term (signature TSig F.arity) q.1 q.2) hp)
          (tmv (extraIdx0 e0 es))) =
      Rigid.includeTerm (ground TSig).arity
        (cast (congrArg (fun q : MetaArity TSig => Term TSig q.1 q.2) hp) (assign (extraIdx0 e0 es))) := by
    rintro _ rfl
    exact instantiate_generator (mkTAssign assign) (extraIdx0 e0 es)
  exact h e0 (extraIdx0_arity e0 es)

private theorem instantiate_extraGen1 {arities : List ℕ} {Γ : Ctx TSig}
    (e0 e1 : MetaArity TSig)
    (assign : (v : (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])).Names) →
      Term TSig ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])).arity v).1
        ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])).arity v).2) :
    instantiate (mkTAssign assign) (extraGen1 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) e0 e1) =
      Rigid.includeTerm (ground TSig).arity
        (cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2) (extraIdx1_arity e0 e1))
          (assign (extraIdx1 e0 e1))) := by
  let F := tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])
  have h : ∀ (p : MetaArity TSig) (hp : F.arity (extraIdx1 e0 e1) = p),
      instantiate (mkTAssign assign)
        (cast (congrArg (fun q : MetaArity TSig => Term (signature TSig F.arity) q.1 q.2) hp)
          (tmv (extraIdx1 e0 e1))) =
      Rigid.includeTerm (ground TSig).arity
        (cast (congrArg (fun q : MetaArity TSig => Term TSig q.1 q.2) hp) (assign (extraIdx1 e0 e1))) := by
    rintro _ rfl
    exact instantiate_generator (mkTAssign assign) (extraIdx1 e0 e1)
  exact h e1 (extraIdx1_arity e0 e1)

noncomputable def ruleEqDirAt (mask : DepNode Judg → Prop) (Γ : Ctx TSig)
    (arities : List ℕ) (lhs rhs : HOPat Sg arities 0) (prems : HOPremise Sg Judg arities 0) :
    Rule (Terms TSig) :=
  let extra : List (MetaArity TSig) := [(Γ, .cont1)]
  let k : Term (signature TSig (tFrameOf (patMetaArities arities Γ ++ extra)).arity) Γ .cont1 :=
    extraGen0 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) (Γ, .cont1) []
  { locals := tFrameOf (patMetaArities arities Γ ++ extra)
    body := ⟨[observe (fFocus fMSame (compileHOPat (extra := extra) lhs) k)],
      [], [], [],
      [observe (lowerPremise (extra := extra) (δ := 0) (Θ := Γ) mask (fun _ v => v) fHNil
        (fQCont0 (fAct1 k (compileHOPat (extra := extra) rhs))) prems)]⟩
    collect := [] }

noncomputable def ruleEqHDirAt (mask : DepNode Judg → Prop) (Γ : Ctx TSig)
    (arities : List ℕ) (lhs rhs : HOPat Sg arities 0) (prems : HOPremise Sg Judg arities 0) :
    Rule (Terms TSig) :=
  let extra : List (MetaArity TSig) := [(Γ, .hyp), (Γ, .cont1)]
  let g : Term (signature TSig (tFrameOf (patMetaArities arities Γ ++ extra)).arity) Γ .hyp :=
    extraGen0 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont1)]
  let k : Term (signature TSig (tFrameOf (patMetaArities arities Γ ++ extra)).arity) Γ .cont1 :=
    extraGen1 (Sg := Sg) (Judg := Judg) (arities := arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1)
  { locals := tFrameOf (patMetaArities arities Γ ++ extra)
    body := ⟨[observe (fFocusH fMSame (compileHOPat (extra := extra) lhs) g k)],
      [], [], [],
      [observe (lowerPremise (extra := extra) (δ := 0) (Θ := Γ) mask (fun _ v => v) g
        (fQCont0 (fAct1 k (compileHOPat (extra := extra) rhs))) prems)]⟩
    collect := [] }

noncomputable def ruleRewriteAt (mask : DepNode Judg → Prop) (Γ : Ctx TSig)
    (rw : RewriteDecl Sg Judg) : Rule (Terms TSig) :=
  let extra : List (MetaArity TSig) := [(Γ, .cont1)]
  let k : Term (signature TSig (tFrameOf (patMetaArities rw.arities Γ ++ extra)).arity) Γ .cont1 :=
    extraGen0 (Sg := Sg) (Judg := Judg) (arities := rw.arities) (Γ := Γ) (Γ, .cont1) []
  { locals := tFrameOf (patMetaArities rw.arities Γ ++ extra)
    body := ⟨[observe (fFocus fMRawStep (compileHOPat (extra := extra) rw.lhs) k)],
      [], [], [],
      [observe (lowerPremise (extra := extra) (δ := 0) (Θ := Γ) mask (fun _ v => v) fHNil
        (fQCont0 (fAct1 k (compileHOPat (extra := extra) rw.rhs))) rw.premises)]⟩
    collect := [] }

noncomputable def ruleRewriteHAt (mask : DepNode Judg → Prop) (Γ : Ctx TSig)
    (rw : RewriteDecl Sg Judg) : Rule (Terms TSig) :=
  let extra : List (MetaArity TSig) := [(Γ, .hyp), (Γ, .cont1)]
  let g : Term (signature TSig (tFrameOf (patMetaArities rw.arities Γ ++ extra)).arity) Γ .hyp :=
    extraGen0 (Sg := Sg) (Judg := Judg) (arities := rw.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont1)]
  let k : Term (signature TSig (tFrameOf (patMetaArities rw.arities Γ ++ extra)).arity) Γ .cont1 :=
    extraGen1 (Sg := Sg) (Judg := Judg) (arities := rw.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1)
  { locals := tFrameOf (patMetaArities rw.arities Γ ++ extra)
    body := ⟨[observe (fFocusH fMRawStep (compileHOPat (extra := extra) rw.lhs) g k)],
      [], [], [],
      [observe (lowerPremise (extra := extra) (δ := 0) (Θ := Γ) mask (fun _ v => v) g
        (fQCont0 (fAct1 k (compileHOPat (extra := extra) rw.rhs))) rw.premises)]⟩
    collect := [] }

noncomputable def ruleInfAt (mask : DepNode Judg → Prop) (Γ : Ctx TSig)
    (inf : InfDecl Sg Judg) : Rule (Terms TSig) :=
  let extra : List (MetaArity TSig) := [(Γ, .cont0)]
  let k : Term (signature TSig (tFrameOf (patMetaArities inf.arities Γ ++ extra)).arity) Γ .cont0 :=
    extraGen0 (Sg := Sg) (Judg := Judg) (arities := inf.arities) (Γ := Γ) (Γ, .cont0) []
  { locals := tFrameOf (patMetaArities inf.arities Γ ++ extra)
    body := ⟨[observe (fJudg inf.head (compileHOPat (extra := extra) inf.arg) k)],
      [], [], [],
      [observe (lowerPremise (extra := extra) (δ := 0) (Θ := Γ) mask (fun _ v => v) fHNil k inf.premises)]⟩
    collect := [] }

noncomputable def ruleInfHAt (mask : DepNode Judg → Prop) (Γ : Ctx TSig)
    (inf : InfDecl Sg Judg) : Rule (Terms TSig) :=
  let extra : List (MetaArity TSig) := [(Γ, .hyp), (Γ, .cont0)]
  let g : Term (signature TSig (tFrameOf (patMetaArities inf.arities Γ ++ extra)).arity) Γ .hyp :=
    extraGen0 (Sg := Sg) (Judg := Judg) (arities := inf.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont0)]
  let k : Term (signature TSig (tFrameOf (patMetaArities inf.arities Γ ++ extra)).arity) Γ .cont0 :=
    extraGen1 (Sg := Sg) (Judg := Judg) (arities := inf.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont0)
  { locals := tFrameOf (patMetaArities inf.arities Γ ++ extra)
    body := ⟨[observe (fJudgH inf.head (compileHOPat (extra := extra) inf.arg) g k)],
      [], [], [],
      [observe (lowerPremise (extra := extra) (δ := 0) (Θ := Γ) mask (fun _ v => v) g k inf.premises)]⟩
    collect := [] }

/-- Inductive characterization of EVERY compiled HO Reflective Transform rule of `(T, mask)`. -/
inductive InCompiledProgram (T : Theory Sg Judg) (mask : DepNode Judg → Prop) :
    Rule (Terms TSig) → Prop where
  | act0 (Γ : Ctx TSig) : InCompiledProgram T mask (ruleAct0At Γ)
  | act1 (Γ : Ctx TSig) : InCompiledProgram T mask (ruleAct1At Γ)
  | eq (Γ : Ctx TSig) : InCompiledProgram T mask (ruleEqAt Γ)
  | eachEmpty (Γ : Ctx TSig) : InCompiledProgram T mask (ruleEachEmptyAt Γ)
  | eachCons (Γ : Ctx TSig) : InCompiledProgram T mask (ruleEachConsAt Γ)
  -- Context-free single-pass `$mode` congruence
  | focusUnary (Γ : Ctx TSig) (u : Sg.Unary) (h : ¬ mask .eqStep ∨ ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusUnaryAt Γ u)
  | focusBinL (Γ : Ctx TSig) (b : Sg.Binary) (h : ¬ mask .eqStep ∨ ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusBinLAt Γ b)
  | focusBinR (Γ : Ctx TSig) (b : Sg.Binary) (h : ¬ mask .eqStep ∨ ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusBinRAt Γ b)
  | focusCConsHd (Γ : Ctx TSig) (h : ¬ mask .eqStep ∨ ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusCConsHdAt Γ)
  | focusCConsTl (Γ : Ctx TSig) (h : ¬ mask .eqStep ∨ ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusCConsTlAt Γ)
  | focusBinderEnter (Γ : Ctx TSig) (l : Sg.Binder) (h : ¬ mask .eqStep ∨ ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusBinderEnterAt Γ l)
  | focusBindBinL (Γ : Ctx TSig) (bb : Sg.BindBin) (h : ¬ mask .eqStep ∨ ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusBindBinLAt Γ bb)
  | focusBindBinREnter (Γ : Ctx TSig) (bb : Sg.BindBin) (h : ¬ mask .eqStep ∨ ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusBindBinREnterAt Γ bb)
  -- Context-threaded single-pass `$mode` congruence
  | focusHUnary (Γ : Ctx TSig) (u : Sg.Unary) (h : mask .eqStep ∨ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusHUnaryAt Γ u)
  | focusHBinL (Γ : Ctx TSig) (b : Sg.Binary) (h : mask .eqStep ∨ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusHBinLAt Γ b)
  | focusHBinR (Γ : Ctx TSig) (b : Sg.Binary) (h : mask .eqStep ∨ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusHBinRAt Γ b)
  | focusHCConsHd (Γ : Ctx TSig) (h : mask .eqStep ∨ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusHCConsHdAt Γ)
  | focusHCConsTl (Γ : Ctx TSig) (h : mask .eqStep ∨ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusHCConsTlAt Γ)
  | focusHBinderEnter (Γ : Ctx TSig) (l : Sg.Binder) (h : mask .eqStep ∨ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusHBinderEnterAt Γ l)
  | focusHBindBinL (Γ : Ctx TSig) (bb : Sg.BindBin) (h : mask .eqStep ∨ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusHBindBinLAt Γ bb)
  | focusHBindBinREnter (Γ : Ctx TSig) (bb : Sg.BindBin) (h : mask .eqStep ∨ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusHBindBinREnterAt Γ bb)
  -- Shared native binder exit rules
  | focusBinderExit (Γ : Ctx TSig) (l : Sg.Binder) :
      InCompiledProgram T mask (ruleFocusBinderExitAt Γ l)
  | focusBindBinRExit (Γ : Ctx TSig) (bb : Sg.BindBin) :
      InCompiledProgram T mask (ruleFocusBindBinRExitAt Γ bb)
  -- Equational exchange
  | exchangeStay (Γ : Ctx TSig) (h : ¬ mask .eqStep) :
      InCompiledProgram T mask (ruleExchangeStayAt Γ)
  | exchangeStep (Γ : Ctx TSig) (h : ¬ mask .eqStep) :
      InCompiledProgram T mask (ruleExchangeStepAt Γ)
  | exchangeHStay (Γ : Ctx TSig) (h : mask .eqStep) :
      InCompiledProgram T mask (ruleExchangeHStayAt Γ)
  | exchangeHStep (Γ : Ctx TSig) (h : mask .eqStep) :
      InCompiledProgram T mask (ruleExchangeHStepAt Γ)
  -- Step modulo equations & 2-rule `reach`
  | focusStepMod (Γ : Ctx TSig) (h : ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusStepModAt mask Γ)
  | focusHStepMod (Γ : Ctx TSig) (h : mask .rewriteStep) :
      InCompiledProgram T mask (ruleFocusHStepModAt mask Γ)
  | reachStay (Γ : Ctx TSig) (h : ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleReachStayAt Γ)
  | reachStep (Γ : Ctx TSig) (h : ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleReachStepAt Γ)
  | reachHStay (Γ : Ctx TSig) (h : mask .rewriteStep) :
      InCompiledProgram T mask (ruleReachHStayAt Γ)
  | reachHStep (Γ : Ctx TSig) (h : mask .rewriteStep) :
      InCompiledProgram T mask (ruleReachHStepAt Γ)
  -- Local assumption lookup (ONLY inside `mask`)
  | judgToHyp (Γ : Ctx TSig) (j : Judg) (h : mask (.judg j)) :
      InCompiledProgram T mask (ruleJudgToHypAt Γ j)
  | hypHit (Γ : Ctx TSig) (j : Judg) (h : mask (.judg j)) :
      InCompiledProgram T mask (ruleHypHitAt Γ j)
  | hypSkip (Γ : Ctx TSig) (j j' : Judg) (h : mask (.judg j)) :
      InCompiledProgram T mask (ruleHypSkipAt Γ j j')
  -- Stratified `absent` via native `Check.predicate .none`
  | absentCF (Γ : Ctx TSig) (j : Judg) (h : ¬ mask (.judg j)) :
      InCompiledProgram T mask (ruleAbsentAt Γ j)
  | absentH (Γ : Ctx TSig) (j : Judg) (h : mask (.judg j)) :
      InCompiledProgram T mask (ruleAbsentHAt Γ j)
  -- Theory declarations (bidirectional conditional equations, rewrites, inferences)
  | eqFwd (Γ : Ctx TSig) (eq : EqDecl Sg Judg) (hMem : eq ∈ T.equations) (h : ¬ mask .eqStep) :
      InCompiledProgram T mask (ruleEqDirAt mask Γ eq.arities eq.lhs eq.rhs eq.premises)
  | eqRev (Γ : Ctx TSig) (eq : EqDecl Sg Judg) (hMem : eq ∈ T.equations) (h : ¬ mask .eqStep) :
      InCompiledProgram T mask (ruleEqDirAt mask Γ eq.arities eq.rhs eq.lhs eq.premises)
  | eqHFwd (Γ : Ctx TSig) (eq : EqDecl Sg Judg) (hMem : eq ∈ T.equations) (h : mask .eqStep) :
      InCompiledProgram T mask (ruleEqHDirAt mask Γ eq.arities eq.lhs eq.rhs eq.premises)
  | eqHRev (Γ : Ctx TSig) (eq : EqDecl Sg Judg) (hMem : eq ∈ T.equations) (h : mask .eqStep) :
      InCompiledProgram T mask (ruleEqHDirAt mask Γ eq.arities eq.rhs eq.lhs eq.premises)
  | rwCF (Γ : Ctx TSig) (rw : RewriteDecl Sg Judg) (hMem : rw ∈ T.rewrites) (h : ¬ mask .rewriteStep) :
      InCompiledProgram T mask (ruleRewriteAt mask Γ rw)
  | rwH (Γ : Ctx TSig) (rw : RewriteDecl Sg Judg) (hMem : rw ∈ T.rewrites) (h : mask .rewriteStep) :
      InCompiledProgram T mask (ruleRewriteHAt mask Γ rw)
  | infCF (Γ : Ctx TSig) (inf : InfDecl Sg Judg) (hMem : inf ∈ T.inferences) (h : ¬ mask (.judg inf.head)) :
      InCompiledProgram T mask (ruleInfAt mask Γ inf)
  | infH (Γ : Ctx TSig) (inf : InfDecl Sg Judg) (hMem : inf ∈ T.inferences) (h : mask (.judg inf.head)) :
      InCompiledProgram T mask (ruleInfHAt mask Γ inf)

/-- **The compiled HO Reflective Transform program** for `(T, mask)`. -/
def compileHOGSLT (T : Theory Sg Judg) (mask : DepNode Judg → Prop) :
    RuleSyntax.Program (Terms TSig) where
  Site := { r : Rule (Terms TSig) // InCompiledProgram T mask r }
  rule s := s.1

theorem mem_compileHOGSLT_iff {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {r : Rule (Terms TSig)} :
    r ∈ compileHOGSLT T mask ↔ InCompiledProgram T mask r :=
  ⟨fun ⟨⟨_, h⟩, hEq⟩ => hEq ▸ h, fun h => ⟨⟨r, h⟩, rfl⟩⟩

/-- Helper: every `Fin (arities.length + 1)` is either a pattern metavariable or `extraIdx0`. -/
private theorem fin_pat_or_extra0 {arities : List ℕ} {Γ : Ctx TSig} {e0 : MetaArity TSig}
    (v : Fin (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0]).length) :
    (∃ m : Fin arities.length, v = patMetaIdx m) ∨ v = extraIdx0 e0 [] := by
  have hLen : (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0]).length = arities.length + 1 := by
    simp [patMetaArities]
  have hvLt : v.1 < arities.length + 1 := hLen ▸ v.2
  by_cases hv : v.1 < arities.length
  · exact Or.inl ⟨⟨v.1, hv⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by dsimp [extraIdx0]; omega))

/-- Helper: every `Fin (arities.length + 2)` is either a pattern metavariable, `extraIdx0`, or `extraIdx1`. -/
private theorem fin_pat_or_extra01 {arities : List ℕ} {Γ : Ctx TSig} {e0 e1 : MetaArity TSig}
    (v : Fin (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1]).length) :
    (∃ m : Fin arities.length, v = patMetaIdx m) ∨ v = extraIdx0 e0 [e1] ∨ v = extraIdx1 e0 e1 := by
  have hLen : (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1]).length = arities.length + 2 := by
    simp [patMetaArities]
  have hvLt : v.1 < arities.length + 2 := hLen ▸ v.2
  by_cases hv : v.1 < arities.length
  · exact Or.inl ⟨⟨v.1, hv⟩, Fin.ext rfl⟩
  · by_cases hv1 : v.1 = arities.length
    · exact Or.inr (Or.inl (Fin.ext hv1))
    · exact Or.inr (Or.inr (Fin.ext (by dsimp [extraIdx1]; omega)))

/-- Every single rule in `compileHOGSLT T mask` is `GuardedWellFormedRule TargetSrt.atom`,
giving exact forward & backward strong bisimulation on `RuleSyntax.Transition`! -/
theorem compileHOGSLT_wf (T : Theory Sg Judg) (mask : DepNode Judg → Prop) :
    ∀ r ∈ compileHOGSLT T mask, GuardedWellFormedRule (S := TSig) TargetSrt.atom r := by
  intro r hr
  have hr' : InCompiledProgram T mask r := mem_compileHOGSLT_iff.mp hr
  cases hr' with
  | act0 Γ => exact ruleAct0At_wf Γ
  | act1 Γ => exact ruleAct1At_wf Γ
  | eq Γ =>
      exact mkEqTellRule_wf _ _ _ _
        (gmOp .aEq (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (.gen _)
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | eachEmpty Γ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aEach (.cons (gmOp .tCNil .nil) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨1, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | eachCons Γ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aEach (.cons (gmOp .tCCons (.cons (.gen _) (.cons (.gen _) .nil)))
          (.cons (gmOp .qPred (.cons (.gen _) .nil)) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (Or.inl (ment_gen _))
          | ⟨1, _⟩ => Or.inl (Or.inr (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusUnary Γ u _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (.gen _) (.cons (gmOp (.tUnary u) (.cons (.gen _) .nil)) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusBinL Γ b _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (.gen _) (.cons (gmOp (.tBinary b) (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusBinR Γ b _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (.gen _) (.cons (gmOp (.tBinary b) (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusCConsHd Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (.gen _) (.cons (gmOp .tCCons (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusCConsTl Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (.gen _) (.cons (gmOp .tCCons (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusBinderEnter Γ l _ =>
      exact mk1Rule_wf _ [⟨_, _⟩, ⟨_, _⟩]
        (gmOp .aFocus (.cons (.gen _) (.cons (gmOp (.tBinder l) (.cons (.gen _) .nil)) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusBindBinL Γ bb _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (.gen _) (.cons (gmOp (.tBindBin bb) (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusBindBinREnter Γ bb _ =>
      exact mk1Rule_wf _ [⟨_, _⟩, ⟨_, _⟩]
        (gmOp .aFocus (.cons (.gen _) (.cons (gmOp (.tBindBin bb) (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusHUnary Γ u _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (.gen _) (.cons (gmOp (.tUnary u) (.cons (.gen _) .nil)) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | focusHBinL Γ b _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (.gen _) (.cons (gmOp (.tBinary b) (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | focusHBinR Γ b _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (.gen _) (.cons (gmOp (.tBinary b) (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | focusHCConsHd Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (.gen _) (.cons (gmOp .tCCons (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | focusHCConsTl Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (.gen _) (.cons (gmOp .tCCons (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | focusHBinderEnter Γ l _ =>
      exact mk1Rule_wf _ [⟨_, _⟩, ⟨_, _⟩]
        (gmOp .aFocusH (.cons (.gen _) (.cons (gmOp (.tBinder l) (.cons (.gen _) .nil)) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | focusHBindBinL Γ bb _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (.gen _) (.cons (gmOp (.tBindBin bb) (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | focusHBindBinREnter Γ bb _ =>
      exact mk1Rule_wf _ [⟨_, _⟩, ⟨_, _⟩]
        (gmOp .aFocusH (.cons (.gen _) (.cons (gmOp (.tBindBin bb) (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | focusBinderExit Γ l =>
      exact mk2TakeRule_wf _ _ _
        (gmOp (.aUnderBinder l) (.cons (.gen _) .nil))
        (gmOp .aRet (.cons (.gen _) .nil))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (Or.inl (ment_gen _))
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _)))
  | focusBindBinRExit Γ bb =>
      exact mk2TakeRule_wf _ _ _
        (gmOp (.aUnderBindBin bb) (.cons (.gen _) (.cons (.gen _) .nil)))
        (gmOp .aRet (.cons (.gen _) .nil))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (Or.inl (ment_gen _))
          | ⟨1, _⟩ => Or.inl (Or.inr (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (ment_gen _)))
  | exchangeStay Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aExchange (.cons (.gen _) (.cons (.gen _) .nil)))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _)))
  | exchangeStep Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aExchange (.cons (.gen _) (.cons (.gen _) .nil)))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _)))
  | exchangeHStay Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aExchangeH (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | exchangeHStep Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aExchangeH (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusStepMod Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (gmOp .mStep .nil) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨1, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | focusHStepMod Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (gmOp .mStep .nil) (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨1, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | reachStay Γ _ =>
      exact mkEqTellRule_wf _ _ _ _
        (gmOp .aReach (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (.gen _)
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | reachStep Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aReach (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | reachHStay Γ _ =>
      exact mkEqTellRule_wf _ _ _ _
        (gmOp .aReachH (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (.gen _)
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | reachHStep Γ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aReachH (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _)))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl (ment_gen _)))))
  | judgToHyp Γ j _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp (.aJudgH j) (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | hypHit Γ j _ =>
      exact mkEqTellRule_wf _ _ _ _
        (gmOp (.aHypLookup j) (.cons (.gen _) (.cons (gmOp (.hCons j) (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))))
        (.gen _)
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | hypSkip Γ j j' _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp (.aHypLookup j) (.cons (.gen _) (.cons (gmOp (.hCons j') (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (Or.inl (ment_gen _)))
          | ⟨2, _⟩ => Or.inr (Or.inl (Or.inr (Or.inl (ment_gen _))))
          | ⟨3, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | absentCF Γ j _ =>
      exact mkAbsentRule_wf _ _ _
        (gmOp (.aAbsent j) (.cons (.gen _) (.cons (.gen _) .nil)))
        (gmOp (.aDerived j) (.cons (.gen _) .nil))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _)))
  | absentH Γ j _ =>
      exact mkAbsentRule_wf _ _ _
        (gmOp (.aAbsentH j) (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (gmOp (.aDerivedH j) (.cons (.gen _) (.cons (.gen _) .nil)))
        (fun v => match v with
          | ⟨0, _⟩ => Or.inl (ment_gen _)
          | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
          | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
  | eqFwd Γ eq _ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (gmOp .mSame .nil) (.cons (compileHOPat_guardedMatchable eq.lhsMatch) (.cons (extraGen0_gm _ _) .nil))))
        (fun v => by
          rcases fin_pat_or_extra0 v with ⟨m, rfl⟩ | rfl
          · exact Or.inr (Or.inl (compileHOPat_mentions (eq.lhsCov m)))
          · exact Or.inr (Or.inr (Or.inl (extraGen0_ment _ _))))
  | eqRev Γ eq _ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (gmOp .mSame .nil) (.cons (compileHOPat_guardedMatchable eq.rhsMatch) (.cons (extraGen0_gm _ _) .nil))))
        (fun v => by
          rcases fin_pat_or_extra0 v with ⟨m, rfl⟩ | rfl
          · exact Or.inr (Or.inl (compileHOPat_mentions (eq.rhsCov m)))
          · exact Or.inr (Or.inr (Or.inl (extraGen0_ment _ _))))
  | eqHFwd Γ eq _ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (gmOp .mSame .nil) (.cons (compileHOPat_guardedMatchable eq.lhsMatch) (.cons (extraGen0_gm _ _) (.cons (extraGen1_gm _ _) .nil)))))
        (fun v => by
          rcases fin_pat_or_extra01 v with ⟨m, rfl⟩ | rfl | rfl
          · exact Or.inr (Or.inl (compileHOPat_mentions (eq.lhsCov m)))
          · exact Or.inr (Or.inr (Or.inl (extraGen0_ment _ _)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (extraGen1_ment _ _)))))
  | eqHRev Γ eq _ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (gmOp .mSame .nil) (.cons (compileHOPat_guardedMatchable eq.rhsMatch) (.cons (extraGen0_gm _ _) (.cons (extraGen1_gm _ _) .nil)))))
        (fun v => by
          rcases fin_pat_or_extra01 v with ⟨m, rfl⟩ | rfl | rfl
          · exact Or.inr (Or.inl (compileHOPat_mentions (eq.rhsCov m)))
          · exact Or.inr (Or.inr (Or.inl (extraGen0_ment _ _)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (extraGen1_ment _ _)))))
  | rwCF Γ rw _ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocus (.cons (gmOp .mRawStep .nil) (.cons (compileHOPat_guardedMatchable rw.lhsMatch) (.cons (extraGen0_gm _ _) .nil))))
        (fun v => by
          rcases fin_pat_or_extra0 v with ⟨m, rfl⟩ | rfl
          · exact Or.inr (Or.inl (compileHOPat_mentions (rw.lhsCov m)))
          · exact Or.inr (Or.inr (Or.inl (extraGen0_ment _ _))))
  | rwH Γ rw _ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp .aFocusH (.cons (gmOp .mRawStep .nil) (.cons (compileHOPat_guardedMatchable rw.lhsMatch) (.cons (extraGen0_gm _ _) (.cons (extraGen1_gm _ _) .nil)))))
        (fun v => by
          rcases fin_pat_or_extra01 v with ⟨m, rfl⟩ | rfl | rfl
          · exact Or.inr (Or.inl (compileHOPat_mentions (rw.lhsCov m)))
          · exact Or.inr (Or.inr (Or.inl (extraGen0_ment _ _)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (extraGen1_ment _ _)))))
  | infCF Γ inf _ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp (.aJudg inf.head) (.cons (compileHOPat_guardedMatchable inf.argMatch) (.cons (extraGen0_gm _ _) .nil)))
        (fun v => by
          rcases fin_pat_or_extra0 v with ⟨m, rfl⟩ | rfl
          · exact Or.inl (compileHOPat_mentions (inf.argCov m))
          · exact Or.inr (Or.inl (extraGen0_ment _ _)))
  | infH Γ inf _ _ =>
      exact mk1Rule_wf _ [⟨_, _⟩]
        (gmOp (.aJudgH inf.head) (.cons (compileHOPat_guardedMatchable inf.argMatch) (.cons (extraGen0_gm _ _) (.cons (extraGen1_gm _ _) .nil))))
        (fun v => by
          rcases fin_pat_or_extra01 v with ⟨m, rfl⟩ | rfl | rfl
          · exact Or.inl (compileHOPat_mentions (inf.argCov m))
          · exact Or.inr (Or.inl (extraGen0_ment _ _))
          · exact Or.inr (Or.inr (Or.inl (extraGen1_ment _ _))))

end CompiledRules

/-! ### Completeness of `compileHOGSLT` (`compile_complete`) -/

section Completeness

variable {Sg : HOSig} {Judg : Type}

local notation "TSig" => targetSig Sg Judg

/-- Predicate distinguishing inert lower-stratum `aDerived`/`aDerivedH` background atoms. -/
def IsDerivedAtom : ScopedAtom TSig .atom → Prop
  | ⟨_, .op (.aDerived _) _⟩ => True
  | ⟨_, .op (.aDerivedH _) _⟩ => True
  | _ => False

/-- Predicate distinguishing saved native binder congruence frame atoms. -/
def IsFrameAtom : ScopedAtom TSig .atom → Prop
  | ⟨_, .op (.aUnderBinder _) _⟩ => True
  | ⟨_, .op (.aUnderBindBin _) _⟩ => True
  | _ => False

/-- Predicate distinguishing passive terminal output atoms (`aDone` / `aOk`). -/
def IsTerminalAtom : ScopedAtom TSig .atom → Prop
  | ⟨_, .op .aDone _⟩ => True
  | ⟨_, .op .aOk _⟩ => True
  | _ => False

/-- A ground lower-stratum query `(ctx, judg, hyp, arg)` checked by `absent`. -/
structure LowerQuery (Sg : HOSig) (Judg : Type) where
  ctx : Ctx (targetSig Sg Judg)
  judg : Judg
  hyp : Term (targetSig Sg Judg) ctx .hyp
  arg : Term (targetSig Sg Judg) ctx .tm

/-- **On-Demand Scoped Lower Background (`ScopedLowerBackground`)**:
a finite inert background multiset `Bg` whose derived atoms are globally sound (`∈ Bg → Lower`)
and complete on a scoped lower-query domain `Q` (`Q q ∧ Lower q → q ∈ Bg`).
Unlike a global finite `LowerBackground` (which is unsatisfiable whenever `Lower` has an
infinite extension, such as arithmetic over `Nat` or infinitely many binder weakenings),
`ScopedLowerBackground` ALWAYS admits an explicit finite witness `onDemandBg mask Lower qs`
for ANY finite list `qs` of reachable lower queries! -/
def ScopedLowerBackground (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    (Q : LowerQuery Sg Judg → Prop) (Bg : Multiset (ScopedAtom TSig .atom)) : Prop :=
  (∀ x ∈ Bg, IsDerivedAtom x) ∧
  (∀ j {Γ} (a : Term TSig Γ .tm), ¬ mask (.judg j) →
    ⟨Γ, gDerived j a⟩ ∈ Bg → Lower j gHNil a) ∧
  (∀ j {Γ} (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp), mask (.judg j) →
    ⟨Γ, gDerivedH j a g⟩ ∈ Bg → Lower j g a) ∧
  (∀ j {Γ} (a : Term TSig Γ .tm), ¬ mask (.judg j) →
    Q ⟨Γ, j, gHNil, a⟩ → Lower j gHNil a → ⟨Γ, gDerived j a⟩ ∈ Bg) ∧
  (∀ j {Γ} (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp), mask (.judg j) →
    Q ⟨Γ, j, g, a⟩ → Lower j g a → ⟨Γ, gDerivedH j a g⟩ ∈ Bg)

/-- Global finite lower background (special case `Q := fun _ => True` of `ScopedLowerBackground`,
valid when the entire lower-stratum extension is finite). -/
def LowerBackground (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    (Bg : Multiset (ScopedAtom TSig .atom)) : Prop :=
  (∀ x ∈ Bg, IsDerivedAtom x) ∧
  (∀ j {Γ} (a : Term TSig Γ .tm), ¬ mask (.judg j) →
    (⟨Γ, gDerived j a⟩ ∈ Bg ↔ Lower j gHNil a)) ∧
  (∀ j {Γ} (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp), mask (.judg j) →
    (⟨Γ, gDerivedH j a g⟩ ∈ Bg ↔ Lower j g a))

theorem LowerBackground.toScoped {mask : DepNode Judg → Prop} {Lower : LowerRel Sg Judg}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBg : LowerBackground mask Lower Bg) :
    ScopedLowerBackground mask Lower (fun _ => True) Bg :=
  ⟨hBg.1,
   fun j _ a hj h => (hBg.2.1 j a hj).mp h,
   fun j _ a g hj h => (hBg.2.2 j a g hj).mp h,
   fun j _ a hj _ h => (hBg.2.1 j a hj).mpr h,
   fun j _ a g hj _ h => (hBg.2.2 j a g hj).mpr h⟩

/-- Constructive finite on-demand background for ANY finite query list `qs : List (LowerQuery Sg Judg)`
and ANY lower-stratum relation `Lower` (including infinite-extension lower strata!). -/
noncomputable def onDemandBg (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    (qs : List (LowerQuery Sg Judg)) : List (ScopedAtom TSig .atom) :=
  open scoped Classical in
  qs.filterMap fun q =>
    if mask (.judg q.judg) then
      if Lower q.judg q.hyp q.arg then some ⟨q.ctx, gDerivedH q.judg q.arg q.hyp⟩ else none
    else
      if Lower q.judg gHNil q.arg then some ⟨q.ctx, gDerived q.judg q.arg⟩ else none

/-- For ANY finite list `qs` of lower queries (even when `Lower` has an infinite extension!),
`onDemandBg mask Lower qs` is a genuine finite `ScopedLowerBackground` witness for `Q := (· ∈ qs)`. -/
theorem onDemandBg_scoped (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    (qs : List (LowerQuery Sg Judg)) :
    ScopedLowerBackground mask Lower (fun q => q ∈ qs) (Multiset.ofList (onDemandBg mask Lower qs)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [onDemandBg, Multiset.mem_coe, List.mem_filterMap] at hx
    rcases hx with ⟨q, _, hEq⟩
    by_cases hM : mask (.judg q.judg) <;> simp only [hM, ↓reduceIte] at hEq
    · by_cases hL : Lower q.judg q.hyp q.arg <;> simp only [hL, ↓reduceIte] at hEq
      · cases hEq; trivial
      · cases hEq
    · by_cases hL : Lower q.judg gHNil q.arg <;> simp only [hL, ↓reduceIte] at hEq
      · cases hEq; trivial
      · cases hEq
  · intro j Γ a hj hMem
    simp only [onDemandBg, Multiset.mem_coe, List.mem_filterMap] at hMem
    rcases hMem with ⟨⟨ctx, j', g', a'⟩, _, hEq⟩
    dsimp only at hEq
    by_cases hM : mask (.judg j') <;> simp only [hM, ↓reduceIte] at hEq
    · by_cases hL : Lower j' g' a' <;> simp only [hL, ↓reduceIte] at hEq
      · have hSig := Option.some.inj hEq
        have hCtx : ctx = Γ := (Sigma.mk.inj hSig).1
        subst hCtx
        have hT : gDerivedH j' a' g' = gDerived j a := eq_of_heq (Sigma.mk.inj hSig).2
        cases hT
      · cases hEq
    · by_cases hL : Lower j' gHNil a' <;> simp only [hL, ↓reduceIte] at hEq
      · have hSig := Option.some.inj hEq
        have hCtx : ctx = Γ := (Sigma.mk.inj hSig).1
        subst hCtx
        have hT : gDerived j' a' = gDerived j a := eq_of_heq (Sigma.mk.inj hSig).2
        have hJ : j' = j := TargetOp.aDerived.inj (Term.op.inj hT).1
        subst hJ
        have hA : a' = a := (Args.cons.inj (eq_of_heq (Term.op.inj hT).2)).1
        subst hA
        exact hL
      · cases hEq
  · intro j Γ a g hj hMem
    simp only [onDemandBg, Multiset.mem_coe, List.mem_filterMap] at hMem
    rcases hMem with ⟨⟨ctx, j', g', a'⟩, _, hEq⟩
    dsimp only at hEq
    by_cases hM : mask (.judg j') <;> simp only [hM, ↓reduceIte] at hEq
    · by_cases hL : Lower j' g' a' <;> simp only [hL, ↓reduceIte] at hEq
      · have hSig := Option.some.inj hEq
        have hCtx : ctx = Γ := (Sigma.mk.inj hSig).1
        subst hCtx
        have hT : gDerivedH j' a' g' = gDerivedH j a g := eq_of_heq (Sigma.mk.inj hSig).2
        have hJ : j' = j := TargetOp.aDerivedH.inj (Term.op.inj hT).1
        subst hJ
        have hArgs := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA : a' = a := hArgs.1
        have hG : g' = g := (Args.cons.inj hArgs.2).1
        subst hA; subst hG
        exact hL
      · cases hEq
    · by_cases hL : Lower j' gHNil a' <;> simp only [hL, ↓reduceIte] at hEq
      · have hSig := Option.some.inj hEq
        have hCtx : ctx = Γ := (Sigma.mk.inj hSig).1
        subst hCtx
        have hT : gDerived j' a' = gDerivedH j a g := eq_of_heq (Sigma.mk.inj hSig).2
        cases hT
      · cases hEq
  · intro j Γ a hj hQ hLow
    simp only [onDemandBg, Multiset.mem_coe, List.mem_filterMap]
    refine ⟨⟨Γ, j, gHNil, a⟩, hQ, ?_⟩
    simp [hj, hLow]
  · intro j Γ a g hj hQ hLow
    simp only [onDemandBg, Multiset.mem_coe, List.mem_filterMap]
    refine ⟨⟨Γ, j, g, a⟩, hQ, ?_⟩
    simp [hj, hLow]

/-- Bridge between finite delimited exhaustion (`DelimitedControl`) and `onDemandBg`:
whenever each lower query `q ∈ qs` has a finite delimited `all`-scope search program
`(progOf q, s₀Of q)` whose empty `runWorlds` characterizes `¬ Lower`, the on-demand
background `onDemandBg` agrees exactly with delimited `all`-scope termination on every `q ∈ qs`! -/
theorem onDemandBg_from_delimited_exhaustion {State Answer Intent Fn : Type}
    (cfg : DelimitedControl.ControlCalculus.RuleConfig) (hEff : cfg.withEffects = true)
    (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    (qs : List (LowerQuery Sg Judg))
    (progOf : LowerQuery Sg Judg → Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.Program State Answer Intent)
    (s₀Of : LowerQuery Sg Judg → State)
    (hExhaust : ∀ q ∈ qs,
      (Mettapedia.GSLT.Dynamics.ContextualEffectHandlers.runWorlds (progOf q) (s₀Of q) = [] ↔
        ¬ Lower q.judg (maskHyp mask (.judg q.judg) q.hyp) q.arg)) :
    open scoped Classical in
    ScopedLowerBackground mask Lower (fun q => q ∈ qs) (Multiset.ofList (onDemandBg mask Lower qs)) ∧
    ∀ q ∈ qs, ∀ st',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn))
          Nat (declarations (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn))
          (DelimitedControl.ControlCalculus.controlProgram cfg))
        (DelimitedControl.ControlCalculus.ctrlState
          (DelimitedControl.ControlCalculus.initAllAtoms (Fn := Fn) (s₀Of q) (progOf q))) st' →
      (∀ st'', ¬ RuleSyntax.Transition (contextual (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn))
          Nat (declarations (DelimitedControl.ControlCalculus.controlSig State Answer Intent Fn))
          (DelimitedControl.ControlCalculus.controlProgram cfg) st' st'') →
      (DelimitedControl.GroundBridge.CarriesBag st' (Multiset.ofList
          [DelimitedControl.ControlCalculus.aOpen DelimitedControl.ControlCalculus.pRoot
              (DelimitedControl.ControlCalculus.nSucc DelimitedControl.ControlCalculus.nZero),
           DelimitedControl.ControlCalculus.aDone
              (DelimitedControl.ControlCalculus.worldOf (s₀Of q) [] [])
              DelimitedControl.ControlCalculus.vNil]) ↔
        (if mask (.judg q.judg) then ⟨q.ctx, gDerivedH q.judg q.arg q.hyp⟩
          else ⟨q.ctx, gDerived q.judg q.arg⟩) ∉ Multiset.ofList (onDemandBg mask Lower qs)) := by
  classical
  have hSc := onDemandBg_scoped mask Lower qs
  refine ⟨hSc, fun q hq st' hRun hTerm => ?_⟩
  have hDel := (delimited_all_empty_iff_absent (Fn := Fn) cfg hEff (progOf q) (s₀Of q) st' hRun hTerm).trans
    (hExhaust q hq)
  refine hDel.trans ?_
  by_cases hj : mask (.judg q.judg)
  · simp only [hj, ↓reduceIte, maskHyp]
    exact ⟨fun hNot hMem => hNot (hSc.2.2.1 q.judg q.arg q.hyp hj hMem),
      fun hNotMem hLow => hNotMem (hSc.2.2.2.2 q.judg q.arg q.hyp hj hq hLow)⟩
  · simp only [hj, ↓reduceIte, maskHyp]
    constructor
    · intro hNot hMem
      exact hNot (hSc.2.1 q.judg q.arg hj hMem)
    · intro hNotMem hLow
      apply hNotMem
      simp only [onDemandBg, Multiset.mem_coe, List.mem_filterMap]
      exact ⟨q, hq, by simp [hj, hLow]⟩

theorem lowerBackground_zero (T : Theory Sg Judg) (mask : DepNode Judg → Prop) :
    LowerBackground (Sg := Sg) (Judg := Judg) mask (StratLower T mask 0) 0 :=
  ⟨(fun _ h => nomatch h),
   (fun _ _ _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩),
   (fun _ _ _ _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)⟩

theorem scopedLowerBackground_zero (T : Theory Sg Judg) (mask : DepNode Judg → Prop) :
    ScopedLowerBackground (Sg := Sg) (Judg := Judg) mask (StratLower T mask 0) (fun _ => True) 0 :=
  (lowerBackground_zero T mask).toScoped

theorem scopedLowerBackground_false (mask : DepNode Judg → Prop) :
    ScopedLowerBackground (Sg := Sg) (Judg := Judg) mask (fun _ _ _ _ => False) (fun _ => True) 0 :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h),
   (fun _ _ _ _ _ h => h.elim), (fun _ _ _ _ _ _ h => h.elim)⟩

-- Local simp helpers for ground instantiation of finite-frame metavariables
private theorem tmv_eq_generator {ar : List (MetaArity TSig)} (i : Fin ar.length) :
    tmv (Sg := Sg) (Judg := Judg) (arities := ar) i = generator (tFrameOf ar).arity i := rfl

private theorem instantiateObservation_observe_any {V W : Type}
    {d : V → MetaArity TSig} {e : W → MetaArity TSig} {Γ : Ctx TSig} {s : TargetSrt}
    (a : Assignment d e) (t : Term (signature TSig d) Γ s) :
    instantiateObservation a (observe t) = observe (instantiate a t) := rfl

private theorem scopedLabel_mk_ground {Γ : Ctx TSig} (t : Term TSig Γ .atom) :
    scopedLabel (ground TSig) (⟨Γ, t⟩ : ScopedAtom TSig .atom) =
      observe (Rigid.includeTerm (ground TSig).arity t) := rfl

private theorem instantiate_weaken_any {V W : Type} {d : V → MetaArity TSig} {e : W → MetaArity TSig}
    {Γ : Ctx TSig} {s r : TargetSrt} (a : Assignment d e) (t : Term (signature TSig d) Γ r) :
    instantiate a (weaken (t := s) t) = weaken (t := s) (instantiate a t) :=
  ContextualFamily.instantiate_rename a (fun _ v => Var.succ v) t

private theorem weaken_includeTerm_any {W : Type} {e : W → MetaArity TSig}
    {Γ : Ctx TSig} {s r : TargetSrt} (t : Term TSig Γ r) :
    weaken (t := s) (Rigid.includeTerm e t) = Rigid.includeTerm e (weaken (t := s) t) :=
  (includeTerm_rename (F := ⟨W, e⟩) (fun _ v => Var.succ v) t).symm

attribute [local simp] tmv_eq_generator instantiate_generator mkTAssign instantiateObservation_observe_any scopedLabel_mk_ground instantiate_weaken_any weaken_includeTerm_any

private theorem multiset_ofList_pair {α : Type} (a b : α) :
    Multiset.ofList [a, b] = ({a} : Multiset α) + {b} := by
  change (a ::ₘ (b ::ₘ 0)) = (a ::ₘ 0) + (b ::ₘ 0)
  simp

-- Helper: `scopedLabel` injectivity on `ScopedAtom`
private theorem scopedLabel_ground_inj {a b : ScopedAtom TSig .atom}
    (h : scopedLabel (ground TSig) a = scopedLabel (ground TSig) b) : a = b := by
  rcases a with ⟨Γa, ta⟩
  rcases b with ⟨Γb, tb⟩
  obtain ⟨rfl, hT⟩ := observe_eq_scopedLabel_mk h
  exact congrArg (Sigma.mk Γa) (Rigid.include_injective (ground TSig).arity ta tb hT)

-- 4 generic forward multiset step constructors
private theorem step_mk1 {P : RuleSyntax.Program (Terms TSig)} {F : Frame TSig} {Γ : Ctx TSig}
    (pat : Term (signature TSig F.arity) Γ .atom)
    (prods : List (Terms TSig F))
    (hMem : ({ locals := F, body := ⟨[observe pat], [], [], [], prods⟩, collect := [] } : Rule (Terms TSig)) ∈ P)
    (assign : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2)
    (a : Term TSig Γ .atom) (made : List (ScopedAtom TSig .atom))
    (hTake : instantiate (mkTAssign assign) pat = Rigid.includeTerm (ground TSig).arity a)
    (hProd : prods.map (instantiateObservation (mkTAssign assign)) = made.map (scopedLabel (ground TSig)))
    (B : Multiset (ScopedAtom TSig .atom)) :
    GuardedMultisetStep (S := TSig) TargetSrt.atom P (B + {⟨Γ, a⟩}) (B + Multiset.ofList made) := by
  refine ⟨_, hMem, [⟨Γ, a⟩], [], made,
    ⟨mkTAssign assign, ?_, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), hProd⟩, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (congrArg observe hTake)
  · simp
  · simp

private theorem step_mkEqTell {P : RuleSyntax.Program (Terms TSig)} {F : Frame TSig}
    {Γ Γt Γp : Ctx TSig} {srt : TargetSrt}
    (pat : Term (signature TSig F.arity) Γ .atom)
    (tL tR : Term (signature TSig F.arity) Γt srt)
    (prod : Term (signature TSig F.arity) Γp .atom)
    (hMem : ({ locals := F, body := ⟨[observe pat], [], [(observe tL, observe tR)], [], [observe prod]⟩, collect := [] } : Rule (Terms TSig)) ∈ P)
    (assign : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2)
    (a : Term TSig Γ .atom) (pA : Term TSig Γp .atom)
    (hTake : instantiate (mkTAssign assign) pat = Rigid.includeTerm (ground TSig).arity a)
    (hTell : instantiate (mkTAssign assign) tL = instantiate (mkTAssign assign) tR)
    (hProd : instantiate (mkTAssign assign) prod = Rigid.includeTerm (ground TSig).arity pA)
    (B : Multiset (ScopedAtom TSig .atom)) :
    GuardedMultisetStep (S := TSig) TargetSrt.atom P (B + {⟨Γ, a⟩}) (B + {⟨Γp, pA⟩}) := by
  refine ⟨_, hMem, [⟨Γ, a⟩], [], [⟨Γp, pA⟩],
    ⟨mkTAssign assign, ?_, rfl, ?_, (fun _ h => nomatch h), ?_⟩, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (congrArg observe hTake)
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact congrArg observe hTell
  · simp only [List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (congrArg observe hProd)
  · simp
  · simp

private theorem step_mkAbsent {P : RuleSyntax.Program (Terms TSig)} {F : Frame TSig}
    {Γ Γc Γp : Ctx TSig}
    (pat : Term (signature TSig F.arity) Γ .atom)
    (chk : Term (signature TSig F.arity) Γc .atom)
    (prod : Term (signature TSig F.arity) Γp .atom)
    (hMem : ({ locals := F, body := ⟨[observe pat], [], [], [Check.predicate .none (observe chk)], [observe prod]⟩, collect := [] } : Rule (Terms TSig)) ∈ P)
    (hCov : ∀ v : F.Names, MentionsMeta v pat)
    (assign : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2)
    (a : Term TSig Γ .atom) (chkA : Term TSig Γc .atom) (pA : Term TSig Γp .atom)
    (hTake : instantiate (mkTAssign assign) pat = Rigid.includeTerm (ground TSig).arity a)
    (hChk : instantiate (mkTAssign assign) chk = Rigid.includeTerm (ground TSig).arity chkA)
    (hProd : instantiate (mkTAssign assign) prod = Rigid.includeTerm (ground TSig).arity pA)
    (B : Multiset (ScopedAtom TSig .atom))
    (hAbsent : (⟨Γc, chkA⟩ : ScopedAtom TSig .atom) ∉ B + {⟨Γ, a⟩}) :
    GuardedMultisetStep (S := TSig) TargetSrt.atom P (B + {⟨Γ, a⟩}) (B + {⟨Γp, pA⟩}) := by
  refine ⟨_, hMem, [⟨Γ, a⟩], [], [⟨Γp, pA⟩],
    ⟨mkTAssign assign, ?_, rfl, (fun _ h => nomatch h), ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (congrArg observe hTake)
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    intro hExt hAgree m hm hEqM
    have hFunEq : hExt = mkTAssign assign := by
      funext v
      exact hAgree v (.inl ⟨observe pat, List.mem_append_left _ List.mem_cons_self, hCov v⟩)
    rw [hFunEq] at hEqM
    have hChkObs : instantiateObservation (mkTAssign assign) (observe chk) =
        scopedLabel (ground TSig) ⟨Γc, chkA⟩ := congrArg observe hChk
    have hmEq : m = ⟨Γc, chkA⟩ := scopedLabel_ground_inj (hEqM.symm.trans hChkObs)
    exact hAbsent (hmEq ▸ hm)
  · simp only [List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (congrArg observe hProd)
  · simp
  · simp

private theorem step_mk2Take {P : RuleSyntax.Program (Terms TSig)} {F : Frame TSig}
    {Γ₁ Γ₂ Γp : Ctx TSig}
    (pat1 : Term (signature TSig F.arity) Γ₁ .atom)
    (pat2 : Term (signature TSig F.arity) Γ₂ .atom)
    (prod : Term (signature TSig F.arity) Γp .atom)
    (hMem : ({ locals := F, body := ⟨[observe pat1, observe pat2], [], [], [], [observe prod]⟩, collect := [] } : Rule (Terms TSig)) ∈ P)
    (assign : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2)
    (a1 : Term TSig Γ₁ .atom) (a2 : Term TSig Γ₂ .atom) (pA : Term TSig Γp .atom)
    (hTake1 : instantiate (mkTAssign assign) pat1 = Rigid.includeTerm (ground TSig).arity a1)
    (hTake2 : instantiate (mkTAssign assign) pat2 = Rigid.includeTerm (ground TSig).arity a2)
    (hProd : instantiate (mkTAssign assign) prod = Rigid.includeTerm (ground TSig).arity pA)
    (B : Multiset (ScopedAtom TSig .atom)) :
    GuardedMultisetStep (S := TSig) TargetSrt.atom P (B + {⟨Γ₁, a1⟩} + {⟨Γ₂, a2⟩}) (B + {⟨Γp, pA⟩}) := by
  let x1 : ScopedAtom TSig .atom := ⟨Γ₁, a1⟩
  let x2 : ScopedAtom TSig .atom := ⟨Γ₂, a2⟩
  have hOf : Multiset.ofList [x1, x2] = ({x1} : Multiset _) + {x2} := multiset_ofList_pair x1 x2
  refine ⟨_, hMem, [x1, x2], [], [⟨Γp, pA⟩],
    ⟨mkTAssign assign, ?_, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil]
    exact congrArg₂ List.cons (congrArg observe hTake1) (congrArg (fun x => [x]) (congrArg observe hTake2))
  · simp only [List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (congrArg observe hProd)
  · have hNil : Multiset.ofList ([] : List (ScopedAtom TSig .atom)) = 0 := rfl
    change Multiset.ofList [x1, x2] + Multiset.ofList [] ≤ B + {x1} + {x2}
    rw [hOf, hNil, Multiset.add_zero, Multiset.add_assoc]
    exact Multiset.le_add_left _ B
  · simp [hOf, x1, x2, Multiset.add_assoc]

-- Ground assignment builders for theory rules (`patMetaArities ++ [e0]` and `++ [e0, e1]`)
def mkPatAssign1 {arities : List ℕ} {Γ : Ctx TSig} {e0 : MetaArity TSig}
    (env : PatEnv Sg Judg arities Γ) (v0 : Term TSig e0.1 e0.2) :
    (v : (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0])).Names) →
      Term TSig ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0])).arity v).1
        ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0])).arity v).2 :=
  fun v =>
    if hv : v.1 < arities.length then
      cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2)
        ((congrArg (tFrameOf _).arity (Fin.ext rfl : v = patMetaIdx ⟨v.1, hv⟩)).trans
          (patMetaIdx_arity ⟨v.1, hv⟩)).symm)
        (env ⟨v.1, hv⟩)
    else
      have hEq : v = extraIdx0 e0 [] := by
        have hLen : (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0]).length = arities.length + 1 := by
          simp [patMetaArities]
        have hvLt : v.1 < arities.length + 1 := hLen ▸ v.2
        exact Fin.ext (by dsimp [extraIdx0]; omega)
      cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2)
        ((congrArg (tFrameOf _).arity hEq).trans (extraIdx0_arity e0 [])).symm) v0

def mkPatAssign2 {arities : List ℕ} {Γ : Ctx TSig} {e0 e1 : MetaArity TSig}
    (env : PatEnv Sg Judg arities Γ) (v0 : Term TSig e0.1 e0.2) (v1 : Term TSig e1.1 e1.2) :
    (v : (tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])).Names) →
      Term TSig ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])).arity v).1
        ((tFrameOf (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1])).arity v).2 :=
  fun v =>
    if hv : v.1 < arities.length then
      cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2)
        ((congrArg (tFrameOf _).arity (Fin.ext rfl : v = patMetaIdx ⟨v.1, hv⟩)).trans
          (patMetaIdx_arity ⟨v.1, hv⟩)).symm)
        (env ⟨v.1, hv⟩)
    else if hv1 : v.1 = arities.length then
      have hEq : v = extraIdx0 e0 [e1] := Fin.ext hv1
      cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2)
        ((congrArg (tFrameOf _).arity hEq).trans (extraIdx0_arity e0 [e1])).symm) v0
    else
      have hEq : v = extraIdx1 e0 e1 := by
        have hLen : (patMetaArities (Sg := Sg) (Judg := Judg) arities Γ ++ [e0, e1]).length = arities.length + 2 := by
          simp [patMetaArities]
        have hvLt : v.1 < arities.length + 2 := hLen ▸ v.2
        exact Fin.ext (by dsimp [extraIdx1]; omega)
      cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2)
        ((congrArg (tFrameOf _).arity hEq).trans (extraIdx1_arity e0 e1)).symm) v1

private theorem cast_symm_cancel {α β : Type}
    (h1 : β = α) (h2 : α = β) (t : α) :
    cast h1 (cast h2 t) = t := by
  subst h1; rfl

theorem patEnvOfAssign_mkPatAssign1 {arities : List ℕ} {Γ : Ctx TSig} {e0 : MetaArity TSig}
    (env : PatEnv Sg Judg arities Γ) (v0 : Term TSig e0.1 e0.2) :
    patEnvOfAssign (mkPatAssign1 env v0) = env := by
  funext m
  rcases m with ⟨m, hm⟩
  simp only [patEnvOfAssign, mkPatAssign1, patMetaIdx, hm, ↓reduceDIte]
  exact cast_symm_cancel _ _ (env ⟨m, hm⟩)

theorem extra0_mkPatAssign1 {arities : List ℕ} {Γ : Ctx TSig} {e0 : MetaArity TSig}
    (env : PatEnv Sg Judg arities Γ) (v0 : Term TSig e0.1 e0.2) :
    cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2) (extraIdx0_arity e0 []))
      (mkPatAssign1 env v0 (extraIdx0 e0 [])) = v0 := by
  simp only [mkPatAssign1, extraIdx0, Nat.lt_irrefl, ↓reduceDIte]
  exact cast_symm_cancel _ _ v0

theorem patEnvOfAssign_mkPatAssign2 {arities : List ℕ} {Γ : Ctx TSig} {e0 e1 : MetaArity TSig}
    (env : PatEnv Sg Judg arities Γ) (v0 : Term TSig e0.1 e0.2) (v1 : Term TSig e1.1 e1.2) :
    patEnvOfAssign (mkPatAssign2 env v0 v1) = env := by
  funext m
  rcases m with ⟨m, hm⟩
  simp only [patEnvOfAssign, mkPatAssign2, patMetaIdx, hm, ↓reduceDIte]
  exact cast_symm_cancel _ _ (env ⟨m, hm⟩)

theorem extra0_mkPatAssign2 {arities : List ℕ} {Γ : Ctx TSig} {e0 e1 : MetaArity TSig}
    (env : PatEnv Sg Judg arities Γ) (v0 : Term TSig e0.1 e0.2) (v1 : Term TSig e1.1 e1.2) :
    cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2) (extraIdx0_arity e0 [e1]))
      (mkPatAssign2 env v0 v1 (extraIdx0 e0 [e1])) = v0 := by
  simp only [mkPatAssign2, extraIdx0, Nat.lt_irrefl, ↓reduceDIte]
  exact cast_symm_cancel _ _ v0

theorem extra1_mkPatAssign2 {arities : List ℕ} {Γ : Ctx TSig} {e0 e1 : MetaArity TSig}
    (env : PatEnv Sg Judg arities Γ) (v0 : Term TSig e0.1 e0.2) (v1 : Term TSig e1.1 e1.2) :
    cast (congrArg (fun p : MetaArity TSig => Term TSig p.1 p.2) (extraIdx1_arity e0 e1))
      (mkPatAssign2 env v0 v1 (extraIdx1 e0 e1)) = v1 := by
  have h1 : ¬ arities.length + 1 < arities.length := by omega
  have h2 : ¬ arities.length + 1 = arities.length := by omega
  simp only [mkPatAssign2, extraIdx1, h1, h2, ↓reduceDIte]
  exact cast_symm_cancel _ _ v1

-- Concrete 1-step forward lemmas for the core compiled rules
abbrev CStep (T : Theory Sg Judg) (mask : DepNode Judg → Prop) :=
  GuardedMultisetStep (S := TSig) TargetSrt.atom (compileHOGSLT T mask)

abbrev CRun (T : Theory Sg Judg) (mask : DepNode Judg → Prop) :=
  Relation.ReflTransGen (CStep T mask)

private theorem cstep_act0 {T : Theory Sg Judg} {mask : DepNode Judg → Prop} {Γ : Ctx TSig}
    (body : Term TSig Γ .atom) (B : Multiset (ScopedAtom TSig .atom)) :
    CStep T mask (B + {⟨Γ, gAct0 (gQCont0 body)⟩}) (B + {⟨Γ, body⟩}) := by
  let ar : List (MetaArity TSig) := [(Γ, .atom)]
  let assign : (v : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity v).1 ((tFrameOf ar).arity v).2 :=
    fun | ⟨0, _⟩ => body
  simpa [ar] using step_mk1 (P := compileHOGSLT T mask)
    (fAct0 (fQCont0 (tmv (arities := ar) ⟨0, by simp [ar]⟩)))
    [observe (tmv (arities := ar) ⟨0, by simp [ar]⟩)]
    (mem_compileHOGSLT_iff.mpr (.act0 Γ)) assign
    (gAct0 (gQCont0 body)) [⟨Γ, body⟩]
    (by simp [gAct0, gQCont0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
      ar, assign])
    (by simp [ar, assign]) B

private theorem cstep_act1 {T : Theory Sg Judg} {mask : DepNode Judg → Prop} {Γ : Ctx TSig}
    (body : Term TSig (.tm :: Γ) .atom) (v : Term TSig Γ .tm) (B : Multiset (ScopedAtom TSig .atom)) :
    CStep T mask (B + {⟨Γ, gAct1 (gQCont1 body) v⟩}) (B + {⟨Γ, instCont1 body v⟩}) := by
  let ar : List (MetaArity TSig) := [(.tm :: Γ, .atom), (Γ, .tm)]
  let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
    fun | ⟨0, _⟩ => body | ⟨1, _⟩ => v
  simpa using step_mk1 (P := compileHOGSLT T mask)
    (fAct1 (fQCont1 (tmv (arities := ar) ⟨0, by simp [ar]⟩)) (tmv (arities := ar) ⟨1, by simp [ar]⟩))
    [observe (tAppCont1 (F := tFrameOf ar) ⟨0, by simp [ar]⟩ rfl (tmv (arities := ar) ⟨1, by simp [ar]⟩))]
    (mem_compileHOGSLT_iff.mpr (.act1 Γ)) assign
    (gAct1 (gQCont1 body) v) [⟨Γ, instCont1 body v⟩]
    (by simp [gAct1, gQCont1, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
      ar, assign])
    (by
      have hInst := instantiate_tAppCont1 (F := tFrameOf ar) (g := assign)
        (v := ⟨0, by simp [ar]⟩) (hv := rfl) (arg := tmv (arities := ar) ⟨1, by simp [ar]⟩) v
        (by rw [instantiate_generator]; rfl)
      simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
      exact congrArg (fun x => [x]) (congrArg observe hInst)) B

private theorem cstep_eq {T : Theory Sg Judg} {mask : DepNode Judg → Prop} {Γ : Ctx TSig}
    (s : Term TSig Γ .tm) (k : Term TSig Γ .cont0) (B : Multiset (ScopedAtom TSig .atom)) :
    CStep T mask (B + {⟨Γ, gEq s s k⟩}) (B + {⟨Γ, gAct0 k⟩}) := by
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .cont0)]
  let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
    fun | ⟨0, _⟩ => s | ⟨1, _⟩ => s | ⟨2, _⟩ => k
  exact step_mkEqTell (P := compileHOGSLT T mask) _ _ _ _
    (mem_compileHOGSLT_iff.mpr (.eq Γ)) assign (gEq s s k) (gAct0 k)
    (by simp [gEq, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
      ar, assign])
    (by simp [ar, assign])
    (by simp [gAct0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
      ar, assign]) B

private theorem cstep_eachEmpty {T : Theory Sg Judg} {mask : DepNode Judg → Prop} {Γ : Ctx TSig}
    (p : Term TSig Γ .pred) (k : Term TSig Γ .cont0) (B : Multiset (ScopedAtom TSig .atom)) :
    CStep T mask (B + {⟨Γ, gEach gCNil p k⟩}) (B + {⟨Γ, gAct0 k⟩}) := by
  let ar : List (MetaArity TSig) := [(Γ, .pred), (Γ, .cont0)]
  let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
    fun | ⟨0, _⟩ => p | ⟨1, _⟩ => k
  simpa using step_mk1 (P := compileHOGSLT T mask) _ _
    (mem_compileHOGSLT_iff.mpr (.eachEmpty Γ)) assign (gEach gCNil p k) [⟨Γ, gAct0 k⟩]
    (by simp [gEach, gCNil, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
      ar, assign])
    (by simp [gAct0, instantiate, instantiateArgs, Rigid.includeTerm,
      Rigid.includeArgs, ar, assign]) B

private theorem cstep_eachCons {T : Theory Sg Judg} {mask : DepNode Judg → Prop} {Γ : Ctx TSig}
    (hd tl : Term TSig Γ .tm) (body : Term TSig (.tm :: .cont0 :: Γ) .atom)
    (k : Term TSig Γ .cont0) (B : Multiset (ScopedAtom TSig .atom)) :
    CStep T mask (B + {⟨Γ, gEach (gCCons hd tl) (gQPred body) k⟩})
      (B + {⟨Γ, instPred body hd (gQCont0 (gEach tl (gQPred body) k))⟩}) := by
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (.tm :: .cont0 :: Γ, .atom), (Γ, .cont0)]
  let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
    fun | ⟨0, _⟩ => hd | ⟨1, _⟩ => tl | ⟨2, _⟩ => body | ⟨3, _⟩ => k
  have hKNext : instantiate (mkTAssign assign)
      (fQCont0 (fEach (tmv (arities := ar) ⟨1, by simp [ar]⟩)
        (fQPred (tmv (arities := ar) ⟨2, by simp [ar]⟩))
        (tmv (arities := ar) ⟨3, by simp [ar]⟩))) =
      Rigid.includeTerm (ground TSig).arity (gQCont0 (gEach tl (gQPred body) k)) := by
    simp [gQCont0, gEach, gQPred, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
      ar, assign]
  have hPred := instantiate_tAppPred (F := tFrameOf ar) (g := assign)
    (v := ⟨2, by simp [ar]⟩) (hv := rfl)
    (arg := tmv (arities := ar) ⟨0, by simp [ar]⟩) hd
    (kNext := fQCont0 (fEach (tmv (arities := ar) ⟨1, by simp [ar]⟩)
      (fQPred (tmv (arities := ar) ⟨2, by simp [ar]⟩))
      (tmv (arities := ar) ⟨3, by simp [ar]⟩)))
    (gQCont0 (gEach tl (gQPred body) k))
    (by rw [instantiate_generator]; rfl) hKNext
  simpa using step_mk1 (P := compileHOGSLT T mask) _ _
    (mem_compileHOGSLT_iff.mpr (.eachCons Γ)) assign
    (gEach (gCCons hd tl) (gQPred body) k) [⟨Γ, instPred body hd (gQCont0 (gEach tl (gQPred body) k))⟩]
    (by simp [gEach, gCCons, gQPred, instantiate, instantiateArgs, Rigid.includeTerm,
      Rigid.includeArgs, ar, assign])
    (by
      simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
      exact congrArg (fun x => [x]) (congrArg observe hPred)) B

-- Helper: `instantiate` on `weaken (tmv i)`
private theorem instantiate_weaken_gen {ar : List (MetaArity TSig)}
    (assign : (v : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity v).1 ((tFrameOf ar).arity v).2)
    (i : Fin ar.length) (s : TargetSrt) :
    instantiate (mkTAssign assign) (weaken (t := s) (tmv i)) =
      Rigid.includeTerm (ground TSig).arity (weaken (t := s) (assign i)) := by
  unfold weaken
  rw [ContextualFamily.instantiate_rename, instantiate_generator, includeTerm_rename]
  rfl

-- Helper: `HypMem` lookup completeness on `gHypLookup`
private theorem crun_hypLookup {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Γ : Ctx TSig} {j : Judg} (hj : mask (.judg j)) {a : Term TSig Γ .tm} {g : Term TSig Γ .hyp}
    (hMem : HypMem j a g) (k : Term TSig Γ .cont0) (B : Multiset (ScopedAtom TSig .atom)) :
    CRun T mask (B + {⟨Γ, gHypLookup j a g k⟩}) (B + {⟨Γ, gAct0 k⟩}) := by
  induction hMem with
  | @here g' =>
      let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
      let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
        fun | ⟨0, _⟩ => a | ⟨1, _⟩ => a | ⟨2, _⟩ => g' | ⟨3, _⟩ => k
      exact .single (step_mkEqTell (P := compileHOGSLT T mask) _ _ _ _
        (mem_compileHOGSLT_iff.mpr (.hypHit Γ j hj)) assign
        (gHypLookup j a (gHCons j a g') k) (gAct0 k)
        (by simp [gHypLookup, gHCons, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [ar, assign])
        (by simp [gAct0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign]) B)
  | @there j' b g' _ ih =>
      let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
      let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
        fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => g' | ⟨3, _⟩ => k
      have hStep : CStep T mask (B + {⟨Γ, gHypLookup j a (gHCons j' b g') k⟩})
          (B + {⟨Γ, gHypLookup j a g' k⟩}) := by
        simpa using step_mk1 (P := compileHOGSLT T mask) _ _
          (mem_compileHOGSLT_iff.mpr (.hypSkip Γ j j' hj)) assign
          (gHypLookup j a (gHCons j' b g') k) [⟨Γ, gHypLookup j a g' k⟩]
          (by simp [gHypLookup, gHCons, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            ar, assign])
          (by simp [gHypLookup, instantiate, instantiateArgs, Rigid.includeTerm,
            Rigid.includeArgs, ar, assign]) B
      exact .head hStep ih

-- Unified congruence step helpers for `gFocusM` (handles both `¬ mask node` and `mask node` cleanly!)
private theorem crun_focusM_unary {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {node : DepNode Judg} (hNode : node = .eqStep ∨ node = .rewriteStep)
    {Γ : Ctx TSig} (m : Term TSig Γ .mode) (u : Sg.Unary) {a a' : Term TSig Γ .tm}
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) (B : Multiset (ScopedAtom TSig .atom))
    (hSub : ∀ k', CRun T mask (B + {⟨Γ, gFocusM mask node m a g k'⟩}) (B + {⟨Γ, gAct1 k' a'⟩})) :
    CRun T mask (B + {⟨Γ, gFocusM mask node m (gUnary u a) g k⟩}) (B + {⟨Γ, gAct1 k (gUnary u a')⟩}) := by
  classical
  let kSub : Term TSig Γ .cont1 := gQCont1 (gAct1 (weaken k) (gUnary u (.var .zero)))
  have hRet : instCont1 (gAct1 (weaken k) (gUnary u (.var .zero))) a' = gAct1 k (gUnary u a') := by
    change gAct1 (OSLF.Binding.inst (weaken k) a') (gUnary u a') = _
    rw [inst_weaken_tm]
  by_cases hM : mask node
  · have hOr : mask .eqStep ∨ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => a | ⟨2, _⟩ => g | ⟨3, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocusH m (gUnary u a) g k⟩})
        (B + {⟨Γ, gFocusH m a g kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusHUnary Γ u hOr)) assign
        (gFocusH m (gUnary u a) g k) [⟨Γ, gFocusH m a g kSub⟩]
        (by simp [gFocusH, gUnary, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocusH, gQCont1, gAct1, gUnary, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ a' B)
  · have hOr : ¬ mask .eqStep ∨ ¬ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => a | ⟨2, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocus m (gUnary u a) k⟩})
        (B + {⟨Γ, gFocus m a kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusUnary Γ u hOr)) assign
        (gFocus m (gUnary u a) k) [⟨Γ, gFocus m a kSub⟩]
        (by simp [gFocus, gUnary, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocus, gQCont1, gAct1, gUnary, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ a' B)

private theorem crun_focusM_binL {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {node : DepNode Judg} (hNode : node = .eqStep ∨ node = .rewriteStep)
    {Γ : Ctx TSig} (m : Term TSig Γ .mode) (b : Sg.Binary) {a a' c : Term TSig Γ .tm}
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) (B : Multiset (ScopedAtom TSig .atom))
    (hSub : ∀ k', CRun T mask (B + {⟨Γ, gFocusM mask node m a g k'⟩}) (B + {⟨Γ, gAct1 k' a'⟩})) :
    CRun T mask (B + {⟨Γ, gFocusM mask node m (gBinary b a c) g k⟩}) (B + {⟨Γ, gAct1 k (gBinary b a' c)⟩}) := by
  classical
  let kSub : Term TSig Γ .cont1 := gQCont1 (gAct1 (weaken k) (gBinary b (.var .zero) (weaken c)))
  have hRet : instCont1 (gAct1 (weaken k) (gBinary b (.var .zero) (weaken c))) a' = gAct1 k (gBinary b a' c) := by
    change gAct1 (OSLF.Binding.inst (weaken k) a') (gBinary b a' (OSLF.Binding.inst (weaken c) a')) = _
    rw [inst_weaken_tm, inst_weaken_tm]
  by_cases hM : mask node
  · have hOr : mask .eqStep ∨ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => a | ⟨2, _⟩ => c | ⟨3, _⟩ => g | ⟨4, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocusH m (gBinary b a c) g k⟩})
        (B + {⟨Γ, gFocusH m a g kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusHBinL Γ b hOr)) assign
        (gFocusH m (gBinary b a c) g k) [⟨Γ, gFocusH m a g kSub⟩]
        (by simp [gFocusH, gBinary, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocusH, gQCont1, gAct1, gBinary, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ a' B)
  · have hOr : ¬ mask .eqStep ∨ ¬ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => a | ⟨2, _⟩ => c | ⟨3, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocus m (gBinary b a c) k⟩})
        (B + {⟨Γ, gFocus m a kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusBinL Γ b hOr)) assign
        (gFocus m (gBinary b a c) k) [⟨Γ, gFocus m a kSub⟩]
        (by simp [gFocus, gBinary, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocus, gQCont1, gAct1, gBinary, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ a' B)

private theorem crun_focusM_binR {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {node : DepNode Judg} (hNode : node = .eqStep ∨ node = .rewriteStep)
    {Γ : Ctx TSig} (m : Term TSig Γ .mode) (b : Sg.Binary) {a c c' : Term TSig Γ .tm}
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) (B : Multiset (ScopedAtom TSig .atom))
    (hSub : ∀ k', CRun T mask (B + {⟨Γ, gFocusM mask node m c g k'⟩}) (B + {⟨Γ, gAct1 k' c'⟩})) :
    CRun T mask (B + {⟨Γ, gFocusM mask node m (gBinary b a c) g k⟩}) (B + {⟨Γ, gAct1 k (gBinary b a c')⟩}) := by
  classical
  let kSub : Term TSig Γ .cont1 := gQCont1 (gAct1 (weaken k) (gBinary b (weaken a) (.var .zero)))
  have hRet : instCont1 (gAct1 (weaken k) (gBinary b (weaken a) (.var .zero))) c' = gAct1 k (gBinary b a c') := by
    change gAct1 (OSLF.Binding.inst (weaken k) c') (gBinary b (OSLF.Binding.inst (weaken a) c') c') = _
    rw [inst_weaken_tm, inst_weaken_tm]
  by_cases hM : mask node
  · have hOr : mask .eqStep ∨ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => a | ⟨2, _⟩ => c | ⟨3, _⟩ => g | ⟨4, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocusH m (gBinary b a c) g k⟩})
        (B + {⟨Γ, gFocusH m c g kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusHBinR Γ b hOr)) assign
        (gFocusH m (gBinary b a c) g k) [⟨Γ, gFocusH m c g kSub⟩]
        (by simp [gFocusH, gBinary, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocusH, gQCont1, gAct1, gBinary, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ c' B)
  · have hOr : ¬ mask .eqStep ∨ ¬ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => a | ⟨2, _⟩ => c | ⟨3, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocus m (gBinary b a c) k⟩})
        (B + {⟨Γ, gFocus m c kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusBinR Γ b hOr)) assign
        (gFocus m (gBinary b a c) k) [⟨Γ, gFocus m c kSub⟩]
        (by simp [gFocus, gBinary, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocus, gQCont1, gAct1, gBinary, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ c' B)

private theorem crun_focusM_cConsHd {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {node : DepNode Judg} (hNode : node = .eqStep ∨ node = .rewriteStep)
    {Γ : Ctx TSig} (m : Term TSig Γ .mode) {hd hd' tl : Term TSig Γ .tm}
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) (B : Multiset (ScopedAtom TSig .atom))
    (hSub : ∀ k', CRun T mask (B + {⟨Γ, gFocusM mask node m hd g k'⟩}) (B + {⟨Γ, gAct1 k' hd'⟩})) :
    CRun T mask (B + {⟨Γ, gFocusM mask node m (gCCons hd tl) g k⟩}) (B + {⟨Γ, gAct1 k (gCCons hd' tl)⟩}) := by
  classical
  let kSub : Term TSig Γ .cont1 := gQCont1 (gAct1 (weaken k) (gCCons (.var .zero) (weaken tl)))
  have hRet : instCont1 (gAct1 (weaken k) (gCCons (.var .zero) (weaken tl))) hd' = gAct1 k (gCCons hd' tl) := by
    change gAct1 (OSLF.Binding.inst (weaken k) hd') (gCCons hd' (OSLF.Binding.inst (weaken tl) hd')) = _
    rw [inst_weaken_tm, inst_weaken_tm]
  by_cases hM : mask node
  · have hOr : mask .eqStep ∨ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => hd | ⟨2, _⟩ => tl | ⟨3, _⟩ => g | ⟨4, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocusH m (gCCons hd tl) g k⟩})
        (B + {⟨Γ, gFocusH m hd g kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusHCConsHd Γ hOr)) assign
        (gFocusH m (gCCons hd tl) g k) [⟨Γ, gFocusH m hd g kSub⟩]
        (by simp [gFocusH, gCCons, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocusH, gQCont1, gAct1, gCCons, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ hd' B)
  · have hOr : ¬ mask .eqStep ∨ ¬ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => hd | ⟨2, _⟩ => tl | ⟨3, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocus m (gCCons hd tl) k⟩})
        (B + {⟨Γ, gFocus m hd kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusCConsHd Γ hOr)) assign
        (gFocus m (gCCons hd tl) k) [⟨Γ, gFocus m hd kSub⟩]
        (by simp [gFocus, gCCons, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocus, gQCont1, gAct1, gCCons, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ hd' B)

private theorem crun_focusM_cConsTl {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {node : DepNode Judg} (hNode : node = .eqStep ∨ node = .rewriteStep)
    {Γ : Ctx TSig} (m : Term TSig Γ .mode) {hd tl tl' : Term TSig Γ .tm}
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) (B : Multiset (ScopedAtom TSig .atom))
    (hSub : ∀ k', CRun T mask (B + {⟨Γ, gFocusM mask node m tl g k'⟩}) (B + {⟨Γ, gAct1 k' tl'⟩})) :
    CRun T mask (B + {⟨Γ, gFocusM mask node m (gCCons hd tl) g k⟩}) (B + {⟨Γ, gAct1 k (gCCons hd tl')⟩}) := by
  classical
  let kSub : Term TSig Γ .cont1 := gQCont1 (gAct1 (weaken k) (gCCons (weaken hd) (.var .zero)))
  have hRet : instCont1 (gAct1 (weaken k) (gCCons (weaken hd) (.var .zero))) tl' = gAct1 k (gCCons hd tl') := by
    change gAct1 (OSLF.Binding.inst (weaken k) tl') (gCCons (OSLF.Binding.inst (weaken hd) tl') tl') = _
    rw [inst_weaken_tm, inst_weaken_tm]
  by_cases hM : mask node
  · have hOr : mask .eqStep ∨ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => hd | ⟨2, _⟩ => tl | ⟨3, _⟩ => g | ⟨4, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocusH m (gCCons hd tl) g k⟩})
        (B + {⟨Γ, gFocusH m tl g kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusHCConsTl Γ hOr)) assign
        (gFocusH m (gCCons hd tl) g k) [⟨Γ, gFocusH m tl g kSub⟩]
        (by simp [gFocusH, gCCons, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocusH, gQCont1, gAct1, gCCons, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ tl' B)
  · have hOr : ¬ mask .eqStep ∨ ¬ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (Γ, .tm), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => hd | ⟨2, _⟩ => tl | ⟨3, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocus m (gCCons hd tl) k⟩})
        (B + {⟨Γ, gFocus m tl kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusCConsTl Γ hOr)) assign
        (gFocus m (gCCons hd tl) k) [⟨Γ, gFocus m tl kSub⟩]
        (by simp [gFocus, gCCons, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [kSub, gFocus, gQCont1, gAct1, gCCons, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ tl' B)

private theorem crun_focusM_binder {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {node : DepNode Judg} (hNode : node = .eqStep ∨ node = .rewriteStep)
    {Γ : Ctx TSig} (m : Term TSig Γ .mode) (l : Sg.Binder) {body body' : Term TSig (.tm :: Γ) .tm}
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) (B : Multiset (ScopedAtom TSig .atom))
    (hSub : CRun T mask (B + {⟨Γ, gUnderBinder l k⟩} +
        {⟨.tm :: Γ, gFocusM mask node (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩})
      (B + {⟨Γ, gUnderBinder l k⟩} + {⟨.tm :: Γ, gAct1 (gQCont1 (gRet (.var .zero))) body'⟩})) :
    CRun T mask (B + {⟨Γ, gFocusM mask node m (gBinder l body) g k⟩}) (B + {⟨Γ, gAct1 k (gBinder l body')⟩}) := by
  classical
  have hExit : CStep T mask (B + {⟨Γ, gUnderBinder l k⟩} + {⟨.tm :: Γ, gRet body'⟩})
      (B + {⟨Γ, gAct1 k (gBinder l body')⟩}) := by
    let ar : List (MetaArity TSig) := [(Γ, .cont1), (.tm :: Γ, .tm)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => k | ⟨1, _⟩ => body'
    exact step_mk2Take (P := compileHOGSLT T mask) _ _ _
      (mem_compileHOGSLT_iff.mpr (.focusBinderExit Γ l)) assign
      (gUnderBinder l k) (gRet body') (gAct1 k (gBinder l body'))
      (by simp [gUnderBinder, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
        ar, assign])
      (by simp [gRet, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
        ar, assign])
      (by simp [gAct1, gBinder, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
        ar, assign]) B
  have hRetStep : CStep T mask
      (B + {⟨Γ, gUnderBinder l k⟩} + {⟨.tm :: Γ, gAct1 (gQCont1 (gRet (.var .zero))) body'⟩})
      (B + {⟨Γ, gUnderBinder l k⟩} + {⟨.tm :: Γ, gRet body'⟩}) :=
    cstep_act1 (gRet (.var .zero)) body' (B + {⟨Γ, gUnderBinder l k⟩})
  by_cases hM : mask node
  · have hOr : mask .eqStep ∨ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (.tm :: Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => body | ⟨2, _⟩ => g | ⟨3, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocusH m (gBinder l body) g k⟩})
        (B + {⟨Γ, gUnderBinder l k⟩} + {⟨.tm :: Γ, gFocusH (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩}) := by
      have hS := step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusHBinderEnter Γ l hOr)) assign
        (gFocusH m (gBinder l body) g k)
        [⟨Γ, gUnderBinder l k⟩, ⟨.tm :: Γ, gFocusH (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩]
        (by simp [gFocusH, gBinder, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [gUnderBinder, gFocusH, gQCont1, gRet, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
      rw [multiset_ofList_pair, ← Multiset.add_assoc] at hS
      exact hS
    simp only [gFocusM, hM, ↓reduceIte] at hSub ⊢
    exact ((Relation.ReflTransGen.head hEnter hSub).tail hRetStep).tail hExit
  · have hOr : ¬ mask .eqStep ∨ ¬ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (.tm :: Γ, .tm), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => body | ⟨2, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocus m (gBinder l body) k⟩})
        (B + {⟨Γ, gUnderBinder l k⟩} + {⟨.tm :: Γ, gFocus (weaken m) body (gQCont1 (gRet (.var .zero)))⟩}) := by
      have hS := step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusBinderEnter Γ l hOr)) assign
        (gFocus m (gBinder l body) k)
        [⟨Γ, gUnderBinder l k⟩, ⟨.tm :: Γ, gFocus (weaken m) body (gQCont1 (gRet (.var .zero)))⟩]
        (by simp [gFocus, gBinder, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [gUnderBinder, gFocus, gQCont1, gRet, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
      rw [multiset_ofList_pair, ← Multiset.add_assoc] at hS
      exact hS
    simp only [gFocusM, hM, ↓reduceIte] at hSub ⊢
    exact ((Relation.ReflTransGen.head hEnter hSub).tail hRetStep).tail hExit

private theorem crun_focusM_bindBinL {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {node : DepNode Judg} (hNode : node = .eqStep ∨ node = .rewriteStep)
    {Γ : Ctx TSig} (m : Term TSig Γ .mode) (bb : Sg.BindBin) {e e' : Term TSig Γ .tm}
    {body : Term TSig (.tm :: Γ) .tm}
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) (B : Multiset (ScopedAtom TSig .atom))
    (hSub : ∀ k', CRun T mask (B + {⟨Γ, gFocusM mask node m e g k'⟩}) (B + {⟨Γ, gAct1 k' e'⟩})) :
    CRun T mask (B + {⟨Γ, gFocusM mask node m (gBindBin bb e body) g k⟩})
      (B + {⟨Γ, gAct1 k (gBindBin bb e' body)⟩}) := by
  classical
  let bodyWk : Term TSig (.tm :: .tm :: Γ) .tm :=
    rename (liftRen (fun _ v => Var.succ v) [TargetSrt.tm]) body
  let kSub : Term TSig Γ .cont1 := gQCont1 (gAct1 (weaken k) (gBindBin bb (.var .zero) bodyWk))
  have hRet : instCont1 (gAct1 (weaken k) (gBindBin bb (.var .zero) bodyWk)) e' =
      gAct1 k (gBindBin bb e' body) := by
    change gAct1 (OSLF.Binding.inst (weaken k) e')
      (gBindBin bb e' (OSLF.Binding.bind (liftSub (extend e') [TargetSrt.tm]) bodyWk)) = _
    rw [inst_weaken_tm, inst_liftRen_weaken]
  by_cases hM : mask node
  · have hOr : mask .eqStep ∨ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (.tm :: Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => e | ⟨2, _⟩ => body | ⟨3, _⟩ => g | ⟨4, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocusH m (gBindBin bb e body) g k⟩})
        (B + {⟨Γ, gFocusH m e g kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusHBindBinL Γ bb hOr)) assign
        (gFocusH m (gBindBin bb e body) g k) [⟨Γ, gFocusH m e g kSub⟩]
        (by simp [gFocusH, gBindBin, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by
          have hB : rename (liftRen (fun _ v => Var.succ v) [TargetSrt.tm])
              (Rigid.includeTerm Empty.elim body) =
              Rigid.includeTerm Empty.elim bodyWk :=
            (includeTerm_rename (F := ground TSig) _ body).symm
          simp [kSub, gFocusH, gQCont1, gAct1, gBindBin, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs, ContextualFamily.instantiate_rename,
            hB, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ e' B)
  · have hOr : ¬ mask .eqStep ∨ ¬ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (.tm :: Γ, .tm), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => e | ⟨2, _⟩ => body | ⟨3, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocus m (gBindBin bb e body) k⟩})
        (B + {⟨Γ, gFocus m e kSub⟩}) := by
      simpa using step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusBindBinL Γ bb hOr)) assign
        (gFocus m (gBindBin bb e body) k) [⟨Γ, gFocus m e kSub⟩]
        (by simp [gFocus, gBindBin, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by
          have hB : rename (liftRen (fun _ v => Var.succ v) [TargetSrt.tm])
              (Rigid.includeTerm Empty.elim body) =
              Rigid.includeTerm Empty.elim bodyWk :=
            (includeTerm_rename (F := ground TSig) _ body).symm
          simp [kSub, gFocus, gQCont1, gAct1, gBindBin, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs, ContextualFamily.instantiate_rename,
            hB, ar, assign]) B
    have hRun := hSub kSub
    simp only [gFocusM, hM, ↓reduceIte] at hRun ⊢
    exact (Relation.ReflTransGen.head hEnter hRun).tail (hRet ▸ cstep_act1 _ e' B)

private theorem crun_focusM_bindBinR {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {node : DepNode Judg} (hNode : node = .eqStep ∨ node = .rewriteStep)
    {Γ : Ctx TSig} (m : Term TSig Γ .mode) (bb : Sg.BindBin) {e : Term TSig Γ .tm}
    {body body' : Term TSig (.tm :: Γ) .tm}
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1) (B : Multiset (ScopedAtom TSig .atom))
    (hSub : CRun T mask (B + {⟨Γ, gUnderBindBin bb e k⟩} +
        {⟨.tm :: Γ, gFocusM mask node (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩})
      (B + {⟨Γ, gUnderBindBin bb e k⟩} + {⟨.tm :: Γ, gAct1 (gQCont1 (gRet (.var .zero))) body'⟩})) :
    CRun T mask (B + {⟨Γ, gFocusM mask node m (gBindBin bb e body) g k⟩})
      (B + {⟨Γ, gAct1 k (gBindBin bb e body')⟩}) := by
  classical
  have hExit : CStep T mask (B + {⟨Γ, gUnderBindBin bb e k⟩} + {⟨.tm :: Γ, gRet body'⟩})
      (B + {⟨Γ, gAct1 k (gBindBin bb e body')⟩}) := by
    let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1), (.tm :: Γ, .tm)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => e | ⟨1, _⟩ => k | ⟨2, _⟩ => body'
    exact step_mk2Take (P := compileHOGSLT T mask) _ _ _
      (mem_compileHOGSLT_iff.mpr (.focusBindBinRExit Γ bb)) assign
      (gUnderBindBin bb e k) (gRet body') (gAct1 k (gBindBin bb e body'))
      (by simp [gUnderBindBin, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
        ar, assign])
      (by simp [gRet, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
        ar, assign])
      (by simp [gAct1, gBindBin, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
        ar, assign]) B
  have hRetStep : CStep T mask
      (B + {⟨Γ, gUnderBindBin bb e k⟩} + {⟨.tm :: Γ, gAct1 (gQCont1 (gRet (.var .zero))) body'⟩})
      (B + {⟨Γ, gUnderBindBin bb e k⟩} + {⟨.tm :: Γ, gRet body'⟩}) :=
    cstep_act1 (gRet (.var .zero)) body' (B + {⟨Γ, gUnderBindBin bb e k⟩})
  by_cases hM : mask node
  · have hOr : mask .eqStep ∨ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (.tm :: Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => e | ⟨2, _⟩ => body | ⟨3, _⟩ => g | ⟨4, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocusH m (gBindBin bb e body) g k⟩})
        (B + {⟨Γ, gUnderBindBin bb e k⟩} + {⟨.tm :: Γ, gFocusH (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩}) := by
      have hS := step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusHBindBinREnter Γ bb hOr)) assign
        (gFocusH m (gBindBin bb e body) g k)
        [⟨Γ, gUnderBindBin bb e k⟩, ⟨.tm :: Γ, gFocusH (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩]
        (by simp [gFocusH, gBindBin, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [gUnderBindBin, gFocusH, gQCont1, gRet, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
      rw [multiset_ofList_pair, ← Multiset.add_assoc] at hS
      exact hS
    simp only [gFocusM, hM, ↓reduceIte] at hSub ⊢
    exact ((Relation.ReflTransGen.head hEnter hSub).tail hRetStep).tail hExit
  · have hOr : ¬ mask .eqStep ∨ ¬ mask .rewriteStep := hNode.elim (fun h => .inl (h ▸ hM)) (fun h => .inr (h ▸ hM))
    let ar : List (MetaArity TSig) := [(Γ, .mode), (Γ, .tm), (.tm :: Γ, .tm), (Γ, .cont1)]
    let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
      fun | ⟨0, _⟩ => m | ⟨1, _⟩ => e | ⟨2, _⟩ => body | ⟨3, _⟩ => k
    have hEnter : CStep T mask (B + {⟨Γ, gFocus m (gBindBin bb e body) k⟩})
        (B + {⟨Γ, gUnderBindBin bb e k⟩} + {⟨.tm :: Γ, gFocus (weaken m) body (gQCont1 (gRet (.var .zero)))⟩}) := by
      have hS := step_mk1 (P := compileHOGSLT T mask) _ _
        (mem_compileHOGSLT_iff.mpr (.focusBindBinREnter Γ bb hOr)) assign
        (gFocus m (gBindBin bb e body) k)
        [⟨Γ, gUnderBindBin bb e k⟩, ⟨.tm :: Γ, gFocus (weaken m) body (gQCont1 (gRet (.var .zero)))⟩]
        (by simp [gFocus, gBindBin, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
          ar, assign])
        (by simp [gUnderBindBin, gFocus, gQCont1, gRet, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs, ar, assign]) B
      rw [multiset_ofList_pair, ← Multiset.add_assoc] at hS
      exact hS
    simp only [gFocusM, hM, ↓reduceIte] at hSub ⊢
    exact ((Relation.ReflTransGen.head hEnter hSub).tail hRetStep).tail hExit

-- Helper: `OSLF.Binding.bind σ` commutes with `gFocusM`, `gExchangeM`, `gReachM`, `gJudgM`, `gAbsentM`
private theorem bind_gFocusM (mask : DepNode Judg → Prop) (node : DepNode Judg)
    {Θ Γ : Ctx TSig} (σ : Sub TSig Θ Γ) (m : Term TSig Θ .mode) (s : Term TSig Θ .tm)
    (g : Term TSig Θ .hyp) (k : Term TSig Θ .cont1) :
    OSLF.Binding.bind σ (gFocusM mask node m s g k) =
      gFocusM mask node (OSLF.Binding.bind σ m) (OSLF.Binding.bind σ s)
        (OSLF.Binding.bind σ g) (OSLF.Binding.bind σ k) := by
  classical unfold gFocusM; split_ifs <;> rfl

private theorem bind_gExchangeM (mask : DepNode Judg → Prop)
    {Θ Γ : Ctx TSig} (σ : Sub TSig Θ Γ) (s : Term TSig Θ .tm)
    (g : Term TSig Θ .hyp) (k : Term TSig Θ .cont1) :
    OSLF.Binding.bind σ (gExchangeM mask s g k) =
      gExchangeM mask (OSLF.Binding.bind σ s) (OSLF.Binding.bind σ g) (OSLF.Binding.bind σ k) := by
  classical unfold gExchangeM; split_ifs <;> rfl

private theorem bind_gReachM (mask : DepNode Judg → Prop)
    {Θ Γ : Ctx TSig} (σ : Sub TSig Θ Γ) (s t : Term TSig Θ .tm)
    (g : Term TSig Θ .hyp) (k : Term TSig Θ .cont0) :
    OSLF.Binding.bind σ (gReachM mask s t g k) =
      gReachM mask (OSLF.Binding.bind σ s) (OSLF.Binding.bind σ t)
        (OSLF.Binding.bind σ g) (OSLF.Binding.bind σ k) := by
  classical unfold gReachM; split_ifs <;> rfl

private theorem bind_gJudgM (mask : DepNode Judg → Prop) (j : Judg)
    {Θ Γ : Ctx TSig} (σ : Sub TSig Θ Γ) (a : Term TSig Θ .tm)
    (g : Term TSig Θ .hyp) (k : Term TSig Θ .cont0) :
    OSLF.Binding.bind σ (gJudgM mask j a g k) =
      gJudgM mask j (OSLF.Binding.bind σ a) (OSLF.Binding.bind σ g) (OSLF.Binding.bind σ k) := by
  classical unfold gJudgM; split_ifs <;> rfl

private theorem bind_gAbsentM (mask : DepNode Judg → Prop) (j : Judg)
    {Θ Γ : Ctx TSig} (σ : Sub TSig Θ Γ) (a : Term TSig Θ .tm)
    (g : Term TSig Θ .hyp) (k : Term TSig Θ .cont0) :
    OSLF.Binding.bind σ (gAbsentM mask j a g k) =
      gAbsentM mask j (OSLF.Binding.bind σ a) (OSLF.Binding.bind σ g) (OSLF.Binding.bind σ k) := by
  classical unfold gAbsentM; split_ifs <;> rfl

private theorem maskHyp_eq_of_cond (mask : DepNode Judg → Prop) (u : DepNode Judg)
    {Γ : Ctx TSig} {g : Term TSig Γ .hyp} (h : ¬ mask u → g = gHNil) :
    maskHyp mask u g = g := by
  classical
  unfold maskHyp
  split_ifs with hu
  · rfl
  · exact (h hu).symm

/-- **Master Completeness Theorem (`compile_complete`)**: EVERY derivation of `Derives T mask Lower goal`
(covering arbitrary conditional equations, rewrites modulo equations, multi-step `path`,
pointwise `each`, local `assuming`, and stratified `absent`) compiles to a multi-step
nondeterministic HO Transform run in `compileHOGSLT T mask`! -/
theorem compile_complete {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Q : LowerQuery Sg Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)}
    (hBg : ScopedLowerBackground mask Lower Q Bg)
    {goal : SemGoal Sg Judg} (h : Derives T mask Lower goal) :
    match goal with
    | .premise env vals g p =>
        ∀ {Θ} (ρ : Ren TSig (List.replicate _ TargetSrt.tm ++ _) Θ) (σ : Sub TSig Θ _)
          (gP : Term TSig Θ .hyp) (kP : Term TSig Θ .cont0),
          SubMatchesVals ρ σ vals → OSLF.Binding.bind σ gP = g →
          ∀ F, (∀ x ∈ F, ¬ IsDerivedAtom x) →
          CRun T mask
            (Bg + F + {⟨_, OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP p)⟩})
            (Bg + F + {⟨_, gAct0 (OSLF.Binding.bind σ kP)⟩})
    | .each env vals g coll body =>
        ∀ {Θ} (ρ : Ren TSig (List.replicate _ TargetSrt.tm ++ _) Θ) (σ : Sub TSig Θ _)
          (gP : Term TSig Θ .hyp) (k : Term TSig _ .cont0),
          SubMatchesVals ρ σ vals → OSLF.Binding.bind σ gP = g →
          ∀ F, (∀ x ∈ F, ¬ IsDerivedAtom x) →
          let ρ' : Ren TSig (List.replicate (_ + 1) TargetSrt.tm ++ _) (.tm :: .cont0 :: Θ) :=
            fun s v => insertCont0Ren s (liftRen1 ρ s v)
          let B := OSLF.Binding.bind (liftSub σ [.tm, .cont0])
            (evalLowerPremise mask env ρ' (weaken2TmCont0 gP) (.var (.succ .zero)) body)
          CRun T mask (Bg + F + {⟨_, gEach coll (gQPred B) k⟩}) (Bg + F + {⟨_, gAct0 k⟩})
    | .oneEq g s t =>
        (¬ mask .eqStep → g = gHNil) →
        ∀ k F, (∀ x ∈ F, ¬ IsDerivedAtom x) →
        CRun T mask (Bg + F + {⟨_, gFocusM mask .eqStep gMSame s g k⟩})
          (Bg + F + {⟨_, gAct1 k t⟩})
    | .eqEquiv g s t =>
        (¬ mask .eqStep → g = gHNil) →
        ∀ k F, (∀ x ∈ F, ¬ IsDerivedAtom x) →
        CRun T mask (Bg + F + {⟨_, gExchangeM mask s g k⟩})
          (Bg + F + {⟨_, gAct1 k t⟩})
    | .oneRaw g s t =>
        (¬ mask .rewriteStep → g = gHNil) →
        ∀ k F, (∀ x ∈ F, ¬ IsDerivedAtom x) →
        CRun T mask (Bg + F + {⟨_, gFocusM mask .rewriteStep gMRawStep s g k⟩})
          (Bg + F + {⟨_, gAct1 k t⟩})
    | .stepMod g s t =>
        (¬ mask .rewriteStep → g = gHNil) →
        ∀ k F, (∀ x ∈ F, ¬ IsDerivedAtom x) →
        CRun T mask (Bg + F + {⟨_, gFocusM mask .rewriteStep gMStep s g k⟩})
          (Bg + F + {⟨_, gAct1 k t⟩})
    | .pathMod g s t =>
        (¬ mask .rewriteStep → g = gHNil) →
        ∀ k F, (∀ x ∈ F, ¬ IsDerivedAtom x) →
        CRun T mask (Bg + F + {⟨_, gReachM mask s t g k⟩})
          (Bg + F + {⟨_, gAct0 k⟩})
    | .judg g j a =>
        (¬ mask (.judg j) → g = gHNil) →
        ∀ k F, (∀ x ∈ F, ¬ IsDerivedAtom x) →
        CRun T mask (Bg + F + {⟨_, gJudgM mask j a g k⟩})
          (Bg + F + {⟨_, gAct0 k⟩}) := by
  classical
  have hMaskNil : ∀ (u : DepNode Judg) {Γ} (g : Term TSig Γ .hyp),
      ¬ mask u → maskHyp mask u g = gHNil := fun u _ g hu => by unfold maskHyp; simp [hu]
  induction h with
  | pOk =>
      intro _ _ _ _ _ _ _ _ _
      exact .refl
  | @pEq _ _ _ env vals g s t rest hEq _ ih =>
      intro Θ ρ σ gP kP hM hg F hF
      change CRun T mask
        (Bg + F + {⟨_, gEq (OSLF.Binding.bind σ (rename ρ (evalHOPat env s)))
          (OSLF.Binding.bind σ (rename ρ (evalHOPat env t)))
          (gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest)))⟩}) _
      rw [bind_rename_evalHOPat hM s, bind_rename_evalHOPat hM t, hEq]
      exact .head (cstep_eq _ _ _) (Relation.ReflTransGen.head (cstep_act0 _ _) (ih ρ σ gP kP hM hg F hF))
  | @pEquiv _ _ _ env vals g s t rest _ _ ih1 ih2 =>
      intro Θ ρ σ gP kP hM hg F hF
      let kBody : Term TSig (.tm :: _) .atom :=
        OSLF.Binding.bind (liftSub σ [.tm])
          (gEq (.var .zero) (weaken (rename ρ (evalHOPat env t)))
            (gQCont0 (weaken (evalLowerPremise mask env ρ gP kP rest))))
      have hInst : instCont1 kBody (evalPatAt env vals t) =
          gEq (evalPatAt env vals t) (evalPatAt env vals t)
            (gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))) := by
        dsimp only [kBody]
        rw [instCont1_bind]
        change gEq _ (OSLF.Binding.bind (extendSub1 σ _) (weaken _))
          (gQCont0 (OSLF.Binding.bind (extendSub1 σ _) (weaken _))) = _
        rw [bind_sub_weaken1, bind_sub_weaken1, bind_rename_evalHOPat hM]; rfl
      have h1 := ih1 (hMaskNil .eqStep g) (gQCont1 kBody) F hF
      have hExEq : gExchangeM mask (evalPatAt env vals s) (maskHyp mask .eqStep g) (gQCont1 kBody) =
          gExchangeM mask (evalPatAt env vals s) g (gQCont1 kBody) := by
        unfold gExchangeM maskHyp; split_ifs <;> rfl
      rw [hExEq] at h1
      have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.equiv s t rest)) =
          gExchangeM mask (evalPatAt env vals s) g (gQCont1 kBody) := by
        dsimp only [evalLowerPremise]
        rw [bind_gExchangeM, bind_rename_evalHOPat hM, hg]; rfl
      rw [hStart]
      exact (h1.tail (cstep_act1 _ _ _)).trans
        (by rw [hInst]; exact .head (cstep_eq _ _ _) (Relation.ReflTransGen.head (cstep_act0 _ _) (ih2 ρ σ gP kP hM hg F hF)))
  | @pStep _ _ _ env vals g s t rest _ _ ih1 ih2 =>
      intro Θ ρ σ gP kP hM hg F hF
      let kBody : Term TSig (.tm :: _) .atom :=
        OSLF.Binding.bind (liftSub σ [.tm])
          (gEq (.var .zero) (weaken (rename ρ (evalHOPat env t)))
            (gQCont0 (weaken (evalLowerPremise mask env ρ gP kP rest))))
      have hInst : instCont1 kBody (evalPatAt env vals t) =
          gEq (evalPatAt env vals t) (evalPatAt env vals t)
            (gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))) := by
        dsimp only [kBody]
        rw [instCont1_bind]
        change gEq _ (OSLF.Binding.bind (extendSub1 σ _) (weaken _))
          (gQCont0 (OSLF.Binding.bind (extendSub1 σ _) (weaken _))) = _
        rw [bind_sub_weaken1, bind_sub_weaken1, bind_rename_evalHOPat hM]; rfl
      have h1 := ih1 (hMaskNil .rewriteStep g) (gQCont1 kBody) F hF
      have hFocEq : gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) (maskHyp mask .rewriteStep g) (gQCont1 kBody) =
          gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) g (gQCont1 kBody) := by
        unfold gFocusM maskHyp; split_ifs <;> rfl
      rw [hFocEq] at h1
      have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.step s t rest)) =
          gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) g (gQCont1 kBody) := by
        dsimp only [evalLowerPremise]
        rw [bind_gFocusM, bind_rename_evalHOPat hM, hg]; rfl
      rw [hStart]
      exact (h1.tail (cstep_act1 _ _ _)).trans
        (by rw [hInst]; exact .head (cstep_eq _ _ _) (Relation.ReflTransGen.head (cstep_act0 _ _) (ih2 ρ σ gP kP hM hg F hF)))
  | @pStepBind _ _ _ env vals g s y rest _ _ ih1 ih2 =>
      intro Θ ρ σ gP kP hM hg F hF
      let kBody : Term TSig (.tm :: _) .atom :=
        OSLF.Binding.bind (liftSub σ [.tm])
          (evalLowerPremise mask env (δ := _ + 1) (liftRen1 ρ) (weaken gP) (weaken kP) rest)
      have hInst : instCont1 kBody y =
          OSLF.Binding.bind (extendSub1 σ y)
            (evalLowerPremise mask env (δ := _ + 1) (liftRen1 ρ) (weaken gP) (weaken kP) rest) :=
        instCont1_bind σ _ y
      have h1 := ih1 (hMaskNil .rewriteStep g) (gQCont1 kBody) F hF
      have hFocEq : gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) (maskHyp mask .rewriteStep g) (gQCont1 kBody) =
          gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) g (gQCont1 kBody) := by
        unfold gFocusM maskHyp; split_ifs <;> rfl
      rw [hFocEq] at h1
      have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.stepBind s rest)) =
          gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) g (gQCont1 kBody) := by
        dsimp only [evalLowerPremise]
        rw [bind_gFocusM, bind_rename_evalHOPat hM, hg]; rfl
      rw [hStart]
      have h2 := ih2 (liftRen1 ρ) (extendSub1 σ y) (weaken gP) (weaken kP)
        (subMatchesVals_stepBind hM y) (by rw [bind_sub_weaken1, hg]) F hF
      rw [bind_sub_weaken1] at h2
      exact (h1.tail (cstep_act1 _ _ _)).trans (hInst ▸ h2)
  | @pPath _ _ _ env vals g s t rest _ _ ih1 ih2 =>
      intro Θ ρ σ gP kP hM hg F hF
      let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
      have h1 := ih1 (hMaskNil .rewriteStep g) kNext F hF
      have hREq : gReachM mask (evalPatAt env vals s) (evalPatAt env vals t) (maskHyp mask .rewriteStep g) kNext =
          gReachM mask (evalPatAt env vals s) (evalPatAt env vals t) g kNext := by
        unfold gReachM maskHyp; split_ifs <;> rfl
      rw [hREq] at h1
      have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.path s t rest)) =
          gReachM mask (evalPatAt env vals s) (evalPatAt env vals t) g kNext := by
        dsimp only [evalLowerPremise]
        rw [bind_gReachM, bind_rename_evalHOPat hM, bind_rename_evalHOPat hM, hg]; rfl
      rw [hStart]
      exact (h1.tail (cstep_act0 _ _)).trans (ih2 ρ σ gP kP hM hg F hF)
  | @pJudg _ _ _ env vals g j arg rest _ _ ih1 ih2 =>
      intro Θ ρ σ gP kP hM hg F hF
      let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
      have h1 := ih1 (hMaskNil (.judg j) g) kNext F hF
      have hJEq : gJudgM mask j (evalPatAt env vals arg) (maskHyp mask (.judg j) g) kNext =
          gJudgM mask j (evalPatAt env vals arg) g kNext := by
        unfold gJudgM maskHyp; split_ifs <;> rfl
      rw [hJEq] at h1
      have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.judg j arg rest)) =
          gJudgM mask j (evalPatAt env vals arg) g kNext := by
        dsimp only [evalLowerPremise]
        rw [bind_gJudgM, bind_rename_evalHOPat hM, hg]; rfl
      rw [hStart]
      exact (h1.tail (cstep_act0 _ _)).trans (ih2 ρ σ gP kP hM hg F hF)
  | @pEach _ _ _ env vals g coll body rest _ _ ih1 ih2 =>
      intro Θ ρ σ gP kP hM hg F hF
      let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
      have h1 := ih1 ρ σ gP kNext hM hg F hF
      let ρ' : Ren TSig (List.replicate (_ + 1) TargetSrt.tm ++ _) (.tm :: .cont0 :: Θ) :=
        fun s v => insertCont0Ren s (liftRen1 ρ s v)
      let B := OSLF.Binding.bind (liftSub σ [.tm, .cont0])
        (evalLowerPremise mask env ρ' (weaken2TmCont0 gP) (.var (.succ .zero)) body)
      have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.each coll body rest)) =
          gEach (evalPatAt env vals coll) (gQPred B) kNext := by
        dsimp only [evalLowerPremise, B, ρ', kNext]
        change gEach (OSLF.Binding.bind σ (rename ρ (evalHOPat env coll))) _ _ = _
        rw [bind_rename_evalHOPat hM]; rfl
      rw [hStart]
      exact (h1.tail (cstep_act0 _ _)).trans (ih2 ρ σ gP kP hM hg F hF)
  | @pAssuming _ _ _ env vals g j arg sb rest _ _ ih1 ih2 =>
      intro Θ ρ σ gP kP hM hg F hF
      have hGCons : OSLF.Binding.bind σ (gHCons j (rename ρ (evalHOPat env arg)) gP) =
          gHCons j (evalPatAt env vals arg) g := by
        change gHCons j (OSLF.Binding.bind σ (rename ρ (evalHOPat env arg))) (OSLF.Binding.bind σ gP) = _
        rw [bind_rename_evalHOPat hM, hg]
      have h1 := ih1 ρ σ (gHCons j (rename ρ (evalHOPat env arg)) gP)
        (gQCont0 (evalLowerPremise mask env ρ gP kP rest)) hM hGCons F hF
      exact (h1.tail (cstep_act0 _ _)).trans (ih2 ρ σ gP kP hM hg F hF)
  | @pAbsent _ Γ _ env vals g j arg rest hAbs _ ih =>
      intro Θ ρ σ gP kP hM hg F hF
      let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
      have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.absent j arg rest)) =
          gAbsentM mask j (evalPatAt env vals arg) g kNext := by
        dsimp only [evalLowerPremise]
        rw [bind_gAbsentM, bind_rename_evalHOPat hM, hg]; rfl
      rw [hStart]
      have hStep : CStep T mask (Bg + F + {⟨Γ, gAbsentM mask j (evalPatAt env vals arg) g kNext⟩})
          (Bg + F + {⟨Γ, gAct0 kNext⟩}) := by
        by_cases hj : mask (.judg j)
        · simp only [gAbsentM, hj, ↓reduceIte]
          let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
          let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
            fun | ⟨0, _⟩ => evalPatAt env vals arg | ⟨1, _⟩ => g | ⟨2, _⟩ => kNext
          refine step_mkAbsent (P := compileHOGSLT T mask) _ _ _
            (mem_compileHOGSLT_iff.mpr (.absentH Γ j hj))
            (fun v => match v with
              | ⟨0, _⟩ => Or.inl (ment_gen _)
              | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
              | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
            assign (gAbsentH j (evalPatAt env vals arg) g kNext) (gDerivedH j (evalPatAt env vals arg) g) (gAct0 kNext)
            (by simp [gAbsentH, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by simp [gDerivedH, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by simp [gAct0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign]) (Bg + F) ?_
          intro hMemBag
          rcases Multiset.mem_add.mp hMemBag with hBF | hSing
          · rcases Multiset.mem_add.mp hBF with hInBg | hInF
            · apply hAbs
              have hEqMask : maskHyp mask (.judg j) g = g := by unfold maskHyp; simp [hj]
              rw [hEqMask]
              exact hBg.2.2.1 j _ g hj hInBg
            · exact hF _ hInF trivial
          · have hEq := Multiset.mem_singleton.mp hSing
            have hT := eq_of_heq (Sigma.mk.inj hEq).2
            cases hT
        · simp only [gAbsentM, hj, ↓reduceIte]
          let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont0)]
          let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
            fun | ⟨0, _⟩ => evalPatAt env vals arg | ⟨1, _⟩ => kNext
          refine step_mkAbsent (P := compileHOGSLT T mask) _ _ _
            (mem_compileHOGSLT_iff.mpr (.absentCF Γ j hj))
            (fun v => match v with
              | ⟨0, _⟩ => Or.inl (ment_gen _)
              | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _)))
            assign (gAbsent j (evalPatAt env vals arg) kNext) (gDerived j (evalPatAt env vals arg)) (gAct0 kNext)
            (by simp [gAbsent, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by simp [gDerived, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by simp [gAct0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign]) (Bg + F) ?_
          intro hMemBag
          rcases Multiset.mem_add.mp hMemBag with hBF | hSing
          · rcases Multiset.mem_add.mp hBF with hInBg | hInF
            · apply hAbs
              have hEqMask : maskHyp mask (.judg j) g = gHNil := by unfold maskHyp; simp [hj]
              rw [hEqMask]
              exact hBg.2.1 j _ hj hInBg
            · exact hF _ hInF trivial
          · have hEq := Multiset.mem_singleton.mp hSing
            have hT := eq_of_heq (Sigma.mk.inj hEq).2
            cases hT
      exact .head hStep (Relation.ReflTransGen.head (cstep_act0 _ _) (ih ρ σ gP kP hM hg F hF))
  | eNil =>
      intro _ _ _ _ k _ _ F _
      exact .single (cstep_eachEmpty _ k (Bg + F))
  | @eCons _ Γ δ env _ g hd tl body _ _ ih1 ih2 =>
      intro Θ ρ σ gP k hM hg F hF
      let ρ' : Ren TSig (List.replicate (δ + 1) TargetSrt.tm ++ Γ) (.tm :: .cont0 :: Θ) :=
        fun s v => insertCont0Ren s (liftRen1 ρ s v)
      let B := OSLF.Binding.bind (liftSub σ [.tm, .cont0])
        (evalLowerPremise mask env ρ' (weaken2TmCont0 gP) (.var (.succ .zero)) body)
      let kNext := gQCont0 (gEach tl (gQPred B) k)
      have hInst : instPred B hd kNext =
          OSLF.Binding.bind (extendSub2 σ hd kNext)
            (evalLowerPremise mask env ρ' (weaken2TmCont0 gP) (.var (.succ .zero)) body) :=
        instPred_bind σ _ hd kNext
      have h1 := ih1 ρ' (extendSub2 σ hd kNext) (weaken2TmCont0 gP) (.var (.succ .zero))
        (subMatchesVals_each hM hd kNext) (by rw [bind_sub_weaken2, hg]) F hF
      have h2 := ih2 ρ σ gP k hM hg F hF
      refine .head (cstep_eachCons hd tl B k (Bg + F)) ?_
      rw [hInst]
      exact (h1.tail (cstep_act0 _ _)).trans h2
  | @eqFwd Γ g eq hMem env _ ih =>
      intro hG k F hF
      have hP := ih (fun _ v => v) (fun _ v => .var v) (maskHyp mask .eqStep g)
        (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) subMatchesVals_id (OSLF.Binding.bind_id _) F hF
      rw [OSLF.Binding.bind_id, OSLF.Binding.bind_id] at hP
      by_cases hE : mask .eqStep
      · have hEqMask : maskHyp mask .eqStep g = g := by unfold maskHyp; simp [hE]
        rw [hEqMask] at hP
        let assign := mkPatAssign2 (e0 := (Γ, .hyp)) (e1 := (Γ, .cont1)) env g k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gFocusH gMSame (evalHOPat env eq.lhs) g k⟩})
            (Bg + F + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) g (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) eq.premises⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.eqHFwd Γ eq hMem hE)) assign
            (gFocusH gMSame (evalHOPat env eq.lhs) g k)
            [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) g (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) eq.premises⟩]
            (by
              dsimp only [fFocusH, fMSame, gFocusH, gMSame, instantiate, instantiateArgs,
                Rigid.includeTerm, Rigid.includeArgs]
              rw [instantiate_compileHOPat, instantiate_extraGen0, instantiate_extraGen1,
                patEnvOfAssign_mkPatAssign2, extra0_mkPatAssign2, extra1_mkPatAssign2])
            (by
              have hGInst : instantiate (mkTAssign assign) (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont1)]) =
                  Rigid.includeTerm (ground TSig).arity g := by
                rw [instantiate_extraGen0, extra0_mkPatAssign2]
              have hKInst : instantiate (mkTAssign assign)
                  (fQCont0 (fAct1 (extraGen1 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1))
                    (compileHOPat (extra := [(Γ, .hyp), (Γ, .cont1)]) eq.rhs))) =
                  Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) := by
                dsimp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm,
                  Rigid.includeArgs]
                rw [instantiate_extraGen1, instantiate_compileHOPat,
                  patEnvOfAssign_mkPatAssign2, extra1_mkPatAssign2]
              have hLP := instantiate_lowerPremise (δ := 0) (Θ := Γ) mask assign (fun _ v => v) g _ hGInst hKInst eq.premises
              rw [patEnvOfAssign_mkPatAssign2] at hLP
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              exact congrArg (fun x => [x]) (congrArg observe hLP)) (Bg + F)
        simp only [gFocusM, hE, ↓reduceIte]
        exact (Relation.ReflTransGen.head hStep hP).tail (cstep_act0 _ _)
      · have hEqMask : maskHyp mask .eqStep g = gHNil := by unfold maskHyp; simp [hE]
        rw [hEqMask] at hP
        let assign := mkPatAssign1 (e0 := (Γ, .cont1)) env k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gFocus gMSame (evalHOPat env eq.lhs) k⟩})
            (Bg + F + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) eq.premises⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.eqFwd Γ eq hMem hE)) assign
            (gFocus gMSame (evalHOPat env eq.lhs) k)
            [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) eq.premises⟩]
            (by
              dsimp only [fFocus, fMSame, gFocus, gMSame, instantiate, instantiateArgs,
                Rigid.includeTerm, Rigid.includeArgs]
              rw [instantiate_compileHOPat, instantiate_extraGen0,
                patEnvOfAssign_mkPatAssign1, extra0_mkPatAssign1])
            (by
              have hKInst : instantiate (mkTAssign assign)
                  (fQCont0 (fAct1 (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .cont1) [])
                    (compileHOPat (extra := [(Γ, .cont1)]) eq.rhs))) =
                  Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) := by
                dsimp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm,
                  Rigid.includeArgs]
                rw [instantiate_extraGen0, instantiate_compileHOPat,
                  patEnvOfAssign_mkPatAssign1, extra0_mkPatAssign1]
              have hLP := instantiate_lowerPremise (δ := 0) (Θ := Γ) (gP := fHNil) mask assign (fun _ v => v) gHNil _ rfl hKInst eq.premises
              rw [patEnvOfAssign_mkPatAssign1] at hLP
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              exact congrArg (fun x => [x]) (congrArg observe hLP)) (Bg + F)
        simp only [gFocusM, hE, ↓reduceIte]
        exact (Relation.ReflTransGen.head hStep hP).tail (cstep_act0 _ _)
  | @eqRev Γ g eq hMem env _ ih =>
      intro hG k F hF
      have hP := ih (fun _ v => v) (fun _ v => .var v) (maskHyp mask .eqStep g)
        (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) subMatchesVals_id (OSLF.Binding.bind_id _) F hF
      rw [OSLF.Binding.bind_id, OSLF.Binding.bind_id] at hP
      by_cases hE : mask .eqStep
      · have hEqMask : maskHyp mask .eqStep g = g := by unfold maskHyp; simp [hE]
        rw [hEqMask] at hP
        let assign := mkPatAssign2 (e0 := (Γ, .hyp)) (e1 := (Γ, .cont1)) env g k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gFocusH gMSame (evalHOPat env eq.rhs) g k⟩})
            (Bg + F + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) g (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) eq.premises⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.eqHRev Γ eq hMem hE)) assign
            (gFocusH gMSame (evalHOPat env eq.rhs) g k)
            [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) g (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) eq.premises⟩]
            (by
              dsimp only [fFocusH, fMSame, gFocusH, gMSame, instantiate, instantiateArgs,
                Rigid.includeTerm, Rigid.includeArgs]
              rw [instantiate_compileHOPat, instantiate_extraGen0, instantiate_extraGen1,
                patEnvOfAssign_mkPatAssign2, extra0_mkPatAssign2, extra1_mkPatAssign2])
            (by
              have hGInst : instantiate (mkTAssign assign) (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont1)]) =
                  Rigid.includeTerm (ground TSig).arity g := by
                rw [instantiate_extraGen0, extra0_mkPatAssign2]
              have hKInst : instantiate (mkTAssign assign)
                  (fQCont0 (fAct1 (extraGen1 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1))
                    (compileHOPat (extra := [(Γ, .hyp), (Γ, .cont1)]) eq.lhs))) =
                  Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) := by
                dsimp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm,
                  Rigid.includeArgs]
                rw [instantiate_extraGen1, instantiate_compileHOPat,
                  patEnvOfAssign_mkPatAssign2, extra1_mkPatAssign2]
              have hLP := instantiate_lowerPremise (δ := 0) (Θ := Γ) mask assign (fun _ v => v) g _ hGInst hKInst eq.premises
              rw [patEnvOfAssign_mkPatAssign2] at hLP
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              exact congrArg (fun x => [x]) (congrArg observe hLP)) (Bg + F)
        simp only [gFocusM, hE, ↓reduceIte]
        exact (Relation.ReflTransGen.head hStep hP).tail (cstep_act0 _ _)
      · have hEqMask : maskHyp mask .eqStep g = gHNil := by unfold maskHyp; simp [hE]
        rw [hEqMask] at hP
        let assign := mkPatAssign1 (e0 := (Γ, .cont1)) env k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gFocus gMSame (evalHOPat env eq.rhs) k⟩})
            (Bg + F + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) eq.premises⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.eqRev Γ eq hMem hE)) assign
            (gFocus gMSame (evalHOPat env eq.rhs) k)
            [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) eq.premises⟩]
            (by
              dsimp only [fFocus, fMSame, gFocus, gMSame, instantiate, instantiateArgs,
                Rigid.includeTerm, Rigid.includeArgs]
              rw [instantiate_compileHOPat, instantiate_extraGen0,
                patEnvOfAssign_mkPatAssign1, extra0_mkPatAssign1])
            (by
              have hKInst : instantiate (mkTAssign assign)
                  (fQCont0 (fAct1 (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .cont1) [])
                    (compileHOPat (extra := [(Γ, .cont1)]) eq.lhs))) =
                  Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) := by
                dsimp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm,
                  Rigid.includeArgs]
                rw [instantiate_extraGen0, instantiate_compileHOPat,
                  patEnvOfAssign_mkPatAssign1, extra0_mkPatAssign1]
              have hLP := instantiate_lowerPremise (δ := 0) (Θ := Γ) (gP := fHNil) mask assign (fun _ v => v) gHNil _ rfl hKInst eq.premises
              rw [patEnvOfAssign_mkPatAssign1] at hLP
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              exact congrArg (fun x => [x]) (congrArg observe hLP)) (Bg + F)
        simp only [gFocusM, hE, ↓reduceIte]
        exact (Relation.ReflTransGen.head hStep hP).tail (cstep_act0 _ _)
  | eqCongUnary u _ ih => intro hG k F hF; exact crun_focusM_unary (.inl rfl) gMSame u _ k (Bg + F) (fun k' => ih hG k' F hF)
  | eqCongBinL b _ ih => intro hG k F hF; exact crun_focusM_binL (.inl rfl) gMSame b _ k (Bg + F) (fun k' => ih hG k' F hF)
  | eqCongBinR b _ ih => intro hG k F hF; exact crun_focusM_binR (.inl rfl) gMSame b _ k (Bg + F) (fun k' => ih hG k' F hF)
  | eqCongBinder l _ ih =>
      intro hG k F hF
      have hSub := ih (fun hN => by rw [hG hN]; rfl) (gQCont1 (gRet (.var .zero)))
        (F + {⟨_, gUnderBinder l k⟩}) (fun x hx => by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · exact hF x h1
          · obtain rfl := Multiset.mem_singleton.mp h2; exact id)
      rw [← Multiset.add_assoc] at hSub
      exact crun_focusM_binder (.inl rfl) gMSame l _ k (Bg + F) hSub
  | eqCongBindBinL bb _ ih => intro hG k F hF; exact crun_focusM_bindBinL (.inl rfl) gMSame bb _ k (Bg + F) (fun k' => ih hG k' F hF)
  | @eqCongBindBinR _ _ bb e _ _ _ ih =>
      intro hG k F hF
      have hSub := ih (fun hN => by rw [hG hN]; rfl) (gQCont1 (gRet (.var .zero)))
        (F + {⟨_, gUnderBindBin bb e k⟩}) (fun x hx => by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · exact hF x h1
          · obtain rfl := Multiset.mem_singleton.mp h2; exact id)
      rw [← Multiset.add_assoc] at hSub
      exact crun_focusM_bindBinR (.inl rfl) gMSame bb _ k (Bg + F) hSub
  | eqCongCConsHd _ ih => intro hG k F hF; exact crun_focusM_cConsHd (.inl rfl) gMSame _ k (Bg + F) (fun k' => ih hG k' F hF)
  | eqCongCConsTl _ ih => intro hG k F hF; exact crun_focusM_cConsTl (.inl rfl) gMSame _ k (Bg + F) (fun k' => ih hG k' F hF)
  | @eqRefl Γ g s =>
      intro _ k F _
      by_cases hE : mask .eqStep
      · simp only [gExchangeM, hE, ↓reduceIte]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => g | ⟨2, _⟩ => k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gExchangeH s g k⟩}) (Bg + F + {⟨Γ, gAct1 k s⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.exchangeHStay Γ hE)) assign
            (gExchangeH s g k) [⟨Γ, gAct1 k s⟩]
            (by simp [gExchangeH, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign])
            (by simp [gAct1, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign]) (Bg + F)
        exact .single hStep
      · simp only [gExchangeM, hE, ↓reduceIte]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gExchange s k⟩}) (Bg + F + {⟨Γ, gAct1 k s⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.exchangeStay Γ hE)) assign
            (gExchange s k) [⟨Γ, gAct1 k s⟩]
            (by simp [gExchange, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign])
            (by simp [gAct1, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign]) (Bg + F)
        exact .single hStep
  | @eqStep Γ g s u t _ _ ih1 ih2 =>
      intro hG k F hF
      by_cases hE : mask .eqStep
      · let kNext := gQCont1 (gExchangeH (.var .zero) (weaken g) (weaken k))
        have hInst : instCont1 (gExchangeH (.var .zero) (weaken g) (weaken k)) u = gExchangeH u g k := by
          change gExchangeH u (OSLF.Binding.inst (weaken g) u) (OSLF.Binding.inst (weaken k) u) = _
          rw [inst_weaken_tm, inst_weaken_tm]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => g | ⟨2, _⟩ => k
        have hEnter : CStep T mask (Bg + F + {⟨Γ, gExchangeH s g k⟩})
            (Bg + F + {⟨Γ, gFocusH gMSame s g kNext⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.exchangeHStep Γ hE)) assign
            (gExchangeH s g k) [⟨Γ, gFocusH gMSame s g kNext⟩]
            (by simp [gExchangeH, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by simp [kNext, gFocusH, gMSame, gQCont1, gExchangeH, instantiate,
              instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign]) (Bg + F)
        have h1 := ih1 hG kNext F hF
        have h2 := ih2 hG k F hF
        simp only [gExchangeM, gFocusM, hE, ↓reduceIte] at h1 h2 ⊢
        exact ((Relation.ReflTransGen.head hEnter h1).tail (cstep_act1 _ u _)).trans (hInst ▸ h2)
      · let kNext := gQCont1 (gExchange (.var .zero) (weaken k))
        have hInst : instCont1 (gExchange (.var .zero) (weaken k)) u = gExchange u k := by
          change gExchange u (OSLF.Binding.inst (weaken k) u) = _
          rw [inst_weaken_tm]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => k
        have hEnter : CStep T mask (Bg + F + {⟨Γ, gExchange s k⟩})
            (Bg + F + {⟨Γ, gFocus gMSame s kNext⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.exchangeStep Γ hE)) assign
            (gExchange s k) [⟨Γ, gFocus gMSame s kNext⟩]
            (by simp [gExchange, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by simp [kNext, gFocus, gMSame, gQCont1, gExchange, instantiate,
              instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign]) (Bg + F)
        have h1 := ih1 hG kNext F hF
        have h2 := ih2 hG k F hF
        simp only [gExchangeM, gFocusM, hE, ↓reduceIte] at h1 h2 ⊢
        exact ((Relation.ReflTransGen.head hEnter h1).tail (cstep_act1 _ u _)).trans (hInst ▸ h2)
  | @rwRule Γ g rw hMem env _ ih =>
      intro hG k F hF
      have hP := ih (fun _ v => v) (fun _ v => .var v) (maskHyp mask .rewriteStep g)
        (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) subMatchesVals_id (OSLF.Binding.bind_id _) F hF
      rw [OSLF.Binding.bind_id, OSLF.Binding.bind_id] at hP
      by_cases hR : mask .rewriteStep
      · have hEqMask : maskHyp mask .rewriteStep g = g := by unfold maskHyp; simp [hR]
        rw [hEqMask] at hP
        let assign := mkPatAssign2 (e0 := (Γ, .hyp)) (e1 := (Γ, .cont1)) env g k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gFocusH gMRawStep (evalHOPat env rw.lhs) g k⟩})
            (Bg + F + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) g (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) rw.premises⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.rwH Γ rw hMem hR)) assign
            (gFocusH gMRawStep (evalHOPat env rw.lhs) g k)
            [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) g (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) rw.premises⟩]
            (by
              dsimp only [fFocusH, fMRawStep, gFocusH, gMRawStep, instantiate, instantiateArgs,
                Rigid.includeTerm, Rigid.includeArgs]
              rw [instantiate_compileHOPat, instantiate_extraGen0, instantiate_extraGen1,
                patEnvOfAssign_mkPatAssign2, extra0_mkPatAssign2, extra1_mkPatAssign2])
            (by
              have hGInst : instantiate (mkTAssign assign) (extraGen0 (arities := rw.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont1)]) =
                  Rigid.includeTerm (ground TSig).arity g := by
                rw [instantiate_extraGen0, extra0_mkPatAssign2]
              have hKInst : instantiate (mkTAssign assign)
                  (fQCont0 (fAct1 (extraGen1 (arities := rw.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1))
                    (compileHOPat (extra := [(Γ, .hyp), (Γ, .cont1)]) rw.rhs))) =
                  Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) := by
                dsimp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm,
                  Rigid.includeArgs]
                rw [instantiate_extraGen1, instantiate_compileHOPat,
                  patEnvOfAssign_mkPatAssign2, extra1_mkPatAssign2]
              have hLP := instantiate_lowerPremise (δ := 0) (Θ := Γ) mask assign (fun _ v => v) g _ hGInst hKInst rw.premises
              rw [patEnvOfAssign_mkPatAssign2] at hLP
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              exact congrArg (fun x => [x]) (congrArg observe hLP)) (Bg + F)
        simp only [gFocusM, hR, ↓reduceIte]
        exact (Relation.ReflTransGen.head hStep hP).tail (cstep_act0 _ _)
      · have hEqMask : maskHyp mask .rewriteStep g = gHNil := by unfold maskHyp; simp [hR]
        rw [hEqMask] at hP
        let assign := mkPatAssign1 (e0 := (Γ, .cont1)) env k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gFocus gMRawStep (evalHOPat env rw.lhs) k⟩})
            (Bg + F + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) rw.premises⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.rwCF Γ rw hMem hR)) assign
            (gFocus gMRawStep (evalHOPat env rw.lhs) k)
            [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) rw.premises⟩]
            (by
              dsimp only [fFocus, fMRawStep, gFocus, gMRawStep, instantiate, instantiateArgs,
                Rigid.includeTerm, Rigid.includeArgs]
              rw [instantiate_compileHOPat, instantiate_extraGen0,
                patEnvOfAssign_mkPatAssign1, extra0_mkPatAssign1])
            (by
              have hKInst : instantiate (mkTAssign assign)
                  (fQCont0 (fAct1 (extraGen0 (arities := rw.arities) (Γ := Γ) (Γ, .cont1) [])
                    (compileHOPat (extra := [(Γ, .cont1)]) rw.rhs))) =
                  Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) := by
                dsimp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm,
                  Rigid.includeArgs]
                rw [instantiate_extraGen0, instantiate_compileHOPat,
                  patEnvOfAssign_mkPatAssign1, extra0_mkPatAssign1]
              have hLP := instantiate_lowerPremise (δ := 0) (Θ := Γ) (gP := fHNil) mask assign (fun _ v => v) gHNil _ rfl hKInst rw.premises
              rw [patEnvOfAssign_mkPatAssign1] at hLP
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              exact congrArg (fun x => [x]) (congrArg observe hLP)) (Bg + F)
        simp only [gFocusM, hR, ↓reduceIte]
        exact (Relation.ReflTransGen.head hStep hP).tail (cstep_act0 _ _)
  | rwCongUnary u _ ih => intro hG k F hF; exact crun_focusM_unary (.inr rfl) gMRawStep u _ k (Bg + F) (fun k' => ih hG k' F hF)
  | rwCongBinL b _ ih => intro hG k F hF; exact crun_focusM_binL (.inr rfl) gMRawStep b _ k (Bg + F) (fun k' => ih hG k' F hF)
  | rwCongBinR b _ ih => intro hG k F hF; exact crun_focusM_binR (.inr rfl) gMRawStep b _ k (Bg + F) (fun k' => ih hG k' F hF)
  | rwCongBinder l _ ih =>
      intro hG k F hF
      have hSub := ih (fun hN => by rw [hG hN]; rfl) (gQCont1 (gRet (.var .zero)))
        (F + {⟨_, gUnderBinder l k⟩}) (fun x hx => by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · exact hF x h1
          · obtain rfl := Multiset.mem_singleton.mp h2; exact id)
      rw [← Multiset.add_assoc] at hSub
      exact crun_focusM_binder (.inr rfl) gMRawStep l _ k (Bg + F) hSub
  | rwCongBindBinL bb _ ih => intro hG k F hF; exact crun_focusM_bindBinL (.inr rfl) gMRawStep bb _ k (Bg + F) (fun k' => ih hG k' F hF)
  | @rwCongBindBinR _ _ bb e _ _ _ ih =>
      intro hG k F hF
      have hSub := ih (fun hN => by rw [hG hN]; rfl) (gQCont1 (gRet (.var .zero)))
        (F + {⟨_, gUnderBindBin bb e k⟩}) (fun x hx => by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · exact hF x h1
          · obtain rfl := Multiset.mem_singleton.mp h2; exact id)
      rw [← Multiset.add_assoc] at hSub
      exact crun_focusM_bindBinR (.inr rfl) gMRawStep bb _ k (Bg + F) hSub
  | rwCongCConsHd _ ih => intro hG k F hF; exact crun_focusM_cConsHd (.inr rfl) gMRawStep _ k (Bg + F) (fun k' => ih hG k' F hF)
  | rwCongCConsTl _ ih => intro hG k F hF; exact crun_focusM_cConsTl (.inr rfl) gMRawStep _ k (Bg + F) (fun k' => ih hG k' F hF)
  | @stepModMk Γ g s s1 s2 t _ _ _ ih1 ih2 ih3 =>
      intro hG k F hF
      by_cases hR : mask .rewriteStep
      · let k2 : Term TSig (.tm :: Γ) .cont1 :=
          gQCont1 (gExchangeM mask (.var .zero) (weaken (weaken g)) (weaken (weaken k)))
        let k1 : Term TSig Γ .cont1 :=
          gQCont1 (gFocusH gMRawStep (.var .zero) (weaken g) k2)
        have hInst1 : instCont1 (gFocusH gMRawStep (.var .zero) (weaken g) k2) s1 =
            gFocusH gMRawStep s1 g (gQCont1 (gExchangeM mask (.var .zero) (weaken g) (weaken k))) := by
          unfold instCont1 OSLF.Binding.inst
          let sub1 : Sub TSig (.tm :: .tm :: Γ) (.tm :: Γ) := liftSub (extend s1) [TargetSrt.tm]
          have hSubK2 : OSLF.Binding.bind sub1
              (gExchangeM mask (.var .zero)
                (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) g))
                (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) k))) =
              gExchangeM mask (.var .zero) (weaken (t := TargetSrt.tm) g) (weaken (t := TargetSrt.tm) k) := by
            rw [bind_gExchangeM]
            have hWk2 : ∀ {srt : TargetSrt} (x : Term TSig Γ srt),
                OSLF.Binding.bind sub1
                  (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) x)) =
                  weaken (t := TargetSrt.tm) x := by
              intro srt x
              unfold weaken
              rw [OSLF.Binding.bind_rename, OSLF.Binding.bind_rename]
              exact OSLF.Binding.bind_var_eq_rename (fun _ v => Var.succ v) x
            rw [hWk2 g, hWk2 k]; rfl
          change gFocusH gMRawStep s1 (OSLF.Binding.inst (weaken g) s1)
            (gQCont1 (OSLF.Binding.bind sub1
              (gExchangeM mask (.var .zero)
                (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) g))
                (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) k))))) = _
          rw [inst_weaken_tm, hSubK2]
        have hInst2 : instCont1 (gExchangeM mask (.var .zero) (weaken g) (weaken k)) s2 =
            gExchangeM mask s2 g k := by
          unfold instCont1 OSLF.Binding.inst
          rw [bind_gExchangeM]
          change gExchangeM mask s2 (OSLF.Binding.inst (weaken g) s2) (OSLF.Binding.inst (weaken k) s2) = _
          rw [inst_weaken_tm, inst_weaken_tm]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont1)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => g | ⟨2, _⟩ => k
        have hEnter : CStep T mask (Bg + F + {⟨Γ, gFocusH gMStep s g k⟩})
            (Bg + F + {⟨Γ, gExchangeM mask s g k1⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.focusHStepMod Γ hR)) assign
            (gFocusH gMStep s g k) [⟨Γ, gExchangeM mask s g k1⟩]
            (by simp [gFocusH, gMStep, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              apply congrArg (fun x => [x]); apply congrArg observe
              by_cases hE : mask .eqStep <;>
                simp [observe, fExchangeM, gExchangeM, fExchangeH, fExchange, fQCont1, fFocusH, fMRawStep,
                  gExchangeH, gExchange, gQCont1, gFocusH, gMRawStep, k1, k2, hE,
                  instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign]) (Bg + F)
        have h1 := ih1 (hMaskNil .eqStep _) k1 F hF
        have h2 := ih2 hG (gQCont1 (gExchangeM mask (.var .zero) (weaken g) (weaken k))) F hF
        have h3 := ih3 (hMaskNil .eqStep _) k F hF
        have hExEq : ∀ (x : Term TSig Γ .tm) (k' : Term TSig Γ .cont1),
            gExchangeM mask x (maskHyp mask .eqStep g) k' = gExchangeM mask x g k' := by
          intro x k'; unfold gExchangeM maskHyp; split_ifs <;> rfl
        rw [hExEq s k1] at h1
        rw [hExEq s2 k] at h3
        simp only [gFocusM, hR, ↓reduceIte] at h2 ⊢
        exact ((((Relation.ReflTransGen.head hEnter h1).tail (cstep_act1 _ s1 _)).trans (hInst1 ▸ h2)).tail (cstep_act1 _ s2 _)).trans (hInst2 ▸ h3)
      · have hgNil : g = gHNil := hG hR
        subst hgNil
        let k2 : Term TSig (.tm :: Γ) .cont1 :=
          gQCont1 (gExchangeM mask (.var .zero) gHNil (weaken (weaken k)))
        let k1 : Term TSig Γ .cont1 :=
          gQCont1 (gFocus gMRawStep (.var .zero) k2)
        have hInst1 : instCont1 (gFocus gMRawStep (.var .zero) k2) s1 =
            gFocus gMRawStep s1 (gQCont1 (gExchangeM mask (.var .zero) gHNil (weaken k))) := by
          unfold instCont1 OSLF.Binding.inst
          let sub1 : Sub TSig (.tm :: .tm :: Γ) (.tm :: Γ) := liftSub (extend s1) [TargetSrt.tm]
          have hSubK2 : OSLF.Binding.bind sub1
              (gExchangeM mask (.var .zero) gHNil
                (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) k))) =
              gExchangeM mask (.var .zero) gHNil (weaken (t := TargetSrt.tm) k) := by
            rw [bind_gExchangeM]
            have hWk2 : OSLF.Binding.bind sub1
                (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) k)) =
                weaken (t := TargetSrt.tm) k := by
              unfold weaken
              rw [OSLF.Binding.bind_rename, OSLF.Binding.bind_rename]
              exact OSLF.Binding.bind_var_eq_rename (fun _ v => Var.succ v) k
            rw [hWk2]; rfl
          change gFocus gMRawStep s1
            (gQCont1 (OSLF.Binding.bind sub1
              (gExchangeM mask (.var .zero) gHNil
                (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) k))))) = _
          rw [hSubK2]
        have hInst2 : instCont1 (gExchangeM mask (.var .zero) gHNil (weaken k)) s2 =
            gExchangeM mask s2 gHNil k := by
          unfold instCont1 OSLF.Binding.inst
          rw [bind_gExchangeM]
          change gExchangeM mask s2 gHNil (OSLF.Binding.inst (weaken k) s2) = _
          rw [inst_weaken_tm]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => k
        have hEnter : CStep T mask (Bg + F + {⟨Γ, gFocus gMStep s k⟩})
            (Bg + F + {⟨Γ, gExchangeM mask s gHNil k1⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.focusStepMod Γ hR)) assign
            (gFocus gMStep s k) [⟨Γ, gExchangeM mask s gHNil k1⟩]
            (by simp [gFocus, gMStep, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              apply congrArg (fun x => [x]); apply congrArg observe
              by_cases hE : mask .eqStep <;>
                simp [observe, fExchangeM, gExchangeM, fExchangeH, fExchange, fHNil, fQCont1, fFocus, fMRawStep,
                  gExchangeH, gExchange, gHNil, gQCont1, gFocus, gMRawStep, k1, k2, hE,
                  instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign]) (Bg + F)
        have h1 := ih1 (hMaskNil .eqStep _) k1 F hF
        have h2 := ih2 hG (gQCont1 (gExchangeM mask (.var .zero) gHNil (weaken k))) F hF
        have h3 := ih3 (hMaskNil .eqStep _) k F hF
        have hExEq : ∀ (x : Term TSig Γ .tm) (k' : Term TSig Γ .cont1),
            gExchangeM mask x (maskHyp mask .eqStep gHNil) k' = gExchangeM mask x gHNil k' := by
          intro x k'; unfold gExchangeM maskHyp; split_ifs <;> rfl
        rw [hExEq s k1] at h1
        rw [hExEq s2 k] at h3
        simp only [gFocusM, hR, ↓reduceIte] at h2 ⊢
        exact ((((Relation.ReflTransGen.head hEnter h1).tail (cstep_act1 _ s1 _)).trans (hInst1 ▸ h2)).tail (cstep_act1 _ s2 _)).trans (hInst2 ▸ h3)
  | @pathRefl Γ g s =>
      intro _ k F _
      by_cases hR : mask .rewriteStep
      · simp only [gReachM, hR, ↓reduceIte]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => s | ⟨2, _⟩ => g | ⟨3, _⟩ => k
        exact .single (step_mkEqTell (P := compileHOGSLT T mask) _ _ _ _
          (mem_compileHOGSLT_iff.mpr (.reachHStay Γ hR)) assign
          (gReachH s s g k) (gAct0 k)
          (by simp [gReachH, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            ar, assign])
          (by simp [ar, assign])
          (by simp [gAct0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            ar, assign]) (Bg + F))
      · simp only [gReachM, hR, ↓reduceIte]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .cont0)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => s | ⟨2, _⟩ => k
        exact .single (step_mkEqTell (P := compileHOGSLT T mask) _ _ _ _
          (mem_compileHOGSLT_iff.mpr (.reachStay Γ hR)) assign
          (gReach s s k) (gAct0 k)
          (by simp [gReach, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            ar, assign])
          (by simp [ar, assign])
          (by simp [gAct0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            ar, assign]) (Bg + F))
  | @pathStep Γ g s y t _ _ ih1 ih2 =>
      intro hG k F hF
      by_cases hR : mask .rewriteStep
      · let kNext := gQCont1 (gReachH (.var .zero) (weaken t) (weaken g) (weaken k))
        have hInst : instCont1 (gReachH (.var .zero) (weaken t) (weaken g) (weaken k)) y = gReachH y t g k := by
          change gReachH y (OSLF.Binding.inst (weaken t) y) (OSLF.Binding.inst (weaken g) y) (OSLF.Binding.inst (weaken k) y) = _
          rw [inst_weaken_tm, inst_weaken_tm, inst_weaken_tm]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => t | ⟨2, _⟩ => g | ⟨3, _⟩ => k
        have hEnter : CStep T mask (Bg + F + {⟨Γ, gReachH s t g k⟩})
            (Bg + F + {⟨Γ, gFocusH gMStep s g kNext⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.reachHStep Γ hR)) assign
            (gReachH s t g k) [⟨Γ, gFocusH gMStep s g kNext⟩]
            (by simp [gReachH, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by simp [kNext, gFocusH, gMStep, gQCont1, gReachH, instantiate,
              instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign]) (Bg + F)
        have h1 := ih1 hG kNext F hF
        have h2 := ih2 hG k F hF
        simp only [gReachM, gFocusM, hR, ↓reduceIte] at h1 h2 ⊢
        exact ((Relation.ReflTransGen.head hEnter h1).tail (cstep_act1 _ y _)).trans (hInst ▸ h2)
      · let kNext := gQCont1 (gReach (.var .zero) (weaken t) (weaken k))
        have hInst : instCont1 (gReach (.var .zero) (weaken t) (weaken k)) y = gReach y t k := by
          change gReach y (OSLF.Binding.inst (weaken t) y) (OSLF.Binding.inst (weaken k) y) = _
          rw [inst_weaken_tm, inst_weaken_tm]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .cont0)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => s | ⟨1, _⟩ => t | ⟨2, _⟩ => k
        have hEnter : CStep T mask (Bg + F + {⟨Γ, gReach s t k⟩})
            (Bg + F + {⟨Γ, gFocus gMStep s kNext⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.reachStep Γ hR)) assign
            (gReach s t k) [⟨Γ, gFocus gMStep s kNext⟩]
            (by simp [gReach, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by simp [kNext, gFocus, gMStep, gQCont1, gReach, instantiate,
              instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign]) (Bg + F)
        have h1 := ih1 hG kNext F hF
        have h2 := ih2 hG k F hF
        simp only [gReachM, gFocusM, hR, ↓reduceIte] at h1 h2 ⊢
        exact ((Relation.ReflTransGen.head hEnter h1).tail (cstep_act1 _ y _)).trans (hInst ▸ h2)
  | @jHyp Γ g j a hM =>
      intro _ k F _
      by_cases hj : mask (.judg j)
      · have hEqMask : maskHyp mask (.judg j) g = g := by unfold maskHyp; simp [hj]
        rw [hEqMask] at hM
        simp only [gJudgM, hj, ↓reduceIte]
        let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
        let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
          fun | ⟨0, _⟩ => a | ⟨1, _⟩ => g | ⟨2, _⟩ => k
        have hEnter : CStep T mask (Bg + F + {⟨Γ, gJudgH j a g k⟩})
            (Bg + F + {⟨Γ, gHypLookup j a g k⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.judgToHyp Γ j hj)) assign
            (gJudgH j a g k) [⟨Γ, gHypLookup j a g k⟩]
            (by simp [gJudgH, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ar, assign])
            (by simp [gHypLookup, instantiate, instantiateArgs,
              Rigid.includeTerm, Rigid.includeArgs, ar, assign]) (Bg + F)
        exact .head hEnter (crun_hypLookup hj hM k (Bg + F))
      · have hEqMask : maskHyp mask (.judg j) g = gHNil := by unfold maskHyp; simp [hj]
        rw [hEqMask] at hM
        exact nomatch hM
  | @jInf Γ g inf hMem env _ ih =>
      intro _ k F hF
      have hP := ih (fun _ v => v) (fun _ v => .var v) (maskHyp mask (.judg inf.head) g)
        k subMatchesVals_id (OSLF.Binding.bind_id _) F hF
      rw [OSLF.Binding.bind_id, OSLF.Binding.bind_id] at hP
      by_cases hj : mask (.judg inf.head)
      · have hEqMask : maskHyp mask (.judg inf.head) g = g := by unfold maskHyp; simp [hj]
        rw [hEqMask] at hP
        let assign := mkPatAssign2 (e0 := (Γ, .hyp)) (e1 := (Γ, .cont0)) env g k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gJudgH inf.head (evalHOPat env inf.arg) g k⟩})
            (Bg + F + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) g k inf.premises⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.infH Γ inf hMem hj)) assign
            (gJudgH inf.head (evalHOPat env inf.arg) g k)
            [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) g k inf.premises⟩]
            (by
              dsimp only [fJudgH, gJudgH, instantiate, instantiateArgs, Rigid.includeTerm,
                Rigid.includeArgs]
              rw [instantiate_compileHOPat, instantiate_extraGen0,
                instantiate_extraGen1, patEnvOfAssign_mkPatAssign2, extra0_mkPatAssign2,
                extra1_mkPatAssign2])
            (by
              have hGInst : instantiate (mkTAssign assign) (extraGen0 (arities := inf.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont0)]) =
                  Rigid.includeTerm (ground TSig).arity g := by
                rw [instantiate_extraGen0, extra0_mkPatAssign2]
              have hKInst : instantiate (mkTAssign assign) (extraGen1 (arities := inf.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont0)) =
                  Rigid.includeTerm (ground TSig).arity k := by
                rw [instantiate_extraGen1, extra1_mkPatAssign2]
              have hLP := instantiate_lowerPremise (δ := 0) (Θ := Γ) mask assign (fun _ v => v) g k hGInst hKInst inf.premises
              rw [patEnvOfAssign_mkPatAssign2] at hLP
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              exact congrArg (fun x => [x]) (congrArg observe hLP)) (Bg + F)
        simp only [gJudgM, hj, ↓reduceIte]
        exact .head hStep hP
      · have hEqMask : maskHyp mask (.judg inf.head) g = gHNil := by unfold maskHyp; simp [hj]
        rw [hEqMask] at hP
        let assign := mkPatAssign1 (e0 := (Γ, .cont0)) env k
        have hStep : CStep T mask (Bg + F + {⟨Γ, gJudg inf.head (evalHOPat env inf.arg) k⟩})
            (Bg + F + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil k inf.premises⟩}) := by
          simpa using step_mk1 (P := compileHOGSLT T mask) _ _
            (mem_compileHOGSLT_iff.mpr (.infCF Γ inf hMem hj)) assign
            (gJudg inf.head (evalHOPat env inf.arg) k)
            [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil k inf.premises⟩]
            (by
              dsimp only [fJudg, gJudg, instantiate, instantiateArgs, Rigid.includeTerm,
                Rigid.includeArgs]
              rw [instantiate_compileHOPat, instantiate_extraGen0,
                patEnvOfAssign_mkPatAssign1, extra0_mkPatAssign1])
            (by
              have hKInst : instantiate (mkTAssign assign) (extraGen0 (arities := inf.arities) (Γ := Γ) (Γ, .cont0) []) =
                  Rigid.includeTerm (ground TSig).arity k := by
                rw [instantiate_extraGen0, extra0_mkPatAssign1]
              have hLP := instantiate_lowerPremise (δ := 0) (Θ := Γ) (gP := fHNil) mask assign (fun _ v => v) gHNil k rfl hKInst inf.premises
              rw [patEnvOfAssign_mkPatAssign1] at hLP
              simp only [List.map_cons, List.map_nil, instantiateObservation, scopedLabel]
              exact congrArg (fun x => [x]) (congrArg observe hLP)) (Bg + F)
        simp only [gJudgM, hj, ↓reduceIte]
        exact .head hStep hP

end Completeness

/-! ### Soundness of `compileHOGSLT` (`cps_sound_stepN`) & Main Pillar 2–5 Adequacy Theorems -/

section Soundness

variable {Sg : HOSig} {Judg : Type}

local notation "TSig" => targetSig Sg Judg

attribute [local simp] tmv_eq_generator instantiate_generator mkTAssign
  instantiateObservation_observe_any scopedLabel_mk_ground
  instantiate_weaken_any weaken_includeTerm_any

/-- Predicate distinguishing binder-exit return atoms `aRet`. -/
def IsRetAtom : ScopedAtom TSig .atom → Prop
  | ⟨_, .op .aRet _⟩ => True
  | _ => False

/-- Predicate distinguishing active CPS control atoms (neither derived background,
saved binder frame, binder return, nor terminal output). -/
def IsActiveAtom (x : ScopedAtom TSig .atom) : Prop :=
  ¬ IsDerivedAtom x ∧ ¬ IsFrameAtom x ∧ ¬ IsRetAtom x ∧ ¬ IsTerminalAtom x

/-- A saved native-binder congruence frame at ambient context `Γ`. -/
inductive BinderFrame (Sg : HOSig) (Judg : Type) (Γ : Ctx (targetSig Sg Judg)) where
  | binder (l : Sg.Binder) (k : Term (targetSig Sg Judg) Γ .cont1)
  | bindBin (bb : Sg.BindBin) (e : Term (targetSig Sg Judg) Γ .tm)
      (k : Term (targetSig Sg Judg) Γ .cont1)

def BinderFrame.toAtom {Γ : Ctx TSig} : BinderFrame Sg Judg Γ → ScopedAtom TSig .atom
  | .binder l k => ⟨Γ, gUnderBinder l k⟩
  | .bindBin bb e k => ⟨Γ, gUnderBindBin bb e k⟩

/-- A LIFO stack of saved native-binder congruence frames connecting base context `Γ₀`
to current inner context `Γ`. Every frame in the stack lives at a strictly shorter
context than `Γ`, guaranteeing deterministic LIFO popping on binder exit. -/
inductive BinderStack (Sg : HOSig) (Judg : Type) (Γ₀ : Ctx (targetSig Sg Judg)) :
    Ctx (targetSig Sg Judg) → Type where
  | nil : BinderStack Sg Judg Γ₀ Γ₀
  | push {Γ : Ctx (targetSig Sg Judg)} :
      BinderStack Sg Judg Γ₀ Γ → BinderFrame Sg Judg Γ → BinderStack Sg Judg Γ₀ (.tm :: Γ)

def BinderStack.toBag {Γ₀ Γ : Ctx TSig} :
    BinderStack Sg Judg Γ₀ Γ → Multiset (ScopedAtom TSig .atom)
  | .nil => 0
  | .push rest fr => rest.toBag + {fr.toAtom}

private theorem binderStack_ctx_lt {Γ₀ Γ : Ctx TSig} :
    ∀ {fs : BinderStack Sg Judg Γ₀ Γ} {x : ScopedAtom TSig .atom},
      x ∈ fs.toBag → x.1.length < Γ.length
  | .nil, _, hx => nomatch hx
  | .push rest fr, x, hx => by
      rcases Multiset.mem_add.mp hx with hIn | hSing
      · exact Nat.lt_trans (binderStack_ctx_lt hIn) (Nat.lt_succ_self _)
      · obtain rfl := Multiset.mem_singleton.mp hSing
        cases fr <;> exact Nat.lt_succ_self _

private theorem binderStack_isFrame {Γ₀ Γ : Ctx TSig} :
    ∀ {fs : BinderStack Sg Judg Γ₀ Γ} {x : ScopedAtom TSig .atom},
      x ∈ fs.toBag → IsFrameAtom x
  | .nil, _, hx => nomatch hx
  | .push _ fr, x, hx => by
      rcases Multiset.mem_add.mp hx with hIn | hSing
      · exact binderStack_isFrame hIn
      · obtain rfl := Multiset.mem_singleton.mp hSing
        cases fr <;> trivial

private theorem binderStack_not_derived {Γ₀ Γ : Ctx TSig} {fs : BinderStack Sg Judg Γ₀ Γ}
    {x : ScopedAtom TSig .atom} (hx : x ∈ fs.toBag) : ¬ IsDerivedAtom x := by
  have hf := binderStack_isFrame hx
  rcases x with ⟨_, t⟩
  cases t with
  | var => exact hf.elim
  | op o _ => cases o <;> simp [IsFrameAtom, IsDerivedAtom] at hf ⊢

private theorem binderStack_not_ret {Γ₀ Γ : Ctx TSig} {fs : BinderStack Sg Judg Γ₀ Γ}
    {x : ScopedAtom TSig .atom} (hx : x ∈ fs.toBag) : ¬ IsRetAtom x := by
  have hf := binderStack_isFrame hx
  rcases x with ⟨_, t⟩
  cases t with
  | var => exact hf.elim
  | op o _ => cases o <;> simp [IsFrameAtom, IsRetAtom] at hf ⊢

private theorem binderStack_not_active {Γ₀ Γ : Ctx TSig} {fs : BinderStack Sg Judg Γ₀ Γ}
    {x : ScopedAtom TSig .atom} (hx : x ∈ fs.toBag) : ¬ IsActiveAtom x :=
  fun h => h.2.1 (binderStack_isFrame hx)

private theorem derived_not_active {x : ScopedAtom TSig .atom} (hd : IsDerivedAtom x) :
    ¬ IsActiveAtom x := fun h => h.1 hd

private theorem derived_not_ret {x : ScopedAtom TSig .atom} (hd : IsDerivedAtom x) :
    ¬ IsRetAtom x := by
  rcases x with ⟨_, t⟩
  cases t with
  | var => exact hd.elim
  | op o _ => cases o <;> simp [IsDerivedAtom, IsRetAtom] at hd ⊢

private theorem derived_not_frame {x : ScopedAtom TSig .atom} (hd : IsDerivedAtom x) :
    ¬ IsFrameAtom x := by
  rcases x with ⟨_, t⟩
  cases t with
  | var => exact hd.elim
  | op o _ => cases o <;> simp [IsDerivedAtom, IsFrameAtom] at hd ⊢

private theorem terminal_not_active {x : ScopedAtom TSig .atom} (ht : IsTerminalAtom x) :
    ¬ IsActiveAtom x := fun h => h.2.2.2 ht

private theorem terminal_not_ret {x : ScopedAtom TSig .atom} (ht : IsTerminalAtom x) :
    ¬ IsRetAtom x := by
  rcases x with ⟨_, t⟩
  cases t with
  | var => exact ht.elim
  | op o _ => cases o <;> simp [IsTerminalAtom, IsRetAtom] at ht ⊢

private theorem binderStack_ctx_eq_head {Γ₀ Γ' : Ctx TSig}
    {fs : BinderStack Sg Judg Γ₀ Γ'} {fr : BinderFrame Sg Judg Γ'}
    {x : ScopedAtom TSig .atom} (hx : x ∈ (fs.push fr).toBag)
    (hLen : x.1.length = Γ'.length) : x = fr.toAtom := by
  rcases Multiset.mem_add.mp hx with hIn | hSing
  · exact absurd hLen (Nat.ne_of_lt (binderStack_ctx_lt hIn))
  · exact Multiset.mem_singleton.mp hSing

private theorem eq_mkTAssign_uninclude {F : Frame TSig}
    (hG : Assignment F.arity (ground TSig).arity) :
    hG = mkTAssign (fun v => unincludeTerm (hG v)) := by
  funext v
  exact (includeTerm_unincludeTerm (hG v)).symm

private theorem ground_inst_eq_iff {F : Frame TSig} {Γ : Ctx TSig} {s : TargetSrt}
    (assign : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2)
    {pat : Term (signature TSig F.arity) Γ s} {a t : Term TSig Γ s}
    (hInst : instantiate (mkTAssign assign) pat = Rigid.includeTerm (ground TSig).arity a) :
    instantiateObservation (mkTAssign assign) (observe pat) =
      scopedLabel (ground TSig) ⟨Γ, t⟩ ↔ a = t := by
  constructor
  · intro h
    have hT := (observe_eq_scopedLabel_mk h).2
    exact Rigid.include_injective (ground TSig).arity a t (hInst.symm.trans hT)
  · rintro rfl
    exact congrArg observe hInst

private theorem scoped_eq_of_obs {Γ₁ Γ₂ : Ctx TSig}
    {t₁ : Term TSig Γ₁ .atom} {t₂ : Term TSig Γ₂ .atom}
    (h : observe (Rigid.includeTerm (ground TSig).arity t₁) =
      scopedLabel (ground TSig) ⟨Γ₂, t₂⟩) :
    (⟨Γ₁, t₁⟩ : ScopedAtom TSig .atom) = ⟨Γ₂, t₂⟩ :=
  scopedLabel_ground_inj h

private theorem observe_op_head_eq {Γ₁ Γ₂ : Ctx TSig}
    {o₁ o₂ : TargetOp Sg Judg .atom}
    {a₁ : Args (signature TSig (ground TSig).arity) (targetArity o₁) Γ₁}
    {a₂ : Args TSig (targetArity o₂) Γ₂}
    (h : observe (Term.op (S := signature TSig (ground TSig).arity) (.inl o₁) a₁) =
      scopedLabel (ground TSig) ⟨Γ₂, Term.op o₂ a₂⟩) :
    Γ₁ = Γ₂ ∧ o₁ = o₂ := by
  obtain ⟨rfl, hT⟩ := observe_eq_scopedLabel_mk h
  exact ⟨rfl, Sum.inl.inj (Term.op.inj hT).1⟩

private theorem instantiate_observe_isActive {F : Frame TSig} {Γ : Ctx TSig}
    {o : TargetOp Sg Judg .atom}
    {args : Args (signature TSig F.arity) (targetArity o) Γ}
    (hActive : ∀ (ts : Args TSig (targetArity o) Γ), IsActiveAtom ⟨Γ, .op o ts⟩)
    (hG : Assignment F.arity (ground TSig).arity)
    {x : ScopedAtom TSig .atom}
    (hEq : instantiateObservation hG (observe (top o args)) = scopedLabel (ground TSig) x) :
    IsActiveAtom x := by
  rcases x with ⟨Γx, tx⟩
  obtain ⟨rfl, hT⟩ := observe_eq_scopedLabel_mk hEq
  cases tx with
  | var => cases hT
  | op o' ts =>
      have hO : o = o' := Sum.inl.inj (Term.op.inj hT).1
      subst hO
      exact hActive ts

/-- Every rule in `compileHOGSLT T mask` has `read = []` and EITHER:
(1) takes a single `IsActiveAtom`, OR
(2) is one of the two native binder-exit 2-take rules (`focusBinderExit` / `focusBindBinRExit`). -/
private theorem compiledRule_take_classify {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {r : Rule (Terms TSig)} (hr : InCompiledProgram T mask r)
    {M : Multiset (ScopedAtom TSig .atom)} {taken read made : List (ScopedAtom TSig .atom)}
    (hF : GuardedGroundFires (S := TSig) TargetSrt.atom r M taken read made) :
    read = [] ∧
    ((∃ x, taken = [x] ∧ IsActiveAtom x) ∨
     (∃ Γ' l k body', r = ruleFocusBinderExitAt Γ' l ∧
        taken = [⟨Γ', gUnderBinder l k⟩, ⟨.tm :: Γ', gRet body'⟩] ∧
        made = [⟨Γ', gAct1 k (gBinder l body')⟩]) ∨
     (∃ Γ' bb e k body', r = ruleFocusBindBinRExitAt Γ' bb ∧
        taken = [⟨Γ', gUnderBindBin bb e k⟩, ⟨.tm :: Γ', gRet body'⟩] ∧
        made = [⟨Γ', gAct1 k (gBindBin bb e body')⟩])) := by
  obtain ⟨hG, hTake, hRead, _, _, hProd⟩ := hF
  have hNoRead : r.body.read = [] → read = [] := by
    intro hr0; rw [hr0] at hRead; cases read with
    | nil => rfl | cons _ _ => cases hRead
  have hOneActive : ∀ {r' : Rule (Terms TSig)} {Γ : Ctx TSig} {o : TargetOp Sg Judg .atom}
      {args : Args (signature TSig r'.locals.arity) (targetArity o) Γ}
      (hG' : Assignment r'.locals.arity (ground TSig).arity),
      r'.body.take.map (instantiateObservation hG') = taken.map (scopedLabel (ground TSig)) →
      r'.body.read.map (instantiateObservation hG') = read.map (scopedLabel (ground TSig)) →
      r'.body.take = [observe (top o args)] →
      r'.body.read = [] →
      (∀ ts, IsActiveAtom ⟨Γ, .op o ts⟩) →
      read = [] ∧ (∃ x, taken = [x] ∧ IsActiveAtom x) := by
    intro r' Γ o args hG' hTk hRd hT hR hAct
    have hRd0 : read = [] := by
      rw [hR] at hRd; cases read with | nil => rfl | cons _ _ => simp at hRd
    refine ⟨hRd0, ?_⟩
    cases taken with
    | nil => rw [hT] at hTk; simp at hTk
    | cons x xs =>
        cases xs with
        | cons _ _ => rw [hT] at hTk; simp at hTk
        | nil =>
            rw [hT] at hTk
            have hx := (List.cons.inj hTk).1
            exact ⟨x, rfl, instantiate_observe_isActive hAct hG' hx⟩
  cases hr with
  | act0 Γ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aAct0) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | act1 Γ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aAct1) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | eq Γ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aEq) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | eachEmpty Γ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aEach) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | eachCons Γ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aEach) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusUnary Γ u _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusBinL Γ b _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusBinR Γ b _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusCConsHd Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusCConsTl Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusBinderEnter Γ l _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusBindBinL Γ bb _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusBindBinREnter Γ bb _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusHUnary Γ u _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusHBinL Γ b _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusHBinR Γ b _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusHCConsHd Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusHCConsTl Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusHBinderEnter Γ l _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusHBindBinL Γ bb _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusHBindBinREnter Γ bb _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusBinderExit Γ l =>
      refine ⟨hNoRead rfl, .inr (.inl ?_)⟩
      let assign := fun v => unincludeTerm (hG v)
      rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
      let k : Term TSig Γ .cont1 := assign ⟨0, by simp⟩
      let body' : Term TSig (.tm :: Γ) .tm := assign ⟨1, by simp⟩
      cases taken with
      | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderExitAt] at hTake
      | cons t1 ts =>
          cases ts with
          | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderExitAt] at hTake
          | cons t2 ts' =>
              cases ts' with
              | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderExitAt] at hTake
              | nil =>
                  cases made with
                  | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderExitAt] at hProd
                  | cons m1 ms =>
                      cases ms with
                      | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderExitAt] at hProd
                      | nil =>
                          have h1 := (List.cons.inj hTake).1
                          have h2 := (List.cons.inj (List.cons.inj hTake).2).1
                          have hP := (List.cons.inj hProd).1
                          have ht1 : ⟨Γ, gUnderBinder l k⟩ = t1 := scoped_eq_of_obs (by
                            simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderExitAt, gUnderBinder, k,
                              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using h1)
                          have ht2 : ⟨.tm :: Γ, gRet body'⟩ = t2 := scoped_eq_of_obs (by
                            simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderExitAt, gRet, body',
                              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using h2)
                          have hm1 : ⟨Γ, gAct1 k (gBinder l body')⟩ = m1 := scoped_eq_of_obs (by
                            simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderExitAt, gAct1, gBinder, k, body',
                              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hP)
                          exact ⟨Γ, l, k, body', rfl, by rw [← ht1, ← ht2], by rw [← hm1]⟩
  | focusBindBinRExit Γ bb =>
      refine ⟨hNoRead rfl, .inr (.inr ?_)⟩
      let assign := fun v => unincludeTerm (hG v)
      rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
      let e : Term TSig Γ .tm := assign ⟨0, by simp⟩
      let k : Term TSig Γ .cont1 := assign ⟨1, by simp⟩
      let body' : Term TSig (.tm :: Γ) .tm := assign ⟨2, by simp⟩
      cases taken with
      | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinRExitAt] at hTake
      | cons t1 ts =>
          cases ts with
          | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinRExitAt] at hTake
          | cons t2 ts' =>
              cases ts' with
              | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinRExitAt] at hTake
              | nil =>
                  cases made with
                  | nil => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinRExitAt] at hProd
                  | cons m1 ms =>
                      cases ms with
                      | cons _ _ => simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinRExitAt] at hProd
                      | nil =>
                          have h1 := (List.cons.inj hTake).1
                          have h2 := (List.cons.inj (List.cons.inj hTake).2).1
                          have hP := (List.cons.inj hProd).1
                          have ht1 : ⟨Γ, gUnderBindBin bb e k⟩ = t1 := scoped_eq_of_obs (by
                            simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinRExitAt, gUnderBindBin, e, k,
                              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using h1)
                          have ht2 : ⟨.tm :: Γ, gRet body'⟩ = t2 := scoped_eq_of_obs (by
                            simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinRExitAt, gRet, body',
                              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using h2)
                          have hm1 : ⟨Γ, gAct1 k (gBindBin bb e body')⟩ = m1 := scoped_eq_of_obs (by
                            simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinRExitAt, gAct1, gBindBin, e, k, body',
                              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hP)
                          exact ⟨Γ, bb, e, k, body', rfl, by rw [← ht1, ← ht2], by rw [← hm1]⟩
  | exchangeStay Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aExchange) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | exchangeStep Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aExchange) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | exchangeHStay Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aExchangeH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | exchangeHStep Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aExchangeH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusStepMod Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | focusHStepMod Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | reachStay Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aReach) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | reachStep Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aReach) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | reachHStay Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aReachH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | reachHStep Γ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aReachH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | judgToHyp Γ j _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aJudgH j) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | hypHit Γ j _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aHypLookup j) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | hypSkip Γ j j' _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aHypLookup j) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | absentCF Γ j _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aAbsent j) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | absentH Γ j _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aAbsentH j) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | eqFwd Γ eq _ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | eqRev Γ eq _ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | eqHFwd Γ eq _ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | eqHRev Γ eq _ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | rwCF Γ rw _ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocus) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | rwH Γ rw _ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aFocusH) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | infCF Γ inf _ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aJudg inf.head) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩
  | infH Γ inf _ _ =>
      have ⟨h1, h2⟩ := hOneActive hG hTake hRead (o := .aJudgH inf.head) rfl rfl (fun _ => ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩)
      exact ⟨h1, .inl h2⟩

/-- When `act` is active (`IsActiveAtom`), any `CStep` from `Bg + fs.toBag + {⟨Γ, act⟩}`
must fire a 1-take rule consuming `⟨Γ, act⟩` itself, preserving `Bg + fs.toBag` untouched. -/
private theorem cstep_active_inv {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    {act : Term TSig Γ .atom} {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, act⟩}) M')
    (hAct : IsActiveAtom ⟨Γ, act⟩) :
    ∃ (r : Rule (Terms TSig)) (_ : InCompiledProgram T mask r)
      (hG : Assignment r.locals.arity (ground TSig).arity)
      (made : List (ScopedAtom TSig .atom)),
      r.body.take.map (instantiateObservation hG) = [scopedLabel (ground TSig) ⟨Γ, act⟩] ∧
      (∀ e ∈ r.body.tell, instantiateObservation hG e.1 = instantiateObservation hG e.2) ∧
      GroundChecksHold (S := TSig) TargetSrt.atom r (Bg + fs.toBag + {⟨Γ, act⟩}) hG ∧
      r.body.produce.map (instantiateObservation hG) = made.map (scopedLabel (ground TSig)) ∧
      M' = Bg + fs.toBag + Multiset.ofList made := by
  obtain ⟨r, hrMem, taken, read, made, hFires, hLe, hEqM'⟩ := hStep
  have hr := mem_compileHOGSLT_iff.mp hrMem
  obtain ⟨rfl, hClass⟩ := compiledRule_take_classify hr hFires
  have hNoRetInBag : ∀ y ∈ Bg + fs.toBag + {⟨Γ, act⟩}, ¬ IsRetAtom y := by
    intro y hy
    rcases Multiset.mem_add.mp hy with hBF | hSing
    · rcases Multiset.mem_add.mp hBF with hB | hF
      · exact derived_not_ret (hBgD y hB)
      · exact binderStack_not_ret hF
    · obtain rfl := Multiset.mem_singleton.mp hSing
      exact hAct.2.2.1
  rcases hClass with ⟨x, rfl, hxAct⟩ | ⟨Γ', l, k, body', _, rfl, _⟩ | ⟨Γ', bb, e, k, body', _, rfl, _⟩
  · have hxMem : x ∈ Bg + fs.toBag + {⟨Γ, act⟩} :=
      Multiset.mem_of_le hLe (by simp)
    have hxEq : x = ⟨Γ, act⟩ := by
      rcases Multiset.mem_add.mp hxMem with hBF | hSing
      · rcases Multiset.mem_add.mp hBF with hB | hF
        · exact absurd hxAct (derived_not_active (hBgD x hB))
        · exact absurd hxAct (binderStack_not_active hF)
      · exact Multiset.mem_singleton.mp hSing
    subst hxEq
    obtain ⟨hG, hTake, _, hTell, hChk, hProd⟩ := hFires
    refine ⟨r, hr, hG, made, hTake, hTell, hChk, hProd, ?_⟩
    simpa using hEqM'
  · exact absurd (trivial : IsRetAtom ⟨.tm :: Γ', gRet body'⟩)
      (hNoRetInBag ⟨.tm :: Γ', gRet body'⟩ (Multiset.mem_of_le hLe (by simp)))
  · exact absurd (trivial : IsRetAtom ⟨.tm :: Γ', gRet body'⟩)
      (hNoRetInBag ⟨.tm :: Γ', gRet body'⟩ (Multiset.mem_of_le hLe (by simp)))

/-- When the active atom is a binder return `gRet body'` at `.tm :: Γ'`, any `CStep`
must pop the exact head frame `fr` of `fs.push fr` in strict LIFO order! -/
private theorem cstep_ret_inv {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ' : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ') (fr : BinderFrame Sg Judg Γ')
    (body' : Term TSig (.tm :: Γ') .tm)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + (fs.push fr).toBag + {⟨.tm :: Γ', gRet body'⟩}) M') :
    match fr with
    | .binder l k => M' = Bg + fs.toBag + {⟨Γ', gAct1 k (gBinder l body')⟩}
    | .bindBin bb e k => M' = Bg + fs.toBag + {⟨Γ', gAct1 k (gBindBin bb e body')⟩} := by
  obtain ⟨r, hrMem, taken, read, made, hFires, hLe, hEqM'⟩ := hStep
  have hr := mem_compileHOGSLT_iff.mp hrMem
  obtain ⟨rfl, hClass⟩ := compiledRule_take_classify hr hFires
  have hNoAct : ∀ y ∈ Bg + (fs.push fr).toBag + {⟨.tm :: Γ', gRet body'⟩}, ¬ IsActiveAtom y := by
    intro y hy
    rcases Multiset.mem_add.mp hy with hBF | hSing
    · rcases Multiset.mem_add.mp hBF with hB | hF
      · exact derived_not_active (hBgD y hB)
      · exact binderStack_not_active hF
    · obtain rfl := Multiset.mem_singleton.mp hSing
      exact fun h => h.2.2.1 trivial
  have hRetUnique : ∀ {y : ScopedAtom TSig .atom},
      y ∈ Bg + (fs.push fr).toBag + {⟨.tm :: Γ', gRet body'⟩} →
      IsRetAtom y → y = ⟨.tm :: Γ', gRet body'⟩ := by
    intro y hy hR
    rcases Multiset.mem_add.mp hy with hBF | hSing
    · rcases Multiset.mem_add.mp hBF with hB | hF
      · exact absurd hR (derived_not_ret (hBgD y hB))
      · exact absurd hR (binderStack_not_ret hF)
    · exact Multiset.mem_singleton.mp hSing
  have hFrameMem : ∀ {y : ScopedAtom TSig .atom},
      y ∈ Bg + (fs.push fr).toBag + {⟨.tm :: Γ', gRet body'⟩} →
      IsFrameAtom y → y ∈ (fs.push fr).toBag := by
    intro y hy hFr
    rcases Multiset.mem_add.mp hy with hBF | hSing
    · rcases Multiset.mem_add.mp hBF with hB | hF
      · exact absurd hFr (derived_not_frame (hBgD y hB))
      · exact hF
    · obtain rfl := Multiset.mem_singleton.mp hSing
      exact nomatch hFr
  rcases hClass with ⟨x, rfl, hxAct⟩ | ⟨Γ'', l, k, b', _, rfl, rfl⟩ | ⟨Γ'', bb, e, k, b', _, rfl, rfl⟩
  · exact absurd hxAct (hNoAct x (Multiset.mem_of_le hLe (by simp)))
  · have hEq2 := hRetUnique (y := ⟨.tm :: Γ'', gRet b'⟩) (Multiset.mem_of_le hLe (by simp)) trivial
    have hΓ : Γ'' = Γ' := List.cons.inj (Sigma.mk.inj hEq2).1 |>.2
    subst Γ''
    have hb : b' = body' :=
      (Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj hEq2).2)).2)).1
    subst b'
    have hInS := hFrameMem (y := ⟨Γ', gUnderBinder l k⟩) (Multiset.mem_of_le hLe (by simp)) trivial
    have hHead := binderStack_ctx_eq_head hInS rfl
    cases fr with
    | binder l₀ k₀ =>
        have hOp := eq_of_heq (Sigma.mk.inj hHead).2
        have hL : l = l₀ := TargetOp.aUnderBinder.inj (Term.op.inj hOp).1
        subst l
        have hK : k = k₀ := (Args.cons.inj (eq_of_heq (Term.op.inj hOp).2)).1
        subst k
        have hPair := multiset_ofList_pair (⟨Γ', gUnderBinder l₀ k₀⟩ : ScopedAtom TSig .atom)
          ⟨.tm :: Γ', gRet body'⟩
        have hRe : Bg + (fs.push (.binder l₀ k₀)).toBag + {⟨.tm :: Γ', gRet body'⟩} =
            (Bg + fs.toBag) + ({⟨Γ', gUnderBinder l₀ k₀⟩} + {⟨.tm :: Γ', gRet body'⟩}) := by
          simp [BinderStack.toBag, BinderFrame.toAtom, Multiset.add_assoc]
        rw [hRe, hPair] at hEqM'
        simpa using hEqM'
    | bindBin bb₀ e₀ k₀ =>
        have hOp := eq_of_heq (Sigma.mk.inj hHead).2
        cases (Term.op.inj hOp).1
  · have hEq2 := hRetUnique (y := ⟨.tm :: Γ'', gRet b'⟩) (Multiset.mem_of_le hLe (by simp)) trivial
    have hΓ : Γ'' = Γ' := List.cons.inj (Sigma.mk.inj hEq2).1 |>.2
    subst Γ''
    have hb : b' = body' :=
      (Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj hEq2).2)).2)).1
    subst b'
    have hInS := hFrameMem (y := ⟨Γ', gUnderBindBin bb e k⟩) (Multiset.mem_of_le hLe (by simp)) trivial
    have hHead := binderStack_ctx_eq_head hInS rfl
    cases fr with
    | binder l₀ k₀ =>
        have hOp := eq_of_heq (Sigma.mk.inj hHead).2
        cases (Term.op.inj hOp).1
    | bindBin bb₀ e₀ k₀ =>
        have hOp := eq_of_heq (Sigma.mk.inj hHead).2
        have hBB : bb = bb₀ := TargetOp.aUnderBindBin.inj (Term.op.inj hOp).1
        subst bb
        have hArgs := Args.cons.inj (eq_of_heq (Term.op.inj hOp).2)
        have hE : e = e₀ := hArgs.1
        have hK : k = k₀ := (Args.cons.inj hArgs.2).1
        subst e; subst k
        have hPair := multiset_ofList_pair (⟨Γ', gUnderBindBin bb₀ e₀ k₀⟩ : ScopedAtom TSig .atom)
          ⟨.tm :: Γ', gRet body'⟩
        have hRe : Bg + (fs.push (.bindBin bb₀ e₀ k₀)).toBag + {⟨.tm :: Γ', gRet body'⟩} =
            (Bg + fs.toBag) + ({⟨Γ', gUnderBindBin bb₀ e₀ k₀⟩} + {⟨.tm :: Γ', gRet body'⟩}) := by
          simp [BinderStack.toBag, BinderFrame.toAtom, Multiset.add_assoc]
        rw [hRe, hPair] at hEqM'
        simpa using hEqM'

/-- An active atom can never appear inside `Bg + {⟨Γ₀, term⟩}` when `term` is terminal. -/
private theorem bag_active_ne_target {Bg : Multiset (ScopedAtom TSig .atom)}
    (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} {fs : BinderStack Sg Judg Γ₀ Γ}
    {act : Term TSig Γ .atom} (hAct : IsActiveAtom ⟨Γ, act⟩)
    {term : Term TSig Γ₀ .atom} (hTerm : IsTerminalAtom ⟨Γ₀, term⟩) :
    Bg + fs.toBag + {⟨Γ, act⟩} ≠ Bg + {⟨Γ₀, term⟩} := by
  intro hEq
  have hMem : ⟨Γ, act⟩ ∈ Bg + {⟨Γ₀, term⟩} := hEq ▸ (by simp)
  rcases Multiset.mem_add.mp hMem with hB | hSing
  · exact derived_not_active (hBgD _ hB) hAct
  · have hEq' := Multiset.mem_singleton.mp hSing
    rw [hEq'] at hAct
    exact terminal_not_active hTerm hAct

/-- A binder return atom `gRet` can never appear inside `Bg + {⟨Γ₀, term⟩}`. -/
private theorem bag_ret_ne_target {Bg : Multiset (ScopedAtom TSig .atom)}
    (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ' : Ctx TSig} {fs : BinderStack Sg Judg Γ₀ Γ'} {fr : BinderFrame Sg Judg Γ'}
    {body' : Term TSig (.tm :: Γ') .tm}
    {term : Term TSig Γ₀ .atom} (hTerm : IsTerminalAtom ⟨Γ₀, term⟩) :
    Bg + (fs.push fr).toBag + {⟨.tm :: Γ', gRet body'⟩} ≠ Bg + {⟨Γ₀, term⟩} := by
  intro hEq
  have hMem : ⟨.tm :: Γ', gRet body'⟩ ∈ Bg + {⟨Γ₀, term⟩} := hEq ▸ (by simp)
  rcases Multiset.mem_add.mp hMem with hB | hSing
  · exact derived_not_ret (hBgD _ hB) trivial
  · have hEq' := Multiset.mem_singleton.mp hSing
    rw [← hEq'] at hTerm
    exact terminal_not_ret hTerm trivial

/-- A terminal state `Bg + {⟨Γ₀, term⟩}` cannot take any `CStep`. -/
theorem cstep_terminal_impossible {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ : Ctx TSig} {term : Term TSig Γ₀ .atom} (hTerm : IsTerminalAtom ⟨Γ₀, term⟩)
    {M' : Multiset (ScopedAtom TSig .atom)} :
    ¬ CStep T mask (Bg + {⟨Γ₀, term⟩}) M' := by
  intro hStep
  obtain ⟨r, hrMem, taken, read, made, hFires, hLe, _⟩ := hStep
  obtain ⟨rfl, hClass⟩ := compiledRule_take_classify (mem_compileHOGSLT_iff.mp hrMem) hFires
  rcases hClass with ⟨x, rfl, hxAct⟩ | ⟨Γ', l, k, body', _, rfl, _⟩ | ⟨Γ', bb, e, k, body', _, rfl, _⟩
  · have hxMem : x ∈ Bg + {⟨Γ₀, term⟩} := Multiset.mem_of_le hLe (by simp)
    rcases Multiset.mem_add.mp hxMem with hB | hSing
    · exact derived_not_active (hBgD x hB) hxAct
    · obtain rfl := Multiset.mem_singleton.mp hSing
      exact terminal_not_active hTerm hxAct
  · have hMem : ⟨.tm :: Γ', gRet body'⟩ ∈ Bg + {⟨Γ₀, term⟩} := Multiset.mem_of_le hLe (by simp)
    rcases Multiset.mem_add.mp hMem with hB | hSing
    · exact derived_not_ret (hBgD _ hB) trivial
    · have hEq' := Multiset.mem_singleton.mp hSing
      rw [← hEq'] at hTerm
      exact terminal_not_ret hTerm trivial
  · have hMem : ⟨.tm :: Γ', gRet body'⟩ ∈ Bg + {⟨Γ₀, term⟩} := Multiset.mem_of_le hLe (by simp)
    rcases Multiset.mem_add.mp hMem with hB | hSing
    · exact derived_not_ret (hBgD _ hB) trivial
    · have hEq' := Multiset.mem_singleton.mp hSing
      rw [← hEq'] at hTerm
      exact terminal_not_ret hTerm trivial

/-- Helper: extract single produced atom from `r.body.produce = [observe prod]`. -/
private theorem single_prod_extract {F : Frame TSig} {Γp : Ctx TSig}
    {assign : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2}
    {prod : Term (signature TSig F.arity) Γp .atom}
    {pG : Term TSig Γp .atom}
    {made : List (ScopedAtom TSig .atom)}
    (hInst : instantiate (mkTAssign assign) prod = Rigid.includeTerm (ground TSig).arity pG)
    (hProd : [observe prod].map (instantiateObservation (mkTAssign assign)) =
      made.map (scopedLabel (ground TSig))) :
    made = [⟨Γp, pG⟩] := by
  cases made with
  | nil => simp at hProd
  | cons m ms =>
      cases ms with
      | cons _ _ => simp at hProd
      | nil =>
          have h1 := (List.cons.inj hProd).1
          rw [instantiateObservation_observe_any, hInst] at h1
          exact congrArg (fun x => [x]) (scoped_eq_of_obs h1).symm

/-- Helper: extract two produced atoms from `r.body.produce = [observe p1, observe p2]`. -/
private theorem pair_prod_extract {F : Frame TSig} {Γ1 Γ2 : Ctx TSig}
    {assign : (v : F.Names) → Term TSig (F.arity v).1 (F.arity v).2}
    {p1 : Term (signature TSig F.arity) Γ1 .atom}
    {p2 : Term (signature TSig F.arity) Γ2 .atom}
    {g1 : Term TSig Γ1 .atom} {g2 : Term TSig Γ2 .atom}
    {made : List (ScopedAtom TSig .atom)}
    (h1 : instantiate (mkTAssign assign) p1 = Rigid.includeTerm (ground TSig).arity g1)
    (h2 : instantiate (mkTAssign assign) p2 = Rigid.includeTerm (ground TSig).arity g2)
    (hProd : [observe p1, observe p2].map (instantiateObservation (mkTAssign assign)) =
      made.map (scopedLabel (ground TSig))) :
    made = [⟨Γ1, g1⟩, ⟨Γ2, g2⟩] := by
  cases made with
  | nil => simp at hProd
  | cons m1 ms =>
      cases ms with
      | nil => simp at hProd
      | cons m2 ms' =>
          cases ms' with
          | cons _ _ => simp at hProd
          | nil =>
              have hm1 := (List.cons.inj hProd).1
              have hm2 := (List.cons.inj (List.cons.inj hProd).2).1
              rw [instantiateObservation_observe_any, h1] at hm1
              rw [instantiateObservation_observe_any, h2] at hm2
              exact congrArg₂ List.cons (scoped_eq_of_obs hm1).symm
                (congrArg (fun x => [x]) (scoped_eq_of_obs hm2).symm)

private theorem obs_ctx_eq {Γ' Γ : Ctx TSig}
    {t₁ : Term (signature TSig (ground TSig).arity) Γ' .atom}
    {t₂ : Term TSig Γ .atom}
    (h : observe t₁ = scopedLabel (ground TSig) ⟨Γ, t₂⟩) :
    Γ' = Γ := (observe_eq_scopedLabel_mk h).1

/-! #### Individual 1-Step Rule Inversion Lemmas -/

private theorem inv_act0 {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (body : Term TSig Γ .atom) {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gAct0 (gQCont0 body)⟩}) M') :
    M' = Bg + fs.toBag + {⟨Γ, body⟩} := by
  obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM'⟩ :=
    cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
  cases hr with
  | act0 Γ' =>
      let assign := fun v => unincludeTerm (hG v)
      rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
      have h1 := (List.cons.inj hTake).1
      have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
      have hBody : assign ⟨0, by simp⟩ = body := by
        have hArg : Rigid.includeTerm (ground TSig).arity (assign ⟨0, by simp⟩) =
            Rigid.includeTerm (ground TSig).arity body := by
          have hA := (Args.cons.inj (eq_of_heq (Term.op.inj hT).2)).1
          have hQ := (Args.cons.inj (eq_of_heq (Term.op.inj hA).2)).1
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct0At, instantiate, instantiateArgs] using hQ
        exact Rigid.include_injective (ground TSig).arity _ _ hArg
      have hMade : made = [⟨Γ, body⟩] := single_prod_extract (assign := assign)
        (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct0At, hBody]) hProd
      simpa [hMade] using hEqM'
  | _ =>
      have h1 := (List.cons.inj hTake).1
      exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

private theorem inv_act1 {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (body : Term TSig (.tm :: Γ) .atom) (v : Term TSig Γ .tm)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gAct1 (gQCont1 body) v⟩}) M') :
    M' = Bg + fs.toBag + {⟨Γ, instCont1 body v⟩} := by
  obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM'⟩ :=
    cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
  cases hr with
  | act1 Γ' =>
      let assign := fun v => unincludeTerm (hG v)
      rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
      have h1 := (List.cons.inj hTake).1
      have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
      have hArgs := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
      have hBody : assign ⟨0, by simp⟩ = body := by
        have hQ := (Args.cons.inj (eq_of_heq (Term.op.inj hArgs.1).2)).1
        exact Rigid.include_injective (ground TSig).arity _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At, instantiate, instantiateArgs] using hQ)
      have hVal : assign ⟨1, by simp⟩ = v := by
        have hV := (Args.cons.inj hArgs.2).1
        exact Rigid.include_injective (ground TSig).arity _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAct1At, instantiate, instantiateArgs] using hV)
      have hPInst : instantiate (mkTAssign assign)
          (tAppCont1 (F := tFrameOf [(.tm :: Γ, .atom), (Γ, .tm)]) ⟨0, by simp⟩ rfl
            (tmv ⟨1, by simp⟩)) =
          Rigid.includeTerm (ground TSig).arity (instCont1 body v) := by
        let assign' : (i : (tFrameOf [(.tm :: Γ, .atom), (Γ, .tm)]).Names) →
            Term TSig ((tFrameOf [(.tm :: Γ, .atom), (Γ, .tm)]).arity i).1
              ((tFrameOf [(.tm :: Γ, .atom), (Γ, .tm)]).arity i).2 := assign
        change instantiate (mkTAssign assign') _ = _
        rw [instantiate_tAppCont1 (F := tFrameOf [(.tm :: Γ, .atom), (Γ, .tm)])
          (g := assign') (v := ⟨0, by simp⟩) (hv := rfl) (arg := tmv ⟨1, by simp⟩) v
          (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, assign', hVal])]
        change Rigid.includeTerm (ground TSig).arity (instCont1 (assign ⟨0, by simp⟩) v) = _
        rw [hBody]
      have hMade : made = [⟨Γ, instCont1 body v⟩] :=
        single_prod_extract (assign := assign) hPInst hProd
      simpa [hMade] using hEqM'
  | _ =>
      have h1 := (List.cons.inj hTake).1
      exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

private theorem inv_eq {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (s t : Term TSig Γ .tm) (k : Term TSig Γ .cont0)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gEq s t k⟩}) M') :
    s = t ∧ M' = Bg + fs.toBag + {⟨Γ, gAct0 k⟩} := by
  obtain ⟨r, hr, hG, made, hTake, hTell, _, hProd, hEqM'⟩ :=
    cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
  cases hr with
  | eq Γ' =>
      let assign := fun v => unincludeTerm (hG v)
      rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hTell hProd
      have h1 := (List.cons.inj hTake).1
      have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
      have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
      have hA2 := Args.cons.inj hA1.2
      have hA3 := Args.cons.inj hA2.2
      have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEqAt, instantiate, instantiateArgs] using hA1.1)
      have hT' : assign ⟨1, by simp⟩ = t := Rigid.include_injective _ _ _ (by
        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEqAt, instantiate, instantiateArgs] using hA2.1)
      have hK : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEqAt, instantiate, instantiateArgs] using hA3.1)
      have hEqST : s = t := by
        have hTel := hTell _ List.mem_cons_self
        have hTelT : Rigid.includeTerm (ground TSig).arity s = Rigid.includeTerm (ground TSig).arity t :=
          observe_injective (by simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEqAt, hS, hT'] using hTel)
        exact Rigid.include_injective _ _ _ hTelT
      have hMade : made = [⟨Γ, gAct0 k⟩] := single_prod_extract (assign := assign)
        (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEqAt, gAct0, hK, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs]) hProd
      exact ⟨hEqST, by simpa [hMade] using hEqM'⟩
  | _ =>
      have h1 := (List.cons.inj hTake).1
      exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

private theorem inv_each {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (coll : Term TSig Γ .tm) (B : Term TSig (.tm :: .cont0 :: Γ) .atom) (k : Term TSig Γ .cont0)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gEach coll (gQPred B) k⟩}) M') :
    (coll = gCNil ∧ M' = Bg + fs.toBag + {⟨Γ, gAct0 k⟩}) ∨
    (∃ hd tl, coll = gCCons hd tl ∧
      M' = Bg + fs.toBag + {⟨Γ, instPred B hd (gQCont0 (gEach tl (gQPred B) k))⟩}) := by
  obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM'⟩ :=
    cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
  cases hr with
  | eachEmpty Γ' =>
      let assign := fun v => unincludeTerm (hG v)
      rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
      have h1 := (List.cons.inj hTake).1
      have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
      have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
      have hA2 := Args.cons.inj hA1.2
      have hA3 := Args.cons.inj hA2.2
      have hColl : coll = gCNil :=
        (Rigid.include_injective _ gCNil coll (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEachEmptyAt, gCNil, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
      have hK : assign ⟨1, by simp⟩ = k := Rigid.include_injective _ _ _ (by
        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEachEmptyAt, instantiate, instantiateArgs] using hA3.1)
      have hMade : made = [⟨Γ, gAct0 k⟩] := single_prod_extract (assign := assign)
        (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEachEmptyAt, gAct0, hK, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs]) hProd
      exact .inl ⟨hColl, by simpa [hMade] using hEqM'⟩
  | eachCons Γ' =>
      let assign := fun v => unincludeTerm (hG v)
      rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
      have h1 := (List.cons.inj hTake).1
      have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
      have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
      have hA2 := Args.cons.inj hA1.2
      have hA3 := Args.cons.inj hA2.2
      let hd : Term TSig Γ .tm := assign ⟨0, by simp⟩
      let tl : Term TSig Γ .tm := assign ⟨1, by simp⟩
      have hColl : coll = gCCons hd tl :=
        (Rigid.include_injective _ (gCCons hd tl) coll (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEachConsAt, gCCons, hd, tl, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
      have hB : assign ⟨2, by simp⟩ = B := by
        have hQ := (Args.cons.inj (eq_of_heq (Term.op.inj hA2.1).2)).1
        exact Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEachConsAt, instantiate, instantiateArgs] using hQ)
      have hK : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEachConsAt, instantiate, instantiateArgs] using hA3.1)
      have hPInst : instantiate (mkTAssign assign)
          (tAppPred (F := tFrameOf [(Γ, .tm), (Γ, .tm), (.tm :: .cont0 :: Γ, .atom), (Γ, .cont0)])
            ⟨2, by simp⟩ rfl (tmv ⟨0, by simp⟩)
            (fQCont0 (fEach (tmv ⟨1, by simp⟩) (fQPred (tmv ⟨2, by simp⟩)) (tmv ⟨3, by simp⟩)))) =
          Rigid.includeTerm (ground TSig).arity (instPred B hd (gQCont0 (gEach tl (gQPred B) k))) := by
        let assign' : (i : (tFrameOf [(Γ, .tm), (Γ, .tm), (.tm :: .cont0 :: Γ, .atom), (Γ, .cont0)]).Names) →
            Term TSig ((tFrameOf [(Γ, .tm), (Γ, .tm), (.tm :: .cont0 :: Γ, .atom), (Γ, .cont0)]).arity i).1
              ((tFrameOf [(Γ, .tm), (Γ, .tm), (.tm :: .cont0 :: Γ, .atom), (Γ, .cont0)]).arity i).2 := assign
        change instantiate (mkTAssign assign') _ = _
        rw [instantiate_tAppPred
            (F := tFrameOf [(Γ, .tm), (Γ, .tm), (.tm :: .cont0 :: Γ, .atom), (Γ, .cont0)])
            (g := assign') (v := ⟨2, by simp⟩) (hv := rfl)
            (arg := tmv ⟨0, by simp⟩) hd
            (kNext := fQCont0 (fEach (tmv ⟨1, by simp⟩) (fQPred (tmv ⟨2, by simp⟩)) (tmv ⟨3, by simp⟩)))
            (gQCont0 (gEach tl (gQPred B) k))
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, assign', hd])
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, gQCont0, gEach, gQPred, assign', tl, hB, hK, instantiate, instantiateArgs,
              Rigid.includeTerm, Rigid.includeArgs])]
        change Rigid.includeTerm (ground TSig).arity (instPred (assign ⟨2, by simp⟩) hd _) = _
        rw [hB]
      have hMade : made = [⟨Γ, instPred B hd (gQCont0 (gEach tl (gQPred B) k))⟩] :=
        single_prod_extract (assign := assign) hPInst hProd
      exact .inr ⟨hd, tl, hColl, by simpa [hMade] using hEqM'⟩
  | _ =>
      have h1 := (List.cons.inj hTake).1
      exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

private theorem inv_hypLookup {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont0)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gHypLookup j a g k⟩}) M') :
    (∃ g', g = gHCons j a g' ∧ M' = Bg + fs.toBag + {⟨Γ, gAct0 k⟩}) ∨
    (∃ j' b g', g = gHCons j' b g' ∧ M' = Bg + fs.toBag + {⟨Γ, gHypLookup j a g' k⟩}) := by
  obtain ⟨r, hr, hG, made, hTake, hTell, _, hProd, hEqM'⟩ :=
    cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
  cases hr with
  | hypHit Γ' j0 _ =>
      let assign := fun v => unincludeTerm (hG v)
      rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hTell hProd
      have h1 := (List.cons.inj hTake).1
      have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
      have hJ : j0 = j := TargetOp.aHypLookup.inj (Sum.inl.inj (Term.op.inj hT).1)
      subst j0
      have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
      have hA2 := Args.cons.inj hA1.2
      have hA3 := Args.cons.inj hA2.2
      have hA : assign ⟨0, by simp⟩ = a := Rigid.include_injective _ _ _ (by
        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleHypHitAt, instantiate, instantiateArgs] using hA1.1)
      let b : Term TSig Γ .tm := assign ⟨1, by simp⟩
      let g' : Term TSig Γ .hyp := assign ⟨2, by simp⟩
      have hGeq : g = gHCons j b g' :=
        (Rigid.include_injective _ (gHCons j b g') g (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleHypHitAt, gHCons, b, g', instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
      have hK : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleHypHitAt, instantiate, instantiateArgs] using hA3.1)
      have hAB : a = b := by
        have hTel := hTell _ List.mem_cons_self
        have hTelT : Rigid.includeTerm (ground TSig).arity a = Rigid.includeTerm (ground TSig).arity b :=
          observe_injective (by simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleHypHitAt, hA, b] using hTel)
        exact Rigid.include_injective _ _ _ hTelT
      rw [← hAB] at hGeq
      have hMade : made = [⟨Γ, gAct0 k⟩] := single_prod_extract (assign := assign)
        (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleHypHitAt, gAct0, hK, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs]) hProd
      exact .inl ⟨g', hGeq, by simpa [hMade] using hEqM'⟩
  | hypSkip Γ' j0 j' _ =>
      let assign := fun v => unincludeTerm (hG v)
      rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
      have h1 := (List.cons.inj hTake).1
      have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
      have hJ : j0 = j := TargetOp.aHypLookup.inj (Sum.inl.inj (Term.op.inj hT).1)
      subst j0
      have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
      have hA2 := Args.cons.inj hA1.2
      have hA3 := Args.cons.inj hA2.2
      have hA : assign ⟨0, by simp⟩ = a := Rigid.include_injective _ _ _ (by
        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleHypSkipAt, instantiate, instantiateArgs] using hA1.1)
      let b : Term TSig Γ .tm := assign ⟨1, by simp⟩
      let g' : Term TSig Γ .hyp := assign ⟨2, by simp⟩
      have hGeq : g = gHCons j' b g' :=
        (Rigid.include_injective _ (gHCons j' b g') g (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleHypSkipAt, gHCons, b, g', instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
      have hK : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleHypSkipAt, instantiate, instantiateArgs] using hA3.1)
      have hMade : made = [⟨Γ, gHypLookup j a g' k⟩] := single_prod_extract (assign := assign)
        (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleHypSkipAt, gHypLookup, hA, g', hK, instantiate, instantiateArgs,
          Rigid.includeTerm, Rigid.includeArgs]) hProd
      exact .inr ⟨j', b, g', hGeq, by simpa [hMade] using hEqM'⟩
  | _ =>
      have h1 := (List.cons.inj hTake).1
      exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

private theorem inv_absentM {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Q : LowerQuery Sg Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)}
    (hBg : ScopedLowerBackground mask Lower Q Bg)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont0)
    (_hGnil : ¬ mask (.judg j) → g = gHNil)
    (hQ : Q ⟨Γ, j, maskHyp mask (.judg j) g, a⟩)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gAbsentM mask j a g k⟩}) M') :
    ¬ Lower j (maskHyp mask (.judg j) g) a ∧ M' = Bg + fs.toBag + {⟨Γ, gAct0 k⟩} := by
  classical
  by_cases hj : mask (.judg j)
  · simp only [gAbsentM, hj, ↓reduceIte] at hStep
    obtain ⟨r, hr, hG, made, hTake, _, hChk, hProd, hEqM'⟩ :=
      cstep_active_inv hBg.1 fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | absentH Γ' j0 _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hChk hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hJ : j0 = j := TargetOp.aAbsentH.inj (Sum.inl.inj (Term.op.inj hT).1)
        subst j0
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA3 := Args.cons.inj hA2.2
        have hA : assign ⟨0, by simp⟩ = a := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAbsentHAt, instantiate, instantiateArgs] using hA1.1)
        have hG' : assign ⟨1, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAbsentHAt, instantiate, instantiateArgs] using hA2.1)
        have hK : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAbsentHAt, instantiate, instantiateArgs] using hA3.1)
        have hNotLow : ¬ Lower j (maskHyp mask (.judg j) g) a := by
          intro hLow
          have hEqMask : maskHyp mask (.judg j) g = g := by unfold maskHyp; simp [hj]
          rw [hEqMask] at hLow hQ
          have hInBg : (⟨Γ, gDerivedH j a g⟩ : ScopedAtom TSig .atom) ∈ Bg :=
            hBg.2.2.2.2 j a g hj hQ hLow
          have hNo := hChk _ List.mem_cons_self (mkTAssign assign) (fun _ _ => rfl)
            ⟨Γ, gDerivedH j a g⟩ (by simp [hInBg])
          exact hNo (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAbsentHAt, gDerivedH, hA, hG', instantiate,
            instantiateArgs, Rigid.includeTerm, Rigid.includeArgs])
        have hMade : made = [⟨Γ, gAct0 k⟩] := single_prod_extract (assign := assign)
          (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAbsentHAt, gAct0, hK, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact ⟨hNotLow, by simpa [hMade] using hEqM'⟩
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)
  · simp only [gAbsentM, hj, ↓reduceIte] at hStep
    obtain ⟨r, hr, hG, made, hTake, _, hChk, hProd, hEqM'⟩ :=
      cstep_active_inv hBg.1 fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | absentCF Γ' j0 _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hChk hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hJ : j0 = j := TargetOp.aAbsent.inj (Sum.inl.inj (Term.op.inj hT).1)
        subst j0
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA : assign ⟨0, by simp⟩ = a := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAbsentAt, instantiate, instantiateArgs] using hA1.1)
        have hK : assign ⟨1, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAbsentAt, instantiate, instantiateArgs] using hA2.1)
        have hNotLow : ¬ Lower j (maskHyp mask (.judg j) g) a := by
          intro hLow
          have hEqMask : maskHyp mask (.judg j) g = gHNil := by unfold maskHyp; simp [hj]
          rw [hEqMask] at hLow hQ
          have hInBg : (⟨Γ, gDerived j a⟩ : ScopedAtom TSig .atom) ∈ Bg :=
            hBg.2.2.2.1 j a hj hQ hLow
          have hNo := hChk _ List.mem_cons_self (mkTAssign assign) (fun _ _ => rfl)
            ⟨Γ, gDerived j a⟩ (by simp [hInBg])
          exact hNo (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAbsentAt, gDerived, hA, instantiate,
            instantiateArgs, Rigid.includeTerm, Rigid.includeArgs])
        have hMade : made = [⟨Γ, gAct0 k⟩] := single_prod_extract (assign := assign)
          (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleAbsentAt, gAct0, hK, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact ⟨hNotLow, by simpa [hMade] using hEqM'⟩
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

private theorem inv_judgM {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont0)
    (_hGnil : ¬ mask (.judg j) → g = gHNil)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gJudgM mask j a g k⟩}) M') :
    (mask (.judg j) ∧ M' = Bg + fs.toBag + {⟨Γ, gHypLookup j a g k⟩}) ∨
    (∃ inf ∈ T.inferences, inf.head = j ∧
      ∃ env : PatEnv Sg Judg inf.arities Γ,
        evalHOPat env inf.arg = a ∧
        M' = Bg + fs.toBag +
          {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v)
            (maskHyp mask (.judg j) g) k inf.premises⟩}) := by
  classical
  by_cases hj : mask (.judg j)
  · simp only [gJudgM, hj, ↓reduceIte] at hStep
    obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM'⟩ :=
      cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | judgToHyp Γ' j0 _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hJ : j0 = j := TargetOp.aJudgH.inj (Sum.inl.inj (Term.op.inj hT).1)
        subst j0
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA3 := Args.cons.inj hA2.2
        have hA : assign ⟨0, by simp⟩ = a := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleJudgToHypAt, instantiate, instantiateArgs] using hA1.1)
        have hG' : assign ⟨1, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleJudgToHypAt, instantiate, instantiateArgs] using hA2.1)
        have hK : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleJudgToHypAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gHypLookup j a g k⟩] := single_prod_extract (assign := assign)
          (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleJudgToHypAt, gHypLookup, hA, hG', hK, instantiate,
            instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .inl ⟨hj, by simpa [hMade] using hEqM'⟩
    | infH Γ' inf hMem _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hJ : inf.head = j := TargetOp.aJudgH.inj (Sum.inl.inj (Term.op.inj hT).1)
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA3 := Args.cons.inj hA2.2
        have hArgEq : evalHOPat (patEnvOfAssign assign) inf.arg = a :=
          Rigid.include_injective _ _ _ ((instantiate_compileHOPat assign inf.arg).symm.trans hA1.1)
        have hGInst : instantiate (mkTAssign assign)
            (extraGen0 (arities := inf.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont0)]) =
            Rigid.includeTerm (ground TSig).arity g := hA2.1
        have hKInst : instantiate (mkTAssign assign)
            (extraGen1 (arities := inf.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont0)) =
            Rigid.includeTerm (ground TSig).arity k := hA3.1
        have hPInst := instantiate_lowerPremise (δ := 0) (Θ := Γ) mask assign (fun _ v => v)
          g k hGInst hKInst inf.premises
        have hMade : made = [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask
            (patEnvOfAssign assign) (fun _ v => v) g k inf.premises⟩] :=
          single_prod_extract (assign := assign) hPInst hProd
        have hEqMask : maskHyp mask (.judg j) g = g := by unfold maskHyp; simp [hj]
        exact .inr ⟨inf, hMem, hJ, patEnvOfAssign assign, hArgEq, by
          rw [hEqMask]; simpa [hMade] using hEqM'⟩
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)
  · simp only [gJudgM, hj, ↓reduceIte] at hStep
    obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM'⟩ :=
      cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | infCF Γ' inf hMem _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hJ : inf.head = j := TargetOp.aJudg.inj (Sum.inl.inj (Term.op.inj hT).1)
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hArgEq : evalHOPat (patEnvOfAssign assign) inf.arg = a :=
          Rigid.include_injective _ _ _ ((instantiate_compileHOPat assign inf.arg).symm.trans hA1.1)
        have hKInst : instantiate (mkTAssign assign)
            (extraGen0 (arities := inf.arities) (Γ := Γ) (Γ, .cont0) []) =
            Rigid.includeTerm (ground TSig).arity k := hA2.1
        have hPInst := instantiate_lowerPremise (δ := 0) (Θ := Γ) (gP := fHNil)
          mask assign (fun _ v => v) gHNil k rfl hKInst inf.premises
        have hMade : made = [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask
            (patEnvOfAssign assign) (fun _ v => v) gHNil k inf.premises⟩] :=
          single_prod_extract (assign := assign) hPInst hProd
        have hEqMask : maskHyp mask (.judg j) g = gHNil := by unfold maskHyp; simp [hj]
        exact .inr ⟨inf, hMem, hJ, patEnvOfAssign assign, hArgEq, by
          rw [hEqMask]; simpa [hMade] using hEqM'⟩
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

private theorem inv_reachM {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (s t : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont0)
    (_hGnil : ¬ mask .rewriteStep → g = gHNil)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gReachM mask s t g k⟩}) M') :
    (s = t ∧ M' = Bg + fs.toBag + {⟨Γ, gAct0 k⟩}) ∨
    M' = Bg + fs.toBag +
      {⟨Γ, gFocusM mask .rewriteStep gMStep s g
        (gQCont1 (gReachM mask (.var .zero) (weaken t) (weaken g) (weaken k)))⟩} := by
  classical
  by_cases hR : mask .rewriteStep
  · simp only [gReachM, gFocusM, hR, ↓reduceIte] at hStep ⊢
    obtain ⟨r, hr, hG, made, hTake, hTell, _, hProd, hEqM'⟩ :=
      cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | reachHStay Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hTell hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA3 := Args.cons.inj hA2.2
        have hA4 := Args.cons.inj hA3.2
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStayAt, instantiate, instantiateArgs] using hA1.1)
        have hT' : assign ⟨1, by simp⟩ = t := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStayAt, instantiate, instantiateArgs] using hA2.1)
        have hK : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStayAt, instantiate, instantiateArgs] using hA4.1)
        have hEqST : s = t := by
          have hTel := hTell _ List.mem_cons_self
          have hTelT : Rigid.includeTerm (ground TSig).arity s = Rigid.includeTerm (ground TSig).arity t :=
            observe_injective (by simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStayAt, hS, hT'] using hTel)
          exact Rigid.include_injective _ _ _ hTelT
        have hMade : made = [⟨Γ, gAct0 k⟩] := single_prod_extract (assign := assign)
          (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStayAt, gAct0, hK, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .inl ⟨hEqST, by simpa [hMade] using hEqM'⟩
    | reachHStep Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA3 := Args.cons.inj hA2.2
        have hA4 := Args.cons.inj hA3.2
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStepAt, instantiate, instantiateArgs] using hA1.1)
        have hT' : assign ⟨1, by simp⟩ = t := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStepAt, instantiate, instantiateArgs] using hA2.1)
        have hG' : assign ⟨2, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStepAt, instantiate, instantiateArgs] using hA3.1)
        have hK : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStepAt, instantiate, instantiateArgs] using hA4.1)
        have hMade : made = [⟨Γ, gFocusH gMStep s g
            (gQCont1 (gReachH (.var .zero) (weaken t) (weaken g) (weaken k)))⟩] :=
          single_prod_extract (assign := assign)
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachHStepAt, gFocusH, gMStep, gQCont1, gReachH, hS, hT', hG', hK,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .inr (by simpa [hMade] using hEqM')
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)
  · simp only [gReachM, gFocusM, hR, ↓reduceIte] at hStep ⊢
    obtain ⟨r, hr, hG, made, hTake, hTell, _, hProd, hEqM'⟩ :=
      cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | reachStay Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hTell hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA3 := Args.cons.inj hA2.2
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachStayAt, instantiate, instantiateArgs] using hA1.1)
        have hT' : assign ⟨1, by simp⟩ = t := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachStayAt, instantiate, instantiateArgs] using hA2.1)
        have hK : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachStayAt, instantiate, instantiateArgs] using hA3.1)
        have hEqST : s = t := by
          have hTel := hTell _ List.mem_cons_self
          have hTelT : Rigid.includeTerm (ground TSig).arity s = Rigid.includeTerm (ground TSig).arity t :=
            observe_injective (by simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachStayAt, hS, hT'] using hTel)
          exact Rigid.include_injective _ _ _ hTelT
        have hMade : made = [⟨Γ, gAct0 k⟩] := single_prod_extract (assign := assign)
          (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachStayAt, gAct0, hK, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .inl ⟨hEqST, by simpa [hMade] using hEqM'⟩
    | reachStep Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA3 := Args.cons.inj hA2.2
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachStepAt, instantiate, instantiateArgs] using hA1.1)
        have hT' : assign ⟨1, by simp⟩ = t := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachStepAt, instantiate, instantiateArgs] using hA2.1)
        have hK : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachStepAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gFocus gMStep s
            (gQCont1 (gReach (.var .zero) (weaken t) (weaken k)))⟩] :=
          single_prod_extract (assign := assign)
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleReachStepAt, gFocus, gMStep, gQCont1, gReach, hS, hT', hK,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .inr (by simpa [hMade] using hEqM')
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

private theorem inv_exchangeM {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (s : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1)
    (_hGnil : ¬ mask .eqStep → g = gHNil)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gExchangeM mask s g k⟩}) M') :
    M' = Bg + fs.toBag + {⟨Γ, gAct1 k s⟩} ∨
    M' = Bg + fs.toBag +
      {⟨Γ, gFocusM mask .eqStep gMSame s g
        (gQCont1 (gExchangeM mask (.var .zero) (weaken g) (weaken k)))⟩} := by
  classical
  by_cases hE : mask .eqStep
  · simp only [gExchangeM, gFocusM, hE, ↓reduceIte] at hStep ⊢
    obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM'⟩ :=
      cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | exchangeHStay Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA3 := Args.cons.inj hA2.2
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeHStayAt, instantiate, instantiateArgs] using hA1.1)
        have hK : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeHStayAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gAct1 k s⟩] := single_prod_extract (assign := assign)
          (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeHStayAt, gAct1, hS, hK, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .inl (by simpa [hMade] using hEqM')
    | exchangeHStep Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hA3 := Args.cons.inj hA2.2
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeHStepAt, instantiate, instantiateArgs] using hA1.1)
        have hG' : assign ⟨1, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeHStepAt, instantiate, instantiateArgs] using hA2.1)
        have hK : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeHStepAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gFocusH gMSame s g
            (gQCont1 (gExchangeH (.var .zero) (weaken g) (weaken k)))⟩] :=
          single_prod_extract (assign := assign)
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeHStepAt, gFocusH, gMSame, gQCont1, gExchangeH, hS, hG', hK,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .inr (by simpa [hMade] using hEqM')
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)
  · simp only [gExchangeM, gFocusM, hE, ↓reduceIte] at hStep ⊢
    obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM'⟩ :=
      cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | exchangeStay Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeStayAt, instantiate, instantiateArgs] using hA1.1)
        have hK : assign ⟨1, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeStayAt, instantiate, instantiateArgs] using hA2.1)
        have hMade : made = [⟨Γ, gAct1 k s⟩] := single_prod_extract (assign := assign)
          (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeStayAt, gAct1, hS, hK, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .inl (by simpa [hMade] using hEqM')
    | exchangeStep Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1
        have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeStepAt, instantiate, instantiateArgs] using hA1.1)
        have hK : assign ⟨1, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeStepAt, instantiate, instantiateArgs] using hA2.1)
        have hMade : made = [⟨Γ, gFocus gMSame s
            (gQCont1 (gExchange (.var .zero) (weaken k)))⟩] :=
          single_prod_extract (assign := assign)
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleExchangeStepAt, gFocus, gMSame, gQCont1, gExchange, hS, hK,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .inr (by simpa [hMade] using hEqM')
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

/-- Structured classification of every possible 1-step transition from a `gFocusM` atom. -/
private inductive FocusStepOutcome (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (Bg : Multiset (ScopedAtom TSig .atom))
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (node : DepNode Judg) (m : Term TSig Γ .mode) (s : Term TSig Γ .tm)
    (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1)
    (M' : Multiset (ScopedAtom TSig .atom)) : Prop where
  | unary (u : Sg.Unary) (a : Term TSig Γ .tm) (hs : s = gUnary u a)
      (hM : M' = Bg + fs.toBag + {⟨Γ, gFocusM mask node m a g
        (gQCont1 (gAct1 (weaken k) (gUnary u (.var .zero))))⟩})
  | binL (b : Sg.Binary) (a c : Term TSig Γ .tm) (hs : s = gBinary b a c)
      (hM : M' = Bg + fs.toBag + {⟨Γ, gFocusM mask node m a g
        (gQCont1 (gAct1 (weaken k) (gBinary b (.var .zero) (weaken c))))⟩})
  | binR (b : Sg.Binary) (a c : Term TSig Γ .tm) (hs : s = gBinary b a c)
      (hM : M' = Bg + fs.toBag + {⟨Γ, gFocusM mask node m c g
        (gQCont1 (gAct1 (weaken k) (gBinary b (weaken a) (.var .zero))))⟩})
  | cConsHd (hd tl : Term TSig Γ .tm) (hs : s = gCCons hd tl)
      (hM : M' = Bg + fs.toBag + {⟨Γ, gFocusM mask node m hd g
        (gQCont1 (gAct1 (weaken k) (gCCons (.var .zero) (weaken tl))))⟩})
  | cConsTl (hd tl : Term TSig Γ .tm) (hs : s = gCCons hd tl)
      (hM : M' = Bg + fs.toBag + {⟨Γ, gFocusM mask node m tl g
        (gQCont1 (gAct1 (weaken k) (gCCons (weaken hd) (.var .zero))))⟩})
  | binderEnter (l : Sg.Binder) (body : Term TSig (.tm :: Γ) .tm) (hs : s = gBinder l body)
      (hM : M' = Bg + (fs.push (.binder l k)).toBag +
        {⟨.tm :: Γ, gFocusM mask node (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩})
  | bindBinL (bb : Sg.BindBin) (e : Term TSig Γ .tm) (body : Term TSig (.tm :: Γ) .tm)
      (hs : s = gBindBin bb e body)
      (hM : M' = Bg + fs.toBag + {⟨Γ, gFocusM mask node m e g
        (gQCont1 (gAct1 (weaken k) (gBindBin bb (.var .zero)
          (rename (liftRen (fun _ v => Var.succ v) [TargetSrt.tm]) body))))⟩})
  | bindBinREnter (bb : Sg.BindBin) (e : Term TSig Γ .tm) (body : Term TSig (.tm :: Γ) .tm)
      (hs : s = gBindBin bb e body)
      (hM : M' = Bg + (fs.push (.bindBin bb e k)).toBag +
        {⟨.tm :: Γ, gFocusM mask node (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩})
  | eqFwd (hMode : m = gMSame) (eq : EqDecl Sg Judg) (hMem : eq ∈ T.equations)
      (env : PatEnv Sg Judg eq.arities Γ) (hs : s = evalHOPat env eq.lhs)
      (hM : M' = Bg + fs.toBag + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v)
        (maskHyp mask .eqStep g) (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) eq.premises⟩})
  | eqRev (hMode : m = gMSame) (eq : EqDecl Sg Judg) (hMem : eq ∈ T.equations)
      (env : PatEnv Sg Judg eq.arities Γ) (hs : s = evalHOPat env eq.rhs)
      (hM : M' = Bg + fs.toBag + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v)
        (maskHyp mask .eqStep g) (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) eq.premises⟩})
  | rw (hMode : m = gMRawStep) (rw : RewriteDecl Sg Judg) (hMem : rw ∈ T.rewrites)
      (env : PatEnv Sg Judg rw.arities Γ) (hs : s = evalHOPat env rw.lhs)
      (hM : M' = Bg + fs.toBag + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v)
        (maskHyp mask .rewriteStep g) (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) rw.premises⟩})
  | stepMod (hMode : m = gMStep)
      (hM : M' = Bg + fs.toBag + {⟨Γ, gExchangeM mask s (maskHyp mask .eqStep g)
        (gQCont1 (gFocusM mask .rewriteStep gMRawStep (.var .zero) (weaken g)
          (gQCont1 (gExchangeM mask (.var .zero) (weaken (weaken (maskHyp mask .eqStep g)))
            (weaken (weaken k))))))⟩})

/-- Complete 1-step inversion of `gFocusM` for all 3 modes (`gMSame`, `gMRawStep`, `gMStep`). -/
private theorem inv_focusM {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    {node : DepNode Judg} {m : Term TSig Γ .mode}
    (_hNodeMode : (node = .eqStep ∧ m = gMSame) ∨
      (node = .rewriteStep ∧ m = gMRawStep) ∨
      (node = .rewriteStep ∧ m = gMStep))
    (s : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1)
    (hGnil : ¬ mask node → g = gHNil)
    {M' : Multiset (ScopedAtom TSig .atom)}
    (hStep : CStep T mask (Bg + fs.toBag + {⟨Γ, gFocusM mask node m s g k⟩}) M') :
    FocusStepOutcome T mask Bg fs node m s g k M' := by
  classical
  by_cases hM : mask node
  · simp only [gFocusM, hM, ↓reduceIte] at hStep
    obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM'⟩ :=
      cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | focusHUnary Γ' u _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHUnaryAt, instantiate, instantiateArgs] using hA1.1)
        let a : Term TSig Γ .tm := assign ⟨1, by simp⟩
        have hs : s = gUnary u a := (Rigid.include_injective _ (gUnary u a) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHUnaryAt, gUnary, a, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hgEq : assign ⟨2, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHUnaryAt, instantiate, instantiateArgs] using hA3.1)
        have hkEq : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHUnaryAt, instantiate, instantiateArgs] using hA4.1)
        have hMade : made = [⟨Γ, gFocusH m a g (gQCont1 (gAct1 (weaken k) (gUnary u (.var .zero))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHUnaryAt, gFocusH, gQCont1, gAct1, gUnary, hmEq, a, hgEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .unary u a hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusHBinL Γ' b _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinLAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨a, haEq⟩ : ∃ a : Term TSig Γ .tm, assign ⟨1, by simp⟩ = a := ⟨_, rfl⟩
        obtain ⟨c, hcEq⟩ : ∃ c : Term TSig Γ .tm, assign ⟨2, by simp⟩ = c := ⟨_, rfl⟩
        have hs : s = gBinary b a c := (Rigid.include_injective _ (gBinary b a c) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinLAt, gBinary, haEq, hcEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hgEq : assign ⟨3, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinLAt, instantiate, instantiateArgs] using hA3.1)
        have hkEq : assign ⟨4, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinLAt, instantiate, instantiateArgs] using hA4.1)
        have hMade : made = [⟨Γ, gFocusH m a g (gQCont1 (gAct1 (weaken k) (gBinary b (.var .zero) (weaken c))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinLAt, gFocusH, gQCont1, gAct1, gBinary, hmEq, haEq, hcEq, hgEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .binL b a c hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusHBinR Γ' b _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinRAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨a, haEq⟩ : ∃ a : Term TSig Γ .tm, assign ⟨1, by simp⟩ = a := ⟨_, rfl⟩
        obtain ⟨c, hcEq⟩ : ∃ c : Term TSig Γ .tm, assign ⟨2, by simp⟩ = c := ⟨_, rfl⟩
        have hs : s = gBinary b a c := (Rigid.include_injective _ (gBinary b a c) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinRAt, gBinary, haEq, hcEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hgEq : assign ⟨3, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinRAt, instantiate, instantiateArgs] using hA3.1)
        have hkEq : assign ⟨4, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinRAt, instantiate, instantiateArgs] using hA4.1)
        have hMade : made = [⟨Γ, gFocusH m c g (gQCont1 (gAct1 (weaken k) (gBinary b (weaken a) (.var .zero))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinRAt, gFocusH, gQCont1, gAct1, gBinary, hmEq, haEq, hcEq, hgEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .binR b a c hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusHCConsHd Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsHdAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨hd, hhdEq⟩ : ∃ hd : Term TSig Γ .tm, assign ⟨1, by simp⟩ = hd := ⟨_, rfl⟩
        obtain ⟨tl, htlEq⟩ : ∃ tl : Term TSig Γ .tm, assign ⟨2, by simp⟩ = tl := ⟨_, rfl⟩
        have hs : s = gCCons hd tl := (Rigid.include_injective _ (gCCons hd tl) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsHdAt, gCCons, hhdEq, htlEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hgEq : assign ⟨3, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsHdAt, instantiate, instantiateArgs] using hA3.1)
        have hkEq : assign ⟨4, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsHdAt, instantiate, instantiateArgs] using hA4.1)
        have hMade : made = [⟨Γ, gFocusH m hd g (gQCont1 (gAct1 (weaken k) (gCCons (.var .zero) (weaken tl))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsHdAt, gFocusH, gQCont1, gAct1, gCCons, hmEq, hhdEq, htlEq, hgEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .cConsHd hd tl hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusHCConsTl Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsTlAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨hd, hhdEq⟩ : ∃ hd : Term TSig Γ .tm, assign ⟨1, by simp⟩ = hd := ⟨_, rfl⟩
        obtain ⟨tl, htlEq⟩ : ∃ tl : Term TSig Γ .tm, assign ⟨2, by simp⟩ = tl := ⟨_, rfl⟩
        have hs : s = gCCons hd tl := (Rigid.include_injective _ (gCCons hd tl) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsTlAt, gCCons, hhdEq, htlEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hgEq : assign ⟨3, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsTlAt, instantiate, instantiateArgs] using hA3.1)
        have hkEq : assign ⟨4, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsTlAt, instantiate, instantiateArgs] using hA4.1)
        have hMade : made = [⟨Γ, gFocusH m tl g (gQCont1 (gAct1 (weaken k) (gCCons (weaken hd) (.var .zero))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHCConsTlAt, gFocusH, gQCont1, gAct1, gCCons, hmEq, hhdEq, htlEq, hgEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .cConsTl hd tl hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusHBinderEnter Γ' l _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinderEnterAt, instantiate, instantiateArgs] using hA1.1)
        let body : Term TSig (.tm :: Γ) .tm := assign ⟨1, by simp⟩
        have hs : s = gBinder l body := (Rigid.include_injective _ (gBinder l body) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinderEnterAt, gBinder, body, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hgEq : assign ⟨2, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinderEnterAt, instantiate, instantiateArgs] using hA3.1)
        have hkEq : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinderEnterAt, instantiate, instantiateArgs] using hA4.1)
        have hMade : made = [⟨Γ, gUnderBinder l k⟩,
            ⟨.tm :: Γ, gFocusH (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩] :=
          pair_prod_extract (assign := assign)
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinderEnterAt, gUnderBinder, hkEq, instantiate,
              instantiateArgs, Rigid.includeTerm, Rigid.includeArgs])
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBinderEnterAt, gFocusH, gQCont1, gRet, hmEq, body, hgEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .binderEnter l body hs (by
          simp only [gFocusM, hM, ↓reduceIte, BinderStack.toBag, BinderFrame.toAtom]
          rw [hEqM', hMade, multiset_ofList_pair]; simp [Multiset.add_assoc])
    | focusHBindBinL Γ' bb _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinLAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨e, heEq⟩ : ∃ e : Term TSig Γ .tm, assign ⟨1, by simp⟩ = e := ⟨_, rfl⟩
        obtain ⟨body, hbodyEq⟩ : ∃ body : Term TSig (.tm :: Γ) .tm, assign ⟨2, by simp⟩ = body := ⟨_, rfl⟩
        have hs : s = gBindBin bb e body := (Rigid.include_injective _ (gBindBin bb e body) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinLAt, gBindBin, heEq, hbodyEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hgEq : assign ⟨3, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinLAt, instantiate, instantiateArgs] using hA3.1)
        have hkEq : assign ⟨4, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinLAt, instantiate, instantiateArgs] using hA4.1)
        have hB : rename (liftRen (fun _ v => Var.succ (t := TargetSrt.tm) v) [TargetSrt.tm])
            (Rigid.includeTerm Empty.elim body) =
            Rigid.includeTerm Empty.elim (rename (liftRen (fun _ v => Var.succ (t := TargetSrt.tm) v) [TargetSrt.tm]) body) :=
          (includeTerm_rename (F := ground TSig) (liftRen (fun _ v => Var.succ (t := TargetSrt.tm) v) [TargetSrt.tm]) body).symm
        have hMade : made = [⟨Γ, gFocusH m e g (gQCont1 (gAct1 (weaken k)
            (gBindBin bb (.var .zero) (rename (liftRen (fun _ v => Var.succ (t := TargetSrt.tm) v) [TargetSrt.tm]) body))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinLAt, gFocusH, gQCont1, gAct1, gBindBin, hmEq, heEq, hbodyEq, hgEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ContextualFamily.instantiate_rename, hB]) hProd
        exact .bindBinL bb e body hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusHBindBinREnter Γ' bb _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinREnterAt, instantiate, instantiateArgs] using hA1.1)
        let e : Term TSig Γ .tm := assign ⟨1, by simp⟩
        let body : Term TSig (.tm :: Γ) .tm := assign ⟨2, by simp⟩
        have hs : s = gBindBin bb e body := (Rigid.include_injective _ (gBindBin bb e body) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinREnterAt, gBindBin, e, body, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hgEq : assign ⟨3, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinREnterAt, instantiate, instantiateArgs] using hA3.1)
        have hkEq : assign ⟨4, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinREnterAt, instantiate, instantiateArgs] using hA4.1)
        have hMade : made = [⟨Γ, gUnderBindBin bb e k⟩,
            ⟨.tm :: Γ, gFocusH (weaken m) body (weaken g) (gQCont1 (gRet (.var .zero)))⟩] :=
          pair_prod_extract (assign := assign)
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinREnterAt, gUnderBindBin, e, hkEq, instantiate,
              instantiateArgs, Rigid.includeTerm, Rigid.includeArgs])
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHBindBinREnterAt, gFocusH, gQCont1, gRet, hmEq, body, hgEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .bindBinREnter bb e body hs (by
          simp only [gFocusM, hM, ↓reduceIte, BinderStack.toBag, BinderFrame.toAtom]
          rw [hEqM', hMade, multiset_ofList_pair]; simp [Multiset.add_assoc])
    | eqHFwd Γ' eq hMem hE =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : m = gMSame := (Rigid.include_injective _ gMSame m (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEqHDirAt, gMSame, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
        have hs : s = evalHOPat (patEnvOfAssign assign) eq.lhs :=
          (Rigid.include_injective _ _ _ ((instantiate_compileHOPat assign eq.lhs).symm.trans hA2.1)).symm
        have hGInst : instantiate (mkTAssign assign)
            (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont1)]) =
            Rigid.includeTerm (ground TSig).arity g := hA3.1
        have hKInst : instantiate (mkTAssign assign)
            (extraGen1 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1)) =
            Rigid.includeTerm (ground TSig).arity k := hA4.1
        have hRhs : instantiate (mkTAssign assign)
            (compileHOPat (extra := [(Γ, .hyp), (Γ, .cont1)]) eq.rhs) =
            Rigid.includeTerm (ground TSig).arity (evalHOPat (patEnvOfAssign assign) eq.rhs) :=
          instantiate_compileHOPat assign eq.rhs
        have hKCont : instantiate (mkTAssign assign)
            (fQCont0 (fAct1 (extraGen1 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1))
              (compileHOPat (extra := [(Γ, .hyp), (Γ, .cont1)]) eq.rhs))) =
            Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) eq.rhs))) := by
          simp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            hKInst, hRhs]
        have hPInst := instantiate_lowerPremise (δ := 0) (Θ := Γ) mask assign (fun _ v => v)
          g _ hGInst hKCont eq.premises
        have hMade : made = [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask
            (patEnvOfAssign assign) (fun _ v => v) g
            (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) eq.rhs))) eq.premises⟩] :=
          single_prod_extract (assign := assign) hPInst hProd
        have hEqMask : maskHyp mask .eqStep g = g := by unfold maskHyp; simp [hE]
        exact .eqFwd hmEq eq hMem (patEnvOfAssign assign) hs (by
          rw [hEqMask]; simpa [hMade] using hEqM')
    | eqHRev Γ' eq hMem hE =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : m = gMSame := (Rigid.include_injective _ gMSame m (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEqHDirAt, gMSame, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
        have hs : s = evalHOPat (patEnvOfAssign assign) eq.rhs :=
          (Rigid.include_injective _ _ _ ((instantiate_compileHOPat assign eq.rhs).symm.trans hA2.1)).symm
        have hGInst : instantiate (mkTAssign assign)
            (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont1)]) =
            Rigid.includeTerm (ground TSig).arity g := hA3.1
        have hKInst : instantiate (mkTAssign assign)
            (extraGen1 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1)) =
            Rigid.includeTerm (ground TSig).arity k := hA4.1
        have hLhs : instantiate (mkTAssign assign)
            (compileHOPat (extra := [(Γ, .hyp), (Γ, .cont1)]) eq.lhs) =
            Rigid.includeTerm (ground TSig).arity (evalHOPat (patEnvOfAssign assign) eq.lhs) :=
          instantiate_compileHOPat assign eq.lhs
        have hKCont : instantiate (mkTAssign assign)
            (fQCont0 (fAct1 (extraGen1 (arities := eq.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1))
              (compileHOPat (extra := [(Γ, .hyp), (Γ, .cont1)]) eq.lhs))) =
            Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) eq.lhs))) := by
          simp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            hKInst, hLhs]
        have hPInst := instantiate_lowerPremise (δ := 0) (Θ := Γ) mask assign (fun _ v => v)
          g _ hGInst hKCont eq.premises
        have hMade : made = [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask
            (patEnvOfAssign assign) (fun _ v => v) g
            (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) eq.lhs))) eq.premises⟩] :=
          single_prod_extract (assign := assign) hPInst hProd
        have hEqMask : maskHyp mask .eqStep g = g := by unfold maskHyp; simp [hE]
        exact .eqRev hmEq eq hMem (patEnvOfAssign assign) hs (by
          rw [hEqMask]; simpa [hMade] using hEqM')
    | rwH Γ' rw hMem hR =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : m = gMRawStep := (Rigid.include_injective _ gMRawStep m (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleRewriteHAt, gMRawStep, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
        have hs : s = evalHOPat (patEnvOfAssign assign) rw.lhs :=
          (Rigid.include_injective _ _ _ ((instantiate_compileHOPat assign rw.lhs).symm.trans hA2.1)).symm
        have hGInst : instantiate (mkTAssign assign)
            (extraGen0 (arities := rw.arities) (Γ := Γ) (Γ, .hyp) [(Γ, .cont1)]) =
            Rigid.includeTerm (ground TSig).arity g := hA3.1
        have hKInst : instantiate (mkTAssign assign)
            (extraGen1 (arities := rw.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1)) =
            Rigid.includeTerm (ground TSig).arity k := hA4.1
        have hRhs : instantiate (mkTAssign assign)
            (compileHOPat (extra := [(Γ, .hyp), (Γ, .cont1)]) rw.rhs) =
            Rigid.includeTerm (ground TSig).arity (evalHOPat (patEnvOfAssign assign) rw.rhs) :=
          instantiate_compileHOPat assign rw.rhs
        have hKCont : instantiate (mkTAssign assign)
            (fQCont0 (fAct1 (extraGen1 (arities := rw.arities) (Γ := Γ) (Γ, .hyp) (Γ, .cont1))
              (compileHOPat (extra := [(Γ, .hyp), (Γ, .cont1)]) rw.rhs))) =
            Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) rw.rhs))) := by
          simp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            hKInst, hRhs]
        have hPInst := instantiate_lowerPremise (δ := 0) (Θ := Γ) mask assign (fun _ v => v)
          g _ hGInst hKCont rw.premises
        have hMade : made = [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask
            (patEnvOfAssign assign) (fun _ v => v) g
            (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) rw.rhs))) rw.premises⟩] :=
          single_prod_extract (assign := assign) hPInst hProd
        have hEqMask : maskHyp mask .rewriteStep g = g := by unfold maskHyp; simp [hR]
        exact .rw hmEq rw hMem (patEnvOfAssign assign) hs (by
          rw [hEqMask]; simpa [hMade] using hEqM')
    | focusHStepMod Γ' hR =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2; have hA4 := Args.cons.inj hA3.2
        have hmEq : m = gMStep := (Rigid.include_injective _ gMStep m (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHStepModAt, gMStep, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHStepModAt, instantiate, instantiateArgs] using hA2.1)
        have hgEq : assign ⟨1, by simp⟩ = g := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHStepModAt, instantiate, instantiateArgs] using hA3.1)
        have hkEq : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHStepModAt, instantiate, instantiateArgs] using hA4.1)
        have hMade : made = [⟨Γ, gExchangeM mask s (maskHyp mask .eqStep g)
            (gQCont1 (gFocusM mask .rewriteStep gMRawStep (.var .zero) (weaken g)
              (gQCont1 (gExchangeM mask (.var .zero)
                (weaken (weaken (maskHyp mask .eqStep g))) (weaken (weaken k))))))⟩] := by
          refine single_prod_extract (assign := assign) ?_ hProd
          by_cases hE : mask .eqStep <;>
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusHStepModAt, fExchangeM, gExchangeM, gFocusM, maskHyp, fExchangeH, fExchange,
              fQCont1, fFocusH, fMRawStep, gExchangeH, gExchange, gQCont1, gFocusH, gMRawStep,
              hR, hE, hS, hgEq, hkEq, instantiate, instantiateArgs,
              Rigid.includeTerm, Rigid.includeArgs]
        exact .stepMod hmEq (by simpa [hMade] using hEqM')
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)
  · simp only [gFocusM, hM, ↓reduceIte] at hStep
    obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM'⟩ :=
      cstep_active_inv hBgD fs hStep ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    cases hr with
    | focusUnary Γ' u _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusUnaryAt, instantiate, instantiateArgs] using hA1.1)
        let a : Term TSig Γ .tm := assign ⟨1, by simp⟩
        have hs : s = gUnary u a := (Rigid.include_injective _ (gUnary u a) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusUnaryAt, gUnary, a, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hkEq : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusUnaryAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gFocus m a (gQCont1 (gAct1 (weaken k) (gUnary u (.var .zero))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusUnaryAt, gFocus, gQCont1, gAct1, gUnary, hmEq, a, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .unary u a hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusBinL Γ' b _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinLAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨a, haEq⟩ : ∃ a : Term TSig Γ .tm, assign ⟨1, by simp⟩ = a := ⟨_, rfl⟩
        obtain ⟨c, hcEq⟩ : ∃ c : Term TSig Γ .tm, assign ⟨2, by simp⟩ = c := ⟨_, rfl⟩
        have hs : s = gBinary b a c := (Rigid.include_injective _ (gBinary b a c) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinLAt, gBinary, haEq, hcEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hkEq : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinLAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gFocus m a (gQCont1 (gAct1 (weaken k) (gBinary b (.var .zero) (weaken c))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinLAt, gFocus, gQCont1, gAct1, gBinary, hmEq, haEq, hcEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .binL b a c hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusBinR Γ' b _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinRAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨a, haEq⟩ : ∃ a : Term TSig Γ .tm, assign ⟨1, by simp⟩ = a := ⟨_, rfl⟩
        obtain ⟨c, hcEq⟩ : ∃ c : Term TSig Γ .tm, assign ⟨2, by simp⟩ = c := ⟨_, rfl⟩
        have hs : s = gBinary b a c := (Rigid.include_injective _ (gBinary b a c) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinRAt, gBinary, haEq, hcEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hkEq : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinRAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gFocus m c (gQCont1 (gAct1 (weaken k) (gBinary b (weaken a) (.var .zero))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinRAt, gFocus, gQCont1, gAct1, gBinary, hmEq, haEq, hcEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .binR b a c hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusCConsHd Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusCConsHdAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨hd, hhdEq⟩ : ∃ hd : Term TSig Γ .tm, assign ⟨1, by simp⟩ = hd := ⟨_, rfl⟩
        obtain ⟨tl, htlEq⟩ : ∃ tl : Term TSig Γ .tm, assign ⟨2, by simp⟩ = tl := ⟨_, rfl⟩
        have hs : s = gCCons hd tl := (Rigid.include_injective _ (gCCons hd tl) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusCConsHdAt, gCCons, hhdEq, htlEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hkEq : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusCConsHdAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gFocus m hd (gQCont1 (gAct1 (weaken k) (gCCons (.var .zero) (weaken tl))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusCConsHdAt, gFocus, gQCont1, gAct1, gCCons, hmEq, hhdEq, htlEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .cConsHd hd tl hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusCConsTl Γ' _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusCConsTlAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨hd, hhdEq⟩ : ∃ hd : Term TSig Γ .tm, assign ⟨1, by simp⟩ = hd := ⟨_, rfl⟩
        obtain ⟨tl, htlEq⟩ : ∃ tl : Term TSig Γ .tm, assign ⟨2, by simp⟩ = tl := ⟨_, rfl⟩
        have hs : s = gCCons hd tl := (Rigid.include_injective _ (gCCons hd tl) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusCConsTlAt, gCCons, hhdEq, htlEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hkEq : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusCConsTlAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gFocus m tl (gQCont1 (gAct1 (weaken k) (gCCons (weaken hd) (.var .zero))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusCConsTlAt, gFocus, gQCont1, gAct1, gCCons, hmEq, hhdEq, htlEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .cConsTl hd tl hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusBinderEnter Γ' l _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderEnterAt, instantiate, instantiateArgs] using hA1.1)
        let body : Term TSig (.tm :: Γ) .tm := assign ⟨1, by simp⟩
        have hs : s = gBinder l body := (Rigid.include_injective _ (gBinder l body) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderEnterAt, gBinder, body, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hkEq : assign ⟨2, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderEnterAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gUnderBinder l k⟩,
            ⟨.tm :: Γ, gFocus (weaken m) body (gQCont1 (gRet (.var .zero)))⟩] :=
          pair_prod_extract (assign := assign)
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderEnterAt, gUnderBinder, hkEq, instantiate,
              instantiateArgs, Rigid.includeTerm, Rigid.includeArgs])
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBinderEnterAt, gFocus, gQCont1, gRet, hmEq, body,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .binderEnter l body hs (by
          simp only [gFocusM, hM, ↓reduceIte, BinderStack.toBag, BinderFrame.toAtom]
          rw [hEqM', hMade, multiset_ofList_pair]; simp [Multiset.add_assoc])
    | focusBindBinL Γ' bb _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinLAt, instantiate, instantiateArgs] using hA1.1)
        obtain ⟨e, heEq⟩ : ∃ e : Term TSig Γ .tm, assign ⟨1, by simp⟩ = e := ⟨_, rfl⟩
        obtain ⟨body, hbodyEq⟩ : ∃ body : Term TSig (.tm :: Γ) .tm, assign ⟨2, by simp⟩ = body := ⟨_, rfl⟩
        have hs : s = gBindBin bb e body := (Rigid.include_injective _ (gBindBin bb e body) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinLAt, gBindBin, heEq, hbodyEq, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hkEq : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinLAt, instantiate, instantiateArgs] using hA3.1)
        have hB : rename (liftRen (fun _ v => Var.succ (t := TargetSrt.tm) v) [TargetSrt.tm])
            (Rigid.includeTerm Empty.elim body) =
            Rigid.includeTerm Empty.elim (rename (liftRen (fun _ v => Var.succ (t := TargetSrt.tm) v) [TargetSrt.tm]) body) :=
          (includeTerm_rename (F := ground TSig) (liftRen (fun _ v => Var.succ (t := TargetSrt.tm) v) [TargetSrt.tm]) body).symm
        have hMade : made = [⟨Γ, gFocus m e (gQCont1 (gAct1 (weaken k)
            (gBindBin bb (.var .zero) (rename (liftRen (fun _ v => Var.succ (t := TargetSrt.tm) v) [TargetSrt.tm]) body))))⟩] :=
          single_prod_extract (assign := assign) (by
            simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinLAt, gFocus, gQCont1, gAct1, gBindBin, hmEq, heEq, hbodyEq, hkEq,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
              ContextualFamily.instantiate_rename, hB]) hProd
        exact .bindBinL bb e body hs (by simp only [gFocusM, hM, ↓reduceIte]; simpa [hMade] using hEqM')
    | focusBindBinREnter Γ' bb _ =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : assign ⟨0, by simp⟩ = m := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinREnterAt, instantiate, instantiateArgs] using hA1.1)
        let e : Term TSig Γ .tm := assign ⟨1, by simp⟩
        let body : Term TSig (.tm :: Γ) .tm := assign ⟨2, by simp⟩
        have hs : s = gBindBin bb e body := (Rigid.include_injective _ (gBindBin bb e body) s (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinREnterAt, gBindBin, e, body, instantiate, instantiateArgs,
            Rigid.includeTerm, Rigid.includeArgs] using hA2.1)).symm
        have hkEq : assign ⟨3, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinREnterAt, instantiate, instantiateArgs] using hA3.1)
        have hMade : made = [⟨Γ, gUnderBindBin bb e k⟩,
            ⟨.tm :: Γ, gFocus (weaken m) body (gQCont1 (gRet (.var .zero)))⟩] :=
          pair_prod_extract (assign := assign)
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinREnterAt, gUnderBindBin, e, hkEq, instantiate,
              instantiateArgs, Rigid.includeTerm, Rigid.includeArgs])
            (by simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusBindBinREnterAt, gFocus, gQCont1, gRet, hmEq, body,
              instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]) hProd
        exact .bindBinREnter bb e body hs (by
          simp only [gFocusM, hM, ↓reduceIte, BinderStack.toBag, BinderFrame.toAtom]
          rw [hEqM', hMade, multiset_ofList_pair]; simp [Multiset.add_assoc])
    | eqFwd Γ' eq hMem hE =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : m = gMSame := (Rigid.include_injective _ gMSame m (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEqDirAt, gMSame, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
        have hs : s = evalHOPat (patEnvOfAssign assign) eq.lhs :=
          (Rigid.include_injective _ _ _ ((instantiate_compileHOPat assign eq.lhs).symm.trans hA2.1)).symm
        have hKInst : instantiate (mkTAssign assign)
            (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .cont1) []) =
            Rigid.includeTerm (ground TSig).arity k := hA3.1
        have hRhs : instantiate (mkTAssign assign)
            (compileHOPat (extra := [(Γ, .cont1)]) eq.rhs) =
            Rigid.includeTerm (ground TSig).arity (evalHOPat (patEnvOfAssign assign) eq.rhs) :=
          instantiate_compileHOPat assign eq.rhs
        have hKCont : instantiate (mkTAssign assign)
            (fQCont0 (fAct1 (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .cont1) [])
              (compileHOPat (extra := [(Γ, .cont1)]) eq.rhs))) =
            Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) eq.rhs))) := by
          simp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            hKInst, hRhs]
        have hPInst := instantiate_lowerPremise (δ := 0) (Θ := Γ) (gP := fHNil) mask assign (fun _ v => v)
          gHNil _ rfl hKCont eq.premises
        have hMade : made = [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask
            (patEnvOfAssign assign) (fun _ v => v) gHNil
            (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) eq.rhs))) eq.premises⟩] :=
          single_prod_extract (assign := assign) hPInst hProd
        have hEqMask : maskHyp mask .eqStep g = gHNil := by unfold maskHyp; simp [hE]
        exact .eqFwd hmEq eq hMem (patEnvOfAssign assign) hs (by
          rw [hEqMask]; simpa [hMade] using hEqM')
    | eqRev Γ' eq hMem hE =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : m = gMSame := (Rigid.include_injective _ gMSame m (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleEqDirAt, gMSame, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
        have hs : s = evalHOPat (patEnvOfAssign assign) eq.rhs :=
          (Rigid.include_injective _ _ _ ((instantiate_compileHOPat assign eq.rhs).symm.trans hA2.1)).symm
        have hKInst : instantiate (mkTAssign assign)
            (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .cont1) []) =
            Rigid.includeTerm (ground TSig).arity k := hA3.1
        have hLhs : instantiate (mkTAssign assign)
            (compileHOPat (extra := [(Γ, .cont1)]) eq.lhs) =
            Rigid.includeTerm (ground TSig).arity (evalHOPat (patEnvOfAssign assign) eq.lhs) :=
          instantiate_compileHOPat assign eq.lhs
        have hKCont : instantiate (mkTAssign assign)
            (fQCont0 (fAct1 (extraGen0 (arities := eq.arities) (Γ := Γ) (Γ, .cont1) [])
              (compileHOPat (extra := [(Γ, .cont1)]) eq.lhs))) =
            Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) eq.lhs))) := by
          simp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            hKInst, hLhs]
        have hPInst := instantiate_lowerPremise (δ := 0) (Θ := Γ) (gP := fHNil) mask assign (fun _ v => v)
          gHNil _ rfl hKCont eq.premises
        have hMade : made = [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask
            (patEnvOfAssign assign) (fun _ v => v) gHNil
            (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) eq.lhs))) eq.premises⟩] :=
          single_prod_extract (assign := assign) hPInst hProd
        have hEqMask : maskHyp mask .eqStep g = gHNil := by unfold maskHyp; simp [hE]
        exact .eqRev hmEq eq hMem (patEnvOfAssign assign) hs (by
          rw [hEqMask]; simpa [hMade] using hEqM')
    | rwCF Γ' rw hMem hR =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : m = gMRawStep := (Rigid.include_injective _ gMRawStep m (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleRewriteAt, gMRawStep, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
        have hs : s = evalHOPat (patEnvOfAssign assign) rw.lhs :=
          (Rigid.include_injective _ _ _ ((instantiate_compileHOPat assign rw.lhs).symm.trans hA2.1)).symm
        have hKInst : instantiate (mkTAssign assign)
            (extraGen0 (arities := rw.arities) (Γ := Γ) (Γ, .cont1) []) =
            Rigid.includeTerm (ground TSig).arity k := hA3.1
        have hRhs : instantiate (mkTAssign assign)
            (compileHOPat (extra := [(Γ, .cont1)]) rw.rhs) =
            Rigid.includeTerm (ground TSig).arity (evalHOPat (patEnvOfAssign assign) rw.rhs) :=
          instantiate_compileHOPat assign rw.rhs
        have hKCont : instantiate (mkTAssign assign)
            (fQCont0 (fAct1 (extraGen0 (arities := rw.arities) (Γ := Γ) (Γ, .cont1) [])
              (compileHOPat (extra := [(Γ, .cont1)]) rw.rhs))) =
            Rigid.includeTerm (ground TSig).arity (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) rw.rhs))) := by
          simp only [gQCont0, gAct1, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
            hKInst, hRhs]
        have hPInst := instantiate_lowerPremise (δ := 0) (Θ := Γ) (gP := fHNil) mask assign (fun _ v => v)
          gHNil _ rfl hKCont rw.premises
        have hMade : made = [⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask
            (patEnvOfAssign assign) (fun _ v => v) gHNil
            (gQCont0 (gAct1 k (evalHOPat (patEnvOfAssign assign) rw.rhs))) rw.premises⟩] :=
          single_prod_extract (assign := assign) hPInst hProd
        have hEqMask : maskHyp mask .rewriteStep g = gHNil := by unfold maskHyp; simp [hR]
        exact .rw hmEq rw hMem (patEnvOfAssign assign) hs (by
          rw [hEqMask]; simpa [hMade] using hEqM')
    | focusStepMod Γ' hR =>
        let assign := fun v => unincludeTerm (hG v)
        rw [show hG = mkTAssign assign from eq_mkTAssign_uninclude hG] at hTake hProd
        have h1 := (List.cons.inj hTake).1; have hΓ : Γ' = Γ := obs_ctx_eq h1; subst Γ'; have hT := (observe_eq_scopedLabel_mk h1).2
        have hA1 := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
        have hA2 := Args.cons.inj hA1.2; have hA3 := Args.cons.inj hA2.2
        have hmEq : m = gMStep := (Rigid.include_injective _ gMStep m (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusStepModAt, gMStep, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hA1.1)).symm
        have hS : assign ⟨0, by simp⟩ = s := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusStepModAt, instantiate, instantiateArgs] using hA2.1)
        have hkEq : assign ⟨1, by simp⟩ = k := Rigid.include_injective _ _ _ (by
          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusStepModAt, instantiate, instantiateArgs] using hA3.1)
        have hgNil : g = gHNil := hGnil hM
        subst hgNil
        have hMade : made = [⟨Γ, gExchangeM mask s (maskHyp mask .eqStep gHNil)
            (gQCont1 (gFocusM mask .rewriteStep gMRawStep (.var .zero) (weaken gHNil)
              (gQCont1 (gExchangeM mask (.var .zero)
                (weaken (weaken (maskHyp mask .eqStep gHNil))) (weaken (weaken k))))))⟩] := by
          refine single_prod_extract (assign := assign) ?_ hProd
          have hWkNil2 : weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm)
              (Term.op (S := TSig) (Γ := Γ) TargetOp.hNil Args.nil)) =
              Term.op TargetOp.hNil Args.nil := rfl
          by_cases hE : mask .eqStep
          · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusStepModAt, fExchangeM, gExchangeM, gFocusM, maskHyp, fExchangeH,
              fHNil, fQCont1, fFocus, fMRawStep, gExchangeH, gHNil, gQCont1, gFocus, gMRawStep,
              hWkNil2, hR, hE, hS, hkEq, instantiate, instantiateArgs,
              Rigid.includeTerm, Rigid.includeArgs]
          · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one, ruleFocusStepModAt, fExchangeM, gExchangeM, gFocusM, fExchange,
              fQCont1, fFocus, fMRawStep, gExchange, gQCont1, gFocus, gMRawStep,
              hR, hE, hS, hkEq, instantiate, instantiateArgs,
              Rigid.includeTerm, Rigid.includeArgs]
        exact .stepMod hmEq (by simpa [hMade] using hEqM')
    | _ =>
        have h1 := (List.cons.inj hTake).1
        exact absurd (observe_op_head_eq h1).2 (by intro h; cases h)

/-! #### Master Step-Indexed CPS Soundness Theorem (`cps_sound_stepN`) -/

/-- The 3 valid focus modes mapped to their source `Derives` goal. -/
private def FocusSem (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    {Γ : Ctx TSig} (node : DepNode Judg) (m : Term TSig Γ .mode)
    (g : Term TSig Γ .hyp) (s t : Term TSig Γ .tm) : Prop :=
  (node = .eqStep ∧ m = gMSame ∧ Derives T mask Lower (.oneEq g s t)) ∨
  (node = .rewriteStep ∧ m = gMRawStep ∧ Derives T mask Lower (.oneRaw g s t)) ∨
  (node = .rewriteStep ∧ m = gMStep ∧ Derives T mask Lower (.stepMod g s t))

private theorem focusSem_congUnary {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {node : DepNode Judg} {m : Term TSig Γ .mode}
    {g : Term TSig Γ .hyp} (u : Sg.Unary) {a a' : Term TSig Γ .tm}
    (h : FocusSem T mask Lower node m g a a') :
    FocusSem T mask Lower node m g (gUnary u a) (gUnary u a') := by
  rcases h with ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩
  · exact .inl ⟨rfl, rfl, .eqCongUnary u hd⟩
  · exact .inr (.inl ⟨rfl, rfl, .rwCongUnary u hd⟩)
  · exact .inr (.inr ⟨rfl, rfl, stepModEq_congUnary u hd⟩)

private theorem focusSem_congBinL {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {node : DepNode Judg} {m : Term TSig Γ .mode}
    {g : Term TSig Γ .hyp} (b : Sg.Binary) {a a' c : Term TSig Γ .tm}
    (h : FocusSem T mask Lower node m g a a') :
    FocusSem T mask Lower node m g (gBinary b a c) (gBinary b a' c) := by
  rcases h with ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩
  · exact .inl ⟨rfl, rfl, .eqCongBinL b hd⟩
  · exact .inr (.inl ⟨rfl, rfl, .rwCongBinL b hd⟩)
  · exact .inr (.inr ⟨rfl, rfl, stepModEq_congBinL b hd⟩)

private theorem focusSem_congBinR {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {node : DepNode Judg} {m : Term TSig Γ .mode}
    {g : Term TSig Γ .hyp} (b : Sg.Binary) {a c c' : Term TSig Γ .tm}
    (h : FocusSem T mask Lower node m g c c') :
    FocusSem T mask Lower node m g (gBinary b a c) (gBinary b a c') := by
  rcases h with ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩
  · exact .inl ⟨rfl, rfl, .eqCongBinR b hd⟩
  · exact .inr (.inl ⟨rfl, rfl, .rwCongBinR b hd⟩)
  · exact .inr (.inr ⟨rfl, rfl, stepModEq_congBinR b hd⟩)

private theorem focusSem_congCConsHd {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {node : DepNode Judg} {m : Term TSig Γ .mode}
    {g : Term TSig Γ .hyp} {hd hd' tl : Term TSig Γ .tm}
    (h : FocusSem T mask Lower node m g hd hd') :
    FocusSem T mask Lower node m g (gCCons hd tl) (gCCons hd' tl) := by
  rcases h with ⟨rfl, rfl, hd0⟩ | ⟨rfl, rfl, hd0⟩ | ⟨rfl, rfl, hd0⟩
  · exact .inl ⟨rfl, rfl, .eqCongCConsHd hd0⟩
  · exact .inr (.inl ⟨rfl, rfl, .rwCongCConsHd hd0⟩)
  · exact .inr (.inr ⟨rfl, rfl, stepModEq_congCConsHd hd0⟩)

private theorem focusSem_congCConsTl {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {node : DepNode Judg} {m : Term TSig Γ .mode}
    {g : Term TSig Γ .hyp} {hd tl tl' : Term TSig Γ .tm}
    (h : FocusSem T mask Lower node m g tl tl') :
    FocusSem T mask Lower node m g (gCCons hd tl) (gCCons hd tl') := by
  rcases h with ⟨rfl, rfl, hd0⟩ | ⟨rfl, rfl, hd0⟩ | ⟨rfl, rfl, hd0⟩
  · exact .inl ⟨rfl, rfl, .eqCongCConsTl hd0⟩
  · exact .inr (.inl ⟨rfl, rfl, .rwCongCConsTl hd0⟩)
  · exact .inr (.inr ⟨rfl, rfl, stepModEq_congCConsTl hd0⟩)

private theorem focusSem_congBinder {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {node : DepNode Judg} {m : Term TSig Γ .mode}
    {g : Term TSig Γ .hyp} (l : Sg.Binder) {body body' : Term TSig (.tm :: Γ) .tm}
    (hNodeMode : (node = .eqStep ∧ m = gMSame) ∨
      (node = .rewriteStep ∧ m = gMRawStep) ∨ (node = .rewriteStep ∧ m = gMStep))
    (h : FocusSem T mask Lower node (weaken m) (weaken g) body body') :
    FocusSem T mask Lower node m g (gBinder l body) (gBinder l body') := by
  rcases hNodeMode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h with ⟨_, _, hd⟩ | ⟨hC, _, _⟩ | ⟨hC, _, _⟩
    · exact .inl ⟨rfl, rfl, .eqCongBinder l hd⟩
    · cases hC
    · cases hC
  · rcases h with ⟨hC, _, _⟩ | ⟨_, _, hd⟩ | ⟨_, hM, _⟩
    · cases hC
    · exact .inr (.inl ⟨rfl, rfl, .rwCongBinder l hd⟩)
    · cases hM
  · rcases h with ⟨hC, _, _⟩ | ⟨_, hM, _⟩ | ⟨_, _, hd⟩
    · cases hC
    · cases hM
    · exact .inr (.inr ⟨rfl, rfl, stepModEq_congBinder l hd⟩)

private theorem focusSem_congBindBinL {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {node : DepNode Judg} {m : Term TSig Γ .mode}
    {g : Term TSig Γ .hyp} (bb : Sg.BindBin) {e e' : Term TSig Γ .tm}
    {body : Term TSig (.tm :: Γ) .tm}
    (h : FocusSem T mask Lower node m g e e') :
    FocusSem T mask Lower node m g (gBindBin bb e body) (gBindBin bb e' body) := by
  rcases h with ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩
  · exact .inl ⟨rfl, rfl, .eqCongBindBinL bb hd⟩
  · exact .inr (.inl ⟨rfl, rfl, .rwCongBindBinL bb hd⟩)
  · exact .inr (.inr ⟨rfl, rfl, stepModEq_congBindBinL bb hd⟩)

private theorem focusSem_congBindBinR {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx TSig} {node : DepNode Judg} {m : Term TSig Γ .mode}
    {g : Term TSig Γ .hyp} (bb : Sg.BindBin) {e : Term TSig Γ .tm}
    {body body' : Term TSig (.tm :: Γ) .tm}
    (hNodeMode : (node = .eqStep ∧ m = gMSame) ∨
      (node = .rewriteStep ∧ m = gMRawStep) ∨ (node = .rewriteStep ∧ m = gMStep))
    (h : FocusSem T mask Lower node (weaken m) (weaken g) body body') :
    FocusSem T mask Lower node m g (gBindBin bb e body) (gBindBin bb e body') := by
  rcases hNodeMode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h with ⟨_, _, hd⟩ | ⟨hC, _, _⟩ | ⟨hC, _, _⟩
    · exact .inl ⟨rfl, rfl, .eqCongBindBinR bb hd⟩
    · cases hC
    · cases hC
  · rcases h with ⟨hC, _, _⟩ | ⟨_, _, hd⟩ | ⟨_, hM, _⟩
    · cases hC
    · exact .inr (.inl ⟨rfl, rfl, .rwCongBindBinR bb hd⟩)
    · cases hM
  · rcases h with ⟨hC, _, _⟩ | ⟨_, hM, _⟩ | ⟨_, _, hd⟩
    · cases hC
    · cases hM
    · exact .inr (.inr ⟨rfl, rfl, stepModEq_congBindBinR bb hd⟩)

/-- Every `absent` atom currently present in multiset `M` checks a query in `Q`. -/
def AbsentAt (mask : DepNode Judg → Prop) (Q : LowerQuery Sg Judg → Prop)
    (M : Multiset (ScopedAtom TSig .atom)) : Prop :=
  (∀ {Δ} (j : Judg) (a : Term TSig Δ .tm) (k : Term TSig Δ .cont0),
    ¬ mask (.judg j) → ⟨Δ, gAbsent j a k⟩ ∈ M → Q ⟨Δ, j, gHNil, a⟩) ∧
  (∀ {Δ} (j : Judg) (a : Term TSig Δ .tm) (g : Term TSig Δ .hyp) (k : Term TSig Δ .cont0),
    mask (.judg j) → ⟨Δ, gAbsentH j a g k⟩ ∈ M → Q ⟨Δ, j, g, a⟩)

/-- Every `absent` atom reachable in `CRun T mask` from `(bgList + startAtom)` checks a
lower query inside the scoped footprint `Q` (on-demand finite query coverage!). -/
def CheckedAbsentAlong (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (bgList : List (ScopedAtom TSig .atom)) {Γ : Ctx TSig}
    (startAtom : Term TSig Γ .atom) (Q : LowerQuery Sg Judg → Prop) : Prop :=
  ∀ M, CRun T mask (Multiset.ofList bgList + {⟨Γ, startAtom⟩}) M → AbsentAt mask Q M

theorem checkedAbsentAlong_univ (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (bgList : List (ScopedAtom TSig .atom)) {Γ : Ctx TSig} (startAtom : Term TSig Γ .atom) :
    CheckedAbsentAlong T mask bgList startAtom (fun _ => True) :=
  fun _ _ => ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

/-- `n`-step trace along which every visited state satisfies invariant `P`. -/
inductive StepNAll {α : Type} (R : α → α → Prop) (P : α → Prop) : ℕ → α → α → Prop where
  | zero {x : α} : P x → StepNAll R P 0 x x
  | succ {n : ℕ} {x y z : α} : P x → R x y → StepNAll R P n y z → StepNAll R P (n + 1) x z

private theorem crun_to_stepNAll {α : Type} {R : α → α → Prop} {P : α → Prop} {x y : α}
    (hRun : Relation.ReflTransGen R x y) (hP : ∀ z, Relation.ReflTransGen R x z → P z) :
    ∃ n, StepNAll R P n x y := by
  obtain ⟨n, hn⟩ := reflTransGen_to_stepN hRun
  clear hRun
  refine ⟨n, ?_⟩
  induction hn with
  | zero => exact .zero (hP _ .refl)
  | succ h1 _ ih => exact .succ (hP _ .refl) h1 (ih (fun z hz => hP z (.head h1 hz)))

private theorem stepNAll_cases {α : Type} {R : α → α → Prop} {P : α → Prop} {n : ℕ} {x y : α}
    (h : StepNAll R P n x y) :
    (n = 0 ∧ P x ∧ x = y) ∨ ∃ n' z, n = n' + 1 ∧ P x ∧ R x z ∧ StepNAll R P n' z y := by
  cases h with
  | zero hPx => exact .inl ⟨rfl, hPx, rfl⟩
  | succ hPx h1 h2 => exact .inr ⟨_, _, rfl, hPx, h1, h2⟩

private theorem stepN_act0_inv {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {P : Multiset (ScopedAtom TSig .atom) → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} {fs : BinderStack Sg Judg Γ₀ Γ}
    {term : Term TSig Γ₀ .atom} (hTerm : IsTerminalAtom ⟨Γ₀, term⟩)
    {body : Term TSig Γ .atom} {n : ℕ}
    (hRun : StepNAll (CStep T mask) P n (Bg + fs.toBag + {⟨Γ, gAct0 (gQCont0 body)⟩}) (Bg + {⟨Γ₀, term⟩})) :
    ∃ m < n, StepNAll (CStep T mask) P m (Bg + fs.toBag + {⟨Γ, body⟩}) (Bg + {⟨Γ₀, term⟩}) := by
  rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, _, h1, hRest⟩
  · exact absurd hEq (bag_active_ne_target hBgD (act := gAct0 (gQCont0 body))
      ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩ hTerm)
  · rw [inv_act0 hBgD fs body h1] at hRest
    exact ⟨n', Nat.lt_succ_self n', hRest⟩

private theorem stepN_act1_inv {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {P : Multiset (ScopedAtom TSig .atom) → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} {fs : BinderStack Sg Judg Γ₀ Γ}
    {term : Term TSig Γ₀ .atom} (hTerm : IsTerminalAtom ⟨Γ₀, term⟩)
    {body : Term TSig (.tm :: Γ) .atom} {v : Term TSig Γ .tm} {n : ℕ}
    (hRun : StepNAll (CStep T mask) P n (Bg + fs.toBag + {⟨Γ, gAct1 (gQCont1 body) v⟩}) (Bg + {⟨Γ₀, term⟩})) :
    ∃ m < n, StepNAll (CStep T mask) P m (Bg + fs.toBag + {⟨Γ, instCont1 body v⟩}) (Bg + {⟨Γ₀, term⟩}) := by
  rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, _, h1, hRest⟩
  · exact absurd hEq (bag_active_ne_target hBgD (act := gAct1 (gQCont1 body) v)
      ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩ hTerm)
  · rw [inv_act1 hBgD fs body v h1] at hRest
    exact ⟨n', Nat.lt_succ_self n', hRest⟩

private theorem stepN_eq_inv {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {P : Multiset (ScopedAtom TSig .atom) → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ₀ Γ : Ctx TSig} {fs : BinderStack Sg Judg Γ₀ Γ}
    {term : Term TSig Γ₀ .atom} (hTerm : IsTerminalAtom ⟨Γ₀, term⟩)
    {s t : Term TSig Γ .tm} {k : Term TSig Γ .cont0} {n : ℕ}
    (hRun : StepNAll (CStep T mask) P n (Bg + fs.toBag + {⟨Γ, gEq s t k⟩}) (Bg + {⟨Γ₀, term⟩})) :
    s = t ∧ ∃ m < n, StepNAll (CStep T mask) P m (Bg + fs.toBag + {⟨Γ, gAct0 k⟩}) (Bg + {⟨Γ₀, term⟩}) := by
  rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, _, h1, hRest⟩
  · exact absurd hEq (bag_active_ne_target hBgD (act := gEq s t k)
      ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩ hTerm)
  · obtain ⟨hST, hM'⟩ := inv_eq hBgD fs s t k h1
    rw [hM'] at hRest
    exact ⟨hST, n', Nat.lt_succ_self n', hRest⟩

/-- Core non-premise soundness obligations at step count `n` under scoped lower query footprint `Q`. -/
private def SoundCore (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    (Q : LowerQuery Sg Judg → Prop) (Bg : Multiset (ScopedAtom TSig .atom))
    {Γ₀ : Ctx TSig} (term : Term TSig Γ₀ .atom) (n : ℕ) : Prop :=
  -- 1. Focus (`gMSame`, `gMRawStep`, `gMStep`)
  (∀ {Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ) (node : DepNode Judg) (m : Term TSig Γ .mode)
    (s : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1),
    ((node = .eqStep ∧ m = gMSame) ∨ (node = .rewriteStep ∧ m = gMRawStep) ∨ (node = .rewriteStep ∧ m = gMStep)) →
    (¬ mask node → g = gHNil) →
    StepNAll (CStep T mask) (AbsentAt mask Q) n (Bg + fs.toBag + {⟨Γ, gFocusM mask node m s g k⟩}) (Bg + {⟨Γ₀, term⟩}) →
    ∃ t, FocusSem T mask Lower node m g s t ∧
      ∃ m' < n, StepNAll (CStep T mask) (AbsentAt mask Q) m' (Bg + fs.toBag + {⟨Γ, gAct1 k t⟩}) (Bg + {⟨Γ₀, term⟩})) ∧
  -- 2. Exchange
  (∀ {Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (s : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont1),
    (¬ mask .eqStep → g = gHNil) →
    StepNAll (CStep T mask) (AbsentAt mask Q) n (Bg + fs.toBag + {⟨Γ, gExchangeM mask s g k⟩}) (Bg + {⟨Γ₀, term⟩}) →
    ∃ t, Derives T mask Lower (.eqEquiv g s t) ∧
      ∃ m' < n, StepNAll (CStep T mask) (AbsentAt mask Q) m' (Bg + fs.toBag + {⟨Γ, gAct1 k t⟩}) (Bg + {⟨Γ₀, term⟩})) ∧
  -- 3. Reach (`~>*`)
  (∀ {Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (s t : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont0),
    (¬ mask .rewriteStep → g = gHNil) →
    StepNAll (CStep T mask) (AbsentAt mask Q) n (Bg + fs.toBag + {⟨Γ, gReachM mask s t g k⟩}) (Bg + {⟨Γ₀, term⟩}) →
    Derives T mask Lower (.pathMod g s t) ∧
      ∃ m' < n, StepNAll (CStep T mask) (AbsentAt mask Q) m' (Bg + fs.toBag + {⟨Γ, gAct0 k⟩}) (Bg + {⟨Γ₀, term⟩})) ∧
  -- 4. HypLookup
  (∀ {Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont0),
    StepNAll (CStep T mask) (AbsentAt mask Q) n (Bg + fs.toBag + {⟨Γ, gHypLookup j a g k⟩}) (Bg + {⟨Γ₀, term⟩}) →
    HypMem j a g ∧
      ∃ m' < n, StepNAll (CStep T mask) (AbsentAt mask Q) m' (Bg + fs.toBag + {⟨Γ, gAct0 k⟩}) (Bg + {⟨Γ₀, term⟩})) ∧
  -- 5. Judgment
  (∀ {Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont0),
    (¬ mask (.judg j) → g = gHNil) →
    StepNAll (CStep T mask) (AbsentAt mask Q) n (Bg + fs.toBag + {⟨Γ, gJudgM mask j a g k⟩}) (Bg + {⟨Γ₀, term⟩}) →
    Derives T mask Lower (.judg g j a) ∧
      ∃ m' < n, StepNAll (CStep T mask) (AbsentAt mask Q) m' (Bg + fs.toBag + {⟨Γ, gAct0 k⟩}) (Bg + {⟨Γ₀, term⟩})) ∧
  -- 6. Absent
  (∀ {Γ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (j : Judg) (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (k : Term TSig Γ .cont0),
    (¬ mask (.judg j) → g = gHNil) →
    StepNAll (CStep T mask) (AbsentAt mask Q) n (Bg + fs.toBag + {⟨Γ, gAbsentM mask j a g k⟩}) (Bg + {⟨Γ₀, term⟩}) →
    ¬ Lower j (maskHyp mask (.judg j) g) a ∧
      ∃ m' < n, StepNAll (CStep T mask) (AbsentAt mask Q) m' (Bg + fs.toBag + {⟨Γ, gAct0 k⟩}) (Bg + {⟨Γ₀, term⟩})) ∧
  -- 7. Pointwise `each`
  (∀ {arities : List ℕ} {Γ Θ : Ctx TSig} {δ : ℕ} (fs : BinderStack Sg Judg Γ₀ Γ)
    (env : PatEnv Sg Judg arities Γ) (vals : Fin δ → Term TSig Γ .tm)
    (ρ : Ren TSig (List.replicate δ TargetSrt.tm ++ Γ) Θ) (σ : Sub TSig Θ Γ)
    (gP : Term TSig Θ .hyp) (g : Term TSig Γ .hyp)
    (coll : Term TSig Γ .tm) (body : HOPremise Sg Judg arities (δ + 1))
    (k : Term TSig Γ .cont0),
    SubMatchesVals ρ σ vals → OSLF.Binding.bind σ gP = g →
    let ρ' : Ren TSig (List.replicate (δ + 1) TargetSrt.tm ++ Γ) (.tm :: .cont0 :: Θ) :=
      fun s v => insertCont0Ren s (liftRen1 ρ s v)
    let B := OSLF.Binding.bind (liftSub σ [.tm, .cont0])
      (evalLowerPremise mask env ρ' (weaken2TmCont0 gP) (.var (.succ .zero)) body)
    StepNAll (CStep T mask) (AbsentAt mask Q) n (Bg + fs.toBag + {⟨Γ, gEach coll (gQPred B) k⟩}) (Bg + {⟨Γ₀, term⟩}) →
    Derives T mask Lower (.each env vals g coll body) ∧
      ∃ m' < n, StepNAll (CStep T mask) (AbsentAt mask Q) m' (Bg + fs.toBag + {⟨Γ, gAct0 k⟩}) (Bg + {⟨Γ₀, term⟩}))

/-- Unified premise soundness obligation up to step count `n` under scoped lower query footprint `Q`. -/
private def SoundPremise (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Lower : LowerRel Sg Judg)
    (Q : LowerQuery Sg Judg → Prop) (Bg : Multiset (ScopedAtom TSig .atom))
    {Γ₀ : Ctx TSig} (term : Term TSig Γ₀ .atom) (n : ℕ) : Prop :=
  ∀ {arities : List ℕ} {δ : ℕ} (p : HOPremise Sg Judg arities δ)
    {m : ℕ} (_ : m ≤ n) {Γ Θ : Ctx TSig} (fs : BinderStack Sg Judg Γ₀ Γ)
    (env : PatEnv Sg Judg arities Γ) (vals : Fin δ → Term TSig Γ .tm)
    (ρ : Ren TSig (List.replicate δ TargetSrt.tm ++ Γ) Θ) (σ : Sub TSig Θ Γ)
    (gP : Term TSig Θ .hyp) (kP : Term TSig Θ .cont0) (g : Term TSig Γ .hyp),
    SubMatchesVals ρ σ vals → OSLF.Binding.bind σ gP = g →
    StepNAll (CStep T mask) (AbsentAt mask Q) m
      (Bg + fs.toBag + {⟨Γ, OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP p)⟩})
      (Bg + {⟨Γ₀, term⟩}) →
    Derives T mask Lower (.premise env vals g p) ∧
      ∃ m' ≤ m, StepNAll (CStep T mask) (AbsentAt mask Q) m'
        (Bg + fs.toBag + {⟨Γ, gAct0 (OSLF.Binding.bind σ kP)⟩}) (Bg + {⟨Γ₀, term⟩})

/-- **Master Step-Indexed CPS Soundness Theorem (`cps_sound_stepN`)**:
for EVERY step count `n`, every compiled HO Reflective Transform execution whose visited
`absent` queries lie in `Q` and reaches terminal state `Bg + {⟨Γ₀, term⟩}` under ANY
`ScopedLowerBackground mask Lower Q Bg` is backed by an exact source `Derives T mask Lower`
derivation (ZERO global finiteness restriction on `Lower`!)! -/
private theorem cps_sound_stepN {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Q : LowerQuery Sg Judg → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)}
    (hBg : ScopedLowerBackground mask Lower Q Bg)
    {Γ₀ : Ctx TSig} {term : Term TSig Γ₀ .atom} (hTerm : IsTerminalAtom ⟨Γ₀, term⟩) :
    ∀ n : ℕ, SoundCore T mask Lower Q Bg term n ∧ SoundPremise T mask Lower Q Bg term n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hCore : SoundCore T mask Lower Q Bg term n := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      -- 1. Focus
      · intro Γ fs node m s g k hNM hGnil hRun
        rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, _, h1, hRest⟩
        · have hAct : IsActiveAtom ⟨Γ, gFocusM mask node m s g k⟩ := by
            classical unfold gFocusM; split_ifs <;>
              exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
          exact absurd hEq (bag_active_ne_target hBg.1 hAct hTerm)
        · have hOut := inv_focusM hBg.1 fs hNM s g k hGnil h1
          cases hOut with
            | unary u a hs hM' =>
                subst hs; rw [hM'] at hRest
                obtain ⟨a', hSem, m1, hm1, hAct1⟩ :=
                  (ih n' (Nat.lt_succ_self n')).1.1 fs node m a g _ hNM hGnil hRest
                obtain ⟨m2, hm2, hFin⟩ := stepN_act1_inv hBg.1 hTerm hAct1
                have hInst : instCont1 (gAct1 (weaken k) (gUnary u (.var .zero))) a' =
                    gAct1 k (gUnary u a') := by
                  change gAct1 (OSLF.Binding.inst (weaken k) a') (gUnary u a') = _
                  rw [inst_weaken_tm]
                rw [hInst] at hFin
                exact ⟨gUnary u a', focusSem_congUnary u hSem, m2, by omega, hFin⟩
            | binL b a c hs hM' =>
                subst hs; rw [hM'] at hRest
                obtain ⟨a', hSem, m1, hm1, hAct1⟩ :=
                  (ih n' (Nat.lt_succ_self n')).1.1 fs node m a g _ hNM hGnil hRest
                obtain ⟨m2, hm2, hFin⟩ := stepN_act1_inv hBg.1 hTerm hAct1
                have hInst : instCont1 (gAct1 (weaken k) (gBinary b (.var .zero) (weaken c))) a' =
                    gAct1 k (gBinary b a' c) := by
                  change gAct1 (OSLF.Binding.inst (weaken k) a') (gBinary b a' (OSLF.Binding.inst (weaken c) a')) = _
                  rw [inst_weaken_tm, inst_weaken_tm]
                rw [hInst] at hFin
                exact ⟨gBinary b a' c, focusSem_congBinL b hSem, m2, by omega, hFin⟩
            | binR b a c hs hM' =>
                subst hs; rw [hM'] at hRest
                obtain ⟨c', hSem, m1, hm1, hAct1⟩ :=
                  (ih n' (Nat.lt_succ_self n')).1.1 fs node m c g _ hNM hGnil hRest
                obtain ⟨m2, hm2, hFin⟩ := stepN_act1_inv hBg.1 hTerm hAct1
                have hInst : instCont1 (gAct1 (weaken k) (gBinary b (weaken a) (.var .zero))) c' =
                    gAct1 k (gBinary b a c') := by
                  change gAct1 (OSLF.Binding.inst (weaken k) c') (gBinary b (OSLF.Binding.inst (weaken a) c') c') = _
                  rw [inst_weaken_tm, inst_weaken_tm]
                rw [hInst] at hFin
                exact ⟨gBinary b a c', focusSem_congBinR b hSem, m2, by omega, hFin⟩
            | cConsHd hd tl hs hM' =>
                subst hs; rw [hM'] at hRest
                obtain ⟨hd', hSem, m1, hm1, hAct1⟩ :=
                  (ih n' (Nat.lt_succ_self n')).1.1 fs node m hd g _ hNM hGnil hRest
                obtain ⟨m2, hm2, hFin⟩ := stepN_act1_inv hBg.1 hTerm hAct1
                have hInst : instCont1 (gAct1 (weaken k) (gCCons (.var .zero) (weaken tl))) hd' =
                    gAct1 k (gCCons hd' tl) := by
                  change gAct1 (OSLF.Binding.inst (weaken k) hd') (gCCons hd' (OSLF.Binding.inst (weaken tl) hd')) = _
                  rw [inst_weaken_tm, inst_weaken_tm]
                rw [hInst] at hFin
                exact ⟨gCCons hd' tl, focusSem_congCConsHd hSem, m2, by omega, hFin⟩
            | cConsTl hd tl hs hM' =>
                subst hs; rw [hM'] at hRest
                obtain ⟨tl', hSem, m1, hm1, hAct1⟩ :=
                  (ih n' (Nat.lt_succ_self n')).1.1 fs node m tl g _ hNM hGnil hRest
                obtain ⟨m2, hm2, hFin⟩ := stepN_act1_inv hBg.1 hTerm hAct1
                have hInst : instCont1 (gAct1 (weaken k) (gCCons (weaken hd) (.var .zero))) tl' =
                    gAct1 k (gCCons hd tl') := by
                  change gAct1 (OSLF.Binding.inst (weaken k) tl') (gCCons (OSLF.Binding.inst (weaken hd) tl') tl') = _
                  rw [inst_weaken_tm, inst_weaken_tm]
                rw [hInst] at hFin
                exact ⟨gCCons hd tl', focusSem_congCConsTl hSem, m2, by omega, hFin⟩
            | binderEnter l body hs hM' =>
                subst hs; rw [hM'] at hRest
                have hNMw : (node = .eqStep ∧ weaken (t := TargetSrt.tm) m = gMSame) ∨
                    (node = .rewriteStep ∧ weaken (t := TargetSrt.tm) m = gMRawStep) ∨
                    (node = .rewriteStep ∧ weaken (t := TargetSrt.tm) m = gMStep) := by
                  rcases hNM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact .inl ⟨rfl, rfl⟩
                  · exact .inr (.inl ⟨rfl, rfl⟩)
                  · exact .inr (.inr ⟨rfl, rfl⟩)
                have hGw : ¬ mask node → weaken (t := TargetSrt.tm) g = gHNil := fun hn => by
                  rw [hGnil hn]; rfl
                obtain ⟨body', hSem, m1, hm1, hAct1⟩ :=
                  (ih n' (Nat.lt_succ_self n')).1.1 (fs.push (.binder l k)) node (weaken m) body (weaken g) _ hNMw hGw hRest
                obtain ⟨m2, hm2, hRetRun⟩ := stepN_act1_inv hBg.1 hTerm hAct1
                have hInst : instCont1 (gRet (.var .zero)) body' = gRet body' := rfl
                rw [hInst] at hRetRun
                rcases stepNAll_cases hRetRun with ⟨_, _, hEq⟩ | ⟨m3, _, rfl, _, hExit, hFin⟩
                · exact absurd hEq (bag_ret_ne_target hBg.1 hTerm)
                · rw [cstep_ret_inv hBg.1 fs (.binder l k) body' hExit] at hFin
                  exact ⟨gBinder l body', focusSem_congBinder l hNM hSem, m3, by omega, hFin⟩
            | bindBinL bb e body hs hM' =>
                subst hs; rw [hM'] at hRest
                obtain ⟨e', hSem, m1, hm1, hAct1⟩ :=
                  (ih n' (Nat.lt_succ_self n')).1.1 fs node m e g _ hNM hGnil hRest
                obtain ⟨m2, hm2, hFin⟩ := stepN_act1_inv hBg.1 hTerm hAct1
                have hInst : instCont1 (gAct1 (weaken k) (gBindBin bb (.var .zero)
                    (rename (liftRen (fun _ v => Var.succ v) [TargetSrt.tm]) body))) e' =
                    gAct1 k (gBindBin bb e' body) := by
                  change gAct1 (OSLF.Binding.inst (weaken k) e')
                    (gBindBin bb e' (OSLF.Binding.bind (liftSub (extend e') [TargetSrt.tm])
                      (rename (liftRen (fun _ v => Var.succ v) [TargetSrt.tm]) body))) = _
                  rw [inst_weaken_tm, inst_liftRen_weaken]
                rw [hInst] at hFin
                exact ⟨gBindBin bb e' body, focusSem_congBindBinL bb hSem, m2, by omega, hFin⟩
            | bindBinREnter bb e body hs hM' =>
                subst hs; rw [hM'] at hRest
                have hNMw : (node = .eqStep ∧ weaken (t := TargetSrt.tm) m = gMSame) ∨
                    (node = .rewriteStep ∧ weaken (t := TargetSrt.tm) m = gMRawStep) ∨
                    (node = .rewriteStep ∧ weaken (t := TargetSrt.tm) m = gMStep) := by
                  rcases hNM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact .inl ⟨rfl, rfl⟩
                  · exact .inr (.inl ⟨rfl, rfl⟩)
                  · exact .inr (.inr ⟨rfl, rfl⟩)
                have hGw : ¬ mask node → weaken (t := TargetSrt.tm) g = gHNil := fun hn => by
                  rw [hGnil hn]; rfl
                obtain ⟨body', hSem, m1, hm1, hAct1⟩ :=
                  (ih n' (Nat.lt_succ_self n')).1.1 (fs.push (.bindBin bb e k)) node (weaken m) body (weaken g) _ hNMw hGw hRest
                obtain ⟨m2, hm2, hRetRun⟩ := stepN_act1_inv hBg.1 hTerm hAct1
                have hInst : instCont1 (gRet (.var .zero)) body' = gRet body' := rfl
                rw [hInst] at hRetRun
                rcases stepNAll_cases hRetRun with ⟨_, _, hEq⟩ | ⟨m3, _, rfl, _, hExit, hFin⟩
                · exact absurd hEq (bag_ret_ne_target hBg.1 hTerm)
                · rw [cstep_ret_inv hBg.1 fs (.bindBin bb e k) body' hExit] at hFin
                  exact ⟨gBindBin bb e body', focusSem_congBindBinR bb hNM hSem, m3, by omega, hFin⟩
            | eqFwd hmEq eq hMem env hs hM' =>
                subst hmEq; subst hs; rw [hM'] at hRest
                have hNodeEq : node = .eqStep := by
                  rcases hNM with ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨_, hC⟩
                  · rfl
                  · cases hC
                  · cases hC
                subst hNodeEq
                have hRest' : StepNAll (CStep T mask) (AbsentAt mask Q) n'
                    (Bg + fs.toBag + {⟨Γ, OSLF.Binding.bind (fun _ v => .var v)
                      (evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v)
                        (maskHyp mask .eqStep g) (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) eq.premises)⟩})
                    (Bg + {⟨Γ₀, term⟩}) := by rwa [OSLF.Binding.bind_id]
                obtain ⟨hPrem, m1, hm1, hAct0⟩ :=
                  (ih n' (Nat.lt_succ_self n')).2 eq.premises (le_refl n') fs env Fin.elim0
                    (fun _ v => v) (fun _ v => .var v) (maskHyp mask .eqStep g)
                    (gQCont0 (gAct1 k (evalHOPat env eq.rhs))) (maskHyp mask .eqStep g)
                    subMatchesVals_id (OSLF.Binding.bind_id _) hRest'
                rw [OSLF.Binding.bind_id] at hAct0
                obtain ⟨m2, hm2, hFin⟩ := stepN_act0_inv hBg.1 hTerm hAct0
                exact ⟨evalHOPat env eq.rhs, .inl ⟨rfl, rfl, .eqFwd eq hMem env hPrem⟩, m2, by omega, hFin⟩
            | eqRev hmEq eq hMem env hs hM' =>
                subst hmEq; subst hs; rw [hM'] at hRest
                have hNodeEq : node = .eqStep := by
                  rcases hNM with ⟨rfl, _⟩ | ⟨_, hC⟩ | ⟨_, hC⟩
                  · rfl
                  · cases hC
                  · cases hC
                subst hNodeEq
                have hRest' : StepNAll (CStep T mask) (AbsentAt mask Q) n'
                    (Bg + fs.toBag + {⟨Γ, OSLF.Binding.bind (fun _ v => .var v)
                      (evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v)
                        (maskHyp mask .eqStep g) (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) eq.premises)⟩})
                    (Bg + {⟨Γ₀, term⟩}) := by rwa [OSLF.Binding.bind_id]
                obtain ⟨hPrem, m1, hm1, hAct0⟩ :=
                  (ih n' (Nat.lt_succ_self n')).2 eq.premises (le_refl n') fs env Fin.elim0
                    (fun _ v => v) (fun _ v => .var v) (maskHyp mask .eqStep g)
                    (gQCont0 (gAct1 k (evalHOPat env eq.lhs))) (maskHyp mask .eqStep g)
                    subMatchesVals_id (OSLF.Binding.bind_id _) hRest'
                rw [OSLF.Binding.bind_id] at hAct0
                obtain ⟨m2, hm2, hFin⟩ := stepN_act0_inv hBg.1 hTerm hAct0
                exact ⟨evalHOPat env eq.lhs, .inl ⟨rfl, rfl, .eqRev eq hMem env hPrem⟩, m2, by omega, hFin⟩
            | rw hmEq rw hMem env hs hM' =>
                subst hmEq; subst hs; rw [hM'] at hRest
                have hNodeR : node = .rewriteStep := by
                  rcases hNM with ⟨_, hC⟩ | ⟨rfl, _⟩ | ⟨_, hC⟩
                  · cases hC
                  · rfl
                  · cases hC
                subst hNodeR
                have hRest' : StepNAll (CStep T mask) (AbsentAt mask Q) n'
                    (Bg + fs.toBag + {⟨Γ, OSLF.Binding.bind (fun _ v => .var v)
                      (evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v)
                        (maskHyp mask .rewriteStep g) (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) rw.premises)⟩})
                    (Bg + {⟨Γ₀, term⟩}) := by rwa [OSLF.Binding.bind_id]
                obtain ⟨hPrem, m1, hm1, hAct0⟩ :=
                  (ih n' (Nat.lt_succ_self n')).2 rw.premises (le_refl n') fs env Fin.elim0
                    (fun _ v => v) (fun _ v => .var v) (maskHyp mask .rewriteStep g)
                    (gQCont0 (gAct1 k (evalHOPat env rw.rhs))) (maskHyp mask .rewriteStep g)
                    subMatchesVals_id (OSLF.Binding.bind_id _) hRest'
                rw [OSLF.Binding.bind_id] at hAct0
                obtain ⟨m2, hm2, hFin⟩ := stepN_act0_inv hBg.1 hTerm hAct0
                exact ⟨evalHOPat env rw.rhs, .inr (.inl ⟨rfl, rfl, .rwRule rw hMem env hPrem⟩), m2, by omega, hFin⟩
            | stepMod hmEq hM' =>
                subst hmEq; rw [hM'] at hRest
                have hNodeR : node = .rewriteStep := by
                  rcases hNM with ⟨_, hC⟩ | ⟨_, hC⟩ | ⟨rfl, _⟩
                  · cases hC
                  · cases hC
                  · rfl
                subst hNodeR
                have hMaskENil : ¬ mask .eqStep → maskHyp mask .eqStep g = gHNil := fun hn => by
                  classical unfold maskHyp; simp [hn]
                obtain ⟨s1, hEq1, m1, hm1, hAct1⟩ :=
                  (ih n' (Nat.lt_succ_self n')).1.2.1 fs s (maskHyp mask .eqStep g) _ hMaskENil hRest
                obtain ⟨m2, hm2, hRun2⟩ := stepN_act1_inv hBg.1 hTerm hAct1
                have hInst1 : instCont1
                    (gFocusM mask .rewriteStep gMRawStep (.var .zero) (weaken g)
                      (gQCont1 (gExchangeM mask (.var .zero)
                        (weaken (weaken (maskHyp mask .eqStep g))) (weaken (weaken k))))) s1 =
                    gFocusM mask .rewriteStep gMRawStep s1 g
                      (gQCont1 (gExchangeM mask (.var .zero) (weaken (maskHyp mask .eqStep g)) (weaken k))) := by
                  unfold instCont1 OSLF.Binding.inst
                  rw [bind_gFocusM]
                  let sub1 : Sub TSig (.tm :: .tm :: Γ) (.tm :: Γ) := liftSub (extend s1) [TargetSrt.tm]
                  have hWk2 : ∀ {srt : TargetSrt} (x : Term TSig Γ srt),
                      OSLF.Binding.bind sub1 (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) x)) =
                        weaken (t := TargetSrt.tm) x := by
                    intro srt x; unfold weaken
                    rw [OSLF.Binding.bind_rename, OSLF.Binding.bind_rename]
                    exact OSLF.Binding.bind_var_eq_rename (fun _ v => Var.succ v) x
                  have hSubEx : OSLF.Binding.bind sub1
                      (gExchangeM mask (.var .zero)
                        (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) (maskHyp mask .eqStep g)))
                        (weaken (t := TargetSrt.tm) (weaken (t := TargetSrt.tm) k))) =
                      gExchangeM mask (.var .zero) (weaken (maskHyp mask .eqStep g)) (weaken k) := by
                    rw [bind_gExchangeM, hWk2, hWk2]; rfl
                  change gFocusM mask .rewriteStep gMRawStep s1 (OSLF.Binding.inst (weaken g) s1)
                    (gQCont1 (OSLF.Binding.bind sub1 _)) = _
                  rw [inst_weaken_tm, hSubEx]
                rw [hInst1] at hRun2
                obtain ⟨s2, hSem2, m3, hm3, hAct2⟩ :=
                  (ih m2 (by omega)).1.1 fs .rewriteStep gMRawStep s1 g _ (.inr (.inl ⟨rfl, rfl⟩)) hGnil hRun2
                have hRaw : Derives T mask Lower (.oneRaw g s1 s2) := by
                  rcases hSem2 with ⟨hC, _, _⟩ | ⟨_, _, hd⟩ | ⟨_, hC, _⟩
                  · cases hC
                  · exact hd
                  · cases hC
                obtain ⟨m4, hm4, hRun3⟩ := stepN_act1_inv hBg.1 hTerm hAct2
                have hInst2 : instCont1 (gExchangeM mask (.var .zero) (weaken (maskHyp mask .eqStep g)) (weaken k)) s2 =
                    gExchangeM mask s2 (maskHyp mask .eqStep g) k := by
                  unfold instCont1 OSLF.Binding.inst
                  rw [bind_gExchangeM]
                  change gExchangeM mask s2 (OSLF.Binding.inst (weaken (maskHyp mask .eqStep g)) s2)
                    (OSLF.Binding.inst (weaken k) s2) = _
                  rw [inst_weaken_tm, inst_weaken_tm]
                rw [hInst2] at hRun3
                obtain ⟨t, hEq2, m5, hm5, hFin⟩ :=
                  (ih m4 (by omega)).1.2.1 fs s2 (maskHyp mask .eqStep g) k hMaskENil hRun3
                exact ⟨t, .inr (.inr ⟨rfl, rfl, .stepModMk hEq1 hRaw hEq2⟩), m5, by omega, hFin⟩
      -- 2. Exchange
      · intro Γ fs s g k hGnil hRun
        rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, _, h1, hRest⟩
        · have hAct : IsActiveAtom ⟨Γ, gExchangeM mask s g k⟩ := by
            classical unfold gExchangeM; split_ifs <;>
              exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
          exact absurd hEq (bag_active_ne_target hBg.1 hAct hTerm)
        · rcases inv_exchangeM hBg.1 fs s g k hGnil h1 with hStay | hStep'
          · rw [hStay] at hRest
            exact ⟨s, .eqRefl s, n', Nat.lt_succ_self n', hRest⟩
          · rw [hStep'] at hRest
            obtain ⟨y, hSem, m1, hm1, hAct1⟩ :=
              (ih n' (Nat.lt_succ_self n')).1.1 fs .eqStep gMSame s g _ (.inl ⟨rfl, rfl⟩) hGnil hRest
            have hOne : Derives T mask Lower (.oneEq g s y) := by
              rcases hSem with ⟨_, _, hd⟩ | ⟨hC, _, _⟩ | ⟨hC, _, _⟩
              · exact hd
              · cases hC
              · cases hC
            obtain ⟨m2, hm2, hRun2⟩ := stepN_act1_inv hBg.1 hTerm hAct1
            have hInst : instCont1 (gExchangeM mask (.var .zero) (weaken g) (weaken k)) y =
                gExchangeM mask y g k := by
              unfold instCont1 OSLF.Binding.inst
              rw [bind_gExchangeM]
              change gExchangeM mask y (OSLF.Binding.inst (weaken g) y) (OSLF.Binding.inst (weaken k) y) = _
              rw [inst_weaken_tm, inst_weaken_tm]
            rw [hInst] at hRun2
            obtain ⟨t, hEqRest, m3, hm3, hFin⟩ :=
              (ih m2 (by omega)).1.2.1 fs y g k hGnil hRun2
            exact ⟨t, .eqStep hOne hEqRest, m3, by omega, hFin⟩
      -- 3. Reach
      · intro Γ fs s t g k hGnil hRun
        rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, _, h1, hRest⟩
        · have hAct : IsActiveAtom ⟨Γ, gReachM mask s t g k⟩ := by
            classical unfold gReachM; split_ifs <;>
              exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
          exact absurd hEq (bag_active_ne_target hBg.1 hAct hTerm)
        · rcases inv_reachM hBg.1 fs s t g k hGnil h1 with ⟨rfl, hStay⟩ | hStep'
          · rw [hStay] at hRest
            exact ⟨.pathRefl s, n', Nat.lt_succ_self n', hRest⟩
          · rw [hStep'] at hRest
            obtain ⟨y, hSem, m1, hm1, hAct1⟩ :=
              (ih n' (Nat.lt_succ_self n')).1.1 fs .rewriteStep gMStep s g _ (.inr (.inr ⟨rfl, rfl⟩)) hGnil hRest
            have hStepMod : Derives T mask Lower (.stepMod g s y) := by
              rcases hSem with ⟨hC, _, _⟩ | ⟨_, hC, _⟩ | ⟨_, _, hd⟩
              · cases hC
              · cases hC
              · exact hd
            obtain ⟨m2, hm2, hRun2⟩ := stepN_act1_inv hBg.1 hTerm hAct1
            have hInst : instCont1 (gReachM mask (.var .zero) (weaken t) (weaken g) (weaken k)) y =
                gReachM mask y t g k := by
              unfold instCont1 OSLF.Binding.inst
              rw [bind_gReachM]
              change gReachM mask y (OSLF.Binding.inst (weaken t) y)
                (OSLF.Binding.inst (weaken g) y) (OSLF.Binding.inst (weaken k) y) = _
              rw [inst_weaken_tm, inst_weaken_tm, inst_weaken_tm]
            rw [hInst] at hRun2
            obtain ⟨hPathRest, m3, hm3, hFin⟩ :=
              (ih m2 (by omega)).1.2.2.1 fs y t g k hGnil hRun2
            exact ⟨.pathStep hStepMod hPathRest, m3, by omega, hFin⟩
      -- 4. HypLookup
      · intro Γ fs j a g k hRun
        rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, _, h1, hRest⟩
        · exact absurd hEq (bag_active_ne_target hBg.1 (act := gHypLookup j a g k)
            ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩ hTerm)
        · rcases inv_hypLookup hBg.1 fs j a g k h1 with ⟨g', rfl, hHit⟩ | ⟨j', b, g', rfl, hSkip⟩
          · rw [hHit] at hRest
            exact ⟨.here, n', Nat.lt_succ_self n', hRest⟩
          · rw [hSkip] at hRest
            obtain ⟨hMem, m1, hm1, hFin⟩ := (ih n' (Nat.lt_succ_self n')).1.2.2.2.1 fs j a g' k hRest
            exact ⟨.there hMem, m1, by omega, hFin⟩
      -- 5. Judgment
      · intro Γ fs j a g k hGnil hRun
        rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, _, h1, hRest⟩
        · have hAct : IsActiveAtom ⟨Γ, gJudgM mask j a g k⟩ := by
            classical unfold gJudgM; split_ifs <;>
              exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
          exact absurd hEq (bag_active_ne_target hBg.1 hAct hTerm)
        · rcases inv_judgM hBg.1 fs j a g k hGnil h1 with ⟨hj, hHyp⟩ | ⟨inf, hMem, hHead, env, hArg, hInf⟩
          · rw [hHyp] at hRest
            obtain ⟨hHm, m1, hm1, hFin⟩ := (ih n' (Nat.lt_succ_self n')).1.2.2.2.1 fs j a g k hRest
            have hEqMask : maskHyp mask (.judg j) g = g := by classical unfold maskHyp; simp [hj]
            exact ⟨.jHyp (hEqMask.symm ▸ hHm), m1, by omega, hFin⟩
          · subst hHead; subst hArg; rw [hInf] at hRest
            have hRest' : StepNAll (CStep T mask) (AbsentAt mask Q) n'
                (Bg + fs.toBag + {⟨Γ, OSLF.Binding.bind (fun _ v => .var v)
                  (evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v)
                    (maskHyp mask (.judg inf.head) g) k inf.premises)⟩})
                (Bg + {⟨Γ₀, term⟩}) := by rwa [OSLF.Binding.bind_id]
            obtain ⟨hPrem, m1, hm1, hFin⟩ :=
              (ih n' (Nat.lt_succ_self n')).2 inf.premises (le_refl n') fs env Fin.elim0
                (fun _ v => v) (fun _ v => .var v) (maskHyp mask (.judg inf.head) g) k
                (maskHyp mask (.judg inf.head) g) subMatchesVals_id (OSLF.Binding.bind_id _) hRest'
            rw [OSLF.Binding.bind_id] at hFin
            exact ⟨.jInf inf hMem env hPrem, m1, by omega, hFin⟩
      -- 6. Absent
      · intro Γ fs j a g k hGnil hRun
        rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, hPx, h1, hRest⟩
        · have hAct : IsActiveAtom ⟨Γ, gAbsentM mask j a g k⟩ := by
            classical unfold gAbsentM; split_ifs <;>
              exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
          exact absurd hEq (bag_active_ne_target hBg.1 hAct hTerm)
        · have hQ : Q ⟨Γ, j, maskHyp mask (.judg j) g, a⟩ := by
            classical
            by_cases hj : mask (.judg j)
            · have hEqM : maskHyp mask (.judg j) g = g := by unfold maskHyp; simp [hj]
              rw [hEqM]
              exact hPx.2 j a g k hj (by simp [gAbsentM, hj])
            · have hEqM : maskHyp mask (.judg j) g = gHNil := by unfold maskHyp; simp [hj]
              rw [hEqM]
              exact hPx.1 j a k hj (by simp [gAbsentM, hj])
          obtain ⟨hNotLow, hM'⟩ := inv_absentM hBg fs j a g k hGnil hQ h1
          rw [hM'] at hRest
          exact ⟨hNotLow, n', Nat.lt_succ_self n', hRest⟩
      -- 7. Pointwise `each`
      · intro arities Γ Θ δ fs env vals ρ σ gP g coll body k hM hg ρ' B hRun
        rcases stepNAll_cases hRun with ⟨_, _, hEq⟩ | ⟨n', _, rfl, _, h1, hRest⟩
        · exact absurd hEq (bag_active_ne_target hBg.1 (act := gEach coll (gQPred B) k)
            ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩ hTerm)
        · rcases inv_each hBg.1 fs coll B k h1 with ⟨rfl, hNil⟩ | ⟨hd, tl, rfl, hCons⟩
          · rw [hNil] at hRest
            exact ⟨.eNil, n', Nat.lt_succ_self n', hRest⟩
          · rw [hCons] at hRest
            let kNext := gQCont0 (gEach tl (gQPred B) k)
            have hInst : instPred B hd kNext =
                OSLF.Binding.bind (extendSub2 σ hd kNext)
                  (evalLowerPremise mask env ρ' (weaken2TmCont0 gP) (.var (.succ .zero)) body) :=
              instPred_bind σ _ hd kNext
            rw [hInst] at hRest
            obtain ⟨hHd, m1, hm1, hAct0⟩ :=
              (ih n' (Nat.lt_succ_self n')).2 body (le_refl n') fs env (consVal hd vals)
                ρ' (extendSub2 σ hd kNext) (weaken2TmCont0 gP) (.var (.succ .zero)) g
                (subMatchesVals_each hM hd kNext) (by rw [bind_sub_weaken2, hg]) hRest
            change StepNAll (CStep T mask) (AbsentAt mask Q) m1 (Bg + fs.toBag + {⟨Γ, gAct0 kNext⟩}) (Bg + {⟨Γ₀, term⟩}) at hAct0
            obtain ⟨m2, hm2, hTlRun⟩ := stepN_act0_inv hBg.1 hTerm hAct0
            obtain ⟨hTl, m3, hm3, hFin⟩ :=
              (ih m2 (by omega)).1.2.2.2.2.2.2 fs env vals ρ σ gP g tl body k hM hg hTlRun
            exact ⟨.eCons hHd hTl, m3, by omega, hFin⟩
    -- Now prove `SoundPremise n` by structural induction on `p`, using `hCore` at `m = n` and `ih` at `m < n`!
    have hCoreLE : ∀ m ≤ n, SoundCore T mask Lower Q Bg term m := fun m hm => by
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact (ih m hlt).1
      · exact hCore
    have hPrem : SoundPremise T mask Lower Q Bg term n := by
      intro arities δ p
      induction p with
      | ok =>
          intro m _ Γ Θ fs env vals ρ σ gP kP g _ _ hRun
          exact ⟨.pOk, m, le_refl m, hRun⟩
      | eq s t rest ihR =>
          intro m hm Γ Θ fs env vals ρ σ gP kP g hM hg hRun
          have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.eq s t rest)) =
              gEq (evalPatAt env vals s) (evalPatAt env vals t)
                (gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))) := by
            dsimp only [evalLowerPremise]
            change gEq (OSLF.Binding.bind σ (rename ρ (evalHOPat env s)))
              (OSLF.Binding.bind σ (rename ρ (evalHOPat env t)))
              (gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))) = _
            rw [bind_rename_evalHOPat hM, bind_rename_evalHOPat hM]
          rw [hStart] at hRun
          obtain ⟨hEq, m1, hm1, hAct0⟩ := stepN_eq_inv hBg.1 hTerm hRun
          obtain ⟨m2, hm2, hRestRun⟩ := stepN_act0_inv hBg.1 hTerm hAct0
          obtain ⟨hRest, m3, hm3, hFin⟩ := ihR (by omega) fs env vals ρ σ gP kP g hM hg hRestRun
          exact ⟨.pEq hEq hRest, m3, by omega, hFin⟩
      | equiv s t rest ihR =>
          intro m hm Γ Θ fs env vals ρ σ gP kP g hM hg hRun
          let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
          let kEx := gQCont1 (gEq (.var .zero) (weaken (evalPatAt env vals t)) (weaken kNext))
          have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.equiv s t rest)) =
              gExchangeM mask (evalPatAt env vals s) (maskHyp mask .eqStep g) kEx := by
            classical
            dsimp only [evalLowerPremise]
            rw [bind_gExchangeM, bind_rename_evalHOPat hM, hg]
            have hSubT : OSLF.Binding.bind (S := TSig) (liftSub (S := TSig) σ [TargetSrt.tm])
                (weaken (S := TSig) (t := TargetSrt.tm) (rename ρ (evalHOPat env t))) =
                weaken (S := TSig) (t := TargetSrt.tm) (evalPatAt env vals t) := by
              unfold weaken
              rw [OSLF.Binding.bind_rename]
              change OSLF.Binding.bind (fun s v => rename (fun _ w => Var.succ w) (σ s v))
                (rename ρ (evalHOPat env t)) = _
              rw [← OSLF.Binding.rename_bind, bind_rename_evalHOPat hM]
            have hSubR : OSLF.Binding.bind (S := TSig) (liftSub (S := TSig) σ [TargetSrt.tm])
                (weaken (S := TSig) (t := TargetSrt.tm) (evalLowerPremise mask env ρ gP kP rest)) =
                weaken (S := TSig) (t := TargetSrt.tm) (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest)) := by
              unfold weaken
              rw [OSLF.Binding.bind_rename]
              change OSLF.Binding.bind (fun s v => rename (fun _ w => Var.succ w) (σ s v))
                (evalLowerPremise mask env ρ gP kP rest) = _
              rw [← OSLF.Binding.rename_bind]
            have hExMask : ∀ x, gExchangeM mask x g kEx = gExchangeM mask x (maskHyp mask .eqStep g) kEx := by
              intro x; unfold gExchangeM maskHyp; split_ifs <;> rfl
            rw [← hExMask]
            congr 1
            change gQCont1 (gEq (.var .zero)
              (OSLF.Binding.bind (S := TSig) (liftSub (S := TSig) σ [TargetSrt.tm])
                (weaken (S := TSig) (t := TargetSrt.tm) (rename ρ (evalHOPat env t))))
              (gQCont0 (OSLF.Binding.bind (S := TSig) (liftSub (S := TSig) σ [TargetSrt.tm])
                (weaken (S := TSig) (t := TargetSrt.tm) (evalLowerPremise mask env ρ gP kP rest))))) = _
            rw [hSubT, hSubR]; rfl
          rw [hStart] at hRun
          have hMaskNil : ¬ mask .eqStep → maskHyp mask .eqStep g = gHNil := fun hn => by
            classical unfold maskHyp; simp [hn]
          obtain ⟨s', hEqv, m1, hm1, hAct1⟩ :=
            (hCoreLE m hm).2.1 fs (evalPatAt env vals s) (maskHyp mask .eqStep g) kEx hMaskNil hRun
          obtain ⟨m2, hm2, hEqRun⟩ := stepN_act1_inv hBg.1 hTerm hAct1
          have hInst : instCont1 (gEq (.var .zero) (weaken (evalPatAt env vals t)) (weaken kNext)) s' =
              gEq s' (evalPatAt env vals t) kNext := by
            change gEq s' (OSLF.Binding.inst (weaken (evalPatAt env vals t)) s')
              (OSLF.Binding.inst (weaken kNext) s') = _
            rw [inst_weaken_tm, inst_weaken_tm]
          rw [hInst] at hEqRun
          obtain ⟨hEqST, m3, hm3, hAct0⟩ := stepN_eq_inv hBg.1 hTerm hEqRun
          subst hEqST
          obtain ⟨m4, hm4, hRestRun⟩ := stepN_act0_inv hBg.1 hTerm hAct0
          obtain ⟨hRest, m5, hm5, hFin⟩ := ihR (by omega) fs env vals ρ σ gP kP g hM hg hRestRun
          exact ⟨.pEquiv hEqv hRest, m5, by omega, hFin⟩
      | step s t rest ihR =>
          intro m hm Γ Θ fs env vals ρ σ gP kP g hM hg hRun
          let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
          let kSt := gQCont1 (gEq (.var .zero) (weaken (evalPatAt env vals t)) (weaken kNext))
          have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.step s t rest)) =
              gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) (maskHyp mask .rewriteStep g) kSt := by
            classical
            dsimp only [evalLowerPremise]
            rw [bind_gFocusM, bind_rename_evalHOPat hM, hg]
            have hSubT : OSLF.Binding.bind (S := TSig) (liftSub (S := TSig) σ [TargetSrt.tm])
                (weaken (S := TSig) (t := TargetSrt.tm) (rename ρ (evalHOPat env t))) =
                weaken (S := TSig) (t := TargetSrt.tm) (evalPatAt env vals t) := by
              unfold weaken
              rw [OSLF.Binding.bind_rename]
              change OSLF.Binding.bind (fun s v => rename (fun _ w => Var.succ w) (σ s v))
                (rename ρ (evalHOPat env t)) = _
              rw [← OSLF.Binding.rename_bind, bind_rename_evalHOPat hM]
            have hSubR : OSLF.Binding.bind (S := TSig) (liftSub (S := TSig) σ [TargetSrt.tm])
                (weaken (S := TSig) (t := TargetSrt.tm) (evalLowerPremise mask env ρ gP kP rest)) =
                weaken (S := TSig) (t := TargetSrt.tm) (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest)) := by
              unfold weaken
              rw [OSLF.Binding.bind_rename]
              change OSLF.Binding.bind (fun s v => rename (fun _ w => Var.succ w) (σ s v))
                (evalLowerPremise mask env ρ gP kP rest) = _
              rw [← OSLF.Binding.rename_bind]
            have hFMask : ∀ x, gFocusM mask .rewriteStep gMStep x g kSt =
                gFocusM mask .rewriteStep gMStep x (maskHyp mask .rewriteStep g) kSt := by
              intro x; unfold gFocusM maskHyp; split_ifs <;> rfl
            rw [← hFMask]
            change gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) g
              (gQCont1 (gEq (.var .zero)
                (OSLF.Binding.bind (S := TSig) (liftSub (S := TSig) σ [TargetSrt.tm])
                  (weaken (S := TSig) (t := TargetSrt.tm) (rename ρ (evalHOPat env t))))
                (gQCont0 (OSLF.Binding.bind (S := TSig) (liftSub (S := TSig) σ [TargetSrt.tm])
                  (weaken (S := TSig) (t := TargetSrt.tm) (evalLowerPremise mask env ρ gP kP rest)))))) = _
            rw [hSubT, hSubR]; rfl
          rw [hStart] at hRun
          have hMaskNil : ¬ mask .rewriteStep → maskHyp mask .rewriteStep g = gHNil := fun hn => by
            classical unfold maskHyp; simp [hn]
          obtain ⟨s', hSem, m1, hm1, hAct1⟩ :=
            (hCoreLE m hm).1 fs .rewriteStep gMStep (evalPatAt env vals s)
              (maskHyp mask .rewriteStep g) kSt (.inr (.inr ⟨rfl, rfl⟩)) hMaskNil hRun
          have hStepD : Derives T mask Lower (.stepMod (maskHyp mask .rewriteStep g) (evalPatAt env vals s) s') := by
            rcases hSem with ⟨hC, _, _⟩ | ⟨_, hC, _⟩ | ⟨_, _, hd⟩
            · cases hC
            · cases hC
            · exact hd
          obtain ⟨m2, hm2, hEqRun⟩ := stepN_act1_inv hBg.1 hTerm hAct1
          have hInst : instCont1 (gEq (.var .zero) (weaken (evalPatAt env vals t)) (weaken kNext)) s' =
              gEq s' (evalPatAt env vals t) kNext := by
            change gEq s' (OSLF.Binding.inst (weaken (evalPatAt env vals t)) s')
              (OSLF.Binding.inst (weaken kNext) s') = _
            rw [inst_weaken_tm, inst_weaken_tm]
          rw [hInst] at hEqRun
          obtain ⟨hEqST, m3, hm3, hAct0⟩ := stepN_eq_inv hBg.1 hTerm hEqRun
          subst hEqST
          obtain ⟨m4, hm4, hRestRun⟩ := stepN_act0_inv hBg.1 hTerm hAct0
          obtain ⟨hRest, m5, hm5, hFin⟩ := ihR (by omega) fs env vals ρ σ gP kP g hM hg hRestRun
          exact ⟨.pStep hStepD hRest, m5, by omega, hFin⟩
      | @stepBind δ' s rest ihR =>
          intro m hm Γ Θ fs env vals ρ σ gP kP g hM hg hRun
          let ρ' : Ren TSig (List.replicate (δ' + 1) TargetSrt.tm ++ Γ) (TargetSrt.tm :: Θ) := liftRen1 ρ
          let body := OSLF.Binding.bind (liftSub σ [TargetSrt.tm])
            (evalLowerPremise (δ := δ' + 1) mask env ρ' (weaken gP) (weaken kP) rest)
          have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.stepBind s rest)) =
              gFocusM mask .rewriteStep gMStep (evalPatAt env vals s)
                (maskHyp mask .rewriteStep g) (gQCont1 body) := by
            classical
            dsimp only [evalLowerPremise]
            rw [bind_gFocusM, bind_rename_evalHOPat hM, hg]
            have hFMask : gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) g (gQCont1 body) =
                gFocusM mask .rewriteStep gMStep (evalPatAt env vals s) (maskHyp mask .rewriteStep g) (gQCont1 body) := by
              unfold gFocusM maskHyp; split_ifs <;> rfl
            rw [← hFMask]; rfl
          rw [hStart] at hRun
          have hMaskNil : ¬ mask .rewriteStep → maskHyp mask .rewriteStep g = gHNil := fun hn => by
            classical unfold maskHyp; simp [hn]
          obtain ⟨y, hSem, m1, hm1, hAct1⟩ :=
            (hCoreLE m hm).1 fs .rewriteStep gMStep (evalPatAt env vals s)
              (maskHyp mask .rewriteStep g) (gQCont1 body) (.inr (.inr ⟨rfl, rfl⟩)) hMaskNil hRun
          have hStepD : Derives T mask Lower (.stepMod (maskHyp mask .rewriteStep g) (evalPatAt env vals s) y) := by
            rcases hSem with ⟨hC, _, _⟩ | ⟨_, hC, _⟩ | ⟨_, _, hd⟩
            · cases hC
            · cases hC
            · exact hd
          obtain ⟨m2, hm2, hRestRun⟩ := stepN_act1_inv hBg.1 hTerm hAct1
          have hInst : instCont1 body y =
              OSLF.Binding.bind (extendSub1 σ y)
                (evalLowerPremise (δ := δ' + 1) mask env ρ' (weaken gP) (weaken kP) rest) :=
            instCont1_bind σ _ y
          rw [hInst] at hRestRun
          obtain ⟨hRest, m3, hm3, hFin⟩ := ihR (by omega) fs env (consVal y vals)
            ρ' (extendSub1 σ y) (weaken gP) (weaken kP) g
            (subMatchesVals_stepBind hM y) (by rw [bind_sub_weaken1, hg]) hRestRun
          rw [bind_sub_weaken1] at hFin
          exact ⟨.pStepBind hStepD hRest, m3, by omega, hFin⟩
      | path s t rest ihR =>
          intro m hm Γ Θ fs env vals ρ σ gP kP g hM hg hRun
          let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
          have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.path s t rest)) =
              gReachM mask (evalPatAt env vals s) (evalPatAt env vals t)
                (maskHyp mask .rewriteStep g) kNext := by
            classical
            dsimp only [evalLowerPremise]
            rw [bind_gReachM, bind_rename_evalHOPat hM, bind_rename_evalHOPat hM, hg]
            unfold gReachM maskHyp; split_ifs <;> rfl
          rw [hStart] at hRun
          have hMaskNil : ¬ mask .rewriteStep → maskHyp mask .rewriteStep g = gHNil := fun hn => by
            classical unfold maskHyp; simp [hn]
          obtain ⟨hPath, m1, hm1, hAct0⟩ :=
            (hCoreLE m hm).2.2.1 fs (evalPatAt env vals s) (evalPatAt env vals t)
              (maskHyp mask .rewriteStep g) kNext hMaskNil hRun
          obtain ⟨m2, hm2, hRestRun⟩ := stepN_act0_inv hBg.1 hTerm hAct0
          obtain ⟨hRest, m3, hm3, hFin⟩ := ihR (by omega) fs env vals ρ σ gP kP g hM hg hRestRun
          exact ⟨.pPath hPath hRest, m3, by omega, hFin⟩
      | judg j arg rest ihR =>
          intro m hm Γ Θ fs env vals ρ σ gP kP g hM hg hRun
          let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
          have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.judg j arg rest)) =
              gJudgM mask j (evalPatAt env vals arg) (maskHyp mask (.judg j) g) kNext := by
            classical
            dsimp only [evalLowerPremise]
            rw [bind_gJudgM, bind_rename_evalHOPat hM, hg]
            unfold gJudgM maskHyp; split_ifs <;> rfl
          rw [hStart] at hRun
          have hMaskNil : ¬ mask (.judg j) → maskHyp mask (.judg j) g = gHNil := fun hn => by
            classical unfold maskHyp; simp [hn]
          obtain ⟨hJ, m1, hm1, hAct0⟩ :=
            (hCoreLE m hm).2.2.2.2.1 fs j (evalPatAt env vals arg)
              (maskHyp mask (.judg j) g) kNext hMaskNil hRun
          obtain ⟨m2, hm2, hRestRun⟩ := stepN_act0_inv hBg.1 hTerm hAct0
          obtain ⟨hRest, m3, hm3, hFin⟩ := ihR (by omega) fs env vals ρ σ gP kP g hM hg hRestRun
          exact ⟨.pJudg hJ hRest, m3, by omega, hFin⟩
      | each coll body rest _ ihR =>
          intro m hm Γ Θ fs env vals ρ σ gP kP g hM hg hRun
          let ρ' : Ren TSig (List.replicate (_ + 1) TargetSrt.tm ++ Γ) (.tm :: .cont0 :: Θ) :=
            fun s v => insertCont0Ren s (liftRen1 ρ s v)
          let B := OSLF.Binding.bind (liftSub σ [.tm, .cont0])
            (evalLowerPremise mask env ρ' (weaken2TmCont0 gP) (.var (.succ .zero)) body)
          let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
          have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.each coll body rest)) =
              gEach (evalPatAt env vals coll) (gQPred B) kNext := by
            dsimp only [evalLowerPremise, B, ρ', kNext]
            change gEach (OSLF.Binding.bind σ (rename ρ (evalHOPat env coll))) _ _ = _
            rw [bind_rename_evalHOPat hM]; rfl
          rw [hStart] at hRun
          obtain ⟨hEach, m1, hm1, hAct0⟩ :=
            (hCoreLE m hm).2.2.2.2.2.2 fs env vals ρ σ gP g (evalPatAt env vals coll) body kNext hM hg hRun
          obtain ⟨m2, hm2, hRestRun⟩ := stepN_act0_inv hBg.1 hTerm hAct0
          obtain ⟨hRest, m3, hm3, hFin⟩ := ihR (by omega) fs env vals ρ σ gP kP g hM hg hRestRun
          exact ⟨.pEach hEach hRest, m3, by omega, hFin⟩
      | assuming j arg sb rest ihS ihR =>
          intro m hm Γ Θ fs env vals ρ σ gP kP g hM hg hRun
          have hGCons : OSLF.Binding.bind σ (gHCons j (rename ρ (evalHOPat env arg)) gP) =
              gHCons j (evalPatAt env vals arg) g := by
            change gHCons j (OSLF.Binding.bind σ (rename ρ (evalHOPat env arg))) (OSLF.Binding.bind σ gP) = _
            rw [bind_rename_evalHOPat hM, hg]
          obtain ⟨hSb, m1, hm1, hAct0⟩ :=
            ihS hm fs env vals ρ σ (gHCons j (rename ρ (evalHOPat env arg)) gP)
              (gQCont0 (evalLowerPremise mask env ρ gP kP rest))
              (gHCons j (evalPatAt env vals arg) g) hM hGCons hRun
          obtain ⟨m2, hm2, hRestRun⟩ := stepN_act0_inv hBg.1 hTerm hAct0
          obtain ⟨hRest, m3, hm3, hFin⟩ := ihR (by omega) fs env vals ρ σ gP kP g hM hg hRestRun
          exact ⟨.pAssuming hSb hRest, m3, by omega, hFin⟩
      | absent j arg rest ihR =>
          intro m hm Γ Θ fs env vals ρ σ gP kP g hM hg hRun
          let kNext := gQCont0 (OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP rest))
          have hStart : OSLF.Binding.bind σ (evalLowerPremise mask env ρ gP kP (.absent j arg rest)) =
              gAbsentM mask j (evalPatAt env vals arg) (maskHyp mask (.judg j) g) kNext := by
            classical
            dsimp only [evalLowerPremise]
            rw [bind_gAbsentM, bind_rename_evalHOPat hM, hg]
            unfold gAbsentM maskHyp; split_ifs <;> rfl
          rw [hStart] at hRun
          have hMaskNil : ¬ mask (.judg j) → maskHyp mask (.judg j) g = gHNil := fun hn => by
            classical unfold maskHyp; simp [hn]
          obtain ⟨hNotLow, m1, hm1, hAct0⟩ :=
            (hCoreLE m hm).2.2.2.2.2.1 fs j (evalPatAt env vals arg)
              (maskHyp mask (.judg j) g) kNext hMaskNil hRun
          rw [maskHyp_idem] at hNotLow
          obtain ⟨m2, hm2, hRestRun⟩ := stepN_act0_inv hBg.1 hTerm hAct0
          obtain ⟨hRest, m3, hm3, hFin⟩ := ihR (by omega) fs env vals ρ σ gP kP g hM hg hRestRun
          exact ⟨.pAbsent hNotLow hRest, m3, by omega, hFin⟩
    exact ⟨hCore, hPrem⟩

/-! ### Top-Level `RuleSyntax.Transition` Reachability Bridge & Main Pillar 2–5 Theorems -/

/-- Exact `RuleSyntax.Transition` reachability from an initial grounded state carrying
`bgList ++ [⟨Γ, startAtom⟩]` to a state carrying `Multiset.ofList bgList + {⟨Γ, endAtom⟩}`. -/
def CompiledReaches (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (bgList : List (ScopedAtom TSig .atom))
    {Γ : Ctx TSig} (startAtom endAtom : Term TSig Γ .atom) : Prop :=
  ∃ w' : RuleSyntax.State (Terms TSig) Nat,
    Relation.ReflTransGen
      (RuleSyntax.Transition (contextual TSig) Nat (declarations TSig) (compileHOGSLT T mask))
      (initScopedState ⟨Γ, startAtom⟩ (bgList ++ [⟨Γ, startAtom⟩])) w' ∧
    ScopedCarriesBag w' (Multiset.ofList bgList + {⟨Γ, endAtom⟩})

theorem compiledReaches_iff_crun (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (bgList : List (ScopedAtom TSig .atom))
    {Γ : Ctx TSig} (startAtom endAtom : Term TSig Γ .atom) :
    CompiledReaches T mask bgList startAtom endAtom ↔
      CRun T mask (Multiset.ofList bgList + {⟨Γ, startAtom⟩})
        (Multiset.ofList bgList + {⟨Γ, endAtom⟩}) := by
  have hInit : ScopedCarriesBag (initScopedState ⟨Γ, startAtom⟩ (bgList ++ [⟨Γ, startAtom⟩]))
      (Multiset.ofList bgList + {⟨Γ, startAtom⟩}) := by
    have hCarry := carriesBag_initScopedState (S := TSig) ⟨Γ, startAtom⟩ (bgList ++ [⟨Γ, startAtom⟩])
    have hAdd : Multiset.ofList (bgList ++ [⟨Γ, startAtom⟩]) =
        Multiset.ofList bgList + {⟨Γ, startAtom⟩} :=
      Multiset.coe_add bgList [⟨Γ, startAtom⟩]
    rwa [hAdd] at hCarry
  constructor
  · rintro ⟨w', hRun, hCarry⟩
    obtain ⟨M', hCRun, hCarry'⟩ :=
      guarded_bisim_runs_backward (compileHOGSLT_wf T mask) hInit hRun
    have hBagEq : M' = Multiset.ofList bgList + {⟨Γ, endAtom⟩} := by
      obtain ⟨⟨b0, σ0, hSol0⟩, t1, ht1, hEq1⟩ := hCarry'
      obtain ⟨_, t2, ht2, hEq2⟩ := hCarry
      rw [← hEq1, ← hEq2]
      apply Multiset.map_congr rfl
      intro o ho
      exact scopedLabel_injective b0 ((ht1 o ho b0 σ0 hSol0).symm.trans (ht2 o ho b0 σ0 hSol0))
    exact hBagEq ▸ hCRun
  · intro hCRun
    exact guarded_bisim_runs_forward (compileHOGSLT_wf T mask) hInit hCRun

/-- Helper: build a ground collection term `collOfList xs` from a Lean list of terms. -/
def collOfList {Γ : Ctx TSig} : List (Term TSig Γ .tm) → Term TSig Γ .tm
  | [] => gCNil
  | x :: xs => gCCons x (collOfList xs)

/-- Exact constructive correspondence between `EachHolds` on `collOfList xs` and universal
satisfaction `∀ x ∈ xs, PremiseHolds ...`. -/
theorem eachHolds_collOfList_iff {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {arities : List ℕ} {Γ : Ctx TSig} {δ : ℕ}
    {env : PatEnv Sg Judg arities Γ} {vals : Fin δ → Term TSig Γ .tm}
    {g : Term TSig Γ .hyp} {body : HOPremise Sg Judg arities (δ + 1)} :
    ∀ xs : List (Term TSig Γ .tm),
      EachHolds T mask Lower env vals g (collOfList xs) body ↔
        ∀ x ∈ xs, PremiseHolds T mask Lower env (consVal x vals) g body
  | [] => ⟨(fun _ _ hx => nomatch hx), (fun _ => .eNil)⟩
  | x :: xs => by
      constructor
      · intro h y hy
        cases h with
        | eCons hHd hTl =>
            rcases List.mem_cons.mp hy with rfl | hMem
            · exact hHd
            · exact (eachHolds_collOfList_iff xs).mp hTl y hMem
      · intro hAll
        exact .eCons (hAll x List.mem_cons_self)
          ((eachHolds_collOfList_iff xs).mpr fun y hy => hAll y (List.mem_cons_of_mem x hy))

/-- Helper: terminal `gDone t` uniquely determines `t` from `StepNAll` at `gAct1 (gQCont1 (gDone (.var .zero)))`. -/
private theorem done_act1_eq {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {P : Multiset (ScopedAtom TSig .atom) → Prop}
    {Bg : Multiset (ScopedAtom TSig .atom)} (hBgD : ∀ x ∈ Bg, IsDerivedAtom x)
    {Γ : Ctx TSig} {t₁ t₂ : Term TSig Γ .tm} {m : ℕ}
    (hRun : StepNAll (CStep T mask) P m
      (Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
        {⟨Γ, gAct1 (gQCont1 (gDone (.var .zero))) t₁⟩})
      (Bg + {⟨Γ, gDone t₂⟩})) :
    t₁ = t₂ := by
  obtain ⟨m1, _, hDoneRun⟩ := stepN_act1_inv hBgD (term := gDone t₂) trivial hRun
  have hInst : instCont1 (gDone (.var .zero)) t₁ = gDone t₁ := rfl
  rw [hInst] at hDoneRun
  rcases stepNAll_cases hDoneRun with ⟨_, _, hEq⟩ | ⟨_, M', _, _, hStep, _⟩
  · have hSing : ({⟨Γ, gDone t₁⟩} : Multiset (ScopedAtom TSig .atom)) = {⟨Γ, gDone t₂⟩} := by
      have h' : Bg + {⟨Γ, gDone t₁⟩} = Bg + {⟨Γ, gDone t₂⟩} := by
        simpa [BinderStack.toBag] using hEq
      exact add_left_cancel h'
    have hAtom := Multiset.singleton_inj.mp hSing
    exact (Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj hAtom).2)).2)).1
  · have hStep' : CStep T mask (Bg + {⟨Γ, gDone t₁⟩}) M' := by
      simpa [BinderStack.toBag] using hStep
    exact absurd hStep' (cstep_terminal_impossible hBgD (term := gDone t₁) trivial)

/-- **Pillar 2 Main Theorem (`condEq_nondet_focus_adequate`)**:
For ANY conditional higher-order Ind(GSLT) theory `T` (including arbitrary non-terminating /
non-confluent equations such as AC, conditional equations with arbitrary premises, and equations
under native HO binders — ZERO 5-shape, premise-free, or global-finiteness restriction!) and
ANY on-demand finite `ScopedLowerBackground mask Lower Q (Multiset.ofList bgList)`:
1. Compiled nondeterministic HO Transform transitions under `(focus (same) ...)` reach `t` from `s`
   **IF AND ONLY IF** `OneEqStep` (whenever reachable `absent` checks lie in `Q`)!
2. Compiled `(exchange)` transitions reach `t` from `s` **IF AND ONLY IF** `EqEquiv`!
3. Compiled `(focus (step) ...)` transitions reach `t` from `s` **IF AND ONLY IF** `StepModEq`! -/
theorem condEq_nondet_focus_adequate {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Q : LowerQuery Sg Judg → Prop}
    {bgList : List (ScopedAtom TSig .atom)}
    (hBg : ScopedLowerBackground mask Lower Q (Multiset.ofList bgList))
    {Γ : Ctx TSig} (s t : Term TSig Γ .tm) :
    (CheckedAbsentAlong T mask bgList
        (gFocusM mask .eqStep gMSame s gHNil (gQCont1 (gDone (.var .zero)))) Q →
      (CompiledReaches T mask bgList
          (gFocusM mask .eqStep gMSame s gHNil (gQCont1 (gDone (.var .zero)))) (gDone t) ↔
        OneEqStep T mask Lower gHNil s t)) ∧
    (CheckedAbsentAlong T mask bgList
        (gExchangeM mask s gHNil (gQCont1 (gDone (.var .zero)))) Q →
      (CompiledReaches T mask bgList
          (gExchangeM mask s gHNil (gQCont1 (gDone (.var .zero)))) (gDone t) ↔
        EqEquiv T mask Lower gHNil s t)) ∧
    (CheckedAbsentAlong T mask bgList
        (gFocusM mask .rewriteStep gMStep s gHNil (gQCont1 (gDone (.var .zero)))) Q →
      (CompiledReaches T mask bgList
          (gFocusM mask .rewriteStep gMStep s gHNil (gQCont1 (gDone (.var .zero)))) (gDone t) ↔
        StepModEq T mask Lower gHNil s t)) := by
  let Bg := Multiset.ofList bgList
  refine ⟨fun hQ => ?_, fun hQ => ?_, fun hQ => ?_⟩
  · rw [compiledReaches_iff_crun]
    constructor
    · intro hCRun
      obtain ⟨n, hn⟩ := crun_to_stepNAll hCRun hQ
      have hn' : StepNAll (CStep T mask) (AbsentAt mask Q) n
          (Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
            {⟨Γ, gFocusM mask .eqStep gMSame s gHNil (gQCont1 (gDone (.var .zero)))⟩})
          (Bg + {⟨Γ, gDone t⟩}) := by simpa [Bg, BinderStack.toBag] using hn
      obtain ⟨t', hSem, m1, _, hAct1⟩ :=
        (cps_sound_stepN hBg (term := gDone t) trivial n).1.1 .nil .eqStep gMSame s gHNil _
          (.inl ⟨rfl, rfl⟩) (fun _ => rfl) hn'
      have hEq : t' = t := done_act1_eq hBg.1 hAct1
      subst hEq
      rcases hSem with ⟨_, _, hd⟩ | ⟨hC, _, _⟩ | ⟨hC, _, _⟩
      · exact hd
      · cases hC
      · cases hC
    · intro hOne
      have hRun := compile_complete hBg hOne (fun _ => rfl) (gQCont1 (gDone (.var .zero))) 0 (fun _ h => nomatch h)
      have hRun' : CRun T mask (Bg + {⟨Γ, gFocusM mask .eqStep gMSame s gHNil (gQCont1 (gDone (.var .zero)))⟩})
          (Bg + {⟨Γ, gAct1 (gQCont1 (gDone (.var .zero))) t⟩}) := by simpa [Bg] using hRun
      exact hRun'.tail (cstep_act1 (gDone (.var .zero)) t Bg)
  · rw [compiledReaches_iff_crun]
    constructor
    · intro hCRun
      obtain ⟨n, hn⟩ := crun_to_stepNAll hCRun hQ
      have hn' : StepNAll (CStep T mask) (AbsentAt mask Q) n
          (Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
            {⟨Γ, gExchangeM mask s gHNil (gQCont1 (gDone (.var .zero)))⟩})
          (Bg + {⟨Γ, gDone t⟩}) := by simpa [Bg, BinderStack.toBag] using hn
      obtain ⟨t', hEqv, m1, _, hAct1⟩ :=
        (cps_sound_stepN hBg (term := gDone t) trivial n).1.2.1 .nil s gHNil _ (fun _ => rfl) hn'
      have hEq : t' = t := done_act1_eq hBg.1 hAct1
      exact hEq ▸ hEqv
    · intro hEqv
      have hRun := compile_complete hBg hEqv (fun _ => rfl) (gQCont1 (gDone (.var .zero))) 0 (fun _ h => nomatch h)
      have hRun' : CRun T mask (Bg + {⟨Γ, gExchangeM mask s gHNil (gQCont1 (gDone (.var .zero)))⟩})
          (Bg + {⟨Γ, gAct1 (gQCont1 (gDone (.var .zero))) t⟩}) := by simpa [Bg] using hRun
      exact hRun'.tail (cstep_act1 (gDone (.var .zero)) t Bg)
  · rw [compiledReaches_iff_crun]
    constructor
    · intro hCRun
      obtain ⟨n, hn⟩ := crun_to_stepNAll hCRun hQ
      have hn' : StepNAll (CStep T mask) (AbsentAt mask Q) n
          (Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
            {⟨Γ, gFocusM mask .rewriteStep gMStep s gHNil (gQCont1 (gDone (.var .zero)))⟩})
          (Bg + {⟨Γ, gDone t⟩}) := by simpa [Bg, BinderStack.toBag] using hn
      obtain ⟨t', hSem, m1, _, hAct1⟩ :=
        (cps_sound_stepN hBg (term := gDone t) trivial n).1.1 .nil .rewriteStep gMStep s gHNil _
          (.inr (.inr ⟨rfl, rfl⟩)) (fun _ => rfl) hn'
      have hEq : t' = t := done_act1_eq hBg.1 hAct1
      subst hEq
      rcases hSem with ⟨hC, _, _⟩ | ⟨_, hC, _⟩ | ⟨_, _, hd⟩
      · cases hC
      · cases hC
      · exact hd
    · intro hStep
      have hRun := compile_complete hBg hStep (fun _ => rfl) (gQCont1 (gDone (.var .zero))) 0 (fun _ h => nomatch h)
      have hRun' : CRun T mask (Bg + {⟨Γ, gFocusM mask .rewriteStep gMStep s gHNil (gQCont1 (gDone (.var .zero)))⟩})
          (Bg + {⟨Γ, gAct1 (gQCont1 (gDone (.var .zero))) t⟩}) := by simpa [Bg] using hRun
      exact hRun'.tail (cstep_act1 (gDone (.var .zero)) t Bg)

/-- Renaming used for the 1-element body of a compiled `each` continuation. -/
def eachBodyRen {Γ : Ctx TSig} : Ren TSig (List.replicate 1 TargetSrt.tm ++ Γ) (.tm :: .cont0 :: Γ) :=
  fun s v => insertCont0Ren s (liftRen1 (fun _ w => w) s v)

/-- **Pillar 3 Main Theorem (`each_ho_continuation_adequate`)**:
For ANY generalized inner premise `body` (supporting multi-step `step`/`path`, conditional
judgments, nested `each`, `assuming`, and stratified `absent`) over ANY list collection
`xs : List (Term TSig Γ .tm)` under ANY on-demand `ScopedLowerBackground mask Lower Q`:
the compiled native HO continuation `(each (collOfList xs) (@pred ...) (@0 ok))` reaches `gOk`
in `RuleSyntax.Transition` **IF AND ONLY IF** `EachHolds` **IF AND ONLY IF** every element
`x ∈ xs` satisfies `PremiseHolds T mask Lower env (consVal x Fin.elim0) g body`! -/
theorem each_ho_continuation_adequate {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Q : LowerQuery Sg Judg → Prop}
    {bgList : List (ScopedAtom TSig .atom)}
    (hBg : ScopedLowerBackground mask Lower Q (Multiset.ofList bgList))
    {arities : List ℕ} {Γ : Ctx TSig}
    (env : PatEnv Sg Judg arities Γ) (g : Term TSig Γ .hyp)
    (xs : List (Term TSig Γ .tm)) (body : HOPremise Sg Judg arities 1)
    (hQ : CheckedAbsentAlong T mask bgList
      (gEach (collOfList xs)
        (gQPred (evalLowerPremise mask env (eachBodyRen (Γ := Γ))
          (weaken2TmCont0 g) (.var (.succ .zero)) body))
        (gQCont0 gOk)) Q) :
    let B : Term TSig (.tm :: .cont0 :: Γ) .atom :=
      evalLowerPremise mask env (eachBodyRen (Γ := Γ)) (weaken2TmCont0 g) (.var (.succ .zero)) body
    (CompiledReaches T mask bgList (gEach (collOfList xs) (gQPred B) (gQCont0 gOk)) gOk ↔
      EachHolds T mask Lower env Fin.elim0 g (collOfList xs) body) ∧
    (CompiledReaches T mask bgList (gEach (collOfList xs) (gQPred B) (gQCont0 gOk)) gOk ↔
      ∀ x ∈ xs, PremiseHolds T mask Lower env (consVal x Fin.elim0) g body) := by
  let Bg := Multiset.ofList bgList
  let B : Term TSig (.tm :: .cont0 :: Γ) .atom :=
    evalLowerPremise mask env (eachBodyRen (Γ := Γ)) (weaken2TmCont0 g) (.var (.succ .zero)) body
  have hLiftId : OSLF.Binding.bind (S := TSig) (liftSub (S := TSig) (fun _ v => Term.var v) [TargetSrt.tm, TargetSrt.cont0]) B = B := by
    have hId : liftSub (S := TSig) (Γ := Γ) (Δ := Γ) (fun _ v => Term.var v) [TargetSrt.tm, TargetSrt.cont0] =
        fun _ v => Term.var v := by
      funext s v
      cases v with
      | zero => rfl
      | succ v1 =>
          cases v1 with
          | zero => rfl
          | succ w => rfl
    rw [hId, OSLF.Binding.bind_id]
  have hMain : CompiledReaches T mask bgList (gEach (collOfList xs) (gQPred B) (gQCont0 gOk)) gOk ↔
      EachHolds T mask Lower env Fin.elim0 g (collOfList xs) body := by
    rw [compiledReaches_iff_crun]
    constructor
    · intro hCRun
      obtain ⟨n, hn⟩ := crun_to_stepNAll hCRun hQ
      have hn' : StepNAll (CStep T mask) (AbsentAt mask Q) n
          (Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
            {⟨Γ, gEach (collOfList xs) (gQPred (OSLF.Binding.bind (S := TSig)
              (liftSub (S := TSig) (fun _ v => Term.var v) [TargetSrt.tm, TargetSrt.cont0]) B))
              (gQCont0 gOk)⟩})
          (Bg + {⟨Γ, gOk⟩}) := by simpa [Bg, BinderStack.toBag, hLiftId] using hn
      exact ((cps_sound_stepN hBg (Γ₀ := Γ) (term := gOk) trivial n).1.2.2.2.2.2.2
        .nil env Fin.elim0 (fun _ v => v) (fun _ v => .var v) g g (collOfList xs) body (gQCont0 gOk)
        subMatchesVals_id (OSLF.Binding.bind_id _) hn').1
    · intro hEach
      have hRun := compile_complete hBg hEach (fun _ v => v) (fun _ v => .var v) g (gQCont0 gOk)
        subMatchesVals_id (OSLF.Binding.bind_id _) 0 (fun _ h => nomatch h)
      have hRun0 : CRun T mask
          (Bg + 0 + {⟨Γ, gEach (collOfList xs)
            (gQPred (OSLF.Binding.bind (S := TSig)
              (liftSub (S := TSig) (fun _ v => Term.var v) [TargetSrt.tm, TargetSrt.cont0]) B))
            (gQCont0 gOk)⟩})
          (Bg + 0 + {⟨Γ, gAct0 (gQCont0 gOk)⟩}) := hRun
      rw [hLiftId] at hRun0
      have hRun' : CRun T mask (Bg + {⟨Γ, gEach (collOfList xs) (gQPred B) (gQCont0 gOk)⟩})
          (Bg + {⟨Γ, gAct0 (gQCont0 gOk)⟩}) := by
        simpa [Bg] using hRun0
      exact hRun'.tail (cstep_act0 gOk Bg)
  exact ⟨hMain, hMain.trans (eachHolds_collOfList_iff xs)⟩

/-- **Pillar 4 Main Theorem (`unified_step_and_path_adequate`)**:
Through ONE single unified CPS condition lowerer (`lowerPremise`) and the 2-rule
nondeterministic `reach` compilation (`reachStay` / `reachStep`), under ANY on-demand finite
`ScopedLowerBackground mask Lower Q (Multiset.ofList bgList)`, compiled `RuleSyntax.Transition`
runs are exact (sound AND complete) for:
1. One-step rewrites modulo conditional equations (`step` / `~>`);
2. Multi-step reachability modulo conditional equations (`path` / `~>*`);
3. Judgment derivations (`judg`, mixing inferences, `assuming`, `step`, `path`, `each`, `absent`);
4. Arbitrary composite premises lowered through `evalLowerPremise`! -/
theorem unified_step_and_path_adequate {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Q : LowerQuery Sg Judg → Prop}
    {bgList : List (ScopedAtom TSig .atom)}
    (hBg : ScopedLowerBackground mask Lower Q (Multiset.ofList bgList))
    {Γ : Ctx TSig} :
    (∀ s t : Term TSig Γ .tm,
      CheckedAbsentAlong T mask bgList
        (gFocusM mask .rewriteStep gMStep s gHNil (gQCont1 (gDone (.var .zero)))) Q →
      (CompiledReaches T mask bgList
          (gFocusM mask .rewriteStep gMStep s gHNil (gQCont1 (gDone (.var .zero)))) (gDone t) ↔
        StepModEq T mask Lower gHNil s t)) ∧
    (∀ s t : Term TSig Γ .tm,
      CheckedAbsentAlong T mask bgList (gReachM mask s t gHNil (gQCont0 gOk)) Q →
      (CompiledReaches T mask bgList (gReachM mask s t gHNil (gQCont0 gOk)) gOk ↔
        PathModEq T mask Lower gHNil s t)) ∧
    (∀ (j : Judg) (a : Term TSig Γ .tm),
      CheckedAbsentAlong T mask bgList (gJudgM mask j a gHNil (gQCont0 gOk)) Q →
      (CompiledReaches T mask bgList (gJudgM mask j a gHNil (gQCont0 gOk)) gOk ↔
        JudgDerives T mask Lower gHNil j a)) ∧
    (∀ {arities : List ℕ} (env : PatEnv Sg Judg arities Γ) (p : HOPremise Sg Judg arities 0),
      CheckedAbsentAlong T mask bgList
        (evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 gOk) p) Q →
      (CompiledReaches T mask bgList
          (evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 gOk) p) gOk ↔
        PremiseHolds T mask Lower env Fin.elim0 gHNil p)) := by
  let Bg := Multiset.ofList bgList
  refine ⟨fun s t => (condEq_nondet_focus_adequate hBg s t).2.2, ?_, ?_, ?_⟩
  · intro s t hQ
    rw [compiledReaches_iff_crun]
    constructor
    · intro hCRun
      obtain ⟨n, hn⟩ := crun_to_stepNAll hCRun hQ
      have hn' : StepNAll (CStep T mask) (AbsentAt mask Q) n
          (Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
            {⟨Γ, gReachM mask s t gHNil (gQCont0 gOk)⟩})
          (Bg + {⟨Γ, gOk⟩}) := by simpa [Bg, BinderStack.toBag] using hn
      exact ((cps_sound_stepN hBg (Γ₀ := Γ) (term := gOk) trivial n).1.2.2.1 .nil s t gHNil (gQCont0 gOk)
        (fun _ => rfl) hn').1
    · intro hPath
      have hRun := compile_complete hBg hPath (fun _ => rfl) (gQCont0 gOk) 0 (fun _ h => nomatch h)
      have hRun' : CRun T mask (Bg + {⟨Γ, gReachM mask s t gHNil (gQCont0 gOk)⟩})
          (Bg + {⟨Γ, gAct0 (gQCont0 gOk)⟩}) := by simpa [Bg] using hRun
      exact hRun'.tail (cstep_act0 gOk Bg)
  · intro j a hQ
    rw [compiledReaches_iff_crun]
    constructor
    · intro hCRun
      obtain ⟨n, hn⟩ := crun_to_stepNAll hCRun hQ
      have hn' : StepNAll (CStep T mask) (AbsentAt mask Q) n
          (Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
            {⟨Γ, gJudgM mask j a gHNil (gQCont0 gOk)⟩})
          (Bg + {⟨Γ, gOk⟩}) := by simpa [Bg, BinderStack.toBag] using hn
      exact ((cps_sound_stepN hBg (Γ₀ := Γ) (term := gOk) trivial n).1.2.2.2.2.1 .nil j a gHNil (gQCont0 gOk)
        (fun _ => rfl) hn').1
    · intro hJ
      have hRun := compile_complete hBg hJ (fun _ => rfl) (gQCont0 gOk) 0 (fun _ h => nomatch h)
      have hRun' : CRun T mask (Bg + {⟨Γ, gJudgM mask j a gHNil (gQCont0 gOk)⟩})
          (Bg + {⟨Γ, gAct0 (gQCont0 gOk)⟩}) := by simpa [Bg] using hRun
      exact hRun'.tail (cstep_act0 gOk Bg)
  · intro arities env p hQ
    rw [compiledReaches_iff_crun]
    constructor
    · intro hCRun
      obtain ⟨n, hn⟩ := crun_to_stepNAll hCRun hQ
      have hn' : StepNAll (CStep T mask) (AbsentAt mask Q) n
          (Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
            {⟨Γ, OSLF.Binding.bind (fun _ v => .var v)
              (evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 gOk) p)⟩})
          (Bg + {⟨Γ, gOk⟩}) := by simpa [Bg, BinderStack.toBag, OSLF.Binding.bind_id] using hn
      exact ((cps_sound_stepN hBg (Γ₀ := Γ) (term := gOk) trivial n).2 p (le_refl n) .nil env Fin.elim0
        (fun _ v => v) (fun _ v => .var v) gHNil (gQCont0 gOk) gHNil
        subMatchesVals_id (OSLF.Binding.bind_id _) hn').1
    · intro hP
      have hRun := compile_complete hBg hP (fun _ v => v) (fun _ v => .var v) gHNil (gQCont0 gOk)
        subMatchesVals_id (OSLF.Binding.bind_id _) 0 (fun _ h => nomatch h)
      have hRun' : CRun T mask
          (Bg + {⟨Γ, evalLowerPremise (δ := 0) (Θ := Γ) mask env (fun _ v => v) gHNil (gQCont0 gOk) p⟩})
          (Bg + {⟨Γ, gAct0 (gQCont0 gOk)⟩}) := by
        simpa [Bg, OSLF.Binding.bind_id] using hRun
      exact hRun'.tail (cstep_act0 gOk Bg)

/-- **Pillar 5 Main Theorem (On-Demand Scoped Stratified Negation Adequacy,
`stratified_absent_adequate`)**:
For ANY validly stratified theory `(T, rank)`, ANY stratum `k`, ANY query footprint `Q`,
and ANY finite on-demand background `bgList` satisfying `ScopedLowerBackground mask (StratLower T mask k) Q (Multiset.ofList bgList)`
(in particular `bgList := onDemandBg mask (StratLower T mask k) qs` for ANY finite query list `qs`,
EVEN WHEN `StratLower T mask k` HAS AN INFINITE EXTENSION over an infinite carrier like `Nat`!):
1. Compiled `RuleSyntax.Transition` runs for judgments at stratum `k + 1` whose reachable `absent`
   queries lie in `Q` are sound & complete for `StratLower T mask (k + 1)`;
2. Compiled `RuleSyntax.Transition` runs for `absent` on any `q ∈ Q` via native `Check.predicate .none`
   are sound & complete for `¬ StratLower T mask k`;
3. For every `j` with `rank (.judg j) < k` (within `Q`), the compiled result coincides with the
   UNIQUE stratified fixpoint model `M` (independent of any choice of valid stratification rank)! -/
theorem stratified_absent_adequate {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {rank : DepNode Judg → ℕ} (hStrat : ValidStratification T rank)
    (k : ℕ) {Q : LowerQuery Sg Judg → Prop} {bgList : List (ScopedAtom TSig .atom)}
    (hBg : ScopedLowerBackground mask (StratLower T mask k) Q (Multiset.ofList bgList))
    {Γ : Ctx TSig} :
    (∀ (j : Judg) (a : Term TSig Γ .tm),
      CheckedAbsentAlong T mask bgList (gJudgM mask j a gHNil (gQCont0 gOk)) Q →
      (CompiledReaches T mask bgList (gJudgM mask j a gHNil (gQCont0 gOk)) gOk ↔
        StratLower T mask (k + 1) j gHNil a)) ∧
    (∀ (j : Judg) (a : Term TSig Γ .tm),
      Q ⟨Γ, j, gHNil, a⟩ →
      (CompiledReaches T mask bgList (gAbsentM mask j a gHNil (gQCont0 gOk)) gOk ↔
        ¬ StratLower T mask k j gHNil a)) ∧
    (∀ M : ℕ → LowerRel Sg Judg, IsStratifiedFixpoint T mask M →
      ∀ (j : Judg) (a : Term TSig Γ .tm), rank (.judg j) < k →
        (CheckedAbsentAlong T mask bgList (gJudgM mask j a gHNil (gQCont0 gOk)) Q →
          (CompiledReaches T mask bgList (gJudgM mask j a gHNil (gQCont0 gOk)) gOk ↔
            M (rank (.judg j) + 1) j gHNil a)) ∧
        (Q ⟨Γ, j, gHNil, a⟩ →
          (CompiledReaches T mask bgList (gAbsentM mask j a gHNil (gQCont0 gOk)) gOk ↔
            ¬ M (rank (.judg j) + 1) j gHNil a))) := by
  let Bg := Multiset.ofList bgList
  have hJudg := (unified_step_and_path_adequate (T := T) hBg (Γ := Γ)).2.2.1
  have hAbs : ∀ (j : Judg) (a : Term TSig Γ .tm),
      Q ⟨Γ, j, gHNil, a⟩ →
      (CompiledReaches T mask bgList (gAbsentM mask j a gHNil (gQCont0 gOk)) gOk ↔
        ¬ StratLower T mask k j gHNil a) := by
    intro j a hQja
    rw [compiledReaches_iff_crun]
    constructor
    · intro hCRun
      obtain ⟨n, hn⟩ := crun_to_stepNAll hCRun (checkedAbsentAlong_univ T mask bgList _)
      rcases stepNAll_cases hn with ⟨_, _, hEq⟩ | ⟨_, M1, _, _, h1, _⟩
      · have hAct : IsActiveAtom ⟨Γ, gAbsentM mask j a gHNil (gQCont0 gOk)⟩ := by
          classical unfold gAbsentM; split_ifs <;>
            exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
        have hEq' : Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
            {⟨Γ, gAbsentM mask j a gHNil (gQCont0 gOk)⟩} = Bg + {⟨Γ, gOk⟩} := by
          simpa [Bg, BinderStack.toBag] using hEq
        exact absurd hEq' (bag_active_ne_target hBg.1 hAct (term := gOk) trivial)
      · have h1' : CStep T mask
            (Bg + (BinderStack.nil (Sg := Sg) (Judg := Judg) (Γ₀ := Γ)).toBag +
              {⟨Γ, gAbsentM mask j a gHNil (gQCont0 gOk)⟩}) M1 := by
          simpa [Bg, BinderStack.toBag] using h1
        have hQ' : Q ⟨Γ, j, maskHyp mask (.judg j) gHNil, a⟩ := by
          rwa [maskHyp_nil]
        have hN := (inv_absentM hBg .nil j a gHNil (gQCont0 gOk) (fun _ => rfl) hQ' h1').1
        rwa [maskHyp_nil] at hN
    · intro hNot
      have hStep : CStep T mask (Bg + {⟨Γ, gAbsentM mask j a gHNil (gQCont0 gOk)⟩})
          (Bg + {⟨Γ, gAct0 (gQCont0 gOk)⟩}) := by
        classical
        by_cases hj : mask (.judg j)
        · simp only [gAbsentM, hj, ↓reduceIte]
          let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .hyp), (Γ, .cont0)]
          let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
            fun | ⟨0, _⟩ => a | ⟨1, _⟩ => gHNil | ⟨2, _⟩ => gQCont0 gOk
          refine step_mkAbsent (P := compileHOGSLT T mask) _ _ _
            (mem_compileHOGSLT_iff.mpr (.absentH Γ j hj))
            (fun v => match v with
              | ⟨0, _⟩ => Or.inl (ment_gen _)
              | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _))
              | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl (ment_gen _))))
            assign (gAbsentH j a gHNil (gQCont0 gOk)) (gDerivedH j a gHNil) (gAct0 (gQCont0 gOk))
            (by simp [gAbsentH, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign])
            (by simp [gDerivedH, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign])
            (by simp [gAct0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign]) Bg ?_
          intro hMemBag
          rcases Multiset.mem_add.mp hMemBag with hInBg | hSing
          · exact hNot (hBg.2.2.1 j a gHNil hj hInBg)
          · have hEq := Multiset.mem_singleton.mp hSing
            cases eq_of_heq (Sigma.mk.inj hEq).2
        · simp only [gAbsentM, hj, ↓reduceIte]
          let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont0)]
          let assign : (i : (tFrameOf ar).Names) → Term TSig ((tFrameOf ar).arity i).1 ((tFrameOf ar).arity i).2 :=
            fun | ⟨0, _⟩ => a | ⟨1, _⟩ => gQCont0 gOk
          refine step_mkAbsent (P := compileHOGSLT T mask) _ _ _
            (mem_compileHOGSLT_iff.mpr (.absentCF Γ j hj))
            (fun v => match v with
              | ⟨0, _⟩ => Or.inl (ment_gen _)
              | ⟨1, _⟩ => Or.inr (Or.inl (ment_gen _)))
            assign (gAbsent j a (gQCont0 gOk)) (gDerived j a) (gAct0 (gQCont0 gOk))
            (by simp [gAbsent, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign])
            (by simp [gDerived, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign])
            (by simp [gAct0, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs, ar, assign]) Bg ?_
          intro hMemBag
          rcases Multiset.mem_add.mp hMemBag with hInBg | hSing
          · exact hNot (hBg.2.1 j a hj hInBg)
          · have hEq := Multiset.mem_singleton.mp hSing
            cases eq_of_heq (Sigma.mk.inj hEq).2
      exact Relation.ReflTransGen.head hStep (.single (cstep_act0 gOk Bg))
  refine ⟨hJudg, hAbs, ?_⟩
  intro M hFix j a hRk
  have hStratFix : IsStratifiedFixpoint T mask (StratLower T mask) :=
    ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩
  have hEqM : StratLower T mask (k + 1) j gHNil a ↔ M (rank (.judg j) + 1) j gHNil a :=
    (stratLower_stable T rank hStrat mask (rank (.judg j)) j gHNil a (k + 1) (rank (.judg j) + 1)
      le_rfl (by omega) (by omega)).trans
      (stratified_model_unique T mask (StratLower T mask) M hStratFix hFix (rank (.judg j) + 1) j gHNil a)
  have hEqMk : StratLower T mask k j gHNil a ↔ M (rank (.judg j) + 1) j gHNil a :=
    (stratLower_stable T rank hStrat mask (rank (.judg j)) j gHNil a k (rank (.judg j) + 1)
      le_rfl hRk (by omega)).trans
      (stratified_model_unique T mask (StratLower T mask) M hStratFix hFix (rank (.judg j) + 1) j gHNil a)
  exact ⟨fun hQ => (hJudg j a hQ).trans hEqM, fun hQja => (hAbs j a hQja).trans (not_congr hEqMk)⟩

/-- **Global-Finite-Stratum Corollary**: when the entire lower-stratum extension happens to
be globally finite (`LowerBackground`), `stratified_absent_adequate` recovers full adequacy
across all queries without needing any per-query footprint proof (`Q := fun _ => True`). -/
theorem stratified_absent_global_finite_corollary {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {rank : DepNode Judg → ℕ} (hStrat : ValidStratification T rank)
    (k : ℕ) {bgList : List (ScopedAtom TSig .atom)}
    (hBg : LowerBackground mask (StratLower T mask k) (Multiset.ofList bgList))
    {Γ : Ctx TSig} :
    (∀ (j : Judg) (a : Term TSig Γ .tm),
      CompiledReaches T mask bgList (gJudgM mask j a gHNil (gQCont0 gOk)) gOk ↔
      StratLower T mask (k + 1) j gHNil a) ∧
    (∀ (j : Judg) (a : Term TSig Γ .tm),
      CompiledReaches T mask bgList (gAbsentM mask j a gHNil (gQCont0 gOk)) gOk ↔
      ¬ StratLower T mask k j gHNil a) := by
  have hMain := stratified_absent_adequate hStrat k hBg.toScoped (Γ := Γ)
  exact ⟨fun j a => hMain.1 j a (checkedAbsentAlong_univ _ _ _ _),
    fun j a => hMain.2.1 j a trivial⟩

/-- Non-dependent head-operator extractor for the first `take` observation of a compiled rule. -/
private def ruleHeadOp (r : Rule (Terms TSig)) : Option (TargetOp Sg Judg .atom) :=
  match r.body.take with
  | ⟨_, .atom, .op (.inl o) _⟩ :: _ => some o
  | _ => none

/-- **Pillar 5 Main Theorem (Compiled Context-Cone Adequacy & Zero Overhead Outside `hypLive`,
`hypLive_compiled_adequate`)**:
Under ANY on-demand finite `ScopedLowerBackground` (ZERO global finiteness restriction on
lower strata!), compiling `(T, hypLive T)` is sound AND complete on REAL `RuleSyntax.Transition`
for the full unpruned semantics (`mask := fun _ => True`) on every top-level query (judgments,
conditional equations, rewrites modulo equations, and `~>*` paths), while every judgment `j`
outside `hypLive T` compiles strictly context-free (`gJudg j a k`) with ZERO local-lookup
rules (`ruleJudgToHypAt`, `ruleHypHitAt`) emitted in `compileHOGSLT T (hypLive T)`! -/
theorem hypLive_compiled_adequate (T : Theory Sg Judg) (k : ℕ)
    {Q : LowerQuery Sg Judg → Prop} {bgList : List (ScopedAtom TSig .atom)}
    (hBg : ScopedLowerBackground (hypLive T) (StratLower T (hypLive T) k) Q (Multiset.ofList bgList))
    {Γ : Ctx TSig} :
    (∀ (j : Judg) (a : Term TSig Γ .tm),
      CheckedAbsentAlong T (hypLive T) bgList (gJudgM (hypLive T) j a gHNil (gQCont0 gOk)) Q →
      (CompiledReaches T (hypLive T) bgList (gJudgM (hypLive T) j a gHNil (gQCont0 gOk)) gOk ↔
        StratLower T (fun _ => True) (k + 1) j gHNil a)) ∧
    (∀ s t : Term TSig Γ .tm,
      (CheckedAbsentAlong T (hypLive T) bgList
          (gFocusM (hypLive T) .eqStep gMSame s gHNil (gQCont1 (gDone (.var .zero)))) Q →
        (CompiledReaches T (hypLive T) bgList
            (gFocusM (hypLive T) .eqStep gMSame s gHNil (gQCont1 (gDone (.var .zero)))) (gDone t) ↔
          OneEqStep T (fun _ => True) (StratLower T (fun _ => True) k) gHNil s t)) ∧
      (CheckedAbsentAlong T (hypLive T) bgList
          (gFocusM (hypLive T) .rewriteStep gMStep s gHNil (gQCont1 (gDone (.var .zero)))) Q →
        (CompiledReaches T (hypLive T) bgList
            (gFocusM (hypLive T) .rewriteStep gMStep s gHNil (gQCont1 (gDone (.var .zero)))) (gDone t) ↔
          StepModEq T (fun _ => True) (StratLower T (fun _ => True) k) gHNil s t)) ∧
      (CheckedAbsentAlong T (hypLive T) bgList
          (gReachM (hypLive T) s t gHNil (gQCont0 gOk)) Q →
        (CompiledReaches T (hypLive T) bgList
            (gReachM (hypLive T) s t gHNil (gQCont0 gOk)) gOk ↔
          PathModEq T (fun _ => True) (StratLower T (fun _ => True) k) gHNil s t))) ∧
    (∀ (j : Judg), ¬ hypLive T (.judg j) →
      (∀ (a : Term TSig Γ .tm) (g : Term TSig Γ .hyp) (c : Term TSig Γ .cont0),
        gJudgM (hypLive T) j a g c = gJudg j a c) ∧
      ruleJudgToHypAt Γ j ∉ compileHOGSLT T (hypLive T) ∧
      ruleHypHitAt Γ j ∉ compileHOGSLT T (hypLive T)) := by
  have hCone := hypLive_cone_adequate T
  have hUnif := unified_step_and_path_adequate (T := T) hBg (Γ := Γ)
  have hFoc := fun s t => condEq_nondet_focus_adequate (T := T) hBg (Γ := Γ) s t
  have hNoHead : ∀ {r : Rule (Terms TSig)} (hr : InCompiledProgram T (hypLive T) r) (j : Judg),
      (ruleHeadOp r = some (.aJudgH j) → hypLive T (.judg j)) ∧
      (ruleHeadOp r = some (.aHypLookup j) → hypLive T (.judg j)) := by
    intro r hr j
    cases hr with
    | judgToHyp _ j' hj' =>
        exact ⟨(fun h => by cases h; exact hj'), (fun h => by cases h)⟩
    | hypHit _ j' hj' =>
        exact ⟨(fun h => by cases h), (fun h => by cases h; exact hj')⟩
    | hypSkip _ j' _ hj' =>
        exact ⟨(fun h => by cases h), (fun h => by cases h; exact hj')⟩
    | infH _ inf _ hj' =>
        exact ⟨(fun h => by cases h; exact hj'), (fun h => by cases h)⟩
    | _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  refine ⟨fun j a hQ => (hUnif.2.2.1 j a hQ).trans (hCone.2.1 (k + 1) j a).symm,
    fun s t => ⟨fun hQ => ((hFoc s t).1 hQ).trans (hCone.2.2 k s t).1.symm,
      fun hQ => ((hFoc s t).2.2 hQ).trans (hCone.2.2 k s t).2.1.symm,
      fun hQ => (hUnif.2.1 s t hQ).trans (hCone.2.2 k s t).2.2.symm⟩,
    fun j hj => ⟨fun a g c => by classical unfold gJudgM; simp [hj],
      fun hMem => hj ((hNoHead (mem_compileHOGSLT_iff.mp hMem) j).1 rfl),
      fun hMem => hj ((hNoHead (mem_compileHOGSLT_iff.mp hMem) j).2 rfl)⟩⟩

end Soundness

end Compilation

/-! ## Section 5: Pillar 5 — `O(1)` Table-Driven Mismatch Collapse vs `O(N)` Per-Head Expansion -/

namespace TableCollapse

open GuardedBridge ReflectionSeparation Compilation

section CollapseTheorems

variable {Sg : HOSig} {Judg : Type}

local notation "TSig" => targetSig Sg Judg

attribute [local simp] instantiate_generator mkTAssign tmv top observe

-- Frame-lifted helpers for table-driven head dispatch
abbrev fHSym {F : Frame TSig} {Γ : Ctx TSig} (id : ℕ) : Term (signature TSig F.arity) Γ .head :=
  top (.hSym id) .nil
abbrev fAppHead {F : Frame TSig} {Γ : Ctx TSig}
    (h : Term (signature TSig F.arity) Γ .head) (v : Term (signature TSig F.arity) Γ .tm) :
    Term (signature TSig F.arity) Γ .tm :=
  top .tAppHead (.cons h (.cons v .nil))
abbrev fHeadEntry {F : Frame TSig} {Γ : Ctx TSig}
    (n : Term (signature TSig F.arity) Γ .tm) (h : Term (signature TSig F.arity) Γ .head) :
    Term (signature TSig F.arity) Γ .atom :=
  top .aHeadEntry (.cons n (.cons h .nil))
abbrev fDispatch {F : Frame TSig} {Γ : Ctx TSig}
    (a : Term (signature TSig F.arity) Γ .tm) (k : Term (signature TSig F.arity) Γ .cont1) :
    Term (signature TSig F.arity) Γ .atom :=
  top .aDispatch (.cons a (.cons k .nil))
abbrev fHitOut {F : Frame TSig} {Γ : Ctx TSig}
    (n v : Term (signature TSig F.arity) Γ .tm) : Term (signature TSig F.arity) Γ .atom :=
  top .aHitOut (.cons n (.cons v .nil))
abbrev fMissOut {F : Frame TSig} {Γ : Ctx TSig}
    (a : Term (signature TSig F.arity) Γ .tm) : Term (signature TSig F.arity) Γ .atom :=
  top .aMissOut (.cons a .nil)

mutual
private theorem mentionsMeta_includeTerm_false {F : Frame TSig} (v : F.Names) :
    ∀ {Δ : Ctx TSig} {s : TargetSrt} (t : Term TSig Δ s),
      ¬ MentionsMeta v (Rigid.includeTerm F.arity t)
  | _, _, .var _ => fun h => h
  | _, _, .op _ args => mentionsMetaArgs_includeArgs_false v args

private theorem mentionsMetaArgs_includeArgs_false {F : Frame TSig} (v : F.Names) :
    ∀ {as : List (List TargetSrt × TargetSrt)} {Δ : Ctx TSig} (args : Args TSig as Δ),
      ¬ MentionsMetaArgs v (Rigid.includeArgs F.arity args)
  | _, _, .nil => fun h => h
  | _, _, .cons hd tl => fun h =>
      h.elim (mentionsMeta_includeTerm_false v hd) (mentionsMetaArgs_includeArgs_false v tl)
end

mutual
private theorem instantiate_includeTerm_ground {I : Type} {ar : I → MetaArity TSig}
    (σ : Assignment ar Empty.elim) :
    ∀ {Δ : Ctx TSig} {s : TargetSrt} (t : Term TSig Δ s),
      instantiate σ (Rigid.includeTerm ar t) = Rigid.includeTerm Empty.elim t
  | _, _, .var _ => rfl
  | _, _, .op o args =>
      congrArg (Term.op (S := signature TSig Empty.elim) (.inl o))
        (instantiateArgs_includeArgs_ground σ args)

private theorem instantiateArgs_includeArgs_ground {I : Type} {ar : I → MetaArity TSig}
    (σ : Assignment ar Empty.elim) :
    ∀ {as : List (List TargetSrt × TargetSrt)} {Δ : Ctx TSig} (args : Args TSig as Δ),
      instantiateArgs σ (Rigid.includeArgs ar args) = Rigid.includeArgs Empty.elim args
  | _, _, .nil => rfl
  | _, _, .cons hd tl =>
      congrArg₂ Args.cons (instantiate_includeTerm_ground σ hd)
        (instantiateArgs_includeArgs_ground σ tl)
end

private theorem uninclude_eq_mkTAssign {F : Frame TSig}
    (hG : Assignment F.arity (ground TSig).arity) :
    hG = mkTAssign (fun v => unincludeTerm (hG v)) := by
  funext v
  exact (includeTerm_unincludeTerm (hG v)).symm

/-- **Table-driven `hit` rule (`O(1)` part 1 of 2)**:
`(take (dispatch $a $k)) (read (head $n $h)) (tell (= $a (@apply $h $v))) (make (hit $n $v))`. -/
def tableHitRule (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1)]
  let a := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let n := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let h := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let v := tmv (arities := ar) ⟨3, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨4, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fDispatch a k)],
      [observe (fHeadEntry n h)],
      [(observe a, observe (fAppHead h v))],
      [],
      [observe (fHitOut n v)]⟩
    collect := [] }

/-- **Table-driven `miss` rule (`O(1)` part 2 of 2)**:
`(take (dispatch $a $k)) (tell (= $a (@apply $h $v))) (absent (head $n $h)) (make (miss $a))`.
Here `$n` (var 4) is check-only (not an `InfoVar`), so `Check.predicate .none` universally
forbids ANY stored `(head $n $h)` entry matching `$h` in the multiset space! -/
def tableMissRule (Γ : Ctx TSig) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1), (Γ, .tm)]
  let a := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let h := tmv (arities := ar) ⟨1, by simp [ar]⟩
  let v := tmv (arities := ar) ⟨2, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨3, by simp [ar]⟩
  let n := tmv (arities := ar) ⟨4, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fDispatch a k)],
      [],
      [(observe a, observe (fAppHead h v))],
      [.predicate .none (observe (fHeadEntry n h))],
      [observe (fMissOut a)]⟩
    collect := [] }

/-- The `O(1)` table-driven dispatch rule list (ALWAYS length 2, regardless of signature size `N`!). -/
def tableProgramList (Γ : Ctx TSig) : List (Rule (Terms TSig)) :=
  [tableHitRule Γ, tableMissRule Γ]

/-- The `O(1)` table-driven `RuleSyntax.Program`. -/
def tableProgram (Γ : Ctx TSig) : RuleSyntax.Program (Terms TSig) :=
  Program.ofList (tableProgramList Γ)

/-- Stored table atoms `(head $n $h)` for all handled heads `handled : List (ℕ × Term TSig Γ .tm)`. -/
def tableAtoms (Γ : Ctx TSig) (handled : List (ℕ × Term TSig Γ .tm)) :
    List (ScopedAtom TSig .atom) :=
  handled.map fun p => ⟨Γ, gHeadEntry p.2 (gHSym p.1)⟩

/-- Per-head `hit` rule for head `id` with tag `tag` (part of the `O(N)` expansion). -/
def perHeadHitRule (Γ : Ctx TSig) (id : ℕ) (tag : Term TSig Γ .tm) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
  let v := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨1, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fDispatch (fAppHead (fHSym id) v) k)],
      [], [], [],
      [observe (fHitOut (Rigid.includeTerm (tFrameOf ar).arity tag) v)]⟩
    collect := [] }

/-- Per-head `miss` rule for unhandled head `id` (part of the `O(N)` expansion). -/
def perHeadMissRule (Γ : Ctx TSig) (id : ℕ) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
  let v := tmv (arities := ar) ⟨0, by simp [ar]⟩
  let k := tmv (arities := ar) ⟨1, by simp [ar]⟩
  { locals := tFrameOf ar
    body := ⟨[observe (fDispatch (fAppHead (fHSym id) v) k)],
      [], [], [],
      [observe (fMissOut (fAppHead (fHSym id) v))]⟩
    collect := [] }

/-- The `O(N)` per-head expansion rule list (`handled.length + missIds.length` rules). -/
def perHeadProgramList (Γ : Ctx TSig) (handled : List (ℕ × Term TSig Γ .tm))
    (missIds : List ℕ) : List (Rule (Terms TSig)) :=
  handled.map (fun p => perHeadHitRule Γ p.1 p.2) ++ missIds.map (perHeadMissRule Γ)

/-- The `O(N)` per-head expansion `RuleSyntax.Program`. -/
def perHeadProgram (Γ : Ctx TSig) (handled : List (ℕ × Term TSig Γ .tm))
    (missIds : List ℕ) : RuleSyntax.Program (Terms TSig) :=
  Program.ofList (perHeadProgramList Γ handled missIds)

theorem tableProgramList_length (Γ : Ctx TSig) :
    (tableProgramList (Sg := Sg) (Judg := Judg) Γ).length = 2 := rfl

theorem perHeadProgramList_length (Γ : Ctx TSig)
    (handled : List (ℕ × Term TSig Γ .tm)) (missIds : List ℕ) :
    (perHeadProgramList Γ handled missIds).length = handled.length + missIds.length := by
  simp [perHeadProgramList]

/-- Metavariable 4 (`$n`) of `tableMissRule` is strictly check-only (NOT an `InfoVar`),
so `Check.predicate .none` universally quantifies over all tags `$n`. -/
theorem tableMissRule_var4_not_info (Γ : Ctx TSig) :
    ¬ InfoVar (tableMissRule (Sg := Sg) (Judg := Judg) Γ) ⟨4, by simp⟩ := by
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1), (Γ, .tm)]
  rintro (⟨obs, hObs, hMent⟩ | ⟨e, hE, hMent⟩)
  · have hObs' : obs ∈ [observe (fDispatch (tmv (arities := ar) ⟨0, by simp [ar]⟩)
        (tmv (arities := ar) ⟨3, by simp [ar]⟩))] := hObs
    obtain rfl := List.mem_singleton.mp hObs'
    change MentionsMeta (F := tFrameOf ar) ⟨4, by simp [ar]⟩
      (fDispatch (tmv (arities := ar) ⟨0, by simp [ar]⟩) (tmv (arities := ar) ⟨3, by simp [ar]⟩)) at hMent
    rcases hMent with h0 | h3 | hNil
    · have := (mentionsMeta_generator_iff _ _).mp h0; cases this
    · have := (mentionsMeta_generator_iff _ _).mp h3; cases this
    · exact hNil
  · have hE' : e ∈ [(observe (tmv (arities := ar) ⟨0, by simp [ar]⟩),
        observe (fAppHead (tmv (arities := ar) ⟨1, by simp [ar]⟩) (tmv (arities := ar) ⟨2, by simp [ar]⟩)))] := hE
    obtain rfl := List.mem_singleton.mp hE'
    change MentionsMeta (F := tFrameOf ar) ⟨4, by simp [ar]⟩
      (fAppHead (tmv (arities := ar) ⟨1, by simp [ar]⟩) (tmv (arities := ar) ⟨2, by simp [ar]⟩)) at hMent
    rcases hMent with h1 | h2 | hNil
    · have := (mentionsMeta_generator_iff _ _).mp h1; cases this
    · have := (mentionsMeta_generator_iff _ _).mp h2; cases this
    · exact hNil

theorem tableHitRule_wf (Γ : Ctx TSig) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom (tableHitRule (Sg := Sg) (Judg := Judg) Γ) := by
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1)]
  let oTake : Terms TSig (tFrameOf ar) :=
    observe (fDispatch (tmv (arities := ar) ⟨0, by simp [ar]⟩) (tmv (arities := ar) ⟨4, by simp [ar]⟩))
  let oRead : Terms TSig (tFrameOf ar) :=
    observe (fHeadEntry (tmv (arities := ar) ⟨1, by simp [ar]⟩) (tmv (arities := ar) ⟨2, by simp [ar]⟩))
  let eTell : Equation (Terms TSig (tFrameOf ar)) :=
    (observe (tmv (arities := ar) ⟨0, by simp [ar]⟩),
     observe (fAppHead (tmv (arities := ar) ⟨2, by simp [ar]⟩) (tmv (arities := ar) ⟨3, by simp [ar]⟩)))
  have hInfo : ∀ v : (tableHitRule (Sg := Sg) (Judg := Judg) Γ).locals.Names,
      InfoVar (tableHitRule Γ) v := by
    intro ⟨k, hk⟩
    have hk' : k < 5 := by simpa [tableHitRule] using hk
    match k with
    | 0 =>
        refine .inl ⟨oTake, List.mem_cons_self, ?_⟩
        exact Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl)
    | 1 =>
        refine .inl ⟨oRead, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        exact Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl)
    | 2 =>
        refine .inl ⟨oRead, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        exact Or.inr (Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
    | 3 =>
        refine .inr ⟨eTell, List.mem_cons_self, ?_⟩
        exact Or.inr (Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
    | 4 =>
        refine .inl ⟨oTake, List.mem_cons_self, ?_⟩
        exact Or.inr (Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
    | k + 5 => omega
  refine ⟨rfl, by simp [tableHitRule], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp (show obs ∈ [oTake] from hMem)
    exact ⟨Γ, fDispatch (tmv (arities := ar) ⟨0, by simp [ar]⟩) (tmv (arities := ar) ⟨4, by simp [ar]⟩), rfl,
      .op (S := TSig) .aDispatch (.cons (.gen _) (.cons (.gen _) .nil))⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp (show obs ∈ [oRead] from hMem)
    exact ⟨Γ, fHeadEntry (tmv (arities := ar) ⟨1, by simp [ar]⟩) (tmv (arities := ar) ⟨2, by simp [ar]⟩), rfl,
      .op (S := TSig) .aHeadEntry (.cons (.gen _) (.cons (.gen _) .nil))⟩
  · intro e hMem
    obtain rfl := List.mem_singleton.mp (show e ∈ [eTell] from hMem)
    refine ⟨Γ, .tm, tmv (arities := ar) ⟨0, by simp [ar]⟩,
      fAppHead (tmv (arities := ar) ⟨2, by simp [ar]⟩) (tmv (arities := ar) ⟨3, by simp [ar]⟩), rfl, ?_, ?_⟩
    · intro v hv
      have hv0 : v = ⟨0, by simp⟩ := (mentionsMeta_generator_iff _ _).mp hv
      subst hv0
      refine ⟨oTake, List.mem_cons_self, ?_⟩
      exact Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl)
    · exact .op (S := TSig) .tAppHead (.cons (.gen _) (.cons (.gen _) .nil))
  · intro c hMem; exact nomatch hMem
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp
      (show obs ∈ [observe (fHitOut (tmv (arities := ar) ⟨1, by simp [ar]⟩) (tmv (arities := ar) ⟨3, by simp [ar]⟩))] from hMem)
    exact ⟨Γ, fHitOut (tmv (arities := ar) ⟨1, by simp [ar]⟩) (tmv (arities := ar) ⟨3, by simp [ar]⟩), rfl,
      fun v _ => hInfo v⟩
  · intro v hNot; exact absurd (hInfo v) hNot

theorem tableMissRule_wf (Γ : Ctx TSig) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom (tableMissRule (Sg := Sg) (Judg := Judg) Γ) := by
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1), (Γ, .tm)]
  let oTake : Terms TSig (tFrameOf ar) :=
    observe (fDispatch (tmv (arities := ar) ⟨0, by simp [ar]⟩) (tmv (arities := ar) ⟨3, by simp [ar]⟩))
  let eTell : Equation (Terms TSig (tFrameOf ar)) :=
    (observe (tmv (arities := ar) ⟨0, by simp [ar]⟩),
     observe (fAppHead (tmv (arities := ar) ⟨1, by simp [ar]⟩) (tmv (arities := ar) ⟨2, by simp [ar]⟩)))
  have hInfo03 : ∀ v : (tableMissRule (Sg := Sg) (Judg := Judg) Γ).locals.Names,
      v.1 < 4 → InfoVar (tableMissRule Γ) v := by
    intro ⟨k, hk⟩ hlt
    dsimp only at hlt
    match k with
    | 0 =>
        refine .inl ⟨oTake, List.mem_cons_self, ?_⟩
        exact Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl)
    | 1 =>
        refine .inr ⟨eTell, List.mem_cons_self, ?_⟩
        exact Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl)
    | 2 =>
        refine .inr ⟨eTell, List.mem_cons_self, ?_⟩
        exact Or.inr (Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
    | 3 =>
        refine .inl ⟨oTake, List.mem_cons_self, ?_⟩
        exact Or.inr (Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
    | k + 4 => omega
  refine ⟨rfl, by simp [tableMissRule], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp (show obs ∈ [oTake] from hMem)
    exact ⟨Γ, fDispatch (tmv (arities := ar) ⟨0, by simp [ar]⟩) (tmv (arities := ar) ⟨3, by simp [ar]⟩), rfl,
      .op (S := TSig) .aDispatch (.cons (.gen _) (.cons (.gen _) .nil))⟩
  · intro obs hMem; exact nomatch hMem
  · intro e hMem
    obtain rfl := List.mem_singleton.mp (show e ∈ [eTell] from hMem)
    refine ⟨Γ, .tm, tmv (arities := ar) ⟨0, by simp [ar]⟩,
      fAppHead (tmv (arities := ar) ⟨1, by simp [ar]⟩) (tmv (arities := ar) ⟨2, by simp [ar]⟩), rfl, ?_, ?_⟩
    · intro v hv
      have hv0 : v = ⟨0, by simp⟩ := (mentionsMeta_generator_iff _ _).mp hv
      subst hv0
      refine ⟨oTake, List.mem_cons_self, ?_⟩
      exact Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl)
    · exact .op (S := TSig) .tAppHead (.cons (.gen _) (.cons (.gen _) .nil))
  · intro c hMem
    obtain rfl := List.mem_singleton.mp
      (show c ∈ [.predicate .none (observe (fHeadEntry (tmv (arities := ar) ⟨4, by simp [ar]⟩)
        (tmv (arities := ar) ⟨1, by simp [ar]⟩)))] from hMem)
    exact .inr ⟨Γ, fHeadEntry (tmv (arities := ar) ⟨4, by simp [ar]⟩) (tmv (arities := ar) ⟨1, by simp [ar]⟩), rfl,
      .op (S := TSig) .aHeadEntry (.cons (.gen _) (.cons (.gen _) .nil))⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp
      (show obs ∈ [observe (fMissOut (tmv (arities := ar) ⟨0, by simp [ar]⟩))] from hMem)
    refine ⟨Γ, fMissOut (tmv (arities := ar) ⟨0, by simp [ar]⟩), rfl, fun v hv => ?_⟩
    rcases hv with h0 | hNil
    · have hv0 : v = ⟨0, by simp⟩ := (mentionsMeta_generator_iff _ _).mp h0
      subst hv0
      exact hInfo03 ⟨0, by simp⟩ (by simp)
    · exact hNil.elim
  · intro v hNot
    have hv4 : v.1 = 4 := by
      have hLt : v.1 < 5 := by simpa [tableMissRule] using v.2
      by_contra hNe
      exact hNot (hInfo03 v (by omega))
    have hvEq : v = ⟨4, by simp⟩ := Fin.ext hv4
    subst hvEq
    exact ⟨gCNil⟩

theorem tableProgram_wf (Γ : Ctx TSig) :
    ∀ r ∈ tableProgram (Sg := Sg) (Judg := Judg) Γ, GuardedWellFormedRule (S := TSig) TargetSrt.atom r := by
  intro r hr
  simp only [tableProgram, tableProgramList, Program.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact tableHitRule_wf Γ
  · exact tableMissRule_wf Γ

theorem perHeadHitRule_wf (Γ : Ctx TSig) (id : ℕ) (tag : Term TSig Γ .tm) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom (perHeadHitRule Γ id tag) := by
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
  let oTake : Terms TSig (tFrameOf ar) :=
    observe (fDispatch (fAppHead (fHSym id) (tmv (arities := ar) ⟨0, by simp [ar]⟩))
      (tmv (arities := ar) ⟨1, by simp [ar]⟩))
  have hInfo : ∀ v : (perHeadHitRule Γ id tag).locals.Names, InfoVar (perHeadHitRule Γ id tag) v := by
    intro ⟨k, hk⟩
    have hk' : k < 2 := by simpa [perHeadHitRule] using hk
    match k with
    | 0 =>
        refine .inl ⟨oTake, List.mem_cons_self, ?_⟩
        exact Or.inl (Or.inr (Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
    | 1 =>
        refine .inl ⟨oTake, List.mem_cons_self, ?_⟩
        exact Or.inr (Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
    | k + 2 => omega
  refine ⟨rfl, by simp [perHeadHitRule], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp (show obs ∈ [oTake] from hMem)
    exact ⟨Γ, fDispatch (fAppHead (fHSym id) (tmv (arities := ar) ⟨0, by simp [ar]⟩))
      (tmv (arities := ar) ⟨1, by simp [ar]⟩), rfl,
      .op (S := TSig) .aDispatch (.cons (.op (S := TSig) .tAppHead (.cons (.op (S := TSig) (.hSym id) .nil) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))⟩
  · intro obs hMem; exact nomatch hMem
  · intro e hMem; exact nomatch hMem
  · intro c hMem; exact nomatch hMem
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp
      (show obs ∈ [observe (fHitOut (Rigid.includeTerm (tFrameOf ar).arity tag) (tmv (arities := ar) ⟨0, by simp [ar]⟩))] from hMem)
    exact ⟨Γ, fHitOut (Rigid.includeTerm (tFrameOf ar).arity tag) (tmv (arities := ar) ⟨0, by simp [ar]⟩), rfl,
      fun v _ => hInfo v⟩
  · intro v hNot; exact absurd (hInfo v) hNot

theorem perHeadMissRule_wf (Γ : Ctx TSig) (id : ℕ) :
    GuardedWellFormedRule (S := TSig) TargetSrt.atom (perHeadMissRule (Sg := Sg) (Judg := Judg) Γ id) := by
  let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .cont1)]
  let oTake : Terms TSig (tFrameOf ar) :=
    observe (fDispatch (fAppHead (fHSym id) (tmv (arities := ar) ⟨0, by simp [ar]⟩))
      (tmv (arities := ar) ⟨1, by simp [ar]⟩))
  have hInfo : ∀ v : (perHeadMissRule (Sg := Sg) (Judg := Judg) Γ id).locals.Names,
      InfoVar (perHeadMissRule Γ id) v := by
    intro ⟨k, hk⟩
    have hk' : k < 2 := by simpa [perHeadMissRule] using hk
    match k with
    | 0 =>
        refine .inl ⟨oTake, List.mem_cons_self, ?_⟩
        exact Or.inl (Or.inr (Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
    | 1 =>
        refine .inl ⟨oTake, List.mem_cons_self, ?_⟩
        exact Or.inr (Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl))
    | k + 2 => omega
  refine ⟨rfl, by simp [perHeadMissRule], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp (show obs ∈ [oTake] from hMem)
    exact ⟨Γ, fDispatch (fAppHead (fHSym id) (tmv (arities := ar) ⟨0, by simp [ar]⟩))
      (tmv (arities := ar) ⟨1, by simp [ar]⟩), rfl,
      .op (S := TSig) .aDispatch (.cons (.op (S := TSig) .tAppHead (.cons (.op (S := TSig) (.hSym id) .nil) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))⟩
  · intro obs hMem; exact nomatch hMem
  · intro e hMem; exact nomatch hMem
  · intro c hMem; exact nomatch hMem
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp
      (show obs ∈ [observe (fMissOut (fAppHead (fHSym id) (tmv (arities := ar) ⟨0, by simp [ar]⟩)))] from hMem)
    exact ⟨Γ, fMissOut (fAppHead (fHSym id) (tmv (arities := ar) ⟨0, by simp [ar]⟩)), rfl,
      fun v _ => hInfo v⟩
  · intro v hNot; exact absurd (hInfo v) hNot

theorem perHeadProgram_wf (Γ : Ctx TSig) (handled : List (ℕ × Term TSig Γ .tm)) (missIds : List ℕ) :
    ∀ r ∈ perHeadProgram Γ handled missIds, GuardedWellFormedRule (S := TSig) TargetSrt.atom r := by
  intro r hr
  simp only [perHeadProgram, perHeadProgramList, Program.mem_ofList, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨⟨id, tag⟩, _, rfl⟩ | ⟨id, _, rfl⟩
  · exact perHeadHitRule_wf Γ id tag
  · exact perHeadMissRule_wf Γ id

/-- Exact 1-step characterization of the `O(1)` 2-rule table program on `(tableAtoms + dispatch)`. -/
theorem table_mstep_iff (Γ : Ctx TSig) (handled : List (ℕ × Term TSig Γ .tm))
    (id : ℕ) (v : Term TSig Γ .tm) (k : Term TSig Γ .cont1) (out : Term TSig Γ .atom) :
    GuardedMultisetStep TargetSrt.atom (tableProgram Γ)
        (Multiset.ofList (tableAtoms Γ handled) + {⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩})
        (Multiset.ofList (tableAtoms Γ handled) + {⟨Γ, out⟩}) ↔
      (∃ tag, (id, tag) ∈ handled ∧ out = gHitOut tag v) ∨
      ((∀ tag, (id, tag) ∉ handled) ∧ out = gMissOut (gAppHead (gHSym id) v)) := by
  classical
  let Bg : Multiset (ScopedAtom TSig .atom) := Multiset.ofList (tableAtoms Γ handled)
  let disp : ScopedAtom TSig .atom := ⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩
  have hBgHead : ∀ x ∈ Bg, ∃ p ∈ handled, x = ⟨Γ, gHeadEntry p.2 (gHSym p.1)⟩ := by
    intro x hx
    simp only [Bg, tableAtoms, Multiset.mem_coe, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  constructor
  · rintro ⟨r, hr, taken, read, made, ⟨hG, hTake, hRead, hTell, hChecks, hProd⟩, hLe, hEqM'⟩
    simp only [tableProgram, tableProgramList, Program.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · -- `tableHitRule` fired
      cases taken with
      | nil => simp [tableHitRule] at hTake
      | cons t1 trest =>
          cases trest with
          | cons _ _ => simp [tableHitRule] at hTake
          | nil =>
              cases read with
              | nil => simp [tableHitRule] at hRead
              | cons r1 rrest =>
                  cases rrest with
                  | cons _ _ => simp [tableHitRule] at hRead
                  | nil =>
                      cases made with
                      | nil => simp [tableHitRule] at hProd
                      | cons m1 mrest =>
                          cases mrest with
                          | cons _ _ => simp [tableHitRule] at hProd
                          | nil =>
                              let assign := fun i => unincludeTerm (hG i)
                              rw [show hG = mkTAssign assign from uninclude_eq_mkTAssign hG] at hTake hRead hTell hProd
                              have ht1Mem : t1 ∈ Bg + {disp} := Multiset.mem_of_le hLe (by simp)
                              have ht1Eq : t1 = disp := by
                                rcases Multiset.mem_add.mp ht1Mem with hIn | hSing
                                · obtain ⟨p, _, rfl⟩ := hBgHead t1 hIn
                                  have h1 := (List.cons.inj hTake).1
                                  have hT := observe_injective h1
                                  cases hT
                                · exact Multiset.mem_singleton.mp hSing
                              subst ht1Eq
                              have hr1Mem : r1 ∈ Bg + {disp} := Multiset.mem_of_le hLe (by simp)
                              have hr1In : r1 ∈ Bg := by
                                rcases Multiset.mem_add.mp hr1Mem with hIn | hSing
                                · exact hIn
                                · have hEqD := Multiset.mem_singleton.mp hSing
                                  subst hEqD
                                  have h1 := (List.cons.inj hRead).1
                                  have hT := observe_injective h1
                                  cases hT
                              obtain ⟨⟨id', tag⟩, hInH, rfl⟩ := hBgHead r1 hr1In
                              have hTakeT : instantiate (mkTAssign assign)
                                  (fDispatch (tmv (arities := [(Γ, .tm), (Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1)]) ⟨0, by simp⟩)
                                    (tmv ⟨4, by simp⟩)) =
                                  Rigid.includeTerm (ground TSig).arity (gDispatch (gAppHead (gHSym id) v) k) :=
                                observe_injective (List.cons.inj hTake).1
                              have hA0 : assign ⟨0, by simp⟩ = gAppHead (gHSym id) v :=
                                Rigid.include_injective _ _ _ (by
                                  simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                                    tableHitRule, gDispatch, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
                                    using (Args.cons.inj (eq_of_heq (Term.op.inj hTakeT).2)).1)
                              have hReadT : instantiate (mkTAssign assign)
                                  (fHeadEntry (tmv (arities := [(Γ, .tm), (Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1)]) ⟨1, by simp⟩)
                                    (tmv ⟨2, by simp⟩)) =
                                  Rigid.includeTerm (ground TSig).arity (gHeadEntry tag (gHSym id')) :=
                                observe_injective (List.cons.inj hRead).1
                              have hRArgs := Args.cons.inj (eq_of_heq (Term.op.inj hReadT).2)
                              have hA1 : assign ⟨1, by simp⟩ = tag :=
                                Rigid.include_injective _ _ _ (by
                                  simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                                    tableHitRule, instantiate, instantiateArgs] using hRArgs.1)
                              have hA2 : assign ⟨2, by simp⟩ = gHSym id' :=
                                Rigid.include_injective _ _ _ (by
                                  simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                                    tableHitRule, instantiate, instantiateArgs] using (Args.cons.inj hRArgs.2).1)
                              have hTel := hTell _ List.mem_cons_self
                              have hTelT : Rigid.includeTerm (ground TSig).arity (gAppHead (gHSym id) v) =
                                  Rigid.includeTerm (ground TSig).arity (gAppHead (gHSym id') (assign ⟨3, by simp⟩)) :=
                                observe_injective (by
                                  simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                                    tableHitRule, gAppHead, hA0, hA2, instantiateObservation, instantiate,
                                    instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hTel)
                              have hAppEq : gAppHead (gHSym id) v = gAppHead (gHSym id') (assign ⟨3, by simp⟩) :=
                                Rigid.include_injective _ _ _ hTelT
                              have hAppArgs := Args.cons.inj (eq_of_heq (Term.op.inj hAppEq).2)
                              have hIdEq : id' = id := (TargetOp.hSym.inj (Term.op.inj hAppArgs.1).1).symm
                              subst id'
                              have hA3 : assign ⟨3, by simp⟩ = v := (Args.cons.inj hAppArgs.2).1.symm
                              have hM1Eq : m1 = ⟨Γ, gHitOut tag v⟩ := by
                                apply scopedLabel_injective (ground TSig)
                                change scopedLabel (ground TSig) m1 = _
                                rw [← (List.cons.inj hProd).1]
                                simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                                  tableHitRule, scopedLabel, label, gHitOut, hA1, hA3,
                                  instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
                              subst hM1Eq
                              have hSingEq : ({⟨Γ, out⟩} : Multiset (ScopedAtom TSig .atom)) = {⟨Γ, gHitOut tag v⟩} :=
                                add_left_cancel (a := Bg) (by simpa [Bg, disp] using hEqM')
                              have hOutEq : out = gHitOut tag v :=
                                eq_of_heq (Sigma.mk.inj (Multiset.singleton_inj.mp hSingEq)).2
                              exact .inl ⟨tag, hInH, hOutEq⟩
    · -- `tableMissRule` fired
      cases taken with
      | nil => simp [tableMissRule] at hTake
      | cons t1 trest =>
          cases trest with
          | cons _ _ => simp [tableMissRule] at hTake
          | nil =>
              cases made with
              | nil => simp [tableMissRule] at hProd
              | cons m1 mrest =>
                  cases mrest with
                  | cons _ _ => simp [tableMissRule] at hProd
                  | nil =>
                      let assign := fun i => unincludeTerm (hG i)
                      rw [show hG = mkTAssign assign from uninclude_eq_mkTAssign hG] at hTake hTell hChecks hProd
                      have ht1Mem : t1 ∈ Bg + {disp} := Multiset.mem_of_le hLe (by simp)
                      have ht1Eq : t1 = disp := by
                        rcases Multiset.mem_add.mp ht1Mem with hIn | hSing
                        · obtain ⟨p, _, rfl⟩ := hBgHead t1 hIn
                          have h1 := (List.cons.inj hTake).1
                          have hT := observe_injective h1
                          cases hT
                        · exact Multiset.mem_singleton.mp hSing
                      subst ht1Eq
                      have hTakeT : instantiate (mkTAssign assign)
                          (fDispatch (tmv (arities := [(Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1), (Γ, .tm)]) ⟨0, by simp⟩)
                            (tmv ⟨3, by simp⟩)) =
                          Rigid.includeTerm (ground TSig).arity (gDispatch (gAppHead (gHSym id) v) k) :=
                        observe_injective (List.cons.inj hTake).1
                      have hA0 : assign ⟨0, by simp⟩ = gAppHead (gHSym id) v :=
                        Rigid.include_injective _ _ _ (by
                          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                            tableMissRule, gDispatch, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
                            using (Args.cons.inj (eq_of_heq (Term.op.inj hTakeT).2)).1)
                      have hTel := hTell _ List.mem_cons_self
                      have hTelT : Rigid.includeTerm (ground TSig).arity (gAppHead (gHSym id) v) =
                          Rigid.includeTerm (ground TSig).arity (gAppHead (assign ⟨1, by simp⟩) (assign ⟨2, by simp⟩)) :=
                        observe_injective (by
                          simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                            tableMissRule, gAppHead, hA0, instantiateObservation, instantiate,
                            instantiateArgs, Rigid.includeTerm, Rigid.includeArgs] using hTel)
                      have hAppEq : gAppHead (gHSym id) v = gAppHead (assign ⟨1, by simp⟩) (assign ⟨2, by simp⟩) :=
                        Rigid.include_injective _ _ _ hTelT
                      have hA1 : assign ⟨1, by simp⟩ = gHSym id :=
                        (Args.cons.inj (eq_of_heq (Term.op.inj hAppEq).2)).1.symm
                      have hNoHandled : ∀ tag, (id, tag) ∉ handled := by
                        intro tag hInH
                        have hChk := hChecks _ List.mem_cons_self
                        let assignExt : (i : (tableMissRule (Sg := Sg) (Judg := Judg) Γ).locals.Names) →
                            Term TSig ((tableMissRule Γ).locals.arity i).1 ((tableMissRule Γ).locals.arity i).2 :=
                          fun | ⟨0, h⟩ => assign ⟨0, h⟩
                              | ⟨1, h⟩ => assign ⟨1, h⟩
                              | ⟨2, h⟩ => assign ⟨2, h⟩
                              | ⟨3, h⟩ => assign ⟨3, h⟩
                              | ⟨4, _⟩ => tag
                        have hAgree : ∀ i, InfoVar (tableMissRule Γ) i →
                            mkTAssign assignExt i = mkTAssign assign i := by
                          intro ⟨k', hk'⟩ hInf
                          have hLt : k' < 5 := by simpa [tableMissRule] using hk'
                          match k' with
                          | 0 | 1 | 2 | 3 => rfl
                          | 4 => exact absurd hInf (tableMissRule_var4_not_info Γ)
                          | k' + 5 => omega
                        have hAtomMem : (⟨Γ, gHeadEntry tag (gHSym id)⟩ : ScopedAtom TSig .atom) ∈ Bg + {disp} :=
                          Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr
                            (List.mem_map.mpr ⟨(id, tag), hInH, rfl⟩)))
                        refine hChk (mkTAssign assignExt) hAgree ⟨Γ, gHeadEntry tag (gHSym id)⟩ hAtomMem ?_
                        have hExt4 : assignExt ⟨4, by simp⟩ = tag := rfl
                        have hExt1 : assignExt ⟨1, by simp⟩ = gHSym id := hA1
                        simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                          tableMissRule, scopedLabel, label, gHeadEntry, hExt4, hExt1,
                          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
                      have hM1Eq : m1 = ⟨Γ, gMissOut (gAppHead (gHSym id) v)⟩ := by
                        apply scopedLabel_injective (ground TSig)
                        change scopedLabel (ground TSig) m1 = _
                        rw [← (List.cons.inj hProd).1]
                        simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                          tableMissRule, scopedLabel, label, gMissOut, hA0,
                          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
                      subst hM1Eq
                      have hSingEq : ({⟨Γ, out⟩} : Multiset (ScopedAtom TSig .atom)) =
                          {⟨Γ, gMissOut (gAppHead (gHSym id) v)⟩} :=
                        add_left_cancel (a := Bg) (by simpa [Bg, disp] using hEqM')
                      have hOutEq : out = gMissOut (gAppHead (gHSym id) v) :=
                        eq_of_heq (Sigma.mk.inj (Multiset.singleton_inj.mp hSingEq)).2
                      exact .inr ⟨hNoHandled, hOutEq⟩
  · rintro (⟨tag, hInH, rfl⟩ | ⟨hNoHandled, rfl⟩)
    · -- Fire `tableHitRule`
      let assign : (i : (tableHitRule (Sg := Sg) (Judg := Judg) Γ).locals.Names) →
          Term TSig ((tableHitRule Γ).locals.arity i).1 ((tableHitRule Γ).locals.arity i).2 :=
        fun | ⟨0, _⟩ => gAppHead (gHSym id) v
            | ⟨1, _⟩ => tag
            | ⟨2, _⟩ => gHSym id
            | ⟨3, _⟩ => v
            | ⟨4, _⟩ => k
      refine ⟨tableHitRule Γ, by simp [tableProgram, tableProgramList],
        [disp], [⟨Γ, gHeadEntry tag (gHSym id)⟩], [⟨Γ, gHitOut tag v⟩],
        ⟨mkTAssign assign, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          tableHitRule, disp, assign, scopedLabel, label, gDispatch,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
      · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          tableHitRule, assign, scopedLabel, label, gHeadEntry,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
      · intro e he
        dsimp only [tableHitRule] at he
        obtain rfl := List.mem_singleton.mp he
        simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          tableHitRule, assign, gAppHead,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
      · intro c hc; exact nomatch hc
      · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          tableHitRule, assign, scopedLabel, label, gHitOut,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
      · have hMemBg : (⟨Γ, gHeadEntry tag (gHSym id)⟩ : ScopedAtom TSig .atom) ∈ Bg :=
          Multiset.mem_coe.mpr (List.mem_map.mpr ⟨(id, tag), hInH, rfl⟩)
        have hLeBg : ({⟨Γ, gHeadEntry tag (gHSym id)⟩} : Multiset (ScopedAtom TSig .atom)) ≤ Bg :=
          Multiset.singleton_le.mpr hMemBg
        calc Multiset.ofList [disp] + Multiset.ofList [⟨Γ, gHeadEntry tag (gHSym id)⟩]
            = {⟨Γ, gHeadEntry tag (gHSym id)⟩} + {disp} := add_comm _ _
          _ ≤ Bg + {disp} := add_le_add hLeBg le_rfl
      · simp [disp]
    · -- Fire `tableMissRule`
      let assign : (i : (tableMissRule (Sg := Sg) (Judg := Judg) Γ).locals.Names) →
          Term TSig ((tableMissRule Γ).locals.arity i).1 ((tableMissRule Γ).locals.arity i).2 :=
        fun | ⟨0, _⟩ => gAppHead (gHSym id) v
            | ⟨1, _⟩ => gHSym id
            | ⟨2, _⟩ => v
            | ⟨3, _⟩ => k
            | ⟨4, _⟩ => gCNil
      refine ⟨tableMissRule Γ, by simp [tableProgram, tableProgramList],
        [disp], [], [⟨Γ, gMissOut (gAppHead (gHSym id) v)⟩],
        ⟨mkTAssign assign, ?_, rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          tableMissRule, disp, assign, scopedLabel, label, gDispatch,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
      · intro e he
        dsimp only [tableMissRule] at he
        obtain rfl := List.mem_singleton.mp he
        simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          tableMissRule, assign, gAppHead,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
      · intro c hc
        dsimp only [tableMissRule] at hc
        obtain rfl := List.mem_singleton.mp hc
        intro hExt hAgree m hm hEq
        have hInf1 : InfoVar (tableMissRule Γ) ⟨1, by simp⟩ := by
          let ar : List (MetaArity TSig) := [(Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1), (Γ, .tm)]
          refine .inr ⟨(observe (tmv (arities := ar) ⟨0, by simp [ar]⟩),
            observe (fAppHead (tmv (arities := ar) ⟨1, by simp [ar]⟩) (tmv (arities := ar) ⟨2, by simp [ar]⟩))),
            List.mem_cons_self, ?_⟩
          exact Or.inl ((mentionsMeta_generator_iff _ _).mpr rfl)
        have hExt1 : hExt ⟨1, by simp⟩ = Rigid.includeTerm (ground TSig).arity (gHSym id) :=
          hAgree _ hInf1
        rcases Multiset.mem_add.mp hm with hInBg | hSing
        · obtain ⟨⟨id', tag'⟩, hInH, rfl⟩ := hBgHead m hInBg
          have hT := observe_injective hEq
          have hIdEq : gHSym (Sg := Sg) (Judg := Judg) (Γ := Γ) id = gHSym id' := by
            have hArgs := Args.cons.inj (eq_of_heq (Term.op.inj hT).2)
            have h1 := (Args.cons.inj hArgs.2).1
            have hGen : instantiate hExt (tmv (arities := [(Γ, .tm), (Γ, .head), (Γ, .tm), (Γ, .cont1), (Γ, .tm)]) ⟨1, by simp⟩) =
                hExt ⟨1, by simp⟩ := instantiate_generator hExt ⟨1, by simp⟩
            have hHd : Rigid.includeTerm (ground TSig).arity (gHSym (Sg := Sg) (Judg := Judg) (Γ := Γ) id) =
                Rigid.includeTerm (ground TSig).arity (gHSym (Sg := Sg) (Judg := Judg) (Γ := Γ) id') :=
              hExt1.symm.trans (hGen.symm.trans h1)
            exact Rigid.include_injective _ _ _ hHd
          have hEqN : id' = id := (TargetOp.hSym.inj (Term.op.inj hIdEq).1).symm
          subst id'
          exact hNoHandled tag' hInH
        · have hEqD := Multiset.mem_singleton.mp hSing
          subst hEqD
          have hT := observe_injective hEq
          cases hT
      · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          tableMissRule, assign, scopedLabel, label, gMissOut,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
      · simp [disp]
      · simp [disp]

/-- Exact 1-step characterization of the `O(N)` per-head expansion program. -/
theorem perHead_mstep_iff (Γ : Ctx TSig) (handled : List (ℕ × Term TSig Γ .tm))
    (missIds : List ℕ) (id : ℕ) (v : Term TSig Γ .tm) (k : Term TSig Γ .cont1)
    (out : Term TSig Γ .atom) :
    GuardedMultisetStep TargetSrt.atom (perHeadProgram Γ handled missIds)
        {⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩} {⟨Γ, out⟩} ↔
      (∃ tag, (id, tag) ∈ handled ∧ out = gHitOut tag v) ∨
      (id ∈ missIds ∧ out = gMissOut (gAppHead (gHSym id) v)) := by
  let disp : ScopedAtom TSig .atom := ⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩
  constructor
  · rintro ⟨r, hr, taken, read, made, ⟨hG, hTake, _, _, _, hProd⟩, hLe, hEqM'⟩
    simp only [perHeadProgram, perHeadProgramList, Program.mem_ofList, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨⟨id', tag⟩, hInH, rfl⟩ | ⟨id', hInM, rfl⟩
    · cases taken with
      | nil => simp [perHeadHitRule] at hTake
      | cons t1 trest =>
          cases trest with
          | cons _ _ => simp [perHeadHitRule] at hTake
          | nil =>
              cases made with
              | nil => simp [perHeadHitRule] at hProd
              | cons m1 mrest =>
                  cases mrest with
                  | cons _ _ => simp [perHeadHitRule] at hProd
                  | nil =>
                      have ht1Eq : t1 = disp := Multiset.mem_singleton.mp (Multiset.mem_of_le hLe (by simp))
                      subst ht1Eq
                      let assign := fun i => unincludeTerm (hG i)
                      rw [show hG = mkTAssign assign from uninclude_eq_mkTAssign hG] at hTake hProd
                      have hTakeT : instantiate (mkTAssign assign)
                          (fDispatch (fAppHead (fHSym id') (tmv (arities := [(Γ, .tm), (Γ, .cont1)]) ⟨0, by simp⟩))
                            (tmv ⟨1, by simp⟩)) =
                          Rigid.includeTerm (ground TSig).arity (gDispatch (gAppHead (gHSym id) v) k) :=
                        observe_injective (List.cons.inj hTake).1
                      have hAppT : Rigid.includeTerm (ground TSig).arity (gAppHead (gHSym id') (assign ⟨0, by simp⟩)) =
                          Rigid.includeTerm (ground TSig).arity (gAppHead (gHSym id) v) := by
                        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                          perHeadHitRule, gDispatch, gAppHead, gHSym, instantiate, instantiateArgs,
                          Rigid.includeTerm, Rigid.includeArgs]
                          using (Args.cons.inj (eq_of_heq (Term.op.inj hTakeT).2)).1
                      have hAppEq := Rigid.include_injective _ _ _ hAppT
                      have hAppArgs := Args.cons.inj (eq_of_heq (Term.op.inj hAppEq).2)
                      have hIdEq : id' = id := TargetOp.hSym.inj (Term.op.inj hAppArgs.1).1
                      subst id'
                      have hA0 : assign ⟨0, by simp⟩ = v := (Args.cons.inj hAppArgs.2).1
                      have hM1Eq : m1 = ⟨Γ, gHitOut tag v⟩ := by
                        apply scopedLabel_injective (ground TSig)
                        change scopedLabel (ground TSig) m1 = _
                        rw [← (List.cons.inj hProd).1]
                        simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                          perHeadHitRule, scopedLabel, label, gHitOut, hA0,
                          instantiate_includeTerm_ground, instantiateObservation, instantiate,
                          instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
                      subst hM1Eq
                      have hOutEq : out = gHitOut tag v := by
                        have hS : ({⟨Γ, out⟩} : Multiset (ScopedAtom TSig .atom)) = {⟨Γ, gHitOut tag v⟩} := by
                          simpa [disp] using hEqM'
                        exact eq_of_heq (Sigma.mk.inj (Multiset.singleton_inj.mp hS)).2
                      exact .inl ⟨tag, hInH, hOutEq⟩
    · cases taken with
      | nil => simp [perHeadMissRule] at hTake
      | cons t1 trest =>
          cases trest with
          | cons _ _ => simp [perHeadMissRule] at hTake
          | nil =>
              cases made with
              | nil => simp [perHeadMissRule] at hProd
              | cons m1 mrest =>
                  cases mrest with
                  | cons _ _ => simp [perHeadMissRule] at hProd
                  | nil =>
                      have ht1Eq : t1 = disp := Multiset.mem_singleton.mp (Multiset.mem_of_le hLe (by simp))
                      subst ht1Eq
                      let assign := fun i => unincludeTerm (hG i)
                      rw [show hG = mkTAssign assign from uninclude_eq_mkTAssign hG] at hTake hProd
                      have hTakeT : instantiate (mkTAssign assign)
                          (fDispatch (fAppHead (fHSym id') (tmv (arities := [(Γ, .tm), (Γ, .cont1)]) ⟨0, by simp⟩))
                            (tmv ⟨1, by simp⟩)) =
                          Rigid.includeTerm (ground TSig).arity (gDispatch (gAppHead (gHSym id) v) k) :=
                        observe_injective (List.cons.inj hTake).1
                      have hAppT : Rigid.includeTerm (ground TSig).arity (gAppHead (gHSym id') (assign ⟨0, by simp⟩)) =
                          Rigid.includeTerm (ground TSig).arity (gAppHead (gHSym id) v) := by
                        simpa [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                          perHeadMissRule, gDispatch, gAppHead, gHSym, instantiate, instantiateArgs,
                          Rigid.includeTerm, Rigid.includeArgs]
                          using (Args.cons.inj (eq_of_heq (Term.op.inj hTakeT).2)).1
                      have hAppEq := Rigid.include_injective _ _ _ hAppT
                      have hAppArgs := Args.cons.inj (eq_of_heq (Term.op.inj hAppEq).2)
                      have hIdEq : id' = id := TargetOp.hSym.inj (Term.op.inj hAppArgs.1).1
                      subst id'
                      have hA0 : assign ⟨0, by simp⟩ = v := (Args.cons.inj hAppArgs.2).1
                      have hM1Eq : m1 = ⟨Γ, gMissOut (gAppHead (gHSym id) v)⟩ := by
                        apply scopedLabel_injective (ground TSig)
                        change scopedLabel (ground TSig) m1 = _
                        rw [← (List.cons.inj hProd).1]
                        simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
                          perHeadMissRule, scopedLabel, label, gMissOut, gAppHead, gHSym, hA0,
                          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
                      subst hM1Eq
                      have hOutEq : out = gMissOut (gAppHead (gHSym id) v) := by
                        have hS : ({⟨Γ, out⟩} : Multiset (ScopedAtom TSig .atom)) =
                            {⟨Γ, gMissOut (gAppHead (gHSym id) v)⟩} := by
                          simpa [disp] using hEqM'
                        exact eq_of_heq (Sigma.mk.inj (Multiset.singleton_inj.mp hS)).2
                      exact .inr ⟨hInM, hOutEq⟩
  · rintro (⟨tag, hInH, rfl⟩ | ⟨hInM, rfl⟩)
    · let assign : (i : (perHeadHitRule Γ id tag).locals.Names) →
          Term TSig ((perHeadHitRule Γ id tag).locals.arity i).1 ((perHeadHitRule Γ id tag).locals.arity i).2 :=
        fun | ⟨0, _⟩ => v | ⟨1, _⟩ => k
      refine ⟨perHeadHitRule Γ id tag,
        by simp only [perHeadProgram, perHeadProgramList, Program.mem_ofList, List.mem_append, List.mem_map]
           exact .inl ⟨(id, tag), hInH, rfl⟩,
        [disp], [], [⟨Γ, gHitOut tag v⟩],
        ⟨mkTAssign assign, ?_, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩,
        by simp [disp], by simp [disp]⟩
      · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          perHeadHitRule, disp, assign, scopedLabel, label, gDispatch, gAppHead, gHSym,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
      · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          perHeadHitRule, assign, scopedLabel, label, gHitOut, instantiate_includeTerm_ground,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
    · let assign : (i : (perHeadMissRule (Sg := Sg) (Judg := Judg) Γ id).locals.Names) →
          Term TSig ((perHeadMissRule Γ id).locals.arity i).1 ((perHeadMissRule Γ id).locals.arity i).2 :=
        fun | ⟨0, _⟩ => v | ⟨1, _⟩ => k
      refine ⟨perHeadMissRule Γ id,
        by simp only [perHeadProgram, perHeadProgramList, Program.mem_ofList, List.mem_append, List.mem_map]
           exact .inr ⟨id, hInM, rfl⟩,
        [disp], [], [⟨Γ, gMissOut (gAppHead (gHSym id) v)⟩],
        ⟨mkTAssign assign, ?_, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩,
        by simp [disp], by simp [disp]⟩
      · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          perHeadMissRule, disp, assign, scopedLabel, label, gDispatch, gAppHead, gHSym,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
      · simp [-Fin.reduceFinMk, -Fin.zero_eta, -Fin.mk_zero, -Fin.mk_zero', -Fin.mk_one,
          perHeadMissRule, assign, scopedLabel, label, gMissOut, gAppHead, gHSym,
          instantiateObservation, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]

/-- One-step `RuleSyntax.Transition` dispatch under the `O(1)` 2-rule table program. -/
def TableDispatches (Γ : Ctx TSig) (handled : List (ℕ × Term TSig Γ .tm))
    (a : Term TSig Γ .tm) (k : Term TSig Γ .cont1) (out : Term TSig Γ .atom) : Prop :=
  ∃ w', RuleSyntax.Transition (contextual TSig) Nat (declarations TSig) (tableProgram Γ)
      (initScopedState ⟨Γ, gOk⟩ (tableAtoms Γ handled ++ [⟨Γ, gDispatch a k⟩])) w' ∧
    ScopedCarriesBag w' (Multiset.ofList (tableAtoms Γ handled) + {⟨Γ, out⟩})

/-- One-step `RuleSyntax.Transition` dispatch under the `O(N)` per-head expansion program. -/
def PerHeadDispatches (Γ : Ctx TSig) (handled : List (ℕ × Term TSig Γ .tm)) (missIds : List ℕ)
    (a : Term TSig Γ .tm) (k : Term TSig Γ .cont1) (out : Term TSig Γ .atom) : Prop :=
  ∃ w', RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
      (perHeadProgram Γ handled missIds)
      (initScopedState ⟨Γ, gOk⟩ [⟨Γ, gDispatch a k⟩]) w' ∧
    ScopedCarriesBag w' {⟨Γ, out⟩}

private theorem scopedCarriesBag_unique {O : Type} [DecidableEq O]
    {w : RuleSyntax.State (Terms TSig) O} {M₁ M₂ : Multiset (ScopedAtom TSig .atom)}
    (h₁ : ScopedCarriesBag w M₁) (h₂ : ScopedCarriesBag w M₂) : M₁ = M₂ := by
  obtain ⟨⟨b, σ, hMod⟩, term₁, hT₁, hBag₁⟩ := h₁
  obtain ⟨_, term₂, hT₂, hBag₂⟩ := h₂
  rw [← hBag₁, ← hBag₂]
  apply Multiset.map_congr rfl
  intro o ho
  exact scopedLabel_injective b ((hT₁ o ho b σ hMod).symm.trans (hT₂ o ho b σ hMod))

/-- **Pillar 5 Main Theorem (`O(1)` Table-Driven Mismatch Collapse, `table_mismatch_collapse_equiv`)**:
For ANY `N`-constructor signature partitioned into `handled` heads (with tag terms) and
disjoint `missIds` heads:
1. The table-driven program `tableProgram Γ` has **exact size `2` (`O(1)`)** (using ONE `hit`
   rule with `(read (head $n $h)) (tell (= $a (@apply $h $v)))` and ONE `miss` rule with
   `(tell (= $a (@apply $h $v))) (absent (head $n $h))`), whereas the per-head expansion
   `perHeadProgram Γ handled missIds` has **size `handled.length + missIds.length` (`O(N)`)**;
2. On REAL `RuleSyntax.Transition`, `TableDispatches` and `PerHeadDispatches` are
   **observationally equivalent** for every head `id ∈ handled ∪ missIds`, every payload `v`,
   every continuation `k`, and every outcome `out`;
3. Both coincide exactly with hitting `(id, tag) ∈ handled` (producing `gHitOut tag v`) vs
   missing all handled heads (producing `gMissOut (gAppHead (gHSym id) v)`). -/
theorem table_mismatch_collapse_equiv (Γ : Ctx TSig)
    (handled : List (ℕ × Term TSig Γ .tm)) (missIds : List ℕ)
    (hDisj : ∀ id ∈ missIds, ∀ tag, (id, tag) ∉ handled) :
    (tableProgramList (Sg := Sg) (Judg := Judg) Γ).length = 2 ∧
    (perHeadProgramList Γ handled missIds).length = handled.length + missIds.length ∧
    (∀ (id : ℕ) (v : Term TSig Γ .tm) (k : Term TSig Γ .cont1) (out : Term TSig Γ .atom),
      (TableDispatches Γ handled (gAppHead (gHSym id) v) k out ↔
        (∃ tag, (id, tag) ∈ handled ∧ out = gHitOut tag v) ∨
        ((∀ tag, (id, tag) ∉ handled) ∧ out = gMissOut (gAppHead (gHSym id) v))) ∧
      ((id ∈ handled.map Prod.fst ∨ id ∈ missIds) →
        (TableDispatches Γ handled (gAppHead (gHSym id) v) k out ↔
          PerHeadDispatches Γ handled missIds (gAppHead (gHSym id) v) k out))) := by
  refine ⟨rfl, perHeadProgramList_length Γ handled missIds, fun id v k out => ?_⟩
  have hTableIff : TableDispatches Γ handled (gAppHead (gHSym id) v) k out ↔
      (∃ tag, (id, tag) ∈ handled ∧ out = gHitOut tag v) ∨
      ((∀ tag, (id, tag) ∉ handled) ∧ out = gMissOut (gAppHead (gHSym id) v)) := by
    rw [← table_mstep_iff Γ handled id v k out]
    have hCarry : ScopedCarriesBag
        (initScopedState ⟨Γ, gOk⟩ (tableAtoms Γ handled ++ [⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩]))
        (Multiset.ofList (tableAtoms Γ handled) + {⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩}) := by
      have hBagEq : Multiset.ofList (tableAtoms Γ handled ++ [⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩]) =
          Multiset.ofList (tableAtoms Γ handled) + {⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩} := by
        rw [← Multiset.coe_add]; rfl
      rw [← hBagEq]
      exact carriesBag_initScopedState ⟨Γ, gOk⟩
        (tableAtoms Γ handled ++ [⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩])
    constructor
    · rintro ⟨w', hTr, hOut⟩
      obtain ⟨M', hStep, hM'⟩ := guarded_bisim_backward (tableProgram_wf Γ) hCarry hTr
      rwa [scopedCarriesBag_unique hM' hOut] at hStep
    · intro hStep
      exact guarded_bisim_forward (tableProgram_wf Γ) hCarry hStep
  have hPerHeadIff : PerHeadDispatches Γ handled missIds (gAppHead (gHSym id) v) k out ↔
      (∃ tag, (id, tag) ∈ handled ∧ out = gHitOut tag v) ∨
      (id ∈ missIds ∧ out = gMissOut (gAppHead (gHSym id) v)) := by
    rw [← perHead_mstep_iff Γ handled missIds id v k out]
    have hCarry : ScopedCarriesBag
        (initScopedState ⟨Γ, gOk⟩ [⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩])
        {⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩} :=
      carriesBag_initScopedState ⟨Γ, gOk⟩ [⟨Γ, gDispatch (gAppHead (gHSym id) v) k⟩]
    constructor
    · rintro ⟨w', hTr, hOut⟩
      obtain ⟨M', hStep, hM'⟩ := guarded_bisim_backward (perHeadProgram_wf Γ handled missIds) hCarry hTr
      rwa [scopedCarriesBag_unique hM' hOut] at hStep
    · intro hStep
      exact guarded_bisim_forward (perHeadProgram_wf Γ handled missIds) hCarry hStep
  refine ⟨hTableIff, fun hSig => ?_⟩
  rw [hTableIff, hPerHeadIff]
  constructor
  · rintro (hHit | ⟨hNoH, hOut⟩)
    · exact .inl hHit
    · rcases hSig with hInH | hInM
      · obtain ⟨⟨id', tag⟩, hMem, hEq⟩ := List.mem_map.mp hInH
        exact absurd (hEq ▸ hMem) (hNoH tag)
      · exact .inr ⟨hInM, hOut⟩
  · rintro (hHit | ⟨hInM, hOut⟩)
    · exact .inl hHit
    · exact .inr ⟨hDisj id hInM, hOut⟩

end CollapseTheorems

end TableCollapse

/-! ## Section 6: Boundary Results, Site-Set Finiteness, Simple Paths, and Controls -/

/-! ### Section 6a: Honest Boundary for Recursively Enumerable / Infinite-Search Lower Strata -/

namespace InfiniteSearchBoundary

open GuardedBridge HOGSLT Compilation

/-- **Positive Finite-Exhaustion Boundary Theorem (`finite_termination_certifies_absent`)**:
Whenever a specific lower-stratum query `(Γ, j, a)` admits a query-dependent step bound `B`
covering all compiled `CRun` derivations to `gOk`, exhausting all compiled runs of length
`≤ B` soundly and completely certifies `¬ StratLower T mask (k + 1) j gHNil a`. -/
theorem finite_termination_certifies_absent {Sg : HOSig} {Judg : Type}
    {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {k : ℕ} {Q : LowerQuery Sg Judg → Prop}
    {bgList : List (ScopedAtom (targetSig Sg Judg) .atom)}
    (hBg : ScopedLowerBackground mask (StratLower T mask k) Q (Multiset.ofList bgList))
    {Γ : Ctx (targetSig Sg Judg)} (j : Judg) (a : Term (targetSig Sg Judg) Γ .tm)
    (hQ : CheckedAbsentAlong T mask bgList (gJudgM mask j a gHNil (gQCont0 gOk)) Q)
    (B : ℕ)
    (hBound : ∀ n, StepN (CStep T mask) n
      (Multiset.ofList bgList + {⟨Γ, gJudgM mask j a gHNil (gQCont0 gOk)⟩})
      (Multiset.ofList bgList + {⟨Γ, gOk⟩}) → n ≤ B) :
    ¬ StratLower T mask (k + 1) j gHNil a ↔
      ∀ n ≤ B, ¬ StepN (CStep T mask) n
        (Multiset.ofList bgList + {⟨Γ, gJudgM mask j a gHNil (gQCont0 gOk)⟩})
        (Multiset.ofList bgList + {⟨Γ, gOk⟩}) := by
  have hAd := (unified_step_and_path_adequate (T := T) hBg (Γ := Γ)).2.2.1 j a hQ
  change ¬ JudgDerives T mask (StratLower T mask k) gHNil j a ↔ _
  rw [← hAd, compiledReaches_iff_crun]
  constructor
  · intro hNoRun n _ hStepN
    exact hNoRun (stepN_to_reflTransGen hStepN)
  · intro hNoLe hCRun
    obtain ⟨n, hn⟩ := reflTransGen_to_stepN hCRun
    exact hNoLe n (hBound n hn) hn

/-- **General Diagonal Obstruction (`unbounded_witness_depth_no_uniform_fuel`)**:
for any relation `Witness : ℕ → α → Prop` with unbounded minimal witness depth, NO uniform
fuel bound `F : ℕ` can soundly certify `¬ ∃ n, Witness n a` by failing within `≤ F` steps. -/
theorem unbounded_witness_depth_no_uniform_fuel {α : Type}
    (Witness : ℕ → α → Prop)
    (hUnbounded : ∀ F : ℕ, ∃ a : α, (∃ n, Witness n a) ∧ ∀ n ≤ F, ¬ Witness n a) :
    ¬ ∃ F : ℕ, ∀ a : α, (∀ n ≤ F, ¬ Witness n a) → ¬ ∃ n, Witness n a := by
  rintro ⟨F, hSound⟩
  obtain ⟨a, hEx, hNone⟩ := hUnbounded F
  exact hSound a hNone hEx

/-- Concrete Peano-numeral higher-order signature `NatSig` (`Zero`, `Succ`, infinite carrier). -/
abbrev NatSig : HOSig where
  Const := Unit
  Unary := Unit
  Binary := Empty
  Binder := Empty
  BindBin := Empty

/-- Ground Peano numeral terms `0, 1, 2, ...` inside `targetSig NatSig Judg`. -/
def numTm {Judg : Type} {Γ : Ctx (targetSig NatSig Judg)} :
    ℕ → Term (targetSig NatSig Judg) Γ .tm
  | 0 => gConst ()
  | n + 1 => gUnary () (numTm n)

theorem numTm_injective {Judg : Type} {Γ : Ctx (targetSig NatSig Judg)} :
    Function.Injective (numTm (Judg := Judg) (Γ := Γ)) := by
  intro m n h
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ _ => cases h
  | succ m ih =>
      cases n with
      | zero => cases h
      | succ n =>
          have hArgs := eq_of_heq (Term.op.inj h).2
          exact congrArg Nat.succ (ih (Args.cons.inj hArgs).1)

/-- Concrete unbounded-depth lower-stratum theory `NatDepthTheory`:
`depth(Zero) :- ok` and `depth(Succ(x)) :- depth(x)`. Every numeral `numTm n` is derivable,
yet requires strictly more than `n` compiled `RuleSyntax.Transition` steps! -/
abbrev infDepthZero : InfDecl NatSig Unit where
  head := ()
  arities := []
  arg := .const ()
  premises := .ok
  argMatch := .const (Sg := NatSig) ()
  argCov := fun m => Fin.elim0 m

abbrev infDepthSucc : InfDecl NatSig Unit where
  head := ()
  arities := [0]
  arg := .unary () (.meta0 ⟨0, by simp⟩ rfl)
  premises := .judg () (.meta0 ⟨0, by simp⟩ rfl) .ok
  argMatch := .unary (Sg := NatSig) () (.meta0 (Sg := NatSig) (δ := 0) ⟨0, by simp⟩ rfl)
  argCov := fun m => by
    change m = ⟨0, _⟩
    exact Fin.ext (Nat.lt_one_iff.mp m.2)

abbrev NatDepthTheory : Theory NatSig Unit where
  equations := []
  rewrites := []
  inferences := [infDepthZero, infDepthSucc]

theorem natDepth_hypLive_false (u : DepNode Unit) : ¬ hypLive NatDepthTheory u := by
  rintro ⟨⟨s, hs, _⟩, _⟩
  cases s with
  | judg j =>
      rcases hs with ⟨inf, hMem, _, hAss⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · exact hAss
      · exact hAss
  | rewriteStep => rcases hs with ⟨_, hMem, _⟩; cases hMem
  | eqStep => rcases hs with ⟨_, hMem, _⟩; cases hMem

private theorem evalHOPat_meta0_single {Sg : HOSig} {Judg : Type}
    {Γ : Ctx (targetSig Sg Judg)} (env : PatEnv Sg Judg [0] Γ) :
    evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = env ⟨0, by simp⟩ :=
  OSLF.Binding.rename_id _

theorem natDepth_derives_all (n : ℕ) :
    StratLower NatDepthTheory (hypLive NatDepthTheory) 1 () (Γ := []) gHNil (numTm n) := by
  induction n with
  | zero =>
      let env0 : PatEnv NatSig Unit [] [] := fun m => Fin.elim0 m
      exact .jInf infDepthZero List.mem_cons_self env0 .pOk
  | succ n ih =>
      let env : PatEnv NatSig Unit [0] [] := fun | ⟨0, _⟩ => numTm n
      have hArg : evalHOPat env infDepthSucc.arg = numTm (n + 1) :=
        congrArg (gUnary (Sg := NatSig) (Judg := Unit) ()) (evalHOPat_meta0_single env)
      rw [← hArg]
      refine .jInf infDepthSucc (List.mem_cons_of_mem _ List.mem_cons_self) env ?_
      refine .pJudg ?_ .pOk
      rw [evalPatAt_zero, evalHOPat_meta0_single, maskHyp_nil, maskHyp_nil]
      exact ih

private theorem stepN_cases {α : Type} {R : α → α → Prop} {n : ℕ} {x y : α}
    (h : StepN R n x y) :
    (n = 0 ∧ x = y) ∨ ∃ n' z, n = n' + 1 ∧ R x z ∧ StepN R n' z y := by
  cases h with
  | zero => exact .inl ⟨rfl, rfl⟩
  | succ h1 h2 => exact .inr ⟨_, _, rfl, h1, h2⟩

/-- Every compiled `StepN` trace from `depth(numTm n)` to `gOk` takes strictly more than `n` steps. -/
theorem natDepth_stepN_lower_bound :
    ∀ (n m : ℕ) (k : Term (targetSig NatSig Unit) [] .cont0),
      StepN (CStep NatDepthTheory (hypLive NatDepthTheory)) m
        ({⟨[], gJudg () (numTm n) k⟩} : Multiset (ScopedAtom (targetSig NatSig Unit) .atom))
        {⟨[], gOk⟩} →
      n < m := by
  intro n
  induction n with
  | zero =>
      intro m k hStepN
      rcases stepN_cases hStepN with ⟨_, hEq⟩ | ⟨n', _, rfl, _, _⟩
      · have hAtom := Multiset.singleton_inj.mp hEq
        cases eq_of_heq (Sigma.mk.inj hAtom).2
      · exact Nat.zero_lt_succ n'
  | succ n ih =>
      intro m k hStepN
      rcases stepN_cases hStepN with ⟨_, hEq⟩ | ⟨n', M1, rfl, h1, hRest⟩
      · have hAtom := Multiset.singleton_inj.mp hEq
        cases eq_of_heq (Sigma.mk.inj hAtom).2
      · have hNotMask : ¬ hypLive NatDepthTheory (.judg ()) := natDepth_hypLive_false (.judg ())
        have hStep' : CStep NatDepthTheory (hypLive NatDepthTheory)
            (0 + (BinderStack.nil (Sg := NatSig) (Judg := Unit) (Γ₀ := [])).toBag +
              {⟨[], gJudgM (hypLive NatDepthTheory) () (numTm (n + 1)) gHNil k⟩}) M1 := by
          classical
          simpa [BinderStack.toBag, gJudgM, hNotMask] using h1
        rcases Compilation.inv_judgM (Bg := 0) (fun _ h => nomatch h) .nil () (numTm (n + 1)) gHNil k
            (fun _ => rfl) hStep' with ⟨hM, _⟩ | ⟨inf, hMem, _, env, hArg, hNext⟩
        · exact absurd hM hNotMask
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · cases hArg
          · have hEnv0 : env ⟨0, by simp⟩ = numTm n := by
              have hOp : gUnary () (evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl)) = gUnary () (numTm n) := hArg
              rw [evalHOPat_meta0_single] at hOp
              exact (Args.cons.inj (eq_of_heq (Term.op.inj hOp).2)).1
            have hPremEq : evalLowerPremise (δ := 0) (Θ := []) (hypLive NatDepthTheory) env
                (fun _ v => v) (maskHyp (hypLive NatDepthTheory) (.judg ()) gHNil) k infDepthSucc.premises =
                gJudg () (numTm n) (gQCont0 (gAct0 k)) := by
              classical
              change gJudgM (hypLive NatDepthTheory) () (rename (fun _ v => v) (evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl))) _
                (gQCont0 (gAct0 k)) = _
              rw [OSLF.Binding.rename_id, evalHOPat_meta0_single, hEnv0]
              simp only [gJudgM, hNotMask, ↓reduceIte]
            rw [hPremEq] at hNext
            rw [hNext] at hRest
            have hRest' : StepN (CStep NatDepthTheory (hypLive NatDepthTheory)) n'
                {⟨[], gJudg () (numTm n) (gQCont0 (gAct0 k))⟩} {⟨[], gOk⟩} := by
              simpa [BinderStack.toBag] using hRest
            exact Nat.succ_lt_succ (ih n' (gQCont0 (gAct0 k)) hRest')

/-- **Honest Boundary Theorem for Unbounded / Recursively Enumerable Lower Strata
(`uniform_fuel_absent_unsound_on_unbounded_stratum`)**:
On `NatDepthTheory` (an infinite-carrier, unbounded-depth stratum-0 relation), NO uniform
finite fuel bound `F : ℕ` can soundly certify `absent` across all queries: for EVERY `F : ℕ`,
`numTm (F + 1)` has ZERO compiled runs of length `≤ F`, yet IS genuinely derivable at
stratum 1 (`StratLower`) and genuinely reaches `gOk` in `RuleSyntax.Transition`! -/
theorem uniform_fuel_absent_unsound_on_unbounded_stratum :
    (∀ F : ℕ,
      StratLower NatDepthTheory (hypLive NatDepthTheory) 1 () (Γ := []) gHNil (numTm (F + 1)) ∧
      CompiledReaches NatDepthTheory (hypLive NatDepthTheory) [] (Γ := [])
        (gJudgM (hypLive NatDepthTheory) () (numTm (F + 1)) gHNil (gQCont0 gOk)) gOk ∧
      ∀ n ≤ F, ¬ StepN (CStep NatDepthTheory (hypLive NatDepthTheory)) n
        {⟨[], gJudgM (hypLive NatDepthTheory) () (numTm (F + 1)) gHNil (gQCont0 gOk)⟩}
        {⟨[], gOk⟩}) ∧
    ¬ ∃ F : ℕ, ∀ a : Term (targetSig NatSig Unit) [] .tm,
      (∀ n ≤ F, ¬ StepN (CStep NatDepthTheory (hypLive NatDepthTheory)) n
        {⟨[], gJudgM (hypLive NatDepthTheory) () a gHNil (gQCont0 gOk)⟩} {⟨[], gOk⟩}) →
      ¬ StratLower NatDepthTheory (hypLive NatDepthTheory) 1 () (Γ := []) gHNil a := by
  have hNotM : ¬ hypLive NatDepthTheory (.judg ()) := natDepth_hypLive_false (.judg ())
  have hEach : ∀ F : ℕ,
      StratLower NatDepthTheory (hypLive NatDepthTheory) 1 () (Γ := []) gHNil (numTm (F + 1)) ∧
      CompiledReaches NatDepthTheory (hypLive NatDepthTheory) [] (Γ := [])
        (gJudgM (hypLive NatDepthTheory) () (numTm (F + 1)) gHNil (gQCont0 gOk)) gOk ∧
      ∀ n ≤ F, ¬ StepN (CStep NatDepthTheory (hypLive NatDepthTheory)) n
        {⟨[], gJudgM (hypLive NatDepthTheory) () (numTm (F + 1)) gHNil (gQCont0 gOk)⟩}
        {⟨[], gOk⟩} := by
    intro F
    have hDer := natDepth_derives_all (F + 1)
    have hComp : CompiledReaches NatDepthTheory (hypLive NatDepthTheory) []
        (gJudgM (hypLive NatDepthTheory) () (numTm (F + 1)) gHNil (gQCont0 gOk)) gOk :=
      ((unified_step_and_path_adequate (T := NatDepthTheory)
        (bgList := []) (scopedLowerBackground_zero NatDepthTheory (hypLive NatDepthTheory)) (Γ := [])).2.2.1
        () (numTm (F + 1)) (checkedAbsentAlong_univ _ _ _ _)).mpr hDer
    refine ⟨hDer, hComp, fun n hn hStep => ?_⟩
    have hStep' : StepN (CStep NatDepthTheory (hypLive NatDepthTheory)) n
        {⟨[], gJudg () (numTm (F + 1)) (gQCont0 gOk)⟩} {⟨[], gOk⟩} := by
      classical simpa [gJudgM, hNotM] using hStep
    have hLt := natDepth_stepN_lower_bound (F + 1) n (gQCont0 gOk) hStep'
    omega
  refine ⟨hEach, ?_⟩
  rintro ⟨F, hSound⟩
  obtain ⟨hDer, _, hNone⟩ := hEach F
  exact hSound (numTm (F + 1)) hNone hDer

end InfiniteSearchBoundary

/-! ### Section 6b: `RuleSyntax` Site-Set Finiteness Audit -/

namespace SiteFinitenessAudit

open GuardedBridge ReflectionSeparation HOGSLT Compilation

section Audit

variable {Sg : HOSig} {Judg : Type}

local notation "TSig" => targetSig Sg Judg

/-- Explicit finite list of all compiled rules of `(T, mask)` instantiated at a single
fixed binder context `Γ`, for any finite constructor signature and finite judgment family. -/
noncomputable def rulesAtCtx [Fintype Sg.Unary] [Fintype Sg.Binary]
    [Fintype Sg.Binder] [Fintype Sg.BindBin] [Fintype Judg]
    (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (Γ : Ctx TSig) :
    List (Rule (Terms TSig)) :=
  open scoped Classical in
  let core : List (Rule (Terms TSig)) :=
    [ruleAct0At Γ, ruleAct1At Γ, ruleEqAt Γ, ruleEachEmptyAt Γ, ruleEachConsAt Γ]
  let focCF : List (Rule (Terms TSig)) :=
    if ¬ mask .eqStep ∨ ¬ mask .rewriteStep then
      (Finset.univ : Finset Sg.Unary).toList.map (ruleFocusUnaryAt Γ) ++
      (Finset.univ : Finset Sg.Binary).toList.map (ruleFocusBinLAt Γ) ++
      (Finset.univ : Finset Sg.Binary).toList.map (ruleFocusBinRAt Γ) ++
      [ruleFocusCConsHdAt Γ, ruleFocusCConsTlAt Γ] ++
      (Finset.univ : Finset Sg.Binder).toList.map (ruleFocusBinderEnterAt Γ) ++
      (Finset.univ : Finset Sg.BindBin).toList.map (ruleFocusBindBinLAt Γ) ++
      (Finset.univ : Finset Sg.BindBin).toList.map (ruleFocusBindBinREnterAt Γ)
    else []
  let focH : List (Rule (Terms TSig)) :=
    if mask .eqStep ∨ mask .rewriteStep then
      (Finset.univ : Finset Sg.Unary).toList.map (ruleFocusHUnaryAt Γ) ++
      (Finset.univ : Finset Sg.Binary).toList.map (ruleFocusHBinLAt Γ) ++
      (Finset.univ : Finset Sg.Binary).toList.map (ruleFocusHBinRAt Γ) ++
      [ruleFocusHCConsHdAt Γ, ruleFocusHCConsTlAt Γ] ++
      (Finset.univ : Finset Sg.Binder).toList.map (ruleFocusHBinderEnterAt Γ) ++
      (Finset.univ : Finset Sg.BindBin).toList.map (ruleFocusHBindBinLAt Γ) ++
      (Finset.univ : Finset Sg.BindBin).toList.map (ruleFocusHBindBinREnterAt Γ)
    else []
  let bExit : List (Rule (Terms TSig)) :=
    (Finset.univ : Finset Sg.Binder).toList.map (ruleFocusBinderExitAt Γ) ++
    (Finset.univ : Finset Sg.BindBin).toList.map (ruleFocusBindBinRExitAt Γ)
  let exch : List (Rule (Terms TSig)) :=
    if mask .eqStep then [ruleExchangeHStayAt Γ, ruleExchangeHStepAt Γ]
    else [ruleExchangeStayAt Γ, ruleExchangeStepAt Γ]
  let rwMod : List (Rule (Terms TSig)) :=
    if mask .rewriteStep then [ruleFocusHStepModAt mask Γ, ruleReachHStayAt Γ, ruleReachHStepAt Γ]
    else [ruleFocusStepModAt mask Γ, ruleReachStayAt Γ, ruleReachStepAt Γ]
  let hypRules : List (Rule (Terms TSig)) :=
    (Finset.univ : Finset Judg).toList.flatMap fun j =>
      if mask (.judg j) then
        [ruleJudgToHypAt Γ j, ruleHypHitAt Γ j, ruleAbsentHAt Γ j] ++
        (Finset.univ : Finset Judg).toList.map (ruleHypSkipAt Γ j)
      else [ruleAbsentAt Γ j]
  let eqRules : List (Rule (Terms TSig)) :=
    if mask .eqStep then
      T.equations.flatMap fun eq =>
        [ruleEqHDirAt mask Γ eq.arities eq.lhs eq.rhs eq.premises,
         ruleEqHDirAt mask Γ eq.arities eq.rhs eq.lhs eq.premises]
    else
      T.equations.flatMap fun eq =>
        [ruleEqDirAt mask Γ eq.arities eq.lhs eq.rhs eq.premises,
         ruleEqDirAt mask Γ eq.arities eq.rhs eq.lhs eq.premises]
  let rwRules : List (Rule (Terms TSig)) :=
    if mask .rewriteStep then T.rewrites.map (ruleRewriteHAt mask Γ)
    else T.rewrites.map (ruleRewriteAt mask Γ)
  let infRules : List (Rule (Terms TSig)) :=
    T.inferences.map fun inf =>
      if mask (.judg inf.head) then ruleInfHAt mask Γ inf else ruleInfAt mask Γ inf
  core ++ focCF ++ focH ++ bExit ++ exch ++ rwMod ++ hypRules ++ eqRules ++ rwRules ++ infRules

/-- Explicit finite depth-bounded compiled `RuleSyntax.Program` covering all binder depths
`0, 1, ..., maxDepth`. -/
noncomputable def compileHOGSLTDepthList [Fintype Sg.Unary] [Fintype Sg.Binary]
    [Fintype Sg.Binder] [Fintype Sg.BindBin] [Fintype Judg]
    (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (maxDepth : ℕ) :
    List (Rule (Terms TSig)) :=
  (List.range (maxDepth + 1)).flatMap fun d => rulesAtCtx T mask (List.replicate d .tm)

noncomputable def compileHOGSLTDepth [Fintype Sg.Unary] [Fintype Sg.Binary]
    [Fintype Sg.Binder] [Fintype Sg.BindBin] [Fintype Judg]
    (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (maxDepth : ℕ) :
    RuleSyntax.Program (Terms TSig) :=
  Program.ofList (compileHOGSLTDepthList T mask maxDepth)

theorem mem_rulesAtCtx_to_inCompiled [Fintype Sg.Unary] [Fintype Sg.Binary]
    [Fintype Sg.Binder] [Fintype Sg.BindBin] [Fintype Judg]
    {T : Theory Sg Judg} {mask : DepNode Judg → Prop} {Γ : Ctx TSig} {r : Rule (Terms TSig)}
    (hr : r ∈ rulesAtCtx T mask Γ) : InCompiledProgram T mask r := by
  classical
  simp only [rulesAtCtx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((((((((hCore | hFocCF) | hFocH) | hExit) | hExch) | hRwMod) | hHyp) | hEq) | hRw) | hInf)
  · rcases hCore with rfl | rfl | rfl | rfl | rfl
    · exact .act0 Γ
    · exact .act1 Γ
    · exact .eq Γ
    · exact .eachEmpty Γ
    · exact .eachCons Γ
  · split_ifs at hFocCF with hCond
    · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hFocCF
      rcases hFocCF with ((((((⟨u, _, rfl⟩ | ⟨b, _, rfl⟩) | ⟨b, _, rfl⟩) | (rfl | rfl)) | ⟨l, _, rfl⟩) | ⟨bb, _, rfl⟩) | ⟨bb, _, rfl⟩)
      · exact .focusUnary Γ u hCond
      · exact .focusBinL Γ b hCond
      · exact .focusBinR Γ b hCond
      · exact .focusCConsHd Γ hCond
      · exact .focusCConsTl Γ hCond
      · exact .focusBinderEnter Γ l hCond
      · exact .focusBindBinL Γ bb hCond
      · exact .focusBindBinREnter Γ bb hCond
    · cases hFocCF
  · split_ifs at hFocH with hCond
    · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hFocH
      rcases hFocH with ((((((⟨u, _, rfl⟩ | ⟨b, _, rfl⟩) | ⟨b, _, rfl⟩) | (rfl | rfl)) | ⟨l, _, rfl⟩) | ⟨bb, _, rfl⟩) | ⟨bb, _, rfl⟩)
      · exact .focusHUnary Γ u hCond
      · exact .focusHBinL Γ b hCond
      · exact .focusHBinR Γ b hCond
      · exact .focusHCConsHd Γ hCond
      · exact .focusHCConsTl Γ hCond
      · exact .focusHBinderEnter Γ l hCond
      · exact .focusHBindBinL Γ bb hCond
      · exact .focusHBindBinREnter Γ bb hCond
    · cases hFocH
  · simp only [List.mem_map] at hExit
    rcases hExit with ⟨l, _, rfl⟩ | ⟨bb, _, rfl⟩
    · exact .focusBinderExit Γ l
    · exact .focusBindBinRExit Γ bb
  · split_ifs at hExch with hCond
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hExch
      rcases hExch with rfl | rfl
      · exact .exchangeHStay Γ hCond
      · exact .exchangeHStep Γ hCond
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hExch
      rcases hExch with rfl | rfl
      · exact .exchangeStay Γ hCond
      · exact .exchangeStep Γ hCond
  · split_ifs at hRwMod with hCond
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hRwMod
      rcases hRwMod with rfl | rfl | rfl
      · exact .focusHStepMod Γ hCond
      · exact .reachHStay Γ hCond
      · exact .reachHStep Γ hCond
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hRwMod
      rcases hRwMod with rfl | rfl | rfl
      · exact .focusStepMod Γ hCond
      · exact .reachStay Γ hCond
      · exact .reachStep Γ hCond
  · simp only [List.mem_flatMap] at hHyp
    rcases hHyp with ⟨j, _, hJ⟩
    split_ifs at hJ with hj
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hJ
      rcases hJ with (rfl | rfl | rfl) | ⟨j', _, rfl⟩
      · exact .judgToHyp Γ j hj
      · exact .hypHit Γ j hj
      · exact .absentH Γ j hj
      · exact .hypSkip Γ j j' hj
    · simp only [List.mem_singleton] at hJ
      subst hJ
      exact .absentCF Γ j hj
  · split_ifs at hEq with hCond
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hEq
      rcases hEq with ⟨eq, hMem, rfl | rfl⟩
      · exact .eqHFwd Γ eq hMem hCond
      · exact .eqHRev Γ eq hMem hCond
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hEq
      rcases hEq with ⟨eq, hMem, rfl | rfl⟩
      · exact .eqFwd Γ eq hMem hCond
      · exact .eqRev Γ eq hMem hCond
  · split_ifs at hRw with hCond
    · simp only [List.mem_map] at hRw
      rcases hRw with ⟨rw, hMem, rfl⟩
      exact .rwH Γ rw hMem hCond
    · simp only [List.mem_map] at hRw
      rcases hRw with ⟨rw, hMem, rfl⟩
      exact .rwCF Γ rw hMem hCond
  · simp only [List.mem_map] at hInf
    rcases hInf with ⟨inf, hMem, hR⟩
    split_ifs at hR with hCond
    · subst hR; exact .infH Γ inf hMem hCond
    · subst hR; exact .infCF Γ inf hMem hCond

private theorem finite_ofList_site (L : List (Rule (Terms TSig))) :
    Finite (Program.ofList L).Site := by
  induction L with
  | nil =>
      change Finite PEmpty
      infer_instance
  | cons _ _ ih =>
      change Finite (Option _)
      have := ih
      infer_instance

/-- **Depth-Bounded Site-Set Finiteness Theorem (`compileHOGSLTDepth_finite`)**:
For ANY finite signature and finite judgment family, at EVERY binder depth bound `maxDepth`,
the compiled `RuleSyntax.Program` `compileHOGSLTDepth T mask maxDepth` has a **finite `Site`
type**, is a sub-program of `compileHOGSLT T mask`, and is `GuardedWellFormedRule`. -/
theorem compileHOGSLTDepth_finite [Fintype Sg.Unary] [Fintype Sg.Binary]
    [Fintype Sg.Binder] [Fintype Sg.BindBin] [Fintype Judg]
    (T : Theory Sg Judg) (mask : DepNode Judg → Prop) (maxDepth : ℕ) :
    Finite (compileHOGSLTDepth T mask maxDepth).Site ∧
    (∀ r ∈ compileHOGSLTDepth T mask maxDepth, r ∈ compileHOGSLT T mask) ∧
    (∀ r ∈ compileHOGSLTDepth T mask maxDepth, GuardedWellFormedRule (S := TSig) TargetSrt.atom r) := by
  have hSub : ∀ r ∈ compileHOGSLTDepth T mask maxDepth, r ∈ compileHOGSLT T mask := by
    intro r hr
    rw [compileHOGSLTDepth, Program.mem_ofList] at hr
    simp only [compileHOGSLTDepthList, List.mem_flatMap] at hr
    rcases hr with ⟨d, _, hd⟩
    exact mem_compileHOGSLT_iff.mpr (mem_rulesAtCtx_to_inCompiled hd)
  exact ⟨finite_ofList_site (compileHOGSLTDepthList T mask maxDepth),
    hSub, fun r hr => compileHOGSLT_wf T mask r (hSub r hr)⟩

private theorem singleton_observe_ctx {F : Frame TSig} {Γ : Ctx TSig} {s : TargetSrt}
    (t : Term (signature TSig F.arity) Γ s) :
    ∀ obs ∈ [observe t], obs.1 = Γ := fun _ h => by
  obtain rfl := List.mem_singleton.mp h; rfl

/-- Helper: for binder-free signatures (`IsEmpty Sg.Binder`, `IsEmpty Sg.BindBin`), every
rule of `InCompiledProgram T mask` is uniform at a single context `Γ` (nonempty `take` at
`Γ`, every `produce` at `Γ`, and explicitly listed in `rulesAtCtx T mask Γ`). -/
private theorem inCompiledProgram_fo_ctx [Fintype Sg.Unary] [Fintype Sg.Binary]
    [Fintype Sg.Binder] [Fintype Sg.BindBin] [Fintype Judg]
    [IsEmpty Sg.Binder] [IsEmpty Sg.BindBin]
    {T : Theory Sg Judg} {mask : DepNode Judg → Prop} {r : Rule (Terms TSig)}
    (hr : InCompiledProgram T mask r) :
    ∃ Γ : Ctx TSig,
      (∀ obs ∈ r.body.take, obs.1 = Γ) ∧
      r.body.take ≠ [] ∧
      (∀ obs ∈ r.body.produce, obs.1 = Γ) ∧
      r ∈ rulesAtCtx T mask Γ := by
  classical
  cases hr with
  | act0 Γ =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleAct0At], singleton_observe_ctx _,
        by simp [rulesAtCtx]⟩
  | act1 Γ =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleAct1At], singleton_observe_ctx _,
        by simp [rulesAtCtx]⟩
  | eq Γ =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleEqAt], singleton_observe_ctx _,
        by simp [rulesAtCtx]⟩
  | eachEmpty Γ =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleEachEmptyAt], singleton_observe_ctx _,
        by simp [rulesAtCtx]⟩
  | eachCons Γ =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleEachConsAt], singleton_observe_ctx _,
        by simp [rulesAtCtx]⟩
  | focusUnary Γ u h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusUnaryAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusBinL Γ b h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusBinLAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusBinR Γ b h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusBinRAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusCConsHd Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusCConsHdAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusCConsTl Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusCConsTlAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusBinderEnter _ l _ => exact IsEmpty.elim ‹IsEmpty Sg.Binder› l
  | focusBindBinL _ bb _ => exact IsEmpty.elim ‹IsEmpty Sg.BindBin› bb
  | focusBindBinREnter _ bb _ => exact IsEmpty.elim ‹IsEmpty Sg.BindBin› bb
  | focusHUnary Γ u h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusHUnaryAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusHBinL Γ b h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusHBinLAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusHBinR Γ b h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusHBinRAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusHCConsHd Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusHCConsHdAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusHCConsTl Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusHCConsTlAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusHBinderEnter _ l _ => exact IsEmpty.elim ‹IsEmpty Sg.Binder› l
  | focusHBindBinL _ bb _ => exact IsEmpty.elim ‹IsEmpty Sg.BindBin› bb
  | focusHBindBinREnter _ bb _ => exact IsEmpty.elim ‹IsEmpty Sg.BindBin› bb
  | focusBinderExit _ l => exact IsEmpty.elim ‹IsEmpty Sg.Binder› l
  | focusBindBinRExit _ bb => exact IsEmpty.elim ‹IsEmpty Sg.BindBin› bb
  | exchangeStay Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleExchangeStayAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | exchangeStep Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleExchangeStepAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | exchangeHStay Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleExchangeHStayAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | exchangeHStep Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleExchangeHStepAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusStepMod Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusStepModAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | focusHStepMod Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleFocusHStepModAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | reachStay Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleReachStayAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | reachStep Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleReachStepAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | reachHStay Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleReachHStayAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | reachHStep Γ h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleReachHStepAt], singleton_observe_ctx _,
        by simp [rulesAtCtx, h]⟩
  | judgToHyp Γ j h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleJudgToHypAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; left; left; right
           exact List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by simp [h]⟩⟩
  | hypHit Γ j h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleHypHitAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; left; left; right
           exact List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by simp [h]⟩⟩
  | hypSkip Γ j j' h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleHypSkipAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; left; left; right
           exact List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by simp [h]⟩⟩
  | absentCF Γ j h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleAbsentAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; left; left; right
           exact List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by simp [h]⟩⟩
  | absentH Γ j h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleAbsentHAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; left; left; right
           exact List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by simp [h]⟩⟩
  | eqFwd Γ eq hMem h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleEqDirAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; left; right
           simp only [h, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
           exact ⟨eq, hMem, .inl rfl⟩⟩
  | eqRev Γ eq hMem h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleEqDirAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; left; right
           simp only [h, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
           exact ⟨eq, hMem, .inr rfl⟩⟩
  | eqHFwd Γ eq hMem h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleEqHDirAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; left; right
           simp only [h, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
           exact ⟨eq, hMem, .inl rfl⟩⟩
  | eqHRev Γ eq hMem h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleEqHDirAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; left; right
           simp only [h, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
           exact ⟨eq, hMem, .inr rfl⟩⟩
  | rwCF Γ rw hMem h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleRewriteAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; right
           simp only [h, ↓reduceIte, List.mem_map]
           exact ⟨rw, hMem, rfl⟩⟩
  | rwH Γ rw hMem h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleRewriteHAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; left; right
           simp only [h, ↓reduceIte, List.mem_map]
           exact ⟨rw, hMem, rfl⟩⟩
  | infCF Γ inf hMem h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleInfAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; right
           exact List.mem_map.mpr ⟨inf, hMem, by simp [h]⟩⟩
  | infH Γ inf hMem h =>
      exact ⟨Γ, singleton_observe_ctx _, by simp [ruleInfHAt], singleton_observe_ctx _,
        by simp only [rulesAtCtx, List.mem_append]; right
           exact List.mem_map.mpr ⟨inf, hMem, by simp [h]⟩⟩

private theorem mem_of_mem_sub {α : Type} {inst : DecidableEq α} {a b : Multiset α} {x : α}
    (h : x ∈ @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub α inst)) a b) : x ∈ a :=
  Multiset.mem_of_le (@Multiset.sub_le_self α inst a b) h

private theorem rtg_mono {α : Type} {R S : α → α → Prop}
    (h : ∀ a b, R a b → S a b) {x y : α} (hr : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen S x y := by
  induction hr with
  | refl => exact .refl
  | tail _ hLast ih => exact ih.tail (h _ _ hLast)

/-- **Exact Finite-Program Adequacy for First-Order Signatures (`compileHOGSLT_fo_finite_adequate`)**:
For ANY finite binder-free source theory (`Fintype` on constructors/judgments, `IsEmpty` on
binders), the **EXPLICIT FINITE `RuleSyntax.Program`** `compileHOGSLTDepth T mask 0` is
**exact (sound AND complete)** on REAL `RuleSyntax.Transition` for ALL closed queries! -/
theorem compileHOGSLT_fo_finite_adequate [Fintype Sg.Unary] [Fintype Sg.Binary]
    [Fintype Sg.Binder] [Fintype Sg.BindBin] [Fintype Judg]
    [IsEmpty Sg.Binder] [IsEmpty Sg.BindBin]
    (T : Theory Sg Judg) (mask : DepNode Judg → Prop)
    (bgList : List (ScopedAtom TSig .atom)) (hBgClosed : ∀ x ∈ bgList, x.1 = [])
    (startAtom endAtom : Term TSig [] .atom) :
    Finite (compileHOGSLTDepth T mask 0).Site ∧
    ((∃ w', Relation.ReflTransGen
        (RuleSyntax.Transition (contextual TSig) Nat (declarations TSig)
          (compileHOGSLTDepth T mask 0))
        (initScopedState ⟨[], startAtom⟩ (bgList ++ [⟨[], startAtom⟩])) w' ∧
      ScopedCarriesBag w' (Multiset.ofList bgList + {⟨[], endAtom⟩})) ↔
    CompiledReaches T mask bgList startAtom endAtom) := by
  have hFin := compileHOGSLTDepth_finite T mask 0
  refine ⟨hFin.1, ?_⟩
  have hInit : ScopedCarriesBag (initScopedState ⟨[], startAtom⟩ (bgList ++ [⟨[], startAtom⟩]))
      (Multiset.ofList bgList + {⟨[], startAtom⟩}) := by
    have hCarry := carriesBag_initScopedState (S := TSig) ⟨[], startAtom⟩ (bgList ++ [⟨[], startAtom⟩])
    have hAdd : Multiset.ofList (bgList ++ [⟨[], startAtom⟩]) =
        Multiset.ofList bgList + {⟨[], startAtom⟩} := Multiset.coe_add _ _
    rwa [hAdd] at hCarry
  have hClosedStep : ∀ {M M' : Multiset (ScopedAtom TSig .atom)},
      (∀ x ∈ M, x.1 = []) → CStep T mask M M' →
      GuardedMultisetStep TargetSrt.atom (compileHOGSLTDepth T mask 0) M M' ∧
      (∀ x ∈ M', x.1 = []) := by
    rintro M M' hCl ⟨r, hr, taken, read, made, ⟨hG, hTake, hRead, hTell, hChecks, hProd⟩, hLe, rfl⟩
    obtain ⟨Γ, hTakeCtx, hTakeNe, hProdCtx, hInRules⟩ :=
      inCompiledProgram_fo_ctx (mem_compileHOGSLT_iff.mp hr)
    cases hTk : r.body.take with
    | nil => exact absurd hTk hTakeNe
    | cons o0 orest =>
        cases taken with
        | nil => rw [hTk] at hTake; cases hTake
        | cons t0 trest =>
            rw [hTk] at hTake
            have hObsEq := (List.cons.inj hTake).1
            have hCtx0 : o0.1 = Γ := hTakeCtx o0 (hTk ▸ List.mem_cons_self)
            have ht0Cl : t0.1 = [] := hCl t0 (Multiset.mem_of_le hLe (by simp))
            have hΓNil : Γ = [] := by
              have hFst : (instantiateObservation hG o0).1 = (scopedLabel (ground TSig) t0).1 :=
                congrArg Sigma.fst hObsEq
              have hInst1 : (instantiateObservation hG o0).1 = o0.1 := rfl
              have hLab1 : (scopedLabel (ground TSig) t0).1 = t0.1 := rfl
              rw [hInst1, hLab1, hCtx0, ht0Cl] at hFst
              exact hFst
            subst hΓNil
            have hInDepth : r ∈ compileHOGSLTDepth T mask 0 := by
              rw [compileHOGSLTDepth, Program.mem_ofList]
              exact List.mem_flatMap.mpr ⟨0, by simp, hInRules⟩
            refine ⟨⟨r, hInDepth, t0 :: trest, read, made,
              ⟨hG, hTk.symm ▸ hTake, hRead, hTell, hChecks, hProd⟩, hLe, rfl⟩, ?_⟩
            intro x hx
            rcases Multiset.mem_add.mp hx with hInDiff | hInMade
            · exact hCl x (mem_of_mem_sub hInDiff)
            · have hxL : x ∈ made := Multiset.mem_coe.mp hInMade
              have hMemMap : scopedLabel (ground TSig) x ∈
                  r.body.produce.map (instantiateObservation hG) :=
                hProd ▸ List.mem_map.mpr ⟨x, hxL, rfl⟩
              obtain ⟨p, hp, hEqP⟩ := List.mem_map.mp hMemMap
              have hFst : (instantiateObservation hG p).1 = (scopedLabel (ground TSig) x).1 :=
                congrArg Sigma.fst hEqP
              have hInst1 : (instantiateObservation hG p).1 = p.1 := rfl
              have hLab1 : (scopedLabel (ground TSig) x).1 = x.1 := rfl
              rw [hInst1, hLab1, hProdCtx p hp] at hFst
              exact hFst.symm
  rw [compiledReaches_iff_crun]
  constructor
  · rintro ⟨w', hRun, hCarry⟩
    obtain ⟨M', hDRun, hCarry'⟩ := guarded_bisim_runs_backward hFin.2.2 hInit hRun
    have hBagEq : M' = Multiset.ofList bgList + {⟨[], endAtom⟩} := by
      obtain ⟨⟨b0, σ0, hSol0⟩, t1, ht1, hEq1⟩ := hCarry'
      obtain ⟨_, t2, ht2, hEq2⟩ := hCarry
      rw [← hEq1, ← hEq2]
      apply Multiset.map_congr rfl
      intro o ho
      exact scopedLabel_injective b0 ((ht1 o ho b0 σ0 hSol0).symm.trans (ht2 o ho b0 σ0 hSol0))
    have hCRunM' : CRun T mask (Multiset.ofList bgList + {⟨[], startAtom⟩}) M' :=
      rtg_mono
        (fun _ _ ⟨r, hr, taken, read, made, hFires, hLe, hEqM⟩ =>
          ⟨r, hFin.2.1 r hr, taken, read, made, hFires, hLe, hEqM⟩) hDRun
    exact hBagEq ▸ hCRunM'
  · intro hCRun
    have hClStart : ∀ x ∈ Multiset.ofList bgList + {⟨[], startAtom⟩}, x.1 = [] := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hIn | hSing
      · exact hBgClosed x (Multiset.mem_coe.mp hIn)
      · rw [Multiset.mem_singleton.mp hSing]
    have hLift : ∀ {M₁ M₂}, (∀ x ∈ M₁, x.1 = []) → CRun T mask M₁ M₂ →
        Relation.ReflTransGen (GuardedMultisetStep TargetSrt.atom (compileHOGSLTDepth T mask 0)) M₁ M₂ := by
      intro M₁ M₂ hCl1 hR
      induction hR with
      | refl => exact .refl
      | tail hPref hLast ih =>
          have hClMid : ∀ {A B}, (∀ x ∈ A, x.1 = []) → CRun T mask A B → ∀ x ∈ B, x.1 = [] := by
            intro A B hClA hAB
            induction hAB with
            | refl => exact hClA
            | tail _ hStep ih' => exact (hClosedStep ih' hStep).2
          exact ih.tail (hClosedStep (hClMid hCl1 hPref) hLast).1
    exact guarded_bisim_runs_forward hFin.2.2 hInit (hLift hClStart hCRun)

/-- **Honest Infinitary Binder-Schema Characterization (`compileHOGSLT_depth_infinite_when_binders`)**:
When `Sg.Binder` is nonempty, `compileHOGSLT T mask` contains a distinct depth-indexed
binder-entry rule at `List.replicate d .tm` for every `d : ℕ` (injecting `ℕ` into
`(compileHOGSLT T mask).Site`), so the full unbounded-depth program is a countable union
of finite depth slices `compileHOGSLTDepth T mask d`. -/
theorem compileHOGSLT_depth_infinite_when_binders (T : Theory Sg Judg)
    (mask : DepNode Judg → Prop) [Nonempty Sg.Binder] :
    ∃ f : ℕ → (compileHOGSLT T mask).Site, Function.Injective f := by
  classical
  obtain ⟨l⟩ := ‹Nonempty Sg.Binder›
  by_cases hCF : ¬ mask .eqStep ∨ ¬ mask .rewriteStep
  · refine ⟨fun d => ⟨ruleFocusBinderEnterAt (List.replicate d .tm) l,
      .focusBinderEnter (List.replicate d .tm) l hCF⟩, ?_⟩
    intro d₁ d₂ hEq
    have hRuleEq : ruleFocusBinderEnterAt (Sg := Sg) (Judg := Judg) (List.replicate d₁ .tm) l =
        ruleFocusBinderEnterAt (List.replicate d₂ .tm) l := congrArg Subtype.val hEq
    have hLen := congrArg (fun r : Rule (Terms TSig) => r.body.take.head?.map fun o => o.1.length) hRuleEq
    simpa [ruleFocusBinderEnterAt, observe] using hLen
  · have hH : mask .eqStep ∨ mask .rewriteStep := by
      by_contra hNot; exact hCF (.inl fun h => hNot (.inl h))
    refine ⟨fun d => ⟨ruleFocusHBinderEnterAt (List.replicate d .tm) l,
      .focusHBinderEnter (List.replicate d .tm) l hH⟩, ?_⟩
    intro d₁ d₂ hEq
    have hRuleEq : ruleFocusHBinderEnterAt (Sg := Sg) (Judg := Judg) (List.replicate d₁ .tm) l =
        ruleFocusHBinderEnterAt (List.replicate d₂ .tm) l := congrArg Subtype.val hEq
    have hLen := congrArg (fun r : Rule (Terms TSig) => r.body.take.head?.map fun o => o.1.length) hRuleEq
    simpa [ruleFocusHBinderEnterAt, observe] using hLen

end Audit

end SiteFinitenessAudit

/-! ### Section 6c: Simple-Path Visited-Continuation `~>*` Adequacy & Cycle Breaking -/

namespace SimplePaths

open GuardedBridge HOGSLT Compilation

/-- Visited-list simple path relation `SimplePath R vis s t`:
tracks every already-visited term in `vis` so cycles cannot loop while preserving reachability. -/
inductive SimplePath {α : Type} (R : α → α → Prop) : List α → α → α → Prop where
  | stay {vis : List α} {s : α} : SimplePath R vis s s
  | step {vis : List α} {s y t : α} :
      R s y → y ∉ s :: vis → SimplePath R (s :: vis) y t → SimplePath R vis s t

/-- Step-counted simple path relation tracking exact step count `len`. -/
inductive SimplePathLen {α : Type} (R : α → α → Prop) : List α → ℕ → α → α → Prop where
  | stay {vis : List α} {s : α} : SimplePathLen R vis 0 s s
  | step {vis : List α} {n : ℕ} {s y t : α} :
      R s y → y ∉ s :: vis → SimplePathLen R (s :: vis) n y t →
      SimplePathLen R vis (n + 1) s t

theorem simplePath_iff_exists_len {α : Type} {R : α → α → Prop} {vis : List α} {s t : α} :
    SimplePath R vis s t ↔ ∃ n, SimplePathLen R vis n s t := by
  constructor
  · intro h
    induction h with
    | stay => exact ⟨0, .stay⟩
    | step h1 hNot _ ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, .step h1 hNot hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | stay => exact .stay
    | step h1 hNot _ ih => exact .step h1 hNot ih

theorem simplePath_to_reflTransGen {α : Type} {R : α → α → Prop} {vis : List α} {s t : α}
    (h : SimplePath R vis s t) : Relation.ReflTransGen R s t := by
  induction h with
  | stay => exact .refl
  | step h1 _ _ ih => exact .head h1 ih

/-- Auxiliary `n`-step trace whose every visited node lies outside `vis`. -/
private inductive StepNAvoid {α : Type} (R : α → α → Prop) (vis : List α) : ℕ → α → α → Prop where
  | zero {x : α} : x ∉ vis → StepNAvoid R vis 0 x x
  | succ {n : ℕ} {x y z : α} :
      x ∉ vis → R x y → StepNAvoid R vis n y z → StepNAvoid R vis (n + 1) x z

private theorem stepNAvoid_head_notMem {α : Type} {R : α → α → Prop} {vis : List α}
    {n : ℕ} {x z : α} (h : StepNAvoid R vis n x z) : x ∉ vis := by
  cases h with
  | zero hx => exact hx
  | succ hx _ _ => exact hx

/-- Cycle-splicing decomposition at the last occurrence of `a`: either `a` never occurs
along the trace, or `a = z`, or there is a strictly shorter suffix after the last `a`
that never revisits `a :: vis`. -/
private theorem stepNAvoid_split_last {α : Type} {R : α → α → Prop} {vis : List α} (a : α) :
    ∀ {n : ℕ} {x z : α}, StepNAvoid R vis n x z →
      StepNAvoid R (a :: vis) n x z ∨
      (a = z ∨ ∃ m < n, ∃ y, R a y ∧ StepNAvoid R (a :: vis) m y z)
  | _, _, _, .zero (x := x) hx => by
      classical
      by_cases hxa : x = a
      · exact .inr (.inl hxa.symm)
      · exact .inl (.zero (by simp [hx, hxa]))
  | _, _, _, .succ (n := n') (x := x) (y := y) hx hxy hRest => by
      classical
      rcases stepNAvoid_split_last a hRest with hRestAv | (hEq | ⟨m, hm, y', hR, hAv⟩)
      · by_cases hxa : x = a
        · subst hxa
          exact .inr (.inr ⟨n', Nat.lt_succ_self n', y, hxy, hRestAv⟩)
        · exact .inl (.succ (by simp [hx, hxa]) hxy hRestAv)
      · exact .inr (.inl hEq)
      · exact .inr (.inr ⟨m, Nat.lt_succ_of_lt hm, y', hR, hAv⟩)

private theorem stepNAvoid_to_simplePath {α : Type} {R : α → α → Prop} :
    ∀ (n : ℕ) {vis : List α} {s t : α}, StepNAvoid R vis n s t → SimplePath R vis s t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro vis s t hAv
      rcases stepNAvoid_split_last s hAv with hContra | (rfl | ⟨m, hm, y, hsy, hRest⟩)
      · exact absurd List.mem_cons_self (stepNAvoid_head_notMem hContra)
      · exact .stay
      · exact .step hsy (stepNAvoid_head_notMem hRest) (ih m hm hRest)

private theorem stepN_to_stepNAvoid_nil {α : Type} {R : α → α → Prop} {n : ℕ} {s t : α}
    (h : StepN R n s t) : StepNAvoid R [] n s t := by
  induction h with
  | zero => exact .zero (by simp)
  | succ h1 _ ih => exact .succ (by simp) h1 ih

/-- **Exact Simple-Path Reachability Equivalence (`simplePath_iff_reflTransGen`)**:
tracking visited nodes in the continuation preserves EVERY reachable target! -/
theorem simplePath_iff_reflTransGen {α : Type} (R : α → α → Prop) (s t : α) :
    SimplePath R [] s t ↔ Relation.ReflTransGen R s t :=
  ⟨simplePath_to_reflTransGen, fun h =>
    let ⟨_, hn⟩ := reflTransGen_to_stepN h
    stepNAvoid_to_simplePath _ (stepN_to_stepNAvoid_nil hn)⟩

/-- Every simple path of length `n` inside a finite reachable set `S` satisfies
`vis.length + n + 1 ≤ S.card` (preventing infinite looping on cyclic rewrite graphs!). -/
theorem simplePathLen_bound_finset {α : Type} [DecidableEq α] {R : α → α → Prop}
    (S : Finset α) :
    ∀ {vis : List α} {n : ℕ} {s t : α},
      SimplePathLen R vis n s t →
      vis.Nodup → (∀ x ∈ vis, x ∈ S) → s ∈ S → s ∉ vis →
      (∀ u v, u ∈ S → R u v → v ∈ S) →
      vis.length + n < S.card
  | vis, 0, s, _, .stay, hNd, hSub, hsS, hsNot, _ => by
      have hNd' : (s :: vis).Nodup := List.nodup_cons.mpr ⟨hsNot, hNd⟩
      have hSub' : (s :: vis).toFinset ⊆ S := by
        intro x hx
        rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hxV
        · exact hsS
        · exact hSub x hxV
      have hCard : (s :: vis).length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hNd']
        exact Finset.card_le_card hSub'
      simp only [List.length_cons] at hCard
      omega
  | vis, n + 1, s, _, .step hsy hyNot hRest, hNd, hSub, hsS, hsNot, hClosed => by
      have hNd' : (s :: vis).Nodup := List.nodup_cons.mpr ⟨hsNot, hNd⟩
      have hSub' : ∀ x ∈ s :: vis, x ∈ S := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxV
        · exact hsS
        · exact hSub x hxV
      have hyS : _ ∈ S := hClosed s _ hsS hsy
      have hIH := simplePathLen_bound_finset S hRest hNd' hSub' hyS hyNot hClosed
      simp only [List.length_cons] at hIH
      omega

theorem simplePath_length_lt_card {α : Type} [DecidableEq α] {R : α → α → Prop}
    (S : Finset α) {n : ℕ} {s t : α}
    (hPath : SimplePathLen R [] n s t) (hsS : s ∈ S)
    (hClosed : ∀ u v, u ∈ S → R u v → v ∈ S) : n < S.card := by
  simpa using simplePathLen_bound_finset S hPath List.nodup_nil (fun _ h => nomatch h) hsS (by simp) hClosed

/-- **Simple-Path Visited-Continuation `~>*` Adequacy Theorem (`path_simple_visited_adequate`)**:
For ANY conditional HO Ind(GSLT) theory `T` and ANY on-demand `ScopedLowerBackground`:
simple visited-tracking paths `SimplePath (StepModEq ...) [] s t`, unrestricted paths
`PathModEq ... s t`, and compiled nondeterministic `RuleSyntax.Transition` reachability
`CompiledReaches ... (gReachM ... s t ...)` are ALL pairwise equivalent! -/
theorem path_simple_visited_adequate {Sg : HOSig} {Judg : Type}
    {T : Theory Sg Judg} {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Q : LowerQuery Sg Judg → Prop}
    {bgList : List (ScopedAtom (targetSig Sg Judg) .atom)}
    (hBg : ScopedLowerBackground mask Lower Q (Multiset.ofList bgList))
    {Γ : Ctx (targetSig Sg Judg)} (s t : Term (targetSig Sg Judg) Γ .tm)
    (hQ : CheckedAbsentAlong T mask bgList (gReachM mask s t gHNil (gQCont0 gOk)) Q) :
    (SimplePath (StepModEq T mask Lower gHNil) [] s t ↔
      PathModEq T mask Lower gHNil s t) ∧
    (SimplePath (StepModEq T mask Lower gHNil) [] s t ↔
      CompiledReaches T mask bgList (gReachM mask s t gHNil (gQCont0 gOk)) gOk) := by
  have h1 : SimplePath (StepModEq T mask Lower gHNil) [] s t ↔
      PathModEq T mask Lower gHNil s t :=
    (simplePath_iff_reflTransGen (StepModEq T mask Lower gHNil) s t).trans
      (pathModEq_iff_reflTransGen T mask Lower gHNil s t).symm
  have h2 := (unified_step_and_path_adequate (T := T) hBg (Γ := Γ)).2.1 s t hQ
  exact ⟨h1, h1.trans h2.symm⟩

end SimplePaths

/-! ### Section 6d: Pillar 6 — Positive & Negative Separating Controls (Pure Constructive Proofs) -/

namespace Controls

open GuardedBridge ReflectionSeparation HOGSLT Compilation TableCollapse
open InfiniteSearchBoundary SiteFinitenessAudit SimplePaths

/-- Helper: empty metavariable environment for `arities = []`. -/
abbrev emptyPatEnv {Sg : HOSig} {Judg : Type} {Γ : Ctx (targetSig Sg Judg)} :
    PatEnv Sg Judg [] Γ := fun m => Fin.elim0 m

/-- Helper: build a ground constant-to-constant rewrite rule `c₁ ~> c₂`. -/
abbrev mkConstRw {Sg : HOSig} {Judg : Type} (c₁ c₂ : Sg.Const) : RewriteDecl Sg Judg where
  arities := []
  lhs := .const c₁
  rhs := .const c₂
  premises := .ok
  lhsMatch := .const (Sg := Sg) c₁
  lhsCov := fun m => Fin.elim0 m

/-- Inversion helper for `JudgDerives` avoiding dependent-index elimination issues. -/
private theorem inv_judg_sem {Sg : HOSig} {Judg : Type} {T : Theory Sg Judg}
    {mask : DepNode Judg → Prop} {Lower : LowerRel Sg Judg}
    {Γ : Ctx (targetSig Sg Judg)} {g : Term (targetSig Sg Judg) Γ .hyp}
    {j : Judg} {a : Term (targetSig Sg Judg) Γ .tm}
    (h : JudgDerives T mask Lower g j a) :
    HypMem j a (maskHyp mask (.judg j) g) ∨
    ∃ inf ∈ T.inferences, inf.head = j ∧
      ∃ env : PatEnv Sg Judg inf.arities Γ,
        evalHOPat env inf.arg = a ∧
        PremiseHolds T mask Lower env Fin.elim0 (maskHyp mask (.judg j) g) inf.premises := by
  generalize hG : SemGoal.judg g j a = goal at h
  cases h with
  | jHyp hM => cases hG; exact .inl hM
  | jInf inf hMem env hP =>
      cases hG
      exact .inr ⟨inf, hMem, rfl, env, rfl, hP⟩

/-- Inversion helper for `OneRawStep` on a constant term `gConst c` (using variable-indexed generalization). -/
private theorem inv_oneRaw_const {Sg : HOSig} {Judg : Type} {T : Theory Sg Judg}
    {mask : DepNode Judg → Prop} {Lower : LowerRel Sg Judg}
    {Γ : Ctx (targetSig Sg Judg)} {g : Term (targetSig Sg Judg) Γ .hyp}
    {c : Sg.Const} {u : Term (targetSig Sg Judg) Γ .tm}
    (h : OneRawStep T mask Lower g (gConst c) u) :
    ∃ rw ∈ T.rewrites, ∃ env : PatEnv Sg Judg rw.arities Γ,
      evalHOPat env rw.lhs = gConst c ∧ evalHOPat env rw.rhs = u ∧
      PremiseHolds T mask Lower env Fin.elim0 (maskHyp mask .rewriteStep g) rw.premises := by
  suffices ∀ {s : Term (targetSig Sg Judg) Γ .tm},
      OneRawStep T mask Lower g s u → s = gConst c →
      ∃ rw ∈ T.rewrites, ∃ env : PatEnv Sg Judg rw.arities Γ,
        evalHOPat env rw.lhs = gConst c ∧ evalHOPat env rw.rhs = u ∧
        PremiseHolds T mask Lower env Fin.elim0 (maskHyp mask .rewriteStep g) rw.premises from
    this h rfl
  intro s hR hs
  generalize hG : SemGoal.oneRaw g s u = goal at hR
  cases hR with
  | rwRule rw hMem env hP =>
      cases hG
      exact ⟨rw, hMem, env, hs, rfl, hP⟩
  | rwCongUnary _ _ => cases hG; cases hs
  | rwCongBinL _ _ => cases hG; cases hs
  | rwCongBinR _ _ => cases hG; cases hs
  | rwCongBinder _ _ => cases hG; cases hs
  | rwCongBindBinL _ _ => cases hG; cases hs
  | rwCongBindBinR _ _ => cases hG; cases hs
  | rwCongCConsHd _ => cases hG; cases hs
  | rwCongCConsTl _ => cases hG; cases hs

/-- Inversion helper for `OneRawStep` on a unary term `gUnary u a`. -/
private theorem inv_oneRaw_unary {Sg : HOSig} {Judg : Type} {T : Theory Sg Judg}
    {mask : DepNode Judg → Prop} {Lower : LowerRel Sg Judg}
    {Γ : Ctx (targetSig Sg Judg)} {g : Term (targetSig Sg Judg) Γ .hyp}
    {u : Sg.Unary} {a t : Term (targetSig Sg Judg) Γ .tm}
    (h : OneRawStep T mask Lower g (gUnary u a) t) :
    (∃ rw ∈ T.rewrites, ∃ env : PatEnv Sg Judg rw.arities Γ,
      evalHOPat env rw.lhs = gUnary u a ∧ evalHOPat env rw.rhs = t ∧
      PremiseHolds T mask Lower env Fin.elim0 (maskHyp mask .rewriteStep g) rw.premises) ∨
    (∃ a', t = gUnary u a' ∧ OneRawStep T mask Lower g a a') := by
  suffices ∀ {s : Term (targetSig Sg Judg) Γ .tm},
      OneRawStep T mask Lower g s t → s = gUnary u a →
      (∃ rw ∈ T.rewrites, ∃ env : PatEnv Sg Judg rw.arities Γ,
        evalHOPat env rw.lhs = gUnary u a ∧ evalHOPat env rw.rhs = t ∧
        PremiseHolds T mask Lower env Fin.elim0 (maskHyp mask .rewriteStep g) rw.premises) ∨
      (∃ a', t = gUnary u a' ∧ OneRawStep T mask Lower g a a') from
    this h rfl
  intro s hR hs
  generalize hG : SemGoal.oneRaw g s t = goal at hR
  cases hR with
  | rwRule rw hMem env hP =>
      cases hG
      exact .inl ⟨rw, hMem, env, hs, rfl, hP⟩
  | rwCongUnary u' hSub =>
      cases hG
      have hU : u' = u := TargetOp.tUnary.inj (Term.op.inj hs).1
      subst hU
      have hA : _ = a := (Args.cons.inj (eq_of_heq (Term.op.inj hs).2)).1
      subst hA
      exact .inr ⟨_, rfl, hSub⟩
  | rwCongBinL _ _ => cases hG; cases hs
  | rwCongBinR _ _ => cases hG; cases hs
  | rwCongBinder _ _ => cases hG; cases hs
  | rwCongBindBinL _ _ => cases hG; cases hs
  | rwCongBindBinR _ _ => cases hG; cases hs
  | rwCongCConsHd _ => cases hG; cases hs
  | rwCongCConsTl _ => cases hG; cases hs

/-- Inversion helper for `OneEqStep` on a binder term `gBinder l b`. -/
private theorem inv_oneEq_binder {Sg : HOSig} {Judg : Type} {T : Theory Sg Judg}
    {mask : DepNode Judg → Prop} {Lower : LowerRel Sg Judg}
    {Γ : Ctx (targetSig Sg Judg)} {g : Term (targetSig Sg Judg) Γ .hyp}
    {l : Sg.Binder} {b : Term (targetSig Sg Judg) (.tm :: Γ) .tm}
    {t : Term (targetSig Sg Judg) Γ .tm}
    (h : OneEqStep T mask Lower g (gBinder l b) t) :
    (∃ eq ∈ T.equations, ∃ env : PatEnv Sg Judg eq.arities Γ,
      evalHOPat env eq.lhs = gBinder l b ∧ evalHOPat env eq.rhs = t ∧
      PremiseHolds T mask Lower env Fin.elim0 (maskHyp mask .eqStep g) eq.premises) ∨
    (∃ eq ∈ T.equations, ∃ env : PatEnv Sg Judg eq.arities Γ,
      evalHOPat env eq.rhs = gBinder l b ∧ evalHOPat env eq.lhs = t ∧
      PremiseHolds T mask Lower env Fin.elim0 (maskHyp mask .eqStep g) eq.premises) ∨
    (∃ b', t = gBinder l b' ∧ OneEqStep T mask Lower (weaken g) b b') := by
  suffices ∀ {s : Term (targetSig Sg Judg) Γ .tm},
      OneEqStep T mask Lower g s t → s = gBinder l b →
      (∃ eq ∈ T.equations, ∃ env : PatEnv Sg Judg eq.arities Γ,
        evalHOPat env eq.lhs = gBinder l b ∧ evalHOPat env eq.rhs = t ∧
        PremiseHolds T mask Lower env Fin.elim0 (maskHyp mask .eqStep g) eq.premises) ∨
      (∃ eq ∈ T.equations, ∃ env : PatEnv Sg Judg eq.arities Γ,
        evalHOPat env eq.rhs = gBinder l b ∧ evalHOPat env eq.lhs = t ∧
        PremiseHolds T mask Lower env Fin.elim0 (maskHyp mask .eqStep g) eq.premises) ∨
      (∃ b', t = gBinder l b' ∧ OneEqStep T mask Lower (weaken g) b b') from
    this h rfl
  intro s hE hs
  generalize hG : SemGoal.oneEq g s t = goal at hE
  cases hE with
  | eqFwd eq hMem env hP => cases hG; exact .inl ⟨eq, hMem, env, hs, rfl, hP⟩
  | eqRev eq hMem env hP => cases hG; exact .inr (.inl ⟨eq, hMem, env, hs, rfl, hP⟩)
  | eqCongBinder l' hSub =>
      cases hG
      have hL : l' = l := TargetOp.tBinder.inj (Term.op.inj hs).1
      subst hL
      have hB : _ = b := (Args.cons.inj (eq_of_heq (Term.op.inj hs).2)).1
      subst hB
      exact .inr (.inr ⟨_, rfl, hSub⟩)
  | eqCongUnary _ _ => cases hG; cases hs
  | eqCongBinL _ _ => cases hG; cases hs
  | eqCongBinR _ _ => cases hG; cases hs
  | eqCongBindBinL _ _ => cases hG; cases hs
  | eqCongBindBinR _ _ => cases hG; cases hs
  | eqCongCConsHd _ => cases hG; cases hs
  | eqCongCConsTl _ => cases hG; cases hs

/-- Inversion helper for `OneEqStep` on a binary term `gBinary b x y`. -/
private theorem inv_oneEq_binary {Sg : HOSig} {Judg : Type} {T : Theory Sg Judg}
    {mask : DepNode Judg → Prop} {Lower : LowerRel Sg Judg}
    {Γ : Ctx (targetSig Sg Judg)} {g : Term (targetSig Sg Judg) Γ .hyp}
    {b : Sg.Binary} {x y t : Term (targetSig Sg Judg) Γ .tm}
    (h : OneEqStep T mask Lower g (gBinary b x y) t) :
    (∃ eq ∈ T.equations, ∃ env : PatEnv Sg Judg eq.arities Γ,
      evalHOPat env eq.lhs = gBinary b x y ∧ evalHOPat env eq.rhs = t) ∨
    (∃ eq ∈ T.equations, ∃ env : PatEnv Sg Judg eq.arities Γ,
      evalHOPat env eq.rhs = gBinary b x y ∧ evalHOPat env eq.lhs = t) ∨
    (∃ x', t = gBinary b x' y ∧ OneEqStep T mask Lower g x x') ∨
    (∃ y', t = gBinary b x y' ∧ OneEqStep T mask Lower g y y') := by
  suffices ∀ {s : Term (targetSig Sg Judg) Γ .tm},
      OneEqStep T mask Lower g s t → s = gBinary b x y →
      (∃ eq ∈ T.equations, ∃ env : PatEnv Sg Judg eq.arities Γ,
        evalHOPat env eq.lhs = gBinary b x y ∧ evalHOPat env eq.rhs = t) ∨
      (∃ eq ∈ T.equations, ∃ env : PatEnv Sg Judg eq.arities Γ,
        evalHOPat env eq.rhs = gBinary b x y ∧ evalHOPat env eq.lhs = t) ∨
      (∃ x', t = gBinary b x' y ∧ OneEqStep T mask Lower g x x') ∨
      (∃ y', t = gBinary b x y' ∧ OneEqStep T mask Lower g y y') from
    this h rfl
  intro s hE hs
  generalize hG : SemGoal.oneEq g s t = goal at hE
  cases hE with
  | eqFwd eq hMem env _ => cases hG; exact .inl ⟨eq, hMem, env, hs, rfl⟩
  | eqRev eq hMem env _ => cases hG; exact .inr (.inl ⟨eq, hMem, env, hs, rfl⟩)
  | eqCongBinL b' hSub =>
      cases hG
      have hB : b' = b := TargetOp.tBinary.inj (Term.op.inj hs).1
      subst hB
      have hArgs := Args.cons.inj (eq_of_heq (Term.op.inj hs).2)
      have hX : _ = x := hArgs.1
      have hY : _ = y := (Args.cons.inj hArgs.2).1
      subst hX; subst hY
      exact .inr (.inr (.inl ⟨_, rfl, hSub⟩))
  | eqCongBinR b' hSub =>
      cases hG
      have hB : b' = b := TargetOp.tBinary.inj (Term.op.inj hs).1
      subst hB
      have hArgs := Args.cons.inj (eq_of_heq (Term.op.inj hs).2)
      have hX : _ = x := hArgs.1
      have hY : _ = y := (Args.cons.inj hArgs.2).1
      subst hX; subst hY
      exact .inr (.inr (.inr ⟨_, rfl, hSub⟩))
  | eqCongUnary _ _ => cases hG; cases hs
  | eqCongBinder _ _ => cases hG; cases hs
  | eqCongBindBinL _ _ => cases hG; cases hs
  | eqCongBindBinR _ _ => cases hG; cases hs
  | eqCongCConsHd _ => cases hG; cases hs
  | eqCongCConsTl _ => cases hG; cases hs

/-- Helper: in any theory with empty equations, `EqEquiv` is strict equality. -/
private theorem eqEquiv_eq_of_no_equations {Sg : HOSig} {Judg : Type}
    {T : Theory Sg Judg} (hNoEq : T.equations = []) {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} :
    ∀ {goal : SemGoal Sg Judg}, Derives T mask Lower goal →
      (match goal with
      | .oneEq _ _ _ => False
      | .eqEquiv _ s t => s = t
      | _ => True) := by
  intro goal hd
  induction hd with
  | eqFwd eq hMem _ _ => rw [hNoEq] at hMem; exact nomatch hMem
  | eqRev eq hMem _ _ => rw [hNoEq] at hMem; exact nomatch hMem
  | eqCongUnary _ _ ih => exact ih
  | eqCongBinL _ _ ih => exact ih
  | eqCongBinR _ _ ih => exact ih
  | eqCongBinder _ _ ih => exact ih
  | eqCongBindBinL _ _ ih => exact ih
  | eqCongBindBinR _ _ ih => exact ih
  | eqCongCConsHd _ ih => exact ih
  | eqCongCConsTl _ ih => exact ih
  | eqRefl _ => rfl
  | eqStep _ _ ih1 _ => exact ih1.elim
  | _ => trivial

/-- Helper: if a closed term `s` has no outgoing `OneRawStep` and `T.equations = []`,
then `s` has no outgoing `StepModEq`, and `PathModEq s t → t = s`. -/
private theorem pathModEq_stuck {Sg : HOSig} {Judg : Type}
    {T : Theory Sg Judg} (hNoEq : T.equations = []) {mask : DepNode Judg → Prop}
    {Lower : LowerRel Sg Judg} {Γ : Ctx (targetSig Sg Judg)}
    {g : Term (targetSig Sg Judg) Γ .hyp} {s t : Term (targetSig Sg Judg) Γ .tm}
    (hNoRaw : ∀ u, ¬ OneRawStep T mask Lower g s u)
    (hPath : PathModEq T mask Lower g s t) : t = s := by
  cases hPath with
  | pathRefl _ => rfl
  | pathStep hStep _ =>
      cases hStep with
      | stepModMk hE1 hRaw _ =>
          have hEq1 : s = _ := eqEquiv_eq_of_no_equations hNoEq hE1
          subst hEq1
          exact (hNoRaw _ hRaw).elim

/-! #### Positive Control 1: Associativity & Commutativity Enabling a Deep Rewrite -/

abbrev ACSig : HOSig where
  Const := Fin 4
  Unary := Unit
  Binary := Unit
  Binder := Empty
  BindBin := Empty

abbrev acA : Term (targetSig ACSig Empty) [] .tm := gConst (0 : Fin 4)
abbrev acB : Term (targetSig ACSig Empty) [] .tm := gConst (1 : Fin 4)
abbrev acC : Term (targetSig ACSig Empty) [] .tm := gConst (2 : Fin 4)
abbrev acHit : Term (targetSig ACSig Empty) [] .tm := gConst (3 : Fin 4)
abbrev acBox (t : Term (targetSig ACSig Empty) [] .tm) : Term (targetSig ACSig Empty) [] .tm := gUnary () t
abbrev acJoin (a b : Term (targetSig ACSig Empty) [] .tm) : Term (targetSig ACSig Empty) [] .tm := gBinary () a b

abbrev eqACAssoc : EqDecl ACSig Empty where
  arities := [0, 0, 0]
  lhs := .binary () (.binary () (.meta0 ⟨0, by simp⟩ rfl) (.meta0 ⟨1, by simp⟩ rfl)) (.meta0 ⟨2, by simp⟩ rfl)
  rhs := .binary () (.meta0 ⟨0, by simp⟩ rfl) (.binary () (.meta0 ⟨1, by simp⟩ rfl) (.meta0 ⟨2, by simp⟩ rfl))
  premises := .ok
  lhsMatch := .binary (Sg := ACSig) () (.binary (Sg := ACSig) () (.meta0 (Sg := ACSig) (δ := 0) ⟨0, by simp⟩ rfl) (.meta0 (Sg := ACSig) (δ := 0) ⟨1, by simp⟩ rfl)) (.meta0 (Sg := ACSig) (δ := 0) ⟨2, by simp⟩ rfl)
  rhsMatch := .binary (Sg := ACSig) () (.meta0 (Sg := ACSig) (δ := 0) ⟨0, by simp⟩ rfl) (.binary (Sg := ACSig) () (.meta0 (Sg := ACSig) (δ := 0) ⟨1, by simp⟩ rfl) (.meta0 (Sg := ACSig) (δ := 0) ⟨2, by simp⟩ rfl))
  lhsCov := fun m => by
    match m with
    | ⟨0, _⟩ => exact .inl (.inl rfl)
    | ⟨1, _⟩ => exact .inl (.inr rfl)
    | ⟨2, _⟩ => exact .inr rfl
  rhsCov := fun m => by
    match m with
    | ⟨0, _⟩ => exact .inl rfl
    | ⟨1, _⟩ => exact .inr (.inl rfl)
    | ⟨2, _⟩ => exact .inr (.inr rfl)

abbrev eqACComm : EqDecl ACSig Empty where
  arities := [0, 0]
  lhs := .binary () (.meta0 ⟨0, by simp⟩ rfl) (.meta0 ⟨1, by simp⟩ rfl)
  rhs := .binary () (.meta0 ⟨1, by simp⟩ rfl) (.meta0 ⟨0, by simp⟩ rfl)
  premises := .ok
  lhsMatch := .binary (Sg := ACSig) () (.meta0 (Sg := ACSig) (δ := 0) ⟨0, by simp⟩ rfl) (.meta0 (Sg := ACSig) (δ := 0) ⟨1, by simp⟩ rfl)
  rhsMatch := .binary (Sg := ACSig) () (.meta0 (Sg := ACSig) (δ := 0) ⟨1, by simp⟩ rfl) (.meta0 (Sg := ACSig) (δ := 0) ⟨0, by simp⟩ rfl)
  lhsCov := fun m => by
    match m with
    | ⟨0, _⟩ => exact .inl rfl
    | ⟨1, _⟩ => exact .inr rfl
  rhsCov := fun m => by
    match m with
    | ⟨0, _⟩ => exact .inr rfl
    | ⟨1, _⟩ => exact .inl rfl

abbrev rwACJoinHit : RewriteDecl ACSig Empty where
  arities := []
  lhs := .binary () (.const (0 : Fin 4)) (.const (2 : Fin 4))
  rhs := .const (3 : Fin 4)
  premises := .ok
  lhsMatch := .binary (Sg := ACSig) () (.const (Sg := ACSig) (0 : Fin 4)) (.const (Sg := ACSig) (2 : Fin 4))
  lhsCov := fun m => Fin.elim0 m

abbrev ACTheory : Theory ACSig Empty where
  equations := [eqACAssoc, eqACComm]
  rewrites := [rwACJoinHit]
  inferences := []

/-- **Positive Control 1 (`posControl_ac_deep_rewrite`)**:
Non-terminating, non-confluent associativity + commutativity equations enable a rewrite
deep inside `Box(Join(Join(A, B), C)) ~> Box(Join(B, Hit))` in both `StepModEq` AND
compiled nondeterministic `RuleSyntax.Transition`! -/
theorem posControl_ac_deep_rewrite :
    StepModEq ACTheory (hypLive ACTheory) (StratLower ACTheory (hypLive ACTheory) 0)
      gHNil (acBox (acJoin (acJoin acA acB) acC)) (acBox (acJoin acB acHit)) ∧
    CompiledReaches ACTheory (hypLive ACTheory) []
      (gFocusM (hypLive ACTheory) .rewriteStep gMStep
        (acBox (acJoin (acJoin acA acB) acC)) gHNil (gQCont1 (gDone (.var .zero))))
      (gDone (acBox (acJoin acB acHit))) := by
  let envComm : PatEnv ACSig Empty [0, 0] [] :=
    fun | ⟨0, _⟩ => acA | ⟨1, _⟩ => acB
  let envAssoc : PatEnv ACSig Empty [0, 0, 0] [] :=
    fun | ⟨0, _⟩ => acB | ⟨1, _⟩ => acA | ⟨2, _⟩ => acC
  have hStep1 : OneEqStep ACTheory (hypLive ACTheory) (StratLower ACTheory (hypLive ACTheory) 0)
      gHNil (acJoin (acJoin acA acB) acC) (acJoin (acJoin acB acA) acC) :=
    .eqCongBinL () (.eqFwd eqACComm (List.mem_cons_of_mem _ List.mem_cons_self) envComm .pOk)
  have hStep2 : OneEqStep ACTheory (hypLive ACTheory) (StratLower ACTheory (hypLive ACTheory) 0)
      gHNil (acJoin (acJoin acB acA) acC) (acJoin acB (acJoin acA acC)) :=
    .eqFwd eqACAssoc List.mem_cons_self envAssoc .pOk
  have hEqv : EqEquiv ACTheory (hypLive ACTheory) (StratLower ACTheory (hypLive ACTheory) 0)
      (maskHyp (hypLive ACTheory) .eqStep gHNil)
      (acJoin (acJoin acA acB) acC) (acJoin acB (acJoin acA acC)) := by
    rw [maskHyp_nil]
    exact .eqStep hStep1 (.eqStep hStep2 (.eqRefl _))
  have hRaw : OneRawStep ACTheory (hypLive ACTheory) (StratLower ACTheory (hypLive ACTheory) 0)
      gHNil (acJoin acB (acJoin acA acC)) (acJoin acB acHit) :=
    .rwCongBinR () (.rwRule rwACJoinHit List.mem_cons_self emptyPatEnv .pOk)
  have hStep : StepModEq ACTheory (hypLive ACTheory) (StratLower ACTheory (hypLive ACTheory) 0)
      gHNil (acBox (acJoin (acJoin acA acB) acC)) (acBox (acJoin acB acHit)) :=
    stepModEq_congUnary () (.stepModMk hEqv hRaw (.eqRefl _))
  exact ⟨hStep,
    ((condEq_nondet_focus_adequate (scopedLowerBackground_zero ACTheory (hypLive ACTheory)) _ _).2.2
      (checkedAbsentAlong_univ _ _ _ _)).mpr hStep⟩

/-! #### Positive Control 2 & Negative Control 5: Conditional Equation Under Native HO Binder -/

abbrev BindSig : HOSig where
  Const := Bool
  Unary := Empty
  Binary := Bool
  Binder := Unit
  BindBin := Empty

abbrev infBindGuard : InfDecl BindSig Unit where
  head := ()
  arities := []
  arg := .const true
  premises := .ok
  argMatch := .const (Sg := BindSig) true
  argCov := fun m => Fin.elim0 m

abbrev eqBindCond : EqDecl BindSig Unit where
  arities := [0]
  lhs := .binder () (.binary false (.meta0 ⟨0, by simp⟩ rfl) (.bvar ⟨0, by simp⟩))
  rhs := .binder () (.binary true (.meta0 ⟨0, by simp⟩ rfl) (.bvar ⟨0, by simp⟩))
  premises := .judg () (.meta0 ⟨0, by simp⟩ rfl) .ok
  lhsMatch := .binder (Sg := BindSig) () (.binary (Sg := BindSig) false (.meta0 (Sg := BindSig) (δ := 1) ⟨0, by simp⟩ rfl) (.bvar (Sg := BindSig) ⟨0, by simp⟩))
  rhsMatch := .binder (Sg := BindSig) () (.binary (Sg := BindSig) true (.meta0 (Sg := BindSig) (δ := 1) ⟨0, by simp⟩ rfl) (.bvar (Sg := BindSig) ⟨0, by simp⟩))
  lhsCov := fun m => by
    change m = ⟨0, _⟩ ∨ False
    exact .inl (Fin.ext (Nat.lt_one_iff.mp m.2))
  rhsCov := fun m => by
    change m = ⟨0, _⟩ ∨ False
    exact .inl (Fin.ext (Nat.lt_one_iff.mp m.2))

abbrev BindTheory : Theory BindSig Unit where
  equations := [eqBindCond]
  rewrites := []
  inferences := [infBindGuard]

abbrev bindLamF (c : Bool) : Term (targetSig BindSig Unit) [] .tm :=
  gBinder () (gBinary false (gConst c) (.var .zero))

abbrev bindLamG (c : Bool) : Term (targetSig BindSig Unit) [] .tm :=
  gBinder () (gBinary true (gConst c) (.var .zero))

/-- **Positive Control 2 (`posControl_condEq_under_binder`)**:
Conditional equation `if Guard(x) then λy. F(x, y) = λy. G(x, y)` fires on `Good = true`,
preserving binder `y = .var .zero` capture-free, in both `OneEqStep` AND compiled
`RuleSyntax.Transition`! -/
theorem posControl_condEq_under_binder :
    OneEqStep BindTheory (hypLive BindTheory) (StratLower BindTheory (hypLive BindTheory) 0)
      gHNil (bindLamF true) (bindLamG true) ∧
    CompiledReaches BindTheory (hypLive BindTheory) []
      (gFocusM (hypLive BindTheory) .eqStep gMSame (bindLamF true) gHNil (gQCont1 (gDone (.var .zero))))
      (gDone (bindLamG true)) := by
  let env : PatEnv BindSig Unit [0] [] := fun | ⟨0, _⟩ => gConst true
  have hOne : OneEqStep BindTheory (hypLive BindTheory) (StratLower BindTheory (hypLive BindTheory) 0)
      gHNil (bindLamF true) (bindLamG true) := by
    refine .eqFwd eqBindCond List.mem_cons_self env ?_
    refine .pJudg ?_ .pOk
    exact .jInf infBindGuard List.mem_cons_self emptyPatEnv .pOk
  exact ⟨hOne,
    ((condEq_nondet_focus_adequate (scopedLowerBackground_zero BindTheory (hypLive BindTheory)) _ _).1
      (checkedAbsentAlong_univ _ _ _ _)).mpr hOne⟩

/-- **Negative Control 5 (`negControl_condEq_under_binder_failed_guard`)**:
When `Guard(Bad)` fails (`Bad = false`), `λy. F(Bad, y)` CANNOT rewrite to `λy. G(Bad, y)`
in `OneEqStep` OR in compiled `RuleSyntax.Transition`! -/
theorem negControl_condEq_under_binder_failed_guard :
    ¬ OneEqStep BindTheory (hypLive BindTheory) (StratLower BindTheory (hypLive BindTheory) 0)
      gHNil (bindLamF false) (bindLamG false) ∧
    ¬ CompiledReaches BindTheory (hypLive BindTheory) []
      (gFocusM (hypLive BindTheory) .eqStep gMSame (bindLamF false) gHNil (gQCont1 (gDone (.var .zero))))
      (gDone (bindLamG false)) := by
  have hNot : ¬ OneEqStep BindTheory (hypLive BindTheory) (StratLower BindTheory (hypLive BindTheory) 0)
      gHNil (bindLamF false) (bindLamG false) := by
    intro h
    rcases inv_oneEq_binder h with
        ⟨eq, hMem, env, hLhs, _, hPrem⟩ |
        ⟨eq, hMem, env, hRhs, _, _⟩ |
        ⟨b', hEqT, hSub⟩
    · obtain rfl := List.mem_singleton.mp hMem
      let e0 : Term (targetSig BindSig Unit) [] .tm := env ⟨0, by simp⟩
      have hBodyEq : gBinary false (weakenTermBy 1 e0) (.var .zero) =
          gBinary false (gConst false) (.var .zero) :=
        (Args.cons.inj (eq_of_heq (Term.op.inj hLhs).2)).1
      have hWkEq : weakenTermBy 1 e0 = gConst false :=
        (Args.cons.inj (eq_of_heq (Term.op.inj hBodyEq).2)).1
      have hEnvEq : e0 = gConst false := by
        cases hE : e0 with
        | var v => cases v
        | op o args =>
            rw [hE] at hWkEq
            have hO : o = .tConst false := (Term.op.inj hWkEq).1
            subst hO
            cases args
            rfl
      cases hPrem with
      | pJudg hJ _ =>
          rw [evalPatAt_zero] at hJ
          have hMeta0 : evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = e0 :=
            OSLF.Binding.rename_id _
          rw [hMeta0, hEnvEq, maskHyp_nil, maskHyp_nil] at hJ
          rcases inv_judg_sem hJ with hMemH | ⟨inf, hInfM, _, _, hArgEq, _⟩
          · rw [maskHyp_nil] at hMemH
            exact not_hypMem_nil () (gConst (Sg := BindSig) (Judg := Unit) (Γ := []) false) hMemH
          · obtain rfl := List.mem_singleton.mp hInfM
            cases (TargetOp.tConst.inj (Term.op.inj hArgEq).1)
    · obtain rfl := List.mem_singleton.mp hMem
      have hBodyEq : gBinary true (weakenTermBy 1 (env ⟨0, by simp⟩)) (.var .zero) =
          gBinary false (gConst false) (.var .zero) :=
        (Args.cons.inj (eq_of_heq (Term.op.inj hRhs).2)).1
      cases (TargetOp.tBinary.inj (Term.op.inj hBodyEq).1)
    · have hB' : b' = gBinary true (gConst false) (.var .zero) :=
        (Args.cons.inj (eq_of_heq (Term.op.inj hEqT.symm).2)).1
      subst hB'
      rcases inv_oneEq_binary hSub with
          ⟨eq, hMem, _, hLhs, _⟩ | ⟨eq, hMem, _, hRhs, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
      · obtain rfl := List.mem_singleton.mp hMem; cases hLhs
      · obtain rfl := List.mem_singleton.mp hMem; cases hRhs
      · cases (TargetOp.tBinary.inj (Term.op.inj hC).1)
      · cases (TargetOp.tBinary.inj (Term.op.inj hC).1)
  exact ⟨hNot, fun hC => hNot (((condEq_nondet_focus_adequate
    (scopedLowerBackground_zero BindTheory (hypLive BindTheory)) _ _).1
    (checkedAbsentAlong_univ _ _ _ _)).mp hC)⟩

/-! #### Positive Control 3 & Negative Control 4: Multi-Step Pointwise `each` Over 3 Elements -/

abbrev EachSig : HOSig where
  Const := Fin 8
  Unary := Empty
  Binary := Empty
  Binder := Empty
  BindBin := Empty

abbrev EachTheory : Theory EachSig Empty where
  equations := []
  rewrites :=
    [mkConstRw (0 : Fin 8) 1, mkConstRw 1 6,
     mkConstRw 2 3, mkConstRw 3 6,
     mkConstRw 4 5, mkConstRw 5 6]
  inferences := []

abbrev eachRouteBody : HOPremise EachSig Empty [] 1 :=
  .path (.bvar ⟨0, by simp⟩) (.const (6 : Fin 8)) .ok

private theorem each_route_two_steps {c₁ c₂ : Fin 8}
    (h1 : mkConstRw (Sg := EachSig) (Judg := Empty) c₁ c₂ ∈ EachTheory.rewrites)
    (h2 : mkConstRw (Sg := EachSig) (Judg := Empty) c₂ 6 ∈ EachTheory.rewrites) :
    PremiseHolds EachTheory (hypLive EachTheory) (StratLower EachTheory (hypLive EachTheory) 0)
      (emptyPatEnv : PatEnv EachSig Empty [] []) (consVal (gConst c₁) Fin.elim0) gHNil eachRouteBody := by
  refine .pPath ?_ .pOk
  rw [maskHyp_nil]
  have hs1 : StepModEq EachTheory (hypLive EachTheory) (StratLower EachTheory (hypLive EachTheory) 0)
      (Γ := []) gHNil (gConst c₁) (gConst c₂) :=
    .stepModMk (.eqRefl _) (.rwRule (mkConstRw (Sg := EachSig) (Judg := Empty) c₁ c₂) h1 emptyPatEnv .pOk) (.eqRefl _)
  have hs2 : StepModEq EachTheory (hypLive EachTheory) (StratLower EachTheory (hypLive EachTheory) 0)
      (Γ := []) gHNil (gConst c₂) (gConst 6) :=
    .stepModMk (.eqRefl _) (.rwRule (mkConstRw (Sg := EachSig) (Judg := Empty) c₂ 6) h2 emptyPatEnv .pOk) (.eqRefl _)
  exact .pathStep hs1 (.pathStep hs2 (.pathRefl _))

/-- **Positive Control 3 (`posControl_each_multistep_3elem`)**:
Pointwise `each` over a 3-element collection `[A1, A2, A3]` where EVERY element requires a
2-step `~>*` derivation to `Done` succeeds in BOTH `EachHolds` AND compiled native HO
continuation-passing `RuleSyntax.Transition`! -/
theorem posControl_each_multistep_3elem :
    let xs : List (Term (targetSig EachSig Empty) [] .tm) :=
      [gConst (0 : Fin 8), gConst 2, gConst 4]
    let B := evalLowerPremise (hypLive EachTheory) (emptyPatEnv : PatEnv EachSig Empty [] [])
      (eachBodyRen (Γ := [])) (weaken2TmCont0 gHNil) (.var (.succ .zero)) eachRouteBody
    EachHolds EachTheory (hypLive EachTheory) (StratLower EachTheory (hypLive EachTheory) 0)
      emptyPatEnv Fin.elim0 gHNil (collOfList xs) eachRouteBody ∧
    CompiledReaches EachTheory (hypLive EachTheory) []
      (gEach (collOfList xs) (gQPred B) (gQCont0 gOk)) gOk := by
  intro xs B
  have h1 := each_route_two_steps (c₁ := 0) (c₂ := 1) (by simp) (by simp)
  have h2 := each_route_two_steps (c₁ := 2) (c₂ := 3) (by simp) (by simp)
  have h3 := each_route_two_steps (c₁ := 4) (c₂ := 5) (by simp) (by simp)
  have hEach : EachHolds EachTheory (hypLive EachTheory) (StratLower EachTheory (hypLive EachTheory) 0)
      emptyPatEnv Fin.elim0 gHNil (collOfList xs) eachRouteBody :=
    .eCons h1 (.eCons h2 (.eCons h3 .eNil))
  exact ⟨hEach,
    ((each_ho_continuation_adequate (scopedLowerBackground_zero EachTheory (hypLive EachTheory))
      emptyPatEnv gHNil xs eachRouteBody (checkedAbsentAlong_univ _ _ _ _)).1).mpr hEach⟩

/-- **Negative Control 4 (`negControl_each_failing_element`)**:
On `[A1, Bad, A2]`, the failing middle element `Bad` cleanly fails `EachHolds` AND blocks
the compiled HO `each` continuation in `RuleSyntax.Transition`! -/
theorem negControl_each_failing_element :
    let xsBad : List (Term (targetSig EachSig Empty) [] .tm) :=
      [gConst (0 : Fin 8), gConst 7, gConst 2]
    let B := evalLowerPremise (hypLive EachTheory) (emptyPatEnv : PatEnv EachSig Empty [] [])
      (eachBodyRen (Γ := [])) (weaken2TmCont0 gHNil) (.var (.succ .zero)) eachRouteBody
    ¬ EachHolds EachTheory (hypLive EachTheory) (StratLower EachTheory (hypLive EachTheory) 0)
      emptyPatEnv Fin.elim0 gHNil (collOfList xsBad) eachRouteBody ∧
    ¬ CompiledReaches EachTheory (hypLive EachTheory) []
      (gEach (collOfList xsBad) (gQPred B) (gQCont0 gOk)) gOk := by
  intro xsBad B
  have hNoRawBad : ∀ u : Term (targetSig EachSig Empty) [] .tm,
      ¬ OneRawStep EachTheory (hypLive EachTheory)
        (StratLower EachTheory (hypLive EachTheory) 0) (Γ := []) gHNil (gConst (7 : Fin 8)) u := by
    intro u hR
    obtain ⟨rw, hMem, _, hLhs, _, _⟩ := inv_oneRaw_const hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (TargetOp.tConst.inj (Term.op.inj hLhs).1) (by decide)
  have hNotEach : ¬ EachHolds EachTheory (hypLive EachTheory)
      (StratLower EachTheory (hypLive EachTheory) 0)
      emptyPatEnv Fin.elim0 gHNil (collOfList xsBad) eachRouteBody := by
    intro hE
    cases hE with
    | eCons _ hTl =>
        cases hTl with
        | eCons hBad _ =>
            cases hBad with
            | pPath hP _ =>
                rw [maskHyp_nil] at hP
                have hEq : (gConst (Sg := EachSig) (Judg := Empty) (Γ := []) (6 : Fin 8)) =
                    gConst (Sg := EachSig) (Judg := Empty) (Γ := []) (7 : Fin 8) :=
                  pathModEq_stuck rfl hNoRawBad hP
                exact absurd (TargetOp.tConst.inj (Term.op.inj hEq).1) (by decide)
  exact ⟨hNotEach, fun hC => hNotEach (((each_ho_continuation_adequate
    (scopedLowerBackground_zero EachTheory (hypLive EachTheory))
    emptyPatEnv gHNil xsBad eachRouteBody (checkedAbsentAlong_univ _ _ _ _)).1).mp hC)⟩

/-! #### Positive Control 4 & Negative Control 6: Nested `~>*` Premise Inside a Rewrite -/

abbrev PathSig : HOSig where
  Const := Fin 5
  Unary := Unit
  Binary := Empty
  Binder := Empty
  BindBin := Empty

abbrev rwWrapPath : RewriteDecl PathSig Empty where
  arities := [0]
  lhs := .unary () (.meta0 ⟨0, by simp⟩ rfl)
  rhs := .const (3 : Fin 5)
  premises := .path (.meta0 ⟨0, by simp⟩ rfl) (.const (2 : Fin 5)) .ok
  lhsMatch := .unary (Sg := PathSig) () (.meta0 (Sg := PathSig) (δ := 0) ⟨0, by simp⟩ rfl)
  lhsCov := fun m => by
    change m = ⟨0, _⟩
    exact Fin.ext (Nat.lt_one_iff.mp m.2)

abbrev PathTheory : Theory PathSig Empty where
  equations := []
  rewrites := [mkConstRw (0 : Fin 5) 1, mkConstRw 1 2, rwWrapPath]
  inferences := []

/-- **Positive Control 4 (`posControl_nested_path_in_rewrite`)**:
Rewrite rule `if x ~>* C then Wrap(x) ~> Ok` fires on `Wrap(A)` via `A ~> B ~> C` in both
`StepModEq` AND compiled `RuleSyntax.Transition`! -/
theorem posControl_nested_path_in_rewrite :
    StepModEq PathTheory (hypLive PathTheory) (StratLower PathTheory (hypLive PathTheory) 0)
      (Γ := []) gHNil (gUnary () (gConst (0 : Fin 5))) (gConst 3) ∧
    CompiledReaches PathTheory (hypLive PathTheory) [] (Γ := [])
      (gFocusM (hypLive PathTheory) .rewriteStep gMStep
        (gUnary () (gConst (0 : Fin 5))) gHNil (gQCont1 (gDone (.var .zero))))
      (gDone (gConst 3)) := by
  let env : PatEnv PathSig Empty [0] [] := fun | ⟨0, _⟩ => gConst (0 : Fin 5)
  have hAB : StepModEq PathTheory (hypLive PathTheory) (StratLower PathTheory (hypLive PathTheory) 0)
      (Γ := []) gHNil (gConst (0 : Fin 5)) (gConst 1) :=
    .stepModMk (.eqRefl _) (.rwRule (mkConstRw (Sg := PathSig) (Judg := Empty) (0 : Fin 5) 1) (by simp) emptyPatEnv .pOk) (.eqRefl _)
  have hBC : StepModEq PathTheory (hypLive PathTheory) (StratLower PathTheory (hypLive PathTheory) 0)
      (Γ := []) gHNil (gConst (1 : Fin 5)) (gConst 2) :=
    .stepModMk (.eqRefl _) (.rwRule (mkConstRw (Sg := PathSig) (Judg := Empty) (1 : Fin 5) 2) (by simp) emptyPatEnv .pOk) (.eqRefl _)
  have hStep : StepModEq PathTheory (hypLive PathTheory) (StratLower PathTheory (hypLive PathTheory) 0)
      (Γ := []) gHNil (gUnary () (gConst (0 : Fin 5))) (gConst 3) := by
    refine .stepModMk (.eqRefl _) (.rwRule rwWrapPath (by simp) env ?_) (.eqRefl _)
    refine .pPath ?_ .pOk
    rw [evalPatAt_zero, evalPatAt_zero, maskHyp_nil, maskHyp_nil]
    have hMeta0 : evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = gConst (0 : Fin 5) :=
      OSLF.Binding.rename_id _
    rw [hMeta0]
    exact .pathStep hAB (.pathStep hBC (.pathRefl _))
  exact ⟨hStep,
    ((condEq_nondet_focus_adequate (scopedLowerBackground_zero PathTheory (hypLive PathTheory)) _ _).2.2
      (checkedAbsentAlong_univ _ _ _ _)).mpr hStep⟩

/-- **Negative Control 6 (`negControl_unreachable_path_target`)**:
When `Dead` cannot reach `C`, `Wrap(Dead)` CANNOT step to `Ok` in `StepModEq` OR compiled
`RuleSyntax.Transition`! -/
theorem negControl_unreachable_path_target :
    ¬ PathModEq PathTheory (hypLive PathTheory) (StratLower PathTheory (hypLive PathTheory) 0)
      (Γ := []) gHNil (gConst (4 : Fin 5)) (gConst 2) ∧
    ¬ StepModEq PathTheory (hypLive PathTheory) (StratLower PathTheory (hypLive PathTheory) 0)
      (Γ := []) gHNil (gUnary () (gConst (4 : Fin 5))) (gConst 3) ∧
    ¬ CompiledReaches PathTheory (hypLive PathTheory) [] (Γ := [])
      (gFocusM (hypLive PathTheory) .rewriteStep gMStep
        (gUnary () (gConst (4 : Fin 5))) gHNil (gQCont1 (gDone (.var .zero))))
      (gDone (gConst 3)) := by
  have hNoRawDead : ∀ u : Term (targetSig PathSig Empty) [] .tm,
      ¬ OneRawStep PathTheory (hypLive PathTheory)
        (StratLower PathTheory (hypLive PathTheory) 0) (Γ := []) gHNil (gConst (4 : Fin 5)) u := by
    intro u hR
    obtain ⟨rw, hMem, _, hLhs, _, _⟩ := inv_oneRaw_const hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact absurd (TargetOp.tConst.inj (Term.op.inj hLhs).1) (by decide)
    · exact absurd (TargetOp.tConst.inj (Term.op.inj hLhs).1) (by decide)
    · cases hLhs
  have hNotPath : ¬ PathModEq PathTheory (hypLive PathTheory)
      (StratLower PathTheory (hypLive PathTheory) 0) (Γ := []) gHNil (gConst (4 : Fin 5)) (gConst 2) := by
    intro hP
    have hEq := pathModEq_stuck rfl hNoRawDead hP
    exact absurd (TargetOp.tConst.inj (Term.op.inj hEq).1) (by decide)
  have hNotStep : ¬ StepModEq PathTheory (hypLive PathTheory)
      (StratLower PathTheory (hypLive PathTheory) 0) (Γ := []) gHNil (gUnary () (gConst (4 : Fin 5))) (gConst 3) := by
    intro hS
    cases hS with
    | stepModMk hE1 hRaw hE2 =>
        have hEq1 := eqEquiv_eq_of_no_equations rfl hE1
        have hEq2 := eqEquiv_eq_of_no_equations rfl hE2
        subst hEq1; subst hEq2
        rcases inv_oneRaw_unary hRaw with ⟨rw, hMem, env, hLhs, _, hPrem⟩ | ⟨_, hC, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl
          · cases hLhs
          · cases hLhs
          · have hU : evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = gConst (4 : Fin 5) :=
              (Args.cons.inj (eq_of_heq (Term.op.inj hLhs).2)).1
            cases hPrem with
            | pPath hP _ =>
                rw [evalPatAt_zero, evalPatAt_zero, hU, maskHyp_nil, maskHyp_nil] at hP
                exact hNotPath hP
        · cases hC
  exact ⟨hNotPath, hNotStep, fun hC => hNotStep (((condEq_nondet_focus_adequate
    (scopedLowerBackground_zero PathTheory (hypLive PathTheory)) _ _).2.2
    (checkedAbsentAlong_univ _ _ _ _)).mp hC)⟩

/-! #### Positive Control 5 & Negative Control 2: Transitive `hypLive` Cone (`test → via → rewrite → forward → seen`) vs Outside `side` -/

abbrev ConeSig : HOSig where
  Const := Fin 3
  Unary := Unit
  Binary := Empty
  Binder := Empty
  BindBin := Empty

inductive ConeJudg where
  | test | via | forward | seen | side
deriving DecidableEq

abbrev infConeTest : InfDecl ConeSig ConeJudg where
  head := .test
  arities := [0]
  arg := .meta0 ⟨0, by simp⟩ rfl
  premises := .assuming .seen (.const (0 : Fin 3)) (.judg .via (.meta0 ⟨0, by simp⟩ rfl) .ok) .ok
  argMatch := .meta0 (Sg := ConeSig) (δ := 0) ⟨0, by simp⟩ rfl
  argCov := fun m => by
    change m = ⟨0, _⟩
    exact Fin.ext (Nat.lt_one_iff.mp m.2)

abbrev infConeVia : InfDecl ConeSig ConeJudg where
  head := .via
  arities := [0]
  arg := .meta0 ⟨0, by simp⟩ rfl
  premises := .step (.unary () (.meta0 ⟨0, by simp⟩ rfl)) (.const (2 : Fin 3)) .ok
  argMatch := .meta0 (Sg := ConeSig) (δ := 0) ⟨0, by simp⟩ rfl
  argCov := fun m => by
    change m = ⟨0, _⟩
    exact Fin.ext (Nat.lt_one_iff.mp m.2)

abbrev rwConeForward : RewriteDecl ConeSig ConeJudg where
  arities := [0]
  lhs := .unary () (.meta0 ⟨0, by simp⟩ rfl)
  rhs := .const (2 : Fin 3)
  premises := .judg .forward (.meta0 ⟨0, by simp⟩ rfl) .ok
  lhsMatch := .unary (Sg := ConeSig) () (.meta0 (Sg := ConeSig) (δ := 0) ⟨0, by simp⟩ rfl)
  lhsCov := fun m => by
    change m = ⟨0, _⟩
    exact Fin.ext (Nat.lt_one_iff.mp m.2)

abbrev infConeForward : InfDecl ConeSig ConeJudg where
  head := .forward
  arities := [0]
  arg := .meta0 ⟨0, by simp⟩ rfl
  premises := .judg .seen (.meta0 ⟨0, by simp⟩ rfl) .ok
  argMatch := .meta0 (Sg := ConeSig) (δ := 0) ⟨0, by simp⟩ rfl
  argCov := fun m => by
    change m = ⟨0, _⟩
    exact Fin.ext (Nat.lt_one_iff.mp m.2)

abbrev infConeSide : InfDecl ConeSig ConeJudg where
  head := .side
  arities := []
  arg := .const (0 : Fin 3)
  premises := .ok
  argMatch := .const (Sg := ConeSig) (0 : Fin 3)
  argCov := fun m => Fin.elim0 m

abbrev ConeTheory : Theory ConeSig ConeJudg where
  equations := []
  rewrites := [rwConeForward]
  inferences := [infConeTest, infConeVia, infConeForward, infConeSide]

theorem cone_hypLive_membership :
    hypLive ConeTheory (.judg .test) ∧
    hypLive ConeTheory (.judg .via) ∧
    hypLive ConeTheory .rewriteStep ∧
    hypLive ConeTheory (.judg .forward) ∧
    hypLive ConeTheory (.judg .seen) ∧
    ¬ hypLive ConeTheory (.judg .side) := by
  have hSeed : HypSeed ConeTheory (.judg .test) :=
    ⟨infConeTest, by simp, rfl, trivial⟩
  have hAss : AssumedHead ConeTheory (.judg .seen) :=
    .inl ⟨infConeTest, by simp, .inl rfl⟩
  have e1 : CallsEdge ConeTheory (.judg .test) (.judg .via) :=
    .inl ⟨infConeTest, by simp, rfl, .inl (.inl rfl)⟩
  have e2 : CallsEdge ConeTheory (.judg .via) .rewriteStep :=
    .inl ⟨infConeVia, by simp, rfl, .inl rfl⟩
  have e3 : CallsEdge ConeTheory .rewriteStep (.judg .forward) :=
    .inl (.inr ⟨rwConeForward, by simp, .inl rfl⟩)
  have e4 : CallsEdge ConeTheory (.judg .forward) (.judg .seen) :=
    .inl ⟨infConeForward, by simp, rfl, .inl rfl⟩
  have hNoSideOut : ∀ v, ¬ CallsEdge ConeTheory (.judg .side) v := by
    intro v hE
    rcases hE with ⟨inf, hMem, hHd, hP⟩ | ⟨inf, hMem, hHd, hN⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · cases hHd
      · cases hHd
      · cases hHd
      · exact hP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · cases hHd
      · cases hHd
      · cases hHd
      · exact hN
  have hNotSide : ¬ hypLive ConeTheory (.judg .side) := by
    rintro ⟨_, a, ha, hPath⟩
    cases hPath using Relation.ReflTransGen.head_induction_on with
    | refl =>
        rcases ha with ⟨inf, hMem, hA⟩ | ⟨rw, hMem, hA⟩ | ⟨eq, hMem, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl
          · rcases hA with hC | hC | hC; cases hC; exact hC; exact hC
          · exact hA
          · exact hA
          · exact hA
        · obtain rfl := List.mem_singleton.mp hMem; exact hA
        · exact nomatch hMem
    | head hEdge _ _ => exact hNoSideOut _ hEdge
  refine ⟨⟨⟨.judg .test, hSeed, .refl⟩, ⟨.judg .seen, hAss, .head e1 (.head e2 (.head e3 (.single e4)))⟩⟩,
    ⟨⟨.judg .test, hSeed, .single e1⟩, ⟨.judg .seen, hAss, .head e2 (.head e3 (.single e4))⟩⟩,
    ⟨⟨.judg .test, hSeed, .head e1 (.single e2)⟩, ⟨.judg .seen, hAss, .head e3 (.single e4)⟩⟩,
    ⟨⟨.judg .test, hSeed, .head e1 (.head e2 (.single e3))⟩, ⟨.judg .seen, hAss, .single e4⟩⟩,
    ⟨⟨.judg .test, hSeed, .head e1 (.head e2 (.head e3 (.single e4)))⟩, ⟨.judg .seen, hAss, .refl⟩⟩,
    hNotSide⟩

/-- Helper: characterizing `ConeTheory` derivations of `test(x)` under ANY mask `mask`. -/
private theorem cone_test_inv {mask : DepNode ConeJudg → Prop}
    {Lower : LowerRel ConeSig ConeJudg} (x : Term (targetSig ConeSig ConeJudg) [] .tm)
    (h : JudgDerives ConeTheory mask Lower gHNil .test x) :
    HypMem .seen x (maskHyp mask (.judg .seen)
      (maskHyp mask (.judg .forward)
        (maskHyp mask .rewriteStep
          (maskHyp mask (.judg .via)
            (gHCons .seen (gConst (0 : Fin 3)) (maskHyp mask (.judg .test) gHNil)))))) := by
  rcases inv_judg_sem h with hM | ⟨inf, hMem, hHd, env, hArg, hP⟩
  · rw [maskHyp_nil] at hM; exact (not_hypMem_nil _ _ hM).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · have hEnv0 : env ⟨0, by simp⟩ = x := (OSLF.Binding.rename_id _).symm.trans hArg
      cases hP with
      | pAssuming hSb _ =>
          cases hSb with
          | pJudg hVia _ =>
              rw [evalPatAt_zero, evalPatAt_zero] at hVia
              have hViaArg : evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = x := hArg
              rw [hViaArg] at hVia
              change Derives ConeTheory mask Lower
                (.judg (maskHyp mask (.judg .via)
                  (gHCons .seen (gConst (Sg := ConeSig) (Judg := ConeJudg) (Γ := []) (0 : Fin 3))
                    (maskHyp mask (.judg .test) gHNil))) .via x) at hVia
              rcases inv_judg_sem hVia with hM | ⟨infV, hMemV, hHdV, envV, hArgV, hPV⟩
              · have hStk : maskHyp mask (.judg .via) (gHCons .seen (gConst (Sg := ConeSig) (Judg := ConeJudg) (Γ := []) (0 : Fin 3))
                    (maskHyp mask (.judg .test) gHNil)) =
                  gHCons .seen (gConst (Sg := ConeSig) (Judg := ConeJudg) (Γ := []) (0 : Fin 3)) gHNil ∨
                  maskHyp mask (.judg .via) (gHCons .seen (gConst (Sg := ConeSig) (Judg := ConeJudg) (Γ := []) (0 : Fin 3))
                    (maskHyp mask (.judg .test) gHNil)) = gHNil := by
                  classical rw [maskHyp_nil]; unfold maskHyp; split_ifs <;> simp
                rw [maskHyp_idem] at hM
                rcases hStk with hS | hS <;> rw [hS] at hM
                · cases hM with | there h2 => exact (not_hypMem_nil _ _ h2).elim
                · exact (not_hypMem_nil _ _ hM).elim
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemV
                rcases hMemV with rfl | rfl | rfl | rfl
                · cases hHdV
                · have hEnvV0 : envV ⟨0, by simp⟩ = x := (OSLF.Binding.rename_id _).symm.trans hArgV
                  cases hPV with
                  | pStep hStep _ =>
                      rw [evalPatAt_zero, evalPatAt_zero] at hStep
                      have hStepLhs : evalHOPat envV (.unary () (.meta0 (δ := 0) ⟨0, by simp⟩ rfl)) =
                          gUnary (Sg := ConeSig) (Judg := ConeJudg) () x := by
                        simpa [evalHOPat] using congrArg (gUnary (Sg := ConeSig) (Judg := ConeJudg) ()) hArgV
                      rw [hStepLhs] at hStep
                      cases hStep with
                      | stepModMk hE1 hRaw hE2 =>
                          have hEq1 := eqEquiv_eq_of_no_equations rfl hE1
                          have hEq2 := eqEquiv_eq_of_no_equations rfl hE2
                          subst hEq1; subst hEq2
                          rcases inv_oneRaw_unary hRaw with ⟨rw, hMemR, envR, hLhsR, _, hPR⟩ | ⟨_, hC, _⟩
                          · obtain rfl := List.mem_singleton.mp hMemR
                            have hArgR : evalHOPat envR (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = x :=
                              (Args.cons.inj (eq_of_heq (Term.op.inj hLhsR).2)).1
                            cases hPR with
                            | pJudg hFwd _ =>
                                rw [evalPatAt_zero, hArgR] at hFwd
                                rcases inv_judg_sem hFwd with hM | ⟨infF, hMemF, hHdF, envF, hArgF, hPF⟩
                                · rw [maskHyp_idem] at hM
                                  have hNe : ∀ g, HypMem .forward x g →
                                      g = gHCons .seen (gConst (Sg := ConeSig) (Judg := ConeJudg) (Γ := []) (0 : Fin 3)) gHNil ∨ g = gHNil → False := by
                                    intro g hg hG
                                    rcases hG with rfl | rfl
                                    · cases hg with | there h2 => exact not_hypMem_nil _ _ h2
                                    · exact not_hypMem_nil _ _ hg
                                  exfalso; apply hNe _ hM
                                  classical rw [maskHyp_nil]; unfold maskHyp; split_ifs <;> simp
                                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemF
                                  rcases hMemF with rfl | rfl | rfl | rfl
                                  · cases hHdF
                                  · cases hHdF
                                  · cases hPF with
                                    | pJudg hSeen _ =>
                                        rw [evalPatAt_zero, hArgF] at hSeen
                                        rcases inv_judg_sem hSeen with hM | ⟨infS, hMemS, hHdS, _, _, _⟩
                                        · rw [maskHyp_idem, maskHyp_idem, maskHyp_idem, maskHyp_idem] at hM
                                          simpa [maskHyp_nil] using hM
                                        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemS
                                          rcases hMemS with rfl | rfl | rfl | rfl <;> cases hHdS
                                  · cases hHdF
                          · cases hC
                · cases hHdV
                · cases hHdV
    · cases hHd
    · cases hHd
    · cases hHd

/-- **Positive Control 5 (`posControl_mixed_assuming_transitive_cone`)**:
In `ConeTheory` (`test → via → rewriteStep → forward → seen`, plus unrelated `side`):
1. All 5 chain nodes lie in `hypLive ConeTheory`; `side ∉ hypLive ConeTheory` with ZERO
   local-lookup rules emitted for `side` in `compileHOGSLT ConeTheory (hypLive ConeTheory)`;
2. `test(A)` succeeds (both `JudgDerives` AND compiled `RuleSyntax.Transition`);
3. `test(B)` fails (both `¬ JudgDerives` AND `¬ CompiledReaches`);
4. Context-free `side(A)` succeeds on compiled `RuleSyntax.Transition` with zero context overhead! -/
theorem posControl_mixed_assuming_transitive_cone :
    (hypLive ConeTheory (.judg .test) ∧ hypLive ConeTheory (.judg .via) ∧
      hypLive ConeTheory .rewriteStep ∧ hypLive ConeTheory (.judg .forward) ∧
      hypLive ConeTheory (.judg .seen) ∧ ¬ hypLive ConeTheory (.judg .side)) ∧
    ruleJudgToHypAt (Sg := ConeSig) (Judg := ConeJudg) [] .side ∉
      compileHOGSLT ConeTheory (hypLive ConeTheory) ∧
    CompiledReaches ConeTheory (hypLive ConeTheory) [] (Γ := [])
      (gJudgM (hypLive ConeTheory) .test (gConst (0 : Fin 3)) gHNil (gQCont0 gOk)) gOk ∧
    ¬ CompiledReaches ConeTheory (hypLive ConeTheory) [] (Γ := [])
      (gJudgM (hypLive ConeTheory) .test (gConst (1 : Fin 3)) gHNil (gQCont0 gOk)) gOk ∧
    CompiledReaches ConeTheory (hypLive ConeTheory) [] (Γ := [])
      (gJudg .side (gConst (0 : Fin 3)) (gQCont0 gOk)) gOk := by
  have hCone := cone_hypLive_membership
  have hZeroOver := (hypLive_compiled_adequate ConeTheory 0
    (scopedLowerBackground_zero ConeTheory (hypLive ConeTheory)) (Γ := [])).2.2 .side hCone.2.2.2.2.2
  have hTestA : JudgDerives ConeTheory (hypLive ConeTheory)
      (StratLower ConeTheory (hypLive ConeTheory) 0) (Γ := []) gHNil .test (gConst (0 : Fin 3)) := by
    let env0 : PatEnv ConeSig ConeJudg [0] [] := fun | ⟨0, _⟩ => gConst (0 : Fin 3)
    have hE0 : evalHOPat env0 (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = gConst (0 : Fin 3) :=
      OSLF.Binding.rename_id _
    rw [← hE0]
    refine .jInf infConeTest (by simp) env0 ?_
    refine .pAssuming ?_ .pOk
    refine .pJudg ?_ .pOk
    rw [evalPatAt_zero]
    refine .jInf infConeVia (by simp) env0 ?_
    refine .pStep ?_ .pOk
    rw [evalPatAt_zero, evalPatAt_zero]
    refine .stepModMk (.eqRefl _) (.rwRule rwConeForward (by simp) env0 ?_) (.eqRefl _)
    refine .pJudg ?_ .pOk
    rw [evalPatAt_zero]
    refine .jInf infConeForward (by simp) env0 ?_
    refine .pJudg ?_ .pOk
    rw [evalPatAt_zero, hE0]
    refine .jHyp ?_
    classical
    simp only [maskHyp, hCone.1, hCone.2.1, hCone.2.2.1, hCone.2.2.2.1, hCone.2.2.2.2.1, ↓reduceIte]
    exact .here
  have hNotTestB : ¬ JudgDerives ConeTheory (hypLive ConeTheory)
      (StratLower ConeTheory (hypLive ConeTheory) 0) (Γ := []) gHNil .test (gConst (1 : Fin 3)) := by
    intro hB
    have hMem := cone_test_inv (gConst (1 : Fin 3)) hB
    classical
    simp only [maskHyp, hCone.1, hCone.2.1, hCone.2.2.1, hCone.2.2.2.1, hCone.2.2.2.2.1, ↓reduceIte] at hMem
    cases hMem with
    | there h2 => exact not_hypMem_nil _ _ h2
  have hSideA : JudgDerives ConeTheory (hypLive ConeTheory)
      (StratLower ConeTheory (hypLive ConeTheory) 0) (Γ := []) gHNil .side (gConst (0 : Fin 3)) :=
    .jInf infConeSide (by simp) emptyPatEnv .pOk
  have hUnif := (unified_step_and_path_adequate (T := ConeTheory)
    (scopedLowerBackground_zero ConeTheory (hypLive ConeTheory)) (Γ := [])).2.2.1
  refine ⟨hCone, hZeroOver.2.1,
    (hUnif .test (gConst (0 : Fin 3)) (checkedAbsentAlong_univ _ _ _ _)).mpr hTestA,
    fun hC => hNotTestB ((hUnif .test (gConst (1 : Fin 3)) (checkedAbsentAlong_univ _ _ _ _)).mp hC), ?_⟩
  rw [← hZeroOver.1 (gConst (0 : Fin 3)) gHNil (gQCont0 gOk)]
  exact (hUnif .side (gConst (0 : Fin 3)) (checkedAbsentAlong_univ _ _ _ _)).mpr hSideA

/-- **Negative Control 2 (`negControl_drop_via_loses_answer`)**:
Dropping the intermediate transitive node `via` from `hypLive ConeTheory` loses the provable
answer `test(A)` in BOTH `JudgDerives` AND compiled `RuleSyntax.Transition`! -/
theorem negControl_drop_via_loses_answer :
    let droppedMask : DepNode ConeJudg → Prop := fun u => hypLive ConeTheory u ∧ u ≠ .judg .via
    ¬ JudgDerives ConeTheory droppedMask (StratLower ConeTheory droppedMask 0)
        (Γ := []) gHNil .test (gConst (0 : Fin 3)) ∧
    ¬ CompiledReaches ConeTheory droppedMask [] (Γ := [])
        (gJudgM droppedMask .test (gConst (0 : Fin 3)) gHNil (gQCont0 gOk)) gOk := by
  intro droppedMask
  have hNot : ¬ JudgDerives ConeTheory droppedMask (StratLower ConeTheory droppedMask 0)
      (Γ := []) gHNil .test (gConst (0 : Fin 3)) := by
    intro h
    have hMem := cone_test_inv (gConst (0 : Fin 3)) h
    have hDropVia : ¬ droppedMask (.judg .via) := fun hd => hd.2 rfl
    have hViaNil : maskHyp droppedMask (.judg .via)
        (gHCons .seen (gConst (Sg := ConeSig) (Judg := ConeJudg) (Γ := []) (0 : Fin 3)) (maskHyp droppedMask (.judg .test) gHNil)) = gHNil := by
      classical unfold maskHyp; simp [hDropVia]
    rw [hViaNil, maskHyp_nil, maskHyp_nil, maskHyp_nil] at hMem
    exact not_hypMem_nil _ _ hMem
  exact ⟨hNot, fun hC => hNot (((unified_step_and_path_adequate (T := ConeTheory)
    (scopedLowerBackground_zero ConeTheory droppedMask) (Γ := [])).2.2.1
    .test (gConst (Sg := ConeSig) (Judg := ConeJudg) (Γ := []) (0 : Fin 3)) (checkedAbsentAlong_univ _ _ _ _)).mp hC)⟩

/-! #### Positive Control 6: `O(1)` Table-Driven Mismatch Collapse on Concrete 3+3 Heads -/

/-- **Positive Control 6 (`posControl_table_collapse_3head`)**:
Concrete 3 handled heads (`0, 1, 2`) and 3 unhandled heads (`3, 4, 5`):
* `tableProgramList` has size `2` (`O(1)`) vs `perHeadProgramList` size `6` (`3 + 3`);
* `TableDispatches ↔ PerHeadDispatches` for every head in `[0..5]`;
* Head `1` hits with its tag, head `4` misses, and head `4` cannot produce a hit! -/
theorem posControl_table_collapse_3head :
    let handled3 : List (ℕ × Term (targetSig EachSig Empty) [] .tm) :=
      [(0, gConst (0 : Fin 8)), (1, gConst 1), (2, gConst 2)]
    let miss3 : List ℕ := [3, 4, 5]
    let v : Term (targetSig EachSig Empty) [] .tm := gConst (6 : Fin 8)
    let k : Term (targetSig EachSig Empty) [] .cont1 := gQCont1 (gDone (.var .zero))
    (tableProgramList (Sg := EachSig) (Judg := Empty) []).length = 2 ∧
    (perHeadProgramList (Sg := EachSig) (Judg := Empty) [] handled3 miss3).length = 6 ∧
    (∀ id ∈ ([0, 1, 2, 3, 4, 5] : List ℕ), ∀ out,
      TableDispatches [] handled3 (gAppHead (gHSym id) v) k out ↔
      PerHeadDispatches [] handled3 miss3 (gAppHead (gHSym id) v) k out) ∧
    TableDispatches [] handled3 (gAppHead (gHSym 1) v) k (gHitOut (gConst 1) v) ∧
    TableDispatches [] handled3 (gAppHead (gHSym 4) v) k (gMissOut (gAppHead (gHSym 4) v)) ∧
    ¬ TableDispatches [] handled3 (gAppHead (gHSym 4) v) k (gHitOut (gConst 1) v) := by
  intro handled3 miss3 v k
  have hDisj : ∀ id ∈ miss3, ∀ tag, (id, tag) ∉ handled3 := by
    intro id hM tag hH
    simp only [miss3, List.mem_cons, List.not_mem_nil, or_false] at hM
    simp only [handled3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hH
    rcases hM with rfl | rfl | rfl <;> rcases hH with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ <;> cases hC
  have hCol := table_mismatch_collapse_equiv (Sg := EachSig) (Judg := Empty) [] handled3 miss3 hDisj
  refine ⟨hCol.1, hCol.2.1, ?_, ?_, ?_, ?_⟩
  · intro id hMem out
    apply (hCol.2.2 id v k out).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (by simp [handled3])
    · exact .inl (by simp [handled3])
    · exact .inl (by simp [handled3])
    · exact .inr (by simp [miss3])
    · exact .inr (by simp [miss3])
    · exact .inr (by simp [miss3])
  · exact ((hCol.2.2 1 v k (gHitOut (gConst 1) v)).1).mpr (.inl ⟨gConst 1, by simp [handled3], rfl⟩)
  · exact ((hCol.2.2 4 v k (gMissOut (gAppHead (gHSym 4) v))).1).mpr
      (.inr ⟨hDisj 4 (by simp [miss3]), rfl⟩)
  · intro hHit
    rcases ((hCol.2.2 4 v k (gHitOut (gConst 1) v)).1).mp hHit with ⟨tag, hInH, _⟩ | ⟨_, hEq⟩
    · exact hDisj 4 (by simp [miss3]) tag hInH
    · cases hEq

/-! #### Positive Control 7 (Upgrade 2): Nonzero-Stratum (`k = 1`), Nonempty, Infinite-Carrier Application (`NatParityTheory`) -/

inductive ParityJudg where
  | isEven | isOdd
deriving DecidableEq

abbrev infParityEvenZero : InfDecl NatSig ParityJudg where
  head := .isEven
  arities := []
  arg := .const ()
  premises := .ok
  argMatch := .const (Sg := NatSig) ()
  argCov := fun m => Fin.elim0 m

abbrev infParityEvenSS : InfDecl NatSig ParityJudg where
  head := .isEven
  arities := [0]
  arg := .unary () (.unary () (.meta0 ⟨0, by simp⟩ rfl))
  premises := .judg .isEven (.meta0 ⟨0, by simp⟩ rfl) .ok
  argMatch := .unary (Sg := NatSig) () (.unary (Sg := NatSig) () (.meta0 (Sg := NatSig) (δ := 0) ⟨0, by simp⟩ rfl))
  argCov := fun m => by
    change m = ⟨0, _⟩
    exact Fin.ext (Nat.lt_one_iff.mp m.2)

abbrev infParityOdd : InfDecl NatSig ParityJudg where
  head := .isOdd
  arities := [0]
  arg := .meta0 ⟨0, by simp⟩ rfl
  premises := .absent .isEven (.meta0 ⟨0, by simp⟩ rfl) .ok
  argMatch := .meta0 (Sg := NatSig) (δ := 0) ⟨0, by simp⟩ rfl
  argCov := fun m => by
    change m = ⟨0, _⟩
    exact Fin.ext (Nat.lt_one_iff.mp m.2)

abbrev NatParityTheory : Theory NatSig ParityJudg where
  equations := []
  rewrites := []
  inferences := [infParityEvenZero, infParityEvenSS, infParityOdd]

def parityRank : DepNode ParityJudg → ℕ
  | .judg .isOdd => 1
  | _ => 0

theorem natParity_validStratification : ValidStratification NatParityTheory parityRank := by
  refine ⟨?_, ?_⟩
  · intro u v hPos
    cases u with
    | judg j =>
        rcases hPos with ⟨inf, hMem, rfl, hP⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · exact hP.elim
        · rcases hP with rfl | hF
          · exact le_rfl
          · exact hF.elim
        · exact hP.elim
    | rewriteStep =>
        rcases hPos with rfl | ⟨_, hMem, _⟩
        · exact le_rfl
        · cases hMem
    | eqStep => rcases hPos with ⟨_, hMem, _⟩; cases hMem
  · intro u v hNeg
    cases u with
    | judg j =>
        rcases hNeg with ⟨inf, hMem, rfl, hN⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · exact hN.elim
        · exact hN.elim
        · rcases hN with rfl | hF
          · exact Nat.zero_lt_one
          · exact hF.elim
    | rewriteStep => rcases hNeg with ⟨_, hMem, _⟩; cases hMem
    | eqStep => rcases hNeg with ⟨_, hMem, _⟩; cases hMem

theorem natParity_hypLive_false (u : DepNode ParityJudg) : ¬ hypLive NatParityTheory u := by
  rintro ⟨⟨s, hs, _⟩, _⟩
  cases s with
  | judg j =>
      rcases hs with ⟨inf, hMem, _, hAss⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · exact hAss
      · exact hAss
      · exact hAss
  | rewriteStep => rcases hs with ⟨_, hMem, _⟩; cases hMem
  | eqStep => rcases hs with ⟨_, hMem, _⟩; cases hMem

theorem natParity_isEven_iff (n : ℕ) :
    StratLower NatParityTheory (hypLive NatParityTheory) 1 .isEven (Γ := []) gHNil (numTm n) ↔
      Even n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      constructor
      · intro hDer
        rcases inv_judg_sem hDer with hM | ⟨inf, hMem, hHd, env, hArg, hP⟩
        · rw [maskHyp_nil] at hM; exact (not_hypMem_nil _ _ hM).elim
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl
          · have hZero : n = 0 := by
              cases n with
              | zero => rfl
              | succ _ => cases hArg
            subst hZero
            exact ⟨0, rfl⟩
          · cases n with
            | zero => cases hArg
            | succ n1 =>
                cases n1 with
                | zero =>
                    have hArg1 := (Args.cons.inj (eq_of_heq (Term.op.inj hArg).2)).1
                    cases hArg1
                | succ n2 =>
                    have hArg1 := (Args.cons.inj (eq_of_heq (Term.op.inj hArg).2)).1
                    have hArg2 : evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = numTm n2 :=
                      (Args.cons.inj (eq_of_heq (Term.op.inj hArg1).2)).1
                    cases hP with
                    | pJudg hSub _ =>
                        rw [evalPatAt_zero, hArg2, maskHyp_nil, maskHyp_nil] at hSub
                        obtain ⟨k, hk⟩ := (ih n2 (by omega)).mp hSub
                        exact ⟨k + 1, by omega⟩
          · cases hHd
      · rintro ⟨k, hk⟩
        cases k with
        | zero =>
            have hn : n = 0 := by omega
            subst hn
            exact .jInf infParityEvenZero List.mem_cons_self emptyPatEnv .pOk
        | succ k' =>
            have hn : n = (k' + k') + 2 := by omega
            subst hn
            let env : PatEnv NatSig ParityJudg [0] [] := fun | ⟨0, _⟩ => numTm (k' + k')
            have hE0 : evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = numTm (k' + k') :=
              OSLF.Binding.rename_id _
            have hArg : evalHOPat env infParityEvenSS.arg = numTm ((k' + k') + 2) :=
              congrArg (fun t => gUnary (Sg := NatSig) (Judg := ParityJudg) () (gUnary () t)) hE0
            rw [← hArg]
            refine .jInf infParityEvenSS (by simp) env ?_
            refine .pJudg ?_ .pOk
            rw [evalPatAt_zero, hE0, maskHyp_nil, maskHyp_nil]
            exact (ih (k' + k') (by omega)).mpr ⟨k', rfl⟩

/-- **Proof that the lower stratum of `NatParityTheory` is infinite, so ANY global finite
`LowerBackground` is UNSATISFIABLE**: proves our on-demand `ScopedLowerBackground` bridge
is strictly non-vacuous and strictly stronger! -/
theorem natParity_no_global_finite_lowerBackground :
    ¬ ∃ Bg : Multiset (ScopedAtom (targetSig NatSig ParityJudg) .atom),
      LowerBackground (hypLive NatParityTheory)
        (StratLower NatParityTheory (hypLive NatParityTheory) 1) Bg := by
  classical
  rintro ⟨Bg, _, hCF, _⟩
  let f : ℕ → { x // x ∈ Bg.toFinset } := fun k =>
    ⟨⟨[], gDerived .isEven (numTm (2 * k))⟩,
      Multiset.mem_toFinset.mpr ((hCF .isEven (numTm (2 * k)) (natParity_hypLive_false _)).mpr
        ((natParity_isEven_iff (2 * k)).mpr ⟨k, by omega⟩))⟩
  obtain ⟨m, n, hNe, hEq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hVal : (⟨[], gDerived .isEven (numTm (2 * m))⟩ : ScopedAtom (targetSig NatSig ParityJudg) .atom) =
      ⟨[], gDerived .isEven (numTm (2 * n))⟩ := congrArg Subtype.val hEq
  have hTm : (numTm (2 * m) : Term (targetSig NatSig ParityJudg) [] .tm) = numTm (2 * n) :=
    (Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj hVal).2)).2)).1
  have h2Eq : 2 * m = 2 * n := numTm_injective hTm
  exact hNe (by omega)

/-- Exact 5-state trace invariant proving that `isOdd(n)` checks ONLY the single lower query
`⟨[], .isEven, gHNil, numTm n⟩` along EVERY reachable `CRun` state! -/
private theorem natParity_isOdd_checkedAbsent (bgList : List (ScopedAtom (targetSig NatSig ParityJudg) .atom))
    (hBgD : ∀ x ∈ Multiset.ofList bgList, IsDerivedAtom x)
    (n : ℕ) (Q : LowerQuery NatSig ParityJudg → Prop)
    (hQn : Q ⟨[], .isEven, gHNil, numTm n⟩) :
    CheckedAbsentAlong NatParityTheory (hypLive NatParityTheory) bgList (Γ := [])
      (gJudgM (hypLive NatParityTheory) .isOdd (numTm n) gHNil (gQCont0 gOk)) Q := by
  let Bg := Multiset.ofList bgList
  let mask := hypLive NatParityTheory
  have hNotOdd : ¬ mask (.judg .isOdd) := natParity_hypLive_false _
  have hNotEven : ¬ mask (.judg .isEven) := natParity_hypLive_false _
  let k0 : Term (targetSig NatSig ParityJudg) [] .cont0 := gQCont0 gOk
  let s0 : ScopedAtom (targetSig NatSig ParityJudg) .atom := ⟨[], gJudg .isOdd (numTm n) k0⟩
  let s1 : ScopedAtom (targetSig NatSig ParityJudg) .atom := ⟨[], gAbsent .isEven (numTm n) (gQCont0 (gAct0 k0))⟩
  let s2 : ScopedAtom (targetSig NatSig ParityJudg) .atom := ⟨[], gAct0 (gQCont0 (gAct0 k0))⟩
  let s3 : ScopedAtom (targetSig NatSig ParityJudg) .atom := ⟨[], gAct0 k0⟩
  let s4 : ScopedAtom (targetSig NatSig ParityJudg) .atom := ⟨[], gOk⟩
  let Inv : Multiset (ScopedAtom (targetSig NatSig ParityJudg) .atom) → Prop :=
    fun M => M = Bg + {s0} ∨ M = Bg + {s1} ∨ M = Bg + {s2} ∨ M = Bg + {s3} ∨ M = Bg + {s4}
  have hInvStep : ∀ {M₁ M₂}, Inv M₁ → CStep NatParityTheory mask M₁ M₂ → Inv M₂ := by
    intro M₁ M₂ hI hSt
    rcases hI with rfl | rfl | rfl | rfl | rfl
    · have hSt' : CStep NatParityTheory mask
          (Bg + (BinderStack.nil (Sg := NatSig) (Judg := ParityJudg) (Γ₀ := [])).toBag +
            {⟨[], gJudgM mask .isOdd (numTm n) gHNil k0⟩}) M₂ := by
        classical simpa [BinderStack.toBag, gJudgM, hNotOdd, s0] using hSt
      rcases Compilation.inv_judgM hBgD .nil .isOdd (numTm n) gHNil k0 (fun _ => rfl) hSt' with
          ⟨hM, _⟩ | ⟨inf, hMem, hHd, env, hArg, hEqM⟩
      · exact absurd hM hNotOdd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · cases hHd
        · cases hHd
        · have hP : evalLowerPremise (δ := 0) (Θ := []) mask env (fun _ v => v)
              (maskHyp mask (.judg .isOdd) gHNil) k0 infParityOdd.premises =
              gAbsent .isEven (numTm n) (gQCont0 (gAct0 k0)) := by
            classical
            change gAbsentM mask .isEven (rename (fun _ v => v) (evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl))) _
              (gQCont0 (gAct0 k0)) = _
            rw [OSLF.Binding.rename_id, hArg]
            simp only [gAbsentM, hNotEven, ↓reduceIte]
          rw [hP] at hEqM
          exact .inr (.inl (by simpa [BinderStack.toBag, s1] using hEqM))
    · have hSt' : CStep NatParityTheory mask
          (Bg + (BinderStack.nil (Sg := NatSig) (Judg := ParityJudg) (Γ₀ := [])).toBag +
            {⟨[], gAbsent .isEven (numTm n) (gQCont0 (gAct0 k0))⟩}) M₂ := by
        simpa [BinderStack.toBag, s1] using hSt
      obtain ⟨r, hr, hG, made, hTake, _, _, hProd, hEqM⟩ :=
        Compilation.cstep_active_inv hBgD .nil hSt' ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
      cases hr with
      | absentCF Γ' j0 _ =>
          let assign := fun v => unincludeTerm (hG v)
          rw [show hG = mkTAssign assign from Compilation.eq_mkTAssign_uninclude hG] at hTake hProd
          have h1 := (List.cons.inj hTake).1
          have hΓ : Γ' = [] := Compilation.obs_ctx_eq h1; subst Γ'
          have hT := (observe_eq_scopedLabel_mk h1).2
          have hA2 := (Args.cons.inj (Args.cons.inj (eq_of_heq (Term.op.inj hT).2)).2).1
          have hMade : made = [s2] := by
            apply Compilation.single_prod_extract (assign := assign) _ hProd
            exact congrArg (Term.op (S := signature (targetSig NatSig ParityJudg)
                (ground (targetSig NatSig ParityJudg)).arity) (.inl TargetOp.aAct0))
              (congrArg (fun x => Args.cons x Args.nil) hA2)
          exact .inr (.inr (.inl (by simpa [BinderStack.toBag, hMade] using hEqM)))
      | _ =>
          have h1 := (List.cons.inj hTake).1
          exact absurd (Compilation.observe_op_head_eq h1).2 (by intro h; cases h)
    · have hSt' : CStep NatParityTheory mask
          (Bg + (BinderStack.nil (Sg := NatSig) (Judg := ParityJudg) (Γ₀ := [])).toBag +
            {⟨[], gAct0 (gQCont0 (gAct0 k0))⟩}) M₂ := by
        simpa [BinderStack.toBag, s2] using hSt
      have hEq := Compilation.inv_act0 hBgD .nil (gAct0 k0) hSt'
      exact .inr (.inr (.inr (.inl (by simpa [BinderStack.toBag, s3] using hEq))))
    · have hSt' : CStep NatParityTheory mask
          (Bg + (BinderStack.nil (Sg := NatSig) (Judg := ParityJudg) (Γ₀ := [])).toBag +
            {⟨[], gAct0 (gQCont0 gOk)⟩}) M₂ := by
        simpa [BinderStack.toBag, s3, k0] using hSt
      have hEq := Compilation.inv_act0 hBgD .nil gOk hSt'
      exact .inr (.inr (.inr (.inr (by simpa [BinderStack.toBag, s4] using hEq))))
    · exact absurd hSt (Compilation.cstep_terminal_impossible hBgD (Γ₀ := []) (term := gOk) trivial)
  intro M hRun
  have hStart : Inv (Bg + {⟨[], gJudgM mask .isOdd (numTm n) gHNil (gQCont0 gOk)⟩}) := by
    classical exact .inl (by simp [gJudgM, hNotOdd, s0, k0])
  have hInvM : Inv M := by
    induction hRun with
    | refl => exact hStart
    | tail _ hLast ih => exact hInvStep ih hLast
  refine ⟨?_, fun _ _ _ _ hM _ => absurd hM (natParity_hypLive_false _)⟩
  intro Δ j a k _ hMem
  have hNotBg : (⟨Δ, gAbsent j a k⟩ : ScopedAtom (targetSig NatSig ParityJudg) .atom) ∉ Bg :=
    fun hIn => by have := hBgD _ hIn; cases this
  rcases hInvM with rfl | rfl | rfl | rfl | rfl
  · rcases Multiset.mem_add.mp hMem with hIn | hSing
    · exact absurd hIn hNotBg
    · have hEq := Multiset.mem_singleton.mp hSing
      have hCtx : Δ = [] := (Sigma.mk.inj hEq).1; subst hCtx
      cases eq_of_heq (Sigma.mk.inj hEq).2
  · rcases Multiset.mem_add.mp hMem with hIn | hSing
    · exact absurd hIn hNotBg
    · have hEq := Multiset.mem_singleton.mp hSing
      have hCtx : Δ = [] := (Sigma.mk.inj hEq).1; subst hCtx
      have hT : gAbsent j a k = gAbsent .isEven (numTm n) (gQCont0 (gAct0 k0)) :=
        eq_of_heq (Sigma.mk.inj hEq).2
      have hJ : j = .isEven := TargetOp.aAbsent.inj (Term.op.inj hT).1
      subst hJ
      have hA : a = numTm n := (Args.cons.inj (eq_of_heq (Term.op.inj hT).2)).1
      subst hA
      exact hQn
  · rcases Multiset.mem_add.mp hMem with hIn | hSing
    · exact absurd hIn hNotBg
    · have hEq := Multiset.mem_singleton.mp hSing
      have hCtx : Δ = [] := (Sigma.mk.inj hEq).1; subst hCtx
      cases eq_of_heq (Sigma.mk.inj hEq).2
  · rcases Multiset.mem_add.mp hMem with hIn | hSing
    · exact absurd hIn hNotBg
    · have hEq := Multiset.mem_singleton.mp hSing
      have hCtx : Δ = [] := (Sigma.mk.inj hEq).1; subst hCtx
      cases eq_of_heq (Sigma.mk.inj hEq).2
  · rcases Multiset.mem_add.mp hMem with hIn | hSing
    · exact absurd hIn hNotBg
    · have hEq := Multiset.mem_singleton.mp hSing
      have hCtx : Δ = [] := (Sigma.mk.inj hEq).1; subst hCtx
      cases eq_of_heq (Sigma.mk.inj hEq).2

/-- **Positive Control 7 (`posControl_nonzero_stratum_infinite_carrier`, Upgrade 2)**:
Concrete nonzero-stratum (`k = 1`, `isOdd` at stratum 1 calling `absent isEven` at stratum 0)
application over the **INFINITE** Peano carrier `NatSig`:
1. `NatParityTheory` is validly stratified with `parityRank (.judg .isOdd) = 1`;
2. The stratum-0 lower extension (`isEven`) is **infinite**, so ANY global finite
   `LowerBackground` is **unsatisfiable** (`¬ ∃ Bg, LowerBackground ... Bg`);
3. Using the finite on-demand background `onDemandBg ... [isEven(3), isEven(4)]`,
   compiled `RuleSyntax.Transition` **SUCCEEDS** on `isOdd(3)` (confirming absence of `isEven(3)`)
   AND **BLOCKS** `isOdd(4)` (finding the positive witness `isEven(4)` in `onDemandBg`)! -/
theorem posControl_nonzero_stratum_infinite_carrier :
    let qs : List (LowerQuery NatSig ParityJudg) :=
      [⟨[], .isEven, gHNil, numTm 3⟩, ⟨[], .isEven, gHNil, numTm 4⟩]
    let bg := onDemandBg (hypLive NatParityTheory)
      (StratLower NatParityTheory (hypLive NatParityTheory) 1) qs
    ValidStratification NatParityTheory parityRank ∧
    parityRank (.judg .isOdd) = 1 ∧
    (¬ ∃ Bg : Multiset (ScopedAtom (targetSig NatSig ParityJudg) .atom),
      LowerBackground (hypLive NatParityTheory)
        (StratLower NatParityTheory (hypLive NatParityTheory) 1) Bg) ∧
    (StratLower NatParityTheory (hypLive NatParityTheory) 2 .isOdd (Γ := []) gHNil (numTm 3) ∧
      CompiledReaches NatParityTheory (hypLive NatParityTheory) bg (Γ := [])
        (gJudgM (hypLive NatParityTheory) .isOdd (numTm 3) gHNil (gQCont0 gOk)) gOk) ∧
    (¬ StratLower NatParityTheory (hypLive NatParityTheory) 2 .isOdd (Γ := []) gHNil (numTm 4) ∧
      ¬ CompiledReaches NatParityTheory (hypLive NatParityTheory) bg (Γ := [])
        (gJudgM (hypLive NatParityTheory) .isOdd (numTm 4) gHNil (gQCont0 gOk)) gOk) := by
  intro qs bg
  have hSc := onDemandBg_scoped (hypLive NatParityTheory)
    (StratLower NatParityTheory (hypLive NatParityTheory) 1) qs
  have hAd := (stratified_absent_adequate natParity_validStratification 1 hSc (Γ := [])).1
  have hQ3 : CheckedAbsentAlong NatParityTheory (hypLive NatParityTheory) bg (Γ := [])
      (gJudgM (hypLive NatParityTheory) .isOdd (numTm 3) gHNil (gQCont0 gOk)) (· ∈ qs) :=
    natParity_isOdd_checkedAbsent bg hSc.1 3 (· ∈ qs) List.mem_cons_self
  have hQ4 : CheckedAbsentAlong NatParityTheory (hypLive NatParityTheory) bg (Γ := [])
      (gJudgM (hypLive NatParityTheory) .isOdd (numTm 4) gHNil (gQCont0 gOk)) (· ∈ qs) :=
    natParity_isOdd_checkedAbsent bg hSc.1 4 (· ∈ qs) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hOdd3 : StratLower NatParityTheory (hypLive NatParityTheory) 2 .isOdd (Γ := []) gHNil (numTm 3) := by
    let env : PatEnv NatSig ParityJudg [0] [] := fun | ⟨0, _⟩ => numTm 3
    have hE0 : evalHOPat env (.meta0 (δ := 0) ⟨0, by simp⟩ rfl) = numTm 3 :=
      OSLF.Binding.rename_id _
    rw [← hE0]
    refine .jInf infParityOdd (by simp) env ?_
    refine .pAbsent ?_ .pOk
    rw [evalPatAt_zero, hE0, maskHyp_nil, maskHyp_nil]
    intro hEven3
    obtain ⟨k, hk⟩ := (natParity_isEven_iff 3).mp hEven3
    omega
  have hNotOdd4 : ¬ StratLower NatParityTheory (hypLive NatParityTheory) 2 .isOdd (Γ := []) gHNil (numTm 4) := by
    intro hDer
    rcases inv_judg_sem hDer with hM | ⟨inf, hMem, hHd, env, hArg, hP⟩
    · rw [maskHyp_nil] at hM; exact not_hypMem_nil _ _ hM
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · cases hHd
      · cases hHd
      · cases hP with
        | pAbsent hAbs _ =>
            rw [evalPatAt_zero, hArg, maskHyp_nil, maskHyp_nil] at hAbs
            exact hAbs ((natParity_isEven_iff 4).mpr ⟨2, rfl⟩)
  exact ⟨natParity_validStratification, rfl, natParity_no_global_finite_lowerBackground,
    ⟨hOdd3, (hAd .isOdd (numTm 3) hQ3).mpr hOdd3⟩,
    ⟨hNotOdd4, fun hC => hNotOdd4 ((hAd .isOdd (numTm 4) hQ4).mp hC)⟩⟩

/-! #### Positive Control 8 (Upgrade 4B): Cyclic Rewrite Graph & Simple-Path Cycle Breaking -/

abbrev CyclePathSig : HOSig where
  Const := Fin 4
  Unary := Empty
  Binary := Empty
  Binder := Empty
  BindBin := Empty

abbrev CyclePathTheory : Theory CyclePathSig Empty where
  equations := []
  rewrites := [mkConstRw (0 : Fin 4) 1, mkConstRw 1 0, mkConstRw 1 2]
  inferences := []

/-- **Positive Control 8 (`posControl_simple_path_breaks_cycle`, Upgrade 4B)**:
On the cyclic rewrite theory `A ~> B, B ~> A, B ~> C` (with unreachable `Dead`):
1. `A` reaches `C` via a 2-step simple visited-tracking path AND compiled `RuleSyntax.Transition`;
2. Every simple path from `A` has length `< 3` (cannot loop through `A ↔ B`!);
3. `Dead` is unreachable in both `SimplePath` AND compiled `RuleSyntax.Transition`! -/
theorem posControl_simple_path_breaks_cycle :
    let R := StepModEq CyclePathTheory (hypLive CyclePathTheory)
      (StratLower CyclePathTheory (hypLive CyclePathTheory) 0) (Γ := []) gHNil
    SimplePathLen R [] 2 (gConst (0 : Fin 4)) (gConst 2) ∧
    CompiledReaches CyclePathTheory (hypLive CyclePathTheory) [] (Γ := [])
      (gReachM (hypLive CyclePathTheory) (gConst (0 : Fin 4)) (gConst 2) gHNil (gQCont0 gOk)) gOk ∧
    (∀ n t, SimplePathLen R [] n (gConst (0 : Fin 4)) t → n < 3) ∧
    ¬ SimplePath R [] (gConst (0 : Fin 4)) (gConst 3) ∧
    ¬ CompiledReaches CyclePathTheory (hypLive CyclePathTheory) [] (Γ := [])
      (gReachM (hypLive CyclePathTheory) (gConst (0 : Fin 4)) (gConst 3) gHNil (gQCont0 gOk)) gOk := by
  intro R
  classical
  have hAB : R (gConst (0 : Fin 4)) (gConst 1) :=
    .stepModMk (.eqRefl _) (.rwRule (mkConstRw (Sg := CyclePathSig) (Judg := Empty) (0 : Fin 4) 1) (by simp) emptyPatEnv .pOk) (.eqRefl _)
  have hBC : R (gConst (1 : Fin 4)) (gConst 2) :=
    .stepModMk (.eqRefl _) (.rwRule (mkConstRw (Sg := CyclePathSig) (Judg := Empty) (1 : Fin 4) 2) (by simp) emptyPatEnv .pOk) (.eqRefl _)
  have hNe01 : (gConst (Sg := CyclePathSig) (Judg := Empty) (Γ := []) (1 : Fin 4)) ≠
      gConst (Sg := CyclePathSig) (Judg := Empty) (Γ := []) (0 : Fin 4) :=
    fun h => absurd (TargetOp.tConst.inj (Term.op.inj h).1) (by decide)
  have hNe21 : (gConst (Sg := CyclePathSig) (Judg := Empty) (Γ := []) (2 : Fin 4)) ≠
      gConst (Sg := CyclePathSig) (Judg := Empty) (Γ := []) (1 : Fin 4) :=
    fun h => absurd (TargetOp.tConst.inj (Term.op.inj h).1) (by decide)
  have hNe20 : (gConst (Sg := CyclePathSig) (Judg := Empty) (Γ := []) (2 : Fin 4)) ≠
      gConst (Sg := CyclePathSig) (Judg := Empty) (Γ := []) (0 : Fin 4) :=
    fun h => absurd (TargetOp.tConst.inj (Term.op.inj h).1) (by decide)
  have hSimpLen : SimplePathLen R [] 2 (gConst (0 : Fin 4)) (gConst 2) :=
    .step hAB (by simp [hNe01]) (.step hBC (by simp [hNe21, hNe20]) .stay)
  have hSimp : SimplePath R [] (gConst (0 : Fin 4)) (gConst 2) :=
    simplePath_iff_exists_len.mpr ⟨2, hSimpLen⟩
  let S : Finset (Term (targetSig CyclePathSig Empty) [] .tm) :=
    {gConst (Sg := CyclePathSig) (Judg := Empty) (Γ := []) (0 : Fin 4),
     gConst (Sg := CyclePathSig) (Judg := Empty) (Γ := []) (1 : Fin 4),
     gConst (Sg := CyclePathSig) (Judg := Empty) (Γ := []) (2 : Fin 4)}
  have hClosed : ∀ u v, u ∈ S → R u v → v ∈ S := by
    intro u v hu hSt
    cases hSt with
    | stepModMk hE1 hRaw hE2 =>
        have hEq1 := eqEquiv_eq_of_no_equations rfl hE1
        have hEq2 := eqEquiv_eq_of_no_equations rfl hE2
        subst hEq1; subst hEq2
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · obtain ⟨rw, hMem, _, _, hRhs, _⟩ := inv_oneRaw_const hRaw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl <;> (rw [← hRhs]; simp [S, evalHOPat])
        · obtain ⟨rw, hMem, _, _, hRhs, _⟩ := inv_oneRaw_const hRaw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl <;> (rw [← hRhs]; simp [S, evalHOPat])
        · obtain ⟨rw, hMem, _, _, hRhs, _⟩ := inv_oneRaw_const hRaw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl <;> (rw [← hRhs]; simp [S, evalHOPat])
  have hSCard : S.card ≤ 3 := Finset.card_le_three
  have hNotDead : ¬ SimplePath R [] (gConst (0 : Fin 4)) (gConst 3) := by
    intro hP
    have hRT := simplePath_to_reflTransGen hP
    have hInS : (gConst (3 : Fin 4) : Term (targetSig CyclePathSig Empty) [] .tm) ∈ S := by
      have hMemS : ∀ {x y}, Relation.ReflTransGen R x y → x ∈ S → y ∈ S := by
        intro x y hR hx
        induction hR with
        | refl => exact hx
        | tail _ hLast ih => exact hClosed _ _ ih hLast
      exact hMemS hRT (by simp [S])
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hInS
    rcases hInS with hE | hE | hE <;>
      exact absurd (TargetOp.tConst.inj (Term.op.inj hE).1) (by decide)
  have hAd : ∀ t : Term (targetSig CyclePathSig Empty) [] .tm,
      SimplePath R [] (gConst (0 : Fin 4)) t ↔
        CompiledReaches CyclePathTheory (hypLive CyclePathTheory) []
          (gReachM (hypLive CyclePathTheory) (gConst (0 : Fin 4)) t gHNil (gQCont0 gOk)) gOk :=
    fun t => (path_simple_visited_adequate (T := CyclePathTheory)
      (scopedLowerBackground_zero CyclePathTheory (hypLive CyclePathTheory))
      (Γ := []) (gConst (0 : Fin 4)) t
      (checkedAbsentAlong_univ CyclePathTheory (hypLive CyclePathTheory) [] _)).2
  refine ⟨hSimpLen, (hAd (gConst 2)).mp hSimp, ?_, hNotDead, fun hC => hNotDead ((hAd (gConst 3)).mpr hC)⟩
  intro n t hL
  have hLt := simplePath_length_lt_card S hL (by simp [S]) hClosed
  omega

/-! #### Negative Control 1: True Reflection Inertness -/

/-- **Negative Control 1 (`negControl_quoted_rule_inert`)**:
A quoted rule thunk `@0(done 0)` sitting in the `RuleSyntax` state produces ZERO `Acting.Step`
and ZERO `RuleSyntax.Transition` firings under `hoActivationProgram`, whereas activating `*`
on `@1(x. done x)` applied to `numTm 7` fires uniquely in one step to `done (numTm 7)`. -/
theorem negControl_quoted_rule_inert :
    let q : Term (targetSig NatSig Unit) [] .cont0 := gQCont0 (gDone (numTm 0))
    (∀ w', ¬ RuleSyntax.Reflection.Acting.Step (declarations (targetSig NatSig Unit))
      (∅ : RuleSyntax.Program (Terms (targetSig NatSig Unit)))
      (reflectLang (Sg := NatSig) (Judg := Unit)).reads
      (initScopedState ⟨[], gOk⟩ [⟨[], gQuotedCont0 q⟩]) w') ∧
    (∀ w', ¬ RuleSyntax.Transition (contextual (targetSig NatSig Unit)) Nat
      (declarations (targetSig NatSig Unit)) (hoActivationProgram (Sg := NatSig) (Judg := Unit))
      (initScopedState ⟨[], gOk⟩ [⟨[], gQuotedCont0 q⟩]) w') ∧
    (∃ w', RuleSyntax.Transition (contextual (targetSig NatSig Unit)) Nat
      (declarations (targetSig NatSig Unit)) {ruleAct1At (Sg := NatSig) (Judg := Unit) []}
      (initScopedState ⟨[], gOk⟩ [⟨[], gAct1 (gQCont1 (gDone (.var .zero))) (numTm 7)⟩]) w' ∧
      ScopedCarriesBag w' (Multiset.ofList [⟨[], gDone (numTm 7)⟩])) := by
  intro q
  exact ⟨(quoted_rule_inert q).2.1, (quoted_rule_inert q).2.2,
    (activation_fires_continuation (gDone (.var .zero)) (numTm 7)).1⟩

/-! #### Negative Control 3: Unstratified Negation Obstruction (`p :- absent p`) -/

abbrev CycleSig : HOSig where
  Const := Unit
  Unary := Empty
  Binary := Empty
  Binder := Empty
  BindBin := Empty

abbrev infCycleNeg : InfDecl CycleSig Unit where
  head := ()
  arities := []
  arg := .const ()
  premises := .absent () (.const ()) .ok
  argMatch := .const (Sg := CycleSig) ()
  argCov := fun m => Fin.elim0 m

abbrev CycleTheory : Theory CycleSig Unit where
  equations := []
  rewrites := []
  inferences := [infCycleNeg]

/-- **Negative Control 3 (`negControl_unstratified_cycle_obstruction`)**:
The cyclic theory `p(()) :- absent p(())` admits NO valid stratification rank AND NO
consistent classical model `M` satisfying `∀ a, M a ↔ (a = () ∧ ¬ M a)`! -/
theorem negControl_unstratified_cycle_obstruction :
    (¬ ∃ rank : DepNode Unit → ℕ, ValidStratification CycleTheory rank) ∧
    (¬ ∃ M : Term (targetSig CycleSig Unit) [] .tm → Prop,
      ∀ a, M a ↔ (a = gConst () ∧ ¬ M a)) := by
  constructor
  · rintro ⟨rank, hStrat⟩
    have hNeg : NegEdge CycleTheory (.judg ()) (.judg ()) :=
      ⟨infCycleNeg, List.mem_cons_self, rfl, .inl rfl⟩
    exact Nat.lt_irrefl _ (hStrat.neg_lt _ _ hNeg)
  · rintro ⟨M, hM⟩
    have h := hM (gConst ())
    exact (h.mp (h.mpr ⟨rfl, fun hm => (h.mp hm).2 hm⟩)).2
      (h.mpr ⟨rfl, fun hm => (h.mp hm).2 hm⟩)

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.GSLTCompilation
