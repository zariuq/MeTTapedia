module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.AnswerCounts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.FiniteHOCompilation

/-!
# Finite Rule-List Index Bridge and Small-Step Focus-Stack Execution on `RuleSyntax.Transition`

This module relates strictly finite rule lists (`Program.ofList rules`, whose site type is
canonically equivalent to `Fin rules.length` via `AnswerCounts.Program.ofListSiteEquiv`)
directly to genuine small-step `RuleSyntax.Transition` executions.

## Architecture

1. **Section 1 (`RuleIndexBridge`)**: Exact correspondence between `RuleSyntax.Transition`
   over `Program.ofList rules` and explicit finite rule-index traces
   `IndexedTrace ... rules s t (idxs : List (Fin rules.length))`, including step-count
   conservation (`indexedTrace_iff_stepN`) and exact index-preserving forward and backward
   strong bisimulation lifted from `GuardedBridge`.
2. **Section 2 (`FiniteSmallStepMachine`)**: A strictly finite small-step focus-stack machine
   compiled to an explicit finite `List (Rule (Terms (SmallStepSig F Judg)))` at a single
   fixed frame context `[.val none]` (zero depth parameter). Supports multi-sorted zipper
   focus-stack descent and return, bidirectional conditional equations (`aExchange`),
   conditional rewrites modulo equations (`aStep`) and 2-rule reachability (`aReach`),
   conditional inferences, scoped hypotheses with leak-free lookup (`aHypLookup`), native
   `Check.predicate .none` stratified absence guards, and explicit small-step Church-frame
   projection reduction (`fParent (fPair e x) → e`, `fVar (fPair e x) → x`,
   `fParent fClosed → fClosed`) with exact bidirectional adequacy on real
   `RuleSyntax.Transition` (`finite_smallStep_transition_adequate`).
3. **Section 3 (`FiniteHOBridge`)**: Explicit rule-index bridge connecting
   `FiniteHOCompilation.compileFiniteHO` on the closed-context flat-frame fragment directly
   to `IndexedTrace` over `Program.ofList (compileSmallStepList ...)` (`finiteHO_index_bridge`),
   together with an explicit scope and separation boundary theorem
   (`eager_binder_norm_scope_note`).
4. **Section 4 (`Controls`)**: Kernel-verified positive and negative controls on genuine
   `RuleSyntax.Transition`, exercising concrete finite `Fin N` traces for equations +
   rewrites + inference + `absent`, step-by-step Church-frame normalization, single-index
   rule deletion blocking dependent derivations, and native `absent` guard blocking.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.FiniteRuleTransition

open _root_.Relation
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Interface (Frames)
open Interface.Frames (Frame contextual)
open Contextual (Terms declarations)
open DelimitedControl.GroundBridge (ground label unincludeTerm unincludeArgs
  includeTerm_unincludeTerm unincludeTerm_includeTerm MentionsMeta MentionsMetaArgs
  mentionsMeta_generator_iff)
open GSLTCompilation.GuardedBridge
open FiniteHOCompilation.ChurchFrameFiniteHO

/-! ## Section 1: Finite Rule-List Index Correspondence on `RuleSyntax.Transition` -/

namespace RuleIndexBridge

section GenericFrames

universe uO uT uH uE uOcc

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}

/-- Canonical `Fintype` structure on `(Program.ofList rules).Site` via
`AnswerCounts.Program.ofListSiteEquiv`. -/
@[instance_reducible]
def ofListSiteFintype (rules : List (Rule Tm)) : Fintype (Program.ofList rules).Site :=
  Fintype.ofEquiv (Fin rules.length) (Program.ofListSiteEquiv rules).symm

/-- Exact cardinality of `(Program.ofList rules).Site`: literally `rules.length`. -/
theorem ofList_site_card (rules : List (Rule Tm)) :
    @Fintype.card (Program.ofList rules).Site (ofListSiteFintype rules) = rules.length := by
  let _ : Fintype (Program.ofList rules).Site := ofListSiteFintype rules
  rw [Fintype.card_congr (Program.ofListSiteEquiv rules), Fintype.card_fin]

/-- `(Program.ofList rules).Site` is strictly finite for every rule list `rules`. -/
theorem ofList_site_finite (rules : List (Rule Tm)) : Finite (Program.ofList rules).Site :=
  @Finite.of_fintype _ (ofListSiteFintype rules)

variable (X : Frames Tm Hom) (O : Type uOcc) [DecidableEq O] (E : Extensions.{uO, uH, uE} Hom)

/-- A single valid `RuleSyntax.Firing` of `Program.ofList rules` tagged with its exact finite
rule index `i : Fin rules.length` (via `Program.ofListIndex`). -/
def IndexedStep (rules : List (Rule Tm)) (i : Fin rules.length)
    (s t : State Tm O) : Prop :=
  ∃ f : Firing O E (Program.ofList rules) s.frame,
    Program.ofListIndex rules f.site = i ∧
    f.rule = rules[i] ∧
    f.Admits X s ∧
    f.result X s = t

/-- An indexed small-step firing trace over `Program.ofList rules` recording the exact finite
rule index `i : Fin rules.length` fired at every transition step. -/
inductive IndexedTrace (rules : List (Rule Tm)) :
    State Tm O → State Tm O → List (Fin rules.length) → Prop where
  | nil {s : State Tm O} : IndexedTrace rules s s []
  | cons {s u t : State Tm O} {i : Fin rules.length} {idxs : List (Fin rules.length)} :
      IndexedStep X O E rules i s u →
      IndexedTrace rules u t idxs →
      IndexedTrace rules s t (i :: idxs)

/-- **Exact Single-Step Rule-Index Correspondence (`transition_iff_exists_ruleIndex`)**:
A genuine `RuleSyntax.Transition` of `Program.ofList rules` occurs if and only if some
valid firing uses a concrete finite rule index `i : Fin rules.length` and fires `rules[i]`. -/
theorem transition_iff_exists_ruleIndex (rules : List (Rule Tm)) (s t : State Tm O) :
    RuleSyntax.Transition X O E (Program.ofList rules) s t ↔
      ∃ i : Fin rules.length,
        ∃ f : Firing O E (Program.ofList rules) s.frame,
          Program.ofListIndex rules f.site = i ∧
          f.rule = rules[i] ∧
          f.Admits X s ∧
          f.result X s = t := by
  constructor
  · rintro ⟨f, hValid, hRes⟩
    refine ⟨Program.ofListIndex rules f.site, f, rfl, ?_, hValid, hRes⟩
    exact f.rule_site.symm.trans (Program.rule_eq_getElem_ofListIndex rules f.site)
  · rintro ⟨_, f, _, _, hValid, hRes⟩
    exact ⟨f, hValid, hRes⟩

theorem transition_iff_exists_indexedStep (rules : List (Rule Tm)) (s t : State Tm O) :
    RuleSyntax.Transition X O E (Program.ofList rules) s t ↔
      ∃ i : Fin rules.length, IndexedStep X O E rules i s t :=
  transition_iff_exists_ruleIndex X O E rules s t

theorem indexedTrace_single {rules : List (Rule Tm)} {i : Fin rules.length} {s t : State Tm O}
    (h : IndexedStep X O E rules i s t) :
    IndexedTrace X O E rules s t [i] :=
  .cons h .nil

theorem indexedTrace_trans {rules : List (Rule Tm)} {s u t : State Tm O}
    {idxs₁ idxs₂ : List (Fin rules.length)}
    (h₁ : IndexedTrace X O E rules s u idxs₁)
    (h₂ : IndexedTrace X O E rules u t idxs₂) :
    IndexedTrace X O E rules s t (idxs₁ ++ idxs₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hStep _ ih => exact .cons hStep (ih h₂)

theorem indexedTrace_tail {rules : List (Rule Tm)} {s u t : State Tm O}
    {idxs : List (Fin rules.length)} {i : Fin rules.length}
    (h₁ : IndexedTrace X O E rules s u idxs)
    (h₂ : IndexedStep X O E rules i u t) :
    IndexedTrace X O E rules s t (idxs ++ [i]) :=
  indexedTrace_trans X O E h₁ (indexedTrace_single X O E h₂)

/-- **Exact Multi-Step Trace Correspondence (`reflTransGen_transition_iff_exists_indexedTrace`)**:
Multi-step reachability on real `RuleSyntax.Transition` over `Program.ofList rules` holds if
and only if there exists a finite list of rule indices `idxs : List (Fin rules.length)`
witnessing `IndexedTrace`. -/
theorem reflTransGen_transition_iff_exists_indexedTrace
    (rules : List (Rule Tm)) (s t : State Tm O) :
    Relation.ReflTransGen (RuleSyntax.Transition X O E (Program.ofList rules)) s t ↔
      ∃ idxs : List (Fin rules.length), IndexedTrace X O E rules s t idxs := by
  constructor
  · intro hRun
    induction hRun with
    | refl => exact ⟨[], .nil⟩
    | tail _ hLast ih =>
        obtain ⟨idxs, hTr⟩ := ih
        obtain ⟨i, hStep⟩ := (transition_iff_exists_indexedStep X O E rules _ _).mp hLast
        exact ⟨idxs ++ [i], indexedTrace_tail X O E hTr hStep⟩
  · rintro ⟨idxs, hTr⟩
    induction hTr with
    | nil => exact .refl
    | cons hStep _ ih =>
        exact .head ((transition_iff_exists_indexedStep X O E rules _ _).mpr ⟨_, hStep⟩) ih

/-- Every recorded index `i ∈ idxs` in an `IndexedTrace` literally fires `rules[i]` at a
genuine reachable intermediate `RuleSyntax.Firing` along the run. -/
theorem indexedTrace_step_rule_mem {rules : List (Rule Tm)} {s t : State Tm O}
    {idxs : List (Fin rules.length)} (hTr : IndexedTrace X O E rules s t idxs) :
    ∀ i ∈ idxs, ∃ u v : State Tm O,
      IndexedStep X O E rules i u v ∧
      Relation.ReflTransGen (RuleSyntax.Transition X O E (Program.ofList rules)) s u ∧
      Relation.ReflTransGen (RuleSyntax.Transition X O E (Program.ofList rules)) v t := by
  induction hTr with
  | nil => intro _ hi; exact nomatch hi
  | cons hStep hRest ih =>
      rename_i s₀ u₀ t₀ j rest
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hIn
      · exact ⟨s₀, u₀, hStep, .refl,
          (reflTransGen_transition_iff_exists_indexedTrace X O E rules u₀ t₀).mpr ⟨rest, hRest⟩⟩
      · obtain ⟨u, v, hSt, hPre, hPost⟩ := ih i hIn
        have hFirst : RuleSyntax.Transition X O E (Program.ofList rules) s₀ u₀ :=
          (transition_iff_exists_indexedStep X O E rules s₀ u₀).mpr ⟨j, hStep⟩
        exact ⟨u, v, hSt, .head hFirst hPre, hPost⟩

/-- Step-count predicate on an arbitrary binary relation (universe-polymorphic). -/
inductive StepCount {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop where
  | zero {x : α} : StepCount R 0 x x
  | succ {n : ℕ} {x y z : α} : R x y → StepCount R n y z → StepCount R (n + 1) x z

/-- **Exact Trace-Length = Step-Count Conservation (`indexedTrace_iff_stepCount`)**:
There exists an `IndexedTrace` of length `n` from `s` to `t` if and only if `t` is reachable
from `s` in exactly `n` steps of `RuleSyntax.Transition`. -/
theorem indexedTrace_iff_stepCount (rules : List (Rule Tm)) (s t : State Tm O) (n : ℕ) :
    (∃ idxs : List (Fin rules.length), idxs.length = n ∧ IndexedTrace X O E rules s t idxs) ↔
      StepCount (RuleSyntax.Transition X O E (Program.ofList rules)) n s t := by
  constructor
  · rintro ⟨idxs, rfl, hTr⟩
    induction hTr with
    | nil => exact .zero
    | cons hStep _ ih =>
        exact .succ ((transition_iff_exists_indexedStep X O E rules _ _).mpr ⟨_, hStep⟩) ih
  · intro hSteps
    induction hSteps with
    | zero => exact ⟨[], rfl, .nil⟩
    | succ hTr _ ih =>
        obtain ⟨i, hStep⟩ := (transition_iff_exists_indexedStep X O E rules _ _).mp hTr
        obtain ⟨idxs, hLen, hTrace⟩ := ih
        exact ⟨i :: idxs, by simp [hLen], .cons hStep hTrace⟩

end GenericFrames

section GuardedIndexedBisim

variable {S : Signature}

/-- Single indexed guarded multiset step firing specifically `rules[i]`. -/
def GuardedIndexedStep (atomSort : S.Srt) (rules : List (Rule (Terms S)))
    (i : Fin rules.length) (M M' : Multiset (ScopedAtom S atomSort)) : Prop :=
  open scoped Classical in
  ∃ taken read made : List (ScopedAtom S atomSort),
    GuardedGroundFires atomSort rules[i] M taken read made ∧
    Multiset.ofList taken + Multiset.ofList read ≤ M ∧
    M' = M - Multiset.ofList taken + Multiset.ofList made

/-- Multi-step guarded multiset trace recording the exact fired rule indices `Fin rules.length`. -/
inductive GuardedIndexedTrace (atomSort : S.Srt) (rules : List (Rule (Terms S))) :
    Multiset (ScopedAtom S atomSort) → Multiset (ScopedAtom S atomSort) →
    List (Fin rules.length) → Prop where
  | nil {M : Multiset (ScopedAtom S atomSort)} : GuardedIndexedTrace atomSort rules M M []
  | cons {M M₁ M₂ : Multiset (ScopedAtom S atomSort)}
      {i : Fin rules.length} {idxs : List (Fin rules.length)} :
      GuardedIndexedStep atomSort rules i M M₁ →
      GuardedIndexedTrace atomSort rules M₁ M₂ idxs →
      GuardedIndexedTrace atomSort rules M M₂ (i :: idxs)

theorem guardedIndexedTrace_single {atomSort : S.Srt} {rules : List (Rule (Terms S))}
    {i : Fin rules.length} {M M' : Multiset (ScopedAtom S atomSort)}
    (h : GuardedIndexedStep atomSort rules i M M') :
    GuardedIndexedTrace atomSort rules M M' [i] :=
  .cons h .nil

theorem guardedIndexedTrace_trans {atomSort : S.Srt} {rules : List (Rule (Terms S))}
    {M₁ M₂ M₃ : Multiset (ScopedAtom S atomSort)} {idxs₁ idxs₂ : List (Fin rules.length)}
    (h₁ : GuardedIndexedTrace atomSort rules M₁ M₂ idxs₁)
    (h₂ : GuardedIndexedTrace atomSort rules M₂ M₃ idxs₂) :
    GuardedIndexedTrace atomSort rules M₁ M₃ (idxs₁ ++ idxs₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hStep _ ih => exact .cons hStep (ih h₂)

/-- Exact index-preserving forward strong bisimulation: firing `rules[i]` on multisets lifts
directly to an `IndexedStep` with the exact same index `i : Fin rules.length` on real
`RuleSyntax.Transition`. -/
theorem guarded_indexed_bisim_forward {O : Type} [DecidableEq O] [Infinite O]
    {atomSort : S.Srt} {rules : List (Rule (Terms S))}
    (hWF : ∀ r ∈ rules, GuardedWellFormedRule atomSort r)
    {w : RuleSyntax.State (Terms S) O} {M M' : Multiset (ScopedAtom S atomSort)}
    {i : Fin rules.length}
    (hCarry : ScopedCarriesBag w M)
    (hStep : GuardedIndexedStep atomSort rules i M M') :
    ∃ w', IndexedStep (contextual S) O (declarations S) rules i w w' ∧
      ScopedCarriesBag w' M' := by
  have hWFSingle : ∀ r ∈ ({rules[i]} : Program (Terms S)), GuardedWellFormedRule atomSort r := by
    intro r hr
    rw [Program.mem_singleton] at hr
    subst hr
    exact hWF rules[i] (List.getElem_mem i.isLt)
  obtain ⟨taken, read, made, hFires, hLe, hEq⟩ := hStep
  have hMStep : GuardedMultisetStep atomSort ({rules[i]} : Program (Terms S)) M M' :=
    ⟨rules[i], Program.mem_singleton.mpr rfl, taken, read, made, hFires, hLe, hEq⟩
  obtain ⟨w', ⟨f, hValid, hRes⟩, hCarry'⟩ := guarded_bisim_forward hWFSingle hCarry hMStep
  let occ : (Program.ofList rules).Occurrences f.rule :=
    ⟨Program.ofListSite rules i, (Program.rule_ofListSite rules i).trans f.singleton_rule.symm⟩
  let f' : Firing O (declarations S) (Program.ofList rules) w.frame := f.relocate occ
  refine ⟨w', ⟨f', ?_, ?_, hValid, hRes⟩, hCarry'⟩
  · exact Program.ofListIndex_ofListSite rules i
  · exact f.singleton_rule

/-- Exact index-preserving backward strong bisimulation: any `IndexedStep` at index
`i : Fin rules.length` on real `RuleSyntax.Transition` corresponds to a `GuardedIndexedStep`
firing specifically `rules[i]`. -/
theorem guarded_indexed_bisim_backward {O : Type} [DecidableEq O]
    {atomSort : S.Srt} {rules : List (Rule (Terms S))}
    (hWF : ∀ r ∈ rules, GuardedWellFormedRule atomSort r)
    {w w' : RuleSyntax.State (Terms S) O} {M : Multiset (ScopedAtom S atomSort)}
    {i : Fin rules.length}
    (hCarry : ScopedCarriesBag w M)
    (hStep : IndexedStep (contextual S) O (declarations S) rules i w w') :
    ∃ M', GuardedIndexedStep atomSort rules i M M' ∧ ScopedCarriesBag w' M' := by
  obtain ⟨f, _, hRuleEq, hValid, hRes⟩ := hStep
  have hWFSingle : ∀ r ∈ ({rules[i]} : Program (Terms S)), GuardedWellFormedRule atomSort r := by
    intro r hr
    rw [Program.mem_singleton] at hr
    subst hr
    exact hWF rules[i] (List.getElem_mem i.isLt)
  let fSingle : Firing O (declarations S) ({rules[i]} : Program (Terms S)) w.frame :=
    f.relocate ⟨PUnit.unit, hRuleEq.symm⟩
  have hTrSingle : RuleSyntax.Transition (contextual S) O (declarations S)
      ({rules[i]} : Program (Terms S)) w w' :=
    ⟨fSingle, hValid, hRes⟩
  obtain ⟨M', hMStep, hCarry'⟩ := guarded_bisim_backward hWFSingle hCarry hTrSingle
  obtain ⟨r, hrMem, taken, read, made, hFires, hLe, hEq⟩ := hMStep
  have hrEq : r = rules[i] := Program.mem_singleton.mp hrMem
  subst hrEq
  exact ⟨M', ⟨taken, read, made, hFires, hLe, hEq⟩, hCarry'⟩

/-- Multi-step index-preserving forward bisimulation: a `GuardedIndexedTrace` with indices
`idxs` lifts to an `IndexedTrace` with the exact same `idxs` on real `RuleSyntax.Transition`. -/
theorem guarded_indexed_runs_forward {O : Type} [DecidableEq O] [Infinite O]
    {atomSort : S.Srt} {rules : List (Rule (Terms S))}
    (hWF : ∀ r ∈ rules, GuardedWellFormedRule atomSort r)
    {w : RuleSyntax.State (Terms S) O} {M M' : Multiset (ScopedAtom S atomSort)}
    {idxs : List (Fin rules.length)}
    (hCarry : ScopedCarriesBag w M)
    (hRun : GuardedIndexedTrace atomSort rules M M' idxs) :
    ∃ w', IndexedTrace (contextual S) O (declarations S) rules w w' idxs ∧
      ScopedCarriesBag w' M' := by
  induction hRun generalizing w with
  | nil => exact ⟨w, .nil, hCarry⟩
  | cons hStep _ ih =>
      obtain ⟨w₁, hTr₁, hCarry₁⟩ := guarded_indexed_bisim_forward hWF hCarry hStep
      obtain ⟨w₂, hTr₂, hCarry₂⟩ := ih hCarry₁
      exact ⟨w₂, .cons hTr₁ hTr₂, hCarry₂⟩

/-- Multi-step index-preserving backward bisimulation: an `IndexedTrace` with indices `idxs`
on real `RuleSyntax.Transition` descends to a `GuardedIndexedTrace` with the exact same `idxs`. -/
theorem guarded_indexed_runs_backward {O : Type} [DecidableEq O]
    {atomSort : S.Srt} {rules : List (Rule (Terms S))}
    (hWF : ∀ r ∈ rules, GuardedWellFormedRule atomSort r)
    {w w' : RuleSyntax.State (Terms S) O} {M : Multiset (ScopedAtom S atomSort)}
    {idxs : List (Fin rules.length)}
    (hCarry : ScopedCarriesBag w M)
    (hRun : IndexedTrace (contextual S) O (declarations S) rules w w' idxs) :
    ∃ M', GuardedIndexedTrace atomSort rules M M' idxs ∧ ScopedCarriesBag w' M' := by
  induction hRun generalizing M with
  | nil => exact ⟨M, .nil, hCarry⟩
  | cons hStep _ ih =>
      obtain ⟨M₁, hMStep, hCarry₁⟩ := guarded_indexed_bisim_backward hWF hCarry hStep
      obtain ⟨M₂, hMRun, hCarry₂⟩ := ih hCarry₁
      exact ⟨M₂, .cons hMStep hMRun, hCarry₂⟩

end GuardedIndexedBisim

end RuleIndexBridge

/-! ## Section 2: Strictly Finite Small-Step Focus-Stack Machine on `RuleSyntax.Transition` -/

namespace FiniteSmallStepMachine

open RuleIndexBridge

/-! ### Part 2A: First-Order Multi-Sorted Signatures, Cast-Free Zippers, and Source Theory -/

/-- A first-order multi-sorted signature (zero object binders in constructor arities). -/
structure FOSig where
  Srt : Type
  Op : Srt → Type
  arity : {s : Srt} → Op s → List Srt

/-- Embed any `FOSig` into `Mettapedia.OSLF.Binding.Signature` with empty binder lists. -/
abbrev FOSig.toSignature (F : FOSig) : Signature where
  Srt := F.Srt
  Op := F.Op
  arity o := (F.arity o).map fun s => ([], s)

/-- Total number of constructor argument positions across a finite `FOSig`. -/
noncomputable def foArgPositions (F : FOSig) [Fintype F.Srt] [∀ s, Fintype (F.Op s)] : ℕ :=
  ((Finset.univ : Finset F.Srt).toList.map fun s =>
    ((Finset.univ : Finset (F.Op s)).toList.map fun o => (F.arity o).length).sum).sum

/-- Cast-free position deletion on a list (for multi-sorted zipper sibling lists). -/
def removeAt {α : Type*} : (as : List α) → Fin as.length → List α
  | _ :: as, ⟨0, _⟩ => as
  | a :: as, ⟨k + 1, hk⟩ => a :: removeAt as ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Arity list matching `(envSig F.toSignature).arity (.obj o)` definitionally. -/
abbrev envObjArity (F : FOSig) (as : List F.Srt) :
    List (List (Option F.Srt) × Option F.Srt) :=
  (as.map fun s => ([], s)).map fun p => (p.1.map some, some p.2)

/-- Split an argument list in `envSig F.toSignature` at position `idx` (cast-free). -/
def splitEnvArgs {F : FOSig} {Δ : Ctx (envSig F.toSignature)} :
    ∀ {as : List F.Srt} (idx : Fin as.length),
      Args (envSig F.toSignature) (envObjArity F as) Δ →
      Term (envSig F.toSignature) Δ (some as[idx]) ×
        Args (envSig F.toSignature) (envObjArity F (removeAt as idx)) Δ
  | _ :: _, ⟨0, _⟩, .cons hd tl => (hd, tl)
  | _ :: _, ⟨k + 1, hk⟩, .cons hd tl =>
      let p := splitEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl
      (p.1, .cons hd p.2)

/-- Plug a focused argument back into its zipper sibling list (cast-free). -/
def plugEnvArgs {F : FOSig} {Δ : Ctx (envSig F.toSignature)} :
    ∀ {as : List F.Srt} (idx : Fin as.length),
      Term (envSig F.toSignature) Δ (some as[idx]) →
      Args (envSig F.toSignature) (envObjArity F (removeAt as idx)) Δ →
      Args (envSig F.toSignature) (envObjArity F as) Δ
  | _ :: _, ⟨0, _⟩, x, tl => .cons x tl
  | _ :: _, ⟨k + 1, hk⟩, x, .cons hd rest =>
      .cons hd (plugEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x rest)

theorem plugEnvArgs_splitEnvArgs {F : FOSig} {Δ : Ctx (envSig F.toSignature)} :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (args : Args (envSig F.toSignature) (envObjArity F as) Δ),
      plugEnvArgs idx (splitEnvArgs idx args).1 (splitEnvArgs idx args).2 = args
  | _ :: _, ⟨0, _⟩, .cons _ _ => rfl
  | _ :: _, ⟨k + 1, hk⟩, .cons hd tl =>
      congrArg (Args.cons hd) (plugEnvArgs_splitEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl)

theorem splitEnvArgs_plugEnvArgs {F : FOSig} {Δ : Ctx (envSig F.toSignature)} :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (x : Term (envSig F.toSignature) Δ (some as[idx]))
      (sibs : Args (envSig F.toSignature) (envObjArity F (removeAt as idx)) Δ),
      splitEnvArgs idx (plugEnvArgs idx x sibs) = (x, sibs)
  | _ :: _, ⟨0, _⟩, _, _ => rfl
  | _ :: _, ⟨k + 1, hk⟩, x, .cons hd rest => by
      change (let p := splitEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩
                (plugEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x rest)
              (p.1, Args.cons hd p.2)) = (x, Args.cons hd rest)
      rw [splitEnvArgs_plugEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x rest]

section SourceTheory

variable {F : FOSig} {Judg : Type}

mutual
/-- First-order pattern over `F` with schematic metavariables `metas : List F.Srt`. -/
inductive FOPat (F : FOSig) (metas : List F.Srt) : F.Srt → Type where
  | mvar (i : Fin metas.length) : FOPat F metas metas[i]
  | op {s : F.Srt} (o : F.Op s) (args : FOPatArgs F metas (F.arity o)) : FOPat F metas s

/-- Argument list for `FOPat`. -/
inductive FOPatArgs (F : FOSig) (metas : List F.Srt) : List F.Srt → Type where
  | nil : FOPatArgs F metas []
  | cons {s : F.Srt} {as : List F.Srt} :
      FOPat F metas s → FOPatArgs F metas as → FOPatArgs F metas (s :: as)
end

mutual
/-- Metavariable occurrence predicate on `FOPat`. -/
def OccursInPat {metas : List F.Srt} (i : Fin metas.length) :
    {s : F.Srt} → FOPat F metas s → Prop
  | _, .mvar j => i = j
  | _, .op _ args => OccursInPatArgs i args

/-- Metavariable occurrence predicate on `FOPatArgs`. -/
def OccursInPatArgs {metas : List F.Srt} (i : Fin metas.length) :
    {as : List F.Srt} → FOPatArgs F metas as → Prop
  | _, .nil => False
  | _, .cons hd tl => OccursInPat i hd ∨ OccursInPatArgs i tl
end

/-- Flat-frame metavariable assignment at fixed context `[none]`. -/
abbrev EnvValAssign (F : FOSig) (metas : List F.Srt) : Type :=
  (i : Fin metas.length) → EnvTerm F.toSignature metas[i]

mutual
/-- Evaluate a `FOPat` under an `EnvValAssign` into `EnvTerm F.toSignature s`. -/
def evalPat {metas : List F.Srt} (env : EnvValAssign F metas) :
    {s : F.Srt} → FOPat F metas s → EnvTerm F.toSignature s
  | _, .mvar i => env i
  | _, .op o args => Term.op (S := envSig F.toSignature) (.obj o) (evalPatArgs env args)

/-- Evaluate `FOPatArgs` under an `EnvValAssign`. -/
def evalPatArgs {metas : List F.Srt} (env : EnvValAssign F metas) :
    {as : List F.Srt} → FOPatArgs F metas as →
      Args (envSig F.toSignature) (envObjArity F as) [none]
  | _, .nil => .nil
  | _, .cons hd tl => .cons (evalPat env hd) (evalPatArgs env tl)
end

/-- Premise language for `SmallStepTheory` supporting equations, steps modulo equations,
multi-step reachability (`~>*`), Church-frame normalization, judgments, stratified
`absent`, and scoped local hypotheses (`withHyp`). -/
inductive SSPremise (F : FOSig) (Judg : Type) (metas : List F.Srt) : Type where
  | eq (s : F.Srt) (t₁ t₂ : FOPat F metas s)
  | step (s : F.Srt) (t₁ t₂ : FOPat F metas s)
  | reach (s : F.Srt) (t₁ t₂ : FOPat F metas s)
  | norm (s : F.Srt) (t₁ t₂ : FOPat F metas s)
  | judg (j : Judg) (s : F.Srt) (t : FOPat F metas s)
  | absent (j : Judg) (s : F.Srt) (t : FOPat F metas s)
  | withHyp (jh : Judg) (sh : F.Srt) (hyp : FOPat F metas sh)
      (body : SSPremise F Judg metas)

/-- Balanced conditional bidirectional equation. -/
structure SSEquation (F : FOSig) (Judg : Type) where
  metas : List F.Srt
  sort : F.Srt
  lhs : FOPat F metas sort
  rhs : FOPat F metas sort
  premises : List (SSPremise F Judg metas)
  lhsAllMetas : ∀ i : Fin metas.length, OccursInPat i lhs
  rhsAllMetas : ∀ i : Fin metas.length, OccursInPat i rhs

/-- Directional conditional rewrite rule (allows erasing metavariables on `rhs`). -/
structure SSRewriteRule (F : FOSig) (Judg : Type) where
  metas : List F.Srt
  sort : F.Srt
  lhs : FOPat F metas sort
  rhs : FOPat F metas sort
  premises : List (SSPremise F Judg metas)
  lhsAllMetas : ∀ i : Fin metas.length, OccursInPat i lhs

/-- Conditional inference rule. -/
structure SSInferenceRule (F : FOSig) (Judg : Type) where
  head : Judg
  metas : List F.Srt
  sort : F.Srt
  lhs : FOPat F metas sort
  premises : List (SSPremise F Judg metas)
  lhsAllMetas : ∀ i : Fin metas.length, OccursInPat i lhs

/-- A finite multi-sorted theory for the small-step focus-stack machine. -/
structure SmallStepTheory (F : FOSig) (Judg : Type) where
  equations : List (SSEquation F Judg)
  rewrites : List (SSRewriteRule F Judg)
  inferences : List (SSInferenceRule F Judg)

/-- Fixed-context `[none]` hypothesis list (definitionally identical to `EnvHyps`). -/
abbrev SSHyps (F : FOSig) (Judg : Type) : Type :=
  List (Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s)

/-- Background fact multiset checked by native `Check.predicate .none` (`absent`) guards. -/
abbrev SSBg (F : FOSig) (Judg : Type) : Type :=
  Multiset (Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s)

/-- Source goals evaluated by the small-step focus-stack machine at fixed context `[none]`. -/
inductive SSGoal (F : FOSig) (Judg : Type) : Type where
  | eq (s : F.Srt) (t₁ t₂ : EnvTerm F.toSignature s)
  | step (s : F.Srt) (t₁ t₂ : EnvTerm F.toSignature s)
  | reach (s : F.Srt) (t₁ t₂ : EnvTerm F.toSignature s)
  | norm (r : Option F.Srt) (t₁ t₂ : Term (envSig F.toSignature) [none] r)
  | judg (j : Judg) (s : F.Srt) (t : EnvTerm F.toSignature s)
  | absent (j : Judg) (s : F.Srt) (t : EnvTerm F.toSignature s)
  | withHyp (jh : Judg) (sh : F.Srt) (hyp : EnvTerm F.toSignature sh) (body : SSGoal F Judg)

/-- Evaluate a syntactic premise `SSPremise` to an `SSGoal`. -/
def evalPremise {metas : List F.Srt} (env : EnvValAssign F metas) :
    SSPremise F Judg metas → SSGoal F Judg
  | .eq s t₁ t₂ => .eq s (evalPat env t₁) (evalPat env t₂)
  | .step s t₁ t₂ => .step s (evalPat env t₁) (evalPat env t₂)
  | .reach s t₁ t₂ => .reach s (evalPat env t₁) (evalPat env t₂)
  | .norm s t₁ t₂ => .norm (some s) (evalPat env t₁) (evalPat env t₂)
  | .judg j s t => .judg j s (evalPat env t)
  | .absent j s t => .absent j s (evalPat env t)
  | .withHyp jh sh hyp body => .withHyp jh sh (evalPat env hyp) (evalPremise env body)

/-- One-step small-step Church-frame projection reduction at fixed context `[none]`:
`fParent (fPair e x) → e`, `fVar (fPair e x) → x`, `fParent fClosed → fClosed`,
plus congruence across all frame and object constructor positions. -/
inductive NormStep1 (F : FOSig) : {r : Option F.Srt} →
    Term (envSig F.toSignature) [none] r → Term (envSig F.toSignature) [none] r → Prop where
  | parentPair {s : F.Srt} (e : Term (envSig F.toSignature) [none] none)
      (x : Term (envSig F.toSignature) [none] (some s)) :
      NormStep1 F (r := none)
        (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fParent (S := F.toSignature))
          (Args.cons (bs := [])
            (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
              (Args.cons (bs := []) e (Args.cons (bs := []) x .nil))) .nil)) e
  | varPair {s : F.Srt} (e : Term (envSig F.toSignature) [none] none)
      (x : Term (envSig F.toSignature) [none] (some s)) :
      NormStep1 F (r := some s)
        (Term.op (S := envSig F.toSignature) (s := some s) (EnvOp.fVar (S := F.toSignature) s)
          (Args.cons (bs := [])
            (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
              (Args.cons (bs := []) e (Args.cons (bs := []) x .nil))) .nil)) x
  | parentClosed :
      NormStep1 F (r := none)
        (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fParent (S := F.toSignature))
          (Args.cons (bs := [])
            (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fClosed (S := F.toSignature)) .nil) .nil))
        (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fClosed (S := F.toSignature)) .nil)
  | congFVar {s : F.Srt} {e e' : Term (envSig F.toSignature) [none] none} :
      NormStep1 F (r := none) e e' →
      NormStep1 F (r := some s)
        (Term.op (S := envSig F.toSignature) (s := some s) (EnvOp.fVar (S := F.toSignature) s)
          (Args.cons (bs := []) e .nil))
        (Term.op (S := envSig F.toSignature) (s := some s) (EnvOp.fVar (S := F.toSignature) s)
          (Args.cons (bs := []) e' .nil))
  | congFParent {e e' : Term (envSig F.toSignature) [none] none} :
      NormStep1 F (r := none) e e' →
      NormStep1 F (r := none)
        (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fParent (S := F.toSignature))
          (Args.cons (bs := []) e .nil))
        (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fParent (S := F.toSignature))
          (Args.cons (bs := []) e' .nil))
  | congFPairL {s : F.Srt} {e e' : Term (envSig F.toSignature) [none] none}
      (x : Term (envSig F.toSignature) [none] (some s)) :
      NormStep1 F (r := none) e e' →
      NormStep1 F (r := none)
        (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
          (Args.cons (bs := []) e (Args.cons (bs := []) x .nil)))
        (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
          (Args.cons (bs := []) e' (Args.cons (bs := []) x .nil)))
  | congFPairR {s : F.Srt} (e : Term (envSig F.toSignature) [none] none)
      {x x' : Term (envSig F.toSignature) [none] (some s)} :
      NormStep1 F (r := some s) x x' →
      NormStep1 F (r := none)
        (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
          (Args.cons (bs := []) e (Args.cons (bs := []) x .nil)))
        (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
          (Args.cons (bs := []) e (Args.cons (bs := []) x' .nil)))
  | congObj {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length)
      {u u' : EnvTerm F.toSignature (F.arity o)[idx]}
      (sibs : Args (envSig F.toSignature) (envObjArity F (removeAt (F.arity o) idx)) [none]) :
      NormStep1 F (r := some (F.arity o)[idx]) u u' →
      NormStep1 F (r := some s)
        (Term.op (S := envSig F.toSignature) (s := some s) (EnvOp.obj (S := F.toSignature) o)
          (plugEnvArgs idx u sibs))
        (Term.op (S := envSig F.toSignature) (s := some s) (EnvOp.obj (S := F.toSignature) o)
          (plugEnvArgs idx u' sibs))

/-- Multi-step small-step Church-frame projection normalization. -/
abbrev NormSteps (F : FOSig) {r : Option F.Srt} :
    Term (envSig F.toSignature) [none] r → Term (envSig F.toSignature) [none] r → Prop :=
  Relation.ReflTransGen (NormStep1 F (r := r))

theorem normSteps_congFVar {s : F.Srt} {e e' : Term (envSig F.toSignature) [none] none}
    (h : NormSteps F e e') :
    NormSteps F
      (Term.op (S := envSig F.toSignature) (s := some s) (EnvOp.fVar (S := F.toSignature) s) (Args.cons (bs := []) e .nil))
      (Term.op (S := envSig F.toSignature) (s := some s) (EnvOp.fVar (S := F.toSignature) s) (Args.cons (bs := []) e' .nil)) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.congFVar step)

theorem normSteps_congFParent {e e' : Term (envSig F.toSignature) [none] none}
    (h : NormSteps F e e') :
    NormSteps F
      (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fParent (S := F.toSignature)) (Args.cons (bs := []) e .nil))
      (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fParent (S := F.toSignature)) (Args.cons (bs := []) e' .nil)) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.congFParent step)

theorem normSteps_congFPair {s : F.Srt}
    {e e' : Term (envSig F.toSignature) [none] none}
    {x x' : Term (envSig F.toSignature) [none] (some s)}
    (he : NormSteps F e e') (hx : NormSteps F x x') :
    NormSteps F
      (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
        (Args.cons (bs := []) e (Args.cons (bs := []) x .nil)))
      (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
        (Args.cons (bs := []) e' (Args.cons (bs := []) x' .nil))) := by
  have h1 : NormSteps F
      (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
        (Args.cons (bs := []) e (Args.cons (bs := []) x .nil)))
      (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
        (Args.cons (bs := []) e' (Args.cons (bs := []) x .nil))) := by
    induction he with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (.congFPairL x step)
  have h2 : NormSteps F
      (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
        (Args.cons (bs := []) e' (Args.cons (bs := []) x .nil)))
      (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
        (Args.cons (bs := []) e' (Args.cons (bs := []) x' .nil))) := by
    induction hx with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (.congFPairR e' step)
  exact h1.trans h2

private theorem normSteps_congObj_step {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length)
    {u u' : EnvTerm F.toSignature (F.arity o)[idx]}
    (sibs : Args (envSig F.toSignature) (envObjArity F (removeAt (F.arity o) idx)) [none])
    (h : NormSteps F u u') :
    NormSteps F (.op (.obj o) (plugEnvArgs idx u sibs))
                (.op (.obj o) (plugEnvArgs idx u' sibs)) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.congObj o idx sibs step)

/-- Lifting pointwise `NormSteps` across an argument list into `NormSteps` on `.op (.obj o)`. -/
private theorem normSteps_congObj_args {s : F.Srt} (o : F.Op s) :
    ∀ {as : List F.Srt}
      (wrap : Args (envSig F.toSignature) (envObjArity F as) [none] →
        Args (envSig F.toSignature) (envObjArity F (F.arity o)) [none])
      (_ : ∀ {idx : Fin as.length} {u u' : EnvTerm F.toSignature as[idx]}
        (sibs : Args (envSig F.toSignature) (envObjArity F (removeAt as idx)) [none]),
        NormStep1 F u u' →
        NormStep1 F (.op (.obj o) (wrap (plugEnvArgs idx u sibs)))
                    (.op (.obj o) (wrap (plugEnvArgs idx u' sibs))))
      {xs ys : Args (envSig F.toSignature) (envObjArity F as) [none]},
      (∀ (idx : Fin as.length), NormSteps F (splitEnvArgs idx xs).1 (splitEnvArgs idx ys).1) →
      NormSteps F (.op (.obj o) (wrap xs)) (.op (.obj o) (wrap ys))
  | [], _, _, .nil, .nil, _ => .refl
  | r :: rest, wrap, hLift, .cons xh xt, .cons yh yt, hAll => by
      have hHead : NormSteps F xh yh := hAll ⟨0, Nat.zero_lt_succ _⟩
      have h1 : NormSteps F (.op (.obj o) (wrap (.cons xh xt)))
          (.op (.obj o) (wrap (.cons yh xt))) := by
        clear hAll
        induction hHead with
        | refl => exact .refl
        | tail _ step ih =>
            exact ih.tail (hLift (idx := ⟨0, Nat.zero_lt_succ _⟩) xt step)
      have h2 : NormSteps F (.op (.obj o) (wrap (.cons yh xt)))
          (.op (.obj o) (wrap (.cons yh yt))) :=
        normSteps_congObj_args o (fun tl => wrap (.cons yh tl))
          (fun {idx u u'} sibs step =>
            hLift (idx := idx.succ) (.cons yh sibs) step)
          (fun idx => hAll idx.succ)
      exact h1.trans h2

/-- **Small-Step Completeness for `frameBetaNorm` (`normSteps_frameBetaNorm`)**:
Every fixed-context `[none]` Church-frame term `u` reduces step-by-step under `NormStep1`
to `frameBetaNorm u`. -/
theorem normSteps_frameBetaNorm [DecidableEq F.Srt] :
    ∀ {r : Option F.Srt} (u : Term (envSig F.toSignature) [none] r),
      NormSteps F u (frameBetaNorm u)
  | _, .var _ => .refl
  | _, .op (.obj o) args => by
      simp only [frameBetaNorm, frameBetaNormOp]
      refine normSteps_congObj_args o id (fun sibs step => .congObj o _ sibs step) ?_
      intro idx
      have hSplit : ∀ {as : List F.Srt} (a : Args (envSig F.toSignature) (envObjArity F as) [none])
          (j : Fin as.length),
          argsNodes a < termNodes (Term.op (S := envSig F.toSignature) (.obj o) args) →
          NormSteps F (splitEnvArgs j a).1 (splitEnvArgs j (frameBetaNormArgs a)).1 := by
        intro as a
        induction as with
        | nil => intro j _; exact j.elim0
        | cons r' rest ih =>
            match a with
            | .cons hd tl =>
                intro j ha
                cases j using Fin.cases with
                | zero =>
                    have _ : termNodes hd < termNodes (Term.op (S := envSig F.toSignature) (.obj o) args) := by
                      simp only [argsNodes] at ha; omega
                    exact normSteps_frameBetaNorm hd
                | succ j' =>
                    have htl : argsNodes tl < termNodes (Term.op (S := envSig F.toSignature) (.obj o) args) := by
                      simp only [argsNodes] at ha; omega
                    exact ih tl j' htl
      exact hSplit args idx (by simp only [termNodes]; exact Nat.lt_succ_self _)
  | _, .op .fClosed .nil => .refl
  | _, .op (.fPair s) (.cons e (.cons x .nil)) => by
      simp only [frameBetaNorm, frameBetaNormArgs, frameBetaNormOp]
      exact normSteps_congFPair (normSteps_frameBetaNorm e) (normSteps_frameBetaNorm x)
  | _, .op .fParent (.cons e .nil) => by
      simp only [frameBetaNorm, frameBetaNormArgs, frameBetaNormOp]
      have hSub := normSteps_congFParent (normSteps_frameBetaNorm e)
      cases he : frameBetaNorm e with
      | var _ => simpa [stepFrameParent, he] using hSub
      | op o' args' =>
          cases o' with
          | fClosed =>
              cases args'
              rw [he] at hSub
              simpa [stepFrameParent, stepFrameParentOp] using hSub.tail .parentClosed
          | fPair s' =>
              match args' with
              | .cons e₀ (.cons x₀ .nil) =>
                  rw [he] at hSub
                  simpa [stepFrameParent, stepFrameParentOp] using
                    hSub.tail (.parentPair e₀ x₀)
          | fParent =>
              match args' with
              | .cons e₀ .nil =>
                  simpa [stepFrameParent, stepFrameParentOp, he] using hSub
  | _, .op (.fVar s) (.cons e .nil) => by
      simp only [frameBetaNorm, frameBetaNormArgs, frameBetaNormOp]
      have hSub := normSteps_congFVar (s := s) (normSteps_frameBetaNorm e)
      cases he : frameBetaNorm e with
      | var _ => simpa [stepFrameVar, he] using hSub
      | op o' args' =>
          cases o' with
          | fClosed =>
              cases args'
              simpa [stepFrameVar, stepFrameVarOp, he] using hSub
          | fParent =>
              match args' with
              | .cons e₀ .nil =>
                  simpa [stepFrameVar, stepFrameVarOp, he] using hSub
          | fPair s' =>
              match args' with
              | .cons e₀ (.cons x₀ .nil) =>
                  simp only [stepFrameVar, stepFrameVarOp]
                  by_cases hs : s' = s
                  · subst hs
                    rw [he] at hSub
                    simpa using hSub.tail (.varPair e₀ x₀)
                  · simpa [hs, he] using hSub
termination_by _ u => termNodes u
decreasing_by all_goals (first | assumption | (simp only [termNodes, argsNodes]; omega))

/-- Unified judgment form for `SSDerives` (combining 1-step `eqStep`/`rwStep` and `SSGoal`). -/
inductive SSJudgForm (F : FOSig) (Judg : Type) : Type where
  | eqStep (s : F.Srt) (t₁ t₂ : EnvTerm F.toSignature s)
  | rwStep (s : F.Srt) (t₁ t₂ : EnvTerm F.toSignature s)
  | goal (g : SSGoal F Judg)

/-- Inductive source semantics of `SmallStepTheory` at fixed context `[none]` relative to a
finite background fact multiset `BG`. -/
inductive SSDerives (T : SmallStepTheory F Judg) (BG : SSBg F Judg) :
    SSHyps F Judg → SSJudgForm F Judg → Prop where
  | eqRefl {H : SSHyps F Judg} {s : F.Srt} (t : EnvTerm F.toSignature s) :
      SSDerives T BG H (.goal (.eq s t t))
  | eqTrans {H : SSHyps F Judg} {s : F.Srt} {t₁ t₂ t₃ : EnvTerm F.toSignature s} :
      SSDerives T BG H (.eqStep s t₁ t₂) →
      SSDerives T BG H (.goal (.eq s t₂ t₃)) →
      SSDerives T BG H (.goal (.eq s t₁ t₃))
  | stepMod {H : SSHyps F Judg} {s : F.Srt} {t₁ u₁ u₂ t₂ : EnvTerm F.toSignature s} :
      SSDerives T BG H (.goal (.eq s t₁ u₁)) →
      SSDerives T BG H (.rwStep s u₁ u₂) →
      SSDerives T BG H (.goal (.eq s u₂ t₂)) →
      SSDerives T BG H (.goal (.step s t₁ t₂))
  | reachRefl {H : SSHyps F Judg} {s : F.Srt} (t : EnvTerm F.toSignature s) :
      SSDerives T BG H (.goal (.reach s t t))
  | reachStep {H : SSHyps F Judg} {s : F.Srt} {t₁ t₂ t₃ : EnvTerm F.toSignature s} :
      SSDerives T BG H (.goal (.step s t₁ t₂)) →
      SSDerives T BG H (.goal (.reach s t₂ t₃)) →
      SSDerives T BG H (.goal (.reach s t₁ t₃))
  | normRefl {H : SSHyps F Judg} {r : Option F.Srt}
      (t : Term (envSig F.toSignature) [none] r) :
      SSDerives T BG H (.goal (.norm r t t))
  | normStep {H : SSHyps F Judg} {r : Option F.Srt}
      {t₁ t₂ t₃ : Term (envSig F.toSignature) [none] r} :
      NormStep1 F t₁ t₂ →
      SSDerives T BG H (.goal (.norm r t₂ t₃)) →
      SSDerives T BG H (.goal (.norm r t₁ t₃))
  | congEq {H : SSHyps F Judg} {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length)
      {u u' : EnvTerm F.toSignature (F.arity o)[idx]}
      (sibs : Args (envSig F.toSignature) (envObjArity F (removeAt (F.arity o) idx)) [none]) :
      SSDerives T BG H (.eqStep (F.arity o)[idx] u u') →
      SSDerives T BG H
        (.eqStep s (.op (.obj o) (plugEnvArgs idx u sibs))
                   (.op (.obj o) (plugEnvArgs idx u' sibs)))
  | congRw {H : SSHyps F Judg} {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length)
      {u u' : EnvTerm F.toSignature (F.arity o)[idx]}
      (sibs : Args (envSig F.toSignature) (envObjArity F (removeAt (F.arity o) idx)) [none]) :
      SSDerives T BG H (.rwStep (F.arity o)[idx] u u') →
      SSDerives T BG H
        (.rwStep s (.op (.obj o) (plugEnvArgs idx u sibs))
                   (.op (.obj o) (plugEnvArgs idx u' sibs)))
  | eqFwd {H : SSHyps F Judg} {e : SSEquation F Judg} (he : e ∈ T.equations)
      (env : EnvValAssign F e.metas) :
      (∀ p ∈ e.premises, SSDerives T BG H (.goal (evalPremise env p))) →
      SSDerives T BG H (.eqStep e.sort (evalPat env e.lhs) (evalPat env e.rhs))
  | eqRev {H : SSHyps F Judg} {e : SSEquation F Judg} (he : e ∈ T.equations)
      (env : EnvValAssign F e.metas) :
      (∀ p ∈ e.premises, SSDerives T BG H (.goal (evalPremise env p))) →
      SSDerives T BG H (.eqStep e.sort (evalPat env e.rhs) (evalPat env e.lhs))
  | rwRule {H : SSHyps F Judg} {r : SSRewriteRule F Judg} (hr : r ∈ T.rewrites)
      (env : EnvValAssign F r.metas) :
      (∀ p ∈ r.premises, SSDerives T BG H (.goal (evalPremise env p))) →
      SSDerives T BG H (.rwStep r.sort (evalPat env r.lhs) (evalPat env r.rhs))
  | infRule {H : SSHyps F Judg} {inf : SSInferenceRule F Judg} (hinf : inf ∈ T.inferences)
      (env : EnvValAssign F inf.metas) :
      (∀ p ∈ inf.premises, SSDerives T BG H (.goal (evalPremise env p))) →
      SSDerives T BG H (.goal (.judg inf.head inf.sort (evalPat env inf.lhs)))
  | hyp {H : SSHyps F Judg} {j : Judg} {s : F.Srt} {t : EnvTerm F.toSignature s} :
      (⟨j, s, t⟩ : Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s) ∈ H →
      SSDerives T BG H (.goal (.judg j s t))
  | absent {H : SSHyps F Judg} {j : Judg} {s : F.Srt} {t : EnvTerm F.toSignature s} :
      (⟨j, s, t⟩ : Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s) ∉ BG →
      SSDerives T BG H (.goal (.absent j s t))
  | withHyp {H : SSHyps F Judg} {jh : Judg} {sh : F.Srt} {hyp : EnvTerm F.toSignature sh}
      {body : SSGoal F Judg} :
      SSDerives T BG (⟨jh, sh, hyp⟩ :: H) (.goal body) →
      SSDerives T BG H (.goal (.withHyp jh sh hyp body))

theorem ssDerives_norm_of_normSteps {T : SmallStepTheory F Judg} {BG : SSBg F Judg}
    {H : SSHyps F Judg} {r : Option F.Srt}
    {t₁ t₂ : Term (envSig F.toSignature) [none] r}
    (h : NormSteps F t₁ t₂) :
    SSDerives T BG H (.goal (.norm r t₁ t₂)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .normRefl _
  | head step _ ih => exact .normStep step ih

theorem normSteps_of_ssDerives_norm {T : SmallStepTheory F Judg} {BG : SSBg F Judg}
    {H : SSHyps F Judg} {r : Option F.Srt}
    {t₁ t₂ : Term (envSig F.toSignature) [none] r}
    (h : SSDerives T BG H (.goal (.norm r t₁ t₂))) :
    NormSteps F t₁ t₂ := by
  generalize hF : SSJudgForm.goal (SSGoal.norm r t₁ t₂) = jf at h
  induction h generalizing t₁ t₂ with
  | normRefl _ => cases hF; exact .refl
  | normStep step _ ih =>
      cases hF
      exact .head step (ih rfl)
  | _ => cases hF

end SourceTheory

/-! ### Part 2B: Target Small-Step Signature `SmallStepSig`, Cast-Free Encoding, and Rule Builders -/

/-- Sorts of the fixed-context small-step focus-stack signature. -/
inductive SmallSrt (Srt : Type) : Type where
  | atom : SmallSrt Srt
  | val (r : Option Srt) : SmallSrt Srt
  | mode : SmallSrt Srt
  | judg : SmallSrt Srt
  | hyps : SmallSrt Srt
  | goal : SmallSrt Srt
  | cont : SmallSrt Srt
  deriving DecidableEq

/-- Operators of `SmallStepSig F Judg`. Every operator takes zero object binders; the
entire machine executes at the single fixed frame context `[.val none]`. -/
inductive SmallOp (F : FOSig) (Judg : Type) : SmallSrt F.Srt → Type where
  -- Values (exact copy of `envSig F.toSignature` at `[none]`)
  | obj {s : F.Srt} (o : F.Op s) : SmallOp F Judg (.val (some s))
  | fVar (s : F.Srt) : SmallOp F Judg (.val (some s))
  | fClosed : SmallOp F Judg (.val none)
  | fPair (s : F.Srt) : SmallOp F Judg (.val none)
  | fParent : SmallOp F Judg (.val none)
  -- Focus-stack modes
  | mEq : SmallOp F Judg .mode
  | mRw : SmallOp F Judg .mode
  | mNorm : SmallOp F Judg .mode
  -- Judgment tags
  | jTag (j : Judg) : SmallOp F Judg .judg
  -- Scoped hypothesis lists
  | hNil : SmallOp F Judg .hyps
  | hCons (s : F.Srt) : SmallOp F Judg .hyps
  -- Goals
  | gEq (s : F.Srt) : SmallOp F Judg .goal
  | gStep (s : F.Srt) : SmallOp F Judg .goal
  | gReach (s : F.Srt) : SmallOp F Judg .goal
  | gNorm (r : Option F.Srt) : SmallOp F Judg .goal
  | gJudg (s : F.Srt) : SmallOp F Judg .goal
  | gAbsent (s : F.Srt) : SmallOp F Judg .goal
  | gWithHyp (s : F.Srt) : SmallOp F Judg .goal
  -- Zipper frames & CPS continuations
  | kHalt : SmallOp F Judg .cont
  | kThen : SmallOp F Judg .cont
  | kPopHyp : SmallOp F Judg .cont
  | kEmitRet (s : F.Srt) : SmallOp F Judg .cont
  | kCheckVal (r : Option F.Srt) : SmallOp F Judg .cont
  | kExLoop (s : F.Srt) : SmallOp F Judg .cont
  | kStepRw (s : F.Srt) : SmallOp F Judg .cont
  | kStepPost (s : F.Srt) : SmallOp F Judg .cont
  | kReachLoop (s : F.Srt) : SmallOp F Judg .cont
  | kNormLoop (r : Option F.Srt) : SmallOp F Judg .cont
  | kOp {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length) : SmallOp F Judg .cont
  | kFVar (s : F.Srt) : SmallOp F Judg .cont
  | kFParent : SmallOp F Judg .cont
  | kFPairL (s : F.Srt) : SmallOp F Judg .cont
  | kFPairR (s : F.Srt) : SmallOp F Judg .cont
  -- Multiset atoms (background facts + single-token active machine states)
  | aBgFact (s : F.Srt) : SmallOp F Judg .atom
  | aDone : SmallOp F Judg .atom
  | aVal (r : Option F.Srt) : SmallOp F Judg .atom
  | aRet (r : Option F.Srt) : SmallOp F Judg .atom
  | aFocus (r : Option F.Srt) : SmallOp F Judg .atom
  | aExchange (s : F.Srt) : SmallOp F Judg .atom
  | aStep (s : F.Srt) : SmallOp F Judg .atom
  | aReach (s : F.Srt) : SmallOp F Judg .atom
  | aNorm (r : Option F.Srt) : SmallOp F Judg .atom
  | aEval : SmallOp F Judg .atom
  | aJudg (s : F.Srt) : SmallOp F Judg .atom
  | aHypLookup (s : F.Srt) : SmallOp F Judg .atom

/-- Transparent arity helper for `SmallStepSig`. -/
abbrev smallObjArity (F : FOSig) (as : List F.Srt) :
    List (List (SmallSrt F.Srt) × SmallSrt F.Srt) :=
  as.map fun s => ([], SmallSrt.val (some s))

/-- Arity map of `SmallStepSig F Judg`. -/
abbrev smallArity {F : FOSig} {Judg : Type} :
    {s : SmallSrt F.Srt} → SmallOp F Judg s →
      List (List (SmallSrt F.Srt) × SmallSrt F.Srt)
  | _, .obj o => smallObjArity F (F.arity o)
  | _, .fVar _ => [([], .val none)]
  | _, .fClosed => []
  | _, .fPair s => [([], .val none), ([], .val (some s))]
  | _, .fParent => [([], .val none)]
  | _, .mEq => []
  | _, .mRw => []
  | _, .mNorm => []
  | _, .jTag _ => []
  | _, .hNil => []
  | _, .hCons s => [([], .judg), ([], .val (some s)), ([], .hyps)]
  | _, .gEq s => [([], .val (some s)), ([], .val (some s))]
  | _, .gStep s => [([], .val (some s)), ([], .val (some s))]
  | _, .gReach s => [([], .val (some s)), ([], .val (some s))]
  | _, .gNorm r => [([], .val r), ([], .val r)]
  | _, .gJudg s => [([], .judg), ([], .val (some s))]
  | _, .gAbsent s => [([], .judg), ([], .val (some s))]
  | _, .gWithHyp s => [([], .judg), ([], .val (some s)), ([], .goal)]
  | _, .kHalt => []
  | _, .kThen => [([], .goal), ([], .cont)]
  | _, .kPopHyp => [([], .hyps), ([], .cont)]
  | _, .kEmitRet s => [([], .mode), ([], .val (some s)), ([], .cont)]
  | _, .kCheckVal r => [([], .val r), ([], .cont)]
  | _, .kExLoop _ => [([], .cont)]
  | _, .kStepRw _ => [([], .cont)]
  | _, .kStepPost _ => [([], .cont)]
  | _, .kReachLoop _ => [([], .cont)]
  | _, .kNormLoop _ => [([], .cont)]
  | _, .kOp o idx => ([], .cont) :: smallObjArity F (removeAt (F.arity o) idx)
  | _, .kFVar _ => [([], .cont)]
  | _, .kFParent => [([], .cont)]
  | _, .kFPairL s => [([], .val (some s)), ([], .cont)]
  | _, .kFPairR _ => [([], .val none), ([], .cont)]
  | _, .aBgFact s => [([], .judg), ([], .val (some s))]
  | _, .aDone => [([], .cont), ([], .hyps)]
  | _, .aVal r => [([], .val r), ([], .cont), ([], .hyps)]
  | _, .aRet r => [([], .mode), ([], .val r), ([], .cont), ([], .hyps)]
  | _, .aFocus r => [([], .mode), ([], .val r), ([], .cont), ([], .hyps)]
  | _, .aExchange s => [([], .val (some s)), ([], .cont), ([], .hyps)]
  | _, .aStep s => [([], .val (some s)), ([], .cont), ([], .hyps)]
  | _, .aReach s => [([], .val (some s)), ([], .cont), ([], .hyps)]
  | _, .aNorm r => [([], .val r), ([], .cont), ([], .hyps)]
  | _, .aEval => [([], .goal), ([], .cont), ([], .hyps)]
  | _, .aJudg s => [([], .judg), ([], .val (some s)), ([], .cont), ([], .hyps)]
  | _, .aHypLookup s => [([], .judg), ([], .val (some s)), ([], .hyps), ([], .cont), ([], .hyps)]

/-- The small-step focus-stack binding signature over `F` and `Judg`. -/
abbrev SmallStepSig (F : FOSig) (Judg : Type) : Signature where
  Srt := SmallSrt F.Srt
  Op := SmallOp F Judg
  arity := smallArity

/-- The single fixed closed-plus-frame context `[.val none]` (identical to `[none]`). -/
abbrev Γ0 {F : FOSig} : List (SmallSrt F.Srt) := [SmallSrt.val none]

section Encoding

variable {F : FOSig} {Judg : Type}

/-- Cast-free split of `SmallStepSig` object argument lists (in any frame extension). -/
def splitSmallArgs {G : Frame (SmallStepSig F Judg)} :
    ∀ {as : List F.Srt} (idx : Fin as.length),
      Args (signature (SmallStepSig F Judg) G.arity) (smallObjArity F as) Γ0 →
      Term (signature (SmallStepSig F Judg) G.arity) Γ0 (.val (some as[idx])) ×
        Args (signature (SmallStepSig F Judg) G.arity) (smallObjArity F (removeAt as idx)) Γ0
  | _ :: _, ⟨0, _⟩, .cons hd tl => (hd, tl)
  | _ :: _, ⟨k + 1, hk⟩, .cons hd tl =>
      let p := splitSmallArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl
      (p.1, .cons hd p.2)

/-- Cast-free plug of `SmallStepSig` object argument lists (in any frame extension). -/
def plugSmallArgs {G : Frame (SmallStepSig F Judg)} :
    ∀ {as : List F.Srt} (idx : Fin as.length),
      Term (signature (SmallStepSig F Judg) G.arity) Γ0 (.val (some as[idx])) →
      Args (signature (SmallStepSig F Judg) G.arity) (smallObjArity F (removeAt as idx)) Γ0 →
      Args (signature (SmallStepSig F Judg) G.arity) (smallObjArity F as) Γ0
  | _ :: _, ⟨0, _⟩, x, tl => .cons x tl
  | _ :: _, ⟨k + 1, hk⟩, x, .cons hd rest =>
      .cons hd (plugSmallArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x rest)

/-- Cast-free ground split of `SmallStepSig` object argument lists. -/
def splitGroundArgs :
    ∀ {as : List F.Srt} (idx : Fin as.length),
      Args (SmallStepSig F Judg) (smallObjArity F as) Γ0 →
      Term (SmallStepSig F Judg) Γ0 (.val (some as[idx])) ×
        Args (SmallStepSig F Judg) (smallObjArity F (removeAt as idx)) Γ0
  | _ :: _, ⟨0, _⟩, .cons hd tl => (hd, tl)
  | _ :: _, ⟨k + 1, hk⟩, .cons hd tl =>
      let p := splitGroundArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl
      (p.1, .cons hd p.2)

/-- Cast-free ground plug of `SmallStepSig` object argument lists. -/
def plugGroundArgs :
    ∀ {as : List F.Srt} (idx : Fin as.length),
      Term (SmallStepSig F Judg) Γ0 (.val (some as[idx])) →
      Args (SmallStepSig F Judg) (smallObjArity F (removeAt as idx)) Γ0 →
      Args (SmallStepSig F Judg) (smallObjArity F as) Γ0
  | _ :: _, ⟨0, _⟩, x, tl => .cons x tl
  | _ :: _, ⟨k + 1, hk⟩, x, .cons hd rest =>
      .cons hd (plugGroundArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x rest)

theorem plugGroundArgs_splitGroundArgs :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (args : Args (SmallStepSig F Judg) (smallObjArity F as) Γ0),
      plugGroundArgs idx (splitGroundArgs idx args).1 (splitGroundArgs idx args).2 = args
  | _ :: _, ⟨0, _⟩, .cons _ _ => rfl
  | _ :: _, ⟨k + 1, hk⟩, .cons hd tl =>
      congrArg (Args.cons hd) (plugGroundArgs_splitGroundArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl)

mutual
/-- Embed any fixed-context `[none]` term of `envSig F.toSignature` into `SmallStepSig`. -/
def embedVal : {r : Option F.Srt} →
    Term (envSig F.toSignature) [none] r → Term (SmallStepSig F Judg) Γ0 (.val r)
  | none, .var .zero => .var .zero
  | none, .var (.succ w) => nomatch w
  | some _, .var (.succ w) => nomatch w
  | _, .op (.obj o) args => .op (.obj o) (embedArgs args)
  | _, .op (.fVar s) (.cons e .nil) => .op (.fVar s) (.cons (embedVal e) .nil)
  | _, .op .fClosed .nil => .op .fClosed .nil
  | _, .op (.fPair s) (.cons e (.cons x .nil)) =>
      .op (.fPair s) (.cons (embedVal e) (.cons (embedVal x) .nil))
  | _, .op .fParent (.cons e .nil) => .op .fParent (.cons (embedVal e) .nil)
termination_by _ u => termNodes u
decreasing_by all_goals (simp only [termNodes, argsNodes]; first | exact Nat.lt_succ_self _ | omega)

/-- Embed argument lists of `envSig F.toSignature` into `SmallStepSig`. -/
def embedArgs : {as : List F.Srt} →
    Args (envSig F.toSignature) (envObjArity F as) [none] →
    Args (SmallStepSig F Judg) (smallObjArity F as) Γ0
  | [], .nil => .nil
  | _ :: _, .cons hd tl => .cons (embedVal hd) (embedArgs tl)
termination_by _ a => argsNodes a
decreasing_by all_goals (simp only [argsNodes]; omega)
end

theorem embedVal_var : embedVal (F := F) (Judg := Judg) (.var .zero) = .var .zero := by
  unfold embedVal; rfl

theorem embedVal_obj {s : F.Srt} (o : F.Op s)
    (args : Args (envSig F.toSignature) (envObjArity F (F.arity o)) [none]) :
    embedVal (Judg := Judg) (Term.op (S := envSig F.toSignature) (.obj o) args) =
      .op (.obj o) (embedArgs args) := by
  conv_lhs => unfold embedVal
  rfl

theorem embedVal_fVar (s : F.Srt) (e : Term (envSig F.toSignature) [none] none) :
    embedVal (Judg := Judg) (Term.op (S := envSig F.toSignature) (s := some s)
        (EnvOp.fVar (S := F.toSignature) s) (Args.cons (bs := []) e .nil)) =
      .op (.fVar s) (.cons (embedVal e) .nil) := by
  conv_lhs => unfold embedVal
  rfl

theorem embedVal_fParent (e : Term (envSig F.toSignature) [none] none) :
    embedVal (Judg := Judg) (Term.op (S := envSig F.toSignature) (s := none)
        (EnvOp.fParent (S := F.toSignature)) (Args.cons (bs := []) e .nil)) =
      .op .fParent (.cons (embedVal e) .nil) := by
  conv_lhs => unfold embedVal
  rfl

theorem embedVal_fPair (s : F.Srt) (e : Term (envSig F.toSignature) [none] none)
    (x : Term (envSig F.toSignature) [none] (some s)) :
    embedVal (Judg := Judg) (Term.op (S := envSig F.toSignature) (s := none)
        (EnvOp.fPair (S := F.toSignature) s) (Args.cons (bs := []) e (Args.cons (bs := []) x .nil))) =
      .op (.fPair s) (.cons (embedVal e) (.cons (embedVal x) .nil)) := by
  conv_lhs => unfold embedVal
  rfl

theorem embedArgs_cons {s : F.Srt} {as : List F.Srt}
    (hd : Term (envSig F.toSignature) [none] (some s))
    (tl : Args (envSig F.toSignature) (envObjArity F as) [none]) :
    embedArgs (Judg := Judg) (as := s :: as) (Args.cons (bs := []) hd tl) =
      Args.cons (bs := []) (embedVal hd) (embedArgs tl) := by
  conv_lhs => unfold embedArgs
  rfl

mutual
/-- Unembed any `.val r` term of `SmallStepSig` at `Γ0` back into `envSig F.toSignature`. -/
def unembedVal : {r : Option F.Srt} →
    Term (SmallStepSig F Judg) Γ0 (.val r) → Term (envSig F.toSignature) [none] r
  | none, .var .zero => .var .zero
  | none, .var (.succ w) => nomatch w
  | some _, .var (.succ w) => nomatch w
  | _, .op (.obj o) args =>
      Term.op (S := envSig F.toSignature) (EnvOp.obj (S := F.toSignature) o) (unembedArgs args)
  | _, .op (.fVar s) (.cons e .nil) =>
      Term.op (S := envSig F.toSignature) (s := some s) (EnvOp.fVar (S := F.toSignature) s)
        (Args.cons (bs := []) (unembedVal e) .nil)
  | _, .op .fClosed .nil =>
      Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fClosed (S := F.toSignature)) .nil
  | _, .op (.fPair s) (.cons e (.cons x .nil)) =>
      Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
        (Args.cons (bs := []) (unembedVal e) (Args.cons (bs := []) (unembedVal x) .nil))
  | _, .op .fParent (.cons e .nil) =>
      Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fParent (S := F.toSignature))
        (Args.cons (bs := []) (unembedVal e) .nil)
termination_by _ u => termNodes u
decreasing_by all_goals (simp only [termNodes, argsNodes]; first | exact Nat.lt_succ_self _ | omega)

/-- Unembed `SmallStepSig` object argument lists back into `envSig F.toSignature`. -/
def unembedArgs : {as : List F.Srt} →
    Args (SmallStepSig F Judg) (smallObjArity F as) Γ0 →
    Args (envSig F.toSignature) (envObjArity F as) [none]
  | [], .nil => .nil
  | _ :: _, .cons hd tl => .cons (unembedVal hd) (unembedArgs tl)
termination_by _ a => argsNodes a
decreasing_by all_goals (simp only [argsNodes]; omega)
end

theorem unembedVal_var : unembedVal (F := F) (Judg := Judg) (.var .zero) = .var .zero := by
  unfold unembedVal; rfl

theorem unembedArgs_cons {s : F.Srt} {as : List F.Srt}
    (hd : Term (SmallStepSig F Judg) Γ0 (.val (some s)))
    (tl : Args (SmallStepSig F Judg) (smallObjArity F as) Γ0) :
    unembedArgs (as := s :: as) (Args.cons (bs := []) hd tl) =
      Args.cons (bs := []) (unembedVal hd) (unembedArgs tl) := by
  conv_lhs => unfold unembedArgs
  rfl

mutual
theorem unembedVal_embedVal : ∀ {r : Option F.Srt} (u : Term (envSig F.toSignature) [none] r),
    unembedVal (Judg := Judg) (embedVal (Judg := Judg) u) = u
  | none, .var .zero => by rw [embedVal_var, unembedVal_var]
  | none, .var (.succ w) => nomatch w
  | some _, .var (.succ w) => nomatch w
  | _, .op (.obj o) args => by
      simp only [embedVal, unembedVal, unembedArgs_embedArgs args]
  | _, .op (.fVar s) (.cons e .nil) => by
      simp only [embedVal, unembedVal, unembedVal_embedVal e]
  | _, .op .fClosed .nil => by simp [embedVal, unembedVal]
  | _, .op (.fPair s) (.cons e (.cons x .nil)) => by
      simp only [embedVal, unembedVal, unembedVal_embedVal e, unembedVal_embedVal x]
  | _, .op .fParent (.cons e .nil) => by
      simp only [embedVal, unembedVal, unembedVal_embedVal e]
termination_by _ u => termNodes u
decreasing_by all_goals (simp only [termNodes, argsNodes]; first | exact Nat.lt_succ_self _ | omega)

theorem unembedArgs_embedArgs : ∀ {as : List F.Srt}
    (args : Args (envSig F.toSignature) (envObjArity F as) [none]),
    unembedArgs (Judg := Judg) (embedArgs (Judg := Judg) args) = args
  | [], .nil => by simp [embedArgs, unembedArgs]
  | _ :: _, .cons hd tl => by
      simp only [embedArgs, unembedArgs, unembedVal_embedVal hd, unembedArgs_embedArgs tl]
termination_by _ a => argsNodes a
decreasing_by all_goals (simp only [argsNodes]; omega)
end

mutual
theorem embedVal_unembedVal : ∀ {r : Option F.Srt} (v : Term (SmallStepSig F Judg) Γ0 (.val r)),
    embedVal (unembedVal v) = v
  | none, .var .zero => by rw [unembedVal_var, embedVal_var]
  | none, .var (.succ w) => nomatch w
  | some _, .var (.succ w) => nomatch w
  | _, .op (.obj o) args => by
      simp only [unembedVal, embedVal, embedArgs_unembedArgs args]
  | _, .op (.fVar s) (.cons e .nil) => by
      simp only [unembedVal, embedVal, embedVal_unembedVal e]
  | _, .op .fClosed .nil => by simp [embedVal, unembedVal]
  | _, .op (.fPair s) (.cons e (.cons x .nil)) => by
      simp only [unembedVal, embedVal, embedVal_unembedVal e, embedVal_unembedVal x]
  | _, .op .fParent (.cons e .nil) => by
      simp only [unembedVal, embedVal, embedVal_unembedVal e]
termination_by _ v => termNodes v
decreasing_by all_goals (simp only [termNodes, argsNodes]; first | exact Nat.lt_succ_self _ | omega)

theorem embedArgs_unembedArgs : ∀ {as : List F.Srt}
    (args : Args (SmallStepSig F Judg) (smallObjArity F as) Γ0),
    embedArgs (unembedArgs args) = args
  | [], .nil => by simp [embedArgs, unembedArgs]
  | _ :: _, .cons hd tl => by
      simp only [unembedArgs, embedArgs, embedVal_unembedVal hd, embedArgs_unembedArgs tl]
termination_by _ a => argsNodes a
decreasing_by all_goals (simp only [argsNodes]; omega)
end

theorem embedVal_injective {r : Option F.Srt} :
    Function.Injective (embedVal (F := F) (Judg := Judg) (r := r)) := by
  intro a b h
  have := congrArg (unembedVal (F := F) (Judg := Judg)) h
  rwa [unembedVal_embedVal, unembedVal_embedVal] at this

theorem unembedArgs_plugGroundArgs :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (x : Term (SmallStepSig F Judg) Γ0 (.val (some as[idx])))
      (sibs : Args (SmallStepSig F Judg) (smallObjArity F (removeAt as idx)) Γ0),
      unembedArgs (plugGroundArgs idx x sibs) =
        plugEnvArgs idx (unembedVal x) (unembedArgs sibs)
  | _ :: _, ⟨0, _⟩, _, _ => by
      dsimp only [plugGroundArgs, plugEnvArgs, removeAt]
      exact unembedArgs_cons _ _
  | a :: as, ⟨k + 1, hk⟩, x, .cons hd rest => by
      change unembedArgs (as := a :: as)
          (Args.cons (bs := []) hd (plugGroundArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x rest)) =
        plugEnvArgs ⟨k + 1, hk⟩ (unembedVal x)
          (unembedArgs (as := a :: removeAt as ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
            (Args.cons (bs := []) hd rest))
      rw [unembedArgs_cons, unembedArgs_cons,
        unembedArgs_plugGroundArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x rest]
      rfl

theorem embedArgs_plugEnvArgs :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (x : EnvTerm F.toSignature as[idx])
      (sibs : Args (envSig F.toSignature) (envObjArity F (removeAt as idx)) [none]),
      embedArgs (Judg := Judg) (plugEnvArgs idx x sibs) =
        plugGroundArgs idx (embedVal x) (embedArgs sibs)
  | _ :: _, ⟨0, _⟩, _, _ => by
      dsimp only [plugEnvArgs, plugGroundArgs, removeAt]
      exact embedArgs_cons _ _
  | a :: as, ⟨k + 1, hk⟩, x, .cons hd rest => by
      change embedArgs (Judg := Judg) (as := a :: as)
          (Args.cons (bs := []) hd (plugEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x rest)) =
        plugGroundArgs ⟨k + 1, hk⟩ (embedVal x)
          (embedArgs (Judg := Judg) (as := a :: removeAt as ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
            (Args.cons (bs := []) hd rest))
      rw [embedArgs_cons, embedArgs_cons,
        embedArgs_plugEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x rest]
      rfl

theorem splitGroundArgs_embedArgs :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (args : Args (envSig F.toSignature) (envObjArity F as) [none]),
      splitGroundArgs idx (embedArgs (Judg := Judg) args) =
        (embedVal (splitEnvArgs idx args).1, embedArgs (splitEnvArgs idx args).2)
  | _ :: _, ⟨0, _⟩, .cons _ _ => by
      rw [embedArgs_cons]; rfl
  | a :: as, ⟨k + 1, hk⟩, .cons hd tl => by
      rw [embedArgs_cons]
      change (let p := splitGroundArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (embedArgs tl)
              (p.1, Args.cons (bs := []) (embedVal hd) p.2)) =
             (embedVal (splitEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl).1,
              embedArgs (Judg := Judg) (as := a :: removeAt as ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
                (Args.cons (bs := []) hd (splitEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl).2))
      rw [splitGroundArgs_embedArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl, embedArgs_cons]

/-- Encode a judgment tag as a ground term of sort `.judg`. -/
def encodeJudg (j : Judg) : Term (SmallStepSig F Judg) Γ0 .judg :=
  .op (.jTag j) .nil

/-- Total decoder for `.judg` terms at fixed context `Γ0 = [.val none]`. -/
def decodeJudg : Term (SmallStepSig F Judg) Γ0 .judg → Judg
  | .var (.succ w) => nomatch w
  | .op (.jTag j) .nil => j

theorem decodeJudg_encodeJudg (j : Judg) : decodeJudg (F := F) (encodeJudg j) = j := rfl

theorem encodeJudg_decodeJudg : ∀ t : Term (SmallStepSig F Judg) Γ0 .judg,
    encodeJudg (decodeJudg t) = t
  | .var (.succ w) => nomatch w
  | .op (.jTag _) args => by cases args; rfl

/-- Encode a hypothesis list into `.hyps`. -/
def encodeHyps : SSHyps F Judg → Term (SmallStepSig F Judg) Γ0 .hyps
  | [] => .op .hNil .nil
  | ⟨j, s, t⟩ :: rest =>
      .op (.hCons s) (.cons (encodeJudg j) (.cons (embedVal t) (.cons (encodeHyps rest) .nil)))

/-- Total decoder for `.hyps` terms at `Γ0`. -/
def decodeHyps : Term (SmallStepSig F Judg) Γ0 .hyps → SSHyps F Judg
  | .var (.succ w) => nomatch w
  | .op .hNil .nil => []
  | .op (.hCons s) (.cons j (.cons t (.cons rest .nil))) =>
      ⟨decodeJudg j, s, unembedVal t⟩ :: decodeHyps rest
termination_by h => termNodes h
decreasing_by (simp only [termNodes, argsNodes]; omega)

theorem decodeHyps_encodeHyps : ∀ H : SSHyps F Judg, decodeHyps (encodeHyps H) = H
  | [] => by simp [encodeHyps, decodeHyps]
  | ⟨j, s, t⟩ :: rest => by
      simp only [encodeHyps, decodeHyps, decodeJudg_encodeJudg, unembedVal_embedVal,
        decodeHyps_encodeHyps rest]

theorem encodeHyps_decodeHyps : ∀ h : Term (SmallStepSig F Judg) Γ0 .hyps,
    encodeHyps (decodeHyps h) = h
  | .var (.succ w) => nomatch w
  | .op .hNil .nil => by simp [decodeHyps, encodeHyps]
  | .op (.hCons s) (.cons j (.cons t (.cons rest .nil))) => by
      simp only [decodeHyps, encodeHyps, encodeJudg_decodeJudg, embedVal_unembedVal,
        encodeHyps_decodeHyps rest]
termination_by h => termNodes h
decreasing_by (simp only [termNodes, argsNodes]; omega)

/-- Encode a source goal into `.goal`. -/
def encodeGoal : SSGoal F Judg → Term (SmallStepSig F Judg) Γ0 .goal
  | .eq s t₁ t₂ => .op (.gEq s) (.cons (embedVal t₁) (.cons (embedVal t₂) .nil))
  | .step s t₁ t₂ => .op (.gStep s) (.cons (embedVal t₁) (.cons (embedVal t₂) .nil))
  | .reach s t₁ t₂ => .op (.gReach s) (.cons (embedVal t₁) (.cons (embedVal t₂) .nil))
  | .norm r t₁ t₂ => .op (.gNorm r) (.cons (embedVal t₁) (.cons (embedVal t₂) .nil))
  | .judg j s t => .op (.gJudg s) (.cons (encodeJudg j) (.cons (embedVal t) .nil))
  | .absent j s t => .op (.gAbsent s) (.cons (encodeJudg j) (.cons (embedVal t) .nil))
  | .withHyp jh sh hyp body =>
      .op (.gWithHyp sh) (.cons (encodeJudg jh) (.cons (embedVal hyp) (.cons (encodeGoal body) .nil)))

/-- Total decoder for `.goal` terms at `Γ0`. -/
def decodeGoal : Term (SmallStepSig F Judg) Γ0 .goal → SSGoal F Judg
  | .var (.succ w) => nomatch w
  | .op (.gEq s) (.cons t₁ (.cons t₂ .nil)) => .eq s (unembedVal t₁) (unembedVal t₂)
  | .op (.gStep s) (.cons t₁ (.cons t₂ .nil)) => .step s (unembedVal t₁) (unembedVal t₂)
  | .op (.gReach s) (.cons t₁ (.cons t₂ .nil)) => .reach s (unembedVal t₁) (unembedVal t₂)
  | .op (.gNorm r) (.cons t₁ (.cons t₂ .nil)) => .norm r (unembedVal t₁) (unembedVal t₂)
  | .op (.gJudg s) (.cons j (.cons t .nil)) => .judg (decodeJudg j) s (unembedVal t)
  | .op (.gAbsent s) (.cons j (.cons t .nil)) => .absent (decodeJudg j) s (unembedVal t)
  | .op (.gWithHyp sh) (.cons jh (.cons hyp (.cons body .nil))) =>
      .withHyp (decodeJudg jh) sh (unembedVal hyp) (decodeGoal body)
termination_by g => termNodes g
decreasing_by (simp only [termNodes, argsNodes]; omega)

theorem decodeGoal_encodeGoal : ∀ g : SSGoal F Judg, decodeGoal (encodeGoal g) = g
  | .eq _ _ _ => by simp [encodeGoal, decodeGoal, unembedVal_embedVal]
  | .step _ _ _ => by simp [encodeGoal, decodeGoal, unembedVal_embedVal]
  | .reach _ _ _ => by simp [encodeGoal, decodeGoal, unembedVal_embedVal]
  | .norm _ _ _ => by simp [encodeGoal, decodeGoal, unembedVal_embedVal]
  | .judg _ _ _ => by simp [encodeGoal, decodeGoal, decodeJudg_encodeJudg, unembedVal_embedVal]
  | .absent _ _ _ => by simp [encodeGoal, decodeGoal, decodeJudg_encodeJudg, unembedVal_embedVal]
  | .withHyp _ _ _ body => by
      simp [encodeGoal, decodeGoal, decodeJudg_encodeJudg, unembedVal_embedVal,
        decodeGoal_encodeGoal body]

/-- Encode a single background fact as a scoped `aBgFact` atom at `Γ0`. -/
def bgFactAtom (fact : Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s) :
    ScopedAtom (SmallStepSig F Judg) .atom :=
  ⟨Γ0, .op (.aBgFact fact.2.1) (.cons (encodeJudg fact.1) (.cons (embedVal fact.2.2) .nil))⟩

theorem bgFactAtom_injective : Function.Injective (bgFactAtom (F := F) (Judg := Judg)) := by
  intro ⟨j₁, s₁, t₁⟩ ⟨j₂, s₂, t₂⟩ h
  have hT := eq_of_heq (Sigma.mk.inj h).2
  have hS : s₁ = s₂ := SmallOp.aBgFact.inj (Term.op.inj hT).1
  subst hS
  have hArgs := eq_of_heq (Term.op.inj hT).2
  have hp := Args.cons.inj hArgs
  have hp2 := Args.cons.inj hp.2
  have hJ : j₁ = j₂ := by
    have := congrArg (decodeJudg (F := F)) hp.1
    simpa [decodeJudg_encodeJudg] using this
  have hVal : t₁ = t₂ := embedVal_injective hp2.1
  subst hJ; subst hVal; rfl

/-- Encode a finite background fact multiset into `aBgFact` atoms. -/
def encodeBg (BG : SSBg F Judg) : Multiset (ScopedAtom (SmallStepSig F Judg) .atom) :=
  BG.map bgFactAtom

/-- Predicate identifying passive background fact atoms (`aBgFact`). -/
def IsBgAtom (a : ScopedAtom (SmallStepSig F Judg) .atom) : Prop :=
  ∃ s j t, a = ⟨Γ0, .op (.aBgFact s) (.cons j (.cons t .nil))⟩

/-- Predicate identifying active single-token machine atoms (at `Γ0`, distinct from `aBgFact`). -/
def IsActiveAtom (a : ScopedAtom (SmallStepSig F Judg) .atom) : Prop :=
  a.1 = Γ0 ∧ ¬ IsBgAtom a

theorem isBgAtom_of_mem_encodeBg {BG : SSBg F Judg}
    {a : ScopedAtom (SmallStepSig F Judg) .atom} (h : a ∈ encodeBg BG) :
    IsBgAtom a := by
  obtain ⟨⟨j, s, t⟩, _, rfl⟩ := Multiset.mem_map.mp h
  exact ⟨s, encodeJudg j, embedVal t, rfl⟩

/-- Initial scoped multiset for evaluating goal `g` under hypotheses `H` and background `BG`. -/
def initMachineBag (BG : SSBg F Judg) (H : SSHyps F Judg) (g : SSGoal F Judg) :
    Multiset (ScopedAtom (SmallStepSig F Judg) .atom) :=
  {⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons (.op .kHalt .nil) (.cons (encodeHyps H) .nil)))⟩} +
    encodeBg BG

/-- Final scoped multiset when evaluation completes cleanly with hypotheses `H` and background `BG`. -/
def finalMachineBag (BG : SSBg F Judg) (H : SSHyps F Judg) :
    Multiset (ScopedAtom (SmallStepSig F Judg) .atom) :=
  {⟨Γ0, .op .aDone (.cons (.op .kHalt .nil) (.cons (encodeHyps H) .nil))⟩} +
    encodeBg BG

/-- Default active atom for `initScopedState`. -/
def defaultMachineAtom : ScopedAtom (SmallStepSig F Judg) .atom :=
  ⟨Γ0, .op .aDone (.cons (.op .kHalt .nil) (.cons (.op .hNil .nil) .nil))⟩

end Encoding

/-! ### Part 2C: Single-Token Rule Builder, All Machine Rules, and `compileSmallStepList` -/

section RuleInfrastructure

variable {F : FOSig} {Judg : Type}

local notation "TS" => SmallStepSig F Judg

/-- Lift a ground valuation on `G.Names` into `Assignment G.arity (ground TS).arity`. -/
def mkSSAssign {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2) :
    Assignment G.arity (ground TS).arity :=
  fun v => Rigid.includeTerm (ground TS).arity (vals v)

/-- Evaluate a rule-pattern term under a ground valuation `vals`. -/
def evalRuleTerm {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2)
    {Γ : Ctx TS} {s : SmallSrt F.Srt}
    (u : Term (signature TS G.arity) Γ s) : Term TS Γ s :=
  unincludeTerm (instantiate (mkSSAssign vals) u)

/-- Evaluate a rule-pattern argument list under a ground valuation `vals`. -/
def evalRuleArgs {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2)
    {as : List (List (SmallSrt F.Srt) × SmallSrt F.Srt)} {Γ : Ctx TS}
    (args : Args (signature TS G.arity) as Γ) : Args TS as Γ :=
  unincludeArgs (instantiateArgs (mkSSAssign vals) args)

theorem evalRuleTerm_gen {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2) (v : G.Names) :
    evalRuleTerm vals (generator G.arity v) = vals v := by
  unfold evalRuleTerm mkSSAssign
  rw [instantiate_generator, unincludeTerm_includeTerm]

theorem evalRuleTerm_op {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2)
    {Γ : Ctx TS} {s : SmallSrt F.Srt} (o : SmallOp F Judg s)
    (args : Args (signature TS G.arity) (smallArity o) Γ) :
    evalRuleTerm vals (.op (.inl o) args) = .op o (evalRuleArgs vals args) := rfl

theorem evalRuleArgs_nil {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2) {Γ : Ctx TS} :
    evalRuleArgs vals (Args.nil (S := signature TS G.arity) (Γ := Γ)) = .nil := rfl

theorem evalRuleArgs_cons {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2)
    {bs : List (SmallSrt F.Srt)} {s : SmallSrt F.Srt}
    {as : List (List (SmallSrt F.Srt) × SmallSrt F.Srt)} {Γ : Ctx TS}
    (hd : Term (signature TS G.arity) (bs ++ Γ) s)
    (tl : Args (signature TS G.arity) as Γ) :
    evalRuleArgs vals (.cons hd tl) = .cons (evalRuleTerm vals hd) (evalRuleArgs vals tl) := rfl

theorem mkSSAssign_uninclude {G : Frame TS} (hG : Assignment G.arity (ground TS).arity) :
    mkSSAssign (fun v => unincludeTerm (hG v)) = hG := by
  funext v
  exact includeTerm_unincludeTerm (hG v)

theorem instantiateObservation_eq_evalRuleTerm {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2)
    {u : Term (signature TS G.arity) Γ0 .atom} :
    instantiateObservation (mkSSAssign vals) (observe u) =
      scopedLabel (ground TS) ⟨Γ0, evalRuleTerm vals u⟩ := by
  change observe (instantiate (mkSSAssign vals) u) =
    observe (Rigid.includeTerm (ground TS).arity (unincludeTerm (instantiate (mkSSAssign vals) u)))
  rw [includeTerm_unincludeTerm]

/-- Master constructor for single-token focus-stack rules at fixed context `Γ0 = [.val none]`. -/
def mkSingleTokenRule {G : Frame TS}
    (lhsAtom rhsAtom : Term (signature TS G.arity) Γ0 .atom)
    (absentGuard : Option (Term (signature TS G.arity) Γ0 .atom) := none) :
    Rule (Terms TS) where
  locals := G
  body := ⟨[observe lhsAtom], [], [],
    match absentGuard with
    | none => []
    | some g => [Check.predicate .none (observe g)],
    [observe rhsAtom]⟩
  collect := []

/-- Every single-token rule with `GuardedMatchable` LHS covering all frame variables and
optional `GuardedMatchable` `absent` guard satisfies `GuardedWellFormedRule`. -/
theorem mkSingleTokenRule_wf {G : Frame TS}
    (lhsAtom rhsAtom : Term (signature TS G.arity) Γ0 .atom)
    (absentGuard : Option (Term (signature TS G.arity) Γ0 .atom))
    (hLhsGM : GuardedMatchable lhsAtom)
    (hCover : ∀ v : G.Names, MentionsMeta v lhsAtom)
    (hGuardGM : ∀ g, absentGuard = some g → GuardedMatchable g) :
    GuardedWellFormedRule SmallSrt.atom (mkSingleTokenRule lhsAtom rhsAtom absentGuard) := by
  have hInfoAll : ∀ v : G.Names, InfoVar (mkSingleTokenRule lhsAtom rhsAtom absentGuard) v :=
    fun v => .inl ⟨observe lhsAtom, List.mem_append_left _ List.mem_cons_self, hCover v⟩
  refine ⟨rfl, Nat.zero_le 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γ0, lhsAtom, rfl, hLhsGM⟩
  · intro _ hMem; exact nomatch hMem
  · intro _ hMem; exact nomatch hMem
  · intro c hc
    cases absentGuard with
    | none => exact nomatch hc
    | some g =>
        obtain rfl := List.mem_singleton.mp hc
        exact .inr ⟨Γ0, g, rfl, hGuardGM g rfl⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨Γ0, rhsAtom, rfl, fun v _ => hInfoAll v⟩
  · intro v hNot
    exact absurd (hInfoAll v) hNot

/-- Exact characterization of `GuardedGroundFires` for any covered `mkSingleTokenRule`. -/
theorem guardedGroundFires_mkSingleTokenRule_iff {G : Frame TS}
    (lhsAtom rhsAtom : Term (signature TS G.arity) Γ0 .atom)
    (absentGuard : Option (Term (signature TS G.arity) Γ0 .atom))
    (hCover : ∀ v : G.Names, MentionsMeta v lhsAtom)
    (M : Multiset (ScopedAtom TS .atom))
    (taken read made : List (ScopedAtom TS .atom)) :
    GuardedGroundFires SmallSrt.atom
        (mkSingleTokenRule lhsAtom rhsAtom absentGuard) M taken read made ↔
      ∃ vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2,
        taken = [⟨Γ0, evalRuleTerm vals lhsAtom⟩] ∧
        read = [] ∧
        made = [⟨Γ0, evalRuleTerm vals rhsAtom⟩] ∧
        (∀ g, absentGuard = some g → ⟨Γ0, evalRuleTerm vals g⟩ ∉ M) := by
  have hInfoAll : ∀ v : G.Names, InfoVar (mkSingleTokenRule lhsAtom rhsAtom absentGuard) v :=
    fun v => .inl ⟨observe lhsAtom, List.mem_append_left _ List.mem_cons_self, hCover v⟩
  constructor
  · rintro ⟨hG, hTake, hRead, _, hChecks, hProd⟩
    let vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2 :=
      fun v => unincludeTerm (hG v)
    have hEqAssign : mkSSAssign vals = hG := mkSSAssign_uninclude hG
    refine ⟨vals, ?_, ?_, ?_, ?_⟩
    · cases taken with
      | nil => simp [mkSingleTokenRule] at hTake
      | cons a rest =>
          cases rest with
          | cons _ _ => simp [mkSingleTokenRule] at hTake
          | nil =>
              simp only [mkSingleTokenRule, List.map_cons, List.map_nil, List.cons.injEq,
                and_true] at hTake
              rw [← hEqAssign, instantiateObservation_eq_evalRuleTerm] at hTake
              exact congrArg (fun x => [x]) (scopedLabel_injective (ground TS) hTake).symm
    · cases read with
      | nil => rfl
      | cons _ _ => simp [mkSingleTokenRule] at hRead
    · cases made with
      | nil => simp [mkSingleTokenRule] at hProd
      | cons a rest =>
          cases rest with
          | cons _ _ => simp [mkSingleTokenRule] at hProd
          | nil =>
              simp only [mkSingleTokenRule, List.map_cons, List.map_nil, List.cons.injEq,
                and_true] at hProd
              rw [← hEqAssign, instantiateObservation_eq_evalRuleTerm] at hProd
              exact congrArg (fun x => [x]) (scopedLabel_injective (ground TS) hProd).symm
    · intro g hg hMem
      subst hg
      have hChk := hChecks (Check.predicate .none (observe g))
        List.mem_cons_self hG (fun _ _ => rfl) ⟨Γ0, evalRuleTerm vals g⟩ hMem
      have hEqObs : instantiateObservation hG (observe g) =
          scopedLabel (ground TS) ⟨Γ0, evalRuleTerm vals g⟩ := by
        rw [← hEqAssign]; exact instantiateObservation_eq_evalRuleTerm vals
      exact hChk hEqObs
  · rintro ⟨vals, rfl, rfl, rfl, hAbs⟩
    refine ⟨mkSSAssign vals, ?_, rfl, (fun _ h => nomatch h), ?_, ?_⟩
    · simp only [mkSingleTokenRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact instantiateObservation_eq_evalRuleTerm vals
    · intro c hc
      cases absentGuard with
      | none => exact nomatch hc
      | some g =>
          obtain rfl := List.mem_singleton.mp hc
          intro hExt hAgree m hm hEq
          have hExtEq : hExt = mkSSAssign vals := funext fun v => hAgree v (hInfoAll v)
          have hEq' : scopedLabel (ground TS) ⟨Γ0, evalRuleTerm vals g⟩ = scopedLabel (ground TS) m :=
            (instantiateObservation_eq_evalRuleTerm vals).symm.trans (hExtEq ▸ hEq)
          have hmEq := scopedLabel_injective (ground TS) hEq'
          exact hAbs g rfl (hmEq ▸ hm)
    · simp only [mkSingleTokenRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact instantiateObservation_eq_evalRuleTerm vals

/-- Shorthand for applying an operator of `SmallStepSig` inside a rule frame `G`. -/
abbrev sop {G : Frame TS} {s : SmallSrt F.Srt} (o : SmallOp F Judg s)
    (args : Args (signature TS G.arity) (smallArity o) Γ0) :
    Term (signature TS G.arity) Γ0 s :=
  .op (.inl o) args

/-- Frame builder from a finite list of `SmallSrt`s at fixed context `Γ0`. -/
abbrev sFrame (srts : List (SmallSrt F.Srt)) : Frame TS where
  Names := Fin srts.length
  arity i := (Γ0, srts[i])

/-- Generator shorthand in `sFrame srts`. -/
abbrev sv {srts : List (SmallSrt F.Srt)} (i : Fin srts.length) :
    Term (signature TS (sFrame srts).arity) Γ0 srts[i] :=
  generator (sFrame srts).arity i

/-- Slot type for generic operator zipper descent and return rules. -/
inductive OpSlot (n : ℕ) : Type where
  | mode | cont | hyps | arg (i : Fin n)

/-- Declaration frame for `descendOp o idx` and `returnOp o idx`. -/
abbrev opFrame {s : F.Srt} (o : F.Op s) : Frame TS where
  Names := OpSlot (F.arity o).length
  arity
    | .mode => (Γ0, .mode)
    | .cont => (Γ0, .cont)
    | .hyps => (Γ0, .hyps)
    | .arg i => (Γ0, .val (some (F.arity o)[i]))

/-- Build an argument list of generators from any indexed family of terms. -/
def buildSmallArgs {G : Frame TS} :
    ∀ (as : List F.Srt),
      ((i : Fin as.length) → Term (signature TS G.arity) Γ0 (.val (some as[i]))) →
      Args (signature TS G.arity) (smallObjArity F as) Γ0
  | [], _ => .nil
  | _ :: rest, f => .cons (f ⟨0, Nat.zero_lt_succ _⟩) (buildSmallArgs rest (fun i => f i.succ))

theorem buildSmallArgs_gm {G : Frame TS} :
    ∀ (as : List F.Srt)
      (f : (i : Fin as.length) → Term (signature TS G.arity) Γ0 (.val (some as[i]))),
      (∀ i, GuardedMatchable (f i)) →
      GuardedMatchableArgs (buildSmallArgs as f)
  | [], _, _ => .nil
  | _ :: rest, f, h =>
      .cons (h ⟨0, Nat.zero_lt_succ _⟩) (buildSmallArgs_gm rest (fun i => f i.succ) (fun i => h i.succ))

theorem buildSmallArgs_mentions {G : Frame TS} :
    ∀ (as : List F.Srt)
      (f : (i : Fin as.length) → Term (signature TS G.arity) Γ0 (.val (some as[i])))
      (v : G.Names) (j : Fin as.length),
      MentionsMeta v (f j) → MentionsMetaArgs v (buildSmallArgs as f)
  | [], _, _, j, _ => j.elim0
  | _ :: _, _, _, ⟨0, _⟩, h => .inl h
  | _ :: rest, f, v, ⟨k + 1, hk⟩, h =>
      .inr (buildSmallArgs_mentions rest (fun i => f i.succ) v ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h)

theorem splitSmallArgs_gm {G : Frame TS} :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      {args : Args (signature TS G.arity) (smallObjArity F as) Γ0},
      GuardedMatchableArgs args →
      GuardedMatchable (splitSmallArgs idx args).1 ∧
        GuardedMatchableArgs (splitSmallArgs idx args).2
  | _ :: _, ⟨0, _⟩, .cons _ _, .cons h1 h2 => ⟨h1, h2⟩
  | _ :: _, ⟨k + 1, hk⟩, .cons _ _, .cons h1 h2 =>
      let ih := splitSmallArgs_gm ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h2;
      ⟨ih.1, .cons h1 ih.2⟩

theorem splitSmallArgs_mentions {G : Frame TS} :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      {args : Args (signature TS G.arity) (smallObjArity F as) Γ0} {v : G.Names},
      MentionsMetaArgs v args →
      MentionsMeta v (splitSmallArgs idx args).1 ∨ MentionsMetaArgs v (splitSmallArgs idx args).2
  | _ :: _, ⟨0, _⟩, .cons _ _, _, h => h
  | _ :: _, ⟨k + 1, hk⟩, .cons _ _, _, h =>
      h.elim (fun h1 => .inr (.inl h1)) (fun h2 =>
        (splitSmallArgs_mentions ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h2).elim .inl (fun h3 => .inr (.inr h3)))

theorem plugSmallArgs_splitSmallArgs {G : Frame TS} :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (args : Args (signature TS G.arity) (smallObjArity F as) Γ0),
      plugSmallArgs idx (splitSmallArgs idx args).1 (splitSmallArgs idx args).2 = args
  | _ :: _, ⟨0, _⟩, .cons _ _ => rfl
  | _ :: _, ⟨k + 1, hk⟩, .cons hd tl =>
      congrArg (Args.cons hd) (plugSmallArgs_splitSmallArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl)

theorem evalRuleArgs_splitSmallArgs {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2) :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (args : Args (signature TS G.arity) (smallObjArity F as) Γ0),
      evalRuleTerm vals (splitSmallArgs idx args).1 =
        (splitGroundArgs idx (evalRuleArgs vals args)).1 ∧
      evalRuleArgs vals (splitSmallArgs idx args).2 =
        (splitGroundArgs idx (evalRuleArgs vals args)).2
  | _ :: _, ⟨0, _⟩, .cons _ _ => ⟨rfl, rfl⟩
  | _ :: _, ⟨k + 1, hk⟩, .cons hd tl => by
      have ih := evalRuleArgs_splitSmallArgs vals ⟨k, Nat.lt_of_succ_lt_succ hk⟩ tl
      exact ⟨ih.1, congrArg (Args.cons (evalRuleTerm vals hd)) ih.2⟩

private def groundArgsToFin :
    ∀ {as : List F.Srt},
      Args TS (smallObjArity F as) Γ0 →
      (i : Fin as.length) → Term TS Γ0 (.val (some as[i]))
  | [], .nil, i => i.elim0
  | _ :: _, .cons hd _, ⟨0, _⟩ => hd
  | _ :: _, .cons _ tl, ⟨k + 1, hk⟩ => groundArgsToFin tl ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem evalRuleArgs_buildSmallArgs_eq {G : Frame TS}
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2) :
    ∀ {as : List F.Srt} (a : Args TS (smallObjArity F as) Γ0)
      (gs : (i : Fin as.length) → Term (signature TS G.arity) Γ0 (.val (some as[i]))),
      (∀ i, evalRuleTerm vals (gs i) = groundArgsToFin a i) →
      evalRuleArgs vals (buildSmallArgs as gs) = a
  | [], .nil, _, _ => rfl
  | _ :: _, .cons hd tl, gs, hEq => by
      simp only [buildSmallArgs, evalRuleArgs_cons]
      exact congrArg₂ Args.cons (hEq ⟨0, Nat.zero_lt_succ _⟩)
        (evalRuleArgs_buildSmallArgs_eq vals tl (fun i => gs i.succ) (fun i => hEq i.succ))

theorem evalRuleArgs_buildSmallArgs_of_ground {s : F.Srt} (o : F.Op s)
    (args : Args TS (smallObjArity F (F.arity o)) Γ0) :
    ∃ f : (i : Fin (F.arity o).length) → Term TS Γ0 (.val (some (F.arity o)[i])),
      ∀ (m : Term TS Γ0 .mode) (k : Term TS Γ0 .cont) (h : Term TS Γ0 .hyps),
        let vals : (v : (opFrame o).Names) → Term TS ((opFrame o).arity v).1 ((opFrame o).arity v).2 :=
          fun | .mode => m | .cont => k | .hyps => h | .arg i => f i
        evalRuleArgs vals (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i))) = args :=
  ⟨groundArgsToFin args, fun m k h =>
    evalRuleArgs_buildSmallArgs_eq (G := opFrame o)
      (vals := fun | OpSlot.mode => m | OpSlot.cont => k | OpSlot.hyps => h | OpSlot.arg i => groundArgsToFin args i)
      args (fun i => generator (opFrame o).arity (OpSlot.arg i))
      (fun i => evalRuleTerm_gen (G := opFrame o) _ (OpSlot.arg i))⟩

/-- Slot type for compiled theory rules (`eqFwd`, `eqRev`, `rwRule`, `infRule`). -/
inductive TheorySlot (n : ℕ) : Type where
  | cont | hyps | mvar (i : Fin n)

/-- Declaration frame for compiled theory rules with `metas : List F.Srt`. -/
abbrev theoryFrame (metas : List F.Srt) : Frame TS where
  Names := TheorySlot metas.length
  arity
    | .cont => (Γ0, .cont)
    | .hyps => (Γ0, .hyps)
    | .mvar i => (Γ0, .val (some metas[i]))

mutual
/-- Compile a `FOPat` into a rule-pattern term inside `theoryFrame metas`. -/
def patToRuleTerm {metas : List F.Srt} :
    {s : F.Srt} → FOPat F metas s →
      Term (signature TS (theoryFrame metas).arity) Γ0 (.val (some s))
  | _, .mvar i => generator (theoryFrame metas).arity (.mvar i)
  | _, .op o args => sop (.obj o) (patArgsToRuleTerm args)

/-- Compile `FOPatArgs` into rule-pattern arguments inside `theoryFrame metas`. -/
def patArgsToRuleTerm {metas : List F.Srt} :
    {as : List F.Srt} → FOPatArgs F metas as →
      Args (signature TS (theoryFrame metas).arity) (smallObjArity F as) Γ0
  | _, .nil => .nil
  | _, .cons hd tl => .cons (patToRuleTerm hd) (patArgsToRuleTerm tl)
end

mutual
theorem patToRuleTerm_gm {metas : List F.Srt} :
    ∀ {s : F.Srt} (p : FOPat F metas s),
      GuardedMatchable (patToRuleTerm (Judg := Judg) p)
  | _, .mvar i => GuardedMatchable.gen (F := theoryFrame metas) (TheorySlot.mvar i)
  | _, .op o args => GuardedMatchable.op (F := theoryFrame metas) (SmallOp.obj o) (patArgsToRuleTerm_gm args)

theorem patArgsToRuleTerm_gm {metas : List F.Srt} :
    ∀ {as : List F.Srt} (args : FOPatArgs F metas as),
      GuardedMatchableArgs (patArgsToRuleTerm (Judg := Judg) args)
  | _, .nil => .nil
  | _, .cons hd tl => .cons (patToRuleTerm_gm hd) (patArgsToRuleTerm_gm tl)
end

mutual
theorem patToRuleTerm_mentions {metas : List F.Srt} (i : Fin metas.length) :
    ∀ {s : F.Srt} (p : FOPat F metas s),
      OccursInPat i p →
        MentionsMeta (F := theoryFrame metas) (TheorySlot.mvar i) (patToRuleTerm (Judg := Judg) p)
  | _, .mvar j, h => by subst h; exact (mentionsMeta_generator_iff _ _).mpr rfl
  | _, .op _ args, h => patArgsToRuleTerm_mentions i args h

theorem patArgsToRuleTerm_mentions {metas : List F.Srt} (i : Fin metas.length) :
    ∀ {as : List F.Srt} (args : FOPatArgs F metas as),
      OccursInPatArgs i args →
        MentionsMetaArgs (F := theoryFrame metas) (TheorySlot.mvar i)
          (patArgsToRuleTerm (Judg := Judg) args)
  | _, .nil, h => False.elim h
  | _, .cons hd tl, h => by
      rcases h with h1 | h2
      · exact Or.inl (patToRuleTerm_mentions i hd h1)
      · exact Or.inr (patArgsToRuleTerm_mentions i tl h2)
end

mutual
theorem evalRuleTerm_patToRuleTerm {metas : List F.Srt}
    (vals : (v : (theoryFrame metas).Names) →
      Term TS ((theoryFrame metas).arity v).1 ((theoryFrame metas).arity v).2) :
    ∀ {s : F.Srt} (p : FOPat F metas s),
      evalRuleTerm vals (patToRuleTerm p) =
        embedVal (evalPat (fun i => unembedVal (vals (.mvar i))) p)
  | _, .mvar i =>
      (evalRuleTerm_gen (G := theoryFrame metas) vals (TheorySlot.mvar i)).trans
        (embedVal_unembedVal (vals (.mvar i))).symm
  | _, .op o args => by
      simp only [patToRuleTerm, evalRuleTerm_op, evalPat, embedVal,
        evalRuleArgs_patArgsToRuleTerm vals args]

theorem evalRuleArgs_patArgsToRuleTerm {metas : List F.Srt}
    (vals : (v : (theoryFrame metas).Names) →
      Term TS ((theoryFrame metas).arity v).1 ((theoryFrame metas).arity v).2) :
    ∀ {as : List F.Srt} (args : FOPatArgs F metas as),
      evalRuleArgs vals (patArgsToRuleTerm args) =
        embedArgs (evalPatArgs (fun i => unembedVal (vals (.mvar i))) args)
  | _, .nil => by simp [patArgsToRuleTerm, evalRuleArgs_nil, evalPatArgs, embedArgs]
  | _, .cons hd tl => by
      simp only [patArgsToRuleTerm, evalRuleArgs_cons, evalPatArgs, embedArgs,
        evalRuleTerm_patToRuleTerm vals hd, evalRuleArgs_patArgsToRuleTerm vals tl]
end

/-- Compile an `SSPremise` into a `.goal` rule-pattern term inside `theoryFrame metas`. -/
def premiseToRuleTerm {metas : List F.Srt} :
    SSPremise F Judg metas →
      Term (signature TS (theoryFrame metas).arity) Γ0 .goal
  | .eq s t₁ t₂ => sop (.gEq s) (.cons (patToRuleTerm t₁) (.cons (patToRuleTerm t₂) .nil))
  | .step s t₁ t₂ => sop (.gStep s) (.cons (patToRuleTerm t₁) (.cons (patToRuleTerm t₂) .nil))
  | .reach s t₁ t₂ => sop (.gReach s) (.cons (patToRuleTerm t₁) (.cons (patToRuleTerm t₂) .nil))
  | .norm s t₁ t₂ => sop (.gNorm (some s)) (.cons (patToRuleTerm t₁) (.cons (patToRuleTerm t₂) .nil))
  | .judg j s t => sop (.gJudg s) (.cons (sop (.jTag j) .nil) (.cons (patToRuleTerm t) .nil))
  | .absent j s t => sop (.gAbsent s) (.cons (sop (.jTag j) .nil) (.cons (patToRuleTerm t) .nil))
  | .withHyp jh sh hyp body =>
      sop (.gWithHyp sh)
        (.cons (sop (.jTag jh) .nil) (.cons (patToRuleTerm hyp) (.cons (premiseToRuleTerm body) .nil)))

theorem evalRuleTerm_premiseToRuleTerm {metas : List F.Srt}
    (vals : (v : (theoryFrame metas).Names) →
      Term TS ((theoryFrame metas).arity v).1 ((theoryFrame metas).arity v).2) :
    ∀ (p : SSPremise F Judg metas),
      evalRuleTerm vals (premiseToRuleTerm p) =
        encodeGoal (evalPremise (fun i => unembedVal (vals (.mvar i))) p)
  | .eq _ _ _ => by simp only [premiseToRuleTerm, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
      evalRuleTerm_patToRuleTerm, evalPremise, encodeGoal]
  | .step _ _ _ => by simp only [premiseToRuleTerm, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
      evalRuleTerm_patToRuleTerm, evalPremise, encodeGoal]
  | .reach _ _ _ => by simp only [premiseToRuleTerm, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
      evalRuleTerm_patToRuleTerm, evalPremise, encodeGoal]
  | .norm _ _ _ => by simp only [premiseToRuleTerm, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
      evalRuleTerm_patToRuleTerm, evalPremise, encodeGoal]
  | .judg _ _ _ => by simp only [premiseToRuleTerm, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
      evalRuleTerm_patToRuleTerm, evalPremise, encodeGoal, encodeJudg]
  | .absent _ _ _ => by simp only [premiseToRuleTerm, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
      evalRuleTerm_patToRuleTerm, evalPremise, encodeGoal, encodeJudg]
  | .withHyp _ _ _ body => by
      simp only [premiseToRuleTerm, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
        evalRuleTerm_patToRuleTerm, evalRuleTerm_premiseToRuleTerm vals body,
        evalPremise, encodeGoal, encodeJudg]

/-- Push a list of premises onto a continuation term via nested `kThen`. -/
def pushPremTerms {metas : List F.Srt} :
    List (SSPremise F Judg metas) →
    Term (signature TS (theoryFrame metas).arity) Γ0 .cont →
    Term (signature TS (theoryFrame metas).arity) Γ0 .cont
  | [], k => k
  | p :: ps, k => sop .kThen (.cons (premiseToRuleTerm p) (.cons (pushPremTerms ps k) .nil))

/-- Ground version of `pushPremTerms` over decoded goals. -/
def pushGoalsGround : List (SSGoal F Judg) → Term TS Γ0 .cont → Term TS Γ0 .cont
  | [], k => k
  | g :: gs, k => .op .kThen (.cons (encodeGoal g) (.cons (pushGoalsGround gs k) .nil))

theorem evalRuleTerm_pushPremTerms {metas : List F.Srt}
    (vals : (v : (theoryFrame metas).Names) →
      Term TS ((theoryFrame metas).arity v).1 ((theoryFrame metas).arity v).2)
    (ps : List (SSPremise F Judg metas))
    (k : Term (signature TS (theoryFrame metas).arity) Γ0 .cont) :
    evalRuleTerm vals (pushPremTerms ps k) =
      pushGoalsGround (ps.map (evalPremise (fun i => unembedVal (vals (.mvar i)))))
        (evalRuleTerm vals k) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      simp only [pushPremTerms, List.map_cons, pushGoalsGround, evalRuleTerm_op,
        evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_premiseToRuleTerm, ih]

end RuleInfrastructure

/-! ### Explicit Finite Rules of the Small-Step Focus-Stack Machine -/

section MachineRules

variable {F : FOSig} {Judg : Type}

local notation "TS" => SmallStepSig F Judg

-- Group A: 5 sort-independent core rules

abbrev ruleDoneThen : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.goal, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aDone (.cons (sop .kThen (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
      (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
    (sop .aEval (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleDonePopHyp : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.hyps, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aDone (.cons (sop .kPopHyp (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
      (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
    (sop .aDone (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨0, by simp [srts]⟩) .nil)))

abbrev ruleFrameParentClosed : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aFocus none)
      (.cons (sop .mNorm .nil)
        (.cons (sop .fParent (.cons (sop .fClosed .nil) .nil))
          (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))))
    (sop (.aRet none)
      (.cons (sop .mNorm .nil)
        (.cons (sop .fClosed .nil)
          (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))))

abbrev ruleDescendFParent : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aFocus none)
      (.cons (sop .mNorm .nil)
        (.cons (sop .fParent (.cons (sv ⟨0, by simp [srts]⟩) .nil))
          (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))
    (sop (.aFocus none)
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop .kFParent (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))

abbrev ruleReturnFParent : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aRet none)
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop .kFParent (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))
    (sop (.aRet none)
      (.cons (sop .mNorm .nil)
        (.cons (sop .fParent (.cons (sv ⟨0, by simp [srts]⟩) .nil))
          (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))

-- Group B: 5 rules per `r : Option F.Srt`

abbrev ruleEvalNorm (r : Option F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val r, .val r, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aEval
      (.cons (sop (.gNorm r) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
        (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil))))
    (sop (.aNorm r)
      (.cons (sv ⟨0, by simp [srts]⟩)
        (.cons (sop (.kCheckVal r) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
          (.cons (sv ⟨3, by simp [srts]⟩) .nil))))

abbrev ruleNormStay (r : Option F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val r, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aNorm r) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop (.aVal r) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleNormStep (r : Option F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val r, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aNorm r) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop (.aFocus r)
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kNormLoop r) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))

abbrev ruleNormLoop (r : Option F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val r, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aRet r)
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kNormLoop r) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))
    (sop (.aNorm r) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleCheckVal (r : Option F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val r, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aVal r)
      (.cons (sv ⟨0, by simp [srts]⟩)
        (.cons (sop (.kCheckVal r) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
          (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop .aDone (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))

-- Group C: 26 rules per object sort `s : F.Srt`

abbrev ruleEvalEq (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aEval
      (.cons (sop (.gEq s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
        (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil))))
    (sop (.aExchange s)
      (.cons (sv ⟨0, by simp [srts]⟩)
        (.cons (sop (.kCheckVal (some s)) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
          (.cons (sv ⟨3, by simp [srts]⟩) .nil))))

abbrev ruleEvalStep (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aEval
      (.cons (sop (.gStep s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
        (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil))))
    (sop (.aStep s)
      (.cons (sv ⟨0, by simp [srts]⟩)
        (.cons (sop (.kCheckVal (some s)) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
          (.cons (sv ⟨3, by simp [srts]⟩) .nil))))

abbrev ruleEvalReach (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aEval
      (.cons (sop (.gReach s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
        (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil))))
    (sop (.aReach s)
      (.cons (sv ⟨0, by simp [srts]⟩)
        (.cons (sop (.kCheckVal (some s)) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
          (.cons (sv ⟨3, by simp [srts]⟩) .nil))))

abbrev ruleEvalJudg (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.judg, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aEval
      (.cons (sop (.gJudg s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
        (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil))))
    (sop (.aJudg s)
      (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))

/-- Stratified `absent` rule using genuine native `Check.predicate .none (aBgFact s $j $t)`! -/
abbrev ruleEvalAbsent (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.judg, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aEval
      (.cons (sop (.gAbsent s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
        (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil))))
    (sop .aDone (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))
    (some (sop (.aBgFact s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil))))

abbrev ruleEvalWithHyp (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.judg, .val (some s), .goal, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aEval
      (.cons (sop (.gWithHyp s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
        (.cons (sv ⟨3, by simp [srts]⟩) (.cons (sv ⟨4, by simp [srts]⟩) .nil))))
    (sop .aEval
      (.cons (sv ⟨2, by simp [srts]⟩)
        (.cons (sop .kPopHyp (.cons (sv ⟨4, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))
          (.cons (sop (.hCons s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨4, by simp [srts]⟩) .nil)))) .nil))))

abbrev ruleDoneEmitRet (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.mode, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop .aDone
      (.cons (sop (.kEmitRet s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
        (.cons (sv ⟨3, by simp [srts]⟩) .nil)))
    (sop (.aRet (some s))
      (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))

abbrev ruleExStay (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aExchange s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop (.aVal (some s)) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleExStep (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aExchange s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop (.aFocus (some s))
      (.cons (sop .mEq .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kExLoop s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))

abbrev ruleExLoop (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aRet (some s))
      (.cons (sop .mEq .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kExLoop s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))
    (sop (.aExchange s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleStepStart (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aStep s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop (.aExchange s)
      (.cons (sv ⟨0, by simp [srts]⟩)
        (.cons (sop (.kStepRw s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
          (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleStepMid (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aVal (some s))
      (.cons (sv ⟨0, by simp [srts]⟩)
        (.cons (sop (.kStepRw s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
          (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop (.aFocus (some s))
      (.cons (sop .mRw .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kStepPost s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))

abbrev ruleStepPost (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aRet (some s))
      (.cons (sop .mRw .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kStepPost s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))
    (sop (.aExchange s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleReachDone (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aReach s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop (.aVal (some s)) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleReachStep (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aReach s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop (.aStep s)
      (.cons (sv ⟨0, by simp [srts]⟩)
        (.cons (sop (.kReachLoop s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
          (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleReachLoop (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aVal (some s))
      (.cons (sv ⟨0, by simp [srts]⟩)
        (.cons (sop (.kReachLoop s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
          (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
    (sop (.aReach s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))

abbrev ruleHypStart (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.judg, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aJudg s)
      (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))
    (sop (.aHypLookup s)
      (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩)
        (.cons (sv ⟨3, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil))))))

abbrev ruleHypHit (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.judg, .val (some s), .hyps, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aHypLookup s)
      (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩)
        (.cons (sop (.hCons s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil))))
          (.cons (sv ⟨3, by simp [srts]⟩) (.cons (sv ⟨4, by simp [srts]⟩) .nil))))))
    (sop .aDone (.cons (sv ⟨3, by simp [srts]⟩) (.cons (sv ⟨4, by simp [srts]⟩) .nil)))

abbrev ruleFrameParentPair (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aFocus none)
      (.cons (sop .mNorm .nil)
        (.cons (sop .fParent (.cons (sop (.fPair s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil))) .nil))
          (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))
    (sop (.aRet none)
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))

abbrev ruleFrameVarPair (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aFocus (some s))
      (.cons (sop .mNorm .nil)
        (.cons (sop (.fVar s) (.cons (sop (.fPair s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil))) .nil))
          (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))
    (sop (.aRet (some s))
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))

abbrev ruleDescendFVar (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aFocus (some s))
      (.cons (sop .mNorm .nil)
        (.cons (sop (.fVar s) (.cons (sv ⟨0, by simp [srts]⟩) .nil))
          (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))
    (sop (.aFocus none)
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kFVar s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))

abbrev ruleReturnFVar (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aRet none)
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kFVar s) (.cons (sv ⟨1, by simp [srts]⟩) .nil))
            (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))
    (sop (.aRet (some s))
      (.cons (sop .mNorm .nil)
        (.cons (sop (.fVar s) (.cons (sv ⟨0, by simp [srts]⟩) .nil))
          (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))))

abbrev ruleDescendFPairL (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aFocus none)
      (.cons (sop .mNorm .nil)
        (.cons (sop (.fPair s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
          (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))
    (sop (.aFocus none)
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kFPairL s) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
            (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))

abbrev ruleReturnFPairL (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aRet none)
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨0, by simp [srts]⟩)
          (.cons (sop (.kFPairL s) (.cons (sv ⟨1, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
            (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))
    (sop (.aRet none)
      (.cons (sop .mNorm .nil)
        (.cons (sop (.fPair s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
          (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))

abbrev ruleDescendFPairR (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aFocus none)
      (.cons (sop .mNorm .nil)
        (.cons (sop (.fPair s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
          (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))
    (sop (.aFocus (some s))
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨1, by simp [srts]⟩)
          (.cons (sop (.kFPairR s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
            (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))

abbrev ruleReturnFPairR (s : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.val none, .val (some s), .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aRet (some s))
      (.cons (sop .mNorm .nil)
        (.cons (sv ⟨1, by simp [srts]⟩)
          (.cons (sop (.kFPairR s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨2, by simp [srts]⟩) .nil)))
            (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))
    (sop (.aRet none)
      (.cons (sop .mNorm .nil)
        (.cons (sop (.fPair s) (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩) .nil)))
          (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) .nil)))))

-- Group D: `hypSkip` per sort pair `(s, s')`

abbrev ruleHypSkip (s s' : F.Srt) : Rule (Terms TS) :=
  let srts : List (SmallSrt F.Srt) := [.judg, .val (some s), .judg, .val (some s'), .hyps, .cont, .hyps]
  mkSingleTokenRule (G := sFrame srts)
    (sop (.aHypLookup s)
      (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩)
        (.cons (sop (.hCons s') (.cons (sv ⟨2, by simp [srts]⟩) (.cons (sv ⟨3, by simp [srts]⟩) (.cons (sv ⟨4, by simp [srts]⟩) .nil))))
          (.cons (sv ⟨5, by simp [srts]⟩) (.cons (sv ⟨6, by simp [srts]⟩) .nil))))))
    (sop (.aHypLookup s)
      (.cons (sv ⟨0, by simp [srts]⟩) (.cons (sv ⟨1, by simp [srts]⟩)
        (.cons (sv ⟨4, by simp [srts]⟩) (.cons (sv ⟨5, by simp [srts]⟩) (.cons (sv ⟨6, by simp [srts]⟩) .nil))))))

-- Group E: 2 mode-polymorphic focus-stack zipper rules per `(o, idx)`

abbrev ruleDescendOp {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length) : Rule (Terms TS) :=
  let allArgs := buildSmallArgs (G := opFrame o) (F.arity o) (fun i => generator (opFrame o).arity (.arg i))
  let sp := splitSmallArgs idx allArgs
  mkSingleTokenRule (G := opFrame o)
    (sop (.aFocus (some s))
      (.cons (generator (opFrame o).arity .mode)
        (.cons (sop (.obj o) allArgs)
          (.cons (generator (opFrame o).arity .cont)
            (.cons (generator (opFrame o).arity .hyps) .nil)))))
    (sop (.aFocus (some (F.arity o)[idx]))
      (.cons (generator (opFrame o).arity .mode)
        (.cons sp.1
          (.cons (sop (.kOp o idx) (.cons (generator (opFrame o).arity .cont) sp.2))
            (.cons (generator (opFrame o).arity .hyps) .nil)))))

abbrev ruleReturnOp {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length) : Rule (Terms TS) :=
  let allArgs := buildSmallArgs (G := opFrame o) (F.arity o) (fun i => generator (opFrame o).arity (.arg i))
  let sp := splitSmallArgs idx allArgs
  mkSingleTokenRule (G := opFrame o)
    (sop (.aRet (some (F.arity o)[idx]))
      (.cons (generator (opFrame o).arity .mode)
        (.cons sp.1
          (.cons (sop (.kOp o idx) (.cons (generator (opFrame o).arity .cont) sp.2))
            (.cons (generator (opFrame o).arity .hyps) .nil)))))
    (sop (.aRet (some s))
      (.cons (generator (opFrame o).arity .mode)
        (.cons (sop (.obj o) (plugSmallArgs idx sp.1 sp.2))
          (.cons (generator (opFrame o).arity .cont)
            (.cons (generator (opFrame o).arity .hyps) .nil)))))

-- Group F: compiled theory rules (`eqFwd`, `eqRev`, `inf`, `rw`)

abbrev ruleEqFwd (e : SSEquation F Judg) : Rule (Terms TS) :=
  mkSingleTokenRule (G := theoryFrame e.metas)
    (sop (.aFocus (some e.sort))
      (.cons (sop .mEq .nil)
        (.cons (patToRuleTerm e.lhs)
          (.cons (generator (theoryFrame e.metas).arity .cont)
            (.cons (generator (theoryFrame e.metas).arity .hyps) .nil)))))
    (sop .aDone
      (.cons (pushPremTerms e.premises
          (sop (.kEmitRet e.sort)
            (.cons (sop .mEq .nil)
              (.cons (patToRuleTerm e.rhs)
                (.cons (generator (theoryFrame e.metas).arity .cont) .nil)))))
        (.cons (generator (theoryFrame e.metas).arity .hyps) .nil)))

abbrev ruleEqRev (e : SSEquation F Judg) : Rule (Terms TS) :=
  mkSingleTokenRule (G := theoryFrame e.metas)
    (sop (.aFocus (some e.sort))
      (.cons (sop .mEq .nil)
        (.cons (patToRuleTerm e.rhs)
          (.cons (generator (theoryFrame e.metas).arity .cont)
            (.cons (generator (theoryFrame e.metas).arity .hyps) .nil)))))
    (sop .aDone
      (.cons (pushPremTerms e.premises
          (sop (.kEmitRet e.sort)
            (.cons (sop .mEq .nil)
              (.cons (patToRuleTerm e.lhs)
                (.cons (generator (theoryFrame e.metas).arity .cont) .nil)))))
        (.cons (generator (theoryFrame e.metas).arity .hyps) .nil)))

abbrev ruleInf (inf : SSInferenceRule F Judg) : Rule (Terms TS) :=
  mkSingleTokenRule (G := theoryFrame inf.metas)
    (sop (.aJudg inf.sort)
      (.cons (sop (.jTag inf.head) .nil)
        (.cons (patToRuleTerm inf.lhs)
          (.cons (generator (theoryFrame inf.metas).arity .cont)
            (.cons (generator (theoryFrame inf.metas).arity .hyps) .nil)))))
    (sop .aDone
      (.cons (pushPremTerms inf.premises (generator (theoryFrame inf.metas).arity .cont))
        (.cons (generator (theoryFrame inf.metas).arity .hyps) .nil)))

abbrev ruleRw (r : SSRewriteRule F Judg) : Rule (Terms TS) :=
  mkSingleTokenRule (G := theoryFrame r.metas)
    (sop (.aFocus (some r.sort))
      (.cons (sop .mRw .nil)
        (.cons (patToRuleTerm r.lhs)
          (.cons (generator (theoryFrame r.metas).arity .cont)
            (.cons (generator (theoryFrame r.metas).arity .hyps) .nil)))))
    (sop .aDone
      (.cons (pushPremTerms r.premises
          (sop (.kEmitRet r.sort)
            (.cons (sop .mRw .nil)
              (.cons (patToRuleTerm r.rhs)
                (.cons (generator (theoryFrame r.metas).arity .cont) .nil)))))
        (.cons (generator (theoryFrame r.metas).arity .hyps) .nil)))

/-- Base focus-stack machine rules independent of the source theory (Groups A–E). -/
noncomputable def baseSmallStepRules (F : FOSig) (Judg : Type)
    [Fintype F.Srt] [∀ s, Fintype (F.Op s)] : List (Rule (Terms (SmallStepSig F Judg))) :=
  let srts := (Finset.univ : Finset F.Srt).toList
  let optSrts : List (Option F.Srt) := none :: srts.map some
  [ ruleDoneThen, ruleDonePopHyp, ruleFrameParentClosed,
    ruleDescendFParent, ruleReturnFParent ] ++
  (optSrts.flatMap fun r =>
    [ ruleEvalNorm r, ruleNormStay r, ruleNormStep r, ruleNormLoop r, ruleCheckVal r ]) ++
  (srts.flatMap fun s =>
    [ ruleEvalEq s, ruleEvalStep s, ruleEvalReach s, ruleEvalJudg s, ruleEvalAbsent s,
      ruleEvalWithHyp s, ruleDoneEmitRet s, ruleExStay s, ruleExStep s, ruleExLoop s,
      ruleStepStart s, ruleStepMid s, ruleStepPost s, ruleReachDone s, ruleReachStep s,
      ruleReachLoop s, ruleHypStart s, ruleHypHit s, ruleFrameParentPair s,
      ruleFrameVarPair s, ruleDescendFVar s, ruleReturnFVar s, ruleDescendFPairL s,
      ruleReturnFPairL s, ruleDescendFPairR s, ruleReturnFPairR s ]) ++
  (srts.flatMap fun s => srts.map fun s' => ruleHypSkip s s') ++
  (srts.flatMap fun s =>
    (Finset.univ : Finset (F.Op s)).toList.flatMap fun o =>
      (List.finRange (F.arity o).length).flatMap fun idx =>
        [ ruleDescendOp o idx, ruleReturnOp o idx ])

/-- **Strictly Finite Small-Step Compiler (`compileSmallStepList`)**:
Compiles any `SmallStepTheory F Judg` into an explicit finite `List` of genuine
`RuleSyntax.Rule`s at the single fixed context `[.val none]` (zero depth parameter!). -/
noncomputable def compileSmallStepList [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) : List (Rule (Terms (SmallStepSig F Judg))) :=
  baseSmallStepRules F Judg ++
  (T.equations.flatMap fun e => [ruleEqFwd e, ruleEqRev e]) ++
  (T.inferences.map ruleInf) ++
  (T.rewrites.map ruleRw)

/-- Explicit closed-form rule count and strict site finiteness (`Fintype.card Site = N`) of
`Program.ofList (compileSmallStepList T)` (zero depth parameter). -/
theorem compileSmallStepList_finite [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) :
    (compileSmallStepList T).length =
      5 + 5 * (Fintype.card F.Srt + 1) + 26 * Fintype.card F.Srt +
      Fintype.card F.Srt * Fintype.card F.Srt + 2 * foArgPositions F +
      2 * T.equations.length + T.inferences.length + T.rewrites.length ∧
    @Fintype.card (Program.ofList (compileSmallStepList T)).Site
      (ofListSiteFintype (compileSmallStepList T)) = (compileSmallStepList T).length := by
  refine ⟨?_, ofList_site_card (compileSmallStepList T)⟩
  have hSrtLen : (Finset.univ : Finset F.Srt).toList.length = Fintype.card F.Srt := by
    simp [Finset.length_toList, Finset.card_univ]
  have hSumMul : ∀ (k : ℕ) (xs : List ℕ), (xs.map (k * ·)).sum = k * xs.sum := by
    intro k xs
    induction xs with
    | nil => simp
    | cons a rest ih => simp [ih, Nat.mul_add]
  have hOptLen :
      (((none :: (Finset.univ : Finset F.Srt).toList.map some).flatMap fun r =>
        [ ruleEvalNorm (F := F) (Judg := Judg) r, ruleNormStay r, ruleNormStep r,
          ruleNormLoop r, ruleCheckVal r ]).length) = 5 * (Fintype.card F.Srt + 1) := by
    simp only [List.length_flatMap, List.map_cons, List.map_map, List.sum_cons,
      List.length_cons, List.length_nil]
    have hMap : ((Finset.univ : Finset F.Srt).toList.map (fun _ => 5)).sum =
        5 * Fintype.card F.Srt := by
      simp [List.map_const', List.sum_replicate, hSrtLen, Nat.mul_comm]
    change 5 + ((Finset.univ : Finset F.Srt).toList.map (fun _ => 5)).sum = _
    rw [hMap]
    omega
  have hSrtRulesLen :
      (((Finset.univ : Finset F.Srt).toList.flatMap fun s =>
        [ ruleEvalEq (F := F) (Judg := Judg) s, ruleEvalStep s, ruleEvalReach s, ruleEvalJudg s,
          ruleEvalAbsent s, ruleEvalWithHyp s, ruleDoneEmitRet s, ruleExStay s, ruleExStep s,
          ruleExLoop s, ruleStepStart s, ruleStepMid s, ruleStepPost s, ruleReachDone s,
          ruleReachStep s, ruleReachLoop s, ruleHypStart s, ruleHypHit s, ruleFrameParentPair s,
          ruleFrameVarPair s, ruleDescendFVar s, ruleReturnFVar s, ruleDescendFPairL s,
          ruleReturnFPairL s, ruleDescendFPairR s, ruleReturnFPairR s ]).length) =
      26 * Fintype.card F.Srt := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, hSrtLen, Nat.mul_comm]
  have hSkipLen :
      (((Finset.univ : Finset F.Srt).toList.flatMap fun s =>
        (Finset.univ : Finset F.Srt).toList.map fun s' =>
          ruleHypSkip (F := F) (Judg := Judg) s s').length) =
      Fintype.card F.Srt * Fintype.card F.Srt := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, hSrtLen]
  have hOpLen :
      (((Finset.univ : Finset F.Srt).toList.flatMap fun s =>
        (Finset.univ : Finset (F.Op s)).toList.flatMap fun o =>
          (List.finRange (F.arity o).length).flatMap fun idx =>
            [ ruleDescendOp (F := F) (Judg := Judg) o idx, ruleReturnOp o idx ]).length) =
      2 * foArgPositions F := by
    unfold foArgPositions
    have hInner : ∀ s : F.Srt,
        ((Finset.univ : Finset (F.Op s)).toList.flatMap fun o =>
          (List.finRange (F.arity o).length).flatMap fun idx =>
            [ ruleDescendOp (F := F) (Judg := Judg) o idx, ruleReturnOp o idx ]).length =
        2 * ((Finset.univ : Finset (F.Op s)).toList.map fun o => (F.arity o).length).sum := by
      intro s
      rw [List.length_flatMap]
      have hMap : ((Finset.univ : Finset (F.Op s)).toList.map fun o =>
          ((List.finRange (F.arity o).length).flatMap fun idx =>
            [ ruleDescendOp (F := F) (Judg := Judg) o idx, ruleReturnOp o idx ]).length) =
          (((Finset.univ : Finset (F.Op s)).toList.map fun o => (F.arity o).length).map (2 * ·)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro o _
        simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
      rw [hMap, hSumMul]
    rw [List.length_flatMap]
    have hOuter : ((Finset.univ : Finset F.Srt).toList.map fun s =>
        ((Finset.univ : Finset (F.Op s)).toList.flatMap fun o =>
          (List.finRange (F.arity o).length).flatMap fun idx =>
            [ ruleDescendOp (F := F) (Judg := Judg) o idx, ruleReturnOp o idx ]).length) =
        (((Finset.univ : Finset F.Srt).toList.map fun s =>
          ((Finset.univ : Finset (F.Op s)).toList.map fun o => (F.arity o).length).sum).map (2 * ·)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s _
      exact hInner s
    rw [hOuter, hSumMul]
  have hEqLen : (T.equations.flatMap fun e => [ruleEqFwd e, ruleEqRev e]).length =
      2 * T.equations.length := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
  simp only [compileSmallStepList, baseSmallStepRules, List.length_append, List.length_cons,
    List.length_nil, List.length_map, hOptLen, hSrtRulesLen, hSkipLen, hOpLen, hEqLen]

/-! ### `GuardedWellFormedRule` Verification for EVERY Rule in `compileSmallStepList T` -/

private theorem ruleDescendOp_wf {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length) :
    GuardedWellFormedRule SmallSrt.atom (ruleDescendOp (F := F) (Judg := Judg) o idx) := by
  refine mkSingleTokenRule_wf (G := opFrame o) _ _ none ?_ ?_ (fun _ h => nomatch h)
  · exact GuardedMatchable.op (F := opFrame o) (SmallOp.aFocus (some s))
      (.cons (GuardedMatchable.gen (F := opFrame o) OpSlot.mode)
        (.cons (GuardedMatchable.op (F := opFrame o) (SmallOp.obj o)
            (buildSmallArgs_gm (F.arity o) _ (fun i => GuardedMatchable.gen (F := opFrame o) (OpSlot.arg i))))
          (.cons (GuardedMatchable.gen (F := opFrame o) OpSlot.cont)
            (.cons (GuardedMatchable.gen (F := opFrame o) OpSlot.hyps) .nil))))
  · intro v
    cases v with
    | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
    | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
    | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
    | arg i =>
        exact .inr (.inl (buildSmallArgs_mentions (G := opFrame o) (F.arity o) _ (OpSlot.arg i) i
          ((mentionsMeta_generator_iff _ _).mpr rfl)))

private theorem ruleReturnOp_wf {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length) :
    GuardedWellFormedRule SmallSrt.atom (ruleReturnOp (F := F) (Judg := Judg) o idx) := by
  dsimp only [ruleReturnOp]
  have hAllGM := buildSmallArgs_gm (G := opFrame (Judg := Judg) o) (F.arity o)
    (fun i => generator (opFrame o).arity (.arg i)) (fun i => GuardedMatchable.gen (F := opFrame o) (OpSlot.arg i))
  have hSpGM := splitSmallArgs_gm idx hAllGM
  refine mkSingleTokenRule_wf (G := opFrame o) _ _ none ?_ ?_ (fun _ h => nomatch h)
  · exact GuardedMatchable.op (S := TS) (F := opFrame o) (SmallOp.aRet (some (F.arity o)[idx]))
      (.cons (GuardedMatchable.gen (F := opFrame o) OpSlot.mode)
        (.cons hSpGM.1
          (.cons (GuardedMatchable.op (S := TS) (F := opFrame o) (SmallOp.kOp o idx)
              (.cons (GuardedMatchable.gen (F := opFrame o) OpSlot.cont) hSpGM.2))
            (.cons (GuardedMatchable.gen (F := opFrame o) OpSlot.hyps) .nil))))
  · intro v
    cases v with
    | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
    | cont => exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
    | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
    | arg i =>
        have hM := buildSmallArgs_mentions (G := opFrame (Judg := Judg) o) (F.arity o)
          (fun j => generator (opFrame o).arity (.arg j)) (OpSlot.arg i) i
          ((mentionsMeta_generator_iff _ _).mpr rfl)
        rcases splitSmallArgs_mentions idx hM with h1 | h2
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl (.inr h2)))

private theorem ruleEqFwd_wf (e : SSEquation F Judg) :
    GuardedWellFormedRule SmallSrt.atom (ruleEqFwd e) := by
  refine mkSingleTokenRule_wf (G := theoryFrame e.metas) _ _ none ?_ ?_ (fun _ h => nomatch h)
  · exact GuardedMatchable.op (F := theoryFrame e.metas) (SmallOp.aFocus (some e.sort))
      (.cons (GuardedMatchable.op (F := theoryFrame e.metas) SmallOp.mEq .nil)
        (.cons (patToRuleTerm_gm e.lhs)
          (.cons (GuardedMatchable.gen (F := theoryFrame e.metas) TheorySlot.cont)
            (.cons (GuardedMatchable.gen (F := theoryFrame e.metas) TheorySlot.hyps) .nil))))
  · intro v
    cases v with
    | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
    | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
    | mvar i => exact .inr (.inl (patToRuleTerm_mentions i e.lhs (e.lhsAllMetas i)))

private theorem ruleEqRev_wf (e : SSEquation F Judg) :
    GuardedWellFormedRule SmallSrt.atom (ruleEqRev e) := by
  refine mkSingleTokenRule_wf (G := theoryFrame e.metas) _ _ none ?_ ?_ (fun _ h => nomatch h)
  · exact GuardedMatchable.op (F := theoryFrame e.metas) (SmallOp.aFocus (some e.sort))
      (.cons (GuardedMatchable.op (F := theoryFrame e.metas) SmallOp.mEq .nil)
        (.cons (patToRuleTerm_gm e.rhs)
          (.cons (GuardedMatchable.gen (F := theoryFrame e.metas) TheorySlot.cont)
            (.cons (GuardedMatchable.gen (F := theoryFrame e.metas) TheorySlot.hyps) .nil))))
  · intro v
    cases v with
    | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
    | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
    | mvar i => exact .inr (.inl (patToRuleTerm_mentions i e.rhs (e.rhsAllMetas i)))

private theorem ruleInf_wf (inf : SSInferenceRule F Judg) :
    GuardedWellFormedRule SmallSrt.atom (ruleInf inf) := by
  refine mkSingleTokenRule_wf (G := theoryFrame inf.metas) _ _ none ?_ ?_ (fun _ h => nomatch h)
  · exact GuardedMatchable.op (F := theoryFrame inf.metas) (SmallOp.aJudg inf.sort)
      (.cons (GuardedMatchable.op (F := theoryFrame inf.metas) (SmallOp.jTag inf.head) .nil)
        (.cons (patToRuleTerm_gm inf.lhs)
          (.cons (GuardedMatchable.gen (F := theoryFrame inf.metas) TheorySlot.cont)
            (.cons (GuardedMatchable.gen (F := theoryFrame inf.metas) TheorySlot.hyps) .nil))))
  · intro v
    cases v with
    | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
    | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
    | mvar i => exact .inr (.inl (patToRuleTerm_mentions i inf.lhs (inf.lhsAllMetas i)))

private theorem ruleRw_wf (r : SSRewriteRule F Judg) :
    GuardedWellFormedRule SmallSrt.atom (ruleRw r) := by
  refine mkSingleTokenRule_wf (G := theoryFrame r.metas) _ _ none ?_ ?_ (fun _ h => nomatch h)
  · exact GuardedMatchable.op (F := theoryFrame r.metas) (SmallOp.aFocus (some r.sort))
      (.cons (GuardedMatchable.op (F := theoryFrame r.metas) SmallOp.mRw .nil)
        (.cons (patToRuleTerm_gm r.lhs)
          (.cons (GuardedMatchable.gen (F := theoryFrame r.metas) TheorySlot.cont)
            (.cons (GuardedMatchable.gen (F := theoryFrame r.metas) TheorySlot.hyps) .nil))))
  · intro v
    cases v with
    | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
    | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
    | mvar i => exact .inr (.inl (patToRuleTerm_mentions i r.lhs (r.lhsAllMetas i)))

private theorem baseSmallStepRules_wf [Fintype F.Srt] [∀ s, Fintype (F.Op s)] :
    ∀ r ∈ baseSmallStepRules F Judg, GuardedWellFormedRule SmallSrt.atom r := by
  have gmOp : ∀ {G : Frame TS} {s : SmallSrt F.Srt} (o : SmallOp F Judg s)
      {args : Args (signature TS G.arity) (smallArity o) Γ0},
      GuardedMatchableArgs args → GuardedMatchable (sop o args) :=
    fun {G _} o {_} h => GuardedMatchable.op (S := TS) (F := G) o h
  have memGen : ∀ {srts : List (SmallSrt F.Srt)} (i : Fin srts.length),
      MentionsMeta i (sv (F := F) (Judg := Judg) i) :=
    fun _ => (mentionsMeta_generator_iff _ _).mpr rfl
  intro r hr
  simp only [baseSmallStepRules, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((hA | ⟨opt, _, hB⟩) | ⟨s, _, hC⟩) | ⟨s, _, s', _, rfl⟩) | ⟨s, _, o, _, idx, _, hE⟩
  · rcases hA with rfl | rfl | rfl | rfl | rfl
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil)))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inr (.inl (memGen _))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil)))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inr (.inl (memGen _))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (gmOp _ (.cons (gmOp _ .nil) .nil)) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inr (.inl (memGen _))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (gmOp _ (.cons (.gen _) .nil)) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (.inl (memGen _))); exact .inr (.inr (.inl (memGen _))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) .nil)) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (.inl (memGen _)))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
  · rcases hB with rfl | rfl | rfl | rfl | rfl
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) .nil)) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (.inl (memGen _)))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (.inr (.inl (memGen _)))); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
  · rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ (some _) (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))])
        (fun g hg => by cases hg; exact gmOp _ (.cons (.gen _) (.cons (.gen _) .nil)))
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil)))) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inl (.inr (.inr (.inl (memGen _)))); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil)))) (.cons (.gen _) .nil)))
        (fun v => by fin_cases v <;> [exact .inl (.inl (memGen _)); exact .inl (.inr (.inl (memGen _))); exact .inl (.inr (.inr (.inl (memGen _)))); exact .inr (.inl (memGen _))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) .nil)) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (.inl (memGen _)))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) .nil)) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (.inl (memGen _))); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) .nil)) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (.inl (memGen _)))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) .nil)) (.cons (.gen _) .nil))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (.inl (memGen _))); exact .inr (.inr (.inl (memGen _)))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (memGen _))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil)))) (.cons (.gen _) (.cons (.gen _) .nil))))))
        (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (.inr (.inr (.inl (memGen _)))))); exact .inr (.inr (.inr (.inl (memGen _)))); exact .inr (.inr (.inr (.inr (.inl (memGen _)))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) .nil)) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (.inl (.inl (memGen _)))); exact .inr (.inl (.inl (.inr (.inl (memGen _))))); exact .inr (.inr (.inl (memGen _))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (gmOp _ (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) .nil)) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (.inl (.inl (memGen _)))); exact .inr (.inl (.inl (.inr (.inl (memGen _))))); exact .inr (.inr (.inl (memGen _))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (gmOp _ (.cons (.gen _) .nil)) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (.inl (memGen _))); exact .inr (.inr (.inl (memGen _))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) .nil)) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (.inl (memGen _)))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (.inl (memGen _))); exact .inr (.inl (.inr (.inl (memGen _)))); exact .inr (.inr (.inl (memGen _))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (.inl (memGen _)))); exact .inr (.inr (.inl (.inr (.inl (memGen _))))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inl (.inl (memGen _))); exact .inr (.inl (.inr (.inl (memGen _)))); exact .inr (.inr (.inl (memGen _))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
    · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (gmOp _ .nil) (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil)))))
        (fun v => by fin_cases v <;> [exact .inr (.inr (.inl (.inl (memGen _)))); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (.inr (.inl (memGen _))))); exact .inr (.inr (.inr (.inl (memGen _))))]) (fun _ h => nomatch h)
  · refine mkSingleTokenRule_wf _ _ none (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (gmOp _ (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil)))) (.cons (.gen _) (.cons (.gen _) .nil))))))
      (fun v => by fin_cases v <;> [exact .inl (memGen _); exact .inr (.inl (memGen _)); exact .inr (.inr (.inl (.inl (memGen _)))); exact .inr (.inr (.inl (.inr (.inl (memGen _))))); exact .inr (.inr (.inl (.inr (.inr (.inl (memGen _)))))); exact .inr (.inr (.inr (.inl (memGen _)))); exact .inr (.inr (.inr (.inr (.inl (memGen _)))))]) (fun _ h => nomatch h)
  · rcases hE with rfl | rfl
    · exact ruleDescendOp_wf o idx
    · exact ruleReturnOp_wf o idx

/-- **Well-Formedness Theorem (`compileSmallStep_wf`)**:
EVERY rule in `compileSmallStepList T` satisfies `GuardedWellFormedRule SmallSrt.atom`,
giving full `GuardedBridge` forward and backward bisimulation on real `RuleSyntax.Transition`. -/
theorem compileSmallStep_wf [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) :
    ∀ r ∈ compileSmallStepList T, GuardedWellFormedRule SmallSrt.atom r := by
  intro r hr
  simp only [compileSmallStepList, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((hBase | ⟨e, _, rfl | rfl⟩) | ⟨inf, _, rfl⟩) | ⟨rw, _, rfl⟩
  · exact baseSmallStepRules_wf r hBase
  · exact ruleEqFwd_wf e
  · exact ruleEqRev_wf e
  · exact ruleInf_wf inf
  · exact ruleRw_wf rw

end MachineRules

/-! ### Part 2D: Exact Soundness, Completeness, and Bidirectional Adequacy on `RuleSyntax.Transition` -/

section MachineAdequacy

variable {F : FOSig} {Judg : Type}

local notation "TS" => SmallStepSig F Judg

/-- Decoded mode tag of `SmallStepSig`. -/
inductive SSMode : Type where
  | mEq | mRw | mNorm
  deriving DecidableEq

/-- Total decoder for `.mode` terms at `Γ0`. -/
def decodeMode : Term TS Γ0 .mode → SSMode
  | .var (.succ w) => nomatch w
  | .op .mEq .nil => .mEq
  | .op .mRw .nil => .mRw
  | .op .mNorm .nil => .mNorm

/-- Signal delivered to a CPS continuation `k : Term TS Γ0 .cont`. -/
inductive ContSignal (F : FOSig) (Judg : Type) : Type where
  | done (H : SSHyps F Judg)
  | val (r : Option F.Srt) (v : Term (envSig F.toSignature) [none] r) (H : SSHyps F Judg)
  | ret (m : SSMode) (r : Option F.Srt) (v : Term (envSig F.toSignature) [none] r) (H : SSHyps F Judg)

/-- Sort-transport helper for `Term (envSig F.toSignature) [none]`. -/
def castEnvVal {r r' : Option F.Srt} (h : r = r')
    (v : Term (envSig F.toSignature) [none] r) : Term (envSig F.toSignature) [none] r' :=
  h ▸ v

/-- Semantic continuation validity (`ContOk`), defined by strict structural measure
`termNodes k`: holds iff delivering `sig` to continuation `k` genuinely justifies reaching
`aDone kHalt _` under `SSDerives T BG`. -/
def ContOk (T : SmallStepTheory F Judg) (BG : SSBg F Judg)
    (k : Term TS Γ0 .cont) (sig : ContSignal F Judg) : Prop :=
  match k with
  | .var (.succ w) => nomatch w
  | .op .kHalt .nil =>
      match sig with
      | .done _ => True
      | _ => False
  | .op .kThen (.cons g (.cons k' .nil)) =>
      match sig with
      | .done H => SSDerives T BG H (.goal (decodeGoal g)) ∧ ContOk T BG k' (.done H)
      | _ => False
  | .op .kPopHyp (.cons oldH (.cons k' .nil)) =>
      match sig with
      | .done _ => ContOk T BG k' (.done (decodeHyps oldH))
      | _ => False
  | .op (.kEmitRet s) (.cons m (.cons res (.cons k' .nil))) =>
      match sig with
      | .done H => ContOk T BG k' (.ret (decodeMode m) (some s) (unembedVal res) H)
      | _ => False
  | .op (.kCheckVal r') (.cons exp (.cons k' .nil)) =>
      match sig with
      | .val r v H => ∃ hEq : r = r', castEnvVal hEq v = unembedVal exp ∧ ContOk T BG k' (.done H)
      | _ => False
  | .op (.kExLoop s) (.cons k' .nil) =>
      match sig with
      | .ret .mEq r v H =>
          ∃ hEq : r = some s, ∃ v',
            SSDerives T BG H (.goal (.eq s (castEnvVal hEq v) v')) ∧
            ContOk T BG k' (.val (some s) v' H)
      | _ => False
  | .op (.kStepRw s) (.cons k' .nil) =>
      match sig with
      | .val r v H =>
          ∃ hEq : r = some s, ∃ u₂ t₂,
            SSDerives T BG H (.rwStep s (castEnvVal hEq v) u₂) ∧
            SSDerives T BG H (.goal (.eq s u₂ t₂)) ∧
            ContOk T BG k' (.val (some s) t₂ H)
      | _ => False
  | .op (.kStepPost s) (.cons k' .nil) =>
      match sig with
      | .ret .mRw r v H =>
          ∃ hEq : r = some s, ∃ t₂,
            SSDerives T BG H (.goal (.eq s (castEnvVal hEq v) t₂)) ∧
            ContOk T BG k' (.val (some s) t₂ H)
      | _ => False
  | .op (.kReachLoop s) (.cons k' .nil) =>
      match sig with
      | .val r v H =>
          ∃ hEq : r = some s, ∃ t',
            SSDerives T BG H (.goal (.reach s (castEnvVal hEq v) t')) ∧
            ContOk T BG k' (.val (some s) t' H)
      | _ => False
  | .op (.kNormLoop r') (.cons k' .nil) =>
      match sig with
      | .ret .mNorm r v H =>
          ∃ hEq : r = r', ∃ v',
            NormSteps F (castEnvVal hEq v) v' ∧
            ContOk T BG k' (.val r' v' H)
      | _ => False
  | .op (@SmallOp.kOp _ _ s o idx) (.cons k' sibs) =>
      match sig with
      | .ret m r v H =>
          ∃ hEq : r = some (F.arity o)[idx],
            ContOk T BG k' (.ret m (some s)
              (Term.op (S := envSig F.toSignature) (EnvOp.obj (S := F.toSignature) o)
                (plugEnvArgs idx (castEnvVal hEq v) (unembedArgs sibs))) H)
      | _ => False
  | .op (.kFVar s) (.cons k' .nil) =>
      match sig with
      | .ret .mNorm r v H =>
          ∃ hEq : r = none,
            ContOk T BG k' (.ret .mNorm (some s)
              (Term.op (S := envSig F.toSignature) (s := some s) (EnvOp.fVar (S := F.toSignature) s)
                (Args.cons (bs := []) (castEnvVal hEq v) .nil)) H)
      | _ => False
  | .op .kFParent (.cons k' .nil) =>
      match sig with
      | .ret .mNorm r v H =>
          ∃ hEq : r = none,
            ContOk T BG k' (.ret .mNorm none
              (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fParent (S := F.toSignature))
                (Args.cons (bs := []) (castEnvVal hEq v) .nil)) H)
      | _ => False
  | .op (.kFPairL s) (.cons x (.cons k' .nil)) =>
      match sig with
      | .ret .mNorm r v H =>
          ∃ hEq : r = none,
            ContOk T BG k' (.ret .mNorm none
              (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
                (Args.cons (bs := []) (castEnvVal hEq v) (Args.cons (bs := []) (unembedVal x) .nil))) H)
      | _ => False
  | .op (.kFPairR s) (.cons e (.cons k' .nil)) =>
      match sig with
      | .ret .mNorm r v H =>
          ∃ hEq : r = some s,
            ContOk T BG k' (.ret .mNorm none
              (Term.op (S := envSig F.toSignature) (s := none) (EnvOp.fPair (S := F.toSignature) s)
                (Args.cons (bs := []) (unembedVal e) (Args.cons (bs := []) (castEnvVal hEq v) .nil))) H)
      | _ => False
termination_by termNodes k
decreasing_by all_goals (simp only [termNodes, argsNodes]; omega)

/-- Semantic soundness invariant on an active atom of `SmallStepSig`. -/
def AtomReaches (T : SmallStepTheory F Judg) (BG : SSBg F Judg)
    (a : Term TS Γ0 .atom) : Prop :=
  match a with
  | .var (.succ w) => nomatch w
  | .op (.aBgFact _) _ => False
  | .op .aDone (.cons k (.cons h .nil)) =>
      ContOk T BG k (.done (decodeHyps h))
  | .op (.aVal r) (.cons v (.cons k (.cons h .nil))) =>
      ContOk T BG k (.val r (unembedVal v) (decodeHyps h))
  | .op (.aRet r) (.cons m (.cons v (.cons k (.cons h .nil)))) =>
      ContOk T BG k (.ret (decodeMode m) r (unembedVal v) (decodeHyps h))
  | .op (.aFocus r) (.cons m (.cons v (.cons k (.cons h .nil)))) =>
      match decodeMode m, r with
      | .mEq, some s =>
          ∃ v', SSDerives T BG (decodeHyps h) (.eqStep s (unembedVal v) v') ∧
            ContOk T BG k (.ret .mEq (some s) v' (decodeHyps h))
      | .mRw, some s =>
          ∃ v', SSDerives T BG (decodeHyps h) (.rwStep s (unembedVal v) v') ∧
            ContOk T BG k (.ret .mRw (some s) v' (decodeHyps h))
      | .mNorm, r =>
          ∃ v', NormStep1 F (unembedVal v) v' ∧
            ContOk T BG k (.ret .mNorm r v' (decodeHyps h))
      | _, none => False
  | .op (.aExchange s) (.cons v (.cons k (.cons h .nil))) =>
      ∃ v', SSDerives T BG (decodeHyps h) (.goal (.eq s (unembedVal v) v')) ∧
        ContOk T BG k (.val (some s) v' (decodeHyps h))
  | .op (.aStep s) (.cons v (.cons k (.cons h .nil))) =>
      ∃ v', SSDerives T BG (decodeHyps h) (.goal (.step s (unembedVal v) v')) ∧
        ContOk T BG k (.val (some s) v' (decodeHyps h))
  | .op (.aReach s) (.cons v (.cons k (.cons h .nil))) =>
      ∃ v', SSDerives T BG (decodeHyps h) (.goal (.reach s (unembedVal v) v')) ∧
        ContOk T BG k (.val (some s) v' (decodeHyps h))
  | .op (.aNorm r) (.cons v (.cons k (.cons h .nil))) =>
      ∃ v', NormSteps F (unembedVal v) v' ∧
        ContOk T BG k (.val r v' (decodeHyps h))
  | .op .aEval (.cons g (.cons k (.cons h .nil))) =>
      SSDerives T BG (decodeHyps h) (.goal (decodeGoal g)) ∧
        ContOk T BG k (.done (decodeHyps h))
  | .op (.aJudg s) (.cons j (.cons v (.cons k (.cons h .nil)))) =>
      SSDerives T BG (decodeHyps h) (.goal (.judg (decodeJudg j) s (unembedVal v))) ∧
        ContOk T BG k (.done (decodeHyps h))
  | .op (.aHypLookup s) (.cons j (.cons v (.cons cursor (.cons k (.cons fullH .nil))))) =>
      ((⟨decodeJudg j, s, unembedVal v⟩ :
          Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s) ∈ decodeHyps cursor) ∧
        ContOk T BG k (.done (decodeHyps fullH))

private theorem contOk_pushGoalsGround_iff (T : SmallStepTheory F Judg) (BG : SSBg F Judg)
    (gs : List (SSGoal F Judg)) (k : Term TS Γ0 .cont) (H : SSHyps F Judg) :
    ContOk T BG (pushGoalsGround gs k) (.done H) ↔
      (∀ g ∈ gs, SSDerives T BG H (.goal g)) ∧ ContOk T BG k (.done H) := by
  induction gs with
  | nil =>
      simp [pushGoalsGround]
  | cons g rest ih =>
      simp only [pushGoalsGround, ContOk, decodeGoal_encodeGoal, ih, List.mem_cons,
        forall_eq_or_imp, and_assoc]

/-- Eliminating one single-token rule step on a bag `{⟨Γ0, a⟩} + encodeBg BG`. -/
private theorem singleToken_step_elim {G : Frame TS}
    {lhsAtom rhsAtom : Term (signature TS G.arity) Γ0 .atom}
    {absentGuard : Option (Term (signature TS G.arity) Γ0 .atom)}
    (hCover : ∀ v : G.Names, MentionsMeta v lhsAtom)
    (hLhsActive : ∀ vals, IsActiveAtom ⟨Γ0, evalRuleTerm vals lhsAtom⟩)
    {BG : SSBg F Judg} {a : Term TS Γ0 .atom}
    {taken read made : List (ScopedAtom TS .atom)} {M' : Multiset (ScopedAtom TS .atom)}
    {dec : DecidableEq (ScopedAtom TS .atom)}
    (hFires : GuardedGroundFires SmallSrt.atom
      (mkSingleTokenRule lhsAtom rhsAtom absentGuard)
      ({⟨Γ0, a⟩} + encodeBg BG) taken read made)
    (hLe : Multiset.ofList taken + Multiset.ofList read ≤ {⟨Γ0, a⟩} + encodeBg BG)
    (hEq : M' = @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ dec))
        ({⟨Γ0, a⟩} + encodeBg BG) (Multiset.ofList taken) + Multiset.ofList made) :
    ∃ vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2,
      a = evalRuleTerm vals lhsAtom ∧
      M' = {⟨Γ0, evalRuleTerm vals rhsAtom⟩} + encodeBg BG ∧
      (∀ g, absentGuard = some g → ⟨Γ0, evalRuleTerm vals g⟩ ∉ encodeBg BG) := by
  let _ := dec
  obtain ⟨vals, rfl, rfl, rfl, hAbs⟩ :=
    (guardedGroundFires_mkSingleTokenRule_iff lhsAtom rhsAtom absentGuard hCover _ _ _ _).mp hFires
  have hMem : (⟨Γ0, evalRuleTerm vals lhsAtom⟩ : ScopedAtom TS .atom) ∈
      {⟨Γ0, a⟩} + encodeBg BG := by
    have hLe' : ({⟨Γ0, evalRuleTerm vals lhsAtom⟩} : Multiset (ScopedAtom TS .atom)) ≤
        {⟨Γ0, a⟩} + encodeBg BG := by simpa using hLe
    exact Multiset.mem_of_le hLe' (Multiset.mem_singleton_self _)
  rcases Multiset.mem_add.mp hMem with hHead | hInBg
  · have hEqScoped : (⟨Γ0, evalRuleTerm vals lhsAtom⟩ : ScopedAtom TS .atom) = ⟨Γ0, a⟩ :=
      Multiset.mem_singleton.mp hHead
    have hEqA : evalRuleTerm vals lhsAtom = a := eq_of_heq (Sigma.mk.inj hEqScoped).2
    refine ⟨vals, hEqA.symm, ?_, fun g hg hMemBg => hAbs g hg (Multiset.mem_add.mpr (.inr hMemBg))⟩
    rw [hEq, ← hEqA]
    change (({⟨Γ0, evalRuleTerm vals lhsAtom⟩} + encodeBg BG) -
        {⟨Γ0, evalRuleTerm vals lhsAtom⟩}) + {⟨Γ0, evalRuleTerm vals rhsAtom⟩} =
      {⟨Γ0, evalRuleTerm vals rhsAtom⟩} + encodeBg BG
    rw [add_tsub_cancel_left, add_comm]
  · exact False.elim ((hLhsActive vals).2 (isBgAtom_of_mem_encodeBg hInBg))

/-- Introducing a concrete `GuardedIndexedStep` for any `mkSingleTokenRule` at index `i`. -/
theorem singleToken_step_intro {G : Frame TS}
    {lhsAtom rhsAtom : Term (signature TS G.arity) Γ0 .atom}
    {absentGuard : Option (Term (signature TS G.arity) Γ0 .atom)}
    (hCover : ∀ v : G.Names, MentionsMeta v lhsAtom)
    {BG : SSBg F Judg} {rules : List (Rule (Terms TS))} (i : Fin rules.length)
    (hRuleAt : rules[i] = mkSingleTokenRule lhsAtom rhsAtom absentGuard)
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2)
    (hAbs : ∀ g, absentGuard = some g →
      (⟨Γ0, evalRuleTerm vals g⟩ : ScopedAtom TS .atom) ≠ ⟨Γ0, evalRuleTerm vals lhsAtom⟩ ∧
      (⟨Γ0, evalRuleTerm vals g⟩ : ScopedAtom TS .atom) ∉ encodeBg BG) :
    GuardedIndexedStep SmallSrt.atom rules i
      ({⟨Γ0, evalRuleTerm vals lhsAtom⟩} + encodeBg BG)
      ({⟨Γ0, evalRuleTerm vals rhsAtom⟩} + encodeBg BG) := by
  refine ⟨[⟨Γ0, evalRuleTerm vals lhsAtom⟩], [], [⟨Γ0, evalRuleTerm vals rhsAtom⟩], ?_, ?_, ?_⟩
  · rw [hRuleAt]
    exact (guardedGroundFires_mkSingleTokenRule_iff lhsAtom rhsAtom absentGuard hCover _ _ _ _).mpr
      ⟨vals, rfl, rfl, rfl, fun g hg hMem => by
        rcases Multiset.mem_add.mp hMem with h1 | h2
        · exact (hAbs g hg).1 (Multiset.mem_singleton.mp h1)
        · exact (hAbs g hg).2 h2⟩
  · simp
  · have hSub : ∀ {α : Type} {dec : DecidableEq α} (x y z : Multiset α),
        @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ dec)) (x + y) x + z = z + y := by
      intro α dec x y z
      let _ := dec
      rw [add_tsub_cancel_left, add_comm]
    rw [Multiset.coe_singleton, Multiset.coe_singleton]
    exact (hSub _ _ _).symm

private theorem unincludeTerm_includeTerm_empty {Γ : Ctx TS} {s : SmallSrt F.Srt}
    (t : Term TS Γ s) : unincludeTerm (Rigid.includeTerm Empty.elim t) = t :=
  unincludeTerm_includeTerm t

private theorem isActive_of_ne_bg {o : SmallOp F Judg .atom}
    (args : Args TS (smallArity o) Γ0) (hNe : ∀ s, o ≠ .aBgFact s) :
    IsActiveAtom ⟨Γ0, Term.op (S := TS) o args⟩ := by
  refine ⟨rfl, ?_⟩
  rintro ⟨s, _, _, hEq⟩
  have hOp := (Term.op.inj (eq_of_heq (Sigma.mk.inj hEq).2)).1
  exact hNe s hOp

/-- Single-step backward soundness for base machine rules (Groups A–B). -/
private theorem step_preserves_atomReaches_AB [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg)
    {a : Term TS Γ0 .atom} {M' : Multiset (ScopedAtom TS .atom)}
    {r : Rule (Terms TS)} {taken read made : List (ScopedAtom TS .atom)}
    (hr : r ∈ (let srts := (Finset.univ : Finset F.Srt).toList
      let optSrts : List (Option F.Srt) := none :: srts.map some
      [ ruleDoneThen, ruleDonePopHyp, ruleFrameParentClosed,
        ruleDescendFParent, ruleReturnFParent ] ++
      (optSrts.flatMap fun opt =>
        [ ruleEvalNorm opt, ruleNormStay opt, ruleNormStep opt, ruleNormLoop opt, ruleCheckVal opt ])))
    {dec : DecidableEq (ScopedAtom TS .atom)}
    (hFires : GuardedGroundFires SmallSrt.atom r ({⟨Γ0, a⟩} + encodeBg BG) taken read made)
    (hLe : Multiset.ofList taken + Multiset.ofList read ≤ {⟨Γ0, a⟩} + encodeBg BG)
    (hEq : M' = @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ dec))
        ({⟨Γ0, a⟩} + encodeBg BG) (Multiset.ofList taken) + Multiset.ofList made) :
    ∃ a' : Term TS Γ0 .atom,
      M' = {⟨Γ0, a'⟩} + encodeBg BG ∧
      (AtomReaches T BG a' → AtomReaches T BG a) := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hA | ⟨opt, _, hB⟩
  · -- Group A (5 core rules)
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · -- ruleDoneThen
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches, ContOk] at hB ⊢; exact hB⟩
    · -- ruleDonePopHyp
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches, ContOk] at hB ⊢; exact hB⟩
    · -- ruleFrameParentClosed
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches, decodeMode, unembedVal] at hB ⊢
        exact ⟨_, .parentClosed, hB⟩⟩
    · -- ruleDescendFParent
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches, ContOk, decodeMode, unembedVal] at hB ⊢
        obtain ⟨e', hStep1, _, hCont⟩ := hB
        exact ⟨_, .congFParent hStep1, hCont⟩⟩
    · -- ruleReturnFParent
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches, ContOk, decodeMode, unembedVal] at hB ⊢
        exact ⟨trivial, hB⟩⟩
  · -- Group B (5 option-sort rules)
    rcases hB with rfl | rfl | rfl | rfl | rfl
    · -- ruleEvalNorm
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches, ContOk, decodeGoal] at hB ⊢
        obtain ⟨v', hNorm, _, rfl, hDone⟩ := hB
        exact ⟨ssDerives_norm_of_normSteps hNorm, hDone⟩⟩
    · -- ruleNormStay
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches] at hB ⊢
        exact ⟨_, .refl, hB⟩⟩
    · -- ruleNormStep
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches, ContOk, decodeMode] at hB ⊢
        obtain ⟨v₁, hSt, _, v₂, hRest, hVal⟩ := hB
        exact ⟨v₂, .head hSt hRest, hVal⟩⟩
    · -- ruleNormLoop
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches, ContOk, decodeMode] at hB ⊢
        exact ⟨trivial, hB⟩⟩
    · -- ruleCheckVal
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
            exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          AtomReaches, ContOk] at hB ⊢
        exact ⟨trivial, rfl, hB⟩⟩

/-- Single-step backward soundness for object-sort rules (Group C, Part 1). -/
private theorem step_preserves_atomReaches_C1
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg) (s : F.Srt)
    {a : Term TS Γ0 .atom} {M' : Multiset (ScopedAtom TS .atom)}
    {r : Rule (Terms TS)} {taken read made : List (ScopedAtom TS .atom)}
    (hC1 : r ∈ [ ruleEvalEq (F := F) (Judg := Judg) s, ruleEvalStep s, ruleEvalReach s,
      ruleEvalJudg s, ruleEvalAbsent s, ruleEvalWithHyp s, ruleDoneEmitRet s,
      ruleExStay s, ruleExStep s, ruleExLoop s ])
    {dec : DecidableEq (ScopedAtom TS .atom)}
    (hFires : GuardedGroundFires SmallSrt.atom r ({⟨Γ0, a⟩} + encodeBg BG) taken read made)
    (hLe : Multiset.ofList taken + Multiset.ofList read ≤ {⟨Γ0, a⟩} + encodeBg BG)
    (hEq : M' = @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ dec))
        ({⟨Γ0, a⟩} + encodeBg BG) (Multiset.ofList taken) + Multiset.ofList made) :
    ∃ a' : Term TS Γ0 .atom,
      M' = {⟨Γ0, a'⟩} + encodeBg BG ∧
      (AtomReaches T BG a' → AtomReaches T BG a) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC1
  rcases hC1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- ruleEvalEq
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeGoal] at hB ⊢
      obtain ⟨v', hEqD, _, rfl, hDone⟩ := hB
      exact ⟨hEqD, hDone⟩⟩
  · -- ruleEvalStep
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeGoal] at hB ⊢
      obtain ⟨v', hStD, _, rfl, hDone⟩ := hB
      exact ⟨hStD, hDone⟩⟩
  · -- ruleEvalReach
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeGoal] at hB ⊢
      obtain ⟨v', hRcD, _, rfl, hDone⟩ := hB
      exact ⟨hRcD, hDone⟩⟩
  · -- ruleEvalJudg
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, decodeGoal] at hB ⊢; exact hB⟩
  · -- ruleEvalAbsent (genuine `Check.predicate .none (aBgFact s $j $t)`!)
    obtain ⟨vals, rfl, hM', hNotBg⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, decodeGoal] at hB ⊢
      refine ⟨.absent ?_, hB⟩
      intro hMemBg
      have hMapped : bgFactAtom ⟨decodeJudg (vals ⟨0, by simp⟩), s, unembedVal (vals ⟨1, by simp⟩)⟩ ∈ encodeBg BG :=
        Multiset.mem_map_of_mem bgFactAtom hMemBg
      have hEqAtom : bgFactAtom ⟨decodeJudg (vals ⟨0, by simp⟩), s, unembedVal (vals ⟨1, by simp⟩)⟩ =
          ⟨Γ0, evalRuleTerm vals (sop (.aBgFact s)
            (.cons (sv ⟨0, by simp⟩) (.cons (sv ⟨1, by simp⟩) .nil)))⟩ := by
        simp only [bgFactAtom, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
          evalRuleTerm_gen, encodeJudg_decodeJudg, embedVal_unembedVal]
      exact hNotBg _ rfl (hEqAtom ▸ hMapped)⟩
  · -- ruleEvalWithHyp
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeGoal, decodeHyps] at hB ⊢
      exact ⟨.withHyp hB.1, hB.2⟩⟩
  · -- ruleDoneEmitRet
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk] at hB ⊢; exact hB⟩
  · -- ruleExStay
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches] at hB ⊢
      exact ⟨_, .eqRefl _, hB⟩⟩
  · -- ruleExStep
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode] at hB ⊢
      obtain ⟨v₁, hSt, _, v₂, hRest, hVal⟩ := hB
      exact ⟨v₂, .eqTrans hSt hRest, hVal⟩⟩
  · -- ruleExLoop
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode] at hB ⊢
      exact ⟨trivial, hB⟩⟩

/-- Single-step backward soundness for object-sort rules (Group C, Part 2). -/
private theorem step_preserves_atomReaches_C2
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg) (s : F.Srt)
    {a : Term TS Γ0 .atom} {M' : Multiset (ScopedAtom TS .atom)}
    {r : Rule (Terms TS)} {taken read made : List (ScopedAtom TS .atom)}
    (hC2 : r ∈ [ ruleStepStart (F := F) (Judg := Judg) s, ruleStepMid s, ruleStepPost s,
      ruleReachDone s, ruleReachStep s, ruleReachLoop s, ruleHypStart s, ruleHypHit s,
      ruleFrameParentPair s, ruleFrameVarPair s, ruleDescendFVar s, ruleReturnFVar s,
      ruleDescendFPairL s, ruleReturnFPairL s, ruleDescendFPairR s, ruleReturnFPairR s ])
    {dec : DecidableEq (ScopedAtom TS .atom)}
    (hFires : GuardedGroundFires SmallSrt.atom r ({⟨Γ0, a⟩} + encodeBg BG) taken read made)
    (hLe : Multiset.ofList taken + Multiset.ofList read ≤ {⟨Γ0, a⟩} + encodeBg BG)
    (hEq : M' = @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ dec))
        ({⟨Γ0, a⟩} + encodeBg BG) (Multiset.ofList taken) + Multiset.ofList made) :
    ∃ a' : Term TS Γ0 .atom,
      M' = {⟨Γ0, a'⟩} + encodeBg BG ∧
      (AtomReaches T BG a' → AtomReaches T BG a) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC2
  rcases hC2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- ruleStepStart
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk] at hB ⊢
      obtain ⟨u₁, hEq1, _, u₂, t₂, hRw, hEq2, hVal⟩ := hB
      exact ⟨t₂, .stepMod hEq1 hRw hEq2, hVal⟩⟩
  · -- ruleStepMid
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
          exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode] at hB ⊢
      obtain ⟨u₂, hRw, _, t₂, hEq2, hVal⟩ := hB
      exact ⟨trivial, u₂, t₂, hRw, hEq2, hVal⟩⟩
  · -- ruleStepPost
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode] at hB ⊢
      exact ⟨trivial, hB⟩⟩
  · -- ruleReachDone
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches] at hB ⊢
      exact ⟨_, .reachRefl _, hB⟩⟩
  · -- ruleReachStep
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk] at hB ⊢
      obtain ⟨u, hSt, _, t', hRc, hVal⟩ := hB
      exact ⟨t', .reachStep hSt hRc, hVal⟩⟩
  · -- ruleReachLoop
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
          exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk] at hB ⊢
      exact ⟨trivial, hB⟩⟩
  · -- ruleHypStart
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches] at hB ⊢
      exact ⟨.hyp hB.1, hB.2⟩⟩
  · -- ruleHypHit
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, decodeHyps] at hB ⊢
      exact ⟨List.mem_cons_self, hB⟩⟩
  · -- ruleFrameParentPair
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inl (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inl (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, decodeMode, unembedVal] at hB ⊢
      exact ⟨_, .parentPair _ _, hB⟩⟩
  · -- ruleFrameVarPair
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inl (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inl (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, decodeMode, unembedVal] at hB ⊢
      exact ⟨_, .varPair _ _, hB⟩⟩
  · -- ruleDescendFVar
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode, unembedVal] at hB ⊢
      obtain ⟨e', hSt, _, hCont⟩ := hB
      exact ⟨_, .congFVar hSt, hCont⟩⟩
  · -- ruleReturnFVar
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode, unembedVal] at hB ⊢
      exact ⟨trivial, hB⟩⟩
  · -- ruleDescendFPairL
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode, unembedVal] at hB ⊢
      obtain ⟨e', hSt, _, hCont⟩ := hB
      exact ⟨_, .congFPairL _ hSt, hCont⟩⟩
  · -- ruleReturnFPairL
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode, unembedVal] at hB ⊢
      exact ⟨trivial, hB⟩⟩
  · -- ruleDescendFPairR
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode, unembedVal] at hB ⊢
      obtain ⟨x', hSt, _, hCont⟩ := hB
      exact ⟨_, .congFPairR _ hSt, hCont⟩⟩
  · -- ruleReturnFPairR
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
          exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        AtomReaches, ContOk, decodeMode, unembedVal] at hB ⊢
      exact ⟨trivial, hB⟩⟩

/-- Single-step backward soundness for `ruleHypSkip` (Group D). -/
private theorem step_preserves_atomReaches_D
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg) (s s' : F.Srt)
    {a : Term TS Γ0 .atom} {M' : Multiset (ScopedAtom TS .atom)}
    {taken read made : List (ScopedAtom TS .atom)}
    {dec : DecidableEq (ScopedAtom TS .atom)}
    (hFires : GuardedGroundFires SmallSrt.atom (ruleHypSkip s s') ({⟨Γ0, a⟩} + encodeBg BG) taken read made)
    (hLe : Multiset.ofList taken + Multiset.ofList read ≤ {⟨Γ0, a⟩} + encodeBg BG)
    (hEq : M' = @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ dec))
        ({⟨Γ0, a⟩} + encodeBg BG) (Multiset.ofList taken) + Multiset.ofList made) :
    ∃ a' : Term TS Γ0 .atom,
      M' = {⟨Γ0, a'⟩} + encodeBg BG ∧
      (AtomReaches T BG a' → AtomReaches T BG a) := by
  obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
    (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
        exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
        exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
        exact .inr (.inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
        exact .inr (.inr (.inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))));
        exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
        exact .inr (.inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))))])
    (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
  exact ⟨_, hM', fun hB => by
    simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
      AtomReaches, decodeHyps] at hB ⊢
    exact ⟨List.mem_cons_of_mem _ hB.1, hB.2⟩⟩

/-- Single-step backward soundness for zipper congruence and theory rules (Groups E–F). -/
private theorem step_preserves_atomReaches_ext [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg)
    {a : Term TS Γ0 .atom} {M' : Multiset (ScopedAtom TS .atom)}
    {r : Rule (Terms TS)} {taken read made : List (ScopedAtom TS .atom)}
    (hr : r ∈ (((Finset.univ : Finset F.Srt).toList.flatMap fun s =>
        (Finset.univ : Finset (F.Op s)).toList.flatMap fun o =>
          (List.finRange (F.arity o).length).flatMap fun idx =>
            [ ruleDescendOp o idx, ruleReturnOp o idx ]) ++
      (T.equations.flatMap fun e => [ruleEqFwd e, ruleEqRev e]) ++
      (T.inferences.map ruleInf) ++
      (T.rewrites.map ruleRw)))
    {dec : DecidableEq (ScopedAtom TS .atom)}
    (hFires : GuardedGroundFires SmallSrt.atom r ({⟨Γ0, a⟩} + encodeBg BG) taken read made)
    (hLe : Multiset.ofList taken + Multiset.ofList read ≤ {⟨Γ0, a⟩} + encodeBg BG)
    (hEq : M' = @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ dec))
        ({⟨Γ0, a⟩} + encodeBg BG) (Multiset.ofList taken) + Multiset.ofList made) :
    ∃ a' : Term TS Γ0 .atom,
      M' = {⟨Γ0, a'⟩} + encodeBg BG ∧
      (AtomReaches T BG a' → AtomReaches T BG a) := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((⟨s, _, o, _, idx, _, hE⟩ | ⟨e, he, hEqDir⟩) | ⟨inf, hinf, rfl⟩) | ⟨rwR, hrw, rfl⟩
  · -- Group E: ruleDescendOp / ruleReturnOp
    rcases hE with rfl | rfl
    · -- ruleDescendOp
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; cases v with
          | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
          | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
          | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
          | arg i => exact .inr (.inl (buildSmallArgs_mentions (G := opFrame o) (F.arity o) _
              (OpSlot.arg i) i ((mentionsMeta_generator_iff _ _).mpr rfl))))
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      refine ⟨_, hM', fun hB => ?_⟩
      let allG := evalRuleArgs vals (buildSmallArgs (G := opFrame o) (F.arity o)
        (fun i => generator (opFrame o).arity (.arg i)))
      have hSp := evalRuleArgs_splitSmallArgs vals idx
        (buildSmallArgs (G := opFrame o) (F.arity o) (fun i => generator (opFrame o).arity (.arg i)))
      have hPlug : unembedArgs allG =
          plugEnvArgs idx (unembedVal (splitGroundArgs idx allG).1)
            (unembedArgs (splitGroundArgs idx allG).2) := by
        rw [← unembedArgs_plugGroundArgs, plugGroundArgs_splitGroundArgs]
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
        AtomReaches, ContOk] at hB ⊢
      rw [hSp.1, hSp.2] at hB
      simp only [evalRuleTerm, mkSSAssign, instantiate_generator,
        unincludeTerm_includeTerm_empty] at hB ⊢
      cases hm : decodeMode (vals .mode) <;> simp only [hm, unembedVal] at hB ⊢
      · obtain ⟨u', hSt, _, hCont⟩ := hB
        change ∃ v', SSDerives T BG (decodeHyps (vals .hyps))
            (.eqStep s (Term.op (S := envSig F.toSignature) (.obj o) (unembedArgs allG)) v') ∧ _
        rw [hPlug]
        exact ⟨_, .congEq o idx _ hSt, hCont⟩
      · obtain ⟨u', hSt, _, hCont⟩ := hB
        change ∃ v', SSDerives T BG (decodeHyps (vals .hyps))
            (.rwStep s (Term.op (S := envSig F.toSignature) (.obj o) (unembedArgs allG)) v') ∧ _
        rw [hPlug]
        exact ⟨_, .congRw o idx _ hSt, hCont⟩
      · obtain ⟨u', hSt, _, hCont⟩ := hB
        change ∃ v', NormStep1 F
            (Term.op (S := envSig F.toSignature) (.obj o) (unembedArgs allG)) v' ∧ _
        rw [hPlug]
        exact ⟨_, .congObj o idx _ hSt, hCont⟩
    · -- ruleReturnOp
      obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; cases v with
          | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
          | cont => exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
          | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
          | arg i =>
              have hM := buildSmallArgs_mentions (G := opFrame (Judg := Judg) o) (F.arity o)
                (fun j => generator (opFrame o).arity (.arg j)) (OpSlot.arg i) i
                ((mentionsMeta_generator_iff _ _).mpr rfl)
              rcases splitSmallArgs_mentions idx hM with h1 | h2
              · exact .inr (.inl h1)
              · exact .inr (.inr (.inl (.inr h2))))
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      refine ⟨_, hM', fun hB => ?_⟩
      let allP := buildSmallArgs (G := opFrame (Judg := Judg) o) (F.arity o)
        (fun i => generator (opFrame o).arity (.arg i))
      have hSp := evalRuleArgs_splitSmallArgs vals idx allP
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
        AtomReaches, ContOk, unembedVal] at hB ⊢
      rw [plugSmallArgs_splitSmallArgs] at hB
      simp only [evalRuleTerm, mkSSAssign, instantiate_generator,
        unincludeTerm_includeTerm_empty] at hB ⊢
      have hPlug : unembedArgs (evalRuleArgs vals allP) =
          plugEnvArgs idx (unembedVal (evalRuleTerm vals (splitSmallArgs idx allP).1))
            (unembedArgs (evalRuleArgs vals (splitSmallArgs idx allP).2)) := by
        rw [hSp.1, hSp.2, ← unembedArgs_plugGroundArgs, plugGroundArgs_splitGroundArgs]
      rw [hPlug] at hB
      exact ⟨trivial, hB⟩
  · -- Group F: ruleEqFwd / ruleEqRev
    rcases hEqDir with rfl | rfl
    · obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; cases v with
          | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
          | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
          | mvar i => exact .inr (.inl (patToRuleTerm_mentions i e.lhs (e.lhsAllMetas i))))
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
          evalRuleTerm_patToRuleTerm, evalRuleTerm_pushPremTerms, AtomReaches, decodeMode,
          unembedVal_embedVal, contOk_pushGoalsGround_iff, ContOk] at hB ⊢
        simp only [evalRuleTerm, mkSSAssign, instantiate_generator,
          unincludeTerm_includeTerm_empty] at hB ⊢
        exact ⟨_, .eqFwd he (fun i => unembedVal (vals (.mvar i)))
          (fun p hp => hB.1 _ (List.mem_map_of_mem hp)), hB.2⟩⟩
    · obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
        (by intro v; cases v with
          | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
          | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
          | mvar i => exact .inr (.inl (patToRuleTerm_mentions i e.rhs (e.rhsAllMetas i))))
        (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
      exact ⟨_, hM', fun hB => by
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
          evalRuleTerm_patToRuleTerm, evalRuleTerm_pushPremTerms, AtomReaches, decodeMode,
          unembedVal_embedVal, contOk_pushGoalsGround_iff, ContOk] at hB ⊢
        simp only [evalRuleTerm, mkSSAssign, instantiate_generator,
          unincludeTerm_includeTerm_empty] at hB ⊢
        exact ⟨_, .eqRev he (fun i => unembedVal (vals (.mvar i)))
          (fun p hp => hB.1 _ (List.mem_map_of_mem hp)), hB.2⟩⟩
  · -- Group F: ruleInf
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; cases v with
        | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
        | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
        | mvar i => exact .inr (.inl (patToRuleTerm_mentions i inf.lhs (inf.lhsAllMetas i))))
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
        evalRuleTerm_patToRuleTerm, evalRuleTerm_pushPremTerms, AtomReaches, decodeJudg,
        unembedVal_embedVal, contOk_pushGoalsGround_iff] at hB ⊢
      simp only [evalRuleTerm, mkSSAssign, instantiate_generator,
        unincludeTerm_includeTerm_empty] at hB ⊢
      exact ⟨.infRule hinf (fun i => unembedVal (vals (.mvar i)))
        (fun p hp => hB.1 _ (List.mem_map_of_mem hp)), hB.2⟩⟩
  · -- Group F: ruleRw
    obtain ⟨vals, rfl, hM', _⟩ := singleToken_step_elim
      (by intro v; cases v with
        | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
        | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
        | mvar i => exact .inr (.inl (patToRuleTerm_mentions i rwR.lhs (rwR.lhsAllMetas i))))
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    exact ⟨_, hM', fun hB => by
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
        evalRuleTerm_patToRuleTerm, evalRuleTerm_pushPremTerms, AtomReaches, decodeMode,
        unembedVal_embedVal, contOk_pushGoalsGround_iff, ContOk] at hB ⊢
      simp only [evalRuleTerm, mkSSAssign, instantiate_generator,
        unincludeTerm_includeTerm_empty] at hB ⊢
      exact ⟨_, .rwRule hrw (fun i => unembedVal (vals (.mvar i)))
        (fun p hp => hB.1 _ (List.mem_map_of_mem hp)), hB.2⟩⟩

/-- **Single-Step Backward Soundness (`step_preserves_atomReaches`)**:
Every `GuardedMultisetStep` of `Program.ofList (compileSmallStepList T)` from
`{⟨Γ0, a⟩} + encodeBg BG` preserves the single-token + immutable-`BG` invariant AND
preserves `AtomReaches T BG` backward (`AtomReaches a' → AtomReaches a`). -/
private theorem step_preserves_atomReaches [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg)
    {a : Term TS Γ0 .atom} {M' : Multiset (ScopedAtom TS .atom)}
    (hStep : GuardedMultisetStep SmallSrt.atom
      (Program.ofList (compileSmallStepList T)) ({⟨Γ0, a⟩} + encodeBg BG) M') :
    ∃ a' : Term TS Γ0 .atom,
      M' = {⟨Γ0, a'⟩} + encodeBg BG ∧
      (AtomReaches T BG a' → AtomReaches T BG a) := by
  obtain ⟨r, hrMem, taken, read, made, hFires, hLe, hEq⟩ := hStep
  have hr : r ∈ compileSmallStepList T := Program.mem_ofList.mp hrMem
  simp only [compileSmallStepList, baseSmallStepRules, List.mem_append] at hr
  rcases hr with ((((((hA | hB) | hC) | hD) | hE) | hEqs) | hInfs) | hRws
  · exact step_preserves_atomReaches_AB T BG (by simp only [List.mem_append]; exact .inl hA) hFires hLe hEq
  · exact step_preserves_atomReaches_AB T BG (by simp only [List.mem_append]; exact .inr hB) hFires hLe hEq
  · obtain ⟨s, _, hCS⟩ := List.mem_flatMap.mp hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCS
    rcases hCS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C1 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
    · exact step_preserves_atomReaches_C2 T BG s (by simp) hFires hLe hEq
  · obtain ⟨s, _, hDs⟩ := List.mem_flatMap.mp hD
    obtain ⟨s', _, rfl⟩ := List.mem_map.mp hDs
    exact step_preserves_atomReaches_D T BG s s' hFires hLe hEq
  · exact step_preserves_atomReaches_ext T BG (by simp only [List.mem_append]; exact .inl (.inl (.inl hE))) hFires hLe hEq
  · exact step_preserves_atomReaches_ext T BG (by simp only [List.mem_append]; exact .inl (.inl (.inr hEqs))) hFires hLe hEq
  · exact step_preserves_atomReaches_ext T BG (by simp only [List.mem_append]; exact .inl (.inr hInfs)) hFires hLe hEq
  · exact step_preserves_atomReaches_ext T BG (by simp only [List.mem_append]; exact .inr hRws) hFires hLe hEq

/-- Multi-step soundness on guarded multisets. -/
private theorem multiset_runs_sound [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg)
    {a : Term TS Γ0 .atom} {M' : Multiset (ScopedAtom TS .atom)}
    (hRun : Relation.ReflTransGen
      (GuardedMultisetStep SmallSrt.atom (Program.ofList (compileSmallStepList T)))
      ({⟨Γ0, a⟩} + encodeBg BG) M') :
    ∃ a' : Term TS Γ0 .atom,
      M' = {⟨Γ0, a'⟩} + encodeBg BG ∧
      (AtomReaches T BG a' → AtomReaches T BG a) := by
  generalize hM : ({⟨Γ0, a⟩} + encodeBg BG : Multiset (ScopedAtom TS .atom)) = M at hRun
  induction hRun using Relation.ReflTransGen.head_induction_on generalizing a with
  | refl => exact ⟨a, hM.symm, id⟩
  | head hStep _ ih =>
      subst hM
      obtain ⟨a₁, hM₁, hBack₁⟩ := step_preserves_atomReaches T BG hStep
      obtain ⟨a₂, hM', hBack₂⟩ := ih hM₁.symm
      exact ⟨a₂, hM', fun h => hBack₁ (hBack₂ h)⟩

private theorem singleton_add_eq_singleton_add_iff {α : Type*} {a b : α} {B : Multiset α} :
    ({a} + B : Multiset α) = {b} + B → a = b := by
  intro h
  have h1 : ({a} : Multiset α) = {b} := add_right_cancel h
  exact Multiset.singleton_inj.mp h1

/-! ### Completeness: Every Source Derivation Compiles to a Concrete `GuardedIndexedTrace` -/

private theorem exists_index_of_mem {rules : List (Rule (Terms TS))} {r : Rule (Terms TS)}
    (h : r ∈ rules) : ∃ i : Fin rules.length, rules[i] = r := by
  obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨k, hk⟩, hEq⟩

private theorem mem_base_rules [Fintype F.Srt] [∀ s, Fintype (F.Op s)] :
    let B := baseSmallStepRules F Judg
    ruleDoneThen ∈ B ∧ ruleDonePopHyp ∈ B ∧ ruleFrameParentClosed ∈ B ∧
    ruleDescendFParent ∈ B ∧ ruleReturnFParent ∈ B ∧
    (∀ r : Option F.Srt,
      ruleEvalNorm r ∈ B ∧ ruleNormStay r ∈ B ∧ ruleNormStep r ∈ B ∧
      ruleNormLoop r ∈ B ∧ ruleCheckVal r ∈ B) ∧
    (∀ s : F.Srt,
      ruleEvalEq s ∈ B ∧ ruleEvalStep s ∈ B ∧ ruleEvalReach s ∈ B ∧ ruleEvalJudg s ∈ B ∧
      ruleEvalAbsent s ∈ B ∧ ruleEvalWithHyp s ∈ B ∧ ruleDoneEmitRet s ∈ B ∧
      ruleExStay s ∈ B ∧ ruleExStep s ∈ B ∧ ruleExLoop s ∈ B ∧
      ruleStepStart s ∈ B ∧ ruleStepMid s ∈ B ∧ ruleStepPost s ∈ B ∧
      ruleReachDone s ∈ B ∧ ruleReachStep s ∈ B ∧ ruleReachLoop s ∈ B ∧
      ruleHypStart s ∈ B ∧ ruleHypHit s ∈ B ∧ ruleFrameParentPair s ∈ B ∧
      ruleFrameVarPair s ∈ B ∧ ruleDescendFVar s ∈ B ∧ ruleReturnFVar s ∈ B ∧
      ruleDescendFPairL s ∈ B ∧ ruleReturnFPairL s ∈ B ∧
      ruleDescendFPairR s ∈ B ∧ ruleReturnFPairR s ∈ B) ∧
    (∀ s s' : F.Srt, ruleHypSkip s s' ∈ B) ∧
    (∀ {s : F.Srt} (o : F.Op s) (idx : Fin (F.arity o).length),
      ruleDescendOp o idx ∈ B ∧ ruleReturnOp o idx ∈ B) := by
  refine ⟨by simp [baseSmallStepRules], by simp [baseSmallStepRules], by simp [baseSmallStepRules],
    by simp [baseSmallStepRules], by simp [baseSmallStepRules], ?_, ?_, ?_, ?_⟩
  · intro r
    have hr : r = none ∨ r ∈ (Finset.univ : Finset F.Srt).toList.map some := by
      cases r with
      | none => exact .inl rfl
      | some s => exact .inr (List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), rfl⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [baseSmallStepRules, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false]
      left; left; left; right; exact ⟨r, hr, by simp⟩
  · intro s
    have hs : s ∈ (Finset.univ : Finset F.Srt).toList := Finset.mem_toList.mpr (Finset.mem_univ s)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [baseSmallStepRules, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false]
      left; left; right; exact ⟨s, hs, by simp⟩
  · intro s s'
    simp only [baseSmallStepRules, List.mem_append, List.mem_flatMap, List.mem_map]
    left; right
    exact ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), s',
      Finset.mem_toList.mpr (Finset.mem_univ s'), rfl⟩
  · intro s o idx
    refine ⟨?_, ?_⟩ <;>
    · simp only [baseSmallStepRules, List.mem_append, List.mem_flatMap, List.mem_finRange,
        List.mem_cons, List.not_mem_nil, or_false]
      right
      exact ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), o,
        Finset.mem_toList.mpr (Finset.mem_univ o), idx, trivial, by simp⟩

/-- Helper executing a single `mkSingleTokenRule` present in `compileSmallStepList T` as a
1-step `GuardedIndexedTrace`. -/
private theorem trace_single_rule {G : Frame TS}
    {lhsAtom rhsAtom : Term (signature TS G.arity) Γ0 .atom}
    {absentGuard : Option (Term (signature TS G.arity) Γ0 .atom)}
    (hCover : ∀ v : G.Names, MentionsMeta v lhsAtom)
    {BG : SSBg F Judg} {rules : List (Rule (Terms TS))}
    (hMem : mkSingleTokenRule lhsAtom rhsAtom absentGuard ∈ rules)
    (vals : (v : G.Names) → Term TS (G.arity v).1 (G.arity v).2)
    (hAbs : ∀ g, absentGuard = some g →
      (⟨Γ0, evalRuleTerm vals g⟩ : ScopedAtom TS .atom) ≠ ⟨Γ0, evalRuleTerm vals lhsAtom⟩ ∧
      (⟨Γ0, evalRuleTerm vals g⟩ : ScopedAtom TS .atom) ∉ encodeBg BG) :
    ∃ idxs : List (Fin rules.length),
      GuardedIndexedTrace SmallSrt.atom rules
        ({⟨Γ0, evalRuleTerm vals lhsAtom⟩} + encodeBg BG)
        ({⟨Γ0, evalRuleTerm vals rhsAtom⟩} + encodeBg BG) idxs := by
  obtain ⟨i, hi⟩ := exists_index_of_mem hMem
  exact ⟨[i], guardedIndexedTrace_single (singleToken_step_intro hCover i hi vals hAbs)⟩

/-- Helper: every `NormStep1` fires a concrete `GuardedIndexedTrace` from `aFocus mNorm` to
`aRet mNorm` under `compileSmallStepList T`. -/
private theorem normStep1_complete [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg) :
    ∀ {r : Option F.Srt} {u v : Term (envSig F.toSignature) [none] r},
      NormStep1 F u v →
      ∀ (k : Term TS Γ0 .cont) (h : Term TS Γ0 .hyps),
        ∃ idxs : List (Fin (compileSmallStepList T).length),
          GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
            ({⟨Γ0, .op (.aFocus r) (.cons (.op .mNorm .nil) (.cons (embedVal u) (.cons k (.cons h .nil))))⟩} + encodeBg BG)
            ({⟨Γ0, .op (.aRet r) (.cons (.op .mNorm .nil) (.cons (embedVal v) (.cons k (.cons h .nil))))⟩} + encodeBg BG)
            idxs := by
  have hBase := mem_base_rules (F := F) (Judg := Judg)
  have toComp : ∀ r, r ∈ baseSmallStepRules F Judg → r ∈ compileSmallStepList T := fun r hr => by
    simp [compileSmallStepList, hr]
  intro r u v hStep
  induction hStep with
  | @parentPair s e x =>
      intro k h
      let vals : (v : (sFrame [.val none, .val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e
        | ⟨1, _⟩ => embedVal x
        | ⟨2, _⟩ => k
        | ⟨3, _⟩ => h
      simpa [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, embedVal, vals] using
        trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inr (.inl (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
              exact .inr (.inl (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) vals (fun _ h => nomatch h)
  | @varPair s e x =>
      intro k h
      let vals : (v : (sFrame [.val none, .val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e
        | ⟨1, _⟩ => embedVal x
        | ⟨2, _⟩ => k
        | ⟨3, _⟩ => h
      simpa [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, embedVal, vals] using
        trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inr (.inl (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
              exact .inr (.inl (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) vals (fun _ h => nomatch h)
  | parentClosed =>
      intro k h
      let vals : (v : (sFrame [.cont, .hyps]).Names) →
          Term TS ((sFrame [.cont, .hyps]).arity v).1 ((sFrame [.cont, .hyps]).arity v).2
        | ⟨0, _⟩ => k
        | ⟨1, _⟩ => h
      simpa [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, embedVal, vals] using
        trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
          (toComp _ hBase.2.2.1) vals (fun _ h => nomatch h)
  | @congFVar s e e' _ ih =>
      intro k h
      let valsD : (v : (sFrame [.val none, .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .cont, .hyps]).arity v).1 ((sFrame [.val none, .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e | ⟨1, _⟩ => k | ⟨2, _⟩ => h
      let valsR : (v : (sFrame [.val none, .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .cont, .hyps]).arity v).1 ((sFrame [.val none, .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e' | ⟨1, _⟩ => k | ⟨2, _⟩ => h
      obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) valsD (fun _ h => nomatch h)
      obtain ⟨i2, h2⟩ := ih (.op (.kFVar s) (.cons k .nil)) h
      obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) valsR (fun _ h => nomatch h)
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, valsD, valsR] at h1 h3
      rw [embedVal_fVar, embedVal_fVar]
      exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  | @congFParent e e' _ ih =>
      intro k h
      let valsD : (v : (sFrame [.val none, .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .cont, .hyps]).arity v).1 ((sFrame [.val none, .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e | ⟨1, _⟩ => k | ⟨2, _⟩ => h
      let valsR : (v : (sFrame [.val none, .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .cont, .hyps]).arity v).1 ((sFrame [.val none, .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e' | ⟨1, _⟩ => k | ⟨2, _⟩ => h
      obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (toComp _ hBase.2.2.2.1) valsD (fun _ h => nomatch h)
      obtain ⟨i2, h2⟩ := ih (.op .kFParent (.cons k .nil)) h
      obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (toComp _ hBase.2.2.2.2.1) valsR (fun _ h => nomatch h)
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, valsD, valsR] at h1 h3
      rw [embedVal_fParent, embedVal_fParent]
      exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  | @congFPairL s e e' x _ ih =>
      intro k h
      let valsD : (v : (sFrame [.val none, .val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e | ⟨1, _⟩ => embedVal x | ⟨2, _⟩ => k | ⟨3, _⟩ => h
      let valsR : (v : (sFrame [.val none, .val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e' | ⟨1, _⟩ => embedVal x | ⟨2, _⟩ => k | ⟨3, _⟩ => h
      obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) valsD (fun _ h => nomatch h)
      obtain ⟨i2, h2⟩ := ih (.op (.kFPairL s) (.cons (embedVal x) (.cons k .nil))) h
      obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) valsR (fun _ h => nomatch h)
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, valsD, valsR] at h1 h3
      rw [embedVal_fPair, embedVal_fPair]
      exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  | @congFPairR s e x x' _ ih =>
      intro k h
      let valsD : (v : (sFrame [.val none, .val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e | ⟨1, _⟩ => embedVal x | ⟨2, _⟩ => k | ⟨3, _⟩ => h
      let valsR : (v : (sFrame [.val none, .val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val none, .val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal e | ⟨1, _⟩ => embedVal x' | ⟨2, _⟩ => k | ⟨3, _⟩ => h
      obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) valsD (fun _ h => nomatch h)
      obtain ⟨i2, h2⟩ := ih (.op (.kFPairR s) (.cons (embedVal e) (.cons k .nil))) h
      obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
            exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
        (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) valsR (fun _ h => nomatch h)
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, valsD, valsR] at h1 h3
      rw [embedVal_fPair, embedVal_fPair]
      exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  | @congObj s o idx u u' sibs _ ih =>
      intro k h
      let args₁ := embedArgs (Judg := Judg) (plugEnvArgs idx u sibs)
      let args₂ := embedArgs (Judg := Judg) (plugEnvArgs idx u' sibs)
      obtain ⟨f₁, hf₁⟩ := evalRuleArgs_buildSmallArgs_of_ground o args₁
      obtain ⟨f₂, hf₂⟩ := evalRuleArgs_buildSmallArgs_of_ground o args₂
      let valsD : (v : (opFrame o).Names) → Term TS ((opFrame o).arity v).1 ((opFrame o).arity v).2
        | .mode => .op .mNorm .nil | .cont => k | .hyps => h | .arg i => f₁ i
      let valsR : (v : (opFrame o).Names) → Term TS ((opFrame o).arity v).1 ((opFrame o).arity v).2
        | .mode => .op .mNorm .nil | .cont => k | .hyps => h | .arg i => f₂ i
      have hEval₁ : evalRuleArgs valsD (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i))) = args₁ :=
        hf₁ (.op .mNorm .nil) k h
      have hEval₂ : evalRuleArgs valsR (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i))) = args₂ :=
        hf₂ (.op .mNorm .nil) k h
      have hSp₁ := evalRuleArgs_splitSmallArgs valsD idx (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i)))
      have hSp₂ := evalRuleArgs_splitSmallArgs valsR idx (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i)))
      rw [hEval₁, splitGroundArgs_embedArgs, splitEnvArgs_plugEnvArgs] at hSp₁
      rw [hEval₂, splitGroundArgs_embedArgs, splitEnvArgs_plugEnvArgs] at hSp₂
      obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; cases v with
          | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
          | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
          | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
          | arg i => exact .inr (.inl (buildSmallArgs_mentions (G := opFrame o) (F.arity o) _
              (OpSlot.arg i) i ((mentionsMeta_generator_iff _ _).mpr rfl))))
        (toComp _ (hBase.2.2.2.2.2.2.2.2 o idx).1) valsD (fun _ h => nomatch h)
      obtain ⟨i2, h2⟩ := ih (.op (.kOp o idx) (.cons k (embedArgs sibs))) h
      obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; cases v with
          | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
          | cont => exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
          | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
          | arg i =>
              have hM := buildSmallArgs_mentions (G := opFrame (Judg := Judg) o) (F.arity o)
                (fun j => generator (opFrame o).arity (.arg j)) (OpSlot.arg i) i
                ((mentionsMeta_generator_iff _ _).mpr rfl)
              rcases splitSmallArgs_mentions idx hM with ha | hb
              · exact .inr (.inl ha)
              · exact .inr (.inr (.inl (.inr hb))))
        (toComp _ (hBase.2.2.2.2.2.2.2.2 o idx).2) valsR (fun _ h => nomatch h)
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
        plugSmallArgs_splitSmallArgs, hEval₁, hEval₂, hSp₁.1, hSp₁.2, hSp₂.1, hSp₂.2] at h1 h3
      simp only [evalRuleTerm, mkSSAssign, instantiate_generator, unincludeTerm_includeTerm_empty,
        valsD, valsR] at h1 h3
      rw [embedVal_obj, embedVal_obj]
      exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩

/-- Shared completeness motive for `ssDerives_complete_guarded`. -/
private def TraceMotive [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg)
    (H : SSHyps F Judg) (jf : SSJudgForm F Judg) (k : Term TS Γ0 .cont) : Prop :=
  match jf with
  | .eqStep s t₁ t₂ =>
      ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
        ({⟨Γ0, .op (.aFocus (some s)) (.cons (.op .mEq .nil) (.cons (embedVal t₁) (.cons k (.cons (encodeHyps H) .nil))))⟩} + encodeBg BG)
        ({⟨Γ0, .op (.aRet (some s)) (.cons (.op .mEq .nil) (.cons (embedVal t₂) (.cons k (.cons (encodeHyps H) .nil))))⟩} + encodeBg BG)
        idxs
  | .rwStep s t₁ t₂ =>
      ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
        ({⟨Γ0, .op (.aFocus (some s)) (.cons (.op .mRw .nil) (.cons (embedVal t₁) (.cons k (.cons (encodeHyps H) .nil))))⟩} + encodeBg BG)
        ({⟨Γ0, .op (.aRet (some s)) (.cons (.op .mRw .nil) (.cons (embedVal t₂) (.cons k (.cons (encodeHyps H) .nil))))⟩} + encodeBg BG)
        idxs
  | .goal (.eq s t₁ t₂) =>
      ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
        ({⟨Γ0, .op (.aExchange s) (.cons (embedVal t₁) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        ({⟨Γ0, .op (.aVal (some s)) (.cons (embedVal t₂) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        idxs
  | .goal (.step s t₁ t₂) =>
      ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
        ({⟨Γ0, .op (.aStep s) (.cons (embedVal t₁) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        ({⟨Γ0, .op (.aVal (some s)) (.cons (embedVal t₂) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        idxs
  | .goal (.reach s t₁ t₂) =>
      ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
        ({⟨Γ0, .op (.aReach s) (.cons (embedVal t₁) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        ({⟨Γ0, .op (.aVal (some s)) (.cons (embedVal t₂) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        idxs
  | .goal (.norm r t₁ t₂) =>
      ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
        ({⟨Γ0, .op (.aNorm r) (.cons (embedVal t₁) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        ({⟨Γ0, .op (.aVal r) (.cons (embedVal t₂) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        idxs
  | .goal g =>
      ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
        ({⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        ({⟨Γ0, .op .aDone (.cons k (.cons (encodeHyps H) .nil))⟩} + encodeBg BG)
        idxs

/-- Helper wrapping `TraceMotive T BG H (.goal g)` into an `aEval g k ↦* aDone k` trace. -/
private theorem wrapTraceMotive [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg)
    {H : SSHyps F Judg} (g : SSGoal F Judg) (k : Term TS Γ0 .cont)
    (hG : ∀ k', TraceMotive T BG H (.goal g) k') :
    ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
      ({⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
      ({⟨Γ0, .op .aDone (.cons k (.cons (encodeHyps H) .nil))⟩} + encodeBg BG) idxs := by
  have hBase := mem_base_rules (F := F) (Judg := Judg)
  have toComp : ∀ r, r ∈ baseSmallStepRules F Judg → r ∈ compileSmallStepList T := fun r hr => by
    simp [compileSmallStepList, hr]
  cases g with
  | eq s t₁ t₂ =>
      let valsE : (v : (sFrame [.val (some s), .val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val (some s), .val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val (some s), .val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal t₁ | ⟨1, _⟩ => embedVal t₂ | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
      let valsC : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal t₂ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
      obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (toComp _ (hBase.2.2.2.2.2.2.1 s).1) valsE (fun _ h => nomatch h)
      obtain ⟨i2, h2⟩ := hG (.op (.kCheckVal (some s)) (.cons (embedVal t₂) (.cons k .nil)))
      obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
            exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (toComp _ (hBase.2.2.2.2.2.1 (some s)).2.2.2.2) valsC (fun _ h => nomatch h)
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        valsE, valsC] at h1 h3
      exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  | step s t₁ t₂ =>
      let valsE : (v : (sFrame [.val (some s), .val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val (some s), .val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val (some s), .val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal t₁ | ⟨1, _⟩ => embedVal t₂ | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
      let valsC : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal t₂ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
      obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (toComp _ (hBase.2.2.2.2.2.2.1 s).2.1) valsE (fun _ h => nomatch h)
      obtain ⟨i2, h2⟩ := hG (.op (.kCheckVal (some s)) (.cons (embedVal t₂) (.cons k .nil)))
      obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
            exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (toComp _ (hBase.2.2.2.2.2.1 (some s)).2.2.2.2) valsC (fun _ h => nomatch h)
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        valsE, valsC] at h1 h3
      exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  | reach s t₁ t₂ =>
      let valsE : (v : (sFrame [.val (some s), .val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val (some s), .val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val (some s), .val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal t₁ | ⟨1, _⟩ => embedVal t₂ | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
      let valsC : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
          Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                  ((sFrame [.val (some s), .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal t₂ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
      obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.1) valsE (fun _ h => nomatch h)
      obtain ⟨i2, h2⟩ := hG (.op (.kCheckVal (some s)) (.cons (embedVal t₂) (.cons k .nil)))
      obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
            exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (toComp _ (hBase.2.2.2.2.2.1 (some s)).2.2.2.2) valsC (fun _ h => nomatch h)
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        valsE, valsC] at h1 h3
      exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  | norm r t₁ t₂ =>
      let valsE : (v : (sFrame [.val r, .val r, .cont, .hyps]).Names) →
          Term TS ((sFrame [.val r, .val r, .cont, .hyps]).arity v).1
                  ((sFrame [.val r, .val r, .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal t₁ | ⟨1, _⟩ => embedVal t₂ | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
      let valsC : (v : (sFrame [.val r, .cont, .hyps]).Names) →
          Term TS ((sFrame [.val r, .cont, .hyps]).arity v).1
                  ((sFrame [.val r, .cont, .hyps]).arity v).2
        | ⟨0, _⟩ => embedVal t₂ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
      obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
            exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (toComp _ (hBase.2.2.2.2.2.1 r).1) valsE (fun _ h => nomatch h)
      obtain ⟨i2, h2⟩ := hG (.op (.kCheckVal r) (.cons (embedVal t₂) (.cons k .nil)))
      obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
        (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
            exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
            exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
        (toComp _ (hBase.2.2.2.2.2.1 r).2.2.2.2) valsC (fun _ h => nomatch h)
      simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
        valsE, valsC] at h1 h3
      exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  | judg _ _ _ => exact hG k
  | absent _ _ _ => exact hG k
  | withHyp _ _ _ _ => exact hG k

/-- **Completeness on Guarded Indexed Traces (`ssDerives_complete_guarded`)**:
Every `SSDerives T BG H jf` compiles to a concrete finite `GuardedIndexedTrace` over
`compileSmallStepList T` for every continuation `k`. -/
private theorem ssDerives_complete_guarded [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg) :
    ∀ {H : SSHyps F Judg} {jf : SSJudgForm F Judg},
      SSDerives T BG H jf →
      ∀ (k : Term TS Γ0 .cont),
        match jf with
        | .eqStep s t₁ t₂ =>
            ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
              ({⟨Γ0, .op (.aFocus (some s)) (.cons (.op .mEq .nil) (.cons (embedVal t₁) (.cons k (.cons (encodeHyps H) .nil))))⟩} + encodeBg BG)
              ({⟨Γ0, .op (.aRet (some s)) (.cons (.op .mEq .nil) (.cons (embedVal t₂) (.cons k (.cons (encodeHyps H) .nil))))⟩} + encodeBg BG)
              idxs
        | .rwStep s t₁ t₂ =>
            ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
              ({⟨Γ0, .op (.aFocus (some s)) (.cons (.op .mRw .nil) (.cons (embedVal t₁) (.cons k (.cons (encodeHyps H) .nil))))⟩} + encodeBg BG)
              ({⟨Γ0, .op (.aRet (some s)) (.cons (.op .mRw .nil) (.cons (embedVal t₂) (.cons k (.cons (encodeHyps H) .nil))))⟩} + encodeBg BG)
              idxs
        | .goal g =>
            ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
              ({⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons k (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
              ({⟨Γ0, .op .aDone (.cons k (.cons (encodeHyps H) .nil))⟩} + encodeBg BG)
              idxs := by
  have hBase := mem_base_rules (F := F) (Judg := Judg)
  have toComp : ∀ r, r ∈ baseSmallStepRules F Judg → r ∈ compileSmallStepList T := fun r hr => by
    simp [compileSmallStepList, hr]
  have chainGoals : ∀ {H : SSHyps F Judg} (gs : List (SSGoal F Judg)) (k : Term TS Γ0 .cont),
      (∀ g ∈ gs, ∀ k', ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
        ({⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons k' (.cons (encodeHyps H) .nil)))⟩} + encodeBg BG)
        ({⟨Γ0, .op .aDone (.cons k' (.cons (encodeHyps H) .nil))⟩} + encodeBg BG) idxs) →
      ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
        ({⟨Γ0, .op .aDone (.cons (pushGoalsGround gs k) (.cons (encodeHyps H) .nil))⟩} + encodeBg BG)
        ({⟨Γ0, .op .aDone (.cons k (.cons (encodeHyps H) .nil))⟩} + encodeBg BG) idxs := by
    intro H gs
    induction gs with
    | nil => intro k _; exact ⟨[], .nil⟩
    | cons g rest ih =>
        intro k hAll
        let valsT : (v : (sFrame [.goal, .cont, .hyps]).Names) →
            Term TS ((sFrame [.goal, .cont, .hyps]).arity v).1 ((sFrame [.goal, .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => encodeGoal g | ⟨1, _⟩ => pushGoalsGround rest k | ⟨2, _⟩ => encodeHyps H
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))])
          (toComp _ hBase.1) valsT (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, valsT] at h1
        obtain ⟨i2, h2⟩ := hAll g List.mem_cons_self (pushGoalsGround rest k)
        obtain ⟨i3, h3⟩ := ih k (fun g' hg' => hAll g' (List.mem_cons_of_mem _ hg'))
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  have hMain : ∀ {H : SSHyps F Judg} {jf : SSJudgForm F Judg},
      SSDerives T BG H jf → ∀ (k : Term TS Γ0 .cont), TraceMotive T BG H jf k := by
    intro H jf hD
    induction hD with
    | @eqRefl H s t =>
        intro k
        let vals : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        simpa [TraceMotive, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, vals] using
          trace_single_rule (BG := BG) (rules := compileSmallStepList T)
            (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
                exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
                exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
            (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.1) vals (fun _ h => nomatch h)
    | @eqTrans H s t₁ t₂ t₃ _ _ ih1 ih2 =>
        intro k
        let vals1 : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t₁ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        let vals2 : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t₂ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.1) vals1 (fun _ h => nomatch h)
        obtain ⟨i2, h2⟩ := ih1 (.op (.kExLoop s) (.cons k .nil))
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
              exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.1) vals2 (fun _ h => nomatch h)
        obtain ⟨i4, h4⟩ := ih2 k
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, vals1, vals2] at h1 h3
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3) h4⟩
    | @stepMod H s t₁ u₁ u₂ t₂ _ _ _ ih1 ih2 ih3 =>
        intro k
        let valsS : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t₁ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        let valsM : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal u₁ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        let valsP : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal u₂ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.1) valsS (fun _ h => nomatch h)
        obtain ⟨i2, h2⟩ := ih1 (.op (.kStepRw s) (.cons k .nil))
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
              exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.1) valsM (fun _ h => nomatch h)
        obtain ⟨i4, h4⟩ := ih2 (.op (.kStepPost s) (.cons k .nil))
        obtain ⟨i5, h5⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
              exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.1) valsP (fun _ h => nomatch h)
        obtain ⟨i6, h6⟩ := ih3 k
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, valsS, valsM, valsP] at h1 h3 h5
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans (guardedIndexedTrace_trans
          (guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3) h4) h5) h6⟩
    | @reachRefl H s t =>
        intro k
        let vals : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        simpa [TraceMotive, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, vals] using
          trace_single_rule (BG := BG) (rules := compileSmallStepList T)
            (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
                exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
                exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
            (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.1) vals (fun _ h => nomatch h)
    | @reachStep H s t₁ t₂ t₃ _ _ ih1 ih2 =>
        intro k
        let vals1 : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t₁ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        let vals2 : (v : (sFrame [.val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t₂ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) vals1 (fun _ h => nomatch h)
        obtain ⟨i2, h2⟩ := ih1 (.op (.kReachLoop s) (.cons k .nil))
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
              exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) vals2 (fun _ h => nomatch h)
        obtain ⟨i4, h4⟩ := ih2 k
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, vals1, vals2] at h1 h3
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3) h4⟩
    | @normRefl H r t =>
        intro k
        let vals : (v : (sFrame [.val r, .cont, .hyps]).Names) →
            Term TS ((sFrame [.val r, .cont, .hyps]).arity v).1
                    ((sFrame [.val r, .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        simpa [TraceMotive, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, vals] using
          trace_single_rule (BG := BG) (rules := compileSmallStepList T)
            (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
                exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
                exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
            (toComp _ (hBase.2.2.2.2.2.1 r).2.1) vals (fun _ h => nomatch h)
    | @normStep H r t₁ t₂ t₃ hSt _ ih =>
        intro k
        let vals1 : (v : (sFrame [.val r, .cont, .hyps]).Names) →
            Term TS ((sFrame [.val r, .cont, .hyps]).arity v).1
                    ((sFrame [.val r, .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t₁ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        let vals2 : (v : (sFrame [.val r, .cont, .hyps]).Names) →
            Term TS ((sFrame [.val r, .cont, .hyps]).arity v).1
                    ((sFrame [.val r, .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => embedVal t₂ | ⟨1, _⟩ => k | ⟨2, _⟩ => encodeHyps H
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
          (toComp _ (hBase.2.2.2.2.2.1 r).2.2.1) vals1 (fun _ h => nomatch h)
        obtain ⟨i2, h2⟩ := normStep1_complete T BG hSt (.op (.kNormLoop r) (.cons k .nil)) (encodeHyps H)
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
              exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
          (toComp _ (hBase.2.2.2.2.2.1 r).2.2.2.1) vals2 (fun _ h => nomatch h)
        obtain ⟨i4, h4⟩ := ih k
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, vals1, vals2] at h1 h3
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3) h4⟩
    | @congEq H s o idx u u' sibs _ ih =>
        intro k
        let args₁ := embedArgs (Judg := Judg) (plugEnvArgs idx u sibs)
        let args₂ := embedArgs (Judg := Judg) (plugEnvArgs idx u' sibs)
        obtain ⟨f₁, hf₁⟩ := evalRuleArgs_buildSmallArgs_of_ground o args₁
        obtain ⟨f₂, hf₂⟩ := evalRuleArgs_buildSmallArgs_of_ground o args₂
        let valsD : (v : (opFrame o).Names) → Term TS ((opFrame o).arity v).1 ((opFrame o).arity v).2
          | .mode => .op .mEq .nil | .cont => k | .hyps => encodeHyps H | .arg i => f₁ i
        let valsR : (v : (opFrame o).Names) → Term TS ((opFrame o).arity v).1 ((opFrame o).arity v).2
          | .mode => .op .mEq .nil | .cont => k | .hyps => encodeHyps H | .arg i => f₂ i
        have hEval₁ : evalRuleArgs valsD (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i))) = args₁ :=
          hf₁ (.op .mEq .nil) k (encodeHyps H)
        have hEval₂ : evalRuleArgs valsR (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i))) = args₂ :=
          hf₂ (.op .mEq .nil) k (encodeHyps H)
        have hSp₁ := evalRuleArgs_splitSmallArgs valsD idx (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i)))
        have hSp₂ := evalRuleArgs_splitSmallArgs valsR idx (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i)))
        rw [hEval₁, splitGroundArgs_embedArgs, splitEnvArgs_plugEnvArgs] at hSp₁
        rw [hEval₂, splitGroundArgs_embedArgs, splitEnvArgs_plugEnvArgs] at hSp₂
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; cases v with
            | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
            | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
            | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | arg i => exact .inr (.inl (buildSmallArgs_mentions (G := opFrame o) (F.arity o) _
                (OpSlot.arg i) i ((mentionsMeta_generator_iff _ _).mpr rfl))))
          (toComp _ (hBase.2.2.2.2.2.2.2.2 o idx).1) valsD (fun _ h => nomatch h)
        obtain ⟨i2, h2⟩ := ih (.op (.kOp o idx) (.cons k (embedArgs sibs)))
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; cases v with
            | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
            | cont => exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | arg i =>
                have hM := buildSmallArgs_mentions (G := opFrame (Judg := Judg) o) (F.arity o)
                  (fun j => generator (opFrame o).arity (.arg j)) (OpSlot.arg i) i
                  ((mentionsMeta_generator_iff _ _).mpr rfl)
                rcases splitSmallArgs_mentions idx hM with ha | hb
                · exact .inr (.inl ha)
                · exact .inr (.inr (.inl (.inr hb))))
          (toComp _ (hBase.2.2.2.2.2.2.2.2 o idx).2) valsR (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
          plugSmallArgs_splitSmallArgs, hEval₁, hEval₂, hSp₁.1, hSp₁.2, hSp₂.1, hSp₂.2] at h1 h3
        simp only [evalRuleTerm, mkSSAssign, instantiate_generator, unincludeTerm_includeTerm_empty,
          valsD, valsR] at h1 h3
        change ∃ idxs, _
        rw [embedVal_obj, embedVal_obj]
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
    | @congRw H s o idx u u' sibs _ ih =>
        intro k
        let args₁ := embedArgs (Judg := Judg) (plugEnvArgs idx u sibs)
        let args₂ := embedArgs (Judg := Judg) (plugEnvArgs idx u' sibs)
        obtain ⟨f₁, hf₁⟩ := evalRuleArgs_buildSmallArgs_of_ground o args₁
        obtain ⟨f₂, hf₂⟩ := evalRuleArgs_buildSmallArgs_of_ground o args₂
        let valsD : (v : (opFrame o).Names) → Term TS ((opFrame o).arity v).1 ((opFrame o).arity v).2
          | .mode => .op .mRw .nil | .cont => k | .hyps => encodeHyps H | .arg i => f₁ i
        let valsR : (v : (opFrame o).Names) → Term TS ((opFrame o).arity v).1 ((opFrame o).arity v).2
          | .mode => .op .mRw .nil | .cont => k | .hyps => encodeHyps H | .arg i => f₂ i
        have hEval₁ : evalRuleArgs valsD (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i))) = args₁ :=
          hf₁ (.op .mRw .nil) k (encodeHyps H)
        have hEval₂ : evalRuleArgs valsR (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i))) = args₂ :=
          hf₂ (.op .mRw .nil) k (encodeHyps H)
        have hSp₁ := evalRuleArgs_splitSmallArgs valsD idx (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i)))
        have hSp₂ := evalRuleArgs_splitSmallArgs valsR idx (buildSmallArgs (F.arity o) (fun i => generator (opFrame o).arity (.arg i)))
        rw [hEval₁, splitGroundArgs_embedArgs, splitEnvArgs_plugEnvArgs] at hSp₁
        rw [hEval₂, splitGroundArgs_embedArgs, splitEnvArgs_plugEnvArgs] at hSp₂
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; cases v with
            | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
            | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
            | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | arg i => exact .inr (.inl (buildSmallArgs_mentions (G := opFrame o) (F.arity o) _
                (OpSlot.arg i) i ((mentionsMeta_generator_iff _ _).mpr rfl))))
          (toComp _ (hBase.2.2.2.2.2.2.2.2 o idx).1) valsD (fun _ h => nomatch h)
        obtain ⟨i2, h2⟩ := ih (.op (.kOp o idx) (.cons k (embedArgs sibs)))
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; cases v with
            | mode => exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl)
            | cont => exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | arg i =>
                have hM := buildSmallArgs_mentions (G := opFrame (Judg := Judg) o) (F.arity o)
                  (fun j => generator (opFrame o).arity (.arg j)) (OpSlot.arg i) i
                  ((mentionsMeta_generator_iff _ _).mpr rfl)
                rcases splitSmallArgs_mentions idx hM with ha | hb
                · exact .inr (.inl ha)
                · exact .inr (.inr (.inl (.inr hb))))
          (toComp _ (hBase.2.2.2.2.2.2.2.2 o idx).2) valsR (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
          plugSmallArgs_splitSmallArgs, hEval₁, hEval₂, hSp₁.1, hSp₁.2, hSp₂.1, hSp₂.2] at h1 h3
        simp only [evalRuleTerm, mkSSAssign, instantiate_generator, unincludeTerm_includeTerm_empty,
          valsD, valsR] at h1 h3
        change ∃ idxs, _
        rw [embedVal_obj, embedVal_obj]
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
    | @eqFwd H e he env _ ih =>
        intro k
        let vals : (v : (theoryFrame e.metas).Names) →
            Term TS ((theoryFrame e.metas).arity v).1 ((theoryFrame e.metas).arity v).2
          | .cont => k | .hyps => encodeHyps H | .mvar i => embedVal (env i)
        have hMem : ruleEqFwd e ∈ compileSmallStepList T := by
          simp only [compileSmallStepList, List.mem_append, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false]
          left; left; right; exact ⟨e, he, .inl rfl⟩
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; cases v with
            | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
            | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | mvar i => exact .inr (.inl (patToRuleTerm_mentions i e.lhs (e.lhsAllMetas i))))
          hMem vals (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
          evalRuleTerm_patToRuleTerm, evalRuleTerm_pushPremTerms] at h1
        simp only [evalRuleTerm, mkSSAssign, instantiate_generator, unincludeTerm_includeTerm_empty,
          vals, unembedVal_embedVal] at h1
        let kEmit := Term.op (S := TS) (.kEmitRet e.sort)
          (.cons (.op .mEq .nil) (.cons (embedVal (evalPat env e.rhs)) (.cons k .nil)))
        obtain ⟨i2, h2⟩ := chainGoals (e.premises.map (evalPremise env)) kEmit (fun g hg k' => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
          exact wrapTraceMotive T BG (evalPremise env p) k' (ih p hp))
        let valsE : (v : (sFrame [.mode, .val (some e.sort), .cont, .hyps]).Names) →
            Term TS ((sFrame [.mode, .val (some e.sort), .cont, .hyps]).arity v).1
                    ((sFrame [.mode, .val (some e.sort), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => .op .mEq .nil | ⟨1, _⟩ => embedVal (evalPat env e.rhs)
          | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))])
          (toComp _ (hBase.2.2.2.2.2.2.1 e.sort).2.2.2.2.2.2.1) valsE (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, valsE] at h3
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
    | @eqRev H e he env _ ih =>
        intro k
        let vals : (v : (theoryFrame e.metas).Names) →
            Term TS ((theoryFrame e.metas).arity v).1 ((theoryFrame e.metas).arity v).2
          | .cont => k | .hyps => encodeHyps H | .mvar i => embedVal (env i)
        have hMem : ruleEqRev e ∈ compileSmallStepList T := by
          simp only [compileSmallStepList, List.mem_append, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false]
          left; left; right; exact ⟨e, he, .inr rfl⟩
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; cases v with
            | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
            | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | mvar i => exact .inr (.inl (patToRuleTerm_mentions i e.rhs (e.rhsAllMetas i))))
          hMem vals (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
          evalRuleTerm_patToRuleTerm, evalRuleTerm_pushPremTerms] at h1
        simp only [evalRuleTerm, mkSSAssign, instantiate_generator, unincludeTerm_includeTerm_empty,
          vals, unembedVal_embedVal] at h1
        let kEmit := Term.op (S := TS) (.kEmitRet e.sort)
          (.cons (.op .mEq .nil) (.cons (embedVal (evalPat env e.lhs)) (.cons k .nil)))
        obtain ⟨i2, h2⟩ := chainGoals (e.premises.map (evalPremise env)) kEmit (fun g hg k' => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
          exact wrapTraceMotive T BG (evalPremise env p) k' (ih p hp))
        let valsE : (v : (sFrame [.mode, .val (some e.sort), .cont, .hyps]).Names) →
            Term TS ((sFrame [.mode, .val (some e.sort), .cont, .hyps]).arity v).1
                    ((sFrame [.mode, .val (some e.sort), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => .op .mEq .nil | ⟨1, _⟩ => embedVal (evalPat env e.lhs)
          | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))])
          (toComp _ (hBase.2.2.2.2.2.2.1 e.sort).2.2.2.2.2.2.1) valsE (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, valsE] at h3
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
    | @rwRule H rwR hrw env _ ih =>
        intro k
        let vals : (v : (theoryFrame rwR.metas).Names) →
            Term TS ((theoryFrame rwR.metas).arity v).1 ((theoryFrame rwR.metas).arity v).2
          | .cont => k | .hyps => encodeHyps H | .mvar i => embedVal (env i)
        have hMem : ruleRw rwR ∈ compileSmallStepList T := by
          simp only [compileSmallStepList, List.mem_append, List.mem_map]
          right; exact ⟨rwR, hrw, rfl⟩
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; cases v with
            | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
            | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | mvar i => exact .inr (.inl (patToRuleTerm_mentions i rwR.lhs (rwR.lhsAllMetas i))))
          hMem vals (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
          evalRuleTerm_patToRuleTerm, evalRuleTerm_pushPremTerms] at h1
        simp only [evalRuleTerm, mkSSAssign, instantiate_generator, unincludeTerm_includeTerm_empty,
          vals, unembedVal_embedVal] at h1
        let kEmit := Term.op (S := TS) (.kEmitRet rwR.sort)
          (.cons (.op .mRw .nil) (.cons (embedVal (evalPat env rwR.rhs)) (.cons k .nil)))
        obtain ⟨i2, h2⟩ := chainGoals (rwR.premises.map (evalPremise env)) kEmit (fun g hg k' => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
          exact wrapTraceMotive T BG (evalPremise env p) k' (ih p hp))
        let valsE : (v : (sFrame [.mode, .val (some rwR.sort), .cont, .hyps]).Names) →
            Term TS ((sFrame [.mode, .val (some rwR.sort), .cont, .hyps]).arity v).1
                    ((sFrame [.mode, .val (some rwR.sort), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => .op .mRw .nil | ⟨1, _⟩ => embedVal (evalPat env rwR.rhs)
          | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))])
          (toComp _ (hBase.2.2.2.2.2.2.1 rwR.sort).2.2.2.2.2.2.1) valsE (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen, valsE] at h3
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
    | @infRule H inf hinf env _ ih =>
        intro k
        let valsJ : (v : (sFrame [.judg, .val (some inf.sort), .cont, .hyps]).Names) →
            Term TS ((sFrame [.judg, .val (some inf.sort), .cont, .hyps]).arity v).1
                    ((sFrame [.judg, .val (some inf.sort), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => encodeJudg inf.head | ⟨1, _⟩ => embedVal (evalPat env inf.lhs)
          | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
        obtain ⟨i0, h0⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
          (toComp _ (hBase.2.2.2.2.2.2.1 inf.sort).2.2.2.1) valsJ (fun _ h => nomatch h)
        let vals : (v : (theoryFrame inf.metas).Names) →
            Term TS ((theoryFrame inf.metas).arity v).1 ((theoryFrame inf.metas).arity v).2
          | .cont => k | .hyps => encodeHyps H | .mvar i => embedVal (env i)
        have hMem : ruleInf inf ∈ compileSmallStepList T := by
          simp only [compileSmallStepList, List.mem_append, List.mem_map]
          left; right; exact ⟨inf, hinf, rfl⟩
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; cases v with
            | cont => exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))
            | hyps => exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))
            | mvar i => exact .inr (.inl (patToRuleTerm_mentions i inf.lhs (inf.lhsAllMetas i))))
          hMem vals (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          encodeJudg, valsJ] at h0
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
          evalRuleTerm_patToRuleTerm, evalRuleTerm_pushPremTerms] at h1
        simp only [evalRuleTerm, mkSSAssign, instantiate_generator, unincludeTerm_includeTerm_empty,
          vals, unembedVal_embedVal] at h1
        obtain ⟨i2, h2⟩ := chainGoals (inf.premises.map (evalPremise env)) k (fun g hg k' => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
          exact wrapTraceMotive T BG (evalPremise env p) k' (ih p hp))
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h0 h1) h2⟩
    | @hyp H j s t hMemH =>
        intro k
        let valsJ : (v : (sFrame [.judg, .val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.judg, .val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.judg, .val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => encodeJudg j | ⟨1, _⟩ => embedVal t | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
        obtain ⟨i0, h0⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.1) valsJ (fun _ h => nomatch h)
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
          (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) valsJ (fun _ h => nomatch h)
        have hLookup : ∀ (cur : SSHyps F Judg),
            (⟨j, s, t⟩ : Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s) ∈ cur →
            ∃ idxs, GuardedIndexedTrace SmallSrt.atom (compileSmallStepList T)
              ({⟨Γ0, .op (.aHypLookup s) (.cons (encodeJudg j) (.cons (embedVal t)
                (.cons (encodeHyps cur) (.cons k (.cons (encodeHyps H) .nil)))))⟩} + encodeBg BG)
              ({⟨Γ0, .op .aDone (.cons k (.cons (encodeHyps H) .nil))⟩} + encodeBg BG) idxs := by
          intro cur
          induction cur with
          | nil => intro hm; exact nomatch hm
          | cons hd rest ihC =>
              intro hm
              rcases List.mem_cons.mp hm with rfl | hIn
              · let valsHit : (v : (sFrame [.judg, .val (some s), .hyps, .cont, .hyps]).Names) →
                    Term TS ((sFrame [.judg, .val (some s), .hyps, .cont, .hyps]).arity v).1
                            ((sFrame [.judg, .val (some s), .hyps, .cont, .hyps]).arity v).2
                  | ⟨0, _⟩ => encodeJudg j | ⟨1, _⟩ => embedVal t | ⟨2, _⟩ => encodeHyps rest
                  | ⟨3, _⟩ => k | ⟨4, _⟩ => encodeHyps H
                simpa [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
                  encodeHyps, valsHit] using
                  trace_single_rule (BG := BG) (rules := compileSmallStepList T)
                    (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
                        exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
                        exact .inr (.inr (.inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))));
                        exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
                        exact .inr (.inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))))])
                    (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) valsHit (fun _ h => nomatch h)
              · rcases hd with ⟨j', s', t'⟩
                let valsSk : (v : (sFrame [.judg, .val (some s), .judg, .val (some s'), .hyps, .cont, .hyps]).Names) →
                    Term TS ((sFrame [.judg, .val (some s), .judg, .val (some s'), .hyps, .cont, .hyps]).arity v).1
                            ((sFrame [.judg, .val (some s), .judg, .val (some s'), .hyps, .cont, .hyps]).arity v).2
                  | ⟨0, _⟩ => encodeJudg j | ⟨1, _⟩ => embedVal t | ⟨2, _⟩ => encodeJudg j'
                  | ⟨3, _⟩ => embedVal t' | ⟨4, _⟩ => encodeHyps rest | ⟨5, _⟩ => k | ⟨6, _⟩ => encodeHyps H
                obtain ⟨ia, ha⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
                  (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
                      exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
                      exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
                      exact .inr (.inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
                      exact .inr (.inr (.inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))));
                      exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
                      exact .inr (.inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))))])
                  (toComp _ (hBase.2.2.2.2.2.2.2.1 s s')) valsSk (fun _ h => nomatch h)
                obtain ⟨ib, hb⟩ := ihC hIn
                simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
                  valsSk] at ha
                exact ⟨_, guardedIndexedTrace_trans ha hb⟩
        obtain ⟨i2, h2⟩ := hLookup H hMemH
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          valsJ] at h0 h1
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h0 h1) h2⟩
    | @absent H j s t hNotBg =>
        intro k
        let valsA : (v : (sFrame [.judg, .val (some s), .cont, .hyps]).Names) →
            Term TS ((sFrame [.judg, .val (some s), .cont, .hyps]).arity v).1
                    ((sFrame [.judg, .val (some s), .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => encodeJudg j | ⟨1, _⟩ => embedVal t | ⟨2, _⟩ => k | ⟨3, _⟩ => encodeHyps H
        simpa [TraceMotive, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          encodeGoal, valsA] using
          trace_single_rule (BG := BG) (rules := compileSmallStepList T)
            (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
                exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
                exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
                exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
            (toComp _ (hBase.2.2.2.2.2.2.1 s).2.2.2.2.1) valsA (fun g hg => by
              cases hg
              refine ⟨?_, ?_⟩
              · intro hEq
                have hOp := (Term.op.inj (eq_of_heq (Sigma.mk.inj hEq).2)).1
                cases hOp
              · intro hMem
                obtain ⟨fact, hFactIn, hFactEq⟩ := Multiset.mem_map.mp hMem
                have hEqF : fact = ⟨j, s, t⟩ := bgFactAtom_injective (by
                  simpa [bgFactAtom, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
                    evalRuleTerm_gen, valsA] using hFactEq)
                exact hNotBg (hEqF ▸ hFactIn))
    | @withHyp H jh sh hyp body _ ih =>
        intro k
        let valsW : (v : (sFrame [.judg, .val (some sh), .goal, .cont, .hyps]).Names) →
            Term TS ((sFrame [.judg, .val (some sh), .goal, .cont, .hyps]).arity v).1
                    ((sFrame [.judg, .val (some sh), .goal, .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => encodeJudg jh | ⟨1, _⟩ => embedVal hyp | ⟨2, _⟩ => encodeGoal body
          | ⟨3, _⟩ => k | ⟨4, _⟩ => encodeHyps H
        let valsP : (v : (sFrame [.hyps, .cont, .hyps]).Names) →
            Term TS ((sFrame [.hyps, .cont, .hyps]).arity v).1
                    ((sFrame [.hyps, .cont, .hyps]).arity v).2
          | ⟨0, _⟩ => encodeHyps H | ⟨1, _⟩ => k
          | ⟨2, _⟩ => encodeHyps (⟨jh, sh, hyp⟩ :: H)
        obtain ⟨i1, h1⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inl (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
          (toComp _ (hBase.2.2.2.2.2.2.1 sh).2.2.2.2.2.1) valsW (fun _ h => nomatch h)
        obtain ⟨i2, h2⟩ := wrapTraceMotive T BG body (.op .kPopHyp (.cons (encodeHyps H) (.cons k .nil))) ih
        obtain ⟨i3, h3⟩ := trace_single_rule (BG := BG) (rules := compileSmallStepList T)
          (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
              exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
              exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))])
          (toComp _ hBase.2.1) valsP (fun _ h => nomatch h)
        simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
          encodeHyps, valsW, valsP] at h1 h3
        exact ⟨_, guardedIndexedTrace_trans (guardedIndexedTrace_trans h1 h2) h3⟩
  intro H jf hD k
  cases jf with
  | eqStep _ _ _ => exact hMain hD k
  | rwStep _ _ _ => exact hMain hD k
  | goal g => exact wrapTraceMotive T BG g k (hMain hD)

/-- **Main Adequacy Theorem of Section 2 (`finite_smallStep_transition_adequate`)**:
For ANY finite multi-sorted `FOSig` `F`, ANY judgment type `Judg`, ANY `SmallStepTheory T`,
ANY finite background multiset `BG`, ANY initial grounded `RuleSyntax.State` `wInit` carrying
`initMachineBag BG H g`, the following three statements are **strictly equivalent**:
1. Real `RuleSyntax.Transition` reachability:
   `∃ wFinal, ReflTransGen (RuleSyntax.Transition ... (Program.ofList (compileSmallStepList T))) wInit wFinal ∧ ScopedCarriesBag wFinal (finalMachineBag BG H)`;
2. Explicit finite `Fin N` indexed trace:
   `∃ wFinal idxs, IndexedTrace ... (compileSmallStepList T) wInit wFinal idxs ∧ ScopedCarriesBag wFinal (finalMachineBag BG H)`;
3. Source theory derivability:
   `SSDerives T BG H (.goal g)`. -/
theorem finite_smallStep_transition_adequate
    [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    {O : Type} [DecidableEq O] [Infinite O]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg) (H : SSHyps F Judg) (g : SSGoal F Judg)
    {wInit : RuleSyntax.State (Terms TS) O}
    (hInit : ScopedCarriesBag wInit (initMachineBag BG H g)) :
    ((∃ wFinal,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual TS) O (declarations TS)
          (Program.ofList (compileSmallStepList T))) wInit wFinal ∧
      ScopedCarriesBag wFinal (finalMachineBag BG H)) ↔
    (∃ wFinal, ∃ idxs : List (Fin (compileSmallStepList T).length),
      IndexedTrace (contextual TS) O (declarations TS) (compileSmallStepList T) wInit wFinal idxs ∧
      ScopedCarriesBag wFinal (finalMachineBag BG H))) ∧
    ((∃ wFinal, ∃ idxs : List (Fin (compileSmallStepList T).length),
      IndexedTrace (contextual TS) O (declarations TS) (compileSmallStepList T) wInit wFinal idxs ∧
      ScopedCarriesBag wFinal (finalMachineBag BG H)) ↔
     SSDerives T BG H (.goal g)) := by
  have hWF := compileSmallStep_wf T
  have hWFProg : ∀ r ∈ Program.ofList (compileSmallStepList T), GuardedWellFormedRule SmallSrt.atom r :=
    fun r hr => hWF r (Program.mem_ofList.mp hr)
  have h12 :
      (∃ wFinal,
        Relation.ReflTransGen
          (RuleSyntax.Transition (contextual TS) O (declarations TS)
            (Program.ofList (compileSmallStepList T))) wInit wFinal ∧
        ScopedCarriesBag wFinal (finalMachineBag BG H)) ↔
      (∃ wFinal, ∃ idxs : List (Fin (compileSmallStepList T).length),
        IndexedTrace (contextual TS) O (declarations TS) (compileSmallStepList T) wInit wFinal idxs ∧
        ScopedCarriesBag wFinal (finalMachineBag BG H)) := by
    constructor
    · rintro ⟨wFinal, hRun, hCarry⟩
      obtain ⟨idxs, hTr⟩ :=
        (reflTransGen_transition_iff_exists_indexedTrace (contextual TS) O (declarations TS)
          (compileSmallStepList T) wInit wFinal).mp hRun
      exact ⟨wFinal, idxs, hTr, hCarry⟩
    · rintro ⟨wFinal, idxs, hTr, hCarry⟩
      exact ⟨wFinal,
        (reflTransGen_transition_iff_exists_indexedTrace (contextual TS) O (declarations TS)
          (compileSmallStepList T) wInit wFinal).mpr ⟨idxs, hTr⟩,
        hCarry⟩
  have h13 :
      (∃ wFinal,
        Relation.ReflTransGen
          (RuleSyntax.Transition (contextual TS) O (declarations TS)
            (Program.ofList (compileSmallStepList T))) wInit wFinal ∧
        ScopedCarriesBag wFinal (finalMachineBag BG H)) ↔
      SSDerives T BG H (.goal g) := by
    constructor
    · rintro ⟨wFinal, hRun, hFinalCarry⟩
      obtain ⟨MFinal, hMRun, hCarryMFinal⟩ := guarded_bisim_runs_backward hWFProg hInit hRun
      have hBagEq : MFinal = finalMachineBag BG H := by
        obtain ⟨⟨b0, σ0, hSol0⟩, term1, hT1, hB1⟩ := hCarryMFinal
        obtain ⟨_, term2, hT2, hB2⟩ := hFinalCarry
        rw [← hB1, ← hB2]
        apply Multiset.map_congr rfl
        intro o ho
        exact scopedLabel_injective b0 ((hT1 o ho b0 σ0 hSol0).symm.trans (hT2 o ho b0 σ0 hSol0))
      subst hBagEq
      obtain ⟨a', hFinalEq, hBack⟩ := multiset_runs_sound T BG hMRun
      have hAEq : a' = .op .aDone (.cons (.op .kHalt .nil) (.cons (encodeHyps H) .nil)) := by
        have hSc := singleton_add_eq_singleton_add_iff hFinalEq.symm
        exact eq_of_heq (Sigma.mk.inj hSc).2
      have hReaches : AtomReaches T BG
          (.op .aEval (.cons (encodeGoal g) (.cons (.op .kHalt .nil) (.cons (encodeHyps H) .nil)))) :=
        hBack (by rw [hAEq]; simp [AtomReaches, ContOk])
      simpa only [AtomReaches, decodeGoal_encodeGoal, decodeHyps_encodeHyps] using hReaches.1
    · intro hDer
      obtain ⟨idxs, hGTr⟩ := ssDerives_complete_guarded T BG hDer (.op .kHalt .nil)
      obtain ⟨wFinal, hITr, hFinalCarry⟩ := guarded_indexed_runs_forward hWF hInit hGTr
      exact ⟨wFinal,
        (reflTransGen_transition_iff_exists_indexedTrace (contextual TS) O (declarations TS)
          (compileSmallStepList T) wInit wFinal).mpr ⟨idxs, hITr⟩,
        hFinalCarry⟩
  exact ⟨h12, h12.symm.trans h13⟩

/-- Clean equivalence corollary directly unpacking `finite_smallStep_transition_adequate`. -/
theorem finite_smallStep_indexedTrace_iff_derives
    [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    {O : Type} [DecidableEq O] [Infinite O]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg) (H : SSHyps F Judg) (g : SSGoal F Judg)
    {wInit : RuleSyntax.State (Terms TS) O}
    (hInit : ScopedCarriesBag wInit (initMachineBag BG H g)) :
    (∃ wFinal, ∃ idxs : List (Fin (compileSmallStepList T).length),
      IndexedTrace (contextual TS) O (declarations TS) (compileSmallStepList T) wInit wFinal idxs ∧
      ScopedCarriesBag wFinal (finalMachineBag BG H)) ↔
    SSDerives T BG H (.goal g) :=
  (finite_smallStep_transition_adequate T BG H g hInit).2

/-- **Small-Step Church-Frame Normalization on Real `RuleSyntax.Transition`
(`smallStep_norm_reaches_frameBetaNorm`)**:
For EVERY fixed-context `[none]` Church-frame term `u` over any finite `FOSig` `F`, the
strictly finite `Program.ofList (compileSmallStepList T)` normalizes `u` step-by-step to
`frameBetaNorm u` via a concrete finite `IndexedTrace` of `Fin N` rule indices on real
`RuleSyntax.Transition`! -/
theorem smallStep_norm_reaches_frameBetaNorm
    [DecidableEq F.Srt] [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    {O : Type} [DecidableEq O] [Infinite O]
    (T : SmallStepTheory F Judg) (BG : SSBg F Judg) (H : SSHyps F Judg)
    {r : Option F.Srt} (u : Term (envSig F.toSignature) [none] r)
    {wInit : RuleSyntax.State (Terms TS) O}
    (hInit : ScopedCarriesBag wInit (initMachineBag BG H (.norm r u (frameBetaNorm u)))) :
    ∃ wFinal, ∃ idxs : List (Fin (compileSmallStepList T).length),
      IndexedTrace (contextual TS) O (declarations TS) (compileSmallStepList T) wInit wFinal idxs ∧
      ScopedCarriesBag wFinal (finalMachineBag BG H) :=
  (finite_smallStep_indexedTrace_iff_derives T BG H (.norm r u (frameBetaNorm u)) hInit).mpr
    (ssDerives_norm_of_normSteps (normSteps_frameBetaNorm u))

end MachineAdequacy

end FiniteSmallStepMachine

/-! ## Section 3: Explicit Bridge to `FiniteHOCompilation.compileFiniteHO` and Scope Boundary -/

namespace FiniteHOBridge

open RuleIndexBridge
open FiniteSmallStepMachine
open FiniteHOCompilation.MillerSpines
open FiniteHOCompilation.ChurchFrameFiniteHO
open FiniteHOCompilation.ChurchFrameFiniteHO.FinitenessSeparation
open Mettapedia.OSLF.Syntax.OrthogonalHOConfluence (metaCount metaCountArgs)

section FlatFrameBridge

variable {F : FOSig} {Judg : Type}

/-- Every metavariable in `M` has an empty binder-dependency list (`deps = []`). -/
def IsFlatMetas (M : List (MetaArity F.toSignature)) : Prop :=
  ∀ i : Fin M.length, (M.get i).1 = []

/-- A closed-context premise without `freshWith` object binders. -/
def IsFlatPremise {M : List (MetaArity F.toSignature)} :
    HOPremise F.toSignature Judg M [] → Prop
  | .eq _ _ _ => True
  | .step _ _ _ => True
  | .judg _ _ _ => True
  | .absent _ _ _ => True
  | .freshWith _ _ _ _ _ => False

/-- Closed-context / flat-frame fragment of `FiniteHOTheory` over a first-order multi-sorted
signature `F`. -/
def IsFlatHOTheory (T : FiniteHOTheory F.toSignature Judg) : Prop :=
  (∀ e ∈ T.equations, IsFlatMetas e.metas ∧ ∀ p ∈ e.premises, IsFlatPremise p) ∧
  (∀ r ∈ T.rewrites, IsFlatMetas r.metas ∧ ∀ p ∈ r.premises, IsFlatPremise p) ∧
  (∀ inf ∈ T.inferences, IsFlatMetas inf.metas ∧ ∀ p ∈ inf.premises, IsFlatPremise p)

/-- Cast helper for `FOPat` sorts. -/
def castFOPat {ms : List F.Srt} {s₁ s₂ : F.Srt} (h : s₁ = s₂)
    (p : FOPat F ms s₁) : FOPat F ms s₂ :=
  h ▸ p

private theorem evalPat_castFOPat {ms : List F.Srt} (env : EnvValAssign F ms)
    {s₁ s₂ : F.Srt} (h : s₁ = s₂) (p : FOPat F ms s₁) :
    evalPat env (castFOPat h p) = h ▸ evalPat env p := by
  cases h; rfl

private theorem occursInPat_castFOPat {ms : List F.Srt} (i : Fin ms.length)
    {s₁ s₂ : F.Srt} (h : s₁ = s₂) (p : FOPat F ms s₁) :
    OccursInPat i (castFOPat h p) ↔ OccursInPat i p := by
  cases h; rfl

/-- Cast helper turning a flat `EnvAssign` entry (`d = []`) into an `EnvTerm`. -/
def castFlatEntry {d : Ctx F.toSignature} {s₁ s₂ : F.Srt} (hd : d = []) (hs : s₁ = s₂)
    (u : Term (envSig F.toSignature) (d.map some ++ [none]) (some s₁)) :
    EnvTerm F.toSignature s₂ :=
  match d, hd, u with
  | [], rfl, u => hs ▸ u

def uncastFlatEntry {d : Ctx F.toSignature} {s₁ s₂ : F.Srt} (hd : d = []) (hs : s₁ = s₂)
    (v : EnvTerm F.toSignature s₂) :
    Term (envSig F.toSignature) (d.map some ++ [none]) (some s₁) :=
  match d, hd with
  | [], rfl => hs.symm ▸ v

private theorem castFlatEntry_uncast {d : Ctx F.toSignature} {s₁ s₂ : F.Srt}
    (hd : d = []) (hs : s₁ = s₂) (v : EnvTerm F.toSignature s₂) :
    castFlatEntry hd hs (uncastFlatEntry hd hs v) = v := by
  cases hd; cases hs; rfl

private theorem uncastFlatEntry_cast {d : Ctx F.toSignature} {s₁ s₂ : F.Srt}
    (hd : d = []) (hs : s₁ = s₂)
    (u : Term (envSig F.toSignature) (d.map some ++ [none]) (some s₁)) :
    uncastFlatEntry hd hs (castFlatEntry hd hs u) = u := by
  cases hd; cases hs; rfl

/-- Bijection from flat `EnvAssign F.toSignature M` to `EnvValAssign F (M.map Prod.snd)`. -/
def flatAssignToVal {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M)
    (σ : EnvAssign F.toSignature M) : EnvValAssign F (M.map Prod.snd) :=
  fun j =>
    let i : Fin M.length := ⟨j.1, by simpa using j.isLt⟩
    castFlatEntry (hFlat i) (by simp [i]) (σ i)

/-- Inverse bijection from `EnvValAssign F (M.map Prod.snd)` to flat `EnvAssign`. -/
def valToFlatAssign {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M)
    (env : EnvValAssign F (M.map Prod.snd)) : EnvAssign F.toSignature M :=
  fun i =>
    let j : Fin (M.map Prod.snd).length := ⟨i.1, by simp⟩
    uncastFlatEntry (hFlat i) (by simp [j]) (env j)

theorem flatAssignToVal_valToFlatAssign {M : List (MetaArity F.toSignature)}
    (hFlat : IsFlatMetas M) (env : EnvValAssign F (M.map Prod.snd)) :
    flatAssignToVal hFlat (valToFlatAssign hFlat env) = env := by
  funext j
  simp only [flatAssignToVal, valToFlatAssign]
  exact castFlatEntry_uncast _ _ (env j)

theorem valToFlatAssign_flatAssignToVal {M : List (MetaArity F.toSignature)}
    (hFlat : IsFlatMetas M) (σ : EnvAssign F.toSignature M) :
    valToFlatAssign hFlat (flatAssignToVal hFlat σ) = σ := by
  funext i
  simp only [flatAssignToVal, valToFlatAssign]
  exact uncastFlatEntry_cast _ _ (σ i)

mutual
/-- Translate any closed-in-object-vars schema term over flat metas into `FOPat`. -/
def termToFOPat {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M) :
    {s : F.Srt} → Term (withMetas F.toSignature M) [] s → FOPat F (M.map Prod.snd) s
  | _, .var v => nomatch v
  | _, .op (.inl o) args =>
      .op o (termArgsToFOPat hFlat (F.arity o) args)
  | _, .op (.inr (.mk i)) _ =>
      let j : Fin (M.map Prod.snd).length := ⟨i.1, by simp⟩
      castFOPat (by simp [j]) (.mvar j)
termination_by _ u => termNodes u
decreasing_by simp [termNodes]

def termArgsToFOPat {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M) :
    (as : List F.Srt) →
    Args (withMetas F.toSignature M) (as.map fun s => ([], s)) [] →
    FOPatArgs F (M.map Prod.snd) as
  | [], .nil => .nil
  | _ :: rest, .cons hd tl => .cons (termToFOPat hFlat hd) (termArgsToFOPat hFlat rest tl)
termination_by _ a => argsNodes a
decreasing_by all_goals (simp only [argsNodes]; omega)
end

private theorem joinEnvSub_nil_eq_var {r : Option F.Srt} (u : Term (envSig F.toSignature) [none] r) :
    Mettapedia.OSLF.Binding.bind
      (joinEnvSub (S := F.toSignature) (Δ_env := [none]) [] .nil (.var .zero)) u = u := by
  have hSub : joinEnvSub (S := F.toSignature) (Δ_env := [none]) [] .nil (.var .zero) =
      fun _ v => Term.var v := by
    funext s v
    cases v with
    | zero => rfl
    | succ w => exact nomatch w
  rw [hSub, bind_id]

mutual
/-- Exact evaluation correspondence: `evalPat` on `termToFOPat` equals `instEnvClosed`. -/
theorem evalPat_termToFOPat {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M)
    (σ : EnvAssign F.toSignature M) :
    ∀ {s : F.Srt} (u : Term (withMetas F.toSignature M) [] s),
      evalPat (flatAssignToVal hFlat σ) (termToFOPat hFlat u) = instEnvClosed σ u
  | _, .var v => nomatch v
  | _, .op (.inl o) args => by
      rw [termToFOPat, evalPat]
      conv_rhs => unfold instEnvClosed instEnvUnder instEnvWith
      exact congrArg (Term.op (S := envSig F.toSignature) (.obj o))
        (evalPatArgs_termArgsToFOPat hFlat σ (F.arity o) args)
  | _, .op (.inr (.mk i)) args => by
      rw [termToFOPat, evalPat_castFOPat, evalPat]
      conv_rhs => unfold instEnvClosed instEnvUnder instEnvWith
      simp only [flatAssignToVal]
      have hDeps : (M.get i).1 = [] := hFlat i
      have hGen : ∀ (d : Ctx F.toSignature) (r : F.Srt) (hd : d = [])
          (a : Args (withMetas F.toSignature M) (d.map fun b => ([], b)) [])
          (body : Term (envSig F.toSignature) (d.map some ++ [none]) (some r)),
          ∀ (r' : F.Srt) (hs : r = r'),
          hs.symm ▸ castFlatEntry hd hs body =
            Mettapedia.OSLF.Binding.bind
              (joinEnvSub d
                (instEnvMetaArgsWith σ
                  (weakenVar (S := envSig F.toSignature) (([] : Ctx F.toSignature).map some) .zero)
                  (fun _ v => injPrefix (S := envSig F.toSignature) (([] : Ctx F.toSignature).map some) (mapVarSome v))
                  d a)
                (.var .zero))
              body := by
        intro d r hd a body r' hs
        cases hd; cases hs; cases a
        conv_rhs => unfold instEnvMetaArgsWith
        simp only [castFlatEntry]
        exact (joinEnvSub_nil_eq_var body).symm
      exact hGen (M.get i).1 (M.get i).2 hDeps args (σ i) ((M.map Prod.snd)[i.1]'(by simp)) (by simp)
termination_by _ u => termNodes u
decreasing_by simp [termNodes]

theorem evalPatArgs_termArgsToFOPat {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M)
    (σ : EnvAssign F.toSignature M) :
    ∀ (as : List F.Srt) (args : Args (withMetas F.toSignature M) (as.map fun s => ([], s)) []),
      evalPatArgs (flatAssignToVal hFlat σ) (termArgsToFOPat hFlat as args) =
        instEnvArgsWith σ
          (weakenVar (S := envSig F.toSignature) (([] : Ctx F.toSignature).map some) .zero)
          (fun _ v => injPrefix (S := envSig F.toSignature) (([] : Ctx F.toSignature).map some) (mapVarSome v))
          args
  | [], .nil => by
      rw [termArgsToFOPat]
      conv_rhs => unfold instEnvArgsWith
      rfl
  | _ :: rest, .cons hd tl => by
      rw [termArgsToFOPat, evalPatArgs]
      conv_rhs => unfold instEnvArgsWith
      exact congrArg₂ Args.cons (evalPat_termToFOPat hFlat σ hd)
        (evalPatArgs_termArgsToFOPat hFlat σ rest tl)
termination_by _ a => argsNodes a
decreasing_by all_goals (simp only [argsNodes]; omega)
end

mutual
/-- Occurrence preservation: every occurring metavariable in `u` occurs in `termToFOPat hFlat u`. -/
theorem occursInPat_termToFOPat {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M)
    (i : Fin M.length) :
    ∀ {s : F.Srt} (u : Term (withMetas F.toSignature M) [] s),
      0 < metaCount i u →
      OccursInPat ⟨i.1, by simp⟩ (termToFOPat hFlat u)
  | _, .var v, _ => nomatch v
  | _, .op (.inl o) args, hCnt => by
      rw [termToFOPat, OccursInPat]
      exact occursInPatArgs_termArgsToFOPat hFlat i (F.arity o) args hCnt
  | _, .op (.inr (.mk j)) args, hCnt => by
      have hArgsZero : ∀ (d : Ctx F.toSignature)
          (a : Args (withMetas F.toSignature M) (d.map fun b => ([], b)) []),
          d = [] → metaCountArgs i a = 0 := by
        intro d a hd; cases hd; cases a; rfl
      have hZ := hArgsZero (M.get j).1 args (hFlat j)
      simp only [metaCount, hZ, Nat.add_zero] at hCnt
      have hji : j = i := by by_contra hne; simp [hne] at hCnt
      subst hji
      rw [termToFOPat, occursInPat_castFOPat, OccursInPat]
termination_by _ u _ => termNodes u
decreasing_by simp [termNodes]

theorem occursInPatArgs_termArgsToFOPat {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M)
    (i : Fin M.length) :
    ∀ (as : List F.Srt) (args : Args (withMetas F.toSignature M) (as.map fun s => ([], s)) []),
      0 < metaCountArgs i args →
      OccursInPatArgs ⟨i.1, by simp⟩ (termArgsToFOPat hFlat as args)
  | [], .nil, hCnt => by simp [metaCountArgs] at hCnt
  | _ :: rest, .cons hd tl, hCnt => by
      rw [termArgsToFOPat, OccursInPatArgs]
      simp only [metaCountArgs] at hCnt
      by_cases h1 : 0 < metaCount i hd
      · exact .inl (occursInPat_termToFOPat hFlat i hd h1)
      · exact .inr (occursInPatArgs_termArgsToFOPat hFlat i rest tl (by omega))
termination_by _ a _ => argsNodes a
decreasing_by all_goals (simp only [argsNodes]; omega)
end

/-- Translate a flat `HOPremise` into an `SSPremise`. -/
def premiseToSSPremise {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M)
    (p : HOPremise F.toSignature Judg M []) (hp : IsFlatPremise p) :
    SSPremise F Judg (M.map Prod.snd) :=
  match p, hp with
  | .eq s t₁ t₂, _ => .eq s (termToFOPat hFlat t₁) (termToFOPat hFlat t₂)
  | .step s t₁ t₂, _ => .step s (termToFOPat hFlat t₁) (termToFOPat hFlat t₂)
  | .judg j s t, _ => .judg j s (termToFOPat hFlat t)
  | .absent j s t, _ => .absent j s (termToFOPat hFlat t)

/-- Translate a list of flat `HOPremise`s into `List SSPremise`. -/
def premisesToSSPremises {M : List (MetaArity F.toSignature)} (hFlat : IsFlatMetas M) :
    (ps : List (HOPremise F.toSignature Judg M [])) →
    (∀ p ∈ ps, IsFlatPremise p) → List (SSPremise F Judg (M.map Prod.snd))
  | [], _ => []
  | p :: rest, hAll =>
      premiseToSSPremise hFlat p (hAll p List.mem_cons_self) ::
        premisesToSSPremises hFlat rest (fun q hq => hAll q (List.mem_cons_of_mem _ hq))

/-- Translate a flat `HOEquation` into an `SSEquation`. -/
def toSSEq (e : HOEquation F.toSignature Judg) (hFlat : IsFlatMetas e.metas)
    (hPrems : ∀ p ∈ e.premises, IsFlatPremise p) : SSEquation F Judg where
  metas := e.metas.map Prod.snd
  sort := e.sort
  lhs := termToFOPat hFlat e.lhs
  rhs := termToFOPat hFlat e.rhs
  premises := premisesToSSPremises hFlat e.premises hPrems
  lhsAllMetas := fun j =>
    let i : Fin e.metas.length := ⟨j.1, by simpa using j.isLt⟩
    occursInPat_termToFOPat hFlat i e.lhs (e.lhsAllMetas i)
  rhsAllMetas := fun j =>
    let i : Fin e.metas.length := ⟨j.1, by simpa using j.isLt⟩
    occursInPat_termToFOPat hFlat i e.rhs (e.rhsAllMetas i)

/-- Translate a flat `HORewriteRule` into an `SSRewriteRule`. -/
def toSSRw (r : HORewriteRule F.toSignature Judg) (hFlat : IsFlatMetas r.metas)
    (hPrems : ∀ p ∈ r.premises, IsFlatPremise p) : SSRewriteRule F Judg where
  metas := r.metas.map Prod.snd
  sort := r.sort
  lhs := termToFOPat hFlat r.lhs
  rhs := termToFOPat hFlat r.rhs
  premises := premisesToSSPremises hFlat r.premises hPrems
  lhsAllMetas := fun j =>
    let i : Fin r.metas.length := ⟨j.1, by simpa using j.isLt⟩
    occursInPat_termToFOPat hFlat i r.lhs (r.lhsAllMetas i)

/-- Translate a flat `HOInferenceRule` into an `SSInferenceRule`. -/
def toSSInf (inf : HOInferenceRule F.toSignature Judg) (hFlat : IsFlatMetas inf.metas)
    (hPrems : ∀ p ∈ inf.premises, IsFlatPremise p) : SSInferenceRule F Judg where
  head := inf.head
  metas := inf.metas.map Prod.snd
  sort := inf.sort
  lhs := termToFOPat hFlat inf.lhs
  premises := premisesToSSPremises hFlat inf.premises hPrems
  lhsAllMetas := fun j =>
    let i : Fin inf.metas.length := ⟨j.1, by simpa using j.isLt⟩
    occursInPat_termToFOPat hFlat i inf.lhs (inf.lhsAllMetas i)

/-- Map a list using a membership-dependent function. -/
def mapMem {α β : Type} : (xs : List α) → ((x : α) → x ∈ xs → β) → List β
  | [], _ => []
  | x :: xs, f => f x List.mem_cons_self :: mapMem xs (fun y hy => f y (List.mem_cons_of_mem _ hy))

private theorem mem_mapMem_iff {α β : Type} (xs : List α) (f : (x : α) → x ∈ xs → β) (b : β) :
    b ∈ mapMem xs f ↔ ∃ (x : α) (hx : x ∈ xs), f x hx = b := by
  induction xs with
  | nil => simp [mapMem]
  | cons a rest ih =>
      simp only [mapMem, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨a, .inl rfl, rfl⟩
        · exact ⟨x, .inr hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases hx with rfl | hIn
        · exact .inl rfl
        · exact .inr ⟨x, hIn, rfl⟩

/-- Compile any flat-frame `FiniteHOTheory` at stratum `k` into a `SmallStepTheory`
(including exactly the inferences with `T.rank inf.head ≤ k`). -/
def toSmallStepTheory (T : FiniteHOTheory F.toSignature Judg) (hFlat : IsFlatHOTheory T)
    (k : ℕ) : SmallStepTheory F Judg where
  equations := mapMem T.equations fun e he => toSSEq e (hFlat.1 e he).1 (hFlat.1 e he).2
  rewrites := mapMem T.rewrites fun r hr => toSSRw r (hFlat.2.1 r hr).1 (hFlat.2.1 r hr).2
  inferences := mapMem (T.inferences.filter fun inf => decide (T.rank inf.head ≤ k)) fun inf hinf =>
    have hMem : inf ∈ T.inferences := (List.mem_filter.mp hinf).1
    toSSInf inf (hFlat.2.2 inf hMem).1 (hFlat.2.2 inf hMem).2

/-- Translate an `EnvGoal` (other than internal `.hypLookup`) into `SSJudgForm`. -/
def envGoalToSSJudgForm : EnvGoal F.toSignature Judg → Option (SSJudgForm F Judg)
  | .eqStep s u₁ u₂ => some (.eqStep s u₁ u₂)
  | .rwStep s u₁ u₂ => some (.rwStep s u₁ u₂)
  | .eq s u₁ u₂ => some (.goal (.eq s u₁ u₂))
  | .step s u₁ u₂ => some (.goal (.step s u₁ u₂))
  | .judg j s u => some (.goal (.judg j s u))
  | .absent j s u => some (.goal (.absent j s u))
  | .hypLookup _ _ _ => none

/-- Translate a top-level `TheoryGoal` (`.eq`, `.step`, `.judg`, `.absent`) into an `SSGoal`. -/
def packTheoryGoalToSSGoal {Γ : Ctx F.toSignature} :
    TheoryGoal F.toSignature Judg Γ → Option (SSGoal F Judg)
  | .eq s t₁ t₂ => some (.eq s (packTerm t₁) (packTerm t₂))
  | .step s t₁ t₂ => some (.step s (packTerm t₁) (packTerm t₂))
  | .judg j s t => some (.judg j s (packTerm t))
  | .absent j s t => some (.absent j s (packTerm t))
  | _ => none

/-- Every packaged term `packTerm t` (at ANY ambient binder depth `Γ.length`!) is
Church-frame β-normal (`frameBetaNorm (packTerm t) = packTerm t`). -/
theorem frameBetaNorm_packTerm [DecidableEq F.Srt] {Γ : Ctx F.toSignature} {s : F.Srt}
    (t : Term F.toSignature Γ s) :
    frameBetaNorm (packTerm t) = packTerm t := by
  unfold packTerm
  rw [frameBetaNorm_packTermWith]
  congr 1
  funext r w
  exact frameBetaNorm_fProj_var r .zero (varDepth w)

/-- Predicate stating that an `EnvTerm` is Church-frame β-normal. -/
def IsFrameNormal [DecidableEq F.Srt] {s : F.Srt} (u : EnvTerm F.toSignature s) : Prop :=
  frameBetaNorm u = u

private theorem frameBetaNormArgs_plugEnvArgs [DecidableEq F.Srt] :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (u : EnvTerm F.toSignature as[idx])
      (sibs : Args (envSig F.toSignature) (envObjArity F (removeAt as idx)) [none]),
      frameBetaNormArgs (plugEnvArgs idx u sibs) =
        plugEnvArgs idx (frameBetaNorm u) (frameBetaNormArgs sibs)
  | _ :: _, ⟨0, _⟩, _, _ => rfl
  | _ :: _, ⟨k + 1, hk⟩, u, .cons hd rest => by
      simp only [plugEnvArgs, frameBetaNormArgs,
        frameBetaNormArgs_plugEnvArgs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ u rest]

mutual
private theorem frameNormal_of_occurs [DecidableEq F.Srt] {ms : List F.Srt}
    (env : EnvValAssign F ms) (i : Fin ms.length) :
    ∀ {s : F.Srt} (p : FOPat F ms s),
      OccursInPat i p → IsFrameNormal (evalPat env p) → IsFrameNormal (env i)
  | _, .mvar j, hOcc, hNorm => by
      cases hOcc; exact hNorm
  | _, .op o args, hOcc, hNorm => by
      simp only [IsFrameNormal, evalPat, frameBetaNorm, frameBetaNormOp, Term.op.injEq,
        heq_eq_eq, true_and] at hNorm
      exact frameNormal_of_occursArgs env i args hOcc hNorm

private theorem frameNormal_of_occursArgs [DecidableEq F.Srt] {ms : List F.Srt}
    (env : EnvValAssign F ms) (i : Fin ms.length) :
    ∀ {as : List F.Srt} (args : FOPatArgs F ms as),
      OccursInPatArgs i args →
      frameBetaNormArgs (evalPatArgs env args) = evalPatArgs env args →
      IsFrameNormal (env i)
  | _, .nil, hOcc, _ => False.elim hOcc
  | _, .cons hd tl, hOcc, hNorm => by
      simp only [evalPatArgs, frameBetaNormArgs] at hNorm
      have hp := Args.cons.inj hNorm
      rcases hOcc with h1 | h2
      · exact frameNormal_of_occurs env i hd h1 hp.1
      · exact frameNormal_of_occursArgs env i tl h2 hp.2
end

mutual
private theorem frameNormal_evalPat [DecidableEq F.Srt] {ms : List F.Srt}
    (env : EnvValAssign F ms) (hAll : ∀ i, IsFrameNormal (env i)) :
    ∀ {s : F.Srt} (p : FOPat F ms s), IsFrameNormal (evalPat env p)
  | _, .mvar i => hAll i
  | _, .op o args => by
      simp only [IsFrameNormal, evalPat, frameBetaNorm, frameBetaNormOp]
      exact congrArg (Term.op (S := envSig F.toSignature) (.obj o))
        (frameNormal_evalPatArgs env hAll args)

private theorem frameNormal_evalPatArgs [DecidableEq F.Srt] {ms : List F.Srt}
    (env : EnvValAssign F ms) (hAll : ∀ i, IsFrameNormal (env i)) :
    ∀ {as : List F.Srt} (args : FOPatArgs F ms as),
      frameBetaNormArgs (evalPatArgs env args) = evalPatArgs env args
  | _, .nil => rfl
  | _, .cons hd tl => by
      simp only [evalPatArgs, frameBetaNormArgs]
      exact congrArg₂ Args.cons (frameNormal_evalPat env hAll hd)
        (frameNormal_evalPatArgs env hAll tl)
end

/-- Background multiset exactness hypothesis for stratum `k`:
at stratum `0`, no `absent` can fire; at stratum `k + 1`, `BG` materializes the exact
stratum-`k` truth of every strictly lower-ranked judgment under `H`. -/
def BgExactForStratum [DecidableEq F.Srt] [Fintype F.Srt] [∀ s, Fintype (F.Op s)] [Fintype Judg]
    (T : FiniteHOTheory F.toSignature Judg) (k : ℕ) (H : EnvHyps F.toSignature Judg)
    (BG : SSBg F Judg) : Prop :=
  match k with
  | 0 => True
  | k' + 1 =>
      ∀ (j : Judg) (s : F.Srt) (u : EnvTerm F.toSignature s),
        T.rank j < k' + 1 →
        ((⟨j, s, u⟩ : Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s) ∈ BG ↔
          FHOProgramDerives (compileFiniteHO T) T.rank k' H (.judg j s u))

/-- Stratum validity of a goal: any top-level `absent j` must sit strictly below stratum `k`. -/
def GoalStratumValid (T : FiniteHOTheory F.toSignature Judg) (k : ℕ) :
    EnvGoal F.toSignature Judg → Prop
  | .absent j _ _ => T.rank j < k
  | _ => True

private theorem liftEnvHyps_nil (H : EnvHyps F.toSignature Judg) :
    liftEnvHyps ([] : Ctx F.toSignature) H = H := by
  induction H with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨j, s, u⟩
      simp only [liftEnvHyps, List.map_cons, List.length_nil]
      refine congrArg₂ List.cons ?_ ih
      have hSub : shiftEnvN (S := F.toSignature) 0 = fun _ v => Term.var v := by
        funext r v; cases v with | zero => rfl | succ w => exact nomatch w
      rw [hSub, bind_id]

private theorem bind_enterSub_nil {r : Option F.Srt} (u : Term (envSig F.toSignature) [none] r) :
    Mettapedia.OSLF.Binding.bind (enterSub (S := F.toSignature) []) u = u := by
  exact bind_id u

private theorem bind_exitSub_nil {r : Option F.Srt} (u : Term (envSig F.toSignature) [none] r) :
    Mettapedia.OSLF.Binding.bind (exitSub (S := F.toSignature) []) u = u := by
  have hSub : exitSub (S := F.toSignature) [] = fun _ v => Term.var v := by
    funext s v; cases v with | zero => rfl | succ w => exact nomatch w
  rw [hSub, bind_id]

private theorem fhoProgramDerivesAtN_mono [DecidableEq F.Srt]
    {P : FiniteHOProgram F.toSignature Judg} {k : ℕ} {rank : Judg → ℕ}
    {prevD : Option (EnvHyps F.toSignature Judg → EnvGoal F.toSignature Judg → Prop)} :
    ∀ {n m : ℕ}, n ≤ m → ∀ {H : EnvHyps F.toSignature Judg} {g : EnvGoal F.toSignature Judg},
      FHOProgramDerivesAtN P k rank prevD n H g →
      FHOProgramDerivesAtN P k rank prevD m H g
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, 0, hle, _, _, _ => by omega
  | n + 1, m + 1, hle, _, _, h => by
      have hM : ∀ H' g', FHOProgramDerivesAtN P k rank prevD n H' g' →
          FHOProgramDerivesAtN P k rank prevD m H' g' :=
        fun _ _ h' => fhoProgramDerivesAtN_mono (Nat.le_of_succ_le_succ hle) h'
      have hArgs : ∀ {as} {idx : Fin as.length}
          {R₁ R₂ : ∀ (_bs : Ctx F.toSignature) (r : F.Srt), EnvTerm F.toSignature r → EnvTerm F.toSignature r → Prop}
          (_ : ∀ bs r u v, R₁ bs r u v → R₂ bs r u v) {a b},
          EnvArgsStepAt R₁ as idx a b → EnvArgsStepAt R₂ as idx a b := by
        intro as idx R₁ R₂ hImp a b ha
        induction ha with
        | zero tl h1 h2 => exact .zero tl (hImp _ _ _ _ h1) h2
        | succ hd _ ih => exact .succ hd ih
      have hPrem : ∀ {M : List (MetaArity F.toSignature)} (σ : EnvAssign F.toSignature M)
          {Ξ : Ctx F.toSignature} (H' : EnvHyps F.toSignature Judg) (p : HOPremise F.toSignature Judg M Ξ),
          EnvPremiseEval P (FHOProgramDerivesAtN P k rank prevD n) σ H' p →
          EnvPremiseEval P (FHOProgramDerivesAtN P k rank prevD m) σ H' p := by
        intro M σ Ξ H' p hp
        induction p generalizing H' with
        | eq _ _ _ => exact hM _ _ hp
        | step _ _ _ => exact hM _ _ hp
        | judg _ _ _ => exact hM _ _ hp
        | absent _ _ _ => exact hM _ _ hp
        | freshWith _ _ _ _ _ ih => exact ⟨hp.1, hp.2.1, ih _ hp.2.2⟩
      cases h with
      | hypStart hR h1 => exact .hypStart hR (hM _ _ h1)
      | hypHit hR => exact .hypHit hR
      | hypSkip hR h1 => exact .hypSkip hR (hM _ _ h1)
      | exchangeStay u hR => exact .exchangeStay u hR
      | exchangeStep hR h1 h2 => exact .exchangeStep hR (hM _ _ h1) (hM _ _ h2)
      | stepMod hR h1 h2 h3 => exact .stepMod hR (hM _ _ h1) (hM _ _ h2) (hM _ _ h3)
      | congEq o idx hR1 hR2 hA =>
          exact .congEq o idx hR1 hR2 (hArgs (fun _ _ _ _ h1 => hM _ _ h1) hA)
      | congRw o idx hR1 hR2 hA =>
          exact .congRw o idx hR1 hR2 (hArgs (fun _ _ _ _ h1 => hM _ _ h1) hA)
      | eqFwd hR σ hp => exact .eqFwd hR σ (fun p hpm => hPrem σ _ p (hp p hpm))
      | eqRev hR σ hp => exact .eqRev hR σ (fun p hpm => hPrem σ _ p (hp p hpm))
      | rwRule hR σ hp => exact .rwRule hR σ (fun p hpm => hPrem σ _ p (hp p hpm))
      | infRule hR hRk σ hp => exact .infRule hR hRk σ (fun p hpm => hPrem σ _ p (hp p hpm))
      | absentH hR hP hRk hNot => exact .absentH hR hP hRk hNot

private theorem fhoProgramDerives_of_step [DecidableEq F.Srt]
    {P : FiniteHOProgram F.toSignature Judg} {k : ℕ} {rank : Judg → ℕ}
    {prevD : Option (EnvHyps F.toSignature Judg → EnvGoal F.toSignature Judg → Prop)}
    {H : EnvHyps F.toSignature Judg} {g : EnvGoal F.toSignature Judg}
    (hStep : FHOProgramStep P k rank prevD (FHOProgramDerivesAt P k rank prevD) H g) :
    FHOProgramDerivesAt P k rank prevD H g := by
  have hGen : ∀ {M : List (MetaArity F.toSignature)} (σ : EnvAssign F.toSignature M)
      {Ξ} (H' : EnvHyps F.toSignature Judg) (q : HOPremise F.toSignature Judg M Ξ),
      EnvPremiseEval P (FHOProgramDerivesAt P k rank prevD) σ H' q →
      ∃ n, EnvPremiseEval P (FHOProgramDerivesAtN P k rank prevD n) σ H' q := by
    intro M σ Ξ H' q hq
    induction q generalizing H' with
    | eq _ _ _ => exact hq
    | step _ _ _ => exact hq
    | judg _ _ _ => exact hq
    | absent _ _ _ => exact hq
    | freshWith _ _ _ _ _ ih =>
        obtain ⟨n, hn⟩ := ih _ hq.2.2
        exact ⟨n, hq.1, hq.2.1, hn⟩
  have hMonoP : ∀ {M : List (MetaArity F.toSignature)} (σ : EnvAssign F.toSignature M)
      {n m : ℕ} (_ : n ≤ m) {Ξ} (H' : EnvHyps F.toSignature Judg)
      (q : HOPremise F.toSignature Judg M Ξ),
      EnvPremiseEval P (FHOProgramDerivesAtN P k rank prevD n) σ H' q →
      EnvPremiseEval P (FHOProgramDerivesAtN P k rank prevD m) σ H' q := by
    intro M σ n m hle Ξ H' q hq
    induction q generalizing H' with
    | eq _ _ _ => exact fhoProgramDerivesAtN_mono hle hq
    | step _ _ _ => exact fhoProgramDerivesAtN_mono hle hq
    | judg _ _ _ => exact fhoProgramDerivesAtN_mono hle hq
    | absent _ _ _ => exact fhoProgramDerivesAtN_mono hle hq
    | freshWith _ _ _ _ _ ihq => exact ⟨hq.1, hq.2.1, ihq _ hq.2.2⟩
  have hAllN : ∀ {M : List (MetaArity F.toSignature)} (σ : EnvAssign F.toSignature M)
      (ps : List (HOPremise F.toSignature Judg M [])),
      (∀ p ∈ ps, EnvPremiseEval P (FHOProgramDerivesAt P k rank prevD) σ (Ξ := []) H p) →
      ∃ N, ∀ p ∈ ps, EnvPremiseEval P (FHOProgramDerivesAtN P k rank prevD N) σ (Ξ := []) H p := by
    intro M σ ps hps
    induction ps with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons p rest ih =>
        obtain ⟨n1, hn1⟩ := hGen σ H p (hps p List.mem_cons_self)
        obtain ⟨n2, hn2⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        refine ⟨max n1 n2, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hIn
        · exact hMonoP σ (Nat.le_max_left _ _) H q hn1
        · exact hMonoP σ (Nat.le_max_right _ _) H q (hn2 q hIn)
  cases hStep with
  | hypStart hR h1 => obtain ⟨n, hn⟩ := h1; exact ⟨n + 1, .hypStart hR hn⟩
  | hypHit hR => exact ⟨1, .hypHit hR⟩
  | hypSkip hR h1 => obtain ⟨n, hn⟩ := h1; exact ⟨n + 1, .hypSkip hR hn⟩
  | exchangeStay u hR => exact ⟨1, .exchangeStay u hR⟩
  | exchangeStep hR h1 h2 =>
      obtain ⟨n1, hn1⟩ := h1; obtain ⟨n2, hn2⟩ := h2
      exact ⟨max n1 n2 + 1, .exchangeStep hR
        (fhoProgramDerivesAtN_mono (Nat.le_max_left _ _) hn1)
        (fhoProgramDerivesAtN_mono (Nat.le_max_right _ _) hn2)⟩
  | stepMod hR h1 h2 h3 =>
      obtain ⟨n1, hn1⟩ := h1; obtain ⟨n2, hn2⟩ := h2; obtain ⟨n3, hn3⟩ := h3
      exact ⟨max n1 (max n2 n3) + 1, .stepMod hR
        (fhoProgramDerivesAtN_mono (Nat.le_max_left _ _) hn1)
        (fhoProgramDerivesAtN_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn2)
        (fhoProgramDerivesAtN_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn3)⟩
  | congEq o idx hR1 hR2 hA =>
      have hL : ∀ {as} {i : Fin as.length} {a b},
          EnvArgsStepAt (fun bs r u v => FHOProgramDerivesAt P k rank prevD (liftEnvHyps bs H) (.eqStep r u v)) as i a b →
          ∃ n, EnvArgsStepAt (fun bs r u v => FHOProgramDerivesAtN P k rank prevD n (liftEnvHyps bs H) (.eqStep r u v)) as i a b := by
        intro as i a b ha
        induction ha with
        | zero tl h1 h2 => obtain ⟨n, hn⟩ := h1; exact ⟨n, .zero tl hn h2⟩
        | succ hd _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n, .succ hd hn⟩
      obtain ⟨n, hn⟩ := hL hA
      exact ⟨n + 1, .congEq o idx hR1 hR2 hn⟩
  | congRw o idx hR1 hR2 hA =>
      have hL : ∀ {as} {i : Fin as.length} {a b},
          EnvArgsStepAt (fun bs r u v => FHOProgramDerivesAt P k rank prevD (liftEnvHyps bs H) (.rwStep r u v)) as i a b →
          ∃ n, EnvArgsStepAt (fun bs r u v => FHOProgramDerivesAtN P k rank prevD n (liftEnvHyps bs H) (.rwStep r u v)) as i a b := by
        intro as i a b ha
        induction ha with
        | zero tl h1 h2 => obtain ⟨n, hn⟩ := h1; exact ⟨n, .zero tl hn h2⟩
        | succ hd _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n, .succ hd hn⟩
      obtain ⟨n, hn⟩ := hL hA
      exact ⟨n + 1, .congRw o idx hR1 hR2 hn⟩
  | eqFwd hR σ hp =>
      obtain ⟨N, hN⟩ := hAllN σ _ hp
      exact ⟨N + 1, .eqFwd hR σ hN⟩
  | eqRev hR σ hp =>
      obtain ⟨N, hN⟩ := hAllN σ _ hp
      exact ⟨N + 1, .eqRev hR σ hN⟩
  | rwRule hR σ hp =>
      obtain ⟨N, hN⟩ := hAllN σ _ hp
      exact ⟨N + 1, .rwRule hR σ hN⟩
  | infRule hR hRk σ hp =>
      obtain ⟨N, hN⟩ := hAllN σ _ hp
      exact ⟨N + 1, .infRule hR hRk σ hN⟩
  | absentH hR hP hRk hNot => exact ⟨1, .absentH hR hP hRk hNot⟩

private theorem hypLookup_of_mem [DecidableEq F.Srt] [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    [Fintype Judg] (T : FiniteHOTheory F.toSignature Judg) (k : ℕ)
    {H : EnvHyps F.toSignature Judg} {j : Judg} {s : F.Srt} {u : EnvTerm F.toSignature s}
    (hm : (⟨j, s, u⟩ : Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s) ∈ H) :
    FHOProgramDerives (compileFiniteHO T) T.rank k H (.hypLookup j s u) := by
  have hHit : FiniteHORule.hypHit ∈ (compileFiniteHO T).rules := by simp [compileFiniteHO]
  have hSkip : FiniteHORule.hypSkip ∈ (compileFiniteHO T).rules := by simp [compileFiniteHO]
  cases k with
  | zero =>
      induction H with
      | nil => exact nomatch hm
      | cons hd tl ih =>
          rcases List.mem_cons.mp hm with rfl | hIn
          · exact ⟨1, .hypHit hHit⟩
          · obtain ⟨n, hn⟩ := ih hIn
            exact ⟨n + 1, .hypSkip hSkip hn⟩
  | succ k' =>
      induction H with
      | nil => exact nomatch hm
      | cons hd tl ih =>
          rcases List.mem_cons.mp hm with rfl | hIn
          · exact ⟨1, .hypHit hHit⟩
          · obtain ⟨n, hn⟩ := ih hIn
            exact ⟨n + 1, .hypSkip hSkip hn⟩

private theorem mem_of_hypLookup [DecidableEq F.Srt]
    {P : FiniteHOProgram F.toSignature Judg} {k : ℕ} {rank : Judg → ℕ}
    {prevD : Option (EnvHyps F.toSignature Judg → EnvGoal F.toSignature Judg → Prop)} :
    ∀ {n : ℕ} {H : EnvHyps F.toSignature Judg} {j : Judg} {s : F.Srt} {u : EnvTerm F.toSignature s},
      FHOProgramDerivesAtN P k rank prevD n H (.hypLookup j s u) →
      (⟨j, s, u⟩ : Σ _ : Judg, Σ s : F.Srt, EnvTerm F.toSignature s) ∈ H
  | 0, _, _, _, _, h => False.elim h
  | n + 1, H, j, s, u, h => by
      generalize hG : EnvGoal.hypLookup (S := F.toSignature) j s u = G at h
      cases h with
      | hypHit _ => cases hG; exact List.mem_cons_self
      | hypSkip _ hTail => cases hG; exact List.mem_cons_of_mem _ (mem_of_hypLookup hTail)
      | _ => cases hG

private theorem envArgsStepAt_iff_plugEnvArgs [DecidableEq F.Srt]
    {R : ∀ (_bs : Ctx F.toSignature) (r : F.Srt), EnvTerm F.toSignature r → EnvTerm F.toSignature r → Prop} :
    ∀ {as : List F.Srt} (idx : Fin as.length)
      (args args' : Args (envSig F.toSignature) (envObjArity F as) [none]),
      EnvArgsStepAt (S := F.toSignature) R
        (as.map fun s => ([], s)) ⟨idx.1, by simp⟩ args args' ↔
        ∃ u u' sibs, args = plugEnvArgs idx u sibs ∧
          args' = plugEnvArgs idx (frameBetaNorm u') sibs ∧ R [] as[idx] u u'
  | [], idx, _, _ => idx.elim0
  | s :: rest, ⟨0, _⟩, .cons hd tl, .cons hd' tl' => by
      constructor
      · intro h
        cases h with
        | zero _ hR hEq =>
            rw [bind_enterSub_nil] at hR
            rw [bind_exitSub_nil] at hEq
            exact ⟨hd, _, tl, rfl, by rw [hEq]; rfl, hR⟩
      · rintro ⟨u, u', sibs, h1, h2, hR⟩
        rcases Args.cons.inj h1 with ⟨rfl, rfl⟩
        rcases Args.cons.inj h2 with ⟨rfl, rfl⟩
        exact EnvArgsStepAt.zero (R := R) (bs := []) tl'
          (by rw [bind_enterSub_nil]; exact hR) (by rw [bind_exitSub_nil])
  | s :: rest, ⟨m + 1, hm⟩, .cons hd tl, .cons hd' tl' => by
      have hRec := envArgsStepAt_iff_plugEnvArgs (R := R) ⟨m, Nat.lt_of_succ_lt_succ hm⟩ tl tl'
      constructor
      · intro h
        cases h with
        | succ _ hTl =>
            obtain ⟨u, u', sibs, h1, h2, hR⟩ := hRec.mp hTl
            exact ⟨u, u', .cons hd sibs, by rw [h1]; rfl, by rw [h2]; rfl, hR⟩
      · rintro ⟨u, u', sibs, h1, h2, hR⟩
        have hCons : ∀ (a : Args (envSig F.toSignature)
            (([], some s) :: envObjArity F (removeAt rest ⟨m, Nat.lt_of_succ_lt_succ hm⟩)) [none]),
            ∃ sh st, a = .cons sh st := fun
          | .cons sh st => ⟨sh, st, rfl⟩
        obtain ⟨sh, st, rfl⟩ := hCons sibs
        rcases Args.cons.inj h1 with ⟨rfl, rfl⟩
        rcases Args.cons.inj h2 with ⟨rfl, rfl⟩
        exact EnvArgsStepAt.succ (R := R) (bs := []) hd'
          (hRec.mpr ⟨u, u', st, rfl, rfl, hR⟩)

/-- **Core Flat-Frame Semantic Equivalence (`fhoProgramDerives_iff_ssDerives`)**:
For any flat-frame `FiniteHOTheory T` over a finite `FOSig` `F`, any stratum `k : ℕ`,
any `H : EnvHyps`, any `BG` exact for stratum `k` under `H`, and any stratum-valid goal `g`
whose input term is Church-frame β-normal (`IsFrameNormal`), `compileFiniteHO T` derives `g`
if and only if `toSmallStepTheory T hFlat k` derives the corresponding `SSJudgForm`! -/
theorem fhoProgramDerives_iff_ssDerives
    [DecidableEq F.Srt] [Fintype F.Srt] [∀ s, Fintype (F.Op s)] [Fintype Judg]
    (T : FiniteHOTheory F.toSignature Judg) (hFlat : IsFlatHOTheory T)
    (k : ℕ) (H : EnvHyps F.toSignature Judg) (BG : SSBg F Judg)
    (hBg : BgExactForStratum T k H BG) :
    let T' := toSmallStepTheory T hFlat k
    (∀ {s} {u₁ u₂ : EnvTerm F.toSignature s}, IsFrameNormal u₁ →
      (FHOProgramDerives (compileFiniteHO T) T.rank k H (.eqStep s u₁ u₂) ↔
        SSDerives T' BG H (.eqStep s u₁ u₂))) ∧
    (∀ {s} {u₁ u₂ : EnvTerm F.toSignature s}, IsFrameNormal u₁ →
      (FHOProgramDerives (compileFiniteHO T) T.rank k H (.eq s u₁ u₂) ↔
        SSDerives T' BG H (.goal (.eq s u₁ u₂)))) ∧
    (∀ {s} {u₁ u₂ : EnvTerm F.toSignature s}, IsFrameNormal u₁ →
      (FHOProgramDerives (compileFiniteHO T) T.rank k H (.rwStep s u₁ u₂) ↔
        SSDerives T' BG H (.rwStep s u₁ u₂))) ∧
    (∀ {s} {u₁ u₂ : EnvTerm F.toSignature s}, IsFrameNormal u₁ →
      (FHOProgramDerives (compileFiniteHO T) T.rank k H (.step s u₁ u₂) ↔
        SSDerives T' BG H (.goal (.step s u₁ u₂)))) ∧
    (∀ {j : Judg} {s : F.Srt} {u : EnvTerm F.toSignature s}, IsFrameNormal u →
      (FHOProgramDerives (compileFiniteHO T) T.rank k H (.judg j s u) ↔
        SSDerives T' BG H (.goal (.judg j s u)))) ∧
    (∀ {j : Judg} {s : F.Srt} {u : EnvTerm F.toSignature s}, T.rank j < k →
      (FHOProgramDerives (compileFiniteHO T) T.rank k H (.absent j s u) ↔
        SSDerives T' BG H (.goal (.absent j s u)))) := by
  intro T'
  let prevD : Option (EnvHyps F.toSignature Judg → EnvGoal F.toSignature Judg → Prop) :=
    match k with | 0 => none | k' + 1 => some (FHOProgramDerives (compileFiniteHO T) T.rank k')
  have hFHO_eq : ∀ H' g', FHOProgramDerives (compileFiniteHO T) T.rank k H' g' ↔
      FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD H' g' := by
    cases k <;> intro H' g' <;> rfl
  -- Forward direction (FHOProgramDerivesAtN → SSDerives ∧ IsFrameNormal output).
  have hFwd : ∀ n,
      (∀ {s} {u₁ u₂ : EnvTerm F.toSignature s}, IsFrameNormal u₁ →
        FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevD n H (.eqStep s u₁ u₂) →
        SSDerives T' BG H (.eqStep s u₁ u₂) ∧ IsFrameNormal u₂) ∧
      (∀ {s} {u₁ u₂ : EnvTerm F.toSignature s}, IsFrameNormal u₁ →
        FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevD n H (.eq s u₁ u₂) →
        SSDerives T' BG H (.goal (.eq s u₁ u₂)) ∧ IsFrameNormal u₂) ∧
      (∀ {s} {u₁ u₂ : EnvTerm F.toSignature s}, IsFrameNormal u₁ →
        FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevD n H (.rwStep s u₁ u₂) →
        SSDerives T' BG H (.rwStep s u₁ u₂) ∧ IsFrameNormal u₂) ∧
      (∀ {s} {u₁ u₂ : EnvTerm F.toSignature s}, IsFrameNormal u₁ →
        FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevD n H (.step s u₁ u₂) →
        SSDerives T' BG H (.goal (.step s u₁ u₂)) ∧ IsFrameNormal u₂) ∧
      (∀ {j : Judg} {s : F.Srt} {u : EnvTerm F.toSignature s}, IsFrameNormal u →
        FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevD n H (.judg j s u) →
        SSDerives T' BG H (.goal (.judg j s u))) ∧
      (∀ {j : Judg} {s : F.Srt} {u : EnvTerm F.toSignature s},
        FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevD n H (.absent j s u) →
        SSDerives T' BG H (.goal (.absent j s u))) := by
    intro n
    induction n with
    | zero =>
        exact ⟨fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
          fun _ h => False.elim h, fun _ h => False.elim h, fun h => False.elim h⟩
    | succ m ih =>
        -- Helper: translating flat premises given `IsFrameNormal` for all metas of `σ`.
        have hPremsFwd : ∀ {M : List (MetaArity F.toSignature)} (hM : IsFlatMetas M)
            (σ : EnvAssign F.toSignature M)
            (hNormEnv : ∀ j, IsFrameNormal (flatAssignToVal hM σ j))
            (ps : List (HOPremise F.toSignature Judg M [])) (hFl : ∀ p ∈ ps, IsFlatPremise p),
            (∀ p ∈ ps, EnvPremiseEval (compileFiniteHO T) (FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevD m) σ (Ξ := []) H p) →
            ∀ q ∈ premisesToSSPremises hM ps hFl, SSDerives T' BG H (.goal (evalPremise (flatAssignToVal hM σ) q)) := by
          intro M hM σ hNormEnv ps hFl hEv
          induction ps with
          | nil => intro _ h; exact nomatch h
          | cons p rest ihP =>
              intro q hq
              simp only [premisesToSSPremises, List.mem_cons] at hq
              rcases hq with rfl | hIn
              · have hpFl := hFl p List.mem_cons_self
                have hpEv := hEv p List.mem_cons_self
                cases p with
                | eq s t₁ t₂ =>
                    simp only [EnvPremiseEval] at hpEv
                    rw [bind_enterSub_nil, bind_enterSub_nil] at hpEv
                    simp only [premiseToSSPremise, evalPremise, evalPat_termToFOPat]
                    have hN1 : IsFrameNormal (instEnvClosed σ t₁) := by
                      rw [← evalPat_termToFOPat hM σ t₁]; exact frameNormal_evalPat _ hNormEnv _
                    exact (ih.2.1 hN1 hpEv).1
                | step s t₁ t₂ =>
                    simp only [EnvPremiseEval] at hpEv
                    rw [bind_enterSub_nil, bind_enterSub_nil] at hpEv
                    simp only [premiseToSSPremise, evalPremise, evalPat_termToFOPat]
                    have hN1 : IsFrameNormal (instEnvClosed σ t₁) := by
                      rw [← evalPat_termToFOPat hM σ t₁]; exact frameNormal_evalPat _ hNormEnv _
                    exact (ih.2.2.2.1 hN1 hpEv).1
                | judg j s t =>
                    simp only [EnvPremiseEval] at hpEv
                    rw [bind_enterSub_nil] at hpEv
                    simp only [premiseToSSPremise, evalPremise, evalPat_termToFOPat]
                    have hN1 : IsFrameNormal (instEnvClosed σ t) := by
                      rw [← evalPat_termToFOPat hM σ t]; exact frameNormal_evalPat _ hNormEnv _
                    exact ih.2.2.2.2.1 hN1 hpEv
                | absent j s t =>
                    simp only [EnvPremiseEval] at hpEv
                    rw [bind_enterSub_nil] at hpEv
                    simp only [premiseToSSPremise, evalPremise, evalPat_termToFOPat]
                    exact ih.2.2.2.2.2 hpEv
                | freshWith _ _ _ _ _ => exact False.elim hpFl
              · exact ihP (fun r hr => hFl r (List.mem_cons_of_mem _ hr))
                  (fun r hr => hEv r (List.mem_cons_of_mem _ hr)) q hIn
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- eqStep
          intro s u₁ u₂ hN1 hStep
          generalize hG : EnvGoal.eqStep (S := F.toSignature) (Judg := Judg) s u₁ u₂ = G at hStep
          cases hStep with
          | @congEq _ s' o idx args args' _ _ hArgs =>
              cases hG
              obtain ⟨u, u', sibs, hA1, hA2, hSub⟩ :=
                (envArgsStepAt_iff_plugEnvArgs (R := fun bs r a b =>
                  FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevD m (liftEnvHyps bs H) (.eqStep r a b))
                  ⟨idx.1, by simpa using idx.isLt⟩ args args').mp hArgs
              subst hA1; subst hA2
              rw [liftEnvHyps_nil] at hSub
              simp only [IsFrameNormal, frameBetaNorm, frameBetaNormOp,
                frameBetaNormArgs_plugEnvArgs, Term.op.injEq, heq_eq_eq, true_and] at hN1
              have hSpN := congrArg (splitEnvArgs ⟨idx.1, by simpa using idx.isLt⟩) hN1
              simp only [splitEnvArgs_plugEnvArgs, Prod.mk.injEq] at hSpN
              obtain ⟨hSS, hNu'⟩ := ih.1 hSpN.1 hSub
              have hNu'Eq : frameBetaNorm u' = u' := hNu'
              rw [hNu'Eq]
              refine ⟨.congEq o ⟨idx.1, by simpa using idx.isLt⟩ sibs hSS, ?_⟩
              simp only [IsFrameNormal, frameBetaNorm, frameBetaNormOp,
                frameBetaNormArgs_plugEnvArgs, hNu'Eq, hSpN.2]
          | @eqFwd _ e hR σ hPrems =>
              cases hG
              have he : e ∈ T.equations := by simpa [compileFiniteHO] using hR
              have hFe := hFlat.1 e he
              have hNEnv : ∀ j, IsFrameNormal (flatAssignToVal hFe.1 σ j) := fun j =>
                frameNormal_of_occurs _ j (termToFOPat hFe.1 e.lhs)
                  (occursInPat_termToFOPat hFe.1 ⟨j.1, by simpa using j.isLt⟩ e.lhs (e.lhsAllMetas _))
                  (by rw [evalPat_termToFOPat]; exact hN1)
              have hMemSS : toSSEq e hFe.1 hFe.2 ∈ T'.equations := by
                dsimp only [T', toSmallStepTheory]
                exact (mem_mapMem_iff _ _ _).mpr ⟨e, he, rfl⟩
              rw [← evalPat_termToFOPat hFe.1 σ e.lhs, ← evalPat_termToFOPat hFe.1 σ e.rhs]
              exact ⟨.eqFwd hMemSS (flatAssignToVal hFe.1 σ) (hPremsFwd hFe.1 σ hNEnv e.premises hFe.2 hPrems),
                frameNormal_evalPat _ hNEnv _⟩
          | @eqRev _ e hR σ hPrems =>
              cases hG
              have he : e ∈ T.equations := by simpa [compileFiniteHO] using hR
              have hFe := hFlat.1 e he
              have hNEnv : ∀ j, IsFrameNormal (flatAssignToVal hFe.1 σ j) := fun j =>
                frameNormal_of_occurs _ j (termToFOPat hFe.1 e.rhs)
                  (occursInPat_termToFOPat hFe.1 ⟨j.1, by simpa using j.isLt⟩ e.rhs (e.rhsAllMetas _))
                  (by rw [evalPat_termToFOPat]; exact hN1)
              have hMemSS : toSSEq e hFe.1 hFe.2 ∈ T'.equations := by
                dsimp only [T', toSmallStepTheory]
                exact (mem_mapMem_iff _ _ _).mpr ⟨e, he, rfl⟩
              rw [← evalPat_termToFOPat hFe.1 σ e.lhs, ← evalPat_termToFOPat hFe.1 σ e.rhs]
              exact ⟨.eqRev hMemSS (flatAssignToVal hFe.1 σ) (hPremsFwd hFe.1 σ hNEnv e.premises hFe.2 hPrems),
                frameNormal_evalPat _ hNEnv _⟩
          | _ => cases hG
        · -- eq
          intro s u₁ u₂ hN1 hStep
          generalize hG : EnvGoal.eq (S := F.toSignature) (Judg := Judg) s u₁ u₂ = G at hStep
          cases hStep with
          | exchangeStay _ _ => cases hG; exact ⟨.eqRefl u₁, hN1⟩
          | exchangeStep _ h1 h2 =>
              cases hG
              obtain ⟨hD1, hNm⟩ := ih.1 hN1 h1
              obtain ⟨hD2, hN2⟩ := ih.2.1 hNm h2
              exact ⟨.eqTrans hD1 hD2, hN2⟩
          | _ => cases hG
        · -- rwStep
          intro s u₁ u₂ hN1 hStep
          generalize hG : EnvGoal.rwStep (S := F.toSignature) (Judg := Judg) s u₁ u₂ = G at hStep
          cases hStep with
          | @congRw _ s' o idx args args' _ _ hArgs =>
              cases hG
              obtain ⟨u, u', sibs, hA1, hA2, hSub⟩ :=
                (envArgsStepAt_iff_plugEnvArgs (R := fun bs r a b =>
                  FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevD m (liftEnvHyps bs H) (.rwStep r a b))
                  ⟨idx.1, by simpa using idx.isLt⟩ args args').mp hArgs
              subst hA1; subst hA2
              rw [liftEnvHyps_nil] at hSub
              simp only [IsFrameNormal, frameBetaNorm, frameBetaNormOp,
                frameBetaNormArgs_plugEnvArgs, Term.op.injEq, heq_eq_eq, true_and] at hN1
              have hSpN := congrArg (splitEnvArgs ⟨idx.1, by simpa using idx.isLt⟩) hN1
              simp only [splitEnvArgs_plugEnvArgs, Prod.mk.injEq] at hSpN
              obtain ⟨hSS, hNu'⟩ := ih.2.2.1 hSpN.1 hSub
              have hNu'Eq : frameBetaNorm u' = u' := hNu'
              rw [hNu'Eq]
              refine ⟨.congRw o ⟨idx.1, by simpa using idx.isLt⟩ sibs hSS, ?_⟩
              simp only [IsFrameNormal, frameBetaNorm, frameBetaNormOp,
                frameBetaNormArgs_plugEnvArgs, hNu'Eq, hSpN.2]
          | @rwRule _ rwR hR σ hPrems =>
              cases hG
              have hr : rwR ∈ T.rewrites := by simpa [compileFiniteHO] using hR
              have hFr := hFlat.2.1 rwR hr
              have hNEnv : ∀ j, IsFrameNormal (flatAssignToVal hFr.1 σ j) := fun j =>
                frameNormal_of_occurs _ j (termToFOPat hFr.1 rwR.lhs)
                  (occursInPat_termToFOPat hFr.1 ⟨j.1, by simpa using j.isLt⟩ rwR.lhs (rwR.lhsAllMetas _))
                  (by rw [evalPat_termToFOPat]; exact hN1)
              have hMemSS : toSSRw rwR hFr.1 hFr.2 ∈ T'.rewrites := by
                dsimp only [T', toSmallStepTheory]
                exact (mem_mapMem_iff _ _ _).mpr ⟨rwR, hr, rfl⟩
              rw [← evalPat_termToFOPat hFr.1 σ rwR.lhs, ← evalPat_termToFOPat hFr.1 σ rwR.rhs]
              exact ⟨.rwRule hMemSS (flatAssignToVal hFr.1 σ) (hPremsFwd hFr.1 σ hNEnv rwR.premises hFr.2 hPrems),
                frameNormal_evalPat _ hNEnv _⟩
          | _ => cases hG
        · -- step
          intro s u₁ u₂ hN1 hStep
          generalize hG : EnvGoal.step (S := F.toSignature) (Judg := Judg) s u₁ u₂ = G at hStep
          cases hStep with
          | stepMod _ h1 h2 h3 =>
              cases hG
              obtain ⟨hD1, hNm1⟩ := ih.2.1 hN1 h1
              obtain ⟨hD2, hNm2⟩ := ih.2.2.1 hNm1 h2
              obtain ⟨hD3, hN2⟩ := ih.2.1 hNm2 h3
              exact ⟨.stepMod hD1 hD2 hD3, hN2⟩
          | _ => cases hG
        · -- judg
          intro j s u hN1 hStep
          generalize hG : EnvGoal.judg (S := F.toSignature) j s u = G at hStep
          cases hStep with
          | hypStart _ hLk =>
              cases hG
              exact .hyp (mem_of_hypLookup hLk)
          | @infRule _ inf rk hR hRk σ hPrems =>
              cases hG
              have hInfPair : inf ∈ T.inferences ∧ rk = T.rank inf.head := by
                simpa [compileFiniteHO, eq_comm] using hR
              obtain ⟨hinf, rfl⟩ := hInfPair
              have hFi := hFlat.2.2 inf hinf
              have hNEnv : ∀ j, IsFrameNormal (flatAssignToVal hFi.1 σ j) := fun j =>
                frameNormal_of_occurs _ j (termToFOPat hFi.1 inf.lhs)
                  (occursInPat_termToFOPat hFi.1 ⟨j.1, by simpa using j.isLt⟩ inf.lhs (inf.lhsAllMetas _))
                  (by rw [evalPat_termToFOPat]; exact hN1)
              have hFilt : inf ∈ T.inferences.filter (fun inf => decide (T.rank inf.head ≤ k)) :=
                List.mem_filter.mpr ⟨hinf, decide_eq_true hRk⟩
              have hMemSS : toSSInf inf hFi.1 hFi.2 ∈ T'.inferences := by
                dsimp only [T', toSmallStepTheory]
                exact (mem_mapMem_iff _ _ _).mpr ⟨inf, hFilt, rfl⟩
              rw [← evalPat_termToFOPat hFi.1 σ inf.lhs]
              exact .infRule hMemSS (flatAssignToVal hFi.1 σ) (hPremsFwd hFi.1 σ hNEnv inf.premises hFi.2 hPrems)
          | _ => cases hG
        · -- absent
          intro j s u hStep
          generalize hG : EnvGoal.absent (S := F.toSignature) j s u = G at hStep
          cases hStep with
          | absentH _ hP hRk hNot =>
              cases hG
              cases k with
              | zero => simp [prevD] at hP
              | succ k' =>
                  simp only [prevD, Option.some.injEq] at hP
                  subst hP
                  exact .absent (fun hIn => hNot ((hBg j s u hRk).mp hIn))
          | _ => cases hG
  -- Backward direction (`SSDerives T' BG H` → `FHOProgramDerives` ∧ `IsFrameNormal` output).
  have hBwd : ∀ {H' : SSHyps F Judg} {jf : SSJudgForm F Judg},
      SSDerives T' BG H' jf → H = H' →
      match jf with
      | .eqStep s u₁ u₂ => IsFrameNormal u₁ →
          FHOProgramDerives (compileFiniteHO T) T.rank k H (.eqStep s u₁ u₂) ∧ IsFrameNormal u₂
      | .rwStep s u₁ u₂ => IsFrameNormal u₁ →
          FHOProgramDerives (compileFiniteHO T) T.rank k H (.rwStep s u₁ u₂) ∧ IsFrameNormal u₂
      | .goal (.eq s u₁ u₂) => IsFrameNormal u₁ →
          FHOProgramDerives (compileFiniteHO T) T.rank k H (.eq s u₁ u₂) ∧ IsFrameNormal u₂
      | .goal (.step s u₁ u₂) => IsFrameNormal u₁ →
          FHOProgramDerives (compileFiniteHO T) T.rank k H (.step s u₁ u₂) ∧ IsFrameNormal u₂
      | .goal (.judg j s u) => IsFrameNormal u →
          FHOProgramDerives (compileFiniteHO T) T.rank k H (.judg j s u)
      | .goal (.absent j s u) => T.rank j < k →
          FHOProgramDerives (compileFiniteHO T) T.rank k H (.absent j s u)
      | _ => True := by
    have hPremsBwd : ∀ {M : List (MetaArity F.toSignature)} (hM : IsFlatMetas M)
        (env : EnvValAssign F (M.map Prod.snd))
        (hNormEnv : ∀ j, IsFrameNormal (env j))
        (ps : List (HOPremise F.toSignature Judg M [])) (hFl : ∀ p ∈ ps, IsFlatPremise p)
        (hStrat : ∀ p ∈ ps, PremiseStratified T.rank k p),
        (∀ q ∈ premisesToSSPremises hM ps hFl,
          match evalPremise env q with
          | .eq s u₁ u₂ => IsFrameNormal u₁ →
              FHOProgramDerives (compileFiniteHO T) T.rank k H (.eq s u₁ u₂) ∧ IsFrameNormal u₂
          | .step s u₁ u₂ => IsFrameNormal u₁ →
              FHOProgramDerives (compileFiniteHO T) T.rank k H (.step s u₁ u₂) ∧ IsFrameNormal u₂
          | .judg j s u => IsFrameNormal u →
              FHOProgramDerives (compileFiniteHO T) T.rank k H (.judg j s u)
          | .absent j s u => T.rank j < k →
              FHOProgramDerives (compileFiniteHO T) T.rank k H (.absent j s u)
          | _ => True) →
        ∀ p ∈ ps, EnvPremiseEval (compileFiniteHO T)
          (FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD) (valToFlatAssign hM env) (Ξ := []) H p := by
      intro M hM env hNormEnv ps hFl hStrat hAll
      induction ps with
      | nil => intro _ h; exact nomatch h
      | cons p rest ihP =>
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hIn
          · have hpFl := hFl q List.mem_cons_self
            have hpSt := hStrat q List.mem_cons_self
            have hpB := hAll (premiseToSSPremise hM q hpFl) List.mem_cons_self
            cases q with
            | eq s t₁ t₂ =>
                simp only [EnvPremiseEval, ← hFHO_eq]
                rw [bind_enterSub_nil, bind_enterSub_nil]
                change FHOProgramDerives (compileFiniteHO T) T.rank k H
                  (.eq s (instEnvClosed (valToFlatAssign hM env) t₁)
                    (instEnvClosed (valToFlatAssign hM env) t₂))
                simp only [premiseToSSPremise, evalPremise] at hpB
                rw [← evalPat_termToFOPat hM (valToFlatAssign hM env) t₁,
                    ← evalPat_termToFOPat hM (valToFlatAssign hM env) t₂,
                    flatAssignToVal_valToFlatAssign]
                exact (hpB (frameNormal_evalPat env hNormEnv _)).1
            | step s t₁ t₂ =>
                simp only [EnvPremiseEval, ← hFHO_eq]
                rw [bind_enterSub_nil, bind_enterSub_nil]
                change FHOProgramDerives (compileFiniteHO T) T.rank k H
                  (.step s (instEnvClosed (valToFlatAssign hM env) t₁)
                    (instEnvClosed (valToFlatAssign hM env) t₂))
                simp only [premiseToSSPremise, evalPremise] at hpB
                rw [← evalPat_termToFOPat hM (valToFlatAssign hM env) t₁,
                    ← evalPat_termToFOPat hM (valToFlatAssign hM env) t₂,
                    flatAssignToVal_valToFlatAssign]
                exact (hpB (frameNormal_evalPat env hNormEnv _)).1
            | judg j s t =>
                simp only [EnvPremiseEval, ← hFHO_eq]
                rw [bind_enterSub_nil]
                change FHOProgramDerives (compileFiniteHO T) T.rank k H
                  (.judg j s (instEnvClosed (valToFlatAssign hM env) t))
                simp only [premiseToSSPremise, evalPremise] at hpB
                rw [← evalPat_termToFOPat hM (valToFlatAssign hM env) t,
                    flatAssignToVal_valToFlatAssign]
                exact hpB (frameNormal_evalPat env hNormEnv _)
            | absent j s t =>
                simp only [EnvPremiseEval, ← hFHO_eq]
                rw [bind_enterSub_nil]
                change FHOProgramDerives (compileFiniteHO T) T.rank k H
                  (.absent j s (instEnvClosed (valToFlatAssign hM env) t))
                simp only [premiseToSSPremise, evalPremise] at hpB
                rw [← evalPat_termToFOPat hM (valToFlatAssign hM env) t,
                    flatAssignToVal_valToFlatAssign]
                exact hpB hpSt
            | freshWith _ _ _ _ _ => exact False.elim hpFl
          · exact ihP (fun r hr => hFl r (List.mem_cons_of_mem _ hr))
              (fun r hr => hStrat r (List.mem_cons_of_mem _ hr))
              (fun r hr => hAll r (List.mem_cons_of_mem _ hr)) q hIn
    have hStratLe : ∀ {M : List (MetaArity F.toSignature)} {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
        ∀ {Ξ} (p : HOPremise F.toSignature Judg M Ξ),
          PremiseStratified T.rank m₁ p → PremiseStratified T.rank m₂ p := by
      intro M m₁ m₂ hle Ξ p hp
      induction p with
      | eq _ _ _ => trivial
      | step _ _ _ => trivial
      | judg _ _ _ => exact Nat.le_trans hp hle
      | absent _ _ _ => exact Nat.lt_of_lt_of_le hp hle
      | freshWith _ _ _ _ _ ih => exact ih hp
    intro H' jf hDer
    induction hDer with
    | eqRefl t =>
        intro rfl hN
        refine ⟨(hFHO_eq H _).mpr (fhoProgramDerives_of_step (.exchangeStay t (by simp [compileFiniteHO]))), hN⟩
    | eqTrans _ _ ih1 ih2 =>
        intro rfl hN1
        obtain ⟨h1, hNm⟩ := ih1 rfl hN1
        obtain ⟨h2, hN2⟩ := ih2 rfl hNm
        refine ⟨(hFHO_eq H _).mpr (fhoProgramDerives_of_step
          (.exchangeStep (by simp [compileFiniteHO]) ((hFHO_eq H _).mp h1) ((hFHO_eq H _).mp h2))), hN2⟩
    | stepMod _ _ _ ih1 ih2 ih3 =>
        intro rfl hN1
        obtain ⟨h1, hNm1⟩ := ih1 rfl hN1
        obtain ⟨h2, hNm2⟩ := ih2 rfl hNm1
        obtain ⟨h3, hN2⟩ := ih3 rfl hNm2
        refine ⟨(hFHO_eq H _).mpr (fhoProgramDerives_of_step
          (.stepMod (by simp [compileFiniteHO]) ((hFHO_eq H _).mp h1)
            ((hFHO_eq H _).mp h2) ((hFHO_eq H _).mp h3))), hN2⟩
    | reachRefl _ => intro _; trivial
    | reachStep _ _ _ _ => intro _; trivial
    | normRefl _ => intro _; trivial
    | normStep _ _ _ => intro _; trivial
    | @congEq _ _ o idx u u' sibs _ ih =>
        intro rfl hN1
        simp only [IsFrameNormal, frameBetaNorm, frameBetaNormOp,
          frameBetaNormArgs_plugEnvArgs, Term.op.injEq, heq_eq_eq, true_and] at hN1
        have hSpN := congrArg (splitEnvArgs idx) hN1
        simp only [splitEnvArgs_plugEnvArgs, Prod.mk.injEq] at hSpN
        obtain ⟨hSub, hNu'⟩ := ih rfl hSpN.1
        let idx' : Fin (F.toSignature.arity o).length := ⟨idx.1, by simp⟩
        have hC1 : FiniteHORule.congEnterEq (Judg := Judg) (S := F.toSignature) o idx' ∈
            (compileFiniteHO T).rules := by
          simp only [compileFiniteHO, List.mem_append, List.mem_flatMap, Finset.mem_toList,
            Finset.mem_univ, true_and, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false]
          left; left; left; right
          exact ⟨_, o, idx', by simp⟩
        have hC2 : FiniteHORule.congExitEq (Judg := Judg) (S := F.toSignature) o idx' ∈
            (compileFiniteHO T).rules := by
          simp only [compileFiniteHO, List.mem_append, List.mem_flatMap, Finset.mem_toList,
            Finset.mem_univ, true_and, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false]
          left; left; left; right
          exact ⟨_, o, idx', by simp⟩
        have hEnvA := (envArgsStepAt_iff_plugEnvArgs
          (R := fun bs r a b => FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD
            (liftEnvHyps bs H) (.eqStep r a b)) idx (plugEnvArgs idx u sibs) (plugEnvArgs idx u' sibs)).mpr
          ⟨u, u', sibs, rfl, by rw [show frameBetaNorm u' = u' from hNu'], by rw [liftEnvHyps_nil]; exact (hFHO_eq H _).mp hSub⟩
        have hStep := FHOProgramStep.congEq (P := compileFiniteHO T) (k := k) (rank := T.rank)
          (prevD := prevD) (D := FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD) (H := H)
          o idx' hC1 hC2 hEnvA
        refine ⟨(hFHO_eq H _).mpr (fhoProgramDerives_of_step hStep), ?_⟩
        simp only [IsFrameNormal, frameBetaNorm, frameBetaNormOp,
          frameBetaNormArgs_plugEnvArgs, show frameBetaNorm u' = u' from hNu', hSpN.2]
    | @congRw _ _ o idx u u' sibs _ ih =>
        intro rfl hN1
        simp only [IsFrameNormal, frameBetaNorm, frameBetaNormOp,
          frameBetaNormArgs_plugEnvArgs, Term.op.injEq, heq_eq_eq, true_and] at hN1
        have hSpN := congrArg (splitEnvArgs idx) hN1
        simp only [splitEnvArgs_plugEnvArgs, Prod.mk.injEq] at hSpN
        obtain ⟨hSub, hNu'⟩ := ih rfl hSpN.1
        let idx' : Fin (F.toSignature.arity o).length := ⟨idx.1, by simp⟩
        have hC1 : FiniteHORule.congEnterRw (Judg := Judg) (S := F.toSignature) o idx' ∈
            (compileFiniteHO T).rules := by
          simp only [compileFiniteHO, List.mem_append, List.mem_flatMap, Finset.mem_toList,
            Finset.mem_univ, true_and, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false]
          left; left; left; right
          exact ⟨_, o, idx', by simp⟩
        have hC2 : FiniteHORule.congExitRw (Judg := Judg) (S := F.toSignature) o idx' ∈
            (compileFiniteHO T).rules := by
          simp only [compileFiniteHO, List.mem_append, List.mem_flatMap, Finset.mem_toList,
            Finset.mem_univ, true_and, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false]
          left; left; left; right
          exact ⟨_, o, idx', by simp⟩
        have hEnvA := (envArgsStepAt_iff_plugEnvArgs
          (R := fun bs r a b => FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD
            (liftEnvHyps bs H) (.rwStep r a b)) idx (plugEnvArgs idx u sibs) (plugEnvArgs idx u' sibs)).mpr
          ⟨u, u', sibs, rfl, by rw [show frameBetaNorm u' = u' from hNu'], by rw [liftEnvHyps_nil]; exact (hFHO_eq H _).mp hSub⟩
        have hStep := FHOProgramStep.congRw (P := compileFiniteHO T) (k := k) (rank := T.rank)
          (prevD := prevD) (D := FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD) (H := H)
          o idx' hC1 hC2 hEnvA
        refine ⟨(hFHO_eq H _).mpr (fhoProgramDerives_of_step hStep), ?_⟩
        simp only [IsFrameNormal, frameBetaNorm, frameBetaNormOp,
          frameBetaNormArgs_plugEnvArgs, show frameBetaNorm u' = u' from hNu', hSpN.2]
    | @eqFwd _ e he env _ ih =>
        intro rfl hN1
        dsimp only [T', toSmallStepTheory] at he
        obtain ⟨e₀, he₀, rfl⟩ := (mem_mapMem_iff _ _ _).mp he
        dsimp only [toSSEq] at env hN1 ih ⊢
        have hFe := hFlat.1 e₀ he₀
        have hNEnv : ∀ j, IsFrameNormal (env j) := fun j =>
          frameNormal_of_occurs env j (termToFOPat hFe.1 e₀.lhs)
            (occursInPat_termToFOPat hFe.1 ⟨j.1, by simpa using j.isLt⟩ e₀.lhs (e₀.lhsAllMetas _)) hN1
        have hR : FiniteHORule.eqFwd e₀ ∈ (compileFiniteHO T).rules := by
          simp only [compileFiniteHO, List.mem_append, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false]
          left; left; right; exact ⟨e₀, he₀, .inl rfl⟩
        have hStep := FHOProgramStep.eqFwd (P := compileFiniteHO T) (k := k) (rank := T.rank)
          (prevD := prevD) (D := FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD) (H := H)
          hR (valToFlatAssign hFe.1 env) (hPremsBwd hFe.1 env hNEnv e₀.premises hFe.2
            (fun p hp => hStratLe (Nat.zero_le k) p (T.eqStratified e₀ he₀ p hp))
            (fun q hq => by have hI := ih q hq rfl; generalize evalPremise env q = g at hI ⊢; cases g <;> exact hI))
        rw [← evalPat_termToFOPat hFe.1 (valToFlatAssign hFe.1 env) e₀.lhs,
            ← evalPat_termToFOPat hFe.1 (valToFlatAssign hFe.1 env) e₀.rhs,
            flatAssignToVal_valToFlatAssign] at hStep
        exact ⟨(hFHO_eq H _).mpr (fhoProgramDerives_of_step hStep), frameNormal_evalPat env hNEnv _⟩
    | @eqRev _ e he env _ ih =>
        intro rfl hN1
        dsimp only [T', toSmallStepTheory] at he
        obtain ⟨e₀, he₀, rfl⟩ := (mem_mapMem_iff _ _ _).mp he
        dsimp only [toSSEq] at env hN1 ih ⊢
        have hFe := hFlat.1 e₀ he₀
        have hNEnv : ∀ j, IsFrameNormal (env j) := fun j =>
          frameNormal_of_occurs env j (termToFOPat hFe.1 e₀.rhs)
            (occursInPat_termToFOPat hFe.1 ⟨j.1, by simpa using j.isLt⟩ e₀.rhs (e₀.rhsAllMetas _)) hN1
        have hR : FiniteHORule.eqRev e₀ ∈ (compileFiniteHO T).rules := by
          simp only [compileFiniteHO, List.mem_append, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false]
          left; left; right; exact ⟨e₀, he₀, .inr rfl⟩
        have hStep := FHOProgramStep.eqRev (P := compileFiniteHO T) (k := k) (rank := T.rank)
          (prevD := prevD) (D := FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD) (H := H)
          hR (valToFlatAssign hFe.1 env) (hPremsBwd hFe.1 env hNEnv e₀.premises hFe.2
            (fun p hp => hStratLe (Nat.zero_le k) p (T.eqStratified e₀ he₀ p hp))
            (fun q hq => by have hI := ih q hq rfl; generalize evalPremise env q = g at hI ⊢; cases g <;> exact hI))
        rw [← evalPat_termToFOPat hFe.1 (valToFlatAssign hFe.1 env) e₀.lhs,
            ← evalPat_termToFOPat hFe.1 (valToFlatAssign hFe.1 env) e₀.rhs,
            flatAssignToVal_valToFlatAssign] at hStep
        exact ⟨(hFHO_eq H _).mpr (fhoProgramDerives_of_step hStep), frameNormal_evalPat env hNEnv _⟩
    | @rwRule _ rwR hr env _ ih =>
        intro rfl hN1
        dsimp only [T', toSmallStepTheory] at hr
        obtain ⟨r₀, hr₀, rfl⟩ := (mem_mapMem_iff _ _ _).mp hr
        dsimp only [toSSRw] at env hN1 ih ⊢
        have hFr := hFlat.2.1 r₀ hr₀
        have hNEnv : ∀ j, IsFrameNormal (env j) := fun j =>
          frameNormal_of_occurs env j (termToFOPat hFr.1 r₀.lhs)
            (occursInPat_termToFOPat hFr.1 ⟨j.1, by simpa using j.isLt⟩ r₀.lhs (r₀.lhsAllMetas _)) hN1
        have hR : FiniteHORule.rwRule r₀ ∈ (compileFiniteHO T).rules := by
          simp only [compileFiniteHO, List.mem_append, List.mem_map]
          left; right; exact ⟨r₀, hr₀, rfl⟩
        have hStep := FHOProgramStep.rwRule (P := compileFiniteHO T) (k := k) (rank := T.rank)
          (prevD := prevD) (D := FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD) (H := H)
          hR (valToFlatAssign hFr.1 env) (hPremsBwd hFr.1 env hNEnv r₀.premises hFr.2
            (fun p hp => hStratLe (Nat.zero_le k) p (T.rwStratified r₀ hr₀ p hp))
            (fun q hq => by have hI := ih q hq rfl; generalize evalPremise env q = g at hI ⊢; cases g <;> exact hI))
        rw [← evalPat_termToFOPat hFr.1 (valToFlatAssign hFr.1 env) r₀.lhs,
            ← evalPat_termToFOPat hFr.1 (valToFlatAssign hFr.1 env) r₀.rhs,
            flatAssignToVal_valToFlatAssign] at hStep
        exact ⟨(hFHO_eq H _).mpr (fhoProgramDerives_of_step hStep), frameNormal_evalPat env hNEnv _⟩
    | @infRule _ inf hinf env _ ih =>
        intro rfl hN1
        dsimp only [T', toSmallStepTheory] at hinf
        obtain ⟨inf₀, hFilt, rfl⟩ := (mem_mapMem_iff _ _ _).mp hinf
        dsimp only [toSSInf] at env hN1 ih ⊢
        obtain ⟨hinf₀, hRkBool⟩ := List.mem_filter.mp hFilt
        have hRk : T.rank inf₀.head ≤ k := of_decide_eq_true hRkBool
        have hFi := hFlat.2.2 inf₀ hinf₀
        have hNEnv : ∀ j, IsFrameNormal (env j) := fun j =>
          frameNormal_of_occurs env j (termToFOPat hFi.1 inf₀.lhs)
            (occursInPat_termToFOPat hFi.1 ⟨j.1, by simpa using j.isLt⟩ inf₀.lhs (inf₀.lhsAllMetas _)) hN1
        have hR : FiniteHORule.infRule inf₀ (T.rank inf₀.head) ∈ (compileFiniteHO T).rules := by
          simp only [compileFiniteHO, List.mem_append, List.mem_map]
          right; exact ⟨inf₀, hinf₀, rfl⟩
        have hStep := FHOProgramStep.infRule (P := compileFiniteHO T) (k := k) (rank := T.rank)
          (prevD := prevD) (D := FHOProgramDerivesAt (compileFiniteHO T) k T.rank prevD) (H := H)
          hR hRk (valToFlatAssign hFi.1 env) (hPremsBwd hFi.1 env hNEnv inf₀.premises hFi.2
            (fun p hp => hStratLe hRk p (T.infStratified inf₀ hinf₀ p hp))
            (fun q hq => by have hI := ih q hq rfl; generalize evalPremise env q = g at hI ⊢; cases g <;> exact hI))
        rw [← evalPat_termToFOPat hFi.1 (valToFlatAssign hFi.1 env) inf₀.lhs,
            flatAssignToVal_valToFlatAssign] at hStep
        exact (hFHO_eq H _).mpr (fhoProgramDerives_of_step hStep)
    | hyp hm =>
        intro rfl _
        have hStart : FiniteHORule.hypStart ∈ (compileFiniteHO T).rules := by simp [compileFiniteHO]
        exact (hFHO_eq H _).mpr (fhoProgramDerives_of_step
          (.hypStart hStart ((hFHO_eq H _).mp (hypLookup_of_mem T k hm))))
    | @absent _ j s u hNotBg =>
        intro rfl hRk
        cases k with
        | zero => omega
        | succ k' =>
            have hR : FiniteHORule.absentH (S := F.toSignature) j ∈ (compileFiniteHO T).rules := by
              simp [compileFiniteHO]
            exact (hFHO_eq H _).mpr (fhoProgramDerives_of_step
              (.absentH hR rfl hRk (fun hD => hNotBg ((hBg j s u hRk).mpr hD))))
    | withHyp _ _ => intro _; trivial
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s u₁ u₂ hN
    exact ⟨fun h => let ⟨n, hn⟩ := (hFHO_eq H _).mp h; (hFwd n).1 hN hn |>.1,
      fun h => (hBwd h rfl hN).1⟩
  · intro s u₁ u₂ hN
    exact ⟨fun h => let ⟨n, hn⟩ := (hFHO_eq H _).mp h; (hFwd n).2.1 hN hn |>.1,
      fun h => (hBwd h rfl hN).1⟩
  · intro s u₁ u₂ hN
    exact ⟨fun h => let ⟨n, hn⟩ := (hFHO_eq H _).mp h; (hFwd n).2.2.1 hN hn |>.1,
      fun h => (hBwd h rfl hN).1⟩
  · intro s u₁ u₂ hN
    exact ⟨fun h => let ⟨n, hn⟩ := (hFHO_eq H _).mp h; (hFwd n).2.2.2.1 hN hn |>.1,
      fun h => (hBwd h rfl hN).1⟩
  · intro j s u hN
    exact ⟨fun h => let ⟨n, hn⟩ := (hFHO_eq H _).mp h; (hFwd n).2.2.2.2.1 hN hn,
      fun h => hBwd h rfl hN⟩
  · intro j s u hRk
    exact ⟨fun h => let ⟨n, hn⟩ := (hFHO_eq H _).mp h; (hFwd n).2.2.2.2.2 hn,
      fun h => hBwd h rfl hRk⟩

/-- Exact relation certifying that a specific `FiniteHORule` `r` is the head rule fired
by an `FHOProgramStep` conclusion `g`. -/
def FHORuleMatchesGoal (r : FiniteHORule F.toSignature Judg) : EnvGoal F.toSignature Judg → Prop
  | .hypLookup _ _ _ => r = .hypHit ∨ r = .hypSkip
  | .eq _ _ _ => r = .exchangeStay ∨ r = .exchangeStep
  | .step _ _ _ => r = .stepMod
  | .eqStep _ _ _ =>
      (∃ s o idx, r = .congEnterEq (s := s) o idx) ∨
      (∃ e, r = .eqFwd e ∨ r = .eqRev e)
  | .rwStep _ _ _ =>
      (∃ s o idx, r = .congEnterRw (s := s) o idx) ∨
      (∃ rwR, r = .rwRule rwR)
  | .judg j _ _ => r = .hypStart ∨ ∃ inf rk, inf.head = j ∧ r = .infRule inf rk
  | .absent j _ _ => r = .absentH j

/-- Every `FHOProgramStep` firing witnesses a concrete source rule index
`i : Fin P.rules.length` whose rule `P.rules[i]` matches the fired goal constructor. -/
theorem fhoProgramStep_has_ruleIndex [DecidableEq F.Srt]
    {P : FiniteHOProgram F.toSignature Judg} {k : ℕ} {rank : Judg → ℕ}
    {prevD : Option (EnvHyps F.toSignature Judg → EnvGoal F.toSignature Judg → Prop)}
    {D : EnvHyps F.toSignature Judg → EnvGoal F.toSignature Judg → Prop}
    {H : EnvHyps F.toSignature Judg} {g : EnvGoal F.toSignature Judg}
    (hStep : FHOProgramStep P k rank prevD D H g) :
    ∃ i : Fin P.rules.length, FHORuleMatchesGoal P.rules[i] g := by
  cases hStep with
  | hypStart hR _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, .inl heq⟩
  | hypHit hR =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, .inl heq⟩
  | hypSkip hR _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, .inr heq⟩
  | exchangeStay _ hR =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, .inl heq⟩
  | exchangeStep hR _ _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, .inr heq⟩
  | stepMod hR _ _ _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, heq⟩
  | congEq o idx hR1 _ _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR1
      exact ⟨⟨k, hk⟩, .inl ⟨_, o, idx, heq⟩⟩
  | congRw o idx hR1 _ _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR1
      exact ⟨⟨k, hk⟩, .inl ⟨_, o, idx, heq⟩⟩
  | eqFwd hR _ _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, .inr ⟨_, .inl heq⟩⟩
  | eqRev hR _ _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, .inr ⟨_, .inr heq⟩⟩
  | rwRule hR _ _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, .inr ⟨_, heq⟩⟩
  | infRule hR _ _ _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, .inr ⟨_, _, rfl, heq⟩⟩
  | absentH hR _ _ _ =>
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hR
      exact ⟨⟨k, hk⟩, heq⟩

/-- **Main Bridge Theorem of Section 3 (`finiteHO_index_bridge`)**:
On the closed-context / flat-frame fragment (`IsFlatHOTheory T` over any finite `FOSig` `F`),
at **ANY** ambient binder depth `Γ : Ctx F.toSignature`, **ANY** stratum `k : ℕ`, **ANY**
background multiset `BG` exact for stratum `k`, and **ANY** top-level goal `g` (`.eq`,
`.step`, `.judg`, or stratum-valid `.absent`):
1. `FHOProgramDerives (compileFiniteHO T) T.rank k (packHyps H) (packGoal g)` holds
   **if and only if** there exists a concrete finite `IndexedTrace` of `Fin N` rule indices
   executing on REAL `RuleSyntax.Transition` over
   `Program.ofList (compileSmallStepList (toSmallStepTheory T hFlat k))`!
2. Furthermore, every single big-step `FHOProgramStep` firing deriving `packGoal g`
   from `FHOProgramDerives`-valid premises explicitly witnesses its source rule index
   `i : Fin (compileFiniteHO T).rules.length` (`FHORuleMatchesGoal (compileFiniteHO T).rules[i]`)
   AND simulates directly into a finite `IndexedTrace` carrying explicit `Fin N` rule indices
   on real `RuleSyntax.Transition`! -/
theorem finiteHO_index_bridge
    [DecidableEq F.Srt] [Fintype F.Srt] [∀ s, Fintype (F.Op s)] [Fintype Judg]
    {O : Type} [DecidableEq O] [Infinite O]
    (T : FiniteHOTheory F.toSignature Judg) (hFlat : IsFlatHOTheory T)
    (k : ℕ) {Γ : Ctx F.toSignature} (H : TheoryHyps F.toSignature Judg Γ)
    (BG : SSBg F Judg) (hBg : BgExactForStratum T k (packHyps H) BG)
    (g : TheoryGoal F.toSignature Judg Γ) (gSS : SSGoal F Judg)
    (hGoal : packTheoryGoalToSSGoal g = some gSS)
    (hValid : GoalStratumValid T k (packGoal g))
    {wInit : RuleSyntax.State (Terms (SmallStepSig F Judg)) O}
    (hInit : ScopedCarriesBag wInit (initMachineBag BG (packHyps H) gSS)) :
    let T' := toSmallStepTheory T hFlat k
    (FHOProgramDerives (compileFiniteHO T) T.rank k (packHyps H) (packGoal g) ↔
      ∃ wFinal, ∃ idxs : List (Fin (compileSmallStepList T').length),
        IndexedTrace (contextual (SmallStepSig F Judg)) O (declarations (SmallStepSig F Judg))
          (compileSmallStepList T') wInit wFinal idxs ∧
        ScopedCarriesBag wFinal (finalMachineBag BG (packHyps H))) ∧
    (FHOProgramStep (compileFiniteHO T) k T.rank
        (match k with | 0 => none | k' + 1 => some (FHOProgramDerives (compileFiniteHO T) T.rank k'))
        (FHOProgramDerives (compileFiniteHO T) T.rank k) (packHyps H) (packGoal g) →
      (∃ i : Fin (compileFiniteHO T).rules.length,
        FHORuleMatchesGoal (compileFiniteHO T).rules[i] (packGoal g)) ∧
      ∃ wFinal, ∃ idxs : List (Fin (compileSmallStepList T').length),
        IndexedTrace (contextual (SmallStepSig F Judg)) O (declarations (SmallStepSig F Judg))
          (compileSmallStepList T') wInit wFinal idxs ∧
        ScopedCarriesBag wFinal (finalMachineBag BG (packHyps H))) := by
  intro T'
  have hEq := fhoProgramDerives_iff_ssDerives T hFlat k (packHyps H) BG hBg
  have hIffSS :
      FHOProgramDerives (compileFiniteHO T) T.rank k (packHyps H) (packGoal g) ↔
        SSDerives T' BG (packHyps H) (.goal gSS) := by
    cases g with
    | eq s t₁ t₂ =>
        cases hGoal
        exact hEq.2.1 (frameBetaNorm_packTerm t₁)
    | step s t₁ t₂ =>
        cases hGoal
        exact hEq.2.2.2.1 (frameBetaNorm_packTerm t₁)
    | judg j s t =>
        cases hGoal
        exact hEq.2.2.2.2.1 (frameBetaNorm_packTerm t)
    | absent j s t =>
        cases hGoal
        exact hEq.2.2.2.2.2 hValid
    | eqStep _ _ _ => cases hGoal
    | rwStep _ _ _ => cases hGoal
    | hypLookup _ _ _ => cases hGoal
  have hBridge :
      FHOProgramDerives (compileFiniteHO T) T.rank k (packHyps H) (packGoal g) ↔
        ∃ wFinal, ∃ idxs : List (Fin (compileSmallStepList T').length),
          IndexedTrace (contextual (SmallStepSig F Judg)) O (declarations (SmallStepSig F Judg))
            (compileSmallStepList T') wInit wFinal idxs ∧
          ScopedCarriesBag wFinal (finalMachineBag BG (packHyps H)) :=
    hIffSS.trans (finite_smallStep_indexedTrace_iff_derives T' BG (packHyps H) gSS hInit).symm
  refine ⟨hBridge, fun hStep => ⟨fhoProgramStep_has_ruleIndex hStep, ?_⟩⟩
  have hDer : FHOProgramDerives (compileFiniteHO T) T.rank k (packHyps H) (packGoal g) := by
    cases k with
    | zero => exact fhoProgramDerives_of_step hStep
    | succ k' => exact fhoProgramDerives_of_step hStep
  exact hBridge.mp hDer

end FlatFrameBridge

/-! ### Explicit Scope Statement and Finiteness Separation Boundary -/

/-- **Honest Scope and Separation Boundary (`eager_binder_norm_scope_note`)**:
Jointly certifies the exact boundary between second-order finite-list `RuleSyntax.Transition`
and higher-order `@apply` execution (`FiniteHOCompilation.FHOProgramStep`):

1. **What DOES execute in strictly finite `Program.ofList` on real second-order
   `RuleSyntax.Transition` (zero depth parameter):**
   - For every finite `FOSig` `F` and `SmallStepTheory T`, `Program.ofList (compileSmallStepList T)`
     has strictly finite site cardinality `Fintype.card Site = (compileSmallStepList T).length`,
     is exact (sound and complete) on real `RuleSyntax.Transition` for focus-stack rewriting,
     bidirectional equations, inferences, scoped hypotheses, and native `Check.predicate .none`
     stratified `absent`, AND normalizes every fixed-context `[none]` Church-frame term `u`
     step-by-step to `frameBetaNorm u` (`smallStep_norm_reaches_frameBetaNorm`).
   - On the flat-frame fragment (`IsFlatHOTheory`), `finiteHO_index_bridge` gives exact
     bidirectional equivalence with `compileFiniteHO` at arbitrary packaged ambient depth `Γ`.

2. **What crosses into higher-order `@apply` (`FiniteHOCompilation.FHOProgramStep`):**
   - Eager β-normalization beneath arbitrarily deep native object binders (`lam x₁..x_d. ...`):
     any finite-site context-indexed second-order `RuleSyntax.Program` over a binding signature
     has a finite depth ceiling `D : ℕ` above which NO `RuleSyntax.Transition` can fire on
     native-binder atoms at depth `> D` (`finite_ctx_indexed_program_misses_depth_succ`),
     whereas higher-order `compileFiniteHO` stays strictly finite while handling ALL native
     binder depths (`compileFiniteHO_finite`, `compileFiniteHO_adequate`). -/
theorem eager_binder_norm_scope_note
    {F : FOSig} [DecidableEq F.Srt] [Fintype F.Srt] [∀ s, Fintype (F.Op s)]
    {Judg : Type} [Fintype Judg]
    (Tss : SmallStepTheory F Judg)
    {S_ho : Signature} [DecidableEq S_ho.Srt] [Fintype S_ho.Srt] [∀ s, Fintype (S_ho.Op s)]
    (Tho : FiniteHOTheory S_ho Judg) :
    -- (1) Strictly finite second-order `Program.ofList` with exact adequacy & fixed-context Church-frame norm
    (@Fintype.card (Program.ofList (compileSmallStepList Tss)).Site
        (ofListSiteFintype (compileSmallStepList Tss)) = (compileSmallStepList Tss).length ∧
      (∀ {O : Type} [DecidableEq O] [Infinite O] (BG : SSBg F Judg) (H : SSHyps F Judg)
        {r : Option F.Srt} (u : Term (envSig F.toSignature) [none] r)
        {wInit : RuleSyntax.State (Terms (SmallStepSig F Judg)) O},
        ScopedCarriesBag wInit (initMachineBag BG H (.norm r u (frameBetaNorm u))) →
        ∃ wFinal, ∃ idxs : List (Fin (compileSmallStepList Tss).length),
          IndexedTrace (contextual (SmallStepSig F Judg)) O (declarations (SmallStepSig F Judg))
            (compileSmallStepList Tss) wInit wFinal idxs ∧
          ScopedCarriesBag wFinal (finalMachineBag BG H))) ∧
    -- (2) Separation ceiling for context-indexed second-order programs under native binders
    (∀ {O : Type} [DecidableEq O] {atomSort : S_ho.Srt}
      (P : RuleSyntax.Program (Terms S_ho)) [Finite P.Site],
      (∀ i : P.Site, (P.rule i).body.take ≠ [] ∨ (P.rule i).body.read ≠ []) →
      ∃ D : ℕ, ∀ (w w' : RuleSyntax.State (Terms S_ho) O) (M : Multiset (ScopedAtom S_ho atomSort)),
        ScopedCarriesBag w M → (∀ a ∈ M, D < a.1.length) →
        ¬ RuleSyntax.Transition (contextual S_ho) O (declarations S_ho) P w w') ∧
    -- (3) Higher-order `@apply` `compileFiniteHO` remains strictly finite and adequate at ALL depths
    ((compileFiniteHO Tho).rules.length =
        8 + Fintype.card Judg + 4 * argPositions S_ho +
        2 * Tho.equations.length + Tho.rewrites.length + Tho.inferences.length ∧
      ∀ (k : ℕ) {Γ : Ctx S_ho} (H : TheoryHyps S_ho Judg Γ) (g : TheoryGoal S_ho Judg Γ),
        FHOProgramDerives (compileFiniteHO Tho) Tho.rank k (packHyps H) (packGoal g) ↔
          TheoryDerives Tho k H g) :=
  ⟨⟨ofList_site_card (compileSmallStepList Tss),
    fun {_} _ _ BG H {_} u {_} hInit => smallStep_norm_reaches_frameBetaNorm Tss BG H u hInit⟩,
   fun P _ hHasObs => finite_ctx_indexed_program_misses_depth_succ P hHasObs,
   ⟨(compileFiniteHO_finite Tho).1, fun k {_} H g => compileFiniteHO_adequate Tho k H g⟩⟩

end FiniteHOBridge

/-! ## Section 4: Kernel-Verified Positive and Negative Controls on Real `RuleSyntax.Transition` -/

namespace Controls

open RuleIndexBridge
open FiniteSmallStepMachine

/-- Concrete single-sorted signature with constants `a, b, c` and unary `f`. -/
inductive DemoOp : Type where
  | a | b | c | f
  deriving DecidableEq

instance : Fintype DemoOp where
  elems := {.a, .b, .c, .f}
  complete x := by cases x <;> simp

abbrev DemoSig : FOSig where
  Srt := Unit
  Op _ := DemoOp
  arity
    | .a => []
    | .b => []
    | .c => []
    | .f => [()]

/-- Concrete two-judgment family (`p` background fact, `q` derived target judgment). -/
inductive DemoJudg : Type where
  | p | q
  deriving DecidableEq

instance : Fintype DemoJudg where
  elems := {.p, .q}
  complete x := by cases x <;> simp

abbrev DemoTS : Signature := SmallStepSig DemoSig DemoJudg

abbrev tmA : EnvTerm DemoSig.toSignature () :=
  Term.op (S := envSig DemoSig.toSignature) (EnvOp.obj (S := DemoSig.toSignature) DemoOp.a) .nil

abbrev tmB : EnvTerm DemoSig.toSignature () :=
  Term.op (S := envSig DemoSig.toSignature) (EnvOp.obj (S := DemoSig.toSignature) DemoOp.b) .nil

abbrev tmC : EnvTerm DemoSig.toSignature () :=
  Term.op (S := envSig DemoSig.toSignature) (EnvOp.obj (S := DemoSig.toSignature) DemoOp.c) .nil

abbrev tmF (x : EnvTerm DemoSig.toSignature ()) : EnvTerm DemoSig.toSignature () :=
  Term.op (S := envSig DemoSig.toSignature) (EnvOp.obj (S := DemoSig.toSignature) DemoOp.f)
    (Args.cons (bs := []) x .nil)

/-- Bidirectional equation `a == b`. -/
def demoEqAB : SSEquation DemoSig DemoJudg where
  metas := []
  sort := ()
  lhs := .op .a .nil
  rhs := .op .b .nil
  premises := []
  lhsAllMetas := fun i => i.elim0
  rhsAllMetas := fun i => i.elim0

/-- Directional rewrite rule `b ~> c`. -/
def demoRwBC : SSRewriteRule DemoSig DemoJudg where
  metas := []
  sort := ()
  lhs := .op .b .nil
  rhs := .op .c .nil
  premises := []
  lhsAllMetas := fun i => i.elim0

/-- Conditional inference `q(f(x)) ← step (f(x)) (f(c)), absent p(x)`. -/
def demoInfQ : SSInferenceRule DemoSig DemoJudg where
  head := .q
  metas := [()]
  sort := ()
  lhs := .op .f (.cons (.mvar ⟨0, by decide⟩) .nil)
  premises :=
    [ .step () (.op .f (.cons (.mvar ⟨0, by decide⟩) .nil)) (.op .f (.cons (.op .c .nil) .nil)),
      .absent .p () (.mvar ⟨0, by decide⟩) ]
  lhsAllMetas := fun i => by fin_cases i; exact .inl rfl

/-- Full demo theory combining equation + rewrite + conditional inference + `absent`. -/
def demoTheory : SmallStepTheory DemoSig DemoJudg where
  equations := [demoEqAB]
  rewrites := [demoRwBC]
  inferences := [demoInfQ]

/-- Same demo theory with the single rewrite rule `demoRwBC` removed. -/
def demoTheoryNoRw : SmallStepTheory DemoSig DemoJudg where
  equations := [demoEqAB]
  rewrites := []
  inferences := [demoInfQ]

private theorem univ_unit_toList : (Finset.univ : Finset Unit).toList = [()] := by
  have hLen : (Finset.univ : Finset Unit).toList.length = 1 := by simp
  rcases List.length_eq_one_iff.mp hLen with ⟨u, hu⟩
  cases u
  exact hu

private theorem foArgPositions_demoSig : foArgPositions DemoSig = 1 := by
  unfold foArgPositions
  rw [univ_unit_toList]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hSum : ∀ (l : List DemoOp), l.Nodup → (∀ o : DemoOp, o ∈ l) →
      (l.map fun o => (DemoSig.arity (s := ()) o).length).sum = 1 := by
    intro l hNd hAll
    have hPerm : l.Perm [.a, .b, .c, .f] := by
      refine (List.perm_ext_iff_of_nodup hNd (by decide)).mpr ?_
      intro x; simp [hAll x]; cases x <;> decide
    have hMap := hPerm.map (fun o => (DemoSig.arity (s := ()) o).length)
    rw [hMap.sum_eq]
    decide
  exact hSum _ (Finset.nodup_toList _) (fun o => Finset.mem_toList.mpr (Finset.mem_univ o))

/-- Exact rule count of `compileSmallStepList demoTheory`: strictly 48 rules (`Fintype.card Site = 48`). -/
theorem demoTheory_rule_count :
    (compileSmallStepList demoTheory).length = 48 ∧
    @Fintype.card (Program.ofList (compileSmallStepList demoTheory)).Site
      (ofListSiteFintype (compileSmallStepList demoTheory)) = 48 := by
  have hF := compileSmallStepList_finite demoTheory
  have hLen : (compileSmallStepList demoTheory).length = 48 := by
    rw [hF.1, foArgPositions_demoSig]
    simp [demoTheory]
  exact ⟨hLen, hF.2.trans hLen⟩

private theorem eraseIdx_append_singleton {α : Type _} (l : List α) (x : α) :
    (l ++ [x]).eraseIdx l.length = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [List.eraseIdx_cons_succ, ih]

/-- Removing the single rewrite rule index `47` from `compileSmallStepList demoTheory` yields
`compileSmallStepList demoTheoryNoRw`. -/
theorem demoTheory_eraseIdx_47 :
    (compileSmallStepList demoTheory).eraseIdx 47 = compileSmallStepList demoTheoryNoRw := by
  have hLenNoRw : (compileSmallStepList demoTheoryNoRw).length = 47 := by
    have hF := compileSmallStepList_finite demoTheoryNoRw
    rw [hF.1, foArgPositions_demoSig]
    simp [demoTheoryNoRw]
  have hSplit : compileSmallStepList demoTheory =
      compileSmallStepList demoTheoryNoRw ++ [ruleRw demoRwBC] := by
    simp [compileSmallStepList, demoTheory, demoTheoryNoRw]
  rw [hSplit, ← hLenNoRw, eraseIdx_append_singleton]

/-- Helper showing any `IndexedTrace` over `rules` that never uses index `i` projects onto a
`ReflTransGen (RuleSyntax.Transition ... (Program.ofList (rules.eraseIdx i.1)))` run. -/
private theorem indexedTrace_avoiding_index_projects
    {O : Type} [DecidableEq O]
    {rules : List (Rule (Terms DemoTS))} (i : Fin rules.length)
    {w₁ w₂ : RuleSyntax.State (Terms DemoTS) O} {idxs : List (Fin rules.length)}
    (hTr : IndexedTrace (contextual DemoTS) O (declarations DemoTS) rules w₁ w₂ idxs)
    (hAvoid : i ∉ idxs) :
    Relation.ReflTransGen
      (RuleSyntax.Transition (contextual DemoTS) O (declarations DemoTS)
        (Program.ofList (rules.eraseIdx i.1))) w₁ w₂ := by
  induction hTr with
  | nil => exact .refl
  | @cons s u t j rest hStep _ ih =>
      have hji : j ≠ i := fun hEq => hAvoid (hEq ▸ List.mem_cons_self)
      have hAvoidRest : i ∉ rest := fun hm => hAvoid (List.mem_cons_of_mem _ hm)
      obtain ⟨f, _, hRuleEq, hValid, hRes⟩ := hStep
      have hMemErase : rules[j] ∈ rules.eraseIdx i.1 := by
        change rules[j.1] ∈ rules.eraseIdx i.1
        by_cases hlt : j.1 < i.1
        · have hjLen : j.1 < (rules.eraseIdx i.1).length := by
            rw [List.length_eraseIdx_of_lt i.isLt]; omega
          have hGet : (rules.eraseIdx i.1)[j.1]'hjLen = rules[j.1] :=
            List.getElem_eraseIdx_of_lt hjLen hlt
          rw [← hGet]
          exact List.getElem_mem hjLen
        · have hgt : i.1 < j.1 := by
            have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            omega
          have hjLen : j.1 - 1 < (rules.eraseIdx i.1).length := by
            rw [List.length_eraseIdx_of_lt i.isLt]; omega
          have hGet : (rules.eraseIdx i.1)[j.1 - 1]'hjLen = rules[j.1] := by
            have h1 := List.getElem_eraseIdx_of_ge (l := rules) (i := i.1) (j := j.1 - 1)
              hjLen (by omega)
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ j.1)] using h1
          rw [← hGet]
          exact List.getElem_mem hjLen
      obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp hMemErase
      let occ : (Program.ofList (rules.eraseIdx i.1)).Occurrences f.rule :=
        ⟨Program.ofListSite (rules.eraseIdx i.1) ⟨k, hk.1⟩,
          (Program.rule_ofListSite (rules.eraseIdx i.1) ⟨k, hk.1⟩).trans (hk.2.trans hRuleEq.symm)⟩
      let f' : Firing O (declarations DemoTS) (Program.ofList (rules.eraseIdx i.1)) s.frame :=
        f.relocate occ
      exact .head ⟨f', hValid, hRes⟩ (ih hAvoidRest)

/-- Background multiset containing `p(b)` (so `p(a)` is genuinely absent). -/
def demoBg : SSBg DemoSig DemoJudg := {⟨.p, (), tmB⟩}

/-- Background multiset containing `p(a)` (so `absent p(a)` is genuinely blocked). -/
def demoBgBlocked : SSBg DemoSig DemoJudg := {⟨.p, (), tmA⟩}

/-- Default scoped atom for constructing `initScopedState`. -/
def demoDefaultAtom : ScopedAtom DemoTS .atom :=
  ⟨Γ0, .op .aDone (.cons (.op .kHalt .nil) (.cons (encodeHyps []) .nil))⟩

/-- Concrete initial grounded `RuleSyntax.State` over `ℕ` for goal `g` with one background fact. -/
def demoInitState1 (bgFact : Σ _ : DemoJudg, Σ s : DemoSig.Srt, EnvTerm DemoSig.toSignature s)
    (g : SSGoal DemoSig DemoJudg) : RuleSyntax.State (Terms DemoTS) ℕ :=
  initScopedState demoDefaultAtom
    [ ⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons (.op .kHalt .nil) (.cons (encodeHyps []) .nil)))⟩,
      bgFactAtom bgFact ]

/-- Concrete initial grounded `RuleSyntax.State` over `ℕ` for goal `g` with empty background. -/
def demoInitState0 (g : SSGoal DemoSig DemoJudg) : RuleSyntax.State (Terms DemoTS) ℕ :=
  initScopedState demoDefaultAtom
    [ ⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons (.op .kHalt .nil) (.cons (encodeHyps []) .nil)))⟩ ]

private theorem carriesBag_demoInitState1
    (bgFact : Σ _ : DemoJudg, Σ s : DemoSig.Srt, EnvTerm DemoSig.toSignature s)
    (g : SSGoal DemoSig DemoJudg) :
    ScopedCarriesBag (demoInitState1 bgFact g) (initMachineBag {bgFact} [] g) := by
  have h := carriesBag_initScopedState demoDefaultAtom
    [ ⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons (.op .kHalt .nil) (.cons (encodeHyps []) .nil)))⟩,
      bgFactAtom bgFact ]
  have hBag : (([ ⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons (.op .kHalt .nil) (.cons (encodeHyps []) .nil)))⟩,
      bgFactAtom bgFact ] : List (ScopedAtom DemoTS .atom)) : Multiset (ScopedAtom DemoTS .atom)) =
      initMachineBag {bgFact} [] g := by
    simp only [initMachineBag, encodeBg, Multiset.map_singleton, Multiset.singleton_add]
    rfl
  rw [← hBag]
  exact h

private theorem carriesBag_demoInitState0 (g : SSGoal DemoSig DemoJudg) :
    ScopedCarriesBag (demoInitState0 g) (initMachineBag 0 [] g) := by
  simpa [demoInitState0, initMachineBag, encodeBg] using
    carriesBag_initScopedState demoDefaultAtom
      [ ⟨Γ0, .op .aEval (.cons (encodeGoal g) (.cons (.op .kHalt .nil) (.cons (encodeHyps []) .nil)))⟩ ]

/-- **Negative Control 1 (`negControl_missing_rule_index_cannot_fire`)**:
Deleting the single rewrite rule index `47` (`ruleRw demoRwBC`) from
`compileSmallStepList demoTheory` strictly prevents the dependent derivation of `q(f(a))`
on REAL `RuleSyntax.Transition`! -/
theorem negControl_missing_rule_index_cannot_fire :
    let rules := compileSmallStepList demoTheory
    let goalQ := SSGoal.judg .q () (tmF tmA)
    let wInit := demoInitState1 ⟨.p, (), tmB⟩ goalQ
    ¬ ∃ wFinal,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual DemoTS) ℕ (declarations DemoTS)
          (Program.ofList (rules.eraseIdx 47))) wInit wFinal ∧
      ScopedCarriesBag wFinal (finalMachineBag demoBg []) := by
  intro rules goalQ wInit hRun
  rw [demoTheory_eraseIdx_47] at hRun
  have hInit : ScopedCarriesBag wInit (initMachineBag demoBg [] goalQ) :=
    carriesBag_demoInitState1 ⟨.p, (), tmB⟩ goalQ
  have hAdequate := finite_smallStep_transition_adequate demoTheoryNoRw demoBg [] goalQ hInit
  have hDer : SSDerives demoTheoryNoRw demoBg [] (.goal goalQ) :=
    hAdequate.2.mp (hAdequate.1.mp hRun)
  -- `demoTheoryNoRw` has empty `rewrites`, so no `rwStep` is derivable.
  have hNoRw : ∀ H jf, SSDerives demoTheoryNoRw demoBg H jf →
      match jf with | .rwStep _ _ _ => False | _ => True := by
    intro H jf hD
    induction hD with
    | congRw _ _ _ _ ih => exact ih
    | rwRule hr _ _ => cases hr
    | _ => trivial
  -- Hence no `step` is derivable in `demoTheoryNoRw`.
  have hNoStep : ∀ s t₁ t₂, ¬ SSDerives demoTheoryNoRw demoBg [] (.goal (.step s t₁ t₂)) := by
    intro s t₁ t₂ hSt
    generalize hF : SSJudgForm.goal (SSGoal.step s t₁ t₂) = jf at hSt
    cases hSt with
    | stepMod _ hRw _ => cases hF; exact hNoRw _ _ hRw
    | _ => cases hF
  generalize hH : ([] : SSHyps DemoSig DemoJudg) = H at hDer
  dsimp only [goalQ] at hDer
  generalize hG : SSJudgForm.goal (SSGoal.judg (F := DemoSig) DemoJudg.q () (tmF tmA)) = jf at hDer
  cases hDer with
  | hyp hm => cases hG; subst hH; exact nomatch hm
  | infRule hinf env hPrems =>
      subst hH
      simp only [demoTheoryNoRw, List.mem_singleton] at hinf
      subst hinf
      exact hNoStep () _ _ (hPrems _ List.mem_cons_self)
  | _ => cases hG

/-- **Positive Control 1 (`posControl_finite_ruleIndex_trace_on_transition`)**:
The full demo theory (equation `a == b` + rewrite `b ~> c` + conditional inference
`q(f(x)) ← [step (f(x)) (f(c)), absent p(x)]`) compiles to a strictly finite 48-rule
`Program.ofList` (`Fintype.card Site = 48`), derives `q(f(a))` under `demoBg = {p(b)}` via
a concrete finite `IndexedTrace` of `Fin 48` rule indices on REAL `RuleSyntax.Transition`,
AND provably fires the concrete rewrite rule index `⟨47, _⟩` in that trace! -/
theorem posControl_finite_ruleIndex_trace_on_transition :
    let rules := compileSmallStepList demoTheory
    let goalQ := SSGoal.judg .q () (tmF tmA)
    let wInit := demoInitState1 ⟨.p, (), tmB⟩ goalQ
    rules.length = 48 ∧
    @Fintype.card (Program.ofList rules).Site (ofListSiteFintype rules) = 48 ∧
    ∃ wFinal, ∃ idxs : List (Fin rules.length),
      IndexedTrace (contextual DemoTS) ℕ (declarations DemoTS) rules wInit wFinal idxs ∧
      ScopedCarriesBag wFinal (finalMachineBag demoBg []) ∧
      0 < idxs.length ∧
      (⟨47, by rw [demoTheory_rule_count.1]; decide⟩ : Fin rules.length) ∈ idxs := by
  intro rules goalQ wInit
  have hCnt := demoTheory_rule_count
  refine ⟨hCnt.1, hCnt.2, ?_⟩
  have hInit : ScopedCarriesBag wInit (initMachineBag demoBg [] goalQ) :=
    carriesBag_demoInitState1 ⟨.p, (), tmB⟩ goalQ
  have hDer : SSDerives demoTheory demoBg [] (.goal goalQ) := by
    let envQ : EnvValAssign DemoSig demoInfQ.metas := fun _ => tmA
    have hEqAB : SSDerives demoTheory demoBg [] (.eqStep () tmA tmB) :=
      SSDerives.eqFwd (e := demoEqAB) List.mem_cons_self (fun i => i.elim0) (fun _ h => nomatch h)
    have hEqFAFB : SSDerives demoTheory demoBg [] (.goal (.eq () (tmF tmA) (tmF tmB))) :=
      .eqTrans (.congEq (o := DemoOp.f) ⟨0, by decide⟩ .nil hEqAB) (.eqRefl (tmF tmB))
    have hRwBC : SSDerives demoTheory demoBg [] (.rwStep () tmB tmC) :=
      SSDerives.rwRule (r := demoRwBC) List.mem_cons_self (fun i => i.elim0) (fun _ h => nomatch h)
    have hRwFBFC : SSDerives demoTheory demoBg [] (.rwStep () (tmF tmB) (tmF tmC)) :=
      .congRw (o := DemoOp.f) ⟨0, by decide⟩ .nil hRwBC
    have hStep : SSDerives demoTheory demoBg [] (.goal (.step () (tmF tmA) (tmF tmC))) :=
      .stepMod hEqFAFB hRwFBFC (.eqRefl (tmF tmC))
    have hAbs : SSDerives demoTheory demoBg [] (.goal (.absent .p () tmA)) := by
      refine .absent fun hMem => ?_
      simp only [demoBg, Multiset.mem_singleton] at hMem
      have hT := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hMem).2)).2
      cases hT
    exact SSDerives.infRule (inf := demoInfQ) List.mem_cons_self envQ (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hStep
      · rcases List.mem_cons.mp hp' with rfl | hNil
        · exact hAbs
        · exact nomatch hNil)
  obtain ⟨wFinal, idxs, hTr, hFinal⟩ :=
    (finite_smallStep_indexedTrace_iff_derives demoTheory demoBg [] goalQ hInit).mpr hDer
  let i47 : Fin rules.length := ⟨47, by rw [hCnt.1]; decide⟩
  have hMem47 : i47 ∈ idxs := by
    by_contra hNotIn
    exact negControl_missing_rule_index_cannot_fire
      ⟨wFinal, indexedTrace_avoiding_index_projects i47 hTr hNotIn, hFinal⟩
  have hPosLen : 0 < idxs.length := List.length_pos_of_mem hMem47
  exact ⟨wFinal, idxs, hTr, hFinal, hPosLen, hMem47⟩

/-- Concrete Church-frame term `fVar (fParent (fPair (fPair fClosed a) b))`. -/
def demoFrameTerm : EnvTerm DemoSig.toSignature () :=
  Term.op (S := envSig DemoSig.toSignature) (s := some ()) (EnvOp.fVar (S := DemoSig.toSignature) ())
    (Args.cons (bs := [])
      (Term.op (S := envSig DemoSig.toSignature) (s := none) (EnvOp.fParent (S := DemoSig.toSignature))
        (Args.cons (bs := [])
          (Term.op (S := envSig DemoSig.toSignature) (s := none) (EnvOp.fPair (S := DemoSig.toSignature) ())
            (Args.cons (bs := [])
              (Term.op (S := envSig DemoSig.toSignature) (s := none) (EnvOp.fPair (S := DemoSig.toSignature) ())
                (Args.cons (bs := [])
                  (Term.op (S := envSig DemoSig.toSignature) (s := none) (EnvOp.fClosed (S := DemoSig.toSignature)) .nil)
                  (Args.cons (bs := []) tmA .nil)))
              (Args.cons (bs := []) tmB .nil))) .nil)) .nil)

/-- First 42 base rules of `compileSmallStepList demoTheory` listed explicitly. -/
abbrev demoTheoryBase42 : List (Rule (Terms DemoTS)) :=
  [ ruleDoneThen, ruleDonePopHyp, ruleFrameParentClosed,
    ruleDescendFParent, ruleReturnFParent,
    ruleEvalNorm none, ruleNormStay none, ruleNormStep none, ruleNormLoop none, ruleCheckVal none,
    ruleEvalNorm (some ()), ruleNormStay (some ()), ruleNormStep (some ()),
    ruleNormLoop (some ()), ruleCheckVal (some ()),
    ruleEvalEq (), ruleEvalStep (), ruleEvalReach (), ruleEvalJudg (), ruleEvalAbsent (),
    ruleEvalWithHyp (), ruleDoneEmitRet (), ruleExStay (), ruleExStep (), ruleExLoop (),
    ruleStepStart (), ruleStepMid (), ruleStepPost (), ruleReachDone (), ruleReachStep (),
    ruleReachLoop (), ruleHypStart (), ruleHypHit (), ruleFrameParentPair (),
    ruleFrameVarPair (), ruleDescendFVar (), ruleReturnFVar (), ruleDescendFPairL (),
    ruleReturnFPairL (), ruleDescendFPairR (), ruleReturnFPairR (),
    ruleHypSkip () () ]

/-- Exact prefix decomposition of `compileSmallStepList demoTheory` for the first 42 base rules. -/
private theorem demoTheory_base_prefix :
    compileSmallStepList demoTheory =
      demoTheoryBase42 ++
      ((Finset.univ : Finset (DemoSig.Op ())).toList.flatMap (fun o =>
        (List.finRange (DemoSig.arity (s := ()) o).length).flatMap fun idx =>
          [ ruleDescendOp o idx, ruleReturnOp o idx ]) ++
       [ ruleEqFwd demoEqAB, ruleEqRev demoEqAB, ruleInf demoInfQ, ruleRw demoRwBC ]) := by
  simp only [compileSmallStepList, baseSmallStepRules, demoTheory, demoTheoryBase42,
    univ_unit_toList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_assoc, List.nil_append, List.cons_append]

private theorem demoTheory_getElem_of_prefix {k : ℕ} (hk : k < 42)
    (r : Rule (Terms DemoTS))
    (hAt : demoTheoryBase42[k]'(by exact hk) = r) :
    (compileSmallStepList demoTheory)[k]'(by rw [demoTheory_rule_count.1]; omega) = r := by
  have hk' : k < demoTheoryBase42.length := hk
  simp only [demoTheory_base_prefix, List.getElem_append_left hk']
  exact hAt

/-- **Positive Control 2 (`posControl_smallStep_churchFrame_norm_on_transition`)**:
The concrete Church-frame term `fVar (fParent (fPair (fPair fClosed a) b))` normalizes
step-by-step to `a` under `Program.ofList (compileSmallStepList demoTheory)` on REAL
`RuleSyntax.Transition` via the **EXPLICIT 11-step concrete `Fin 48` index trace**
`[10, 12, 35, 33, 36, 13, 12, 34, 13, 11, 14]`! -/
theorem posControl_smallStep_churchFrame_norm_on_transition :
    let rules := compileSmallStepList demoTheory
    let goalN := SSGoal.norm (some ()) demoFrameTerm tmA
    let wInit := demoInitState0 goalN
    let hLen : rules.length = 48 := demoTheory_rule_count.1
    let mkIdx : (n : ℕ) → n < 48 → Fin rules.length := fun n hn => ⟨n, by rw [hLen]; exact hn⟩
    let concreteIdxs : List (Fin rules.length) :=
      [ mkIdx 10 (by decide), mkIdx 12 (by decide), mkIdx 35 (by decide),
        mkIdx 33 (by decide), mkIdx 36 (by decide), mkIdx 13 (by decide),
        mkIdx 12 (by decide), mkIdx 34 (by decide), mkIdx 13 (by decide),
        mkIdx 11 (by decide), mkIdx 14 (by decide) ]
    frameBetaNorm demoFrameTerm = tmA ∧
    ∃ wFinal,
      IndexedTrace (contextual DemoTS) ℕ (declarations DemoTS) rules wInit wFinal concreteIdxs ∧
      ScopedCarriesBag wFinal (finalMachineBag 0 []) := by
  intro rules goalN wInit hLen mkIdx concreteIdxs
  refine ⟨rfl, ?_⟩
  let fClosedG : Term DemoTS Γ0 (.val none) :=
    Term.op (S := DemoTS) (SmallOp.fClosed (F := DemoSig) (Judg := DemoJudg)) .nil
  let tmAG : Term DemoTS Γ0 (.val (some ())) := embedVal tmA
  let tmBG : Term DemoTS Γ0 (.val (some ())) := embedVal tmB
  let innerPairG : Term DemoTS Γ0 (.val none) :=
    Term.op (S := DemoTS) (SmallOp.fPair (F := DemoSig) (Judg := DemoJudg) ()) (.cons fClosedG (.cons tmAG .nil))
  let outerPairG : Term DemoTS Γ0 (.val none) :=
    Term.op (S := DemoTS) (SmallOp.fPair (F := DemoSig) (Judg := DemoJudg) ()) (.cons innerPairG (.cons tmBG .nil))
  let parentG : Term DemoTS Γ0 (.val none) :=
    Term.op (S := DemoTS) (SmallOp.fParent (F := DemoSig) (Judg := DemoJudg)) (.cons outerPairG .nil)
  let u0G : Term DemoTS Γ0 (.val (some ())) :=
    Term.op (S := DemoTS) (SmallOp.fVar (F := DemoSig) (Judg := DemoJudg) ()) (.cons parentG .nil)
  let u1G : Term DemoTS Γ0 (.val (some ())) :=
    Term.op (S := DemoTS) (SmallOp.fVar (F := DemoSig) (Judg := DemoJudg) ()) (.cons innerPairG .nil)
  let hNilG : Term DemoTS Γ0 .hyps := encodeHyps []
  let kH : Term DemoTS Γ0 .cont :=
    Term.op (S := DemoTS) (SmallOp.kHalt (F := DemoSig) (Judg := DemoJudg)) .nil
  let k1 : Term DemoTS Γ0 .cont :=
    Term.op (S := DemoTS) (SmallOp.kCheckVal (F := DemoSig) (Judg := DemoJudg) (some ())) (.cons tmAG (.cons kH .nil))
  let k2 : Term DemoTS Γ0 .cont :=
    Term.op (S := DemoTS) (SmallOp.kNormLoop (F := DemoSig) (Judg := DemoJudg) (some ())) (.cons k1 .nil)
  let k3 : Term DemoTS Γ0 .cont :=
    Term.op (S := DemoTS) (SmallOp.kFVar (F := DemoSig) (Judg := DemoJudg) ()) (.cons k2 .nil)
  have hFC : embedVal (Judg := DemoJudg)
      (Term.op (S := envSig DemoSig.toSignature) (s := none)
        (EnvOp.fClosed (S := DemoSig.toSignature)) .nil) = fClosedG := by
    conv_lhs => unfold embedVal
  have hEmbed0 : embedVal (Judg := DemoJudg) demoFrameTerm = u0G := by
    simp only [demoFrameTerm, embedVal_fVar, embedVal_fParent, embedVal_fPair, hFC,
      u0G, parentG, outerPairG, innerPairG, fClosedG, tmAG, tmBG]
  let dFrame (srts : List (SmallSrt DemoSig.Srt)) := sFrame (F := DemoSig) (Judg := DemoJudg) srts
  -- Step 1 (idx 10 = ruleEvalNorm (some ()))
  let v1 : (v : (dFrame [.val (some ()), .val (some ()), .cont, .hyps]).Names) →
      Term DemoTS ((dFrame [.val (some ()), .val (some ()), .cont, .hyps]).arity v).1
                  ((dFrame [.val (some ()), .val (some ()), .cont, .hyps]).arity v).2 := fun
    | ⟨0, _⟩ => u0G | ⟨1, _⟩ => tmAG | ⟨2, _⟩ => kH | ⟨3, _⟩ => hNilG
    | ⟨_ + 4, h⟩ => absurd h (by simp)
  have s1 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
        exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
        exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
        exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
    (mkIdx 10 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleEvalNorm (some ())) rfl) v1 (fun _ h => nomatch h)
  -- Step 2 (idx 12 = ruleNormStep (some ()))
  let v2 : (v : (dFrame [.val (some ()), .cont, .hyps]).Names) →
      Term DemoTS ((dFrame [.val (some ()), .cont, .hyps]).arity v).1
                  ((dFrame [.val (some ()), .cont, .hyps]).arity v).2 := fun
    | ⟨0, _⟩ => u0G | ⟨1, _⟩ => k1 | ⟨2, _⟩ => hNilG
    | ⟨_ + 3, h⟩ => absurd h (by simp)
  have s2 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
        exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
        exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
    (mkIdx 12 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleNormStep (some ())) rfl) v2 (fun _ h => nomatch h)
  -- Step 3 (idx 35 = ruleDescendFVar ())
  let v3 : (v : (dFrame [.val none, .cont, .hyps]).Names) →
      Term DemoTS ((dFrame [.val none, .cont, .hyps]).arity v).1
                  ((dFrame [.val none, .cont, .hyps]).arity v).2 := fun
    | ⟨0, _⟩ => parentG | ⟨1, _⟩ => k2 | ⟨2, _⟩ => hNilG
    | ⟨_ + 3, h⟩ => absurd h (by simp)
  have s3 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
        exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
        exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
    (mkIdx 35 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleDescendFVar ()) rfl) v3 (fun _ h => nomatch h)
  -- Step 4 (idx 33 = ruleFrameParentPair ())
  let v4 : (v : (dFrame [.val none, .val (some ()), .cont, .hyps]).Names) →
      Term DemoTS ((dFrame [.val none, .val (some ()), .cont, .hyps]).arity v).1
                  ((dFrame [.val none, .val (some ()), .cont, .hyps]).arity v).2 := fun
    | ⟨0, _⟩ => innerPairG | ⟨1, _⟩ => tmBG | ⟨2, _⟩ => k3 | ⟨3, _⟩ => hNilG
    | ⟨_ + 4, h⟩ => absurd h (by simp)
  have s4 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inr (.inl (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
        exact .inr (.inl (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
        exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
        exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
    (mkIdx 33 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleFrameParentPair ()) rfl) v4 (fun _ h => nomatch h)
  -- Step 5 (idx 36 = ruleReturnFVar ())
  let v5 : (v : (dFrame [.val none, .cont, .hyps]).Names) →
      Term DemoTS ((dFrame [.val none, .cont, .hyps]).arity v).1
                  ((dFrame [.val none, .cont, .hyps]).arity v).2 := fun
    | ⟨0, _⟩ => innerPairG | ⟨1, _⟩ => k2 | ⟨2, _⟩ => hNilG
    | ⟨_ + 3, h⟩ => absurd h (by simp)
  have s5 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
        exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
        exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
    (mkIdx 36 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleReturnFVar ()) rfl) v5 (fun _ h => nomatch h)
  -- Step 6 (idx 13 = ruleNormLoop (some ()))
  let v6 : (v : (dFrame [.val (some ()), .cont, .hyps]).Names) →
      Term DemoTS ((dFrame [.val (some ()), .cont, .hyps]).arity v).1
                  ((dFrame [.val (some ()), .cont, .hyps]).arity v).2 := fun
    | ⟨0, _⟩ => u1G | ⟨1, _⟩ => k1 | ⟨2, _⟩ => hNilG
    | ⟨_ + 3, h⟩ => absurd h (by simp)
  have s6 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
        exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
        exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
    (mkIdx 13 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleNormLoop (some ())) rfl) v6 (fun _ h => nomatch h)
  -- Step 7 (idx 12 = ruleNormStep (some ()))
  have s7 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
        exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
        exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
    (mkIdx 12 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleNormStep (some ())) rfl) v6 (fun _ h => nomatch h)
  -- Step 8 (idx 34 = ruleFrameVarPair ())
  let v8 : (v : (dFrame [.val none, .val (some ()), .cont, .hyps]).Names) →
      Term DemoTS ((dFrame [.val none, .val (some ()), .cont, .hyps]).arity v).1
                  ((dFrame [.val none, .val (some ()), .cont, .hyps]).arity v).2 := fun
    | ⟨0, _⟩ => fClosedG | ⟨1, _⟩ => tmAG | ⟨2, _⟩ => k2 | ⟨3, _⟩ => hNilG
    | ⟨_ + 4, h⟩ => absurd h (by simp)
  have s8 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inr (.inl (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
        exact .inr (.inl (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))));
        exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
        exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
    (mkIdx 34 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleFrameVarPair ()) rfl) v8 (fun _ h => nomatch h)
  -- Step 9 (idx 13 = ruleNormLoop (some ()))
  let v9 : (v : (dFrame [.val (some ()), .cont, .hyps]).Names) →
      Term DemoTS ((dFrame [.val (some ()), .cont, .hyps]).arity v).1
                  ((dFrame [.val (some ()), .cont, .hyps]).arity v).2 := fun
    | ⟨0, _⟩ => tmAG | ⟨1, _⟩ => k1 | ⟨2, _⟩ => hNilG
    | ⟨_ + 3, h⟩ => absurd h (by simp)
  have s9 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
        exact .inr (.inr (.inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
        exact .inr (.inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))))])
    (mkIdx 13 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleNormLoop (some ())) rfl) v9 (fun _ h => nomatch h)
  -- Step 10 (idx 11 = ruleNormStay (some ()))
  have s10 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
        exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
        exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
    (mkIdx 11 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleNormStay (some ())) rfl) v9 (fun _ h => nomatch h)
  -- Step 11 (idx 14 = ruleCheckVal (some ()))
  let v11 : (v : (dFrame [.val (some ()), .cont, .hyps]).Names) →
      Term DemoTS ((dFrame [.val (some ()), .cont, .hyps]).arity v).1
                  ((dFrame [.val (some ()), .cont, .hyps]).arity v).2 := fun
    | ⟨0, _⟩ => tmAG | ⟨1, _⟩ => kH | ⟨2, _⟩ => hNilG
    | ⟨_ + 3, h⟩ => absurd h (by simp)
  have s11 := singleToken_step_intro (BG := (0 : SSBg DemoSig DemoJudg)) (rules := rules)
    (by intro v; fin_cases v <;> [exact .inl ((mentionsMeta_generator_iff _ _).mpr rfl);
        exact .inr (.inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl))));
        exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
    (mkIdx 14 (by decide)) (demoTheory_getElem_of_prefix (by decide) (ruleCheckVal (some ())) rfl) v11 (fun _ h => nomatch h)
  simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen,
    v1, v2, v3, v4, v5, v6, v8, v9, v11] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  have hGTr : GuardedIndexedTrace SmallSrt.atom rules
      (initMachineBag 0 [] goalN) (finalMachineBag 0 []) concreteIdxs := by
    change GuardedIndexedTrace SmallSrt.atom rules
      ({⟨Γ0, Term.op (S := DemoTS) (SmallOp.aEval (F := DemoSig) (Judg := DemoJudg))
        (.cons (Term.op (S := DemoTS) (SmallOp.gNorm (F := DemoSig) (Judg := DemoJudg) (some ()))
          (.cons (embedVal demoFrameTerm) (.cons tmAG .nil)))
        (.cons kH (.cons hNilG .nil)))⟩} + encodeBg 0)
      ({⟨Γ0, Term.op (S := DemoTS) (SmallOp.aDone (F := DemoSig) (Judg := DemoJudg))
        (.cons kH (.cons hNilG .nil))⟩} + encodeBg 0) concreteIdxs
    rw [hEmbed0]
    exact .cons s1 (.cons s2 (.cons s3 (.cons s4 (.cons s5 (.cons s6
      (.cons s7 (.cons s8 (.cons s9 (.cons s10 (.cons s11 .nil))))))))))
  exact guarded_indexed_runs_forward (compileSmallStep_wf demoTheory)
    (carriesBag_demoInitState0 goalN) hGTr

/-- **Negative Control 2 (`negControl_invalid_rule_index_absent_blocked`)**:
When `p(a)` IS present in the multiset (`demoBgBlocked = {p(a)}`):
1. The guarded `absent` rule at index `19` (`ruleEvalAbsent ()`, carrying
   `Check.predicate .none (aBgFact () $j $t)`) literally **cannot fire** as an `IndexedStep`
   on REAL `RuleSyntax.Transition` from the `absent p(a)` state;
2. No multi-step `RuleSyntax.Transition` run of `Program.ofList (compileSmallStepList demoTheory)`
   can derive `q(f(a))` under `demoBgBlocked`! -/
theorem negControl_invalid_rule_index_absent_blocked :
    let rules := compileSmallStepList demoTheory
    let idxAbs : Fin rules.length := ⟨19, by rw [demoTheory_rule_count.1]; decide⟩
    let goalAbs := SSGoal.absent .p () tmA
    let goalQ := SSGoal.judg .q () (tmF tmA)
    let wInitAbs := demoInitState1 ⟨.p, (), tmA⟩ goalAbs
    let wInitQ := demoInitState1 ⟨.p, (), tmA⟩ goalQ
    (∀ w', ¬ IndexedStep (contextual DemoTS) ℕ (declarations DemoTS) rules idxAbs wInitAbs w') ∧
    (¬ ∃ wFinal,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual DemoTS) ℕ (declarations DemoTS)
          (Program.ofList rules)) wInitQ wFinal ∧
      ScopedCarriesBag wFinal (finalMachineBag demoBgBlocked [])) := by
  intro rules idxAbs goalAbs goalQ wInitAbs wInitQ
  constructor
  · intro w' hStep
    have hCarry : ScopedCarriesBag wInitAbs (initMachineBag demoBgBlocked [] goalAbs) :=
      carriesBag_demoInitState1 ⟨.p, (), tmA⟩ goalAbs
    obtain ⟨M', hMStep, _⟩ :=
      guarded_indexed_bisim_backward (compileSmallStep_wf demoTheory) hCarry hStep
    obtain ⟨taken, read, made, hFires, hLe, hEq⟩ := hMStep
    have hRule19 : rules[idxAbs] = ruleEvalAbsent () :=
      demoTheory_getElem_of_prefix (by decide) (ruleEvalAbsent ()) rfl
    rw [hRule19] at hFires
    obtain ⟨vals, hA, _, hNotBg⟩ := singleToken_step_elim
      (by intro v; fin_cases v <;> [exact .inl (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inl (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)));
          exact .inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl));
          exact .inr (.inr (.inl ((mentionsMeta_generator_iff _ _).mpr rfl)))])
      (by intro vals; exact isActive_of_ne_bg _ (fun _ h => nomatch h)) hFires hLe hEq
    simp only [evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil, evalRuleTerm_gen] at hA
    have hp := Args.cons.inj (eq_of_heq (Term.op.inj hA).2)
    have hGA := Args.cons.inj (eq_of_heq (Term.op.inj hp.1).2)
    have hV0 : vals ⟨0, by decide⟩ = encodeJudg DemoJudg.p := hGA.1.symm
    have hV1 : vals ⟨1, by decide⟩ = embedVal tmA := (Args.cons.inj hGA.2).1.symm
    have hGuardEq : (⟨Γ0, evalRuleTerm vals (sop (.aBgFact ())
        (.cons (sv ⟨0, by simp⟩) (.cons (sv ⟨1, by simp⟩) .nil)))⟩ : ScopedAtom DemoTS .atom) =
        bgFactAtom ⟨.p, (), tmA⟩ := by
      simp only [bgFactAtom, evalRuleTerm_op, evalRuleArgs_cons, evalRuleArgs_nil,
        evalRuleTerm_gen, hV0, hV1]
    exact hNotBg _ rfl (hGuardEq ▸ Multiset.mem_map_of_mem bgFactAtom (Multiset.mem_singleton_self _))
  · intro hRun
    have hInit : ScopedCarriesBag wInitQ (initMachineBag demoBgBlocked [] goalQ) :=
      carriesBag_demoInitState1 ⟨.p, (), tmA⟩ goalQ
    have hAdequate := finite_smallStep_transition_adequate demoTheory demoBgBlocked [] goalQ hInit
    have hDer : SSDerives demoTheory demoBgBlocked [] (.goal goalQ) :=
      hAdequate.2.mp (hAdequate.1.mp hRun)
    generalize hH : ([] : SSHyps DemoSig DemoJudg) = H at hDer
    dsimp only [goalQ] at hDer
    generalize hG : SSJudgForm.goal (SSGoal.judg (F := DemoSig) DemoJudg.q () (tmF tmA)) = jf at hDer
    cases hDer with
    | hyp hm => cases hG; subst hH; exact nomatch hm
    | infRule hinf env hPrems =>
        subst hH
        simp only [demoTheory, List.mem_singleton] at hinf
        subst hinf
        have hGoalEq : SSGoal.judg (F := DemoSig) DemoJudg.q () (evalPat env demoInfQ.lhs) =
            SSGoal.judg (F := DemoSig) DemoJudg.q () (tmF tmA) := SSJudgForm.goal.inj hG.symm
        have hLhs : evalPat env demoInfQ.lhs = tmF tmA :=
          eq_of_heq (SSGoal.judg.inj hGoalEq).2.2
        have hEqTm : env ⟨0, by decide⟩ = tmA :=
          (Args.cons.inj (eq_of_heq (Term.op.inj hLhs).2)).1
        have hAbs := hPrems (.absent .p () (.mvar ⟨0, by decide⟩))
          (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [evalPremise, evalPat, hEqTm] at hAbs
        generalize hHA : ([] : SSHyps DemoSig DemoJudg) = HA at hAbs
        generalize hGA : SSJudgForm.goal (SSGoal.absent (F := DemoSig) DemoJudg.p () tmA) = jfA at hAbs
        cases hAbs with
        | absent hNotIn => cases hGA; exact hNotIn (Multiset.mem_singleton_self _)
        | _ => cases hGA
    | _ => cases hG

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.FiniteRuleTransition
