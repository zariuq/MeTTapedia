-- SPDX-License-Identifier: Apache-2.0

/-
Module: Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.PrologCoreAdequacy
Purpose: Relate independently specified pure Prolog behavior to compiled
  PLeaTTa goals and the sealed small-step machine.
Trusted boundary: none
-/
module

public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.CompilerAdequacy
public import Mettapedia.Languages.MeTTa.PLeaTTa.Semantics
public import Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.PrologSemantics
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.BarrierCache
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.Unification


@[expose] public section

namespace Mettapedia.Languages.MeTTa.PLeaTTa.PrologCoreAdequacy

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom Subst GroundingTable)
open Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.PrologCore
open Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.PrologCore.Declarative

/-- The public compiler exposes the explicit-failure implementation of the
pinned zero-argument `empty` operation whenever no translator hook shadows
the built-in. -/
theorem compileExpr_empty_eq (env : CEnv) (counter : Nat)
    (noHook : env.translatorRules.contains "empty" = false) :
    compileExpr env counter (.expr [.sym "empty"]) =
      .ok (.sym "True",
        [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.sym "True") (.sym "False")], counter) := by
  simpa only [compileExpr, Nat.add_assoc, Nat.reduceAdd] using
    compileExprFuel_empty_eq
      (compilerFuel (.expr [.sym "empty"]) + 61) counter env noHook

/-- An immediately inconsistent equation worklist fails independently of the
unifier's structurally decreasing fuel. -/
theorem unifyRounds_of_decomposeAll_none (fuel : Nat)
    (equations : List (Atom × Atom)) (binding : Subst)
    (inconsistent : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeAll equations = none) :
    Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyRounds fuel equations binding = none := by
  cases fuel <;> simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyRounds, inconsistent]

/-- Comparator-parametric form of immediate worklist inconsistency. -/
theorem unifyRoundsWith_of_decomposeAllWith_none
    (groundEq : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Ground → Mettapedia.Languages.MeTTa.PLeaTTa.Source.Ground → Bool) (fuel : Nat)
    (equations : List (Atom × Atom)) (binding : Subst)
    (inconsistent :
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeAllWith groundEq equations = none) :
    Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyRoundsWith groundEq fuel equations binding = none := by
  cases fuel <;>
    simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyRoundsWith, inconsistent]

/-- The executable unifier rejects the distinct canonical truth values under
every existing substitution. -/
theorem unifyB_true_false_none (binding : Subst) :
    unifyB binding (.sym "True") (.sym "False") = none := by
  have hunify : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyTopWith prologGroundIdentical
      (.sym "True") (.sym "False") = none := by
    unfold Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyTopWith
    rw [unifyRoundsWith_of_decomposeAllWith_none]
    rfl
  simp [unifyB, unifyTopExact, hunify]

/-- An executable branch containing only the false equality takes one
seal-covered semantic step to a terminal branch with no new answer when no
alternative remains. -/
theorem compiled_empty_step_fails (program : Prog) (grounding : GroundingTable)
    (c : Conf) (binding : Subst)
    (current : c.cur = some
      ([Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.sym "True") (.sym "False")], binding))
    (noAlternatives : c.alts = []) :
    ∃ terminal,
      Step program grounding c terminal ∧
      Terminal terminal ∧
      terminal.answers = c.answers := by
  let terminal := pull { c with cur := none }
  refine ⟨terminal, ?_, ?_, ?_⟩
  · exact Step.eq_fail c (.sym "True") (.sym "False") [] binding current
      (unifyB_true_false_none binding)
  · cases barrierCache : c.barriers <;>
      simp [terminal, Terminal, pull, pullAuxTracked, pullAuxCached,
        pullAux, noAlternatives, barrierCache]
  · cases barrierCache : c.barriers <;>
      simp [terminal, pull, pullAuxTracked, pullAuxCached, pullAux,
        noAlternatives, barrierCache]

/-- The compiler's explicit false equality and pinned PeTTa's `empty/1`
call agree on pure declarative success: neither can produce a solution.  The
machine theorem above separately connects the executable equality to the
sealed operational semantics. -/
theorem compileExpr_empty_failure_adequate (env : CEnv) (counter : Nat)
    (noHook : env.translatorRules.contains "empty" = false)
    (nativeResult : Term) :
    compileExpr env counter (.expr [.sym "empty"]) =
        .ok (.sym "True",
          [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.sym "True") (.sym "False")], counter) ∧
      DeclarativelyEquivalent emptyProgram
        [.call "empty" [nativeResult]]
        [.unify (.atom "true") (.atom "false")] := by
  exact ⟨compileExpr_empty_eq env counter noHook,
    empty_call_false_unification_equivalent nativeResult⟩

/-- Soundness of the executable `empty` shortcut against the independent
pinned translation and complete ordered observations.  No result-term
agreement is claimed: both goal sequences fail, so neither result is
observable. -/
theorem compileExpr_empty_behavioral_sound {state : TranslatorState}
    (env : CEnv) (agreement : Mettapedia.Languages.MeTTa.PLeaTTa.CompilerAdequacy.EnvAgrees state env)
    {counter : Nat} {source : Atom} {term : Term}
    {nativeGoals : List PeTTaSpec.PrologCore.Goal} {nextCounter : Nat}
    (native :
      TranslatesEmpty state counter source term nativeGoals nextCounter) :
    compileExpr env counter source =
        .ok (.sym "True",
          [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.sym "True") (.sym "False")], nextCounter) ∧
      ∀ calls, Declarative.Ordered.EmptyCallFails calls →
        Declarative.Ordered.AllEquivalent calls nativeGoals
          [.unify (.atom "true") (.atom "false")] := by
  cases native with
  | @call result notShadowed =>
      exact ⟨compileExpr_empty_eq env counter
          (agreement.notContains notShadowed),
        fun calls emptyFails =>
          Declarative.Ordered.empty_call_false_unification_all_equivalent
            calls emptyFails (.variable result)⟩

/-- Completeness of the `empty` shortcut on its independent supported
fragment.  Any successful executable compilation has the exact failing goal
shape and is backed by the pinned translation derivation. -/
theorem compileExpr_empty_behavioral_complete {state : TranslatorState}
    (env : CEnv) (agreement : Mettapedia.Languages.MeTTa.PLeaTTa.CompilerAdequacy.EnvAgrees state env)
    {counter : Nat} {source internal : Atom}
    {executableGoals : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal} {nextCounter : Nat}
    (supported : SupportedEmpty state counter source)
    (compiled : compileExpr env counter source =
      .ok (internal, executableGoals, nextCounter)) :
    ∃ term nativeGoals,
      TranslatesEmpty state counter source term nativeGoals nextCounter ∧
      internal = .sym "True" ∧
      executableGoals =
        [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.sym "True") (.sym "False")] ∧
      ∀ calls, Declarative.Ordered.EmptyCallFails calls →
        Declarative.Ordered.AllEquivalent calls nativeGoals
          [.unify (.atom "true") (.atom "false")] := by
  obtain ⟨term, nativeGoals, referenceCounter, native⟩ := supported
  obtain ⟨referenceCompiled, behavior⟩ :=
    compileExpr_empty_behavioral_sound env agreement native
  have resultEquality :
      (internal, executableGoals, nextCounter) =
        (.sym "True",
          [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.sym "True") (.sym "False")],
          referenceCounter) :=
    Except.ok.inj (compiled.symm.trans referenceCompiled)
  cases resultEquality
  exact ⟨term, nativeGoals, native, rfl, rfl, behavior⟩

/-- One composed source-to-machine failure slice for `empty`: the independent
native translation determines the real executable compilation, whose sealed
step reaches a terminal state without appending an answer. -/
theorem compileExpr_empty_source_to_step_failure {state : TranslatorState}
    (env : CEnv) (agreement : Mettapedia.Languages.MeTTa.PLeaTTa.CompilerAdequacy.EnvAgrees state env)
    {counter : Nat} {source : Atom} {term : Term}
    {nativeGoals : List PeTTaSpec.PrologCore.Goal} {nextCounter : Nat}
    (native :
      TranslatesEmpty state counter source term nativeGoals nextCounter)
    (program : Prog) (grounding : GroundingTable) (c : Conf) (binding : Subst)
    (current : c.cur = some
      ([Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.sym "True") (.sym "False")], binding))
    (noAlternatives : c.alts = []) :
    compileExpr env counter source =
        .ok (.sym "True",
          [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.sym "True") (.sym "False")], nextCounter) ∧
      ∃ terminal,
        Step program grounding c terminal ∧
        Terminal terminal ∧ terminal.answers = c.answers := by
  obtain ⟨compiled, _behavior⟩ :=
    compileExpr_empty_behavioral_sound env agreement native
  exact ⟨compiled,
    compiled_empty_step_fails program grounding c binding current
      noAlternatives⟩

/-! ## Fresh-result capture for `once/1` -/

/-- A variable absent from its target decomposes to exactly one binding.
The occurs premise is essential: recursive targets are rejected below. -/
theorem decomposeEq_fresh_variable (fresh : String) (target : Atom)
    (hoccurs : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.occurs fresh target = false) :
    Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeEq (.var fresh) target = some [(fresh, target)] := by
  cases target with
  | sym name => rfl
  | var name =>
      have hne : fresh ≠ name := by
        simpa [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.occurs] using hoccurs
      simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeEq, hne]
  | gnd ground => rfl
  | expr atoms => rfl

/-- The structurally recursive unifier eliminates one fresh variable and
returns precisely its singleton binding. -/
theorem unifyTop_fresh_variable (fresh : String) (target : Atom)
    (hoccurs : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.occurs fresh target = false) :
    Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyTop (.var fresh) target = some [(fresh, target)] := by
  have hdecompose := decomposeEq_fresh_variable fresh target hoccurs
  have hpositive : 0 < (Atom.var fresh).size + target.size := by
    cases target <;> simp [Atom.size]
  obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt hpositive)
  have hdone : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyRounds fuel [] [(fresh, target)] =
      some [(fresh, target)] := by
    cases fuel <;> rfl
  unfold Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyTop
  rw [hfuel]
  simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyRounds, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeAll,
    hdecompose, hoccurs, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.extend, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.erase, hdone]

/-- A fresh variable is eliminated identically for every ground comparator:
the comparator is unreachable at the variable-elimination step. -/
theorem unifyTopWith_fresh_variable
    (groundEq : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Ground → Mettapedia.Languages.MeTTa.PLeaTTa.Source.Ground → Bool)
    (fresh : String) (target : Atom)
    (hoccurs : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.occurs fresh target = false) :
    Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyTopWith groundEq (.var fresh) target =
      some [(fresh, target)] := by
  have hdecompose :
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeEqWith groundEq (.var fresh) target =
        some [(fresh, target)] := by
    cases target with
    | sym name => rfl
    | var name =>
        have hne : fresh ≠ name := by
          simpa [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.occurs] using hoccurs
        simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeEqWith, hne]
    | gnd ground => rfl
    | expr atoms => rfl
  have hpositive : 0 < (Atom.var fresh).size + target.size := by
    cases target <;> simp [Atom.size]
  obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt hpositive)
  have hdone :
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyRoundsWith groundEq fuel [] [(fresh, target)] =
        some [(fresh, target)] := by
    cases fuel <;> rfl
  unfold Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyTopWith
  rw [hfuel]
  simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyRoundsWith, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeAllWith,
    hdecompose, hoccurs, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.extend, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.erase, hdone]

/-- Capturing a template into a name fresh for both the incoming binding and
the resolved template succeeds with the exact composed substitution. -/
theorem unifyB_fresh_capture (binding : Subst) (fresh : String)
    (template : Atom)
    (hlookup : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup binding fresh = none)
    (hfresh : fresh ∉ (subst binding template).vars) :
    unifyB binding (.var fresh) template =
      some (Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.compose [(fresh, subst binding template)] binding) := by
  have hoccurs : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.occurs fresh (subst binding template) = false :=
    occurs_eq_false_of_not_mem_vars fresh (subst binding template) hfresh
  let target := subst binding template
  have hunify : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyTopWith prologGroundIdentical
      (.var fresh) target =
      some [(fresh, target)] :=
    unifyTopWith_fresh_variable prologGroundIdentical fresh target hoccurs
  have htopological : SubstTopological [(fresh, target)] :=
    SubstTopological.cons_of_fresh [] emptySubstTopological fresh target
      (by simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup]) hfresh
      (by simp [AtomAvoids, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])
  have hlookupSingleton :
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup [(fresh, target)] fresh = some target := by
    simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup]
  have hexact : subst [(fresh, target)] (.var fresh) =
      subst [(fresh, target)] target :=
    htopological.subst_var_of_lookup [(fresh, target)] fresh target
      hlookupSingleton
  have hwrapped : unifyTopExact (.var fresh) target =
      some [(fresh, target)] :=
    unifyTopExact_of_underlying_exact (.var fresh) target
      [(fresh, target)] hunify hexact
  unfold unifyB
  rw [subst_var_of_lookup_none binding fresh hlookup]
  simp [target, hwrapped]

/-- The successful fresh capture remains topological and its result variable
denotes exactly the body template under the extended binding. -/
theorem unifyB_fresh_capture_denotes (binding : Subst)
    (topological : SubstTopological binding) (fresh : String)
    (template : Atom)
    (hlookup : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup binding fresh = none)
    (hfresh : fresh ∉ (subst binding template).vars) :
    ∃ result,
      unifyB binding (.var fresh) template = some result ∧
      Nonempty (SubstTopological result) ∧
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup result fresh = some (subst binding template) ∧
      subst result (.var fresh) = subst result template := by
  let result := Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.compose
    [(fresh, subst binding template)] binding
  have hresult : unifyB binding (.var fresh) template = some result :=
    unifyB_fresh_capture binding fresh template hlookup hfresh
  have hresultTopological : SubstTopological result :=
    unifyB_topological binding (.var fresh) template result topological hresult
  have hresultLookup : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup result fresh =
      some (subst binding template) := by
    simp [result, lookup_compose, hlookup, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup]
  have hlookupDenotes :
      subst result (.var fresh) = subst result (subst binding template) :=
    hresultTopological.subst_var_of_lookup result fresh
      (subst binding template) hresultLookup
  have habsorbs : subst result (subst binding template) =
      subst result template :=
    unifyB_absorbs_base binding (.var fresh) template result topological
      hresult template
  exact ⟨result, hresult, ⟨hresultTopological⟩, hresultLookup,
    hlookupDenotes.trans habsorbs⟩

/-- Positive computation witness for fresh capture. -/
theorem fresh_capture_closed_example :
    unifyB [] (.var "_q0") (.sym "answer") =
      some [("_q0", .sym "answer")] := by
  simpa [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.compose] using
    (unifyB_fresh_capture [] "_q0" (.sym "answer")
      (by simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup]) (by simp [Atom.vars]))

/-- Negative witness showing why capture freshness cannot be omitted. -/
theorem recursive_capture_rejected :
    unifyB [] (.var "_q0") (.expr [.sym "f", .var "_q0"]) = none := by
  have hunify : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyTopWith prologGroundIdentical (.var "_q0")
      (.expr [.sym "f", .var "_q0"]) = none := by
    simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyTopWith, Atom.size,
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.unifyRoundsWith,
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeAllWith, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Unify.decomposeEqWith,
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.occurs]
  simp [unifyB, unifyTopExact, hunify]

/-! ## Scoped first-answer control for `onceg` -/

/-- Executable `onceg` opens one private barrier and schedules result capture
after the body and its committing cut. -/
theorem onceg_enters_scoped_branch (program : Prog)
    (grounding : GroundingTable) (c : Conf) (template : Atom)
    (body rest : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal) (result : Atom) (binding : Subst)
    (current : c.cur = some
      (Mettapedia.Languages.MeTTa.PLeaTTa.Goal.onceg template body result :: rest, binding)) :
    Step program grounding c
      { c with
        cur := some
          (body ++ [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.cutAt (barrierDepth c + 1),
            Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq result template] ++ rest, binding)
        alts := Alt.barrier :: c.alts
        barriers := pushBarrierCache c.barriers } := by
  have hpull :
      pull { c with
        cur := none
        alts := Alt.br
          (body ++ [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.cutAt (barrierDepth c + 1),
            Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq result template] ++ rest) binding ::
          Alt.barrier :: c.alts
        barriers := pushBarrierCache c.barriers } =
      { c with
        cur := some
          (body ++ [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.cutAt (barrierDepth c + 1),
            Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq result template] ++ rest, binding)
        alts := Alt.barrier :: c.alts
        barriers := pushBarrierCache c.barriers } := by
    cases c.barriers <;> rfl
  rw [← hpull]
  exact Step.onceg c template body result rest binding current

/-- A cut tagged one level above an outer stack leaves that outer stack
untouched when it is already below the tag. -/
theorem cutTo_below_own_barrier {Binding : Type}
    (outer : List (Alt Binding)) :
    cutTo (barrierCount outer + 1) outer = outer := by
  cases outer with
  | nil => rfl
  | cons head tail =>
      unfold cutTo
      rw [ite_eq_right (by omega)]

/-- The private `onceg` cut deletes every inner alternative and its own
barrier, independently of how many nested barriers occur in the inner stack. -/
theorem cutTo_own_barrier {Binding : Type}
    (inner outer : List (Alt Binding)) :
    cutTo (barrierCount outer + 1)
      (inner ++ Alt.barrier :: outer) = outer := by
  induction inner with
  | nil =>
      simp only [List.nil_append]
      unfold cutTo
      rw [ite_eq_left (by simp)]
      exact cutTo_below_own_barrier outer
  | cons head tail ih =>
      rw [List.cons_append]
      unfold cutTo
      have hcount : barrierCount outer + 1 ≤
          barrierCount (head :: (tail ++ Alt.barrier :: outer)) := by
        cases head <;> simp
        all_goals omega
      rw [ite_eq_left hcount]
      exact ih

/-- At the first successful body answer, the private cut commits to that
answer by removing all alternatives above its own barrier while preserving
the caller's alternatives and a coherent barrier cache. -/
theorem once_cut_commits_inner_alternatives (program : Prog)
    (grounding : GroundingTable) (d : Conf) (inner outer : List Alt)
    (rest : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal) (binding : Subst)
    (altsShape : d.alts = inner ++ Alt.barrier :: outer)
    (current : d.cur = some
      (Mettapedia.Languages.MeTTa.PLeaTTa.Goal.cutAt (barrierCount outer + 1) :: rest, binding))
    (coherent : BarrierCacheCoherent d) :
    ∃ nextCache : Option Nat,
      Step program grounding d
        { d with
          cur := some (rest, binding)
          alts := outer
          barriers := nextCache } ∧
      match nextCache with
      | none => True
      | some depth => depth = barrierCount outer := by
  have rawCoherent : match d.barriers with
      | none => True
      | some depth => depth = barrierCount d.alts := coherent
  have trackedFst :
      (cutToTracked (barrierCount outer + 1) d.barriers d.alts).1 = outer := by
    rw [cutToTracked_fst_of_coherent _ _ _ rawCoherent, altsShape]
    exact cutTo_own_barrier inner outer
  let nextCache :=
    (cutToTracked (barrierCount outer + 1) d.barriers d.alts).2
  have nextCoherent : match nextCache with
      | none => True
      | some depth => depth = barrierCount outer := by
    have result := cutToTracked_coherent (barrierCount outer + 1)
      d.barriers d.alts rawCoherent
    rw [trackedFst] at result
    exact result
  refine ⟨nextCache, ?_, nextCoherent⟩
  have step := Step.cut_at (prog := program) (gt := grounding) d
    (barrierCount outer + 1) rest binding current
  simpa [trackedFst, nextCache] using step

/-- Once result capture is reached, the fresh output is installed in one
seal-covered equality step. If the output remains observable, trimming keeps
its complete denotation equal to the body template. -/
theorem once_capture_eq_step_observable (program : Prog)
    (grounding : GroundingTable) (c : Conf) (binding : Subst)
    (topological : SubstTopological binding) (fresh : String)
    (template : Atom) (rest : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal)
    (current : c.cur = some
      (Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.var fresh) template :: rest, binding))
    (hlookup : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup binding fresh = none)
    (hfresh : fresh ∉ (subst binding template).vars)
    (observable : isTrimRoot rest c.qterm fresh = true) :
    ∃ result,
      Step program grounding c
        { c with cur := some (rest, trimFor rest c.qterm result) } ∧
      Nonempty (SubstTopological result) ∧
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup result fresh = some (subst binding template) ∧
      subst (trimFor rest c.qterm result) (.var fresh) =
        subst result template := by
  obtain ⟨result, unifies, ⟨resultTopological⟩, resultLookup,
      captureDenotes⟩ :=
    unifyB_fresh_capture_denotes binding topological fresh template
      hlookup hfresh
  have step : Step program grounding c
      { c with cur := some (rest, trimFor rest c.qterm result) } :=
    Step.eq_ok c (.var fresh) template rest binding result current unifies
  have trimmedLookup :
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup (trimFor rest c.qterm result) fresh =
        some (subst binding template) := by
    rw [trimFor_lookup_of_root rest c.qterm result fresh observable,
      resultLookup]
  have preserved := subst_trimFor_var_eq_of_lookup_some rest c.qterm result
    resultTopological fresh (subst binding template) trimmedLookup
  exact ⟨result, step, ⟨resultTopological⟩, resultLookup,
    preserved.trans captureDenotes⟩

end Mettapedia.Languages.MeTTa.PLeaTTa.PrologCoreAdequacy
