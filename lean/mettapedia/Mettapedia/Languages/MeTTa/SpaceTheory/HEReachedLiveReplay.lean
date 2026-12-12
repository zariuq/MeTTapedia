module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedTicketBook

/-! A live-world name convention relates the actual reached cursor to
the source focus and the exact publication trace. An extension fixes the
current world, including parts not used by the active local read. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedLiveReplay

open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Policy Result WorldEnvironment)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open HEFocused (Focus focus restore restore_step focus_step focus_restore)
open HENativeOnTransform (Presentation)
open HEReachedOffers (Provider)
open HEReachedExecution (Cursor advance start executeWith reportWith reportWith_eq)
open HEReachedStepCoverage (PrimitiveReads TicketsReady)
open HEExecutablePorts (Move)
open HEWorldStepRenaming (Ports renameFocus renameFocus_extend renameFocus_fixed renameFocus_refl restore_renameFocus)
open HEWorldStepRenaming (configuration configuration_inverse renameTrace view_transport emit_transport)
open HECoherentEquationReplay (nameFence keeps_interface)
open EvaluationObservations (heView heEmit)
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (nodes nodes_chain batches completed reports)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace Demand observe)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)

variable {Context World : Type}

/-- These are laws of the host operations and its protected data, not a
promise that the machine can follow a source path. -/
structure WorldNames (env : WorldEnvironment Context World) where
  action : Equiv.Perm String → Equiv.Perm World
  identity : action (Equiv.refl String) = Equiv.refl World
  composition : ∀ q p world, action (q * p) world = action q (action p world)
  supports : World → List String
  fixed : ∀ names world, Fixes (supports world) names → action names world = world
  ports : ∀ names, Ports names (action names) env env

def visibleAt {code : Presentation Context World} {env : WorldEnvironment Context World} (names : WorldNames env)
    (visible : List String) (cursor : Cursor code) : List String :=
  visible ++ names.supports cursor.focus.world

structure Linked {code : Presentation Context World} {env : WorldEnvironment Context World} (law : WorldNames env)
    (visible : List String) (names : Equiv.Perm String)
    (source : Focus Context World) (past : Trace Result) (reached : Cursor code) : Prop where
  publicNames : Fixes visible names
  focus : renameFocus names (law.action names) source = reached.focus
  history : renameTrace names past = reached.past

theorem Linked.initial {env : WorldEnvironment Context World} (law : WorldNames env)
    (code : Presentation Context World) (visible : List String) (state : Focus Context World) :
    Linked law visible (Equiv.refl String) state [] (start code state) := by
  constructor
  · exact fun _ _ => rfl
  · rw [law.identity, renameFocus_refl]; rfl
  · rfl

private theorem traced_comp (prior adjust : Equiv.Perm String) (past : Trace Result) :
    renameTrace adjust (renameTrace prior past) = renameTrace (adjust * prior) past := by
  induction past with
  | nil => rfl
  | cons first rest ih =>
    simp only [renameTrace, List.map_cons, List.map_map, Function.comp_def, Result.rename_comp] at ih ⊢

private theorem adjust_focus {env : WorldEnvironment Context World} (law : WorldNames env)
    (prior adjust : Equiv.Perm String) (state : Focus Context World)
    (kept : law.action adjust (law.action prior state.world) = law.action prior state.world) :
    renameFocus (adjust * prior) (law.action (adjust * prior)) state =
      renameFocus adjust (Equiv.refl World) (renameFocus prior (law.action prior) state) := by
  rw [renameFocus_extend]
  simp only [renameFocus, law.composition, kept]

/-- Advance under one name convention for the source and every
previous publication. The next naming adjustment must keep both the
live world and the actual suspended control whenever it changes names. -/
theorem advance_link (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (law : WorldNames source.environment) (visible : List String) (before : Cursor code)
    (reads : PrimitiveReads source) (tickets : TicketsReady before)
    {first second : Focus Context World} {past : Trace Result} {prior : Equiv.Perm String}
    (linked : Linked law visible prior first past before) (moved : Move source.environment p first second) :
    ∃ adjust command step,
      advance code source p (visibleAt law visible before) (fun _ => true) command before = some step ∧
      Linked law visible (adjust * prior) second
        (past ++ [heEmit (heView (restore first)) (heView (restore second))]) step.after := by
  let worldMap := law.action prior
  let next := renameFocus prior worldMap second
  have renamed := HEWorldStepRenaming.step prior worldMap (law.ports prior) p (restore_step moved)
  have reachedMove : Move source.environment p before.focus next := by
    rw [← restore_renameFocus, ← restore_renameFocus, linked.focus] at renamed
    simpa only [next, focus_restore] using focus_step renamed
  obtain ⟨adjust, kept, stable, command, step, ran, reached⟩ :=
    HEReachedStepCoverage.step code source p (visibleAt law visible before) before reads tickets reachedMove
  obtain ⟨keepsNames, keepsFocus, keepsTrace⟩ := keeps_interface before.focus before.past (visibleAt law visible before) kept
  have currentWorld : law.action adjust before.focus.world = before.focus.world :=
    law.fixed adjust before.focus.world (fun name contained => keepsNames name (List.mem_append_right _ contained))
  have priorWorld : law.action prior first.world = before.focus.world := congrArg Focus.world linked.focus
  have nextWorld : law.action adjust next.world = next.world := by
    rcases stable with neutral | unchanged
    · rw [neutral, law.identity]
      rfl
    · rw [unchanged]
      exact currentWorld
  have protectedWorld : law.action adjust (law.action prior first.world) = law.action prior first.world := by
    rw [priorWorld]
    exact currentWorld
  have current : renameFocus (adjust * prior) (law.action (adjust * prior)) first = before.focus := by
    rw [adjust_focus law prior adjust first protectedWorld, linked.focus]
    exact renameFocus_fixed keepsFocus
  have nextFocus : renameFocus (adjust * prior) (law.action (adjust * prior)) second = step.after.focus :=
    (adjust_focus law prior adjust second nextWorld).trans reached.symm
  have exactPast : renameTrace (adjust * prior) past = before.past := by
    rw [← traced_comp prior adjust, linked.history, keepsTrace]
  have exactBatch : heEmit (heView (restore before.focus)) (heView (restore step.after.focus)) =
      (heEmit (heView (restore first)) (heView (restore second))).map (Result.rename (adjust * prior)) := by
    rw [← current, ← nextFocus]
    simp only [restore_renameFocus, view_transport, emit_transport]
  refine ⟨adjust, command, step, ran, ?_⟩
  refine ⟨?_, nextFocus, ?_⟩
  · intro name publicName
    change adjust (prior name) = name
    rw [linked.publicNames name publicName]
    exact keepsNames name (List.mem_append_left _ publicName)
  · rw [step.recorded, exactBatch, ← exactPast]
    simp only [renameTrace, List.map_append, List.map_cons, List.map_nil]

/-- Realize any finite source prefix starting at a linked reached
cursor. Each actual command proves the ticket invariant for its
successor, and the final convention relates the entire exact trace. -/
theorem replay_prefix (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (law : WorldNames source.environment) (visible : List String) (reads : PrimitiveReads source)
    {first last : WorldConfiguration Context World}
    (path : ExecutionPath (HEControlOnTransform.source source.environment p) first last)
    {before : Cursor code} {prior : Equiv.Perm String} {past : Trace Result}
    (linked : Linked law visible prior (focus first) past before) (tickets : TicketsReady before) :
    ∃ commands after names,
      executeWith code source p (visibleAt law visible) (fun _ => true) commands before = some after ∧
      commands.length = path.length ∧ TicketsReady after ∧
      Linked law visible names (focus last) (past ++ batches heEmit ((nodes path).map heView)) after := by
  induction path generalizing before prior past with
  | refl state =>
    refine ⟨[], before, prior, rfl, rfl, tickets, ?_⟩
    change Linked law visible prior (focus state) (past ++ []) before
    simpa only [List.append_nil] using linked
  | @cons first second final moved suffix ih =>
    have sourceMove := (HEControlOnTransform.source_step_iff source.environment p first second).mp moved.down
    obtain ⟨adjust, command, step, ran, next⟩ :=
      advance_link code source p law visible before reads tickets linked (focus_step sourceMove)
    obtain ⟨commands, after, names, executed, length, ready, entire⟩ :=
      ih next (HEReachedTicketBook.advance_ready step tickets)
    refine ⟨command :: commands, after, names, Option.bind_eq_some_iff.mpr ⟨step, ran, executed⟩,
      congrArg (· + 1) length, ready, ?_⟩
    obtain ⟨_, suffixShape, _, _⟩ := nodes_chain suffix
    have joined :
        (past ++ [heEmit (heView (restore (focus first))) (heView (restore (focus second)))]) ++
          batches heEmit ((nodes suffix).map heView) =
        past ++ batches heEmit ((first :: nodes suffix).map heView) := by
      rw [HEFocused.restore_focus (show WorldConfiguration Context World from first),
        HEFocused.restore_focus (show WorldConfiguration Context World from second), List.append_assoc, suffixShape]
      rfl
    exact ⟨entire.publicNames, entire.focus, (congrArg (renameTrace names) joined.symm).trans entire.history⟩

/-- Pin the entry as well as the explicitly public names for the
two-sided theorem. Unrenaming an executed path must start it in the same
initial world, even if some of that world's data is later dropped. -/
def entryNames {env : WorldEnvironment Context World} (law : WorldNames env) (visible : List String)
    (initial : Focus Context World) : List String :=
  nameFence initial [] visible ++ law.supports initial.world

private theorem entry_fixed {env : WorldEnvironment Context World} (law : WorldNames env)
    (visible : List String) (initial : Focus Context World) {names : Equiv.Perm String}
    (fixed : Fixes (entryNames law visible initial) names) :
    renameFocus names (law.action names) initial = initial := by
  obtain ⟨_, kept, _⟩ := keeps_interface initial [] visible (p := names)
    (fun name used => fixed name (List.mem_append_left _ used))
  have keptWorld := law.fixed names initial.world (fun name used => fixed name (List.mem_append_right _ used))
  calc
    _ = renameFocus names (Equiv.refl World) initial := by simp only [renameFocus, keptWorld, Equiv.refl_apply]
    _ = _ := renameFocus_fixed kept

private theorem world_inverse {env : WorldEnvironment Context World} (law : WorldNames env) (names : Equiv.Perm String) :
    law.action names.symm = (law.action names).symm := by
  apply Equiv.ext
  intro world
  apply (law.action names).injective
  have cancels : names * names.symm = Equiv.refl String :=
    Equiv.ext fun name => names.apply_symm_apply name
  rw [← law.composition, cancels, law.identity, Equiv.apply_symm_apply]
  rfl

private theorem renamed_path {env : WorldEnvironment Context World} (law : WorldNames env) (p : Policy)
    (names : Equiv.Perm String) {first last : WorldConfiguration Context World}
    (path : ExecutionPath (HEControlOnTransform.source env p) first last) :
    ∃ mapped : ExecutionPath (HEControlOnTransform.source env p)
        (configuration names (law.action names) first) (configuration names (law.action names) last),
      mapped.length = path.length ∧
      nodes mapped = (nodes path).map (configuration names (law.action names)) := by
  induction path with
  | refl => exact ⟨.refl _, rfl, rfl⟩
  | @cons first second final moved rest ih =>
    obtain ⟨mapped, length, shape⟩ := ih
    have edge := (HEControlOnTransform.source_step_iff env p first second).mp moved.down
    have renamed := HEWorldStepRenaming.step names (law.action names) (law.ports names) p edge
    have authored := (HEControlOnTransform.source_step_iff env p _ _).mpr renamed
    exact ⟨.cons ⟨authored⟩ mapped, congrArg (· + 1) length, congrArg
      (configuration names (law.action names) first :: ·) shape⟩

private theorem retarget_path {env : WorldEnvironment Context World} {p : Policy}
    {first last initial final : WorldConfiguration Context World}
    (path : ExecutionPath (HEControlOnTransform.source env p) first last)
    (head : first = initial) (tail : last = final) :
    ∃ mapped : ExecutionPath (HEControlOnTransform.source env p) initial final,
      mapped.length = path.length ∧ nodes mapped = nodes path := by
  cases head
  cases tail
  exact ⟨path, rfl, rfl⟩

/-- With one convention fixed on the pinned entry, an accepted script
has an exact source prefix in the original naming convention. -/
theorem reflect_linked (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (law : WorldNames source.environment) (visible : List String) (initial final : Focus Context World)
    (commands : List HEReachedExecution.Command) {trace : Trace Result} {names : Equiv.Perm String} {after : Cursor code}
    (ran : executeWith code source p (visibleAt law (entryNames law visible initial)) (fun _ => true)
      commands (start code initial) = some after)
    (linked : Linked law (entryNames law visible initial) names final trace after) :
    ∃ path : ExecutionPath (HEControlOnTransform.source source.environment p) (restore initial) (restore final),
      path.length = commands.length ∧ batches heEmit ((nodes path).map heView) = trace := by
  obtain ⟨actual, history, length⟩ := HEReachedExecution.executeWith_reflect code source p
    (visibleAt law (entryNames law visible initial)) (fun _ => true) commands ran
  obtain ⟨uno, exactLength, shape⟩ := renamed_path law p names.symm actual
  have freeze := entry_fixed law visible initial linked.publicNames
  have restoreEntry : configuration names (law.action names) (restore initial) = restore initial := by
    rw [← restore_renameFocus, freeze]
  have restoreFinal : configuration names (law.action names) (restore final) = restore after.focus := by
    rw [← restore_renameFocus, linked.focus]
  have inv (state : Focus Context World) :
      configuration names.symm (law.action names.symm) (configuration names (law.action names) (restore state)) =
        restore state := by
    rw [world_inverse law names, configuration_inverse]
  obtain ⟨path, len, agree⟩ := retarget_path uno
    ((congrArg (configuration names.symm (law.action names.symm)) restoreEntry.symm).trans (inv initial))
    ((congrArg (configuration names.symm (law.action names.symm)) restoreFinal.symm).trans (inv final))
  refine ⟨path, len.trans (exactLength.trans length), ?_⟩
  have views (states : List (WorldConfiguration Context World)) :
      ((states.map (configuration names.symm (law.action names.symm))).map heView) =
        (states.map heView).map (HEWorldStepRenaming.renameView names.symm) := by
    simp only [List.map_map, Function.comp_def, view_transport]
  rw [agree, shape]
  have traced : batches heEmit ((nodes actual).map heView) = after.past := by
    simpa only [start, List.nil_append] using history.symm
  calc
    _ = batches heEmit (((nodes actual).map heView).map (HEWorldStepRenaming.renameView names.symm)) :=
      congrArg (batches heEmit) (views (nodes actual))
    _ = renameTrace names.symm (batches heEmit ((nodes actual).map heView)) :=
      HEWorldStepRenaming.batches_transport names.symm _
    _ = trace := by rw [traced, ← linked.history, HEWorldStepRenaming.renameTrace_inverse]

/-- Exact traces and step counts agree in both directions for every
finite prefix of a public entry. This includes unfinished executions. -/
theorem prefix_iff (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (law : WorldNames source.environment) (visible : List String) (reads : PrimitiveReads source)
    (initial final : Focus Context World) (fresh : HEEquationTickets.retained initial = [])
    (ticks : Nat) (trace : Trace Result) :
    (∃ path : ExecutionPath (HEControlOnTransform.source source.environment p) (restore initial) (restore final),
      path.length = ticks ∧ batches heEmit ((nodes path).map heView) = trace) ↔
    ∃ commands after names,
      executeWith code source p (visibleAt law (entryNames law visible initial)) (fun _ => true)
        commands (start code initial) = some after ∧
      commands.length = ticks ∧ Linked law (entryNames law visible initial) names final trace after := by
  constructor
  · rintro ⟨path, length, rfl⟩
    have begins : Linked law (entryNames law visible initial) (Equiv.refl String) (focus (restore initial)) [] (start code initial) := by
      rw [focus_restore]
      exact Linked.initial law code (entryNames law visible initial) initial
    obtain ⟨cmds, after, names, computed, size, _, linked⟩ := replay_prefix code source p law
      (entryNames law visible initial) reads path begins (HEReachedTicketBook.start_ready initial fresh)
    exact ⟨cmds, after, names, computed, size.trans length, by simpa only [focus_restore, List.nil_append] using linked⟩
  · rintro ⟨cmds, after, names, executed, length, linked⟩
    obtain ⟨path, size, same⟩ := reflect_linked code source p law visible initial final cmds executed linked
    exact ⟨path, size.trans length, same⟩

private theorem Linked.finished_iff {code : Presentation Context World} {env : WorldEnvironment Context World}
    {law : WorldNames env} {visible : List String} {names : Equiv.Perm String} {final : Focus Context World}
    {past : Trace Result} {after : Cursor code} (linked : Linked law visible names final past after) :
    (heView (restore after.focus)).finished = (heView (restore final)).finished := by
  rw [← linked.focus, restore_renameFocus, view_transport]
  rfl

theorem completed_iff (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (law : WorldNames source.environment) (visible : List String) (reads : PrimitiveReads source)
    (initial : Focus Context World) (fresh : HEEquationTickets.retained initial = []) (trace : Trace Result) :
    completed (sys := HEControlOnTransform.source source.environment p) heView (·.finished = true) heEmit (restore initial) trace ↔
    ∃ final commands after names,
      executeWith code source p (visibleAt law (entryNames law visible initial)) (fun _ => true)
        commands (start code initial) = some after ∧
      Linked law (entryNames law visible initial) names final trace after ∧
      (heView (restore after.focus)).finished = true := by
  constructor
  · rintro ⟨final, path, ended, same⟩
    let stop := focus final
    have focused : restore stop = final := HEFocused.restore_focus (show WorldConfiguration Context World from final)
    obtain ⟨path', length, shape⟩ := retarget_path path rfl focused.symm
    have reaches : ∃ r : ExecutionPath (HEControlOnTransform.source source.environment p) (restore initial) (restore stop),
        r.length = path.length ∧ batches heEmit ((nodes r).map heView) = trace :=
      ⟨path', length,
        (congrArg (fun terms : List (WorldConfiguration Context World) => batches heEmit (terms.map heView)) shape).trans same⟩
    obtain ⟨cmds, after, names, ran, _, linked⟩ :=
      (prefix_iff code source p law visible reads initial stop fresh path.length trace).mp reaches
    have endStop := (congrArg (fun state : WorldConfiguration Context World => (heView state).finished) focused).trans ended
    exact ⟨stop, cmds, after, names, ran, linked, linked.finished_iff.trans endStop⟩
  · rintro ⟨final, cmds, after, names, executed, linked, ended⟩
    obtain ⟨path, _, same⟩ := reflect_linked code source p law visible initial final cmds executed linked
    exact ⟨restore final, path, linked.finished_iff.symm.trans ended, same⟩

/-- The same linked trace suffices for every demand, including timed
and occurrence-sensitive demands. Refusal or a nonterminal script is
never supplied as a report. -/
theorem reports_iff (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (law : WorldNames source.environment) (visible : List String) (reads : PrimitiveReads source)
    (initial : Focus Context World) (fresh : HEEquationTickets.retained initial = []) (demand : Demand)
    (answer : Mettapedia.GSLT.Contracts.OccurrenceObservers.Result Result demand) :
    reports (completed (sys := HEControlOnTransform.source source.environment p)
      heView (·.finished = true) heEmit (restore initial)) demand answer ↔
    ∃ trace final commands after names, observe demand trace = answer ∧
      executeWith code source p (visibleAt law (entryNames law visible initial)) (fun _ => true)
        commands (start code initial) = some after ∧
      Linked law (entryNames law visible initial) names final trace after ∧
      reportWith code source p (visibleAt law (entryNames law visible initial)) (fun _ => true)
        commands initial demand = some (observe demand (renameTrace names trace)) := by
  constructor
  · rintro ⟨trace, finished, same⟩
    obtain ⟨final, cmds, after, names, ran, linked, done⟩ :=
      (completed_iff code source p law visible reads initial fresh trace).mp finished
    refine ⟨trace, final, cmds, after, names, same, ran, linked, ?_⟩
    simp only [reportWith_eq, ran, Option.bind_some, done, if_true, linked.history]
  · rintro ⟨trace, final, cmds, after, names, same, ran, linked, report⟩
    have ended : (heView (restore after.focus)).finished = true := by
      simp only [reportWith_eq, ran, Option.bind_some] at report
      split at report
      · assumption
      · cases report
    exact ⟨trace, (completed_iff code source p law visible reads initial fresh trace).mpr
      ⟨final, cmds, after, names, ran, linked, ended⟩, same⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedLiveReplay
