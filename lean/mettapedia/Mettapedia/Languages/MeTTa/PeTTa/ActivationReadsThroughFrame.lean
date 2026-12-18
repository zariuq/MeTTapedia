module

public import Mettapedia.Languages.MeTTa.PeTTa.LibTransformRenaming
public import Mettapedia.Languages.MeTTa.MetavariableFrame
public import Mettapedia.Languages.MeTTa.PeTTa.Unifying
public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaWorldSemantics
public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaActivation

/-!
# Activation reads the retained body through the firing's frame

When a call selects an equation, the search machine can *freshen* its body, copying it with new
variables for this firing (`Unifying.selections` evaluates `Unifying.rename use body`), or
*activate* it: keep the stored body and give the firing a frame of slots, its own variables,
through which every observer reads the body. Firing `n`'s slot for the variable `x` is `tag n x`
(`LibTransformRenaming`); under a solution `ρ` the frame reads `x` as what `ρ` holds at that
slot, or as the slot itself while it is unbound (`frame`, `readThrough`).

With `(= (mk) (Pair $x $x))`, firing `1` reads its body as `(Pair $x₁ $x₁)` while its slot is
unbound, and as `(Pair 1 1)` once `ρ` solves the slot as `1`. Both are what its renamed copy
reads under `ρ`. Solving firing `0`'s slot does not change what firing `1` reads.

## The laws

* **Reading equals renaming** (`readThrough_eq_rename`). At every solution, the body read
  through firing `n`'s frame is its renamed-apart copy read under that solution. Because the
  law holds at every solution, it holds at every moment of a run, after any effect. Two firings
  never share a local (`locals_disjoint`); solving one firing's slots leaves every other
  firing's reading as it was (`readThrough_withLocal_other`); the head read through the frame
  has the unifiers of the renamed head (`head_unifiers_agree`). A slot array of the firing
  (`MetavariableFrame`) that holds the solution's values reads as the frame
  (`readSlots_eq_readThrough`). Every alternative the search machine selects reads, under every
  later binding, as the retained body through the frame of its use
  (`selected_reads_through_frame`).
* **Program preservation** (`transition_keeps_live_equations`, `path_keeps_live_equations`). A
  transition of the live machine that writes no `=` row of `&self` keeps the live equations,
  hence every call/data decision (`liveCallable`). A translation captured at an entry boundary
  therefore validates, and is kept, until a transition writes an `=` row
  (`path_keeps_translation`).
* **Composition** (`activated_body_eq_freshened_live`). Running firing `n`'s retained body, each
  stretch revalidated at its own entry boundary and every value read through the frame, is the
  live run of its freshened copy: the same search, answer by answer, world by world and
  resumption by resumption. The executor is arbitrary, so this holds for every relation: it may
  add or remove rows, `=` rows included, print, read metatypes, or dispatch on computed heads.
  The same holds after any effectful prefix (`bind_activated_eq_freshened`) and for every
  candidate of the world-threaded evaluator (`eval_activated_eq_freshened`).

Two premises are part of these statements. Every observer reads the body only through the
firing's frame: an executor receives each value of the plan only as its reading, a function of
the solution current when it is observed (`readings`). Each entry boundary revalidates its plan
against the current program: the retained translation is entered by `enterRevalidated`.

## Entry boundaries

An entry boundary is a point where an executable stretch is reached and is about to run, in the
world it is reached in: `PeTTaLiveCallability.enterLive`, with `enterRevalidated` its cached
form (`DecisionStaging.enterLive` for every compiler observation;
`PeTTaResumptionSemantics.Boundary.entry` and `.afterEdit`). The start of a request is one: the
live machine translates each request against the program its state holds
(`LiveEquations.liveRequests`, P-APP-1). Under P-DEF-4, every occurrence that an effect may
precede is one too: it is entered after that effect, in the world the effect left
(`bind_activated_eq_freshened`). A called body is entered at its call. Resuming an entered
choice is not an entry: it keeps the candidates selected at entry
(`PeTTaLiveCallability.candidatesAtEntry_bind`), and values carried across are never translated
again.

## Neither premise can be dropped

* Read as written, not through the frame, two firings of `mk` share `$x`. Once the first
  firing's result is unified with `(Pair 1 1)`, the second answers `(Pair 1 1)`, where the
  freshened run answers `(Pair $x₁ $x₁)` (`Controls.raw_activation_shares_firings`,
  `Controls.raw_reading_is_shared`).
* Without revalidation, the translation of `(late-fn 1)` made before
  `(add-atom &self (= (late-fn 1) 99))` answers `(late-fn 1)` where the live run answers `99`
  (`Controls.stale_translation_answers_data`; on the live machine,
  `Controls.late_definition_on_the_live_machine`).

Positive examples: `Controls.solved_firing_reads_its_value`,
`Controls.other_firing_keeps_its_slot`, `Controls.selection_of_mk`,
`Controls.data_row_keeps_translation`, `Controls.stored_results_are_the_freshened_copies`.

## Not modelled

The composition is a theorem of the world-threaded semantics. Stating it on the concrete
machines needs two things they lack. One is a control that holds a retained body with its frame,
with a simulation of `Unifying.step`; `selected_reads_through_frame` is the step-level fact such
a simulation would use. The other is per-occurrence translation: `LiveEquations` and `Unifying`
translate once per request (P-APP-1). A reading that escapes its activation keeps reading
through the frame; the frame store's escape law (`MetavariableFrameStoreEscape`) is what keeps
such a frame observable.

CeTTa's PeTTa search machine (`src/petta_search_machine.c`) activates equation bodies where its
activation admission allows and declines effectful relations with
`PETTA_ACTIVATION_PLAN_DECLINED_RELATION_EFFECT`; relating its activation frames and plan cache
to `frame` and `enterRevalidated` remains a realization obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Var Subst subst vars comp subst_subst)
open LibTransformStep (tag rename withLocal tagging)

/-! ## Reading through a frame -/

/-- The slots of a firing as a substitution: the body's variable `x` is the slot `slot x`. -/
def slots (slot : Var → Var) : Subst := fun x => some (.var (slot x))

/-- The frame with slots `slot` under the solution `ρ`: the body's variable `x` reads as
what `ρ` holds at the slot `slot x`, or as that slot while it is unbound. -/
def frameOf (ρ : Subst) (slot : Var → Var) : Subst :=
  fun x => some (subst ρ (.var (slot x)))

/-- Reading through the frame is the slots composed with the solution. -/
theorem frameOf_eq_comp (ρ : Subst) (slot : Var → Var) :
    frameOf ρ slot = comp (slots slot) ρ := rfl

/-- **A body read through a frame is its copy over the slots, read under the solution.** -/
theorem subst_frameOf (ρ : Subst) (slot : Var → Var) (body : Atom) :
    subst (frameOf ρ slot) body = subst ρ (subst (slots slot) body) := by
  rw [frameOf_eq_comp, subst_subst]

/-- The frame of firing `n` under the solution `ρ`: its slots are the variables tagged `n`. -/
def frame (ρ : Subst) (n : Nat) : Subst := frameOf ρ (tag n)

/-- The retained body as an observer sees it through firing `n`'s frame. -/
def readThrough (ρ : Subst) (n : Nat) (body : Atom) : Atom := subst (frame ρ n) body

/-- **Reading equals renaming.** For every solution, the body read through firing `n`'s frame
is its renamed-apart copy read under that solution. -/
theorem readThrough_eq_rename (ρ : Subst) (n : Nat) (body : Atom) :
    readThrough ρ n body = subst ρ (rename n body) := by
  rw [readThrough, frame, subst_frameOf]
  exact congrArg (subst ρ) (LibTransformStep.subst_tagging n body)

/-- Once firing `n`'s head has been solved by `σ`, its frame reads `σ`, an unsolved slot
reading as itself. -/
theorem frame_withLocal_self (ρ σ : Subst) (n : Nat) (x : Var) :
    frame (withLocal ρ n σ) n x = some ((σ x).getD (.var (tag n x))) := by
  simp [frame, frameOf, subst, LibTransformStep.withLocal_tag]

/-- **Solving one firing's slots leaves every other firing's frame as it was.** -/
theorem frame_withLocal_other (ρ σ : Subst) {n m : Nat} (other : m ≠ n) :
    frame (withLocal ρ n σ) m = frame ρ m := by
  funext x
  simp [frame, frameOf, subst, withLocal, LibTransformStep.untag_tag, other]

theorem readThrough_withLocal_other (ρ σ : Subst) {n m : Nat} (other : m ≠ n) (body : Atom) :
    readThrough (withLocal ρ n σ) m body = readThrough ρ m body := by
  rw [readThrough, readThrough, frame_withLocal_other ρ σ other]

/-- **Two firings never share a local.** -/
theorem locals_disjoint {n m : Nat} (different : n ≠ m) (first second : Atom) {v : Var}
    (left : v ∈ vars (rename n first)) : v ∉ vars (rename m second) := by
  intro right
  rw [LibTransformStep.vars_rename] at left right
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp left
  obtain ⟨y, _, same⟩ := List.mem_map.mp right
  exact different (LibTransformStep.tag_injective same).1.symm

/-- Every observer of the readings answers as it answers on the renamed copies: the family of
every firing's reading is the family of renamed copies read under the same solution. -/
theorem observers_agree {β : Type} (observe : (Nat → Atom → Atom) → β) (ρ : Subst) :
    observe (readThrough ρ) = observe fun n body => subst ρ (rename n body) := by
  congr 1
  funext n body
  exact readThrough_eq_rename ρ n body

/-- A head read through the frame and the renamed head have the same unifiers with the call's
arguments. -/
theorem head_unifiers_agree (ρ : Subst) (n : Nat) (patterns arguments : List Atom) :
    patterns.map (readThrough ρ n) = arguments.map (subst ρ) ↔
      (patterns.map (rename n)).map (subst ρ) = arguments.map (subst ρ) := by
  rw [List.map_map]
  have same : readThrough ρ n = subst ρ ∘ rename n := by
    funext body
    exact readThrough_eq_rename ρ n body
  rw [same]

/-- Reading the body through a slot array of firing `n` (`MetavariableFrame`): the variable `x`
reads as the value its slot holds, or as the slot `tag n x` while that slot is empty. -/
def readSlots {φ : MetavariableFrame.Frame} (env : MetavariableFrame.FrameEnv φ) (n : Nat)
    (body : Atom) : Atom :=
  subst (fun x => some ((MetavariableFrame.denote env x).getD (.var (tag n x)))) body

/-- **A slot array is the frame.** When each slot of firing `n`'s array holds what the solution
holds at that slot, reading a body whose variables are in the array's inventory through the
array is reading it through the frame. -/
theorem readSlots_eq_readThrough {φ : MetavariableFrame.Frame} (unique : φ.Nodup)
    (env : MetavariableFrame.FrameEnv φ) (ρ : Subst) (n : Nat)
    (holds : ∀ slot, env slot = ρ (tag n (MetavariableFrame.nameOf slot)))
    (body : Atom) (inventory : ∀ x ∈ vars body, x ∈ φ) :
    readSlots env n body = readThrough ρ n body := by
  apply SubstitutionAlgebra.subst_congr_on_vars
  intro x occurs
  obtain ⟨slot, named⟩ := List.mem_iff_get.mp (inventory x occurs)
  have stored : MetavariableFrame.denote env x = ρ (tag n x) := by
    rw [← named]
    exact (MetavariableFrame.denote_nameOf unique env slot).trans (holds slot)
  simp only [frame, frameOf, subst, stored]

/-! ## The search machine's freshened alternatives -/

/-- The search machine renames a body with the slots `Unifying.freshName use`. -/
theorem subst_slots_freshName (use : Nat) : ∀ body : Atom,
    subst (slots (Unifying.freshName use)) body = Unifying.rename use body
  | .var _ => rfl
  | .symbol _ => rfl
  | .grounded _ => rfl
  | .expression items => by
      simp only [subst, Unifying.rename]
      rw [list items]
where
  list : ∀ items : List Atom,
      subst.substList (slots (Unifying.freshName use)) items = Unifying.rename.renameList use items
    | [] => rfl
    | first :: rest => by
        simp only [subst.substList, Unifying.rename.renameList, subst_slots_freshName use first,
          list rest]

/-- **What a freshened alternative of the search machine reads.** Under any bindings the
machine reaches, resolving the renamed body is reading the retained body through the frame
of that use. -/
theorem resolve_rename_eq_frame (bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst)
    (use : Nat) (body : Atom) :
    Unifying.resolve bindings (Unifying.rename use body) =
      subst (frameOf bindings.lookup (Unifying.freshName use)) body := by
  rw [subst_frameOf, subst_slots_freshName]
  exact Mettapedia.Languages.ProcessCalculi.MORK.applySubst_eq_subst bindings _

/-- Every alternative a call's selection creates evaluates the body of one of the candidate
equations, renamed for its own use, which is the call's first use or a later one. -/
theorem selections_renamed {bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst}
    {values : List Atom} :
    ∀ {use : Nat} {chosen : List SpaceSemantics.Equation} {alternatives : List Unifying.Control},
      Unifying.selections bindings values use chosen = some alternatives →
      ∀ control ∈ alternatives, ∃ equation ∈ chosen, ∃ firing bound, use ≤ firing ∧
        control = .evaluate bound (Unifying.rename firing equation.body)
  | _, [], _, selected, control, member => by
      simp only [Unifying.selections, Option.some.injEq] at selected
      subst selected
      cases member
  | use, equation :: rest, alternatives, selected, control, member => by
      simp only [Unifying.selections, bind, Option.bind] at selected
      cases later : Unifying.selections bindings values (use + 1) rest with
      | none => simp [later] at selected
      | some others =>
          have fromLater (inOthers : control ∈ others) :
              ∃ equation' ∈ equation :: rest, ∃ firing bound, use ≤ firing ∧
                control = .evaluate bound (Unifying.rename firing equation'.body) := by
            obtain ⟨found, foundMember, firing, bound, after, same⟩ :=
              selections_renamed later control inOthers
            exact ⟨found, List.mem_cons_of_mem _ foundMember, firing, bound, by omega, same⟩
          simp only [later] at selected
          split at selected
          · rename_i bound _
            simp only [Option.some.injEq] at selected
            subst selected
            rcases List.mem_cons.mp member with rfl | inOthers
            · exact ⟨equation, List.mem_cons_self .., use, bound, le_rfl, rfl⟩
            · exact fromLater inOthers
          · simp only [Option.some.injEq] at selected
            subst selected
            exact fromLater member
          · cases selected

/-- **Every alternative the search machine selects reads as a retained body through its
firing's frame**, under the bindings it is selected with and under any bindings reached
later. -/
theorem selected_reads_through_frame {bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst}
    {values : List Atom} {use : Nat} {chosen : List SpaceSemantics.Equation}
    {alternatives : List Unifying.Control}
    (selected : Unifying.selections bindings values use chosen = some alternatives)
    {control : Unifying.Control} (member : control ∈ alternatives) :
    ∃ equation ∈ chosen, ∃ firing bound, use ≤ firing ∧
      control = .evaluate bound (Unifying.rename firing equation.body) ∧
      ∀ later : Mettapedia.Languages.ProcessCalculi.MORK.Subst,
        Unifying.resolve later (Unifying.rename firing equation.body) =
          subst (frameOf later.lookup (Unifying.freshName firing)) equation.body := by
  obtain ⟨equation, present, firing, bound, after, same⟩ :=
    selections_renamed selected control member
  exact ⟨equation, present, firing, bound, after, same,
    fun later => resolve_rename_eq_frame later firing equation.body⟩

/-! ## Writes that keep the program -/

open LiveEquations (liveEquations equationOfRow atState LiveTransition liveTheory)
open Mettapedia.Machines.CallabilityTranslation
  (Source Arguments Plan Capture capture compile compileArguments query refresh)
open Mettapedia.Machines.ReadOnlyQuery (checkReads)

/-- A configuration about to write an `=` row of `&self`: an `add-atom` of a row that reads as
an equation, or a `remove-atom` whose pattern removes a live row that reads as one. -/
def WritesEquationRow (configuration : Eval.Configuration) : Prop :=
  ∃ bindings index atom,
    (configuration.control =
        .arguments bindings (.function "add-atom") [] [.symbol "&self", atom] index ∧
      (equationOfRow atom).isSome = true) ∨
    (configuration.control =
        .arguments bindings (.function "remove-atom") [] [.symbol "&self", atom] index ∧
      ∃ row ∈ configuration.state.core,
        (equationOfRow row).isSome = true ∧ Effects.removalMatches atom row = true)

/-- Filtering out only rows that read as no equation keeps the equations. -/
theorem filterMap_filter_of_kept {rows : List Atom} {keep : Atom → Bool}
    (kept : ∀ row ∈ rows, (equationOfRow row).isSome = true → keep row = true) :
    (rows.filter keep).filterMap equationOfRow = rows.filterMap equationOfRow := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      have restKept :
          ∀ other ∈ rest, (equationOfRow other).isSome = true → keep other = true :=
        fun other member => kept other (List.mem_cons_of_mem _ member)
      cases keeping : keep row with
      | true => simp only [List.filter_cons_of_pos keeping, List.filterMap_cons, ih restKept]
      | false =>
          have notEquation : equationOfRow row = none := by
            cases read : equationOfRow row with
            | none => rfl
            | some equation =>
                have := kept row List.mem_cons_self (by simp [read])
                rw [keeping] at this
                cases this
          simp [keeping, notEquation, ih restKept]

/-- **A transition that writes no `=` row keeps the live equations**, hence the program every
later translation reads. -/
theorem transition_keeps_live_equations {registry : SpaceSemantics.Program}
    {source target : Eval.Configuration}
    (transition : LiveTransition registry source target) (keeps : ¬ WritesEquationRow source) :
    liveEquations target.state = liveEquations source.state := by
  cases transition with
  | call => rfl
  | rule transition _ =>
      cases transition
      case primitive bindings head index values answers after control ordinary native result =>
        show liveEquations after = liveEquations source.state
        rcases LiveEquations.apply_core result with same | ⟨edit, atom, rfl⟩
        · unfold liveEquations
          rw [same]
        · rcases edit with rfl | rfl
          · obtain ⟨handle, _, _, inserted⟩ := StdLib.add_atom_success result
            have notEquation : equationOfRow atom = none := by
              cases read : equationOfRow atom with
              | none => rfl
              | some equation =>
                  exact absurd ⟨bindings, index, atom, .inl ⟨control, by simp [read]⟩⟩ keeps
            rcases LiveEquations.insert_core inserted with ⟨_, grown⟩ | same
            · unfold liveEquations
              rw [grown, List.filterMap_append]
              simp [notEquation]
            · unfold liveEquations
              rw [same]
          · obtain ⟨handle, _, erased⟩ := StdLib.remove_atom_success result
            rcases LiveEquations.erase_core erased with ⟨_, shrunk⟩ | same
            · unfold liveEquations
              rw [shrunk]
              apply filterMap_filter_of_kept
              intro row member equation
              cases matched : Effects.removalMatches atom row with
              | false => rfl
              | true =>
                  exact absurd
                    ⟨bindings, index, atom, .inr ⟨control, row, member, equation, matched⟩⟩
                    keeps
            · unfold liveEquations
              rw [same]
      all_goals rfl

/-- Along a path of the live machine none of whose configurations writes an `=` row, the live
equations stay those of its start. -/
theorem path_keeps_live_equations {registry : SpaceSemantics.Program} :
    {source target : Eval.Configuration} →
    (liveTheory registry).MultiStep source target →
    (∀ current, (liveTheory registry).MultiStep source current →
      (liveTheory registry).MultiStep current target → ¬ WritesEquationRow current) →
    liveEquations target.state = liveEquations source.state
  | _, _, .refl _, _ => rfl
  | _, _, .step transition rest, keeps => by
      have here := transition_keeps_live_equations transition
        (keeps _ (.refl _) (.step transition rest))
      have later := path_keeps_live_equations rest fun current before after =>
        keeps current (.step transition before) after
      exact later.trans here

/-- The call/data decision for a written head in the program a state holds: the decision
`Eval.step` makes at an application (`PeTTaActivation.callable`), against the live equations. -/
def liveCallable (program : SpaceSemantics.Program) (state : Effects.State) (head : String) :
    Bool :=
  ContextualTransform.PeTTaActivation.callable (atState program state) head

theorem liveCallable_of_live_equations {program : SpaceSemantics.Program}
    {first second : Effects.State} (same : liveEquations second = liveEquations first) :
    liveCallable program second = liveCallable program first := by
  funext head
  simp only [liveCallable, ContextualTransform.PeTTaActivation.callable,
    LiveEquations.atState_equations, same]

/-- A translation validates against the program it was captured in. -/
theorem capture_validates (available : String → Bool) (body : Source String Atom) :
    checkReads available (capture available body).reads = true :=
  (Mettapedia.Machines.ReadOnlyQuery.checkReads_iff _ _).mpr
    (Mettapedia.Machines.ReadOnlyQuery.run_agrees available (query body))

/-- **A translation made at an entry boundary stays valid until a program-changing
transition.** Along a path that writes no `=` row, the reads of a translation captured at its
start validate at its end, and revalidation there keeps the captured plan. -/
theorem path_keeps_translation {registry program : SpaceSemantics.Program}
    {source target : Eval.Configuration}
    (path : (liveTheory registry).MultiStep source target)
    (keeps : ∀ current, (liveTheory registry).MultiStep source current →
      (liveTheory registry).MultiStep current target → ¬ WritesEquationRow current)
    (body : Source String Atom) :
    checkReads (liveCallable program target.state)
        (capture (liveCallable program source.state) body).reads = true ∧
      refresh (liveCallable program target.state)
          (capture (liveCallable program source.state) body) =
        (capture (liveCallable program source.state) body).plan := by
  rw [liveCallable_of_live_equations (path_keeps_live_equations path keeps)]
  have valid := capture_validates (liveCallable program source.state) body
  exact ⟨valid, by simp [refresh, valid]⟩

/-! ## Entering a retained body -/

section Values

variable {Name V W X : Type}

mutual
  /-- The source with every value mapped. -/
  def mapValues (f : V → W) : Source Name V → Source Name W
    | .value payload => .value (f payload)
    | .apply head arguments => .apply head (mapArgumentValues f arguments)
  def mapArgumentValues (f : V → W) : Arguments Name V → Arguments Name W
    | .nil => .nil
    | .cons first rest => .cons (mapValues f first) (mapArgumentValues f rest)
end

mutual
  /-- **Translation never looks at a value**: mapping the values commutes with it. -/
  theorem compile_mapValues (available : Name → Bool) (f : V → W) (source : Source Name V) :
      compile available (mapValues f source) = mapValues f (compile available source) := by
    cases source with
    | value payload => rfl
    | apply head arguments =>
        simp only [mapValues, compile, compileArguments_mapValues]
  theorem compileArguments_mapValues (available : Name → Bool) (f : V → W)
      (arguments : Arguments Name V) :
      compileArguments available (mapArgumentValues f arguments) =
        mapArgumentValues f (compileArguments available arguments) := by
    cases arguments with
    | nil => rfl
    | cons first rest =>
        simp only [mapArgumentValues, compileArguments, compile_mapValues,
          compileArguments_mapValues]
end

mutual
  theorem mapValues_mapValues (f : V → W) (g : W → X) (source : Source Name V) :
      mapValues g (mapValues f source) = mapValues (g ∘ f) source := by
    cases source with
    | value payload => rfl
    | apply head arguments =>
        simp only [mapValues, mapArgumentValues_mapArgumentValues]
  theorem mapArgumentValues_mapArgumentValues (f : V → W) (g : W → X)
      (arguments : Arguments Name V) :
      mapArgumentValues g (mapArgumentValues f arguments) =
        mapArgumentValues (g ∘ f) arguments := by
    cases arguments with
    | nil => rfl
    | cons first rest =>
        simp only [mapArgumentValues, mapValues_mapValues, mapArgumentValues_mapArgumentValues]
end

end Values

open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Search Trace)

/-- The copy that freshening makes of a retained body for firing `n`: every value renamed
apart. -/
def freshen (n : Nat) (body : Source String Atom) : Source String Atom :=
  mapValues (rename n) body

/-- What a plan offers its observers: each value only as its reading, under whatever solution
is current when it is observed. -/
def readings (read : Atom → Subst → Atom) (plan : Plan String Atom) :
    Plan String (Subst → Atom) :=
  mapValues read plan

/-- **Activation.** Firing `n` enters the retained body: the translation captured in
`translatedIn` is revalidated against the program of the world it is entered in, and every
value is read through firing `n`'s frame. -/
def enterActivated {World A : Type} (available : World → String → Bool) (n : Nat)
    (translatedIn : World) (body : Source String Atom)
    (execute : Plan String (Subst → Atom) → Search World A) : Search World A :=
  ContextualTransform.PeTTaLiveCallability.enterRevalidated available
    (capture (available translatedIn) body)
    fun plan => execute (readings (fun value ρ => readThrough ρ n value) plan)

/-- **Freshening.** Firing `n` enters the renamed-apart copy of the body, translated live in the
world it is entered in, every value read as copied. -/
def enterFreshened {World A : Type} (available : World → String → Bool) (n : Nat)
    (body : Source String Atom) (execute : Plan String (Subst → Atom) → Search World A) :
    Search World A :=
  ContextualTransform.PeTTaLiveCallability.enterLive available (freshen n body)
    fun plan => execute (readings (fun value ρ => subst ρ value) plan)

/-- **At an entry boundary, activation is freshening**, for every executor: whatever the
stretch does to the world, the program or the solution, its search is the same, answer by
answer, world by world, resumption by resumption. -/
theorem enterActivated_eq_enterFreshened {World A : Type} (available : World → String → Bool)
    (n : Nat) (translatedIn : World) (body : Source String Atom)
    (execute : Plan String (Subst → Atom) → Search World A) :
    enterActivated available n translatedIn body execute =
      enterFreshened available n body execute := by
  unfold enterActivated enterFreshened
  rw [ContextualTransform.PeTTaLiveCallability.enterRevalidated_eq_live]
  funext world
  simp only [ContextualTransform.PeTTaLiveCallability.enterLive, freshen, compile_mapValues,
    readings, mapValues_mapValues]
  have same :
      (fun value ρ => readThrough ρ n value) = (fun value ρ => subst ρ value) ∘ rename n := by
    funext value ρ
    exact readThrough_eq_rename ρ n value
  rw [same]

/-- After any effectful prefix, each answer enters its body in the world that answer left:
activation and freshening give the same search. -/
theorem bind_activated_eq_freshened {World A B : Type} (prior : Search World A)
    (available : World → String → Bool) (firing : A → Nat) (translatedIn : A → World)
    (body : A → Source String Atom)
    (execute : A → Plan String (Subst → Atom) → Search World B) :
    prior.bind (fun answer => enterActivated available (firing answer) (translatedIn answer)
        (body answer) (execute answer)) =
      prior.bind (fun answer => enterFreshened available (firing answer) (body answer)
        (execute answer)) := by
  congr 1
  funext answer
  exact enterActivated_eq_enterFreshened available (firing answer) (translatedIn answer)
    (body answer) (execute answer)

/-- A body cut at its entry boundaries, run stretch by stretch: each stretch is entered in the
world the previous one left, with the answer it produced. -/
def runStretches {World A : Type}
    (enter : Source String Atom → (Plan String (Subst → Atom) → Search World A) →
      Search World A)
    (execute : A → Plan String (Subst → Atom) → Search World A) :
    List (Source String Atom) → A → Search World A
  | [], answer => ContextualTransform.PeTTaWorldSemantics.Search.pure answer
  | stretch :: rest, answer =>
      (enter stretch (execute answer)).bind (runStretches enter execute rest)

/-- **The composition.** Running the retained body of firing `n`, every stretch revalidated at
its own entry boundary and read through the frame, is the live run of the freshened body. No
hypothesis restricts the executor: it may add and remove rows, `=` rows included, print, read
metatypes or dispatch on computed heads. -/
theorem activated_body_eq_freshened_live {World A : Type} (available : World → String → Bool)
    (n : Nat) (translatedIn : Source String Atom → World)
    (execute : A → Plan String (Subst → Atom) → Search World A)
    (stretches : List (Source String Atom)) (answer : A) :
    runStretches (fun stretch => enterActivated available n (translatedIn stretch) stretch)
        execute stretches answer =
      runStretches (fun stretch => enterFreshened available n stretch) execute stretches
        answer := by
  have same : (fun stretch => enterActivated available n (translatedIn stretch) stretch) =
      (fun stretch => enterFreshened (A := A) available n stretch) := by
    funext stretch run
    exact enterActivated_eq_enterFreshened available n (translatedIn stretch) stretch run
  rw [same]

/-- A world-threaded PeTTa model whose every selected candidate enters its body by
activation: the firing is the one the world allots at entry. -/
def activatedCandidates {World Candidate : Type} (available : World → String → Bool)
    (firing : World → Nat) (translatedIn : World) (body : Candidate → Source String Atom)
    (execute : Candidate → List Atom → Plan String (Subst → Atom) → Search World Atom) :
    Candidate → List Atom → Search World Atom :=
  fun candidate arguments world =>
    enterActivated available (firing world) translatedIn (body candidate)
      (execute candidate arguments) world

/-- The same model with every selected candidate's body freshened and translated live. -/
def freshenedCandidates {World Candidate : Type} (available : World → String → Bool)
    (firing : World → Nat) (body : Candidate → Source String Atom)
    (execute : Candidate → List Atom → Plan String (Subst → Atom) → Search World Atom) :
    Candidate → List Atom → Search World Atom :=
  fun candidate arguments world =>
    enterFreshened available (firing world) (body candidate) (execute candidate arguments) world

/-- **Every relation.** In the world-threaded PeTTa evaluator, evaluating any expression with
every candidate's body activated is evaluating it with every body freshened: edits, choices,
argument modes and candidate selection are those of the model, unrestricted. -/
theorem eval_activated_eq_freshened {World Edit Candidate : Type}
    (model : ContextualTransform.PeTTaWorldSemantics.Model World String Atom Edit Candidate)
    (available : World → String → Bool) (firing : World → Nat) (translatedIn : World)
    (body : Candidate → Source String Atom)
    (execute : Candidate → List Atom → Plan String (Subst → Atom) → Search World Atom)
    (expression : ContextualTransform.PeTTaWorldSemantics.Expr String Atom Edit) :
    ContextualTransform.PeTTaWorldSemantics.eval
        { model with
          runCandidate := activatedCandidates available firing translatedIn body execute }
        expression =
      ContextualTransform.PeTTaWorldSemantics.eval
        { model with runCandidate := freshenedCandidates available firing body execute }
        expression := by
  have same : activatedCandidates available firing translatedIn body execute =
      freshenedCandidates available firing body execute := by
    funext candidate arguments world
    exact congrFun (enterActivated_eq_enterFreshened available (firing world) translatedIn
      (body candidate) (execute candidate arguments)) world
  rw [same]

namespace Controls

def int (value : Int) : Atom := .grounded (.int value)
def call (head : String) (arguments : List Atom) : Atom := .expression (.symbol head :: arguments)
def row (head : String) (arguments : List Atom) (body : Atom) : Atom :=
  call "=" [call head arguments, body]

/-! ### Two firings of `(= (mk) (Pair $x $x))` -/

/-- `(Pair $x $x)` -/
def mkBody : Atom := call "Pair" [.var "x", .var "x"]

/-- The body as a translated source: one value, no call. -/
def mkSource : Source String Atom := .value mkBody

/-- A head solution that binds `x` to `1`. -/
def xIsOne : Subst := fun name => if name = "x" then some (int 1) else none

/-- Firing `n`'s slot for `x`. -/
def slotX (n : Nat) : Atom := .var (tag n "x")

/-- Positive: firing `1`, its `x` solved as `1`, reads `(Pair 1 1)` through its frame, as its
renamed copy reads under the same solution. -/
theorem solved_firing_reads_its_value :
    readThrough (withLocal SubstitutionAlgebra.empty 1 xIsOne) 1 mkBody =
        call "Pair" [int 1, int 1] ∧
      subst (withLocal SubstitutionAlgebra.empty 1 xIsOne) (rename 1 mkBody) =
        call "Pair" [int 1, int 1] := by
  decide

/-- Positive: solving firing `0`'s `x` leaves firing `1` reading its own unbound slot. -/
theorem other_firing_keeps_its_slot :
    readThrough (withLocal SubstitutionAlgebra.empty 0 xIsOne) 1 mkBody =
      call "Pair" [slotX 1, slotX 1] := by
  decide

/-- The freshened results of the two firings are distinct. -/
theorem freshened_results_distinct :
    subst SubstitutionAlgebra.empty (rename 0 mkBody) ≠
      subst SubstitutionAlgebra.empty (rename 1 mkBody) := by
  decide

/-- Read as written, not through a frame, the two firings are one term, so solving the first
firing's `x` as `1` makes the second read `(Pair 1 1)`. Through its frame the second firing
reads its freshened result, which stays `(Pair $x₁ $x₁)`. -/
theorem raw_reading_is_shared :
    subst xIsOne mkBody = call "Pair" [int 1, int 1] ∧
      readThrough (withLocal SubstitutionAlgebra.empty 0 xIsOne) 1 mkBody =
        subst (withLocal SubstitutionAlgebra.empty 0 xIsOne) (rename 1 mkBody) ∧
      readThrough (withLocal SubstitutionAlgebra.empty 0 xIsOne) 1 mkBody ≠
        call "Pair" [int 1, int 1] := by
  exact ⟨by decide, readThrough_eq_rename _ _ _, by decide⟩

/-- Activation without the frame: the retained body entered and revalidated, but every value
read under the solution as written, not through the firing's frame. -/
def enterRaw {World A : Type} (available : World → String → Bool) (translatedIn : World)
    (body : Source String Atom) (execute : Plan String (Subst → Atom) → Search World A) :
    Search World A :=
  ContextualTransform.PeTTaLiveCallability.enterRevalidated available
    (capture (available translatedIn) body)
    fun plan => execute (readings (fun value ρ => subst ρ value) plan)

/-- A world that is the current solution, with no program. -/
def noCalls : Subst → String → Bool := fun _ _ => false

/-- The first firing's caller unifies its result with `(Pair 1 1)`: every variable of the
result it reads is solved as `1`. -/
def solveAsOne : Plan String (Subst → Atom) → Search Subst Atom
  | .value read => fun ρ =>
      .answer (read ρ)
        (fun name => if name ∈ vars (read ρ) then some (int 1) else ρ name) .done
  | _ => fun ρ => .done ρ

/-- The second firing's caller observes its result. -/
def observeResult : Plan String (Subst → Atom) → Search Subst Atom
  | .value read => fun ρ => .answer (read ρ) ρ .done
  | _ => fun ρ => .done ρ

/-- **Reading through the frame is necessary.** Two firings of `mk`: the first firing's result
is unified with `(Pair 1 1)`, the second firing's result is observed. Activated without the
frame, the second firing answers `(Pair 1 1)`: the firings shared `$x`. The freshened live run
answers `(Pair $x₁ $x₁)`, and so does activation through the frame. -/
theorem raw_activation_shares_firings :
    (((enterRaw noCalls SubstitutionAlgebra.empty mkSource solveAsOne).bind fun _ =>
        enterRaw noCalls SubstitutionAlgebra.empty mkSource observeResult)
        SubstitutionAlgebra.empty).drain.1 = [call "Pair" [int 1, int 1]] ∧
      (((enterFreshened noCalls 0 mkSource solveAsOne).bind fun _ =>
        enterFreshened noCalls 1 mkSource observeResult)
        SubstitutionAlgebra.empty).drain.1 = [call "Pair" [slotX 1, slotX 1]] ∧
      (((enterActivated noCalls 0 SubstitutionAlgebra.empty mkSource solveAsOne).bind fun _ =>
        enterActivated noCalls 1 SubstitutionAlgebra.empty mkSource observeResult)
        SubstitutionAlgebra.empty).drain.1 = [call "Pair" [slotX 1, slotX 1]] := by
  decide +kernel

/-- Each firing stores what it reads, its result, in the space. -/
def storeResult : Plan String (Subst → Atom) → Search (List Atom) Atom
  | .value read => fun store =>
      .answer (read SubstitutionAlgebra.empty) (store ++ [read SubstitutionAlgebra.empty]) .done
  | _ => fun store => .done store

/-- Positive: an effectful relation. Two activated firings of `mk` that store their results
leave the two distinct freshened results in the space, as the freshened live run does. Without
the frame they would store one term twice. -/
theorem stored_results_are_the_freshened_copies :
    (((enterActivated (fun _ _ => false) 0 [] mkSource storeResult).bind fun _ =>
        enterActivated (fun _ _ => false) 1 [] mkSource storeResult) []).drain.2 =
        [call "Pair" [slotX 0, slotX 0], call "Pair" [slotX 1, slotX 1]] ∧
      (((enterFreshened (fun _ _ => false) 0 mkSource storeResult).bind fun _ =>
        enterFreshened (fun _ _ => false) 1 mkSource storeResult) []).drain.2 =
        [call "Pair" [slotX 0, slotX 0], call "Pair" [slotX 1, slotX 1]] ∧
      (((enterRaw (fun _ _ => false) [] mkSource storeResult).bind fun _ =>
        enterRaw (fun _ _ => false) [] mkSource storeResult) []).drain.2 = [mkBody, mkBody] := by
  decide +kernel

/-- `(= (mk) (Pair $x $x))` as an equation. -/
def mkEquation : SpaceSemantics.Equation := ⟨"mk", [], mkBody⟩

/-- Positive: the search machine's selection for `(mk)` at use `0` creates one alternative, the
body renamed for that use. Under bindings that solve that use's `x` as `1` it reads
`(Pair 1 1)`, which is the retained body read through the frame of use `0`. -/
theorem selection_of_mk :
    Unifying.selections [] [] 0 [mkEquation] =
        some [.evaluate [] (Unifying.rename 0 mkBody)] ∧
      Unifying.resolve [(Unifying.freshName 0 "x", int 1)] (Unifying.rename 0 mkBody) =
        call "Pair" [int 1, int 1] ∧
      subst (frameOf (Mettapedia.Languages.ProcessCalculi.MORK.Subst.lookup
          [(Unifying.freshName 0 "x", int 1)]) (Unifying.freshName 0)) mkBody =
        call "Pair" [int 1, int 1] := by
  have resolved :
      Unifying.resolve [(Unifying.freshName 0 "x", int 1)] (Unifying.rename 0 mkBody) =
        call "Pair" [int 1, int 1] := by
    simp [Unifying.resolve, Unifying.rename, Unifying.rename.renameList,
      Mettapedia.Languages.ProcessCalculi.MORK.applySubst,
      Mettapedia.Languages.ProcessCalculi.MORK.applySubst.applySubstList,
      Mettapedia.Languages.ProcessCalculi.MORK.Subst.lookup, mkBody, call]
  exact ⟨rfl, resolved, (resolve_rename_eq_frame _ 0 mkBody).symm.trans resolved⟩

/-! ### A definition added inside the body: `(late-fn 1)` -/

/-- `(= (late-fn 1) 99)` -/
def lateRow : Atom := row "late-fn" [int 1] (int 99)

/-- The occurrence `(late-fn 1)` reached after the row is added. -/
def lateOccurrence : Source String Atom := .apply "late-fn" (.cons (.value (int 1)) .nil)

/-- The program with no equations. -/
def noEquations : SpaceSemantics.Program := { equations := [], declarations := [] }

/-- The body's first stretch, `(add-atom &self (= (late-fn 1) 99))`, on the PeTTa store. -/
def installLate : Search Effects.State Atom := fun state =>
  match StdLib.apply state "add-atom" [.symbol "&self", lateRow] with
  | .ok (after, answers) => Search.superpose answers after
  | .error _ => .done state

/-- Runs a plan of the occurrence on the PeTTa store: a call selects, at its entry, the bodies
of the live equations its argument matches; data rebuilds the expression. -/
def runOccurrence : Plan String Atom → Search Effects.State Atom
  | .apply (true, head) (.cons (.value argument) .nil) =>
      ContextualTransform.PeTTaLiveCallability.candidatesAtEntry fun state =>
        (Eval.clauses (atState noEquations state) head [argument]).filterMap fun control =>
          match control with
          | .evaluate bindings body =>
              some (Mettapedia.Languages.ProcessCalculi.MORK.applySubst bindings body)
          | _ => none
  | .apply (false, head) (.cons (.value argument) .nil) => Search.superpose [call head [argument]]
  | _ => fun state => .done state

/-- **Revalidation is necessary.** In the body
`(let $u (add-atom &self (= (late-fn 1) 99)) (late-fn 1))` the occurrence `(late-fn 1)` was
translated, as data, before the row was added. Revalidated at its entry boundary after the
`add-atom`, it is a call and answers `99`, the live answer; run on the kept translation, it
answers `(late-fn 1)`. -/
theorem stale_translation_answers_data :
    ((installLate.bind fun _ =>
        ContextualTransform.PeTTaLiveCallability.enterRevalidated (liveCallable noEquations)
          (capture (liveCallable noEquations (Effects.loaded noEquations)) lateOccurrence)
          runOccurrence) (Effects.loaded noEquations)).drain.1 = [int 99] ∧
      ((installLate.bind fun _ =>
        runOccurrence
          (capture (liveCallable noEquations (Effects.loaded noEquations)) lateOccurrence).plan)
          (Effects.loaded noEquations)).drain.1 = [call "late-fn" [int 1]] := by
  decide +kernel

/-- The same body on the live machine. Translated once, when the request is entered, the
occurrence is data; entered at its own boundary after the `add-atom`, it is a call. -/
theorem late_definition_on_the_live_machine :
    (LiveEquations.liveRequests noEquations 64 (Effects.loaded noEquations)
        [call "let" [.var "u", call "add-atom" [.symbol "&self", lateRow],
          call "late-fn" [int 1]]]).map LiveEquations.observed =
        [.answers [call "late-fn" [int 1]]] ∧
      (LiveEquations.liveRequests noEquations 64 (Effects.loaded noEquations)
        [call "add-atom" [.symbol "&self", lateRow], call "late-fn" [int 1]]).map
          LiveEquations.observed =
        [.answers [Effects.boolean true], .answers [int 99]] := by
  decide +kernel

/-- Adding the `=` row invalidates the translation captured before it. -/
theorem equation_row_invalidates_translation :
    checkReads
        (liveCallable noEquations
          { Effects.loaded noEquations with
            core := (Effects.loaded noEquations).core ++ [lateRow] })
        (capture (liveCallable noEquations (Effects.loaded noEquations)) lateOccurrence).reads =
      false := by
  decide +kernel

/-! ### A row that is not an equation -/

/-- `(fact 1)`, a row that reads as no equation. -/
def factRow : Atom := call "fact" [int 1]

/-- About to run `(add-atom &self (fact 1))`. -/
def storeFact : Eval.Configuration :=
  { state := Effects.loaded noEquations
    control := .arguments [] (.function "add-atom") [] [.symbol "&self", factRow] 0 }

/-- What it leaves. -/
def storedFact : Eval.Configuration :=
  { storeFact with
    state := { storeFact.state with core := storeFact.state.core ++ [factRow] }
    control := .returned [Effects.boolean true] }

theorem storeFact_writes_no_equation_row : ¬ WritesEquationRow storeFact := by
  rintro ⟨bindings, index, atom, ⟨control, isEquation⟩ | ⟨control, _⟩⟩
  · simp only [storeFact, Eval.Control.arguments.injEq, List.cons.injEq, true_and,
      and_true] at control
    rw [← control.2.1] at isEquation
    cases isEquation
  · simp [storeFact] at control

theorem storeFact_step : LiveTransition noEquations storeFact storedFact :=
  .rule (.primitive rfl rfl rfl rfl) fun ⟨_, _, _, _, control, _, notNative⟩ => by
    simp only [storeFact, Eval.Control.arguments.injEq, Eval.Target.function.injEq] at control
    rw [← control.2.1] at notNative
    cases notNative

/-- Positive: storing `(fact 1)` keeps the live equations, so the translation of `(late-fn 1)`
captured before it still validates after it. -/
theorem data_row_keeps_translation :
    liveEquations storedFact.state = liveEquations storeFact.state ∧
      checkReads (liveCallable noEquations storedFact.state)
        (capture (liveCallable noEquations storeFact.state) lateOccurrence).reads = true := by
  have same := transition_keeps_live_equations storeFact_step storeFact_writes_no_equation_row
  refine ⟨same, ?_⟩
  rw [liveCallable_of_live_equations same]
  exact capture_validates _ _

end Controls

#print axioms readThrough_eq_rename
#print axioms locals_disjoint
#print axioms readThrough_withLocal_other
#print axioms observers_agree
#print axioms head_unifiers_agree
#print axioms readSlots_eq_readThrough
#print axioms selected_reads_through_frame
#print axioms transition_keeps_live_equations
#print axioms path_keeps_live_equations
#print axioms path_keeps_translation
#print axioms enterActivated_eq_enterFreshened
#print axioms bind_activated_eq_freshened
#print axioms activated_body_eq_freshened_live
#print axioms eval_activated_eq_freshened
#print axioms Controls.raw_activation_shares_firings
#print axioms Controls.raw_reading_is_shared
#print axioms Controls.stale_translation_answers_data
#print axioms Controls.late_definition_on_the_live_machine
#print axioms Controls.equation_row_invalidates_translation
#print axioms Controls.data_row_keeps_translation
#print axioms Controls.stored_results_are_the_freshened_copies
#print axioms Controls.selection_of_mk
#print axioms Controls.solved_firing_reads_its_value
#print axioms Controls.other_firing_keeps_its_slot

end Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame
