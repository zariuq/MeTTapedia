module

public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsHEFrontier

/-!
# HE's reports up to renaming of fresh names

Fresh variable names are arbitrary: two runs that differ only in the names a lookup chose for an
equation's variables report the same answers once those names are identified. This module states
that identification and the reduction of the machine's report theorem to a one-step obligation.

* `ResultEquiv`: **two results are equivalent** when a renaming that fixes the visible names takes
  the first to a presentation of the second: the same value, the same readout environment, and
  binding records with the same solutions and the same names (`BindingSourceAgreement`, which holds
  between any two outputs of HE's merge). It is an equivalence (`resultEquiv_equivalence`).
* `ObservationEquiv`: the equivalence lifted to the observation of every demand: pointwise for the
  ordered and the timed trace, by a matching for the bag and the first answer, and equality for
  count, presence and absence. It is an equivalence at every demand
  (`observationEquiv_equivalence`), and equivalent traces have equivalent observations at every
  demand (`observe_equiv`).
* `RenamedBy`: one renaming of a whole configuration, fixing the visible names; an equivalence whose
  views are equivalent (`renamedBy_views`).
* `Follows`: **the machine follows HE's evaluation up to a relation** on configurations: at every
  store it reaches, every step of HE's evaluation from the configuration the store shows is matched
  by a firing to a store showing a related configuration. With the identity relation it is implied
  by the completeness of `he_machine_reports_iff` (`follows_of_completeAt`).
* `he_machine_reports_up_to`: **when the machine follows HE up to a relation that HE's steps respect
  and whose views are equivalent, every report of HE's evaluation is equivalent to a report of the
  machine, and every report of the machine is a report of HE's evaluation**, at every demand.

Whether some finite enumeration makes `Follows` hold for HE's lookups is settled in
`MachineReportsUpToRenamingControls`: one fresh renaming per lookup does not suffice.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.UpToRenaming

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Trace observe)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted reports ofTerm nodes batches)
open Mettapedia.Machines.TIsa.Derivation (Store publish_wellFormed)
open Mettapedia.Machines.TIsa.Derivation.Conditions (Fires fires_iff Sound CompleteAt)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (Bindings matcher semantics answers bagOf machineSystem
  exists_readsBag fires_of_theory_step)
open Mettapedia.Languages.MeTTa.HE (BindingSourceAgreement)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result Policy WorldEnvironment)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task Continuation Control WorldConfiguration)
open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (worldObserve)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Condition relationGraph)
open HENativeOnTransform (Presentation)
open EvaluationObservations (HEView heView heEmit)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-- The observation of HE's answers at a demand. -/
local notation "Observed" => Contracts.OccurrenceObservers.Result Result

/-! ## Renamings that fix the visible names -/

/-- **A renaming fixes a set of names** when it leaves each of them in place. -/
def Fixes (visible : Set String) (p : Equiv.Perm String) : Prop :=
  ∀ name ∈ visible, p name = name

theorem fixes_refl (visible : Set String) : Fixes visible (Equiv.refl String) :=
  fun _ _ => rfl

theorem Fixes.symm {visible : Set String} {p : Equiv.Perm String} (fixed : Fixes visible p) :
    Fixes visible p.symm := by
  intro name inside
  rw [Equiv.symm_apply_eq]
  exact (fixed name inside).symm

theorem Fixes.trans {visible : Set String} {p q : Equiv.Perm String} (first : Fixes visible p)
    (second : Fixes visible q) : Fixes visible (q * p) := by
  intro name inside
  rw [Equiv.Perm.coe_mul, Function.comp_apply, first name inside, second name inside]

/-! ## Equivalent results -/

/-- **Two results present one answer**: the same value, the same readout environment, and binding
records with the same solutions and the same names. -/
def Presents (first second : Result) : Prop :=
  first.1 = second.1 ∧ first.2.environment = second.2.environment ∧
    BindingSourceAgreement first.2.bindings second.2.bindings

theorem Presents.refl (result : Result) : Presents result result :=
  ⟨rfl, rfl, BindingSourceAgreement.refl _⟩

theorem Presents.symm {first second : Result} (related : Presents first second) :
    Presents second first :=
  ⟨related.1.symm, related.2.1.symm, related.2.2.symm⟩

theorem Presents.trans {first second third : Result} (left : Presents first second)
    (right : Presents second third) : Presents first third :=
  ⟨left.1.trans right.1, left.2.1.trans right.2.1, left.2.2.trans right.2.2⟩

/-- Renaming preserves presentation. -/
theorem Presents.rename (p : Equiv.Perm String) {first second : Result} (related : Presents first second) :
    Presents (Completed.Result.rename p first) (Completed.Result.rename p second) :=
  ⟨congrArg (Entry.Value.rename p) related.1, congrArg (Entry.Value.renameEnvironment p) related.2.1,
    related.2.2.rename p⟩

/-- **Equivalent results**: a renaming fixing the visible names takes the first result to a
presentation of the second. -/
def ResultEquiv (visible : Set String) (first second : Result) : Prop :=
  ∃ p : Equiv.Perm String, Fixes visible p ∧ Presents (Completed.Result.rename p first) second

theorem ResultEquiv.refl (visible : Set String) (result : Result) : ResultEquiv visible result result :=
  ⟨Equiv.refl String, fixes_refl visible, by rw [Completed.Result.rename_id]; exact .refl _⟩

theorem ResultEquiv.symm {visible : Set String} {first second : Result}
    (related : ResultEquiv visible first second) : ResultEquiv visible second first := by
  obtain ⟨p, fixed, presented⟩ := related
  refine ⟨p.symm, fixed.symm, ?_⟩
  have back := presented.rename p.symm
  rw [Completed.Result.rename_cancel] at back
  exact back.symm

theorem ResultEquiv.trans {visible : Set String} {first second third : Result}
    (left : ResultEquiv visible first second) (right : ResultEquiv visible second third) :
    ResultEquiv visible first third := by
  obtain ⟨p, fixedP, presentedP⟩ := left
  obtain ⟨q, fixedQ, presentedQ⟩ := right
  refine ⟨q * p, fixedP.trans fixedQ, ?_⟩
  have moved := presentedP.rename q
  rw [Completed.Result.rename_comp] at moved
  exact moved.trans presentedQ

theorem resultEquiv_equivalence (visible : Set String) : Equivalence (ResultEquiv visible) :=
  ⟨ResultEquiv.refl visible, ResultEquiv.symm, ResultEquiv.trans⟩

/-- A result is equivalent to its renaming by any renaming fixing the visible names. -/
theorem resultEquiv_rename {visible : Set String} {p : Equiv.Perm String} (fixed : Fixes visible p)
    (result : Result) : ResultEquiv visible result (Completed.Result.rename p result) :=
  ⟨p, fixed, .refl _⟩

/-! ## Equivalent observations at every demand -/

section Lists

variable {α : Type*} {R : α → α → Prop}

theorem forall₂_refl_of (refl : ∀ a, R a a) : ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (refl a) (forall₂_refl_of refl l)

theorem forall₂_symm_of (symm : ∀ a b, R a b → R b a) :
    ∀ {l l' : List α}, List.Forall₂ R l l' → List.Forall₂ R l' l
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (symm _ _ head) (forall₂_symm_of symm tail)

theorem forall₂_trans_of (trans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l l' l'' : List α}, List.Forall₂ R l l' → List.Forall₂ R l' l'' → List.Forall₂ R l l''
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons head tail, .cons head' tail' =>
      .cons (trans _ _ _ head head') (forall₂_trans_of trans tail tail')

theorem forall₂_equivalence (equivalent : Equivalence R) : Equivalence (List.Forall₂ R) :=
  ⟨forall₂_refl_of equivalent.refl,
    fun related => forall₂_symm_of (R := R) (fun _ _ h => equivalent.symm h) related,
    fun left right => forall₂_trans_of (R := R) (fun _ _ _ h h' => equivalent.trans h h') left right⟩

theorem rel_of_forall₂ : ∀ {l l' : List α}, List.Forall₂ R l l' → Multiset.Rel R (l : Multiset α) l'
  | _, _, .nil => Multiset.Rel.zero
  | _, _, .cons head tail => Multiset.Rel.cons head (rel_of_forall₂ tail)

theorem rel_head? : ∀ {l l' : List α}, List.Forall₂ R l l' → Option.Rel R l.head? l'.head?
  | _, _, .nil => .none
  | _, _, .cons head _ => .some head

theorem forall₂_map_of {β δ : Type*} {R' : α → β → Prop} {T : δ → δ → Prop} {f : α → δ} {g : β → δ}
    (h : ∀ a b, R' a b → T (f a) (g b)) :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R' as bs → List.Forall₂ T (as.map f) (bs.map g)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (h _ _ head) (forall₂_map_of h tail)

theorem forall₂_flip_map {β γ : Type*} {R' : α → β → Prop} {S : β → γ → Prop} {g : α → γ}
    (h : ∀ a b, R' a b → S b (g a)) :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R' as bs → List.Forall₂ S bs (as.map g)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (h _ _ head) (forall₂_flip_map h tail)

theorem isEmpty_eq_of_forall₂ {l l' : List α} (related : List.Forall₂ R l l') : l.isEmpty = l'.isEmpty := by
  cases related <;> rfl

end Lists

/-- **Equivalent observations** of HE's answers at each demand: pointwise equivalent traces and
answer lists, a matching of equivalent answers for the bag, equivalent first answers, and equal
counts, presence and absence. -/
def ObservationEquiv (visible : Set String) : (demand : Demand) → Observed demand → Observed demand → Prop
  | .timed => List.Forall₂ (List.Forall₂ (ResultEquiv visible))
  | .ordered => List.Forall₂ (ResultEquiv visible)
  | .bag => Multiset.Rel (ResultEquiv visible)
  | .count => Eq
  | .first => Option.Rel (ResultEquiv visible)
  | .presence => Eq
  | .absence => Eq

instance (visible : Set String) : IsTrans Result (ResultEquiv visible) :=
  ⟨fun _ _ _ => ResultEquiv.trans⟩

/-- **The observation equivalence is an equivalence at every demand.** -/
theorem observationEquiv_equivalence (visible : Set String) (demand : Demand) :
    Equivalence (ObservationEquiv visible demand) := by
  cases demand with
  | timed => exact forall₂_equivalence (forall₂_equivalence (resultEquiv_equivalence visible))
  | ordered => exact forall₂_equivalence (resultEquiv_equivalence visible)
  | bag =>
      refine ⟨fun bag => Multiset.rel_refl_of_refl_on fun x _ => ResultEquiv.refl visible x, ?_, ?_⟩
      · intro first second related
        have flipped : Multiset.Rel (flip (ResultEquiv visible)) second first :=
          Multiset.rel_flip.mpr related
        exact flipped.mono fun _ _ _ _ inside => ResultEquiv.symm inside
      · intro first second third left right
        exact Multiset.Rel.trans (ResultEquiv visible) left right
  | count => exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  | first =>
      refine ⟨fun answer => ?_, fun related => ?_, fun left right => ?_⟩
      · cases answer with
        | none => exact .none
        | some result => exact .some (ResultEquiv.refl visible result)
      · cases related with
        | none => exact .none
        | some inside => exact .some inside.symm
      · cases left with
        | none => cases right; exact .none
        | some inside => cases right with
          | some inside' => exact .some (inside.trans inside')
  | presence => exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  | absence => exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- **Equivalent traces** are pointwise equivalent at every tick. -/
abbrev TraceEquiv (visible : Set String) : Trace Result → Trace Result → Prop :=
  List.Forall₂ (List.Forall₂ (ResultEquiv visible))

/-- **Equivalent traces have equivalent observations at every demand.** -/
theorem observe_equiv {visible : Set String} {first second : Trace Result}
    (related : TraceEquiv visible first second) (demand : Demand) :
    ObservationEquiv visible demand (observe demand first) (observe demand second) := by
  have flat : List.Forall₂ (ResultEquiv visible) first.flatten second.flatten :=
    List.rel_flatten related
  cases demand with
  | timed => exact related
  | ordered => exact flat
  | bag => exact rel_of_forall₂ flat
  | count => exact flat.length_eq
  | first => exact rel_head? flat
  | presence => exact congrArg (fun empty : Bool => !empty) (isEmpty_eq_of_forall₂ flat)
  | absence => exact isEmpty_eq_of_forall₂ flat

/-! ## Equivalent views and their batches -/

/-- **Equivalent views**: pointwise equivalent published answers and the same completion. -/
def ViewEquiv (visible : Set String) (first second : HEView) : Prop :=
  List.Forall₂ (ResultEquiv visible) first.published second.published ∧ first.finished = second.finished

theorem emit_equiv {visible : Set String} {a a' b b' : HEView} (before : ViewEquiv visible a a')
    (after : ViewEquiv visible b b') :
    List.Forall₂ (ResultEquiv visible) (heEmit a b) (heEmit a' b') := by
  unfold heEmit
  rw [before.1.length_eq]
  exact List.forall₂_drop _ after.1

theorem batches_nil {Answer : Type} (emit : HEView → HEView → List Answer) :
    batches emit ([] : List HEView) = [] := rfl

theorem batches_singleton {Answer : Type} (emit : HEView → HEView → List Answer) (view : HEView) :
    batches emit [view] = [] := rfl

theorem batches_cons_cons {Answer : Type} (emit : HEView → HEView → List Answer) (first second : HEView)
    (rest : List HEView) :
    batches emit (first :: second :: rest) = emit first second :: batches emit (second :: rest) := rfl

/-- **Pointwise equivalent views publish equivalent batches.** -/
theorem batches_equiv {visible : Set String} :
    ∀ {views views' : List HEView}, List.Forall₂ (ViewEquiv visible) views views' →
      TraceEquiv visible (batches heEmit views) (batches heEmit views')
  | _, _, .nil => .nil
  | _, _, .cons _ .nil => .nil
  | _, _, .cons head (.cons second rest) => by
      rw [batches_cons_cons, batches_cons_cons]
      exact .cons (emit_equiv head second) (batches_equiv (.cons second rest))

/-! ## Renaming a whole configuration -/

variable {Context World : Type}

/-- **Renaming the names of a control**, keeping its context labels. -/
def renameControl (p : Equiv.Perm String) : Control Context → Control Context
  | .work task => .work (task.rename p)
  | .returning results => .returning (results.map (Completed.Result.rename p))
  | .context label child stack => .context label (renameControl p child) (stack.map (Continuation.rename p))

theorem renameControl_refl : ∀ control : Control Context, renameControl (Equiv.refl String) control = control
  | .work task => by simp [renameControl]
  | .returning results => by simp [renameControl]
  | .context label child stack => by simp [renameControl, renameControl_refl child]

theorem renameControl_comp (p q : Equiv.Perm String) :
    ∀ control : Control Context, renameControl q (renameControl p control) = renameControl (q * p) control
  | .work task => by simp [renameControl, Task.rename_comp]
  | .returning results => by
      simp [renameControl, List.map_map, Function.comp_def, Completed.Result.rename_comp]
  | .context label child stack => by
      simp [renameControl, renameControl_comp p q child, List.map_map, Function.comp_def,
        Continuation.rename_comp]

/-- **Renaming the names of a configuration**: its control, continuations and published answers.
The world and the context labels are not names of the configuration and are kept. -/
def renameConfiguration (p : Equiv.Perm String) (c : WorldConfiguration Context World) :
    WorldConfiguration Context World :=
  ⟨c.world, c.context, renameControl p c.control, c.stack.map (Continuation.rename p),
    c.emitted.map (Completed.Result.rename p)⟩

theorem renameConfiguration_refl (c : WorldConfiguration Context World) :
    renameConfiguration (Equiv.refl String) c = c := by
  rcases c with ⟨world, context, control, stack, emitted⟩
  simp [renameConfiguration, renameControl_refl]

theorem renameConfiguration_comp (p q : Equiv.Perm String) (c : WorldConfiguration Context World) :
    renameConfiguration q (renameConfiguration p c) = renameConfiguration (q * p) c := by
  rcases c with ⟨world, context, control, stack, emitted⟩
  simp [renameConfiguration, renameControl_comp, List.map_map, Function.comp_def,
    Continuation.rename_comp, Completed.Result.rename_comp]

theorem renameConfiguration_cancel (p : Equiv.Perm String) (c : WorldConfiguration Context World) :
    renameConfiguration p.symm (renameConfiguration p c) = c := by
  have inverse : p.symm * p = Equiv.refl String := by
    ext name
    simp
  rw [renameConfiguration_comp, inverse]
  exact renameConfiguration_refl c

/-- **Configurations equivalent by one renaming** that fixes the visible names. -/
def RenamedBy (visible : Set String) (c c' : WorldConfiguration Context World) : Prop :=
  ∃ p : Equiv.Perm String, Fixes visible p ∧ renameConfiguration p c = c'

theorem renamedBy_equivalence (visible : Set String) :
    Equivalence (RenamedBy (Context := Context) (World := World) visible) := by
  refine ⟨fun c => ⟨Equiv.refl String, fixes_refl visible, renameConfiguration_refl c⟩, ?_, ?_⟩
  · rintro c c' ⟨p, fixed, rfl⟩
    exact ⟨p.symm, fixed.symm, renameConfiguration_cancel p c⟩
  · rintro c c' c'' ⟨p, fixedP, rfl⟩ ⟨q, fixedQ, rfl⟩
    exact ⟨q * p, fixedP.trans fixedQ, (renameConfiguration_comp p q c).symm⟩

theorem worldObserve_rename_isSome (p : Equiv.Perm String) (c : WorldConfiguration Context World) :
    (worldObserve (renameConfiguration p c)).isSome = (worldObserve c).isSome := by
  rcases c with ⟨world, context, control, stack, emitted⟩
  cases control with
  | work => rfl
  | context => rfl
  | returning rows => cases rows <;> cases stack <;> rfl

/-- **Configurations renamed by a renaming fixing the visible names have equivalent views.** -/
theorem renamedBy_views {visible : Set String} {c c' : WorldConfiguration Context World}
    (renamed : RenamedBy visible c c') : ViewEquiv visible (heView c) (heView c') := by
  obtain ⟨p, fixed, rfl⟩ := renamed
  refine ⟨?_, (worldObserve_rename_isSome p c).symm⟩
  change List.Forall₂ (ResultEquiv visible) c.emitted (c.emitted.map (Completed.Result.rename p))
  rw [List.forall₂_map_right_iff]
  exact forall₂_refl_of (fun result => resultEquiv_rename fixed result) c.emitted

/-! ## The machine follows HE up to a relation -/

/-- **The machine follows HE's evaluation up to a relation** `same` from a store: at every store the
machine reaches from it, for every configuration the store shows and every step of HE's evaluation
from that configuration, some firing of the machine reaches a store that shows a configuration
`same`-related to the step's target. -/
def Follows (env : WorldEnvironment Context World) (policy : Policy) (code : Presentation Context World)
    (list : Condition ℕ RTm → Bindings → List Expr)
    (same : WorldConfiguration Context World → WorldConfiguration Context World → Prop)
    (start : Store Expr) : Prop :=
  ∀ s, Relation.ReflTransGen (Fires matcher (answers list) HEControlOnTransform.rules) start s →
    ∀ c, heStoreShows code c s → ∀ d, (HEControlOnTransform.source env policy).Step c d →
      ∃ s' d', Fires matcher (answers list) HEControlOnTransform.rules s s' ∧ heStoreShows code d' s' ∧
        same d d'

theorem wellFormed_of_reaches {list : Condition ℕ RTm → Bindings → List Expr} {start s : Store Expr}
    (wf : start.WellFormed)
    (reached : Relation.ReflTransGen (Fires matcher (answers list) HEControlOnTransform.rules) start s) :
    s.WellFormed := by
  induction reached with
  | refl => exact wf
  | tail _ fired ih =>
      obtain ⟨f, _, rfl⟩ := (fires_iff matcher (answers list) HEControlOnTransform.rules _ _).mp fired
      exact publish_wellFormed ih f.2.base

/-- **Exact completeness is following up to equality**: answers complete at every store the machine
reaches from the store holding a configuration make the machine follow HE's evaluation up to
equality of configurations. -/
theorem follows_of_completeAt (env : WorldEnvironment Context World) (policy : Policy)
    (code : Presentation Context World) (list : Condition ℕ RTm → Bindings → List Expr)
    (source : WorldConfiguration Context World)
    (complete : ∀ s, Relation.ReflTransGen (Fires matcher (answers list) HEControlOnTransform.rules)
        (single (HEControlOnTransform.encodeFocus code (HEFocused.focus source))) s →
      CompleteAt semantics (answers list) (relationGraph (HEControlOnTransform.operations code env policy))
        HEControlOnTransform.rules s) :
    Follows env policy code list Eq (single (HEControlOnTransform.encodeFocus code (HEFocused.focus source))) := by
  intro s reached c shown d stepped
  have wf := wellFormed_of_reaches (single_wellFormed _) reached
  obtain ⟨st, reads⟩ := exists_readsBag s wf.1
  have shownHere : HEControlOnTransform.Shows (O := ℕ) code c st := by
    have bag : bagOf s = {HEControlOnTransform.encodeFocus code (HEFocused.focus c)} := shown
    unfold HEControlOnTransform.Shows
    rw [← bag]
    exact reads
  obtain ⟨final, theoryStep, shownAfter⟩ := HEControlOnTransform.realize_step env policy code shownHere stepped
  obtain ⟨s', fired, readsAfter⟩ := fires_of_theory_step he_fragment wf (complete s reached) reads theoryStep
  exact ⟨s', d, fired, readsBag_unique readsAfter shownAfter, rfl⟩

/-! ## The reduction -/

theorem follow_nodes {A B : GSLT} (tracks : A.Term → B.Term → Prop)
    (step : ∀ {a a' b}, tracks a b → A.Step a a' → ∃ b', B.Step b b' ∧ tracks a' b') :
    ∀ {a f : A.Term} (run : ExecutionPath A a f) {b : B.Term}, tracks a b →
      ∃ g, ∃ run' : ExecutionPath B b g, tracks f g ∧ List.Forall₂ tracks (nodes run) (nodes run')
  | _, _, .refl _, b, initial => ⟨b, .refl b, initial, .cons initial .nil⟩
  | _, _, .cons first rest, _, initial => by
      obtain ⟨next, fired, now⟩ := step initial first.down
      obtain ⟨g, tail, last, states⟩ := follow_nodes tracks step rest now
      exact ⟨g, .cons ⟨fired⟩ tail, last, .cons initial states⟩

theorem forall₂_split {α β γ : Type*} {R : α → γ → Prop} {S : γ → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ (fun a b => ∃ c, R a c ∧ S c b) as bs →
      ∃ cs, List.Forall₂ R as cs ∧ List.Forall₂ S cs bs
  | _, _, .nil => ⟨[], .nil, .nil⟩
  | _, _, .cons ⟨c, left, right⟩ tail => by
      obtain ⟨cs, lefts, rights⟩ := forall₂_split tail
      exact ⟨c :: cs, .cons left lefts, .cons right rights⟩

/-- **HE's machine reports up to a relation that it follows.** If the machine, with sound answers,
follows HE's evaluation up to a relation `same` on configurations that is reflexive at the source,
transitive, respected by HE's steps, and that relates only configurations with equivalent views,
then at every demand every report of HE's evaluation is equivalent to a report of the machine, and
every report of the machine is a report of HE's evaluation. -/
theorem he_machine_reports_up_to (env : WorldEnvironment Context World) (policy : Policy)
    (code : Presentation Context World) (list : Condition ℕ RTm → Bindings → List Expr)
    (sound : Sound semantics (answers list) (relationGraph (HEControlOnTransform.operations code env policy)))
    (visible : Set String)
    (same : WorldConfiguration Context World → WorldConfiguration Context World → Prop)
    (source : WorldConfiguration Context World) (reflexive : same source source)
    (transitive : ∀ {a b c}, same a b → same b c → same a c)
    (respects : ∀ {c c' d}, same c c' → (HEControlOnTransform.source env policy).Step c d →
      ∃ d', (HEControlOnTransform.source env policy).Step c' d' ∧ same d d')
    (observed : ∀ {c c'}, same c c' → ViewEquiv visible (heView c) (heView c'))
    (follows : Follows env policy code list same
      (single (HEControlOnTransform.encodeFocus code (HEFocused.focus source)))) :
    (∀ (demand : Demand) (answer : Observed demand),
      reports (completed (sys := HEControlOnTransform.source env policy) heView (·.finished = true) heEmit
        source) demand answer →
      ∃ answer', ObservationEquiv visible demand answer answer' ∧
        reports (readCompleted (sys := machineSystem list HEControlOnTransform.rules)
          (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit
          (single (HEControlOnTransform.encodeFocus code (HEFocused.focus source)))) demand answer') ∧
    (∀ (demand : Demand) (answer : Observed demand),
      reports (readCompleted (sys := machineSystem list HEControlOnTransform.rules)
          (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit
          (single (HEControlOnTransform.encodeFocus code (HEFocused.focus source)))) demand answer →
      reports (completed (sys := HEControlOnTransform.source env policy) heView (·.finished = true) heEmit
        source) demand answer) := by
  refine ⟨?_, fun demand answer onMachine =>
    Enumerations.HEFrontier.he_machine_reports_sound env policy code list sound source demand answer onMachine⟩
  rintro demand answer ⟨trace, ⟨finish, run, finished, traceEq⟩, rfl⟩
  let start := single (HEControlOnTransform.encodeFocus code (HEFocused.focus source))
  let tracks : WorldConfiguration Context World → Store Expr → Prop := fun c s =>
    ∃ c', same c c' ∧ (heStoreShows code c' s ∧
      Relation.ReflTransGen (Fires matcher (answers list) HEControlOnTransform.rules) start s)
  have initial : tracks source start := ⟨source, reflexive, rfl, .refl⟩
  have step : ∀ {c d : WorldConfiguration Context World} {s : Store Expr}, tracks c s →
      (HEControlOnTransform.source env policy).Step c d →
      ∃ s', (machineSystem list HEControlOnTransform.rules).Step s s' ∧ tracks d s' := by
    rintro c d s ⟨c', related, shown, reached⟩ stepped
    obtain ⟨d', stepped', related'⟩ := respects related stepped
    obtain ⟨s', d'', fired, shown', related''⟩ := follows s reached c' shown d' stepped'
    exact ⟨s', fired, d'', transitive related' related'', shown', reached.tail fired⟩
  obtain ⟨final, machineRun, ⟨last, lastSame, lastShown, _⟩, states⟩ :=
    follow_nodes (B := machineSystem list HEControlOnTransform.rules) tracks step run initial
  obtain ⟨shownConfigurations, sames, shows⟩ := forall₂_split (R := same)
    (S := fun c s => heStoreShows code c s ∧
      Relation.ReflTransGen (Fires matcher (answers list) HEControlOnTransform.rules) start s) states
  have viewsEquiv : List.Forall₂ (ViewEquiv visible) ((nodes run).map heView)
      (shownConfigurations.map heView) :=
    forall₂_map_of (f := heView) (g := heView) (fun _ _ related => observed related) sames
  have readings : List.Forall₂ (ofTerm (heStoreShows code) heView) (nodes machineRun)
      (shownConfigurations.map heView) :=
    forall₂_flip_map (fun c _ shown => ⟨c, shown.1, rfl⟩) shows
  refine ⟨observe demand (batches heEmit (shownConfigurations.map heView)), ?_, ?_⟩
  · rw [← traceEq]
    exact observe_equiv (batches_equiv viewsEquiv) demand
  · refine ⟨_, ⟨final, machineRun, _, readings, ⟨heView last, ⟨last, lastShown, rfl⟩, ?_⟩, rfl⟩, rfl⟩
    change (heView last).finished = true
    rw [← (observed lastSame).2]
    exact finished

end Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.UpToRenaming
