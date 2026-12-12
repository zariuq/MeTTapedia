module

public import Mettapedia.GSLT.Compilation.Hosting.DemandRunCollapse
public import Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule
public import Mettapedia.GSLT.Compilation.ModuleProgram

/-!
# The demand route: hosted in the may sense, and in no weak correspondence

The uniform compiler places a presentation as the run of the clauses of its rules (`DemandTransformation.runRules`,
`ModuleProgram.compileAt`): one current row holds the whole object term. This module states in which sense that run
hosts its source on the step it targets, `RuleSyntax.step` of the run's program at one frame (`DemandRun.runProgram`).

* **The may sense** (`composedMay`, `placedMay`, `demandMay`): a system whose moves are exactly the moves of a run
  between the rows of an injective placement is hosted in the may sense (`Representation.Hosting.MayHosting`), by
  every run that hosts some clauses at the current row and seeds the other moves (`Premises.PerRule.composedRules`,
  when its clauses cover the moves). A state represents the term at whose row it is (`DemandRun.AtRowState`); every
  firing keeps the row or is one move; every move is a run of firings. So runs transfer both ways
  (`MayHosting.reachable_iff`). The demand route is the case with no hosted clause and every move seeded.
* **Every output of the compiler** (`compileAt_may`): for every presentation that `compileAt` accepts, at its sort and
  in every context with no variable of a collection type, the object terms with the moves of the sorted GSLT
  (`TypedEquations.ObjectMove`) are hosted in the may sense by the run of the emitted clauses.
* **In no weak correspondence** (`atRow_fires`, `not_acc_atRow`, `not_weak`): from every state at a row, the seed of a
  move relation fires (it reads the current row and takes nothing), and the result is at a row. So no state at a row
  ends its runs. A weak correspondence adds no divergence (`WeakCorrespondence.acc_of_acc`), so it relates no source
  state without infinite runs to a state at a row. Witness (`Controls.normal_form_not_weak`): in the run of the empty
  program along one relation no row moves, every row is represented at the state of its image, and no weak
  correspondence relates the row to that state. This is the bag-level `DemandCommitTraces.Controls.silent_forever`,
  on the step at one frame and for every program.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.DemandRoute

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (MayHosting WeakCorrespondence)
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (Relations programSystem relationGraph rows specialized relationStep_iff
  at_mem_specialized readsBag_forward_determined)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.Compilation.Hosting.DemandRun (runProgram AtRowState readsBag_unique runProgram_fragment
  atRow_current_unique atRow_current_mem atRow_image)
open DemandRules (premiseRelations)
open QueryPremises (DataRows)
open TypedEquations (ObjectMove)
open Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule (Covers composedRules covers_seeded)

variable {R : Relations} {program : List Clause} {moves : List ℕ}
variable {O : Type} [DecidableEq O] [Infinite O]

/-! ## The may sense -/

section Placed

variable {α : Type} {step : α → α → Prop} {place : α → Expr}

/-- **A composed run, placed**: a system whose moves are exactly the moves of the run between the rows of an
injective placement is hosted in the may sense by every run that hosts the clauses at the indices `top` at the current
row and seeds the relations `seeded`, when the hosted clauses cover the moves, on the step at one frame. A state is
related to, and represents, the term at whose row it is. -/
def composedMay {seeded top : List ℕ} (moded : ∀ c ∈ program, Moded c) (covers : Covers R program moves seeded top)
    (injective : Function.Injective place)
    (movesIff : ∀ a w, Moves R program moves (place a) w ↔ ∃ b, w = place b ∧ step a b) :
    MayHosting (equalityGSLT α step)
      (programSystem O (specialized rows (relationGraph R) {ρ | ρ ∈ composedRules program seeded top})) where
  related a s := AtRowState R program (place a) s
  readStep := by
    intro a s s' related stepped
    rcases (Premises.PerRule.stepCorrespondence (O := O) R program moded covers).readStep related stepped with
      same | ⟨y, moved, related'⟩
    · exact .inl same
    · obtain ⟨b, rfl, stepped'⟩ := (movesIff a y).mp moved
      exact .inr ⟨b, stepped', related'⟩
  represents a s := AtRowState R program (place a) s
  related_of_represents := id
  sound := by
    rintro a b s ⟨bag, atA, readsA⟩ ⟨bag', atB, readsB⟩
    obtain rfl := readsBag_unique readsA readsB
    exact injective (atRow_current_unique atB (atRow_current_mem atA))
  realize := by
    intro a b s represented stepped
    obtain ⟨final, path, related⟩ := (Premises.PerRule.stepCorrespondence (O := O) R program moded covers).forward
      represented ((movesIff a (place b)).mpr ⟨b, rfl, stepped⟩)
    exact ⟨final, (executionPath_nonempty_iff_multiStep _ _ _).mp path, related⟩

/-- **The demand route, placed**: the composed run with no hosted clause and every move relation seeded. -/
def placedMay (moded : ∀ c ∈ program, Moded c) (injective : Function.Injective place)
    (movesIff : ∀ a w, Moves R program moves (place a) w ↔ ∃ b, w = place b ∧ step a b) :
    MayHosting (equalityGSLT α step) (programSystem O (runProgram R program moves)) :=
  composedMay moded (covers_seeded moves) injective movesIff

end Placed

/-- **The demand route**: moves along relations between rows, hosted in the may sense by the run of the clauses on
the step at one frame. -/
def demandMay (moded : ∀ c ∈ program, Moded c) :
    MayHosting (equalityGSLT Expr (Moves R program moves)) (programSystem O (runProgram R program moves)) :=
  placedMay moded (place := id) Function.injective_id fun _ w =>
    ⟨fun moved => ⟨w, rfl, moved⟩, fun ⟨_, same, moved⟩ => same ▸ moved⟩

theorem demandMay_represents_iff (moded : ∀ c ∈ program, Moded c) {x : Expr} {s : SState O} :
    (demandMay (O := O) (R := R) (moves := moves) moded).represents x s ↔ AtRowState R program x s :=
  Iff.rfl

section Compiler

variable {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
  {policy : ApplicationPolicy} {out : ModuleProgram.Output type}

/-- **Every presentation the compiler accepts is hosted in the may sense by the run of its clauses**, at its sort and
in every context with no variable of a collection type: the object terms of the sort with the moves of the sorted
GSLT, a state representing the term at whose row it is. -/
def compileAt_may (emitted : ModuleProgram.compileAt library m type supply policy = .ok out) (env : RelationEnv)
    (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language) {bound : List TypeExpr}
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty) :
    MayHosting
      (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
        (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
      (programSystem O (runProgram (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses
        EquationRules.moves)) :=
  placedMay (place := fun s => EquationRules.placeRow bound type s.1)
    (EquationRules.clausesOf_spec ((ModuleProgram.compileAt_iff (policy := policy) ..).mp emitted).2.2).2.2.2
    (fun _ _ same => Subtype.ext (EquationRules.placeRow_inj same).2.2)
    (by
      obtain ⟨⟨program, computed, -, runs⟩, -⟩ := ModuleProgram.correct emitted env envRows data
      obtain rfl := Except.ok.inj (computed.symm.trans ((ModuleProgram.compileAt_iff (policy := policy) ..).mp
        emitted).2.2)
      exact (runs legal).1)

theorem compileAt_may_represents_iff (emitted : ModuleProgram.compileAt library m type supply policy = .ok out)
    (env : RelationEnv) (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language)
    {bound : List TypeExpr} (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    {s : ObjectTerm out.entry.language.eraseBinderMetadata bound type} {state : SState O} :
    (compileAt_may (O := O) emitted env envRows data legal).represents s state ↔
      AtRowState (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses
        (EquationRules.placeRow bound type s.1) state :=
  Iff.rfl

end Compiler

/-! ## No weak correspondence -/

/-- **From every state at a row, the run fires and stays at a row**: the seed of a move relation reads the current
row and takes nothing. -/
theorem atRow_fires (moded : ∀ c ∈ program, Moded c) {relation : ℕ} (member : relation ∈ moves) {x : Expr}
    {s : SState O} (at_ : AtRowState R program x s) :
    ∃ s', (programSystem O (runProgram R program moves)).Step s s' ∧ ∃ y, AtRowState R program y s' := by
  obtain ⟨bag, atRow, reads⟩ := at_
  obtain ⟨rest, bagIs, -, -⟩ := id atRow
  have seeded := readRule_fires (R := R) (θ := fun _ => x) (bag := bag) (read := [currentRow (.var 0)])
    (produce := [demandRow relation (.var 0)]) (conditions := [])
    (fun q inside => by rw [List.mem_singleton.mp inside, bagIs]; simp)
    (fun _ inside => absurd inside List.not_mem_nil)
  have seedIn : seedRule relation ∈ runRules program moves :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨relation, member, rfl⟩))
  obtain ⟨points, lengths, onGraph, single⟩ := (relationStep_iff R (seedRule relation) _ _).mp seeded
  have inProgram : (seedRule relation).at rows points ∈ runProgram R program moves :=
    at_mem_specialized seedIn lengths onGraph
  obtain ⟨g, admitted, -, reads'⟩ :=
    readsBag_forward_determined inProgram (runProgram_fragment moded _ inProgram) reads single
  refine ⟨g.result X s, ⟨g, admitted, rfl⟩, ?_⟩
  rcases readStep atRow ⟨seedRule relation, seedIn, seeded⟩ with same | ⟨y, -, moved⟩
  · exact ⟨x, _, same, reads'⟩
  · exact ⟨y, _, moved, reads'⟩

/-- **No state at a row ends its runs**, where some relation moves. -/
theorem not_acc_atRow (moded : ∀ c ∈ program, Moded c) {relation : ℕ} (member : relation ∈ moves) {x : Expr}
    {s : SState O} (at_ : AtRowState R program x s) :
    ¬ Acc (fun next state => (programSystem O (runProgram R program moves)).Step state next) s := by
  intro accessible
  induction accessible generalizing x with
  | intro s _ ih =>
      obtain ⟨s', stepped, y, at'⟩ := atRow_fires moded member at_
      exact ih s' stepped at'

/-- **The demand route is in no weak correspondence**: a weak correspondence into the run relates no source state
without infinite runs to a state at a row. -/
theorem not_weak (moded : ∀ c ∈ program, Moded c) {relation : ℕ} (member : relation ∈ moves) {source : GSLT}
    (C : WeakCorrespondence source (programSystem O (runProgram R program moves))) {a : source.Term}
    (accessible : Acc (fun after before => source.Step before after) a) {x : Expr} {s : SState O}
    (at_ : AtRowState R program x s) : ¬ C.related a s :=
  fun related => not_acc_atRow moded member at_ (C.acc_of_acc accessible related)

/-- **No output of the compiler is a weak correspondence at a term without infinite runs**: the moves of the
compiler's run are a nonempty list of relations. -/
theorem compileAt_not_weak {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
    {policy : ApplicationPolicy} {out : ModuleProgram.Output type}
    (emitted : ModuleProgram.compileAt library m type supply policy = .ok out) (env : RelationEnv)
    {bound : List TypeExpr}
    (C : WeakCorrespondence
      (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
        (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
      (programSystem O (runProgram (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses
        EquationRules.moves)))
    {s : ObjectTerm out.entry.language.eraseBinderMetadata bound type}
    (accessible :
      Acc (fun after before => ObjectMove env out.entry.language.eraseBinderMetadata bound type before after) s)
    {state : SState O}
    (at_ : AtRowState (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses
      (EquationRules.placeRow bound type s.1) state) : ¬ C.related s state :=
  not_weak (EquationRules.clausesOf_spec ((ModuleProgram.compileAt_iff (policy := policy) ..).mp emitted).2.2).2.2.2
    (List.mem_singleton_self EquationRules.moveRelation) C accessible at_

/-! ## Controls -/

namespace Controls

theorem empty_moded : ∀ c ∈ ([] : List Clause), Moded c := fun _ inside => absurd inside List.not_mem_nil

/-- With no clause, no relation holds. -/
theorem not_derives_empty (R : Relations) (relation : ℕ) (x y : Expr) : ¬ Derives R [] relation x y := by
  rintro ⟨depth, derived⟩
  cases depth <;> simp [DerivesAt] at derived

/-- **Witness: hosted in the may sense, in no weak correspondence.** In the run of the empty program along one
relation no row moves, so every row is a source state without infinite runs. The may-hosting represents it at the
state of its image, from which the run fires for ever, and no weak correspondence relates the row to that state. -/
theorem normal_form_not_weak (R : Relations) (x : Expr) :
    (demandMay (O := ℕ) (R := R) (moves := [0]) empty_moded).represents x (rowState (current x)) ∧
      Acc (fun after before => Moves R [] [0] before after) x ∧
      ¬ Acc (fun next state => (programSystem ℕ (runProgram R [] [0])).Step state next) (rowState (current x)) ∧
      ∀ C : WeakCorrespondence (equalityGSLT Expr (Moves R [] [0])) (programSystem ℕ (runProgram R [] [0])),
        ¬ C.related x (rowState (current x)) := by
  have at_ : AtRowState R [] x (rowState (current x)) := ⟨_, atRow_image x, rowState_reads _⟩
  have accessible : Acc (fun after before => Moves R [] [0] before after) x :=
    Acc.intro x fun _ ⟨relation, _, derived⟩ => absurd derived (not_derives_empty R relation _ _)
  exact ⟨at_, accessible, not_acc_atRow empty_moded (List.mem_singleton_self 0) at_,
    fun C => not_weak empty_moded (List.mem_singleton_self 0) C accessible at_⟩

end Controls

#print axioms placedMay
#print axioms demandMay
#print axioms compileAt_may
#print axioms atRow_fires
#print axioms not_acc_atRow
#print axioms not_weak
#print axioms compileAt_not_weak
#print axioms Controls.normal_form_not_weak

end Mettapedia.GSLT.Compilation.Hosting.DemandRoute
