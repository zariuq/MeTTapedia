module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStampedEquationPostings
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingComputation
-- Kernel reduction in unifying_snapshot/decide needs Nat.repr and ToString bodies from Init.
import all Init.Data.Repr
import all Init.Data.ToString.Basic
-- Kernel reduction in unifying_snapshot needs String pattern/slice bodies from Init.
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
-- Kernel reduction of SpaceSemantics.index/collect in unifying_snapshot needs Batteries.Data.Except.
import all Batteries.Data.Except

/-!
# An open caller, a removed pending clause, and a live dynamic callee
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Equation Program)
open Unifying (Answer Configuration resolve freshName)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)

protected def app (head : String) (args : List Atom) : Atom := .expression (.symbol head :: args)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (app)
protected def box (v : Atom) : Atom := app "box" [v]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (box)
protected def arg := Atom.var (freshName 7 "caller")
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (arg)
protected def outputKey := freshName 7 "output"
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (outputKey)
protected def out := Atom.var outputKey
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (out)
protected def headKey := freshName 7 "head"
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (headKey)
protected def env : Mettapedia.Languages.ProcessCalculi.MORK.Subst := [(headKey,.symbol "pick")]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (env)
protected def supplied : List Atom := [.symbol "late", box arg, out]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (supplied)
protected def missing : Equation := ⟨"pick",[.symbol "elsewhere",.var "xs",.var "Y"],.symbol "impossible"⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (missing)
protected def pending : Equation := ⟨"pick",[.var "f",.var "x",.symbol "right"],.expression [.var "f",.var "x"]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (pending)
protected def replacement : Equation := ⟨"pick",[.var "f",.var "x",.symbol "new"],.symbol "replacement"⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (replacement)
protected def late : Equation := ⟨"late",[box (.symbol "settled")],.symbol "done"⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (late)
protected def fact := Atom.symbol "inert"
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (fact)
protected def editThen (name : String) (a rest : Atom) :=
  app "let" [.var "ignored", app name [.symbol "&self",a],rest]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (editThen)
protected def editor : Equation := ⟨"pick",[.var "f",.var "x",.symbol "left"],
  editThen "remove-atom" pending.toAtom <|
  editThen "add-atom" replacement.toAtom <|
  editThen "add-atom" late.toAtom (.symbol "edited")⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (editor)
protected def initial : Configuration :=
  { state := { Effects.empty with core := [editor.toAtom,fact,pending.toAtom,pending.toAtom] }
    privateCode := [missing]
    uses := 10
    control := .dynamic env (.var headKey) supplied }
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (initial)
protected def registry : Program := SpaceSemantics.index initial.state.core
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (registry)
protected def originalWord := select env supplied initial.uses ((View.current initial).candidates "pick" 3)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (originalWord)
protected def formed (n : Nat) := ScopedSource.endpoint registry n initial
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (formed)
protected def labels (a : Answer) := (resolve a.bindings out, resolve a.bindings arg)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (labels)
protected def readout (c : Configuration) : Option (List (Atom × (Atom × Atom))) :=
  match c.control with
  | .returned ans => if c.frames.isEmpty then some (ans.map fun a => (a.value,labels a)) else none
  | _ => none
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (readout)

protected def usesAndOrigins (xs : List Opening) :=
  xs.map fun x => (x.occurrence.location,x.use, resolve x.bindings out)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (usesAndOrigins)

protected def saved (c : Configuration) : Option (List (Subst × Atom) × List Answer) :=
  match c.control with
  | .sequence cs answers =>
    (cs.mapM fun (control : Unifying.Control) =>
      match control with
      | .evaluate bindings body => some (bindings,body)
      | _ => none).map (·,answers)
  | _ => none
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (saved)

protected def bodies (xs : List Opening) : List (Subst × Atom) :=
  xs.map fun x => (x.bindings,Unifying.rename x.use x.occurrence.schema.body)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (bodies)

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls
end

public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls
open Mettapedia.Languages.MeTTa.PeTTa
open UnifyingComputation (CheckedPrefix)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (registry initial)

private def begin8 : CheckedPrefix registry initial 8 := by unifying_snapshot
private def begin16 : CheckedPrefix registry initial 16 := begin8.append (second := 8) (by unifying_snapshot)
private def begin24 : CheckedPrefix registry initial 24 := begin16.append (second := 8) (by unifying_snapshot)
private def begin32 : CheckedPrefix registry initial 32 := begin24.append (second := 8) (by unifying_snapshot)
private def begin40 : CheckedPrefix registry initial 40 := begin32.append (second := 8) (by unifying_snapshot)
private def begin48 : CheckedPrefix registry initial 48 := begin40.append (second := 8) (by unifying_snapshot)
private def begin56 : CheckedPrefix registry initial 56 := begin48.append (second := 8) (by unifying_snapshot)
private def checkedCut : CheckedPrefix registry initial 58 := begin56.append (second := 2) (by unifying_snapshot)
protected def afterEdit := checkedCut.val
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (afterEdit)

private def resume8 : CheckedPrefix registry afterEdit 8 := by unifying_snapshot
private def resume16 : CheckedPrefix registry afterEdit 16 := resume8.append (second := 8) (by unifying_snapshot)
private def resume24 : CheckedPrefix registry afterEdit 24 := resume16.append (second := 8) (by unifying_snapshot)
private def resume32 : CheckedPrefix registry afterEdit 32 := resume24.append (second := 8) (by unifying_snapshot)
private def resume40 : CheckedPrefix registry afterEdit 40 := resume32.append (second := 8) (by unifying_snapshot)
private def resume48 : CheckedPrefix registry afterEdit 48 := resume40.append (second := 8) (by unifying_snapshot)
private def resume56 : CheckedPrefix registry afterEdit 56 := resume48.append (second := 8) (by unifying_snapshot)
private def resume64 : CheckedPrefix registry afterEdit 64 := resume56.append (second := 8) (by unifying_snapshot)
private def resume72 : CheckedPrefix registry afterEdit 72 := resume64.append (second := 8) (by unifying_snapshot)
private def resume80 : CheckedPrefix registry afterEdit 80 := resume72.append (second := 8) (by unifying_snapshot)
private def checkedEnd : CheckedPrefix registry afterEdit 82 := resume80.append (second := 2) (by unifying_snapshot)
protected def endRun := checkedEnd.val
end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls
end

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Equation Program)
open Unifying (Answer Configuration resolve freshName)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls
  (app box arg outputKey out headKey env supplied missing pending replacement late fact editThen editor initial registry originalWord formed labels readout usesAndOrigins saved bodies afterEdit endRun)
open UnifyingComputation (CheckedPrefix)
protected def replacementAt : Equation :=
  ⟨"pick",[.symbol "late",box arg,.symbol "new"],.symbol "replacement"⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (replacementAt)
protected def reachedAtoms := [editor.toAtom,fact,replacementAt.toAtom,late.toAtom]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (reachedAtoms)
protected def earned (first : Opening) : Answer :=
  ⟨.symbol "edited",(freshName first.use "ignored",Effects.boolean true) :: first.bindings⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (earned)

/-- An installed candidate clashes first. A non-definition in the
public inventory shifts the stored slot but not the attempted rank. -/
theorem attempt_debit_and_original_locations :
    originalWord.map usesAndOrigins = some
      [(.stored 0,11,.symbol "left"),(.stored 2,12,.symbol "right"),(.stored 3,13,.symbol "right")] ∧
    (formed 1).uses=14 := by
  decide +kernel

/-- The actual return from the editing clause has retained both exact
controls and the first answer. Its allocation counter has advanced;
neither the returned answer's bindings nor the counter have become
the private frame of a pending clause. -/
theorem actual_saved_word :
    let wanted := (do
      let xs ← originalWord
      let first ← xs.head?
      pure (bodies xs.tail,[earned first]))
    saved afterEdit = wanted ∧ wanted.isSome = true := by
  decide +kernel

theorem changed_public_space_not_saved_alternatives :
    afterEdit.state.core = reachedAtoms ∧
    pending.toAtom ∉ afterEdit.state.core ∧ afterEdit.uses=18 ∧
    (select env supplied afterEdit.uses ((View.current afterEdit).candidates "pick" 3)).map usesAndOrigins =
      some [(.stored 0,19,.symbol "left"),(.stored 2,20,.symbol "new")] := by
  decide +kernel

/-- Reusing the first answer's substitution would wrongly reject the
second body: both refer to the caller's output, bound in two branches. -/
theorem first_frame_is_not_the_next_frame :
    (do
      let xs ← originalWord
      let first ← xs[0]?
      let second ← xs[1]?
      pure (Unifying.unifyArguments first.bindings (pending.arguments.map (Unifying.rename second.use)) supplied)) =
      some .clash := by
  decide +kernel

/-- The old alternatives run against the newly installed dynamic
callee. Each binds the unresolved caller argument only in its own
answer. A late call must not reuse the original translation for that
callee or overwrite a preceding answer's binding. -/
theorem resumes_with_old_frame_and_live_callee :
    readout endRun =
      some [(.symbol "edited",.symbol "left",arg),
        (.symbol "done",.symbol "right",.symbol "settled"),
        (.symbol "done",.symbol "right",.symbol "settled")] ∧
    endRun.state.core = reachedAtoms ∧ endRun.uses=20 := by
  decide +kernel

theorem actual_source_prefix_and_suffix :
    Relation.ReflTransGen (Unifying.Transition registry) initial afterEdit ∧
    Relation.ReflTransGen (Unifying.Transition registry) afterEdit endRun := by
  constructor
  · change Relation.ReflTransGen (Unifying.Transition registry) initial checkedCut.val
    rw [← checkedCut.property]
    exact Unifying.bounded_endpoint_reachable registry 58 initial
  · change Relation.ReflTransGen (Unifying.Transition registry) afterEdit checkedEnd.val
    rw [← checkedEnd.property]
    exact Unifying.bounded_endpoint_reachable registry 82 afterEdit

section Indexed
open Mettapedia.Machines.Cursor
open StampedSnapshots (Store Reader Event start)
open PeTTaStampedEquationPostings (openFrom keys)

protected def initialStore : Store Atom := initial.state.core.foldl StampedSnapshots.add StampedSnapshots.empty
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (initialStore)
protected def beforeIndex := ProjectedStampedIndex.prepare keys initialStore
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (beforeIndex)
protected def beforeReader := start initialStore
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (beforeReader)
protected def editEvents : List (Event Atom) :=
  [.openReader 0, .remove 2, .remove 3, .add replacementAt.toAtom, .add late.toAtom, .openReader 1]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (editEvents)
protected def reachedStore := (StampedSnapshots.run (StampedSnapshots.initial initialStore) editEvents).1.store
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (reachedStore)
protected def reachedIndex := editEvents.foldl (ProjectedStampedIndex.maintain keys) beforeIndex
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (reachedIndex)
protected def reachedReader := start reachedStore
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (reachedReader)

/-- The append and retire events present exactly the core the real
open evaluator has by the time the editor has returned. -/
theorem edited_bag_readback :
    (ProjectedStampedIndex.entries initialStore beforeReader).map Prod.snd = initial.state.core ∧
    (ProjectedStampedIndex.entries reachedStore reachedReader).map Prod.snd = afterEdit.state.core := by
  rw [changed_public_space_not_saved_alternatives.1]
  decide_cbv

protected def opened (s : Store Atom) (i : StampedSnapshotsIndex.Index PeTTaStampedEquationPostings.Key) (r : Reader)
    (code : List Equation) (head : String) (u : Nat) :=
  openFrom s i r code head env (supplied.map (resolve env)) u
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (opened)

protected def report (result : Option (Option (List Opening) × Nat)) :=
  result.bind fun (alternatives,n) => alternatives.map fun xs => (usesAndOrigins xs,n)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls (report)

/-- A clashing installed clause still uses one opening number. Both
equal old public occurrences are retained; a fresh call sees the
replacement at an equal visible rank with a different attempt use. -/
theorem opened_words_across_actual_edit :
    report (opened reachedStore reachedIndex beforeReader initial.privateCode "pick" 10) =
      some ([(.stored 0,11,.symbol "left"),(.stored 2,12,.symbol "right"),(.stored 3,13,.symbol "right")],4) ∧
    report (opened reachedStore reachedIndex reachedReader initial.privateCode "pick" 18) =
      some ([(.stored 0,19,.symbol "left"),(.stored 2,20,.symbol "new")],3) := by
  decide_cbv

/-- Missing coverage and a completed empty head cannot be interchanged.
Dropping the installed miss also changes the original scope allocation
even though the same public declarations are selected. -/
theorem unavailable_empty_and_changed_code :
    (opened reachedStore beforeIndex reachedReader initial.privateCode "pick" 18).isNone = true ∧
    report (opened reachedStore reachedIndex reachedReader initial.privateCode "no-clause" 18) =
      some ([],0) ∧
    report (opened reachedStore reachedIndex beforeReader [] "pick" 10) =
      some ([(.stored 0,10,.symbol "left"),(.stored 2,11,.symbol "right"),(.stored 3,12,.symbol "right")],3) := by
  decide_cbv

theorem indexed_first_step :
    ∃ xs,
      opened initialStore beforeIndex beforeReader initial.privateCode "pick" 10 = some (some xs,4) ∧
      Unifying.Transition registry initial {initial with
        control := .sequence (xs.map Opening.control) []
        uses := 14
        frames := [.dynamicCall]} := by
  let out := opened initialStore beforeIndex beforeReader initial.privateCode "pick" 10
  have count : (report out).map Prod.snd = some 4 := by decide_cbv
  cases h : out with
  | none => simp [h,report] at count
  | some pair =>
    obtain ⟨answers,uses⟩ := pair
    cases answers with
    | none => simp [h,report] at count
    | some xs =>
      simp [h,report] at count
      subst uses
      refine ⟨xs,h,?_⟩
      exact PeTTaStampedEquationPostings.dynamic_from_index registry initial
        initialStore beforeIndex beforeReader "pick" env (.var headKey) supplied xs 4 edited_bag_readback.1
        (ProjectedStampedIndex.prepare_valid keys initialStore)
        (le_of_eq (ProjectedStampedIndex.prepare_covered keys initialStore).symm)
        rfl (by decide_cbv) (by decide_cbv) (by decide_cbv) (by decide_cbv) h

end Indexed

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins.Controls
