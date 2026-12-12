module

public import Mettapedia.Machines.NameSupplies.OrbitRepresentatives
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsUpToRenamingControls
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentTraceNames
public import Mettapedia.Languages.MeTTa.SpaceTheory.HETypedPlanPorts

/-!
# Finite representatives for the two-equation HE lookup

The authored lookup fixture can use any two fresh names; it can reuse a name across rows and
can reuse an original declaration name if that name is not visible to the query. Two extra
names beyond the rigid declaration names cover all these choices up to one permutation.
The catalogue is executable and each of its plans is licensed by the original lookup.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEFiniteLookupRepresentatives

open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (catalogue catalogue_covers privateNames)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Policy Result)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (EquationWork EquationFrontierRel)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task WorldConfiguration)
open Mettapedia.Languages.MeTTa.HE.ContextualData (taskData)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open HENativeOnTransform (atom)
open HESnapshotExamples (env code)
open HESnapshotPaths (here)
open MachineReports.UpToRenaming (RenamedBy renameConfiguration renameControl)
open MachineReports.UpToRenaming.Controls (World initial query lookup pending works work frontier lookup_steps FromTo)

def publicNames : List String := ["x", "y"]
def spare : List String := ["u", "v"]

def pairs : List (String × String) := (catalogue (publicNames ++ spare) 2).filterMap fun word =>
  match word with
  | [first, second] => some (first, second)
  | _ => none

theorem pair_representative (first second : String) :
    ∃ p : Equiv.Perm String, p "x" = "x" ∧ p "y" = "y" ∧ (p first, p second) ∈ pairs := by
  have separate : ∀ n ∈ spare, n ∉ publicNames := by
    intro name belongs
    have either : name = "u" ∨ name = "v" := by simpa [spare] using belongs
    rcases either with rfl | rfl <;> decide
  have enough : (privateNames publicNames [first, second]).length ≤ spare.length := by
    exact (List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)
  obtain ⟨p, fixed, listed⟩ := catalogue_covers publicNames spare [first, second]
    (by decide +kernel) separate enough
  refine ⟨p, fixed "x" (by decide), fixed "y" (by decide), ?_⟩
  exact List.mem_filterMap.mpr ⟨[p first, p second], listed, rfl⟩

def chosenTarget (first second : String) : WorldConfiguration Bool World :=
  HEFocused.restore (here initial true [] [] [] (.work (pending (works first second)).task))

theorem chosen_rename (p : Equiv.Perm String) (first second : String) (fixedX : p "x" = "x") (fixedY : p "y" = "y") :
    renameConfiguration p (chosenTarget first second) = chosenTarget (p first) (p second) := by
  have frame : Frame.empty.rename p = Frame.empty :=
    congrArg Prod.snd (HECoherentTraceNames.Examples.rename_variableResult p "x")
  simp [chosenTarget, renameConfiguration, renameControl, HEFocused.restore, HEFocused.enclose, here,
    HEFocused.Leaf.control, pending, works, work, HEInvocationEntry.Request.task, Task.rename,
    EquationWork.rename, query, Entry.Value.rename, Entry.Value.substitute, fixedX, fixedY, frame]

theorem finite_targets_cover (first second : String) :
    ∃ pair ∈ pairs, RenamedBy ({"x", "y"} : Set String) (chosenTarget first second) (chosenTarget pair.1 pair.2) := by
  obtain ⟨p, fixedX, fixedY, listed⟩ := pair_representative first second
  refine ⟨(p first, p second), listed, p, ?_, chosen_rename p first second fixedX fixedY⟩
  intro name inside
  rcases Set.mem_insert_iff.mp inside with rfl | last
  · exact fixedX
  · obtain rfl := Set.mem_singleton_iff.mp last
    exact fixedY

theorem catalogue_licensed (first second : String) :
    HEInvocationEntry.Licensed env .unmarked initial true lookup (.query (works first second)) initial := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro _ impossible
    cases impossible
  · simp [NonGroundedCallRel, Minimal.HostCall, Minimal.embeddedInstruction, query, env,
      Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.environment, Entry.Value.erase]
  · have erased : query.value.erase = .symbol "a" := by simp [query, Entry.Value.erase]
    have protectedNames : (HEInvocationEntry.Mode.raw none).protect query.live = [] := rfl
    have bindings : query.frame.bindings = Mettapedia.Languages.MeTTa.HE.Bindings.empty := rfl
    rw [erased, protectedNames, bindings]
    exact MachineReports.UpToRenaming.Controls.frontier first second

def plans : List (HEInvocationEntry.Reply × World) :=
  pairs.map fun args => (.query (works args.1 args.2), initial)

def wireReplies : List Expr := HETypedPlanPorts.invocationReplies code env .unmarked .direct lookup plans

theorem all_wire_replies_are_authorized (reply : Expr) (inside : reply ∈ wireReplies) :
    HEInvocationOnTransform.operations code env .unmarked (.direct : HEInvocationOnTransform.Shape).port
      [atom (code.world initial), atom (code.context true), atom (taskData lookup.task)] reply := by
  obtain ⟨⟨selected, next⟩, chosen, encoded⟩ := List.mem_filterMap.mp inside
  obtain ⟨args, _, equal⟩ := List.mem_map.mp chosen
  cases equal
  cases planned : HEInvocationEntry.continuation .unmarked env.dispatch lookup (.query (works args.1 args.2)) with
  | none => simp [planned] at encoded
  | some continuation =>
    obtain ⟨leaf, frames⟩ := continuation
    simp only [planned] at encoded
    split at encoded
    · rename_i width
      exact (HEInvocationOnTransform.operation_exact ..).mpr
        ⟨_, _, _, _, catalogue_licensed .., planned, width, (Option.some.inj encoded).symm⟩
    · cases encoded

theorem retains_both_sharing_patterns : ("u", "u") ∈ pairs ∧ ("u", "v") ∈ pairs := by decide +kernel

theorem finite_plan_count : wireReplies.length = 16 := by decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.HEFiniteLookupRepresentatives
