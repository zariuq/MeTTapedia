module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralGuards
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.SourceRootSearch
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-! # A fixed structural program for the four indexed addition and append rows
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralClosedPrograms.NatVec

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions
open CorpusSteps.Append (inventory addZero addSucc nilRow cons)

abbrev scalars := Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PatternCodec.binaryScalars
abbrev heads := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec.WithScalars.towerHeadCodec scalars
abbrev encoding := InferredRootPrograms.typedEncoding HostedAppend.encoding

/-- Each of the four rows read from IndexedNatVecAppend lowers. -/
theorem accepted : inventory.all (fun s => (emit heads scalars s).isSome) = true := by decide +kernel

def compiled (s : Schema Tower.Head) (hs : s ∈ inventory) : Executable.Schema :=
  (emit heads scalars s).get ((List.all_eq_true.mp accepted) s hs)

theorem compiled_eq (s : Schema Tower.Head) (hs : s ∈ inventory) :
    emit heads scalars s = some (compiled s hs) := (Option.some_get _).symm

def program := inventory.filterMap (emit heads scalars)

theorem program_length : program.length = 4 := by decide +kernel

theorem compiled_member (s : Schema Tower.Head) (hs : s ∈ inventory) : compiled s hs ∈ program :=
  List.mem_filterMap.mpr ⟨s,hs,compiled_eq s hs⟩

/-- Every substitution instance of an authored row fires in the same four-rule
program. Multiple applicable rows, if present, are observed as alternatives. -/
theorem run_instance (s : Schema Tower.Head) (hs : s ∈ inventory) (σ : Sub Tower.Head s.arity 0)
    (B : Executable.Builtins) :
    encoding.store (subst σ s.leftType, subst σ s.right) ∈
      Executable.successors B program (encoding.store (subst σ s.leftType, subst σ s.left)) := by
  apply List.mem_flatMap.mpr
  refine ⟨compiled s hs,compiled_member s hs,?_⟩
  have result := executes heads scalars s _ (compiled_eq s hs) B σ
  exact result.symm ▸ List.mem_singleton_self _

/-- A single fixed AddZero pattern handles every argument. -/
theorem add_zero (B : Executable.Builtins) (m : Tower.Tm 0) :
    (compiled addZero (.head _)).successors B (encoding.store (natTm,Programs.add zeroTm m)) =
      [encoding.store (natTm,m)] :=
  executes heads scalars addZero _ (compiled_eq _ _) B (fun _ => m)

theorem two_distinct_inputs (B : Executable.Builtins) :
    let run := (compiled addZero (.head _)).successors B
    run (encoding.store (natTm,Programs.add zeroTm zeroTm)) = [encoding.store (natTm,zeroTm)] ∧
    run (encoding.store (natTm,Programs.add zeroTm (succApp zeroTm))) = [encoding.store (natTm,succApp zeroTm)] ∧
    Programs.add zeroTm (zeroTm : Tower.Tm 0) ≠ Programs.add zeroTm (succApp zeroTm) :=
  ⟨add_zero B _,add_zero B _,by decide +kernel⟩

/-- AppendCons uses the very same structural lowering. Its checked instance
has source and target in the fibre of the source's displayed vector length. -/
theorem append_cons (B : Executable.Builtins) :
    let s := encoding.store (HostedAppend.type,HostedAppend.start)
    let t := encoding.store (HostedAppend.type,HostedAppend.finish)
    t ∈ Executable.successors B program s ∧
      FormationSensitive.Judgment Programs.rules .nil HostedAppend.start HostedAppend.type ∧
      FormationSensitive.Judgment Programs.rules .nil HostedAppend.finish HostedAppend.type :=
  ⟨run_instance cons (by simp [inventory]) HostedAppend.assignment B,HostedAppend.object_endpoints⟩

/-- A type term offered for an arithmetic argument still matches the raw
schema. The actual dependent checker refuses this input. -/
theorem sort_tag_alone (B : Executable.Builtins) :
    (compiled addZero (.head _)).successors B (encoding.store (natTm,Programs.add zeroTm natTm)) =
        [encoding.store (natTm,natTm)] ∧
      SourceRootSearch.typedEndpoints (Programs.add zeroTm natTm) = [] :=
  ⟨add_zero B _,by decide +kernel⟩

namespace Checked
open StructuralGuards

local instance : DecidableRel Programs.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred Programs.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (Programs.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel Programs.rules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel Programs.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

abbrev State := Tower.Tm 0 × Tower.Tm 0
abbrev frame : Tower.Ctx 0 := .nil

/-- Discover potential receipts from the encoded input. The caller supplies
neither a rule index nor a substitution; validation checks the requests. -/
def supply : Supply Programs.decoder inventory frame := fun _ row =>
  match encoding.read row with
  | some (_,s) => (SourceRootSearch.inferred s).map Prod.snd
  | none => []

def rules := StructuralGuards.program heads scalars inventory

def environment := provider (authorized heads scalars Programs.decoder inventory frame supply)

theorem rule_count : rules.length = 4 := by simp [rules,StructuralGuards.program,inventory]

theorem ranged (i : Fin inventory.length) :
    Executable.BoundBy [left heads scalars inventory[i]] (right heads scalars inventory[i]) := by
  have result := compiled_eq inventory[i] (List.getElem_mem _)
  unfold emit at result
  dsimp only at result
  split at result
  next h => exact h
  next => cases result

/-- A reference observation at the source level, used to read back the
fixed program's successful substitutions. -/
def targets (x : State) : List State :=
  (SourceRootSearch.inferred x.2).filterMap fun p =>
    if p.2.arguments.check Programs.decoder && input Programs.decoder inventory frame p.2 == x then
      some (output Programs.decoder inventory frame p.2)
    else none

theorem execution (x : State) (y : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr) :
    y ∈ Executable.successors environment rules (encoding.store x) ↔
       ∃ out ∈ targets x, encoding.store out = y := by
  rw [show y ∈ Executable.successors environment rules (encoding.store x) ↔ _ from
    program_exact heads scalars Programs.decoder inventory frame supply ranged (encoding.store x) y]
  have supplies (i : Nat) : supply i (encoding.store x) = (SourceRootSearch.inferred x.2).map Prod.snd := by
    simp [supply,encoding.read_store]
  constructor
  · rintro ⟨i,c,mem,_,ok,src,dst⟩
    rw [supplies] at mem
    obtain ⟨p,listed,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,List.mem_filterMap.mpr ⟨p,listed,by simp [ok,encoding.injective src]⟩,dst⟩
  · rintro ⟨out,mem,dst⟩
    obtain ⟨p,listed,checked⟩ := List.mem_filterMap.mp mem
    split at checked
    next h =>
      obtain ⟨ok,src⟩ := Bool.and_eq_true_iff.mp h
      have equal := beq_iff_eq.mp src
      cases checked
      refine ⟨p.2.index,p.2,?_,rfl,ok,congrArg encoding.store equal,dst⟩
      rw [supplies]
      exact List.mem_map_of_mem listed
    next => cases checked

theorem checked_append :
    encoding.store (HostedAppend.type,HostedAppend.finish) ∈ Executable.successors environment rules
      (encoding.store (HostedAppend.type,HostedAppend.start)) := by
  apply (execution _ _).mpr
  refine ⟨_,?_,rfl⟩
  have result : targets (HostedAppend.type,HostedAppend.start) = [(HostedAppend.type,HostedAppend.finish)] := by decide +kernel
  rw [result]; exact .head _

private theorem no_successor {x : State} (empty : targets x = []) :
    Executable.successors environment rules (encoding.store x) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row listed
  obtain ⟨_,hit,_⟩ := (execution x row).mp listed
  rw [empty] at hit
  cases hit

/-- The same installed rules serve both inputs, and refuse a type passed
as an addend or an incorrect displayed result type. -/
theorem controls :
    let add (n : Tower.Tm 0) := (natTm,Programs.add zeroTm n)
    let run (x : State) := Executable.successors environment rules (encoding.store x)
    encoding.store (natTm,zeroTm) ∈ run (add zeroTm) ∧
      encoding.store (natTm,succApp zeroTm) ∈ run (add (succApp zeroTm)) ∧
      run (add natTm) = [] ∧ run (vecApp natTm zeroTm,Programs.add zeroTm zeroTm) = [] := by
  dsimp only
  refine ⟨(execution _ _).mpr ⟨_,?_,rfl⟩,(execution _ _).mpr ⟨_,?_,rfl⟩,
    no_successor (by decide +kernel),no_successor (by decide +kernel)⟩
  · have result : targets (natTm,Programs.add zeroTm zeroTm) = [(natTm,zeroTm)] := by decide +kernel
    rw [result]; exact .head _
  · have result : targets (natTm,Programs.add zeroTm (succApp zeroTm)) = [(natTm,succApp zeroTm)] := by decide +kernel
    rw [result]; exact .head _

end Checked

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralClosedPrograms.NatVec
