module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundProgram
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundProgram
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.CorpusSteps
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.CorpusSteps
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Mathlib.Data.Multiset.Defs
/-! # Executable Transform replay of the authored AppendCons row

Append a one-element vector of naturals to the empty vector.
The target exposes the recursive call before it reduces. Substituting
a natural number for the second vector fails in the argument checker,
even when the other evidence is copied from the accepted receipt.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.HostedAppend

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions
open CorpusSteps.Append (cons)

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

abbrev eqs : List (Schema Tower.Head) := []
abbrev rows := [cons]

/-- De Bruijn order is ys, tail, x, k, m, A. -/
def assignment : Sub Tower.Head 6 0
  | i => match i.val with
    | 0 | 1 => vnilApp natTm
    | 2 | 3 | 4 => zeroTm
    | _ => natTm

def type := subst assignment cons.leftType

def start : Tower.Tm 0 := Programs.append natTm (succApp zeroTm) zeroTm
  (vconsApp natTm zeroTm zeroTm (vnilApp natTm)) (vnilApp natTm)
def finish : Tower.Tm 0 := vconsApp natTm (Programs.add zeroTm zeroTm) zeroTm
  (Programs.append natTm zeroTm zeroTm (vnilApp natTm) (vnilApp natTm))

abbrev Certificate := Receipts.Instance Programs.decoder rows (.nil : Tower.Ctx 0)
abbrev Move := Receipts.Move Programs.decoder eqs rows (.nil : Tower.Ctx 0)

def proposed : Option Certificate :=
  Hosting.propose Programs.decoder rows type Programs.choices 96 0 assignment

def moves (supply : Option Certificate) : List Move := supply.toList.map (Hosting.rootMove Programs.decoder)
def next (supply : Option Certificate) :=
  Hosting.frontier (Receipts.Move.endpoints Programs.decoder type) (moves supply)

theorem evaluated : next proposed start = [finish] := by decide +kernel

/-- Copy both proofs, changing only the proposed value of ys. -/
def forged (c : Certificate) : Certificate := by
  refine ⟨c.index, (fun i => if i.val = 0 then zeroTm else c.assignment i), ?_, c.conversion⟩
  exact ⟨c.arguments.context,c.arguments.arguments⟩

theorem wrong_argument_rejected :
    (proposed.map forged).bind (Receipts.Instance.endpoints Programs.decoder type) = none := by decide +kernel

def encoding := Hosting.termEncoding
  (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec.WithScalars.towerHeadCodec
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PatternCodec.binaryScalars) 0
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PatternCodec.binaryScalars

theorem transform_emits :
    encoding.store finish ∈ Executable.successors (builtins encoding (next proposed)) [schema] (encoding.store start) := by
  apply (mem_successors ..).mpr
  exact ⟨finish,by rw [evaluated]; exact .head _,rfl⟩

theorem displayed_formed : Formed Programs.rules (.nil : Tower.Ctx 0) type := by
  have holds : (FormationSensitiveElaboration.elaborate Programs.rules Programs.decoder Programs.choices
      96 (.nil : Tower.Ctx 0) type (sortTm elementLevel)).isSome = true := by decide +kernel
  obtain ⟨s,h⟩ := Option.isSome_iff_exists.mp holds
  exact ⟨_, .sort _, FormationSensitiveElaboration.elaborate_sound _ _ _ _ _ _ _ s h⟩

theorem source_move :
    (modulo Programs.rules {e | e ∈ eqs} {r | r ∈ rows} (.nil : Tower.Ctx 0) type).Step start finish :=
  (Hosting.hosted_step_iff Programs.decoder eqs rows type encoding
    FormationSensitive.ContextFormation.nil start finish).mpr ⟨moves proposed, transform_emits⟩

theorem object_endpoints : FormationSensitive.Judgment Programs.rules .nil start type ∧
    FormationSensitive.Judgment Programs.rules .nil finish type := by
  apply step_preserves Programs.rules {e | e ∈ eqs} {r | r ∈ rows} .nil type _ _ displayed_formed source_move
  · intro _ member; cases member
  · intro s member; obtain rfl := List.mem_singleton.mp member; exact CorpusSteps.Append.cons_qualified

theorem object_move :
    (fiber Programs.rules {e | e ∈ eqs} {r | r ∈ rows} (.nil : Tower.Ctx 0) type).Step
      ⟨start,object_endpoints.1⟩ ⟨finish,object_endpoints.2⟩ := source_move

/-- Precheck the receipt once and publish a program consisting of one
literal Transform rule. Its executable successor is independent of all
external relation providers. -/
def program := GroundProgram.emit encoding (Receipts.Move.endpoints Programs.decoder type) (moves proposed)

theorem ground_execution (B : Executable.Builtins) :
    Executable.successors B program (encoding.store start) = [encoding.store finish] := by
  rw [program, GroundProgram.same_successors, ← next, evaluated]
  rfl

theorem rejected_emits_nothing :
    GroundProgram.emit encoding (Receipts.Move.endpoints Programs.decoder type)
      (moves (proposed.map forged)) = [] := by
  cases h : proposed with
  | none => rfl
  | some certificate =>
    have refused := wrong_argument_rejected
    simp only [h, Option.map_some, Option.bind_some] at refused
    simp [moves,GroundProgram.emit,Hosting.rootMove,Receipts.Move.endpoints,Receipts.Equation.read,refused]

namespace Addition
open CorpusSteps.Append (addZero)
abbrev decls := [addZero]
abbrev RuleReceipt := Receipts.Move Programs.decoder eqs decls (.nil : Tower.Ctx 0)

def last : Tower.Tm 0 := succApp zeroTm
def mid : Tower.Tm 0 := Programs.add zeroTm last
def first : Tower.Tm 0 := Programs.add zeroTm mid

def pool : List RuleReceipt := [mid,last].filterMap fun m => do
  let proposal ← Hosting.propose Programs.decoder decls (Γ := .nil) natTm Programs.choices 96 0 (fun _ => m)
  return Hosting.rootMove Programs.decoder proposal

def advance := Hosting.frontier (Receipts.Move.endpoints Programs.decoder natTm) pool
def emitted := GroundProgram.emit encoding (Receipts.Move.endpoints Programs.decoder natTm) pool

theorem checked_chain : advance first = [mid] ∧ advance mid = [last] ∧ advance last = [] := by decide +kernel

/-- The same finite program checks two consecutive moves and the end of
this particular receipt list. -/
theorem two_ground_moves (B : Executable.Builtins) :
    Executable.successors B emitted (encoding.store first) = [encoding.store mid] ∧
    Executable.successors B emitted (encoding.store mid) = [encoding.store last] ∧
    Executable.successors B emitted (encoding.store last) = [] := by
  have one (x : Tower.Tm 0) : Executable.successors B emitted (encoding.store x) = (advance x).map encoding.store :=
    GroundProgram.same_successors _ _ _ _ _
  rw [one first, one mid, one last, checked_chain.1, checked_chain.2.1, checked_chain.2.2]
  exact ⟨rfl,rfl,rfl⟩

end Addition

end Mettapedia.GSLT.LanguageDef.DependentSignatures.HostedAppend
