module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenTypeGuard
public import Mettapedia.Languages.MeTTa.PeTTa.StableIntrinsicTypeQuery
public import Mettapedia.Logic.LP.FiniteUnificationBoundary
public import Mettapedia.Logic.LP.FiniteNameFloor
public import Mettapedia.Logic.LP.StructuralTestRenaming

/-! Shared data of the PeTTa type-query judgments: constraint frames,
fresh activation, and the domain obligations fixed before the range is
constrained. Neither ordered search presentation owns these operations. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming (rename)
open IntrinsicTypeFacts (signature TypeTerm named)
open MainlineOpenTypeGuard (Annotation Bindings)
open FiniteUnificationBoundary (Delay Equations)
open IndependentTypeOutput (row)

inductive Issue where
  | depthLimit (subject wanted : TypeTerm)
  | unification (reason : Delay)
  | openArrowSpine (declaration : Nat)

structure Frame where
  equations : Equations signature
  bindings : Bindings
  nextName : Nat

def Frame.read (frame : Frame) (term : TypeTerm) : TypeTerm := frame.bindings.applyTerm term

def Frame.start (live : List TypeTerm) (subject wanted : TypeTerm) : Frame :=
  ⟨[], Subst.id signature, FiniteNameFloor.floor (σ := signature) id (subject :: wanted :: live)⟩

def Frame.fresh (frame : Frame) : TypeTerm × Frame :=
  (.var frame.nextName, {frame with nextName := frame.nextName + 1})

def Frame.freshRow (frame : Frame) (arity : Nat) : List TypeTerm × Frame :=
  ((List.range arity).map (fun place => .var (frame.nextName + place)),
    {frame with nextName := frame.nextName + arity})

structure ArrowFields where
  domains : List TypeTerm
  result : TypeTerm
  allocated : Frame

def Frame.freshArrow (frame : Frame) (arity : Nat) : ArrowFields :=
  let args := frame.freshRow arity
  let result := args.2.fresh
  ⟨args.1, result.1, result.2⟩

def ArrowFields.scheme (fields : ArrowFields) : TypeTerm :=
  row (named "->" :: (fields.domains ++ [fields.result]))

theorem fresh_arrow_has_requested_arity (frame : Frame) (arity : Nat) : (frame.freshArrow arity).domains.length = arity := by
  simp [Frame.freshArrow, Frame.freshRow]

def Frame.activate (frame : Frame) (fact : Annotation) : Annotation × Frame :=
  let shift := rename (σ := signature) (fun name => frame.nextName + name)
  let span := FiniteNameFloor.floor (σ := signature) id [fact.subject, fact.type]
  (⟨fact.occurrence, shift fact.subject, shift fact.type⟩, {frame with nextName := frame.nextName + span})

theorem entry_names_are_reserved (live : List TypeTerm) (subject wanted term : TypeTerm) {name : Nat}
    («given» : term ∈ subject :: wanted :: live) (present : name ∈ term.freeVars) :
    name < (Frame.start live subject wanted).nextName :=
  FiniteNameFloor.below (σ := signature) (coordinate := id) «given» present

theorem activated_field_names_are_private (frame : Frame) (fact : Annotation) (field : TypeTerm) (name : Nat)
    (belongs : field ∈ [fact.subject, fact.type])
    (present : name ∈ (rename (σ := signature) (fun old => frame.nextName + old) field).freeVars) :
    frame.nextName ≤ name ∧ name < (frame.activate fact).2.nextName := by
  obtain ⟨original, included, located⟩ :=
    (StructuralTestRenaming.mem_freeVars_rename (σ := signature)).mp present
  have bound := FiniteNameFloor.below (σ := signature) (coordinate := id) belongs included
  change original < FiniteNameFloor.floor (σ := signature) id [fact.subject, fact.type] at bound
  change name = frame.nextName + original at located
  change frame.nextName ≤ name ∧ name < frame.nextName +
    FiniteNameFloor.floor (σ := signature) id [fact.subject, fact.type]
  rw [located]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left bound _⟩

theorem activated_head_names_are_private (frame : Frame) (fact : Annotation) (name : Nat)
    (present : name ∈ (frame.activate fact).1.subject.freeVars) :
    frame.nextName ≤ name ∧ name < (frame.activate fact).2.nextName :=
  activated_field_names_are_private frame fact fact.subject name List.mem_cons_self present

theorem activated_type_names_are_private (frame : Frame) (fact : Annotation) (name : Nat)
    (present : name ∈ (frame.activate fact).1.type.freeVars) :
    frame.nextName ≤ name ∧ name < (frame.activate fact).2.nextName :=
  activated_field_names_are_private frame fact fact.type name (List.mem_cons_of_mem _ List.mem_cons_self) present

def domainsBeforeRange (frame : Frame) (actual domains : List TypeTerm) : List (TypeTerm × TypeTerm) :=
  StableIntrinsicTypeQuery.checkedArguments actual (domains.map frame.read)

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
