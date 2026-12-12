module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStoredApplication
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingPrefixScopes
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingPatternDecides

/-!
# Original clause openings for two-way PeTTa applications

The live equation word consists of private installed clauses followed by
visible public definitions. It is not a word of unique values. The ordinal
of a matching attempt supplies its variable scope; its location in the
original presentation supplies its origin. These are different indices.

Forgetting the origin and use metadata recovers the existing two-way
selector, including clashing and exhausted attempts. The annotations do
not impose an execution order or a storage representation on a guest.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst atomFreeVars)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Equation Program)
open Unifying (Answer Configuration Control Unified Transition rename unifyArguments freshName)

inductive Location where
  | installed (index : Nat)
  | stored (index : Nat)
  deriving DecidableEq, Repr

structure Occurrence where
  location : Location
  schema : Equation

structure View where
  atoms : List Atom
  installed : List Equation

def View.entries (v : View) : List Occurrence :=
  (v.installed.zipIdx.map fun (eq,i) => ⟨.installed i,eq⟩) ++
  (PeTTaStoredApplication.declarations v.atoms).map fun (i,eq) => ⟨.stored i,eq⟩

private theorem raw_declarations (atoms : List Atom) (offset : Nat) :
    (PeTTaStoredApplication.declarations atoms offset).map Prod.snd =
      atoms.filterMap LiveEquations.equationOfRow := by
  induction atoms generalizing offset with
  | nil => rfl
  | cons a rest ih =>
    simp only [PeTTaStoredApplication.declarations, List.zipIdx_cons, List.filterMap_cons]
    have read : PeTTaPresentation.readEquation a = LiveEquations.equationOfRow a :=
      PeTTaPresentation.readEquation_shape a
    rw [read]
    cases LiveEquations.equationOfRow a <;>
      simpa [PeTTaStoredApplication.declarations] using ih (offset + 1)

def View.at (state : Effects.State) (installed : List Equation) : View := ⟨state.core,installed⟩

theorem view_exact (state : Effects.State) (installed : List Equation) :
    ((View.at state installed).entries.map Occurrence.schema) = Unifying.codeEquations state installed := by
  simp [View.entries, View.at, Unifying.codeEquations, LiveEquations.liveEquations,
    List.map_map, Function.comp_def, raw_declarations]

/-- Every location is relative to the original view and its facet.
A public declaration at slot zero is not installed code at slot zero. -/
theorem stored_at {v : View} {o : Occurrence} (visible : o ∈ v.entries) :
    match o.location with
    | .installed i => v.installed[i]? = some o.schema
    | .stored i => ∃ a, v.atoms[i]? = some a ∧ PeTTaPresentation.readEquation a = some o.schema := by
  rcases List.mem_append.mp visible with local_ | public_
  · obtain ⟨⟨eq,i⟩,at_,rfl⟩ := List.mem_map.mp local_
    exact List.mem_zipIdx_iff_getElem?.mp at_
  · obtain ⟨⟨i,eq⟩,at_,rfl⟩ := List.mem_map.mp public_
    exact (PeTTaStoredApplication.slot_iff ..).mp at_

def View.candidates (v : View) (head : String) (arity : Nat) : List Occurrence :=
  v.entries.filter (fun o => o.schema.head == head && o.schema.arguments.length == arity)

theorem candidates_exact (state : Effects.State) (installed : List Equation) (head : String) (arity : Nat) :
    ((View.at state installed).candidates head arity).map Occurrence.schema =
      Unifying.candidates (Unifying.codeEquations state installed) head arity := by
  unfold View.candidates Unifying.candidates
  rw [← view_exact, List.filter_map]
  rfl

structure Opening where
  occurrence : Occurrence
  use : Nat
  bindings : Subst

def Opening.control (x : Opening) : Control := .evaluate x.bindings (rename x.use x.occurrence.schema.body)

/-- Outer absence is solver exhaustion. Inner absence is a real clash.
A solver may return the same answer syntax from different openings. -/
def attempt (bindings : Subst) (values : List Atom) (candidate : Occurrence × Nat) :
    Option (Option Opening) :=
  match unifyArguments bindings (candidate.1.schema.arguments.map (rename candidate.2)) values with
  | .ok bound => some (some ⟨candidate.1,candidate.2,bound⟩)
  | .clash => some none
  | .exhausted => none

def select (bindings : Subst) (values : List Atom) (use : Nat) (slots : List Occurrence) :
    Option (List Opening) :=
  ((slots.zipIdx use).mapM (attempt bindings values)).map (List.filterMap id)

theorem undecided_exact (bindings : Subst) (values : List Atom) (use : Nat) (slots : List Occurrence) :
    select bindings values use slots = none ↔
      ∃ s ∈ slots.zipIdx use, unifyArguments bindings (s.1.schema.arguments.map (rename s.2)) values = .exhausted := by
  rw [select, Option.map_eq_none_iff, List.mapM_eq_none_iff]
  apply exists_congr
  intro s
  cases h : unifyArguments bindings (s.1.schema.arguments.map (rename s.2)) values <;> simp [attempt,h]

/-- Independent observational check: the existing unifier selects the
same controls, in the same order, not just an equal set of bodies. -/
theorem select_exact (bindings : Subst) (values : List Atom) (use : Nat) (slots : List Occurrence) :
    (select bindings values use slots).map (List.map Opening.control) =
      Unifying.selections bindings values use (slots.map Occurrence.schema) := by
  induction slots generalizing use with
  | nil => rfl
  | cons s rest ih =>
    simp only [select, List.zipIdx_cons, List.mapM_cons, List.map_cons, Unifying.selections] at ih ⊢
    rw [← ih]
    cases h : unifyArguments bindings (s.schema.arguments.map (rename use)) values <;>
      cases (rest.zipIdx (use+1)).mapM (attempt bindings values) <;>
      simp [attempt,h,Opening.control,Option.bind_eq_bind]

private theorem paired {A B : Type} {R : A → B → Prop} {as : List A} {bs : List B}
    (aligned : List.Forall₂ R as bs) {b : B} (mem : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction aligned with
  | nil => simp at mem
  | cons h tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,List.mem_cons_self ..,h⟩
    · obtain ⟨x,hx,known⟩ := ih later
      exact ⟨x,List.mem_cons_of_mem _ hx,known⟩

/-- Infer the attempted rank (including rejected alternatives) and the
original exact unifier from the captured offer. The reached catalogue
does not occur in this statement. -/
theorem original {bindings values use slots xs} {x : Opening}
    (selected : select bindings values use slots = some xs) (present : x ∈ xs) :
    (x.occurrence,x.use) ∈ slots.zipIdx use ∧
      unifyArguments bindings (x.occurrence.schema.arguments.map (rename x.use)) values = .ok x.bindings := by
  obtain ⟨all_,computed,rfl⟩ := Option.map_eq_some_iff.mp selected
  obtain ⟨candidate,member,one⟩ := paired (List.mapM_eq_some_iff_forall₂.mp computed)
    (show some x ∈ all_ from by simpa using List.mem_filterMap.mp present)
  cases h : unifyArguments bindings (candidate.1.schema.arguments.map (rename candidate.2)) values
  · have eq : (⟨candidate.1,candidate.2,‹Subst›⟩ : Opening) = x := by simpa [attempt,h] using one
    subst x
    exact ⟨member,h⟩
  · simp [attempt,h] at one
  · simp [attempt,h] at one

theorem use_range {bindings values use slots xs} {x : Opening}
    (selected : select bindings values use slots = some xs) (present : x ∈ xs) :
    use ≤ x.use ∧ x.use < use+slots.length :=
  let info := List.mem_zipIdx (original selected present).1
  ⟨info.1,info.2.1⟩

/-- This packet's frame extends the entry bindings. That guarantee is
branch-local: it does not order the frames of different alternatives. -/
theorem branch_refines {initial bindings values use slots xs} {x : Opening}
    (selected : select bindings values use slots = some xs) (present : x ∈ xs)
    (good : Unifying.BindingRefines initial bindings) :
    Unifying.BindingRefines initial x.bindings := by
  have ran := select_exact bindings values use slots
  rw [selected] at ran
  simpa only [Opening.control, Unifying.ControlRefines] using
    Unifying.selections_refines good values use _ _ ran.symm _ (List.mem_map_of_mem present)

/-- In a valid idempotent frame the original argument solver decides
every candidate. Running out of *evaluation* fuel remains possible. -/
theorem ready_complete {bindings values use slots} (valid : Unifying.Idempotent bindings) :
    ∃ xs, select bindings values use slots = some xs := by
  cases h : select bindings values use slots with
  | none =>
    obtain ⟨s,_,exhausted⟩ := (undecided_exact ..).mp h
    exact (Unifying.unifyArguments_decides bindings _ values valid exhausted).elim
  | some xs => exact ⟨xs,rfl⟩

/-- An empty completed selection can certify clashes, not an
unperformed or undecided attempt. -/
theorem empty_selection_exact (bindings : Subst) (values : List Atom) (use : Nat) (slots : List Occurrence) :
    select bindings values use slots = some [] ↔
      ∀ s ∈ slots.zipIdx use, unifyArguments bindings (s.1.schema.arguments.map (rename s.2)) values = .clash := by
  constructor
  · intro no s mem
    obtain ⟨replies, computed, noHits⟩ := Option.map_eq_some_iff.mp no
    obtain ⟨reply, at_, checked⟩ := paired (List.mapM_eq_some_iff_forall₂.mp computed).flip mem
    have empty : reply = none := (List.filterMap_eq_nil_iff.mp noHits) _ at_
    cases result : unifyArguments bindings (s.1.schema.arguments.map (rename s.2)) values <;>
      simp [attempt,result,empty] at checked ⊢
  · intro all_
    have available : ∀ s ∈ slots.zipIdx use, ∃ r, attempt bindings values s = some r := by
      intro s mem
      exact ⟨none,by simp [attempt,all_ s mem]⟩
    obtain ⟨replies, computed⟩ := List.exists_mapM_eq_some_iff.mpr available
    apply Option.map_eq_some_iff.mpr
    refine ⟨replies,computed,List.filterMap_eq_nil_iff.mpr ?_⟩
    intro reply member
    obtain ⟨s,mem,checked⟩ := paired (List.mapM_eq_some_iff_forall₂.mp computed) member
    simpa [attempt, all_ s mem, eq_comm] using checked

/-- Within one entry, the activation use determines the exact
occurrence and frame, not merely an alpha-equal returned body. -/
theorem unique_ticket {bindings values use slots xs} {x y : Opening}
    (selected : select bindings values use slots = some xs)
    (left : x ∈ xs) (right : y ∈ xs) (same : x.use=y.use) : x=y := by
  obtain ⟨ox,bx⟩ := original selected left
  obtain ⟨oy,by_⟩ := original selected right
  have atSlot {a : Opening} (mem : (a.occurrence,a.use) ∈ slots.zipIdx use) :
      slots[a.use-use]? = some a.occurrence := by
    obtain ⟨lo,hi,place⟩ := List.mem_zipIdx mem
    exact List.getElem?_eq_some_iff.mpr ⟨by omega,place.symm⟩
  have hx := atSlot ox
  rw [same] at hx
  have origin := Option.some.inj (hx.symm.trans (atSlot oy))
  rw [same, origin] at bx
  have frame := Unified.ok.inj (bx.symm.trans by_)
  cases x
  cases y
  cases same
  cases origin
  cases frame
  rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins
