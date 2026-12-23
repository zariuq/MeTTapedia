module

public import Mettapedia.GSLT.Compilation.Correctness.InterpretedPaths
public import Mettapedia.GSLT.Compilation.Correctness.TemplateMatches
public import Mettapedia.GSLT.Core.FilteredEventLocalization

/-!
# Substituting nonempty histories for authored firings

An image can be partial. At a selected occurrence it either fails or
returns an ordered path of actual program events between the interpreted
terms. Each occurrence in a composite is substituted independently.
The intermediate state is shared by the two adjacent paths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open Interpretations (Object executed replayed send)
open Structural (Event)
open Relation (TransGen)
open CollectionSelections.Descent.Alignment.Templates
open Signature (naturalAction)
open Control.SyntaxAction.Occurrences (pull)

abbrev State (A : Stage) := (Interpretations.emitted.obj ⟨A⟩).theory.Term

abbrev Trace (A : Stage) (x y : State A) := executed.Local ⟨A⟩ x y
abbrev Firing (A : Stage) := Interpretations.Evidence Event.program ⟨A⟩
abbrev Edge (A : Stage) (x y : State A) (e : Firing A) :=
  (executed.site ⟨A⟩).Event e x y

abbrev Block (A : Stage) (x y : State A) :=
  {p : Trace A x y // 0 < p.pathLength _}

variable {A B C : Stage} {x y z : State A}

def single (e : Firing A) (ends : (e.val.start,e.val.finish) = (x,y)) : Block A x y :=
  ⟨.cons (site := e) (middle := y) (show Edge A x y e from ⟨ends⟩) (.nil y),by exact Nat.zero_lt_succ _⟩

def join (p : Block A x y) (q : Block A y z) : Block A x z :=
  ⟨p.val.append _ q.val,by rw [EventPath.pathLength_append]; exact Nat.add_pos_left p.property _⟩

theorem erase (p : Block A x y) : TransGen A.execution.Step x y := by
  obtain ⟨t,positive⟩ := p
  induction t with
  | nil => exact absurd positive (Nat.lt_irrefl _)
  | @cons a b c e h t ih =>
    have step := (executed.site ⟨A⟩).sound h
    cases t with
    | nil => exact .single step
    | cons => exact .head step (ih (Nat.add_pos_left (by decide) _))

theorem inhabited :
    Nonempty (Block A x y) ↔ TransGen A.execution.Step x y := by
  refine ⟨fun ⟨p⟩ => erase p,?_⟩
  intro h
  induction h with
  | single h =>
    obtain ⟨e,ends⟩ := (executed.covers ⟨A⟩ _ _).mpr h
    exact ⟨single e ends⟩
  | tail _ step ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨e,ends⟩ := (executed.covers ⟨A⟩ _ _).mpr step
    exact ⟨join p (single e ends)⟩

theorem record (p : Block A x y) : Nonempty (PositivePaths.Record A x y) :=
  ((PositivePaths.records A).erases_iff x y).mpr
    (TransGen.mono (fun _ _ => (A.fires_iff _ _).mp) _ _ (erase p))

/-- The selected proof can be rooted at an installed declaration with
any number of checked premises. Both external conversions are reflexive. -/
def root (x : Pattern) (w : Witness) (y : Pattern) : Event :=
  ⟨x,x,[],⟨[],x,w,y⟩,y,y,0,0⟩

theorem root_program {w : Witness} (ok : StepValid A.provider A.definition x w y) :
    Event.program A (root x w y) := by
  have firing : Event.declared A x w y := by
    unfold Event.declared
    cases A.reading with
    | presentation => exact ok
    | equational => exact stepValid_equational_of_presentation _ _ ok
  exact (Event.check_iff _ _).mpr ⟨rfl,.root firing,rfl⟩

def issue (A : Stage) (x : Pattern) (w : Witness) (y : Pattern) : Option (Block A x y) :=
  if h : checkStep A.provider A.definition x w = some y then
    some (single ⟨_,root_program ((checkStep_eq_some_iff _ _ _).mp h)⟩ rfl)
  else none

theorem issue_iff (A : Stage) (x : Pattern) (w : Witness) (y : Pattern) :
    (issue A x w y).isSome ↔ StepValid A.provider A.definition x w y := by
  rw [← checkStep_eq_some_iff]
  unfold issue
  split <;> simp_all

/-- An interpretation can choose a block separately at every occurrence,
including two occurrences of the very same rule. -/
abbrev Action (A B : Stage) (f : State A → State B) :=
  ∀ {x y : State A} (e : Firing A), Edge A x y e → Option (Block B (f x) (f y))

namespace Action

variable {f : State A → State B} {g : State B → State C}

def walk (u : Action A B f) :
    {x y : State A} → Trace A x y → Option (Trace B (f x) (f y))
  | _,_,.nil _ => some (.nil _)
  | _,_,.cons (site := e) h rest =>
    (u e h).bind fun first => (walk u rest).map fun last => first.val.append _ last

theorem walk_append (u : Action A B f) (p : Trace A x y) (q : Trace A y z) :
    walk u (p.append _ q) =
      (walk u p).bind fun left => (walk u q).map fun right => left.append _ right := by
  induction p with
  | nil => cases hq : walk u q <;> simp [walk,hq]
  | @cons _ _ _ e h t ih =>
    rw [EventPath.append,walk,walk,ih]
    cases u e h <;> cases walk u t <;> cases walk u q <;> simp

theorem grows (u : Action A B f) {p : Trace A x y} {q : Trace B (f x) (f y)}
    (found : walk u p = some q) : p.pathLength _ ≤ q.pathLength _ := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons h t ih =>
    rw [walk] at found
    obtain ⟨head,_,tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest,hit,rfl⟩ := Option.map_eq_some_iff.mp tail
    rw [EventPath.pathLength_append,EventPath.pathLength]
    exact Nat.add_le_add head.property (ih hit)

def carry (u : Action A B f) (p : Block A x y) : Option (Block B (f x) (f y)) :=
  (walk u p.val).pmap (fun q h => ⟨q,lt_of_lt_of_le p.property (grows u h)⟩) (fun _ h => h)

theorem carry_val (u : Action A B f) (p : Block A x y) :
    (carry u p).map Subtype.val = walk u p.val := by
  unfold carry
  rw [Option.map_pmap]
  erw [Option.pmap_eq_map _ id,Option.map_id]
  rfl

def identity (A : Stage) : Action A A id :=
  fun e h => some (single e h.down)

def compose (u : Action A B f) (v : Action B C g) : Action A C (g ∘ f) :=
  fun e h => (u e h).bind (carry v)

theorem walk_id (p : Trace A x y) : walk (identity A) p = some p := by
  induction p with
  | nil => rfl
  | cons h t ih => rw [walk,ih]; rfl

theorem walk_comp (u : Action A B f) (v : Action B C g) (p : Trace A x y) :
    walk (compose u v) p = (walk u p).bind (walk v) := by
  induction p with
  | nil => rfl
  | @cons _ _ _ e h t ih =>
    rw [walk,walk,ih]
    simp only [compose,Option.bind_assoc,Option.bind_map]
    cases first : u e h with
    | none => rfl
    | some a =>
      cases rest : walk u t with
      | none => simp
      | some b =>
        simp only [Option.bind_some,Function.comp_apply]
        rw [walk_append,← carry_val v a,Option.bind_map]
        rfl

/-- Every checked strict arrow gives singleton blocks, including
defined maps with conversions at the outside of an event. -/
def strict {X Y : Object} (a : X ⟶ Y) : Action X.stage Y.stage a.val.term :=
  fun e h => some (single (send replayed a e)
    ((Interpretations.boundaries replayed a e).trans
      (congrArg (Prod.map a.val.term a.val.term) h.down)))

theorem walk_comp_iff (u : Action A B f) (v : Action B C g)
    (p : Trace A x y) (r : Trace C (g (f x)) (g (f y))) :
    walk (compose u v) p = some r ↔
      ∃ q, walk u p = some q ∧ walk v q = some r := by
  rw [walk_comp,Option.bind_eq_some_iff]

theorem walk_assoc {D : Stage} {h : State C → State D}
    (u : Action A B f) (v : Action B C g) (w : Action C D h) (p : Trace A x y) :
    walk (compose (compose u v) w) p = walk (compose u (compose v w)) p := by
  simp only [walk_comp,Option.bind_assoc]
  rfl

theorem empty_fails (p : Block A x y) :
    walk (A := A) (B := B) (f := f) (fun _ _ => none) p.val = none := by
  obtain ⟨t,pos⟩ := p
  cases t with
  | nil => exact absurd pos (Nat.lt_irrefl _)
  | cons => rfl

theorem strict_walk {X Y : Object} (a : X ⟶ Y)
    {r t : State X.stage} (p : Trace X.stage r t) :
    walk (strict a) p = some (executed.changeStage a p) := by
  induction p with
  | nil => rfl
  | cons h t ih => erw [walk.eq_2,ih]; rfl

/-- Each child of a receiving table is the entire singleton block obtained
from the source occurrence at the inferred address. -/
theorem listed {X Y : Object} (a : X ⟶ Y) {p q : Pattern} {d : Events.Table X p q}
    {v : Events.Table Y (a.val.term p) (a.val.term q)} (found : v ∈ Events.list p q a d)
    (i : Control.SyntaxAction.Occurrences.Positions (a.val.term p)) :
    let e := d.child (pull (naturalAction a.property) p i)
    ∃ b, strict a e (show Edge X.stage e.val.start e.val.finish e from ⟨rfl⟩) = some b ∧
      b.val.sites _ = [v.child i] := by
  have eq := (Events.projects_iff ..).mp (((Events.list_iff ..).mp found).2 i)
  refine ⟨_,rfl,?_⟩
  rw [← eq]
  rfl

end Action

/-- Stabilizing a history leaves its entire list of firing classes
unchanged. This uses strict occurrence transport on the growth maps. -/
theorem refine_stage (X : IndDiagram Object) {i j : X.I} (u : i ⟶ j)
    {a b : State (X.F.obj i).stage} (p : Block (X.F.obj i).stage a b) :
    ∃ q, Action.walk (Action.strict (X.F.map u)) p.val = some q ∧
      0 < q.pathLength _ ∧
      (q.sites _).map (executed.atStage X j) = (p.val.sites _).map (executed.atStage X i) := by
  have hit := Action.strict_walk (X.F.map u) p.val
  exact ⟨_,hit,lt_of_lt_of_le p.property (Action.grows _ hit),executed.chronological X u _⟩

#print axioms Action.listed
#print axioms refine_stage

#print axioms inhabited
#print axioms Action.walk_comp

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived
