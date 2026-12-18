module

public import Mettapedia.GSLT.Compilation.Correctness.VisitHistories
public import Mettapedia.GSLT.Compilation.Correctness.VisitFrames

/-!
# Retained occurrences in a set presentation

Given a sort-preserving root contraction, keep either copy in a
two-element presentation and adjoin the contractum. Both choices
have the same endpoints. Their addresses distinguish them even if
later arrows identify the redex and contractum.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Event.Controls

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType ElementsHaveType)
open Mettapedia.GSLT.Control (SortedSelection)
open IndexedOperational (EventSpan)

variable {A : Stage} (p : A.Visit) (ok : p.observed)
  (same : p.question.output = p.question.input)

abbrev Members (xs : List Pattern) :=
  ElementsHaveType A.definition p.question.free p.question.ambient xs p.question.input

include ok same in
theorem typed :
    HasType A.definition p.question.free p.question.ambient p.before p.question.input ∧
    HasType A.definition p.question.free p.question.ambient p.after p.question.input := by
  obtain ⟨k,ready⟩ := p.eventually ok
  obtain ⟨left,right⟩ := (p.checked (ready k le_rfl)).2.2.2
  exact ⟨left,same ▸ right⟩

def keep {xs : List Pattern} (well : Members p xs) (i : Nat) (atIndex : xs[i]? = some p.before) :
    emitted.obj (installed A) := by
  let t := TypeExpr.collection .hashSet p.question.input
  let j : ContextualReduction.Judgment := ⟨p.question.free,p.question.ambient,t,t⟩
  let d : Label (installed A) := ⟨p.question,p.proof,⟨p.sites,SymbolMap.operational p ok⟩⟩
  let e : Event (installed A) := ⟨j,.collection .hashSet xs none,[.keep i],
    ⟨[],p.before,d,p.after⟩,.collection .hashSet (p.after :: xs) none⟩
  refine ⟨e,(replay_iff e).mpr ?_⟩
  apply SortedSelection.keep (j := p.question) (x := p.before) _ atIndex (.root ⟨rfl,ok⟩)
  refine ⟨p.question.input,p.question.input,⟨well,.inl rfl⟩,
    ⟨.cons (typed p ok same).2 well,.inl rfl⟩,?_⟩
  change p.question = {p.question with output := p.question.input}
  exact congrArg (fun t => {p.question with output := t}) same

def duplicated (i : Fin 2) : emitted.obj (installed A) :=
  let x := (typed p ok same).1
  keep p ok same (xs := [p.before,p.before]) (.cons x (.cons x (.nil _ _))) i
    (by fin_cases i <;> rfl)

def again : emitted.obj (installed A) :=
  let x := (typed p ok same).1
  let y := (typed p ok same).2
  keep p ok same (xs := [p.after,p.before,p.before]) (.cons y (.cons x (.cons x (.nil _ _)))) 1 rfl

abbrev initial := (programSpan.endpoints (installed A) (duplicated p ok same 0)).1
abbrev final := (programSpan.endpoints (installed A) (again p ok same)).2

def pair (i : Fin 2) : Local (A := installed A) (initial p ok same) (final p ok same) :=
  .cons (site := duplicated p ok same i)
    (middle := (programSpan.endpoints (installed A) (again p ok same)).1)
    ⟨rfl⟩ (.cons (site := again p ok same) ⟨rfl⟩ (.nil _))

noncomputable section

abbrev stages (A : Stage) : IndDiagram System := ⟨ℕ,(Functor.const ℕ).obj (installed A)⟩

def path (i : Fin 2) := submitHistory (stages A) 0 (pair p ok same i)

variable {Y : IndDiagram System} (f : (stages A).value ⟶ Y.value)

/-- The two steps use the same root proof and its entire formation list.
The address of the first step remains observable in every receiver. -/
theorem order (i : Fin 2) :
    location.sequence Y (programSpan.carryPath f (path p ok same i)) =
      [([.keep i],[],p.sites.length),([.keep 1],[],p.sites.length)] := by
  erw [chronological,EventSpan.Observation.sequence,path,submit_sites]
  change [location.read (stages A) (programSpan.atStage (stages A) 0 (duplicated p ok same i)),
    location.read (stages A) (programSpan.atStage (stages A) 0 (again p ok same))] = _
  erw [location.read_at,location.read_at]
  rfl

theorem distinct :
    programSpan.carryPath f (path p ok same 0) ≠ programSpan.carryPath f (path p ok same 1) := by
  intro eq
  have seen := congrArg (location.sequence Y) eq
  rw [order,order] at seen
  cases seen

private def width (s : State) : ℕ :=
  match s.term with
  | .collection _ xs _ => xs.length
  | _ => 0

theorem incompatible (i : Fin 2) :
    ¬ (Comparison.terms .finish .start).holds
      (move f (submitted (stages A) 0 (again p ok same)))
      (move f (submitted (stages A) 0 (duplicated p ok same i))) := by
  obtain ⟨j,a,rep⟩ := IndDiagram.exists_rep f 0
  erw [move_at rep,move_at rep,Comparison.on_representatives,Comparison.atLimit,
    Limits.Types.FilteredColimit.colimit_eq_iff]
  rintro ⟨k,u,v,eq⟩
  have wrong : 4 = 2 := congrArg width eq
  contradiction

private theorem consecutive {x y : Compiled Y} (r : programSpan.History Y x y)
    {a b : Checked Y} (word : r.sites _ = [a,b]) :
    (Comparison.terms .finish .start).holds a b := by
  cases r with
  | nil => cases word
  | cons h tail =>
    obtain ⟨rfl,rest⟩ := List.cons.inj word
    cases tail with
    | nil => cases rest
    | cons h' _ =>
      obtain ⟨rfl,_⟩ := List.cons.inj rest
      exact (meets_iff Y _ _).mpr
        ((congrArg Prod.snd h.down).trans (congrArg Prod.fst h'.down).symm)

/-- Even after an arbitrary change of presentation, no initial or
final state can make these same two events run in the opposite order. -/
theorem no_reverse (i : Fin 2) (x y : Compiled Y) :
    ¬ ∃ r : programSpan.History Y x y,
      r.sites _ = ((programSpan.carryPath f (path p ok same i)).sites _).reverse := by
  rintro ⟨r,word⟩
  erw [history_sites,path,submit_sites] at word
  exact incompatible p ok same f i (consecutive r word)

#print axioms order
#print axioms distinct
#print axioms no_reverse

end

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Event.Controls
