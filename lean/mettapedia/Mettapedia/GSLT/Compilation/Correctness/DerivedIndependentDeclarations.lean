module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentStrategy
public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyPrograms

/-!
# Building a local policy from the actual rule interpretation checker

A source rule can be conditional, with guard rows, local contexts,
copies and quantified groups. At the outer level this constructor reads
a root firing. A compatible context outside the root needs its own
lifting. No table of permissible complete histories is supplied.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Declarations

open Ordered (Call)
open Ordered.Native (View)
open Ordered.Native.Copying (Phase)
open Ordered.Native.Copying.Interpretation (action action_iff Related block)
open Mettapedia.GSLT.Control (SyntaxAction)

abbrev Phases := List Phase

/-- Derive the list at the current source firing. All schedules use one
exterior action; each phase can have its own intermediate term action.
The server sees the complete checked firing, never its future. -/
def book (A B : Stage) (v : View) (term : Pattern → Pattern) (law : SyntaxAction term)
    (plans : Event → List Phases) : Menu (A := A) (B := B) term :=
  fun e => (plans e.val).map fun steps =>
    action v ⟨term,law,steps⟩ A B e ⟨rfl⟩

def job (e : Event) : Call := ⟨0,e.start,e.focus.proof,e.finish⟩

variable (A B : Stage) (v : View) (term : Pattern → Pattern)
    (law : SyntaxAction term) (plans : Event → List Phases)

abbrev Listed (e : Event) (steps : Phases) :=
  e = (job e).event ∧ Related v ⟨term,law,steps⟩ A B (job e)

theorem at_index (e : Firing A) (i : ℕ) :
    i ∈ Menu.indices (book A B v term law plans) e ↔
      ∃ s, (plans e.val)[i]? = some s ∧ Listed A B v term law e.val s := by
  erw [Menu.index_iff,← Option.isSome_iff_exists]
  unfold Menu.atIndex book
  rw [List.getElem?_map]
  cases h : (plans e.val)[i]? with
  | none => simp
  | some steps =>
    simp only [Option.map_some,Option.join_some,Option.some.injEq]
    refine (action_iff (v := v) (r := ⟨term,law,steps⟩) (B := B) e ⟨rfl⟩).trans ?_
    constructor
    · exact fun h => ⟨steps,rfl,h⟩
    · rintro ⟨_,rfl,h⟩;exact h

theorem at_root (e : Firing A) :
    enabled (Menu.permits (book A B v term law plans)) e.val ↔
      ∃ s ∈ plans e.val, Listed A B v term law e.val s := by
  constructor
  · rintro ⟨⟨d,out⟩,eq,hit⟩
    have same : d = e := Subtype.ext eq
    subst d
    obtain ⟨i,valid⟩ := (Menu.offered ..).mp hit
    obtain ⟨s,read,ok⟩ := (at_index ..).mp ((Menu.index_iff ..).mpr ⟨_,valid⟩)
    exact ⟨s,List.mem_iff_getElem?.mpr ⟨i,read⟩,ok⟩
  · rintro ⟨s,mem,ok⟩
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    have yes := (at_index A B v term law plans e i).mpr ⟨s,read,ok⟩
    obtain ⟨b,answer⟩ := (Menu.index_iff ..).mp yes
    exact ⟨⟨e,b⟩,rfl,(Menu.offered ..).mpr ⟨i,answer⟩⟩

/-- The domain is determined event by event, by recursive obligations
on the selected declaration and its children. The input itself may
contain arbitrarily many commitments. -/
theorem admits (p : History A) :
    (∃ indices q, (indices,q) ∈ Menu.issue (book A B v term law plans) p) ↔
      ∀ e ∈ word p.block.val, ∃ s ∈ plans e, Listed A B v term law e s := by
  rw [exists_comm]
  let m := book A B v term law plans
  have eq : (∃ q, ∃ is, (is,q) ∈ Menu.issue m p) ↔ ∃ q, policy (Menu.permits m) p q :=
    exists_congr (fun q => Menu.exact m p q)
  refine eq.trans ((domain _ _).trans ?_)
  constructor
  · intro h e mem
    exact (at_root A B v term law plans ⟨e,(Live.reads p.block.val).2 e mem⟩).mp (h e mem)
  · intro h e mem
    exact (at_root A B v term law plans ⟨e,(Live.reads p.block.val).2 e mem⟩).mpr (h e mem)

theorem sent (e : Firing A) (i : ℕ) (s : Phases) (index : (plans e.val)[i]? = some s)
    (ok : Listed A B v term law e.val s) :
    Menu.atIndex (book A B v term law plans) e i = some (block ok.2) := by
  unfold Menu.atIndex book
  rw [List.getElem?_map,index]
  simp only [Option.map_some,Option.join_some]
  simp only [action]
  split
  · unfold Ordered.Native.Copying.Interpretation.emit
    erw [dite_eq_left (Ordered.Native.Copying.Interpretation.accepts_iff.mpr ok.2)]
    rfl
  · rename_i wrong
    exact False.elim (wrong ok.1)

theorem length (e : Firing A) (i : ℕ) (b : Output (A := A) (B := B) term e)
    (found : Menu.atIndex (book A B v term law plans) e i = some b) :
    ∃ steps, (plans e.val)[i]? = some steps ∧
      Listed A B v term law e.val steps ∧
      word b.val = ((Ordered.Native.Copying.Interpretation.mk term law steps).steps (job e.val)).map Call.event ∧
      b.val.pathLength _ = steps.length := by
  have index := (Menu.index_iff ..).mpr ⟨_,found⟩
  obtain ⟨steps,atI,ok⟩ := (at_index ..).mp index
  obtain rfl := Option.some.inj (found.symm.trans (sent _ _ _ _ _ _ _ _ _ atI ok))
  exact ⟨steps,atI,ok,Ordered.Native.Copying.Interpretation.issued ok.2.fits ok.2.sound⟩

end Declarations

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
