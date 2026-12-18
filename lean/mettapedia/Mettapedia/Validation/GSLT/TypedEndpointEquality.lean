module

public import Mettapedia.CategoryTheory.EffectiveComparison
public import Mettapedia.GSLT.Compilation.Correctness.TypedOpenSearch

/-!
# Full context equality can exceed finite observation

Fix any one accepted typed application. The two occurrences below
have the same rule, bindings, telescope, terms and proof tree. The
second accepts additional free names if a given program has halted by
the time specified by the name. The choices use only bounded runs.
Both occurrences are always valid.

Even a positive test for equality of these two typed source states
would recognize the complement of the halting problem. This separates
search for a finite proof in an open context from equality of entire
open contexts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedEndpointEquality

open _root_.CategoryTheory
open Nat.Partrec (Code)
open Mettapedia.CategoryTheory.DelayedDiagram (signal signal_iff signal_effective)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.Compilation.Correctness.ContextualReduction (Judgment)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages (Stage)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
open Mettapedia.GSLT.IndexedOperational.EventSpan (Test)

variable {A : Stage} (r : Record A)

def bound := (r.context.map Prod.fst).toFinset.sup String.length + 1

theorem absent (x : String) (large : bound r ≤ x.length) : r.data.question.free x = none := by
  rw [r.states]
  apply List.lookup_eq_none_iff.mpr
  intro p mem
  apply bne_iff_ne.mpr
  intro eq
  have inside : x ∈ (r.context.map Prod.fst).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,mem,eq.symm⟩)
  exact (Nat.not_lt_of_le large) (Nat.lt_succ_of_le
    (Finset.le_sup (f := String.length) inside))

def extendAt (c : Code) (n : Nat) :=
  bif decide (bound r ≤ n) then signal c (n - bound r) else false

theorem effective : Primrec fun p : Code × Nat => extendAt r p.1 p.2 :=
  Primrec.cond (Primrec.nat_le.decide.comp (Primrec.const _) Primrec.snd)
    (signal_effective.comp (Primrec.fst.pair (Primrec.nat_sub.comp Primrec.snd (Primrec.const _))))
    (Primrec.const false)

def extra (c : Code) (x : String) := extendAt r c x.length

def context (c : Code) : FreeTypeContext :=
  fun x => if extra r c x then some r.data.question.input else r.data.question.free x

theorem untouched (c : Code) (x : String) (t)
    (given : r.data.question.free x = some t) : context r c x = some t := by
  have small : ¬ bound r ≤ x.length := fun big => by
    rw [absent r x big] at given
    contradiction
  simp [context,extra,extendAt,small,given]

theorem accepted (c : Code) : (r.data.under (context r c)).observed := by
  obtain ⟨_,move⟩ := r.data.supported r.valid
  exact move _ (fun x _ => untouched r c x)

theorem same_iff (c : Code) : context r c = r.data.question.free ↔ ¬ (c.eval 0).Dom := by
  rw [← signal_iff]
  constructor
  · rintro same ⟨n,event⟩
    let x := String.ofList (List.replicate (bound r+n) 'x')
    have length : x.length = bound r+n := by simp [x,String.length_ofList]
    have effect : extra r c x := by simp [extra,extendAt,length,event]
    have no := congrFun same x
    rw [context,ite_eq_left effect,absent r x (by rw [length];omega)] at no
    contradiction
  · intro no
    funext x
    have unseen : ¬ extra r c x := by
      have never : signal c (x.length - bound r) = false := Bool.eq_false_iff.mpr (fun h => no ⟨_,h⟩)
      simp [extra,extendAt,never]
    exact ite_eq_right unseen

def pair (c : Code) : Family :=
  ⟨A,Bool,fun b => if b then r.data.under (context r c) else r.data⟩

def first (c : Code) : (pair r c).Original := ⟨false,r.valid⟩
def second (c : Code) : (pair r c).Original := ⟨true,accepted r c⟩

def meets (c : Code) :=
  (Test.meet .source .source).here original (second r c) (first r c)

theorem meets_iff (c : Code) : meets r c ↔ ¬ (c.eval 0).Dom := by
  refine (endpoint_iff (second r c) (first r c) false false).trans ?_
  simp only [point,pair,first,second,Stage.Visit.under,ite_true,Bool.false_eq_true,
    ite_false,Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.State.mk.injEq,
    and_true,same_iff]

theorem boundary :
    REPred (fun c => ¬ meets r c) ∧ ¬ REPred (meets r) ∧ ¬ ComputablePred (meets r) := by
  have no : ¬ REPred (meets r) :=
    fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq (meets_iff r))
  exact ⟨(ComputablePred.halting_problem_re 0).of_eq (fun c =>
    by rw [meets_iff]; exact not_not.symm),no,fun h => no h.to_re⟩

/-- Even allowing all actions on operators, sorts, and rule positions
cannot add a new free variable to a typed endpoint. -/
def initial : Family := ⟨A,Unit,fun _ => r.data⟩
def finalAt (c : Code) : Family := ⟨A,Unit,fun _ => r.data.under (context r c)⟩

theorem map_iff (c : Code) :
    Nonempty (initial r ⟶ finalAt r c) ↔ ¬ (c.eval 0).Dom := by
  rw [← same_iff]
  constructor
  · rintro ⟨f⟩
    obtain ⟨m,acts⟩ := f.valid
    have question : (r.data.under (context r c)).question = m.question r.data.question :=
      (acts ⟨(),r.valid⟩).2.2.2.1
    have change : context r c = r.data.question.free.map m.types :=
      congrArg Judgment.free question
    funext x
    cases lookup : r.data.question.free x with
    | none => rw [change,FreeTypeContext.map,lookup,Option.map_none]
    | some t => exact untouched r c x t lookup
  · intro same
    have unchanged : finalAt r c = initial r := by
      unfold finalAt initial
      rw [same]
      rfl
    rw [unchanged]
    exact ⟨𝟙 _⟩

theorem map_boundary :
    ¬ REPred (fun c => Nonempty (initial r ⟶ finalAt r c)) :=
  fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq (map_iff r))

theorem ind_map_iff (c : Code) :
    Nonempty (Ind.yoneda.obj (initial r) ⟶ Ind.yoneda.obj (finalAt r c)) ↔
      ¬ (c.eval 0).Dom := by
  rw [← map_iff]
  exact ⟨fun ⟨f⟩ => ⟨Ind.yoneda.preimage f⟩,fun ⟨f⟩ => ⟨Ind.yoneda.map f⟩⟩

theorem ind_map_boundary :
    ¬ REPred (fun c => Nonempty
      (Ind.yoneda.obj (initial r) ⟶ Ind.yoneda.obj (finalAt r c))) :=
  fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq (ind_map_iff r))

#print axioms ind_map_boundary
#print axioms map_iff
#print axioms map_boundary
#print axioms effective
#print axioms accepted
#print axioms meets_iff
#print axioms boundary

end Mettapedia.Validation.GSLT.TypedEndpointEquality
