module

public import Mettapedia.GSLT.Compilation.TemporalPrefixVerdicts
public import Mettapedia.GSLT.Compilation.FiniteTemporalEnds

/-! # Four answers to one temporal question on a fork

At the origin a path chooses one of two absorbing states. The question is
whether red is ever visited. A partial report can settle the question in
either direction, describe a still open choice, or conflict with the initial
state of the model.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteTemporalControls

open Mettapedia.Logic.FutureLTL
open Mettapedia.Logic.Relation.GeneralizedBuchi (Fits)
open TemporalPrefixVerdicts (Compatible)

inductive Site where
  | origin | red | blue
  deriving DecidableEq

instance : Fintype Site where
  elems := {.origin,.red,.blue}
  complete x := by cases x <;> decide

open Site

def next : Site → Finset Site
  | origin => {red,blue}
  | red => {red}
  | blue => {blue}

def read (x : Site) (_ : Unit) := decide (x = red)
def marked (x : Site) (y : Site) := decide (y = x)
def question : Formula Unit := .eventually (.atom ())
def answer (report : List (Site → Bool)) :=
  TemporalPrefixVerdicts.verdict next {origin} read report question

private def branch (endPoint : Site) : Nat → Site
  | 0 => origin
  | _+1 => endPoint

private theorem possible_branch (x : Site) (valid : x = red ∨ x = blue) :
    Compatible next {origin} [] (branch x) := by
  refine ⟨by simp [branch],?_,True.intro⟩
  intro n
  rcases valid with rfl | rfl <;> cases n <;> simp [next,branch]

private theorem hit_red : Holds read (branch red) question 0 :=
  (eventually_iff ..).mpr ⟨1,rfl⟩

private theorem stays_blue (path : Nat → Site) (steps : ∀ n, path (n+1) ∈ next (path n))
    (entered : path 1 = blue) (n : Nat) : path (n+1) = blue := by
  induction n with
  | zero => exact entered
  | succ n ih => simpa [ih,next] using steps (n+1)

private theorem misses_red {path : Nat → Site} (start : path 0 = origin)
    (after : ∀ n, path (n+1) = blue) : ¬ Holds read path question 0 := by
  intro yes
  obtain ⟨d,hd⟩ := (eventually_iff ..).mp yes
  cases d with
  | zero => simp [Holds,read,start] at hd
  | succ n => simp [Holds,read,after] at hd

theorem four_verdicts :
    answer [] = some .pending ∧
    answer [marked origin,marked red] = some .yes ∧
    answer [marked origin,marked blue] = some .no ∧
    answer [marked blue] = none := by
  have redOk := possible_branch red (.inl rfl)
  have blueOk := possible_branch blue (.inr rfl)
  have redSeen : Compatible next {origin} [marked origin,marked red] (branch red) :=
    ⟨redOk.1,redOk.2.1,rfl,rfl,True.intro⟩
  have blueSeen : Compatible next {origin} [marked origin,marked blue] (branch blue) :=
    ⟨blueOk.1,blueOk.2.1,rfl,rfl,True.intro⟩
  simp only [answer,TemporalPrefixVerdicts.exact]
  refine ⟨(PrefixVerdicts.verdict_pending_iff ..).mpr ⟨⟨_,redOk,hit_red⟩,
    ⟨_,blueOk,misses_red rfl (fun _ => rfl)⟩⟩,?_,?_,?_⟩
  · apply (PrefixVerdicts.verdict_yes_iff ⟨_,redSeen⟩).mpr
    intro path ok
    apply (eventually_iff ..).mpr
    exact ⟨1,ok.2.2.2.1⟩
  · apply (PrefixVerdicts.verdict_no_iff ⟨_,blueSeen⟩).mpr
    intro path ok
    exact misses_red (Finset.mem_singleton.mp ok.1)
      (stays_blue path ok.2.1 (of_decide_eq_true ok.2.2.2.1))
  · apply (PrefixVerdicts.impossible_iff ..).mpr
    rintro ⟨path,ok⟩
    have first := of_decide_eq_true (p := path 0 = blue) ok.2.2.1
    exact Site.noConfusion ((Finset.mem_singleton.mp ok.1).symm.trans first)

end Mettapedia.GSLT.Compilation.FiniteTemporalControls
