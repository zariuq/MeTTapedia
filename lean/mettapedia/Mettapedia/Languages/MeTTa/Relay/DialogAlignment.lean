module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.FamilyAlignment

/-!
# An input chooses the index of the next program

A dialog can return a number or listen to a reply. The subtree at
reply r belongs to the fibre at r, not necessarily the parent's.
A second vocabulary declares the methods in the same correspondence
order, independently of their physical positions in a table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.DialogAlignment

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid)
open InductionClient (Request)
open ConstructorFiring FamilyAlignment

def signature (F done ask : DeclName) (dynamic : Bool) : Request :=
  let finish : Term 0 :=
    .pi (.const `Nat) (.pi (.const `Nat) (.app (.const F) (.var 1)))
  let child : Term 1 :=
    .pi (.const `Nat) (.app (.const F) (if dynamic then .var 0 else .var 1))
  let listen : Term 0 :=
    .pi (.const `Nat) (.pi child (.app (.const F) (.app (.const `succ) (.var 1))))
  ⟨⟨F,0,.pi (.const `Nat) (.head 0),
    [⟨done,finish,[.data,.data]⟩,⟨ask,listen,[.data,.each .child]⟩]⟩,1⟩

def dialog := signature `Dialog `doneD `listenD true
def plan := signature `Plan `sendP `askP true
def other := signature `Plan `sendP `askP false

def change : DeclName ≃ DeclName :=
  (Equiv.swap `Dialog `Plan).trans ((Equiv.swap `listenD `askP).trans
    ((Equiv.swap `doneD `sendP).trans (Equiv.swap dialog.key plan.key)))

theorem good : Valid dialog.family ∧ Valid plan.family ∧ Valid other.family :=
  ⟨(InductionArticle.verify_iff _).mp (by decide +kernel),
   (InductionArticle.verify_iff _).mp (by decide +kernel),
   (InductionArticle.verify_iff _).mp (by decide +kernel)⟩

open InductionEquations (law)

def rows : List (Position dialog) := [⟨0,by decide⟩,⟨1,by decide⟩]
def casesInPlan : List (Position plan) := [⟨0,by decide⟩,⟨1,by decide⟩]

theorem aligned : List.Forall₂ (Correspond change dialog plan) rows casesInPlan := by
  let a := (law dialog 0).get (by decide +kernel)
  let b := (law dialog 1).get (by decide +kernel)
  exact .cons ⟨rfl,rfl,rfl,rfl,rfl,a,rfl,rfl⟩ (.cons ⟨rfl,rfl,rfl,rfl,rfl,b,rfl,rfl⟩ .nil)

theorem same_left : (law other 1).map InductionEquations.Equation.left =
    (law plan 1).map InductionEquations.Equation.left := by decide +kernel

theorem fixed_child_refused :
    ¬ Correspond change dialog other ⟨1,by decide⟩ ⟨1,by decide⟩ := by
  intro same
  obtain ⟨e,source,target⟩ := same.equation
  let first := (law dialog 1).get (by decide +kernel)
  have built : law dialog 1 = some first := rfl
  have eq := Option.some.inj (source.symm.trans built)
  subst e
  have bad : (law other 1).map InductionEquations.Equation.right ≠
      some (renameEquation change first).right := by decide +kernel
  exact bad (congrArg (Option.map InductionEquations.Equation.right) target)

theorem under_reply {m n : Nat} (σ : Sub Nat m n) (xs : List (Term m))
    (v : Term m) (t : Term n) :
    let read := fun x y : Term n => decide (x = y)
    (∃ i ∈ casesInPlan.reverse, Layer (fun a b => read a b = true) plan i
      (subst (fun i => (σ i).mapConst change)
        (.app (applyArgs (.const plan.key) (xs.map (Tm.mapConst change))) (v.mapConst change))) t) ↔
    ∃ u, t = u.mapConst change ∧ ∃ i ∈ rows, Layer (fun a b => read a b = true) dialog i
      (subst σ (.app (applyArgs (.const dialog.key) xs) v)) u := by
  intro read
  have cmp : Compatible change read read := by
    intro x y
    simp [read,(faithful change.injective).eq_iff]
  simp only [List.mem_reverse]
  exact layers_iff change.injective cmp rfl aligned good.1 good.2.1 σ xs v t

end Mettapedia.Languages.MeTTa.Relay.DialogAlignment
