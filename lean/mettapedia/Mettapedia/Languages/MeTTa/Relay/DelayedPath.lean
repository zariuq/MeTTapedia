module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithIdentity
public import Mettapedia.Languages.MeTTa.Relay.InductionClient

/-!
# An interpretation invisible to all numeral tests

This family has a parameter (the starting point) and an index
(the destination). Its identity interpretation uses path induction.
Inserting a structurally recursive demand on the first input leaves
all numeral applications unchanged, even for an open destination.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.DelayedPath

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open TowerNumbersModel (num numRec zero succ)
open InductionArticle (Article)

def family : Article :=
  ⟨`Reach, 1, .pi (.const `Nat) (.pi (.const `Nat) (.head 0)),
    [⟨`here, .pi (.const `Nat) (.app (.app (.const `Reach) (.var 0)) (.var 0)), []⟩]⟩

def pathInduction : ATm Tower.Head 0 := .app (.const NumbersWithIdentity.J) (.const num)

/-- Follow J, but delay the answer by inspecting the starting point.
This still has the requested type. At a variable start the extra
inspection blocks the constructor computation. -/
def delayed : ATm Tower.Head 0 :=
  let motive : ATm Tower.Head 5 := .lamBare (.app (.app (.var 4) (.var 2)) (.var 1))
  let base : ATm Tower.Head 5 :=
    .app (.app (.app (.app (.app (.app (.const NumbersWithIdentity.J)
      (.const num)) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0)
  let step : ATm Tower.Head 5 := .lamBare (.lamBare (.var 0))
  .lamBare (.lamBare (.lamBare (.lamBare (.lamBare
    (.app (.app (.app (.app (.const numRec) motive) base) step) (.var 4))))))

abbrev Term (n : Nat) := Tm Tower.Head n
variable {n : Nat} {l : NumbersWithIdentity.Levels}

def number : Nat → Term n
  | 0 => .const zero
  | k+1 => .app (.const succ) (number k)

def keep : Term n := .lam (.lam (.var 0))

def inspect (P z x : Term n) : Term n :=
  .app (.app (.app (.app (.const numRec) P) z) keep) x

theorem ignore (P z : Term n) (k : Nat) :
    Reduces (NumbersWithIdentity.rules l) (inspect P z (number k)) z := by
  induction k with
  | zero =>
    exact Relation.ReflTransGen.single (.root (.inl
      ⟨P,[z,keep],0,zero,[],[],z,rfl,rfl,rfl,rfl,rfl,rfl⟩))
  | succ k ih =>
    refine Relation.ReflTransGen.head (.root (.inl
      ⟨P,[z,keep],1,succ,[.recursive],[number k],keep,rfl,rfl,rfl,rfl,rfl,rfl⟩)) ?_
    refine Relation.ReflTransGen.head (.congAppFun (.betaPi _ _)) ?_
    exact Relation.ReflTransGen.head (.betaPi _ _) ih

def call (op : ATm Tower.Head 0) (x P h y e : Term n) : Term n :=
  .app (.app (.app (.app (.app (liftClosed op.erase) x) P) h) y) e

open TelescopeAbstraction

private def parameters : Ctx Tower.Head 5 :=
  let motive : Term 1 := .pi (.const num) (.pi (.id (.const num) (.var 1) (.var 0)) (.head TowerNumbersModel.u))
  let source : Term 2 := .app (.app (.var 0) (.var 1)) (.refl (.var 1))
  let atEnd : Term 4 := .id (.const num) (.var 3) (.var 0)
  .snoc (.snoc (.snoc (.snoc (.snoc .nil (.const num)) motive) source) (.const num)) atEnd

private def body : Term 5 :=
  let motive : Term 5 := .lam (.app (.app (.var 4) (.var 2)) (.var 1))
  let base : Term 5 := .app (.app (.app (.app (.app
    (.app (.const NumbersWithIdentity.J) (.const num)) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0)
  inspect motive base (.var 4)

private theorem pure_steps {t u : Term n} (steps : BetaSteps t u) {R : Rules Tower.Head} :
    Reduces R t u := by
  have move := steps.lift (fun x => Tm.mapHead (fun h => h) x)
    (fun _ _ h => StepCore.mapHead (targetEq := R.headEq) (targetRoot := R.computation)
      (fun h => h) (fun h => h.elim) (fun h => False.elim h) h)
  simpa only [Tm.mapHead_id] using move

def deferred (P y e : Term n) : Term n :=
  .lam (.app (.app (rename wk P) (rename wk y)) (rename wk e))

theorem opens (x P h y e : Term n) :
    Reduces (NumbersWithIdentity.rules l) (call delayed x P h y e)
      (inspect (deferred P y e) (call pathInduction x P h y e) x) := by
  let σ : Sub Tower.Head 5 n := ![e,y,h,P,x]
  exact pure_steps (applyClosed_beta parameters σ body)

theorem at_numeral (k : Nat) (P h y e : Term n) :
    Reduces (NumbersWithIdentity.rules l) (call delayed (number k) P h y e)
      (call pathInduction (number k) P h y e) :=
  (opens _ _ _ _ _).trans (ignore _ _ k)

theorem direct (x P h : Term n) :
    Reduces (NumbersWithIdentity.rules l) (call pathInduction x P h x (.refl x)) h :=
  Relation.ReflTransGen.single (.root (.inr ⟨.const num,x,P,h,x,x,rfl,rfl⟩))

open NumbersWithIdentity

theorem variable_start {Γ : Ctx Tower.Head n} (wf : CtxFormed (rules l) Γ)
    (i : Fin n) (P : Term n) :
    ¬ Equal (rules l) Γ (call delayed (.var i) P (.const zero) (.var i) (.refl (.var i)))
      (.const zero) (.const num) := by
  intro eq
  have move := opens (.var i) P (.const zero) (.var i) (.refl (.var i))
    (l := l)
  have change := (preservation l wf move (Equal.typed (S := setting l) eq wf).1).2
  exact Equal.ctor_ne_neutral (S := setting l) (laws l) (constants l) wf
    numbers_role TowerNumbersModel.mem_zero (as := [])
    (Neutral.stuck_single (before := [_,_,keep]) (after := []) recursion_role rfl (.var i))
    (eq.symm.trans change)

end Mettapedia.Languages.MeTTa.Relay.DelayedPath
