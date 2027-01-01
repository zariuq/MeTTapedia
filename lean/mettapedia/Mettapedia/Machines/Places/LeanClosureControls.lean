module

public import Mettapedia.Machines.Places.LeanInferenceTrial
public import Mettapedia.Machines.Places.Instances

/-!
# Controls for compact closures and residual comparison

The two arguments in the unequal comparison expose identical foci
after one step. The surrounding frames prevent false agreement.
A malformed self-application meets itself immediately and still
fails inference. A valid redex can be compared before it returns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanClosures.Controls

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Closures
open LeanExpr Whnf Whnf.Residual LeanHeadService
open Instances.LeanInst

def star := Expr.sort .zero
def typeOne := Expr.sort (.succ .zero)
def ident := Expr.lam typeOne (.bvar 0)
def redex := Expr.app ident star
def bad := Expr.app star star

def subject := Expr.lam (.bvar 12) (.app (.bvar 0) (.app (.bvar 13) (.bvar 4)))

theorem selected :
    slots subject = [12,3] ∧ (capture subject id).row = [12,3] ∧
    slots (body subject) = [0,1] := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- Two variables with different identities can carry equal values.
Reading through a coalescing change of positions is then sound. -/
theorem coalesced :
    let diagonal := Expr.app (.bvar 0) (.bvar 1)
    let merged := OpenTerms.ren (fun _ => 0) diagonal
    (capture merged (fun _ => star)).read id = (capture diagonal (fun _ => star)).read id ∧
    (capture merged (fun _ => star)).row.length = 1 ∧
    (capture diagonal (fun _ => star)).row.length = 2 := by
  simp only [read_capture]
  exact ⟨rfl,by decide +kernel,by decide +kernel⟩

theorem alias_changes :
    let first := Expr.app (.bvar 0) (.bvar 1)
    let different := fun n : Nat => if n = 0 then star else typeOne
    (capture (OpenTerms.ren (fun _ => 0) first) different).read id ≠
      (capture first different).read id := by
  simp only [read_capture]
  intro eq
  cases eq

def store := mkBetaZetaStore exprBacking ()

theorem allowed : CfgAdmitted true .strictNeverZero store.cfg (fun _ => False) where
  pg_eq := rfl
  closed := envClosed_empty
  ctx_typed := by trivial
  delta_admitted := by intro c ci val ls found; cases found
  struct_ctor_ret := by intro tn r found; cases found
  arith_admitted := by intro op h; cases h
  rec_admitted := by intro op h; cases h

def raw (e : Expr) : Cell Expr := .clos e [] 0

theorem valid (e : Expr) : (raw e).Valid exprSyntax 0 := by
  simp [raw,Place.Valid]

def test (left right fuel : Nat) (x y : Expr) : Option Expr :=
  trial store (Check.run true .strictNeverZero .empty [] [] 0 .safe 0)
    fuel left right (raw x) (raw y) (valid _) (valid _)

local notation "service" => leanExprHeadService true
local notation "back" => leanBacking exprBacking true

theorem raw_read (e : Expr) : denoteAt back store 0 (raw e) = e := by
  rw [raw,denoteAt_clos_zero_eq_substAll,List.map_nil,Expr.substAll_nil,Expr.liftN_zero]
  rfl

theorem raw_infer (e : Expr) (n : Nat) :
    inferValue store n (raw e) (valid e) =
      infer true .empty 0 .safe n [] e := by
  rw [inferValue,inferred]
  exact congrArg (infer true .empty 0 .safe n []) (raw_read e)

theorem beta_hit : meet service store 0 2 0 (raw redex) (raw star) = true := by
  rw [meet_iff _ _ _ (valid _) (valid _)]
  change denoteAt back store 0 (.clos (.bvar 0) [raw star] 0) =
    denoteAt back store 0 (raw star)
  rw [denoteAt_clos_zero_eq_substAll,List.map_singleton,raw_read]
  rfl

theorem beta :
    test 0 0 4 redex star = none ∧
    test 2 0 4 redex star = some typeOne ∧
    runWhnf (leanExprHeadService true) store 0 2 (raw redex) = none := by
  have miss : meet service store 0 0 0 (raw redex) (raw star) = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,meet_iff _ _ _ (valid _) (valid _)]
    change denoteAt back store 0 (raw redex) ≠ denoteAt back store 0 (raw star)
    rw [raw_read,raw_read]
    intro h; cases h
  refine ⟨?_,?_,rfl⟩
  · rw [test,trial,miss]; rfl
  · rw [test,trial,beta_hit,raw_infer,raw_infer]
    rfl

theorem actual_judgment :
    TypedDefEq true .strictNeverZero .empty (fun _ => False) 0 .safe [] redex star typeOne := by
  have result := checked store allowed (L := []) (ops := []) (depth := 0)
    (fuel := 4) (left := 2) (right := 0) (vx := valid redex) (vy := valid star)
    (by simp) (by simp) beta.2.1
  rw [raw_read,raw_read] at result
  exact result

theorem same_focus :
    let other := Expr.app ident typeOne
    let atOne := fun e => pause (leanExprHeadService true) store 0 (.init (raw e)) 1
    (atOne redex).ctrl = (atOne other).ctrl ∧
    meet (leanExprHeadService true) store 0 1 1 (raw redex) (raw other) = false := by
  refine ⟨rfl,?_⟩
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,meet_iff _ _ _ (valid _) (valid _)]
  change denoteAt back store 0 (.app .app [raw ident,raw star]) ≠
    denoteAt back store 0 (.app .app [raw ident,raw typeOne])
  rw [denoteAt_app,denoteAt_app]
  simp only [List.map_cons,List.map_nil,raw_read]
  intro eq; cases eq

theorem untyped :
    meet (leanExprHeadService true) store 0 0 0 (raw bad) (raw bad) = true ∧
    test 0 0 4 bad bad = none ∧ test 2 0 0 redex star = none := by
  have hit : meet service store 0 0 0 (raw bad) (raw bad) :=
    (meet_iff _ _ _ (valid _) (valid _) _ _).mpr rfl
  refine ⟨hit,?_,?_⟩
  · rw [test,trial,hit,raw_infer]
    rfl
  · rw [test,trial,beta_hit,raw_infer]
    rfl

end Mettapedia.Machines.Places.LeanClosures.Controls
