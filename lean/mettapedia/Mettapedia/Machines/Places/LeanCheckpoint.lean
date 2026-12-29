module

public import Mettapedia.Machines.Places.HeadCheckpoint
public import Mettapedia.Machines.Places.LeanHeadService
public import Mettapedia.Machines.Places.RetainedEnvironment

/-!
# Typed observations at checkpoints of Lean weak-head reduction

A projection descends without changing the enclosing term when the
head service pushes its direct unary frame. The subsequent selection
of a field is a different operation. A checkpoint cannot move that
selection to a different type, index, scope or theory.

At a cut, the checkpoint can be read under all pending frames. A
returned suspended term has the same typed equality at the original
type as the ordinary residual. Successful finality uses the ordinary
machine's fuel, even when the last term can be read more cheaply.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanCheckpoint

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Machines.Places.LeanExpr
open Whnf Whnf.HeadCheckpoint LeanHeadService

def projection : ExprHead → Bool
  | .proj _ _ => true
  | _ => false

variable {B Node : Type} {V : Backing exprSyntax B Node} {ext : Bool}

theorem unary (s : LeanStore V ext) (d : Nat) :
    Direct (leanHeadService V ext) s d projection := by
  intro p h fields fs q frame rest select layer demand
  cases h <;> try contradiction
  change leanDemand V ext s d p fs = some (q,frame,rest) at demand
  unfold leanDemand at demand
  rw [layer] at demand
  match fields with
  | [] => contradiction
  | (n,_) :: _ :: _ => cases n <;> contradiction
  | [(_+1,_)] => contradiction
  | [(0,x)] =>
    rename_i tn i
    change (if ext then
        match Check.structRec? s.cfg.E tn with
        | some r => if i < r.nF then some (x,Frame.strictF (.proj tn i) [] [],fs) else none
        | none => none
      else none) = some (q,frame,rest) at demand
    split at demand <;> try contradiction
    split at demand <;> try contradiction
    split at demand <;> try contradiction
    cases demand
    exact ⟨rfl,rfl,rfl,rfl⟩

abbrev keep (s : LeanStore V ext) :=
  retain (leanBacking V ext) (leanHeadRoleOf ext) s projection

theorem admissible (s : LeanStore V ext) (d : Nat) :
    Admitted (leanHeadService V ext) s d (keep s) :=
  admitted (unary s d)

def result (s : LeanStore V ext) (d fuel : Nat) (p : Place Node ExprHead) : Option Expr :=
  (readAt (leanHeadService V ext) s d (keep s) fuel (.init p) (save (.init p))).map
    (WhnfState.denote (leanHeadService V ext) s d)

theorem result_eq (s : LeanStore V ext) {d : Nat} (fuel : Nat)
    {p : Place Node ExprHead} (valid : p.Valid exprSyntax d) :
    result s d fuel p =
      (runWhnf (leanHeadService V ext) s d fuel p).map (Places.denoteAt (leanBacking V ext) s d) :=
  run_eq (admissible s d) fuel p valid

theorem result_iff (s : LeanStore V ext) {d : Nat} {p : Place Node ExprHead} {y : Expr}
    (valid : p.Valid exprSyntax d) :
    (∃ n, result s d n p = some y) ↔
      SourceReduces (leanHeadService V ext) s d
        (Places.denoteAt (leanBacking V ext) s d p) y ∧
      leanFastStep s.cfg y = none := by
  rw [← leanHeadWhnf_iff V ext s d valid]
  simp only [result_eq s _ valid,Option.map_eq_some_iff]

variable {pg : ProjGuardPolicy} {eqs : Equation → Prop}

theorem result_typed (s : LeanStore V ext) (cfg : CfgAdmitted ext pg s.cfg eqs)
    {d fuel : Nat} {p : Place Node ExprHead} {A y : Expr}
    (valid : p.Valid exprSyntax d)
    (ht : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d p) A)
    (done : result s d fuel p = some y) :
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d p) y A ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ y A ∧ leanFastStep s.cfg y = none := by
  rw [result_eq _ _ valid,Option.map_eq_some_iff] at done
  obtain ⟨w,run,rfl⟩ := done
  exact (leanWhnfPlace_typed_sound V s cfg valid ht run).2

/-- A read at a finite budget can establish equality without claiming
that the residual has stopped. Restricting the admitted cases to
application pushes alone gives the same guarantee. -/
theorem suspension_typed (s : LeanStore V ext) (cfg : CfgAdmitted ext pg s.cfg eqs)
    {d : Nat} (fuel : Nat) (st : WhnfState Node ExprHead) {A : Expr}
    (valid : st.Valid (leanHeadService V ext) s d)
    (ht : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (st.denote (leanHeadService V ext) s d) A)
    {policy : WhnfState Node ExprHead → WhnfState Node ExprHead → Bool}
    (ok : Admitted (leanHeadService V ext) s d policy) :
    let (u,m) := cut (leanHeadService V ext) s d policy fuel st (save st)
    let y := (restore m u).denote (leanHeadService V ext) s d
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (st.denote (leanHeadService V ext) s d) y A ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ y A :=
  leanFastSteps_typed_sound cfg ht (cut_reduces ok fuel valid)

/-- A forwarded tail can retain fewer environment entries even
when projections and applications from an earlier caller are pending. -/
theorem capped_tail (s : LeanStore V ext) (d origin m : Nat) (node : Node)
    (env : List (Place Node ExprHead)) (frames : List (Frame Node ExprHead))
    (covered : (V.denoteNode s.store node).ClosedN m) :
    let svc := leanHeadService V ext
    (WhnfState.mk (.ev (.clos node (env.take m) origin)) frames).denote svc s d =
      (WhnfState.mk (.ev (.clos node env origin)) frames).denote svc s d := by
  have eq := RetainedEnvironment.trim_closure (env := env) (orig := origin) (d := d)
    (node := node) (m := m) (leanBacking V ext) s covered
  simp only [WhnfState.denote,WhnfState.denoteAt,eq]

namespace Controls

def suspended : WhnfState Expr ExprHead :=
  .init (.clos (.app (.bvar 0) (.bvar 1)) [.rigid 0,.rigid 1] 2)

def reached : WhnfState Expr ExprHead :=
  ⟨.ev (.rigid 0), [.arg (.clos (.bvar 1) [.rigid 0,.rigid 1] 2)]⟩

/-- On the same two steps the first policy reuses the entire
application and the second saves again on entry to the bound variable. -/
theorem two_policies (s : LeanStore exprBacking true) :
    cut (leanExprHeadService true) s 2 (keep s) 2 suspended (save suspended) =
      (reached,save suspended) ∧
    cut (leanExprHeadService true) s 2
      (applications (leanBacking exprBacking true) (leanHeadRoleOf true) s)
      2 suspended (save suspended) = (reached,save reached) ∧
    reached.denote (leanExprHeadService true) s 2 =
      suspended.denote (leanExprHeadService true) s 2 := by
  refine ⟨rfl,rfl,?_⟩
  have valid : suspended.Valid (leanExprHeadService true) s 2 := by
    apply (WhnfState.valid_init ..).mpr
    simp [Place.Valid,Place.wf_clos,Place.wf_rigid,Place.wellShaped_clos,Place.wellShaped_rigid]
  exact (resume (admissible s 2) 2 0 valid).1.symm

/-- An application entrance can retain its mark, but beta with the
argument consumed must start a fresh one. -/
theorem beta_changes_mark (s : LeanStore exprBacking true) (ty arg : Expr) :
    let start : WhnfState Expr ExprHead :=
      .init (.clos (.app (.lam ty (.bvar 0)) arg) [] 0)
    let target : WhnfState Expr ExprHead :=
      .init (.clos (.bvar 0) [.clos arg [] 0] 0)
    cut (leanExprHeadService true) s 0 (keep s) 2 start (save start) = (target,save target) ∧
      (save target).focus ≠ (save start).focus := by
  exact ⟨rfl,by intro eq; cases eq⟩

theorem different_projections (s : LeanStore V ext) (d : Nat)
    (name : _root_.Lean.Name) (x : Expr) {i j : Nat} (diff : i ≠ j) :
    wrapFrame (leanBacking V ext) s d .app leanIsCurried (.strictF (.proj name i) [] []) x ≠
      wrapFrame (leanBacking V ext) s d .app leanIsCurried (.strictF (.proj name j) [] []) x := by
  change Expr.proj name i x ≠ Expr.proj name j x
  intro eq
  cases eq
  exact diff rfl

end Controls

end Mettapedia.Machines.Places.LeanCheckpoint
