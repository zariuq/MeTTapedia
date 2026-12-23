module

public import Mettapedia.Languages.Lean.Spec.Versions.CheckedHead
public import Mettapedia.Languages.Lean.Spec.Versions.DemandReadback
import all Mettapedia.Languages.Lean.Spec.Versions.CheckedHead

/-!
# Consecutive lambda binders and pending arguments

One reduction consumes exactly the lambda prefix visible on entry.
A caller-supplied lambda exposed by this reduction starts a new prefix.
The array used for readback is in application order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Prefix

open Expr Check Checked Demand Mettapedia.Machines.Delayed
open _root_.Lean (DefinitionSafety)
open NatLitArith (NatOp)

def body (s : Segment) := instantiate s.body s.supplied.toArray
def output (s : Segment) := (body s).appN s.rest
def residual (s : Segment) : State Expr :=
  ⟨.save s.body (s.supplied.reverse.map pack),s.rest.map pack⟩

theorem enter (f : Expr) (args : List Expr) :
    let s := peel f args
    advance inspect (args.length + s.supplied.length) (load (f.appN args)) =
      some (residual s) := by
  let s := peel f args
  have shape := lifted s.domains s.body 0 0
  rw [liftN_zero,liftN_zero,show s.domains.length = s.supplied.length from peel_length f args,
      show lamTel s.domains s.body = f from (peel_parts f args).1] at shape
  have gather := language.gather f args []
  rw [spine_eq,List.append_nil] at gather
  have parts : args.map pack = s.supplied.map pack ++ s.rest.map pack := by
    rw [← List.map_append,show s.supplied ++ s.rest = args from (peel_parts f args).2]
  rw [parts] at gather
  have reached := language.enter s.supplied shape [] (s.rest.map pack)
  rw [List.append_nil] at reached
  exact advance_add (view := inspect) gather reached

theorem read (s : Segment) : answer (residual s) = output s := by
  rw [answer_eq,Language.readback,spine_eq]
  unfold residual output
  simp only [Language.read,Language.values_pack,body,instantiate_eq]
  rfl

theorem reduces (f : Expr) (args : List Expr) :
    Relation.ReflTransGen (fun t u => contract t = some u) (f.appN args) (output (peel f args)) := by
  have path := advance_path (enter f args)
  have reduced := language.simulate (s := load (f.appN args)) (t := residual (peel f args)) path
  unfold Language.Reduces at reduced
  rwa [Language.read_load,← answer_eq,read,funext next_eq] at reduced

private theorem sequential_more (As as : List Expr) (b : Expr) (rest : List Expr)
    (count : As.length = as.length) :
    betaN (lamTel As b) (as ++ rest) = betaN (substArgs b as) rest := by
  induction as generalizing As b with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp count
    rfl
  | cons a as ih =>
    cases As with
    | nil => contradiction
    | cons A As =>
      have size := Nat.succ.inj count
      rw [List.cons_append,lamTel,betaN,open_telescope,Nat.zero_add,size,substArgs]
      exact ih _ _ (by simp [size])

/-- Sequential beta may do more than the first exposed batch. -/
theorem resume (f : Expr) (args : List Expr) :
    betaN f args = betaN (body (peel f args)) (peel f args).rest := by
  have step := sequential_more _ _ (peel f args).body (peel f args).rest (peel_length f args)
  rw [(peel_parts f args).1,(peel_parts f args).2] at step
  rwa [body,sequential,List.toList_toArray]

/-- Direct readback avoids building the intermediate machine states. -/
def direct (s : Segment) : Res Expr := .ok (body s)

theorem direct_eq (s : Segment) (h : s.domains.length = s.supplied.length) :
    direct s = delayed s := by
  rw [direct,body,delayed_sequential _ h,sequential,List.toList_toArray]

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List Expr}
    {eqL : List Equation} {arithL : List NatOp} {rec : Task → Res Expr}
    {f x y T : Expr} {args : List Expr} {premises steps : Nat}

theorem checked (closed : EnvClosed E eqs) (sound : ResSound true pg E eqs U safety rec)
    (accepted : beta direct rec Γ (peel f args) = .ok (y,T)) :
    y = output (peel f args) ∧ TypedDefEq true pg E eqs U safety (Γ.map .cdecl) (f.appN args) y T := by
  constructor
  · unfold beta at accepted
    obtain ⟨_,_,p⟩ := Res.bind_eq_ok accepted
    obtain ⟨_,_,q⟩ := Res.bind_eq_ok p
    obtain ⟨_,_,r⟩ := Res.bind_eq_ok q
    obtain ⟨_,done,last⟩ := Res.bind_eq_ok r
    obtain ⟨_,_,eq⟩ := Res.map_eq_ok last
    cases done
    cases eq
    rfl
  · unfold beta at accepted
    rw [direct_eq _ (peel_length _ _)] at accepted
    exact (peel_input f args) ▸ beta_sound closed sound accepted

theorem region_same (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List Expr) :
    region direct pg E eqL arithL U safety rec Γ =
      region delayed pg E eqL arithL U safety rec Γ := by
  funext e
  unfold region
  split
  · simp only [beta,direct_eq _ (peel_length _ _)]
  · rfl
  · rfl

theorem complete (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (premises steps : Nat) (Γ : List Expr) (x T : Expr) :
    execute direct pg E eqL arithL U safety premises steps Γ x T =
    execute eager pg E eqL arithL U safety premises steps Γ x T := by
  simp only [execute,region_same,region_eq]

theorem typed (closed : EnvClosed E eqs)
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ op ∈ arithL, op.Family true pg E eqs U safety)
    (ok : execute direct pg E eqL arithL U safety premises steps Γ x T = .ok y) :
    TypedDefEq true pg E eqs U safety (Γ.map .cdecl) x y T ∧
    region direct pg E eqL arithL U safety (Check.run true pg E eqL arithL U safety premises)
      Γ y = .no := by
  rw [complete,← execute_eq] at ok
  rw [region_same]
  exact execute_sound closed hL hA ok

theorem zeta_body (b value : Expr) : instantiate b #[value] = b.inst value := by
  rw [sequential]
  rfl

end Mettapedia.Languages.Lean.Spec.HeadMachine.Prefix
