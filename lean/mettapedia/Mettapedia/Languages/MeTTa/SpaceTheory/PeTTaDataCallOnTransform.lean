module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataBodies
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStoredApplicationHost

/-! # A surface equation application, from operand demand to Transform
The argument assembler consults the live declaration at each position.
A raw parameter captures its original syntax; a strict parameter must
have a certified data evaluation. A declined strict argument is not
evaluated by the checker. A successful call has an actual source run
and a run of the existing compiled Transform relation. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaDataCallOnTransform
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (SState)
open SpaceSemantics (Program index)
open PeTTaEquationDataBodies (dataValue data_return issue)

def operands (p : Program) (env : Subst) (head : String) : Nat → List Atom → Option (List Atom)
  | _,[] => some []
  | i,a::as_ => do
    let x ← if Eval.argumentIsRaw p head i then some (applySubst env a) else dataValue p env a
    return x :: (← operands p env head (i+1) as_)

def enabled (p : Program) (head : String) :=
  !Eval.ioHead head && !StdLib.known head && !BridgeKit.specialForms.contains head && p.equations.any (·.head == head)

def evaluate (atoms : List Atom) (env : Subst) (head : String) (args : List Atom) := do
  let p := index atoms
  if !enabled p head then none else
    let vs ← operands p env head 0 args
    issue atoms head vs

private theorem assembly (p : Program) (env : Subst) (head : String) (state : Effects.State)
    (xs : List Atom) (i : Nat) (prior got answers : List Atom)
    (accepted : operands p env head i xs=some got)
    (tail : (Eval.theory p).MultiStep
      {state,control := .arguments env (.function head) [] (prior++got) (i+xs.length)}
      (Eval.finished state answers [] [])) :
    (Eval.theory p).MultiStep {state,control := .arguments env (.function head) xs prior i}
      (Eval.finished state answers [] []) := by
  induction xs generalizing i prior got with
  | nil => cases accepted; simpa using tail
  | cons a xs ih =>
    have shift : i+1+xs.length=i+(a::xs).length := by simp only [List.length_cons]; omega
    cases demand : Eval.argumentIsRaw p head i with
    | true =>
      cases rest : operands p env head (i+1) xs <;> simp [operands,demand,rest] at accepted
      subst got
      apply Eval.raw_argument_answers _ _ _ _ _ _ _ _ _ _ demand
      apply ih _ _ _ rest
      simpa only [List.append_assoc,List.singleton_append,shift] using tail
    | false =>
      cases price : dataValue p env a <;> cases rest : operands p env head (i+1) xs <;>
        simp [operands,demand,price,rest] at accepted
      subst got
      apply Eval.evaluated_argument_answers p env state state state (.function head) _ _ _ _ _ _ demand (data_return _ _ state _ _ price)
      apply ih _ _ _ rest
      simpa only [List.append_assoc,List.singleton_append,shift] using tail

theorem returns (atoms : List Atom) (env : Subst) (h : String) (args : List Atom) (state : Effects.State)
    {os : List (Nat × Atom)} (ok : evaluate atoms env h args=some os) :
    Eval.Returns (index atoms) env state (.expression (.symbol h :: args)) state (os.map Prod.snd) := by
  cases gate : enabled (index atoms) h with
  | false => simp [evaluate,gate] at ok
  | true =>
    have bits := gate
    simp only [enabled,Bool.and_eq_true,Bool.not_eq_true'] at bits
    obtain ⟨⟨⟨io,lib⟩,ordinary⟩,registered⟩ := bits
    cases supply : operands (index atoms) env h 0 args <;> simp [evaluate,gate,supply] at ok
    rename_i vs
    have result := (PeTTaEquationDataBodies.application atoms h vs env args.length state io lib ok).2
    apply Eval.call_answers _ _ _ _ _ _ _ (by simp [registered]) _ (fun mem => by
      have on_ := List.contains_iff_mem.mpr (show h ∈ BridgeKit.specialForms from mem)
      simp_all)
    exact assembly _ _ _ state args 0 [] vs _ supply (by simpa using result)

theorem hosted {O : Type} [DecidableEq O] [Infinite O] (atoms : List Atom) (env : Subst)
    (h : String) (args : List Atom) (state : Effects.State) {os : List (Nat × Atom)}
    (ok : evaluate atoms env h args=some os) {start : SState O}
    (shown : EvalOnTheStep.Shows {state,control := .evaluate env (.expression (.symbol h :: args))} start) :
    ∃ final, (PeTTaStoredApplicationHost.system O atoms).MultiStep start final ∧
      EvalOnTheStep.Shows (Eval.finished state (os.map Prod.snd) [] []) final :=
  (PeTTaStoredApplicationHost.returns atoms env _ _ _ _ shown).mp (returns atoms env h args state ok)

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaDataCallOnTransform
