module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaQuotedClosure
public import Mettapedia.Languages.MeTTa.PeTTa.BridgeForms

/-! # Selecting data-producing equations from a live PeTTa catalogue
Either the selected body is a quotation, or its authored constructors
are inert in this program. Constructor admission does not recurse into
the values carried by variables. Results retain declaration order and
multiplicity. Declining a body is not failure of the guest call. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataBodies
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open PeTTaStoredApplication (Hit hits activate dispatch)
open PeTTaQuotedEquationSelection (literal literal_exact)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Machines.BoundedPositiveClosure (bounded)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Presence)

def dataValue (program : SpaceSemantics.Program) (env : Subst) (body : Atom) : Option Atom :=
  match literal body with
  | some a => some (applySubst env a)
  | none => if BridgeKit.templateCheck program body then some (applySubst env body) else none

def payload (program : SpaceSemantics.Program) (h : Hit) : Option (Nat × Atom) :=
  (dataValue program h.bindings h.equation.body).map (h.id,·)

theorem data_return (p : SpaceSemantics.Program) (env : Subst) (state : Effects.State)
    (body value : Atom) (ok : dataValue p env body=some value) :
    Eval.PureReturns p env state body state value := by
  cases eq : literal body with
  | some a =>
    have same := (literal_exact ..).mp eq
    simp [dataValue,eq] at ok; subst value
    exact same ▸ Eval.quote_returns p env state a
  | none =>
    cases check_ : BridgeKit.templateCheck p body <;> simp [dataValue,eq,check_] at ok
    exact BridgeKit.data_returns _ _ _ _ _ check_ ok

theorem original (program : SpaceSemantics.Program) (h : Hit) (state : Effects.State)
    {out : Nat × Atom} (ok : payload program h=some out) :
    out.1=h.id ∧ Eval.PureReturns program h.bindings state h.equation.body state out.2 := by
  obtain ⟨v,got,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl,data_return _ _ state _ v got⟩

def issue (atoms : List Atom) (head : String) (vs : List Atom) :=
  match hits atoms head vs with
  | [] => none
  | h::hs => (h::hs).mapM (payload (SpaceSemantics.index atoms))

private theorem sequence_ (program : SpaceSemantics.Program) (state : Effects.State)
    (hs : List Hit) (os : List (Nat × Atom)) (ok : hs.mapM (payload program)=some os) :
    List.Forall₂ (fun c v => (Eval.theory program).MultiStep {state,control:=c}
      (Eval.finished state [v] [] [])) (hs.map activate) (os.map Prod.snd) ∧ os.map Prod.fst=hs.map Hit.id := by
  induction hs generalizing os with
  | nil => cases ok; exact ⟨.nil,rfl⟩
  | cons h hs ih =>
    cases first : payload program h <;> cases rest : hs.mapM (payload program) <;>
      simp [List.mapM_cons,first,rest] at ok
    subst os; obtain ⟨runs,ids⟩ := ih _ rest
    obtain ⟨slot,yes⟩ := original _ _ state first
    exact ⟨.cons yes runs,by simp [slot,ids]⟩

theorem application (atoms : List Atom) (head : String) (vs : List Atom) (env : Subst) (i : Nat)
    (state : Effects.State) (io : Eval.ioHead head=false) (lib : StdLib.known head=false)
    {out : List (Nat × Atom)} (ok : issue atoms head vs=some out) :
    out.map Prod.fst=(hits atoms head vs).map Hit.id ∧
    (Eval.theory (SpaceSemantics.index atoms)).MultiStep
      {state,control:=.arguments env (.function head) [] vs i} (Eval.finished state (out.map Prod.snd) [] []) := by
  let c : Eval.Configuration := {state,control:=.arguments env (.function head) [] vs i}
  have next := PeTTaAddressedEquationBranch.schedules atoms c head vs rfl io lib
  cases eq : hits atoms head vs with
  | nil => simp [issue,eq] at ok
  | cons h hs =>
    have word : (h::hs).mapM (payload (SpaceSemantics.index atoms))=some out := by simpa [issue,eq] using ok
    obtain ⟨runs,ids⟩ := sequence_ _ state _ _ word
    refine ⟨ids,.step (Eval.step_transition next) ?_⟩
    simpa [c,dispatch,eq] using Eval.pure_sequence_answers (SpaceSemantics.index atoms) state _ _ [] runs

variable {R : Type} [DecidableEq R] [Hashable R]
/-- Only the caller who explicitly supplies this word to saturation runs
these rules. No scan of the data space for possible code is performed. -/
def run {w : Nat} (key : R → Fin w) (fact : Atom → Option R)
    (atoms : List Atom) (head : String) (vs : List Atom) (seeds : List R) (fuel : Nat) := do
  let offers ← issue atoms head vs
  let cs ← offers.mapM (PeTTaQuotedClosure.decode fact)
  WeightedSaturationRounds.guest (PeTTaQuotedClosure.system R) (PeTTaQuotedClosure.syntax_ R) key
    (PeTTaQuotedClosure.entries cs) seeds fuel

theorem explicit_call {w : Nat} (key : R → Fin w) (fact : Atom → Option R)
    (atoms : List Atom) (head : String) (vs : List Atom) (seeds : List R) (fuel : Nat) :
    run key fact atoms head vs seeds fuel =
      (issue atoms head vs).bind (fun offers => (offers.mapM (PeTTaQuotedClosure.decode fact)).map (fun cs =>
        let rules := WeightedSaturationRounds.rules (PeTTaQuotedClosure.system R) (PeTTaQuotedClosure.syntax_ R)
          (PeTTaQuotedClosure.entries cs)
        let result := bounded rules seeds.toFinset fuel
        (WeightedSaturationRounds.facts result.1,result.2))) := by
  cases a : issue atoms head vs with
  | none => simp [run,a]
  | some offers =>
    cases b : offers.mapM (PeTTaQuotedClosure.decode fact) with
    | none => simp [run,a,b]
    | some cs =>
      have adm : WeightedSaturationRounds.admitted (PeTTaQuotedClosure.system R) (PeTTaQuotedClosure.entries cs)=true :=
        (WeightedSaturationRounds.admitted_iff ..).mpr (fun _ _ => rfl)
      simp [run,a,b,WeightedSaturationRounds.public_exact,adm]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataBodies
