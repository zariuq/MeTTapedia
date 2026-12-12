module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaAddressedEquationBranch
public import Mettapedia.Languages.MeTTa.PeTTa.EvalOnTheStep
import all Mettapedia.Languages.MeTTa.PeTTa.ConfigurationLanguageDef

/-! # Supplying PeTTa's compiled application port from the captured atoms

Keep the authored evaluator's wire format. Its application input no longer
has to be answered by running `Eval.application`: decode the two inputs,
read the user declarations, and return the resulting control. Malformed
requests have no answer (as before). Other services are not replaced.
This replacement computes the relation; it does not remove a premise from
the compiled syntax, nor interpret absence in a changing space. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStoredApplicationHost
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.OSLFCore.Bridge (GroundData.encode GroundData.decode)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (index)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

def answer (atoms : List Atom) : List Pattern → List (List Pattern)
  | [fn,args,_] => Option.toList (do
      let .grounded (.string head) ← GroundData.decode fn | none
      let .expression values ← GroundData.decode args | none
      pure [fn,args,GroundData.encode (ConfigurationEncoding.controlData
        (PeTTaStoredApplication.dispatch atoms head values))])
  | _ => []

open Mettapedia.Languages.MeTTa.PeTTa.ConfigurationLanguageDef (results)
open Mettapedia.Languages.MeTTa.PeTTa.ConfigurationLanguageDef (encoded)
open Mettapedia.Languages.MeTTa.PeTTa.ConfigurationLanguageDef (text?)
open Mettapedia.Languages.MeTTa.PeTTa.ConfigurationLanguageDef (list?)
open Mettapedia.Languages.MeTTa.PeTTa.ConfigurationLanguageDef (atom?)

/-- Every input, including a bad tag, arity or noncanonical encoding.
The output position is treated exactly as in the actual relation. -/
theorem answer_exact (atoms : List Atom) (request : List Pattern) :
    answer atoms request = ConfigurationLanguageDef.relationRows (index atoms) "petta-application" request := by
  match request with
  | fn::args::out::[] =>
    simp only [answer,ConfigurationLanguageDef.relationRows,results,text?,list?,atom?,encoded,
      PeTTaStoredApplication.dispatch_exact]
    cases GroundData.decode fn with
    | none => rfl
    | some a =>
      cases a with
      | grounded g => cases g <;> first | rfl | cases GroundData.decode args with
        | none => rfl
        | some a => cases a <;> rfl
      | _ => rfl
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl

def env (atoms : List Atom) : RelationEnv where
  tuples name request := if name = "petta-application" then answer atoms request
    else ConfigurationLanguageDef.relationRows (index atoms) name request

theorem env_exact (atoms : List Atom) : env atoms = ConfigurationLanguageDef.relationEnv (index atoms) := by
  unfold env ConfigurationLanguageDef.relationEnv
  congr 1; funext name x
  by_cases h : name="petta-application"
  · subst name; exact answer_exact atoms x
  · simp [h]

def fnWire (head : String) := GroundData.encode (.grounded (.string head))
def argsWire (args : List Atom) := GroundData.encode (.expression args)
def resultWire (c : Eval.Control) := GroundData.encode (ConfigurationEncoding.controlData c)

/-- This check compares complete controls (including a partial, an arity
fault or a sequence of activations), not the set of printed answers. -/
theorem tuple_iff (atoms : List Atom) (head : String) (values : List Atom) (hole : Pattern) (result : Eval.Control) :
    [fnWire head,argsWire values,resultWire result] ∈ answer atoms [fnWire head,argsWire values,hole] ↔
      result = PeTTaStoredApplication.dispatch atoms head values := by
  simp [answer,fnWire,argsWire,resultWire,OSLFCore.Bridge.GroundData.encode_injective.eq_iff,
    ConfigurationEncoding.controlData_injective.eq_iff]

open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (programSystem specialized rows relationGraph)
open RuleSyntax.Presentation.Schematic (SState)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)

open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RuleDomains.ClosedValues (ground)

/-- The value a compiled application request receives is precisely the
control its authorized pinned-catalogue firing publishes. A denied write
cannot publish even a correctly computed wire answer. -/
theorem tuple_and_authority_iff_firing (atoms : List Atom) (c : Eval.Configuration)
    (head : String) (values : List Atom) (hole : Pattern) (result : Eval.Control) (can : Write Nat → Bool)
    {binds : Subst} {i : Nat} (site : c.control = .arguments binds (.function head) [] values i)
    (io : Eval.ioHead head = false) (lib : StdLib.known head = false) :
    let dst : Address Nat := (atoms.length,[])
    let st := PeTTaAddressedEquationBranch.roots atoms (PeTTaAddressedEquationBranch.packet c.control)
    let out := {st with label := Function.update st.label atoms.length (PeTTaAddressedEquationBranch.packet result)}
    ([fnWire head,argsWire values,resultWire result] ∈ answer atoms [fnWire head,argsWire values,hole] ∧
      can (.put dst (PeTTaAddressedEquationBranch.packet result))=true) ↔
      ∃ k', Fires (E := Extensions.identity.{0,0,0,0} ground)
        (.parts RulePositions.top (CataloguePublication.code
          ((PeTTaAddressedEquationBranch.reads id atoms).map Prod.snd)
          (PeTTaAddressedEquationBranch.packet c.control)
          (PeTTaAddressedEquationBranch.packet (PeTTaStoredApplication.dispatch atoms head values)))) ground
        (Interchange.state () [] st) (Interchange.state () k' out) (CataloguePublication.onlyAt dst can) := by
  intro dst st out
  have pub := PeTTaAddressedEquationBranch.root_replay atoms c head values site io lib can result
  dsimp only at pub
  rw [pub,tuple_iff,PeTTaAddressedEquationBranch.schedules atoms c head values site io lib]
  constructor
  · rintro ⟨rfl,grant⟩; exact ⟨rfl,grant⟩
  · rintro ⟨h,grant⟩; exact ⟨(congrArg Eval.Configuration.control (Option.some.inj h)).symm,grant⟩

noncomputable def system (O : Type) [DecidableEq O] (atoms : List Atom) : GSLT :=
  programSystem O (specialized rows (relationGraph
    (QueryRulesOnTheStep.relations (env atoms) ConfigurationLanguageDef.language))
    {ρ | ρ ∈ EvalOnTheStep.compiledRules})

/-- Completed runs of the existing compiled evaluator using the replacement
port. The guest sees its actual return list and final state, not just
membership of one possible answer. -/
theorem returns {O : Type} [DecidableEq O] [Infinite O] (atoms : List Atom)
    (bindings : Subst) (before after : Effects.State) (expression : Atom) (answers : List Atom)
    {start : SState O}
    (shown : EvalOnTheStep.Shows {state := before,control := .evaluate bindings expression} start) :
    Eval.Returns (index atoms) bindings before expression after answers ↔
      ∃ final, (system O atoms).MultiStep start final ∧ EvalOnTheStep.Shows (Eval.finished after answers [] []) final := by
  unfold system
  rw [env_exact]
  exact EvalOnTheStep.returns_on_the_step _ _ _ _ _ _ shown

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStoredApplicationHost
