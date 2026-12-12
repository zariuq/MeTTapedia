module

public import Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaDataCallOnTransform
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataReads

/-! # A retained equation occurrence is not a retained interpretation of its body
A suspended alternative can keep its own equation and bindings while the
program at a subsequent body demand differs. Reusing an old data-body
classification then needs agreement at that particular use. Different
uses need not share one reached catalogue. Which catalogue the guest
assigns to a resumption remains a dialect contract. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataBodies
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open PeTTaStoredApplication (Hit)
open PeTTaQuotedEquationSelection (literal)

structure Retry where
  hit : Hit
  program : Program
  world : Effects.State

def stableAt (entry : Program) (r : Retry) :=
  ∀ name ∈ footprint r.hit.equation.body, defines entry name=defines r.program name

theorem quote_stable (p : Program) (r : Retry) {a : Atom}
    (quoted : r.hit.equation.body=.expression [.symbol "quote",a]) : stableAt p r := by
  simp [stableAt,footprint,quoted,literal]

/-- At each use compare only its original source constructor reads. The
word is a sequence of observations across the supplied uses, not a proof
that an arbitrary list of interleavings is a legal guest schedule. -/
theorem retry_word (entry : Program) (uses : List Retry) (os : List (Nat × Atom))
    (ok : uses.mapM (fun r => payload entry r.hit)=some os)
    (authority : ∀ r ∈ uses, stableAt entry r) :
    uses.mapM (fun r => payload r.program r.hit)=some os ∧
    List.Forall₂ (fun r (out : Nat × Atom) => out.1=r.hit.id ∧
      Eval.PureReturns r.program r.hit.bindings r.world r.hit.equation.body r.world out.2) uses os := by
  induction uses generalizing os with
  | nil => cases ok; exact ⟨rfl,.nil⟩
  | cons r rs ih =>
    have here := same_payload entry r.program r.hit (authority r (List.mem_cons_self ..))
    cases first : payload entry r.hit <;> cases tail : rs.mapM (fun a => payload entry a.hit) <;>
      simp [List.mapM_cons,first,tail] at ok
    subst os
    obtain ⟨rest,actual⟩ := ih _ tail (fun x mem => authority x (List.mem_cons_of_mem _ mem))
    have returned := here.symm.trans first
    exact ⟨by simp [List.mapM_cons,returned,rest],.cons (original _ _ _ returned) actual⟩

namespace Controls
def tag (h : String) (xs : List Atom) : Atom := .expression (.symbol h :: xs)
def a := Atom.symbol "a"
def flag := tag "flag" [a]
def active := tag "active" [a]
def definition_ := tag "=" [tag "flag" [.var "x"],tag "active" [.var "x"]]

/-- Installing this definition distinguishes two independently executed
guest bodies. Neither a changed version number nor a refusal is the result
being compared. -/
theorem different_evaluations (state : Effects.State) :
    Eval.PureReturns (SpaceSemantics.index []) [] state flag state flag ∧
    Eval.PureReturns (SpaceSemantics.index [definition_]) [] state flag state active ∧ flag≠active := by
  refine ⟨data_return _ [] state _ _ (by decide +kernel),?_,by decide⟩
  have yes : PeTTaDataCallOnTransform.evaluate [definition_] [] "flag" [a]=some [(0,active)] := by decide +kernel
  exact PeTTaDataCallOnTransform.returns [definition_] [] "flag" [a] state yes

/-- P-DEF-4's reached-program step, not a rescan of the outer alternatives.
The same pending body at the same control and continuation goes to a data
constructor before the installation and a function call after it. -/
theorem live_demand (c : Eval.Configuration) (focus : c.control=.evaluate [] flag) :
    (c.state.core=[] → ProgramReplay.LiveRegistry.step c =
      some {c with control := .arguments [] .data [.symbol "flag",a] [] 0}) ∧
    (c.state.core=[definition_] → ProgramReplay.LiveRegistry.step c =
      some {c with control := .arguments [] (.function "flag") [a] [] 0}) := by
  constructor <;> intro here <;> rw [ProgramReplay.LiveRegistry.step_eq_indexed,here] <;> simp only [Eval.step,focus] <;> rfl

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataBodies
