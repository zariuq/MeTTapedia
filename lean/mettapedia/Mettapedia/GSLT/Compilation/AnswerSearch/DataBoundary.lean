module

public import Mettapedia.Languages.MeTTa.PeTTa.CompletedCalls

/-!
# Data, applications and changing the program

The evaluator uses the head of a bare expression to decide whether
to dispatch a call. Explicit quotation always protects the entire
value. Omitting quotation requires evidence that every component
delivers the intended value and that the head is still data in the
receiving program. Checking that property before an extension is not
sufficient to authorize an unquoted occurrence after the extension.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.DataBoundary

open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open CompletedEquations
open Eval (Control ioHead)
open SpaceSemantics (Program)

variable {p : Program} {env : Subst} {syntaxList values : List Atom}

def Components (p : Program) (env : Subst) (es vs : List Atom) :=
  List.Forall₂ (fun e v => Yields p (.evaluate env e) [v]) es vs

theorem construct (known : Components p env syntaxList values) (prior : List Atom) (i : Nat) :
    Yields p (.arguments env .data syntaxList prior i) [.expression (prior ++ values)] := by
  induction known generalizing prior i with
  | nil =>
    intro w
    rw [List.append_nil]
    exact .next (.construct rfl) (.completed rfl rfl)
  | @cons a v es vs head _ tail =>
    intro w
    refine (push_iff (d := .evaluate env a) (.argument env .data es prior i)
      (fun ys => .sequence (ys.map fun t => .arguments env .data es (prior ++ [t]) (i+1)) [])
      (.evaluated_argument rfl rfl) (fun _ _ => .argument_return rfl rfl)).mpr ?_
    refine ⟨_,_,head w,sequence_iff.mpr (batch_singleton_iff.mpr ?_)⟩
    simpa only [List.append_assoc,List.singleton_append] using tail (prior ++ [v]) (i+1) w

structure DataHead (p : Program) (f : String) (args : List Atom) : Prop where
  plain : DeclarativeSpec.controlForm (.expression (.symbol f :: args)) = false
  inert : (ioHead f || StdLib.known f || p.equations.any (·.head == f)) = false

theorem data {f : String} (safe : DataHead p f syntaxList)
    (known : Components p env syntaxList values) :
    Yields p (.evaluate env (.expression (.symbol f :: syntaxList)))
      [.expression (.symbol f :: values)] := by
  have all : Components p env (.symbol f :: syntaxList) (.symbol f :: values) :=
    .cons (.symbol _ _ _) known
  intro w
  exact .next (.data_enter rfl safe.plain safe.inert) (construct all [] 0 w)

/-- The executable content of a quoted value is irrelevant, including
the case where it starts with the name of a primitive or user equation. -/
theorem literal (p : Program) (value : Atom) :
    Yields p (.evaluate [] (.expression [.symbol "quote",value])) [value] := by
  simpa only [Mettapedia.Languages.ProcessCalculi.MORK.applySubst_nil] using Yields.quote p [] value

def empty : Program where
  equations := []
  declarations := []

def extended : Program where
  equations := [⟨"sprout",[],.symbol "tree"⟩]
  declarations := []

def seed : Atom := .expression [.symbol "sprout"]

theorem extension_changes_reading :
    DataHead empty "sprout" [] ∧ ¬ DataHead extended "sprout" [] ∧
    Yields empty (.evaluate [] seed) [seed] ∧
    Yields extended (.evaluate [] seed) [.symbol "tree"] ∧
    Yields extended (.evaluate [] (.expression [.symbol "quote",seed])) [seed] := by
  have safe : DataHead empty "sprout" [] := ⟨rfl,rfl⟩
  have ordinary : OrdinaryCall extended "sprout" [] := ⟨rfl,rfl,rfl,List.mem_cons_self⟩
  refine ⟨safe,fun h => Bool.noConfusion (show true = false from h.inert),
    data safe .nil,?_,literal _ _⟩
  intro w
  apply (supplied_call_iff ordinary).mpr
  rw [show Eval.clauses extended "sprout" [] = [.evaluate [] (.symbol "tree")] from by
    simp [extended,Eval.clauses,SpaceSemantics.matchValue.matchValues]]
  exact batch_singleton_iff.mpr (Yields.symbol _ _ _ _)

end Mettapedia.GSLT.Compilation.AnswerSearch.DataBoundary
