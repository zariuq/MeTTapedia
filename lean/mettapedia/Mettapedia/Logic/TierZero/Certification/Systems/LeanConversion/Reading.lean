module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Algebra

/-! # The two authored clauses

The input expressions are supplied in two external positions. This keeps
the proof independent of serialization. The comparison under a binder
sees exactly the chosen reduct or proposition and the original arguments. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open ProofLanguage


open Value Methods

/-- Contracts for the basic operations. Symmetry and transitivity
belong to the comparison. A type change transports a judgment. -/
structure Laws (m : Methods) : Prop where
  parts : ∀ {s t a}, m.parts s t a → m.ask s t a
  fn : ∀ {s t a}, m.functionEta s t a → m.ask s t a
  record : ∀ {s t a}, m.structureEta s t a → m.ask s t a
  head : ∀ {b s t a}, m.head b s t a → m.ask s t a
  change : ∀ {s t a b}, m.change a b → m.ask s t a → m.ask s t b
  trans : ∀ {s r t a}, m.ask s r a → m.ask r t a → m.ask s t a
  symm : ∀ {s t a}, m.ask s t a → m.ask t s a
  proofs : ∀ {s t p}, m.proposition p → m.ask s s p → m.ask t t p → m.ask s t p

/-- The two ways of passing a typed intermediate. -/
def GoesLeft (m : Methods) (b : Bool) (x y T : Expr) :=
  ∃ w B, m.head b x w T ∧ m.ask w y B ∧ m.change B T

def GoesRight (m : Methods) (b : Bool) (x y T : Expr) :=
  ∃ w B, m.head b y w B ∧ m.ask x w T ∧ m.change B T

def ByProof (m : Methods) (x y p : Expr) :=
  m.ask x x p ∧ m.proposition p ∧ ∃ q, m.ask y y q ∧ m.change q p

def Offers (m : Methods) (x y T : Expr) :=
  m.parts x y T ∨ GoesLeft m false x y T ∨ GoesRight m false x y T ∨
  GoesLeft m true x y T ∨ GoesRight m true x y T ∨ ByProof m x y T ∨
  m.functionEta x y T ∨ m.structureEta x y T

namespace Laws
variable {m : Methods} (ok : Laws m)
include ok

theorem fromLeft {x y T : Expr} {b : Bool} (h : GoesLeft m b x y T) : m.ask x y T := by
  obtain ⟨_,_,step,rest,hc⟩ := h
  exact ok.trans (ok.head step) (ok.change hc rest)

theorem fromRight {x y T : Expr} {b : Bool} (h : GoesRight m b x y T) : m.ask x y T := by
  obtain ⟨_,_,step,rest,hc⟩ := h
  exact ok.trans rest (ok.symm (ok.change hc (ok.head step)))

theorem offers {x y T : Expr} (h : Offers m x y T) : m.ask x y T := by
  rcases h with p | l | r | l | r | ⟨hp,prop,_,hq,hc⟩ | f | s
  · exact ok.parts p
  · exact ok.fromLeft l
  · exact ok.fromRight r
  · exact ok.fromLeft l
  · exact ok.fromRight r
  · exact ok.proofs prop hp (ok.change hc hq)
  · exact ok.fn f
  · exact ok.record s

end Laws

def query : Pattern := .apply "compare" [.bvar 0,.bvar 1]
def operands : String → Pattern
  | "s" => .bvar 0
  | "t" => .bvar 1
  | _ => .bvar 2

def first : RewriteRule := definition.rewrites[0]'(by decide)
def second : RewriteRule := definition.rewrites[1]'(by decide)
def program : Pattern := answerTerm first operands

theorem starts : Rewrites definition query program :=
  instantiate (c := first) (List.getElem_mem (by decide)) operands

theorem calls (m : Methods) (s t : Expr) :
    (eval m.model (stateValuation m.model) [term s,term t] query).types = {a | m.ask s t a} := by
  ext a
  change (∃ x y, some s = some x ∧ some t = some y ∧ m.ask x y a) ↔ _
  simp

/-- Read the alternatives from the parsed right side. -/
theorem branches (m : Methods) (s t : Expr) (a : Expr) :
    a ∈ (eval m.model (stateValuation m.model) [term s,term t] program).types ↔
      Offers m s t a := by
  change a ∈ (answer m.model first (fun name _ =>
    term (if name = "s" then s else t))).types ↔ _
  rw [answer_of_closed (List.all_eq_true.mp closed_operands first (List.getElem_mem (by decide)))]
  simp [first,definition,eval,evalList,model,op,binary,unary,reduce,askAt,proofs,convert,
    left,right,opened,result,term,Offers,GoesLeft,GoesRight,ByProof]

theorem includes {m : Methods} (ok : Laws m) : Includes Covers m.model definition := by
  intro c mem args
  have shape := List.all_eq_true.mp closed_operands c mem
  rw [question_of_closed shape, answer_of_closed shape]
  have two : c = first ∨ c = second := by
    simpa [first,second,definition] using mem
  rcases two with rfl | rfl
  · apply covers_result
    intro A
    cases hs : (args "s" []).arg <;> cases ht : (args "t" []).arg <;>
      simp [eval,evalList,model,op,binary,unary,reduce,askAt,proofs,convert,
        left,right,opened,result,term,hs,ht]
    rename_i x y
    simpa [Offers,GoesLeft,GoesRight,ByProof] using (ok.offers (x := x) (y := y) (T := A))
  · exact Value.refl _

theorem run_sound {m : Methods} (ok : Laws m) {p : Pattern}
    (steps : Relation.ReflTransGen (Rewrites definition) query p) (x y : Expr) :
    (eval m.model (stateValuation m.model) [term x,term y] p).types ⊆ {a | m.ask x y a} := by
  rw [← calls]
  exact (m.positive.run (includes ok) shapes m.commutes steps _).types


end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
