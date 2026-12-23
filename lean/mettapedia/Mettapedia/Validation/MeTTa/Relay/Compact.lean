module

public import Mettapedia.Validation.GSLT.KeyedHypotheses
public import Mettapedia.Tools.Formats.GSLT.Comprehension

/-!
# Receiving closed descriptions of compact sets

Require a replay in the selected source presentation and an independent
reading of the submitted expression. Neither one substitutes for the
other. A raw equality about a syntactic object is not such a request.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.Compact

open Mettapedia.Validation.GSLT.InferenceReceipt (Order)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.SetTheory.Hyperuniverse (N)
open Mettapedia.SetTheory.Hyperuniverse.PositiveTests
open Mettapedia.Tools.Formats.GSLT
open Transport (Stage Certified)

/-- A positive unary predicate names its extension. -/
def object : String → List Pattern → Option Pattern
  | "denotes",[t] => some t
  | "positive",[.apply "TestAt" [b]] => some (.apply "Collect" [b])
  | _,_ => none

def Denotes (op : String) (args : List Pattern) (p : N) : Prop :=
  ∃ e, object op args = some (Comprehension.write e) ∧
    ∃ f, Interprets f ∧ f e = p

theorem unique_reading {op : String} {args : List Pattern} {e : Expression}
    (ok : (object op args).bind Comprehension.read = some e) (p : N) :
    Denotes op args p ↔ value e = p := by
  constructor
  · rintro ⟨u,eq,f,hf,rfl⟩
    rw [eq,Option.bind_some,Comprehension.read_write] at ok
    rw [← Option.some.inj ok,hf.unique]
  · intro eq
    obtain ⟨t,h,valid⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨e,by rwa [Comprehension.write_read _ _ valid],value,interprets,eq⟩

def replay (S : Stage) (o : Order S.program) (level : Nat) (op : String)
    (args : List Pattern) (proof sub : Atom) :
    Except String (Certified S × Expression) := do
  let some e := (object op args).bind Comprehension.read
    | throw "no positive compact interpretation"
  let c ← Mettapedia.Validation.GSLT.InferenceReceipt.Keyed.replay S o level op args proof sub
  return (c,e)

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (declIndex)

/-- The same requested arguments occur in the derivation and the
unique interpretation, not one statement per route. -/
theorem replay_sound {S : Stage} {o : Order S.program} {level : Nat} {op : String}
    {args : List Pattern} {proof sub : Atom} {c : Certified S} {e : Expression}
    (ok : replay S o level op args proof sub = .ok (c,e)) :
    c.Supported ∧
    (∃ j, declIndex S.heads op = some j ∧
      c.goal = ⟨(0:Nat),[],(j,args)⟩ ∧ Answer S.model S.heads S.rules c.goal) ∧
    (∀ p : N, Denotes op args p ↔ value e = p) := by
  unfold replay at ok
  split at ok
  · rename_i expr found
    obtain ⟨a,yes,rfl'⟩ := Except.bind_eq_ok ok
    cases rfl'
    have h := Mettapedia.Validation.GSLT.InferenceReceipt.Keyed.replay_sound yes
    exact ⟨h.1,h.2,unique_reading found⟩
  · contradiction

end Mettapedia.Validation.MeTTa.Relay.Compact
