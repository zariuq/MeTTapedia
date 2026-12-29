module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualOrdinary
public meta import Mettapedia.GSLT.Compilation.Correctness.ContextualOrdinary
public meta import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms

/-!
# Local and forward judgment signatures

The rule for `holds` infers the type of `P` from its application to
the bound `x` alone. A later sort occurs in the signature of `ask`.
Only a reference to that judgment can move this rule past the sort
declaration, including a reference inside a local premise.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.InferenceScope

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule Pattern)
open DependentJudgments
open JudgmentTelescopes (Header)
open MovementTelescopes (Selection)
open LbnfDecode (Decode)

def abstraction : GrammarRule where
  label := "Abs"
  category := "A"
  params := [.abstractionNamed (some "x") "p" (.arrow (.base "A") (.base "A"))]
  syntaxPattern := []

def holds : Header := ⟨"holds",[⟨"",[],.name "A"⟩],[],.ordinary,some 2,false⟩

def ask : Header := ⟨"ask",[⟨"",[],.name "B"⟩],[],.ordinary,some 3,false⟩

def goal : Judgments.Call :=
  ⟨"holds",[.apply "Abs" [.lambda (some "x") (.apply Pattern.evalHead [.fvar "P",.bvar 0])]]⟩

def page (ps : List Judgments.Premise) (later : List Header := [ask]) : Selection where
  target := ["Capture"]
  parts := [.objects (.types [.plain "A"]),.objects (.terms [abstraction] []),.judgments [holds],
    .objects (.types [.plain "B"]),.judgments later]
  sites := [⟨⟨[],0,"Capture",3,0,0⟩,.inference ⟨"Start",[],ps,goal,none,[]⟩,2⟩]
  distinct := by simp

def advice : Motion.Advice := fun e _ => Motion.synthesize e (Motion.allowance e)

def lower (s : Selection) : Decode Motion.Theory := do
  Motion.compile (← Ordinary.resolve s advice) advice

/-- Check both the precise inferred domain and the subsequent reading
of the rule in the dependent signature. -/
def reading (s : Selection) : Option Nat := do
  let [site] := (← (lower s).toOption).source.sites | none
  let .inference r := site.statement | none
  let [⟨"P",[],.arrow (.name "A") (.name "A")⟩] := r.arguments | none
  return site.afterObjects

def localCall (head : String) : Judgments.Call := ⟨head,[.fvar "y"]⟩

def nested (head : String) : Judgments.Premise :=
  .fresh "y" (.base "B") [.assuming goal [.call (localCall head)]]

#guard reading (page [] []) == some 2
#guard reading (page []) == some 2

-- The unused header cannot bring B into the scope of a local binder.
#guard reading (page [.fresh "y" (.base "A") [.call goal]]) == some 2
#guard (lower (page [.fresh "y" (.base "B") [.call goal]])).toOption.isNone

-- Each of these rules uses the later judgment in just one place.
#guard reading (page [.fresh "y" (.base "B") [.assuming (localCall "ask") [.call goal]]]) == some 3
#guard reading (page [nested "ask"]) == some 3
#guard reading (page [nested "not:ask"]) == some 3

-- Looking ahead cannot invent a judgment or repair a missing input.
#guard (lower (page [nested "ask"] [])).toOption.isNone
#guard (lower (page [nested "not:ask"] [])).toOption.isNone
#guard (lower (page [.call ⟨"ask",[]⟩])).toOption.isNone
#guard (lower (page [.call ⟨"not:ask",[]⟩])).toOption.isNone

-- The full signature is checked even when an ill-scoped header is unused.
#guard (Ordinary.resolve (page [] [{ask with afterObjects := some 2}]) advice).toOption.isNone

#print axioms Ordinary.inferenceSignatures_find

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.InferenceScope
