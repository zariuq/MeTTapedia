module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordControls
public meta import Mettapedia.GSLT.Compilation.EvaluationLocalWordControls
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordBeta
public meta import Mettapedia.GSLT.Compilation.EvaluationLocalWordBeta
public import Mettapedia.GSLT.Control.LocalStrategyCycles
public meta import Mettapedia.GSLT.Control.LocalStrategyCycles

/-! # Forced infinite computations on the seven authored lambda machines -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Divergence
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy (cycles reachesCycle Evaluates)
open Controls (Words.library Words.document)

def keys := ["ByName","ByValue","HeadSpine","Applicative","Normal","HybridNormal","HybridApplicative"]

def load (key : String) := compileLocal Controls.Words.library Controls.Words.document key (some "calculus.Lambda")

def selfApply := Pattern.apply "Lam" [.lambda none (.apply "App" [.bvar 0,.bvar 0])]
def omega := Pattern.apply "App" [selfApply,selfApply]
def discarded := Pattern.apply "App" [.apply "Lam" [.lambda none (.fvar "a")],omega]

inductive Argument where
  | returns (depth : Nat)
  | entersCycle (prefixLen : Nat)
  deriving Repr, DecidableEq

structure Certificate where
  key : String
  period : Nat
  argument : Argument
  deriving Repr, DecidableEq

def certificates : List Certificate := [
  ⟨"ByName",5,.returns 6⟩,⟨"ByValue",7,.entersCycle 3⟩,⟨"HeadSpine",9,.returns 8⟩,
  ⟨"Applicative",19,.entersCycle 5⟩,⟨"Normal",5,.returns 6⟩,⟨"HybridNormal",9,.returns 8⟩,
  ⟨"HybridApplicative",15,.entersCycle 3⟩]

def checkArgument (p : Program) (c : Certificate) : Bool :=
  match c.argument with
  | .entersCycle n => reachesCycle p.interface c.key discarded n c.period
  | .returns n => Control.LocalStrategy.returnedAt p.interface c.key discarded n == some (Pattern.fvar "a")

def lambdaNames : Beta.Names := ⟨"App","Lam","body","argument",false⟩

theorem certificate_keys : certificates.map Certificate.key = keys := rfl

structure Receipt (c : Certificate) where
  program : Program
  loaded : load c.key = .ok program
  betaTable : program.presentation.rewrites.map Beta.read = [some lambdaNames]
  loop : cycles program.interface c.key omega c.period = true
  argument : checkArgument program c = true

/-- Each successful call constructs the evidence for the actual module
selection and forced machine cycle. Only concrete successor lists with one
occurrence can establish a certificate. -/
def verify (c : Certificate) : Except String (Receipt c) :=
  match h : load c.key with
  | .error e => .error e
  | .ok p =>
    if table : p.presentation.rewrites.map Beta.read = [some lambdaNames] then
      if loop : cycles p.interface c.key omega c.period = true then
        if entry : checkArgument p c then
          .ok ⟨p,h,table,loop,entry⟩
        else .error "the forced prefix did not reach the stated return or cycle"
      else .error "the proposed period did not return to the same root call"
    else .error "the selected theory has a different beta rule"

#guard certificates.all (fun c => (verify c).toOption.isSome)

/-- The compiled root scan has its exact beta witness on every term.
No finite source derivation can return from self-application. -/
theorem Receipt.omega_never_returns {c : Certificate} (receipt : Receipt c) :
    (∀ t, receipt.program.interface.roots t = Beta.contractum lambdaNames t) ∧
      ∀ w v, ¬Evaluates receipt.program.interface c.key omega (receipt.program.interface.word c.key omega) w v := by
  have table := receipt.betaTable
  cases rows : receipt.program.presentation.rewrites with
  | nil => simp [rows] at table
  | cons r rs =>
    obtain ⟨recognized,empty⟩ := (by simpa [rows] using table : Beta.read r = some lambdaNames ∧ rs = [])
    exact ⟨Beta.scan _ (empty ▸ rows) recognized,Control.LocalStrategy.cycle_excludes _ receipt.loop⟩

theorem Receipt.omega_infinite {c : Certificate} (receipt : Receipt c) :
    ∃ run : Nat → Control.LocalStrategy.Config Pattern String String Witness c.key,
      run 0 = .search (.eval omega .nil) ∧ ∀ i,
        ((Control.LocalStrategy.machine receipt.program.interface).machine c.key).step (run i) = [run (i+1)] :=
  Control.LocalStrategy.cycle_stream _ receipt.loop

/-- A certified forced prefix enters the nonreturning argument underneath
its real continuation, ruling out publication at every future depth. -/
theorem Receipt.discarded_never_returns {c : Certificate} (receipt : Receipt c) {n}
    (prefix_ : c.argument = .entersCycle n) : ∀ w v,
      ¬Evaluates receipt.program.interface c.key discarded (receipt.program.interface.word c.key discarded) w v :=
  Control.LocalStrategy.reachesCycle_excludes _ (by simpa [checkArgument,prefix_] using receipt.argument :
    reachesCycle receipt.program.interface c.key discarded n c.period = true)

theorem Receipt.discarded_returns_exactly {c : Certificate} (receipt : Receipt c) {n}
    (prefix_ : c.argument = .returns n) (v : Pattern) :
    (∃ w, Evaluates receipt.program.interface c.key discarded (receipt.program.interface.word c.key discarded) w v) ↔
      v = .fvar "a" :=
  Control.LocalStrategy.returnedAt_exact _ (by simpa [checkArgument,prefix_] using receipt.argument :
    Control.LocalStrategy.returnedAt receipt.program.interface c.key discarded n = some (Pattern.fvar "a")) v

#guard (verify ⟨"ByName",0,.returns 6⟩).toOption.isNone
#guard (verify ⟨"ByName",4,.returns 6⟩).toOption.isNone
#guard (verify ⟨"ByName",5,.entersCycle 0⟩).toOption.isNone
#guard (verify ⟨"ByName",5,.returns 5⟩).toOption.isNone
#guard (verify ⟨"Missing",5,.returns 6⟩).toOption.isNone

section
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/LocalArgumentOrders.module" as Reordered
end

private def operandLayout (theoryName : String) := do
  let p ← (compileLocal Reordered.library Reordered.document "ByName" (some theoryName)).toOption
  let [r] := p.presentation.rewrites | none
  let n ← Beta.read r
  let a := Pattern.fvar "a"
  let redex := n.app (.apply n.abstraction [.lambda none (.bvar 0)]) a
  let [(Witness.rule 0 bs [],v)] := p.interface.roots redex | none
  return (n.functionLast,bs.map Prod.fst,v)

#guard operandLayout "left.Lambda" == some (false,["argument","body"],.fvar "a")
#guard operandLayout "right.Lambda" == some (true,["body","argument"],.fvar "a")
#guard Beta.headReady lambdaNames (.apply "Lam" []) &&
  (Beta.contractum lambdaNames (lambdaNames.app (.apply "Lam" []) (.fvar "a"))).isEmpty

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Divergence
