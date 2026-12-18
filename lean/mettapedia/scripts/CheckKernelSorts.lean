import Mettapedia.GSLT.Compilation.Correctness.SortEvidence
import Mettapedia.Validation.GSLT.KernelSorts
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations
import Mettapedia.Languages.Lean.KernelModule.Source

/-!
Run `lake env lean --run scripts/CheckKernelSorts.lean`.
The supplied relations only specify sorts. This checks every source
rule independently of any implementations of the seven relations.
-/

set_option autoImplicit false

namespace CheckKernelSorts

open Mettapedia.Languages.Lean.KernelModule
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.Validation.GSLT.KernelSorts (providers usingEnvironment)

abbrev Port := String ⊕ Judgments.Claim

def request {S : Type} : ParametricDecode.Hypothesis S → Except String Port
  | .call c => return .inl c.head
  | .proving c [] none .. => return .inr c
  | _ => throw "expected a step or an external relation"

def checkCompiled {H : Sorts} (d : ParametricDecode.Declarations H)
    (r : Scheme H ParametricDecode.Rule) : Except String (Nat × Nat) := do
  let .ok selected := ParametricSource.site d r | throw "no contextual inference for this rule"
  let code := selected.compile.body
  let label := fun h : ParametricSource.Head d =>
    h.elim (fun i => (Sum.inl (d.judgments.get i).body.form.label : Port)) Sum.inr
  let calls := code.read.map (fun p => label p.head.index)
  unless calls = (← r.body.hypotheses.mapM request) do
    throw "the compiled rule changed its ordered premises"
  unless code.produce.map (fun p => label p.head.index) = [.inr (.holds .step)] do
    throw "the compiled rule did not publish exactly one transition"
  return (calls.countP (·.isRight),calls.countP (·.isLeft))

def inspect : IO Unit := do
  let c ← IO.ofExcept LeanKernel.language
  let observed ← IO.ofExcept (ParametricRelations.infer c.signature)
  unless observed.length = providers.length && providers.all
      (fun p => observed.lookup p.1 == some p.2) do
    throw (IO.userError "the inferred external signatures differ from the environment")
  let linked ← IO.ofExcept (usingEnvironment c)
  let some b := kernelLayer? LeanKernel.module | throw (IO.userError "the selected theory or its imports changed")
  let ⟨⟨[⟨"KernelPrim.module", "prim"⟩], "LeanKernel",
       [⟨"Kernel", [⟨"p", ["prim", "Prim"]⟩], .ref "p"⟩,
        ⟨"Standalone", [], .apply ["Kernel"] [.apply ["prim", "Prim"] []]⟩],
       some (["Standalone"], [])⟩,
     [("Kernel", [.types _, .terms _, .rewrites own]), ("Standalone", [])]⟩ :=
      LeanKernel.source | throw (IO.userError "the authored source structure changed")
  unless b.rules.map (·.body.label) = own.map (·.body.label) do
    throw (IO.userError "an entry selected different operational bodies")
  let d := linked.signature
  let mut groups := 0
  let mut annotations := 0
  let mut failures := 0
  let mut steps := 0
  let mut relations := 0
  for r in d.rules do
    annotations := annotations + r.body.instances.length
    match SortEvidence.ruleGroups d r with
    | .error msg =>
      failures := failures + 1
      IO.eprintln s!"{r.body.label} {msg}"
    | .ok uses =>
      groups := groups + (SortEvidence.polymorphic uses).length
      let (n,m) ← IO.ofExcept ((checkCompiled d r).mapError fun msg => s!"{r.body.label} {msg}")
      steps := steps+n
      relations := relations+m
  let prim ← IO.ofExcept (KernelPrim.language.mapError reprStr)
  let some rows := ParametricBodies.projected? [(("KernelPrim.module","Prim"),prim.rewrites)]
      LeanKernel.source | throw (IO.userError "the operational projection failed")
  unless rows.map (·.name) = d.rules.map (·.body.label) do
    throw (IO.userError "the checked and operational projections disagree on rule order")
  IO.println s!"{d.rules.length} rules, {groups} polymorphic applications, {annotations} explicit"
  IO.println s!"{steps} step premises, {relations} external relation premises"
  unless failures = 0 do throw (IO.userError s!"{failures} rules failed reconstruction")

end CheckKernelSorts

def main : IO Unit := CheckKernelSorts.inspect
