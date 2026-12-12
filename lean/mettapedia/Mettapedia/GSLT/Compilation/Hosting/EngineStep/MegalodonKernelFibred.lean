module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness
public import Mettapedia.Languages.Megalodon.FibredJoin

/-!
# The hosted Megalodon kernel derives the fibred conversion

The kernel text, read as a theory of the transform step, derives `conv` between two plain terms
exactly when their translations are `ConvLazy` (`megalodonKernel_conv_iff_convLazy`). On formed
propositions, `ConvLazy` is the fibred conversion of the kernel's computation steps
(`FibredJoin.convLazy_iff_fibred`). So the hosted kernel's `conv` is the fibred conversion
(`megalodonKernel_conv_iff_fibred`): an untyped derivation decides exactly the conversion
generated, at each context, by the steps between formed propositions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelFibred

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Text TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelConversion
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelCompleteness (Plain)
open Mettapedia.Languages.Megalodon
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.KernelModel
open Mettapedia.Languages.Megalodon.JoinConversion (TmStep)
open Mettapedia.Logic.Relation.Fibred

/-- **The hosted kernel's `conv` is the fibred conversion.** Under the sorted reading, for two
plain terms translating to formed propositions, the kernel text derives `conv` between them exactly
when the fibred conversion of the kernel's steps relates their translations at their context. -/
theorem megalodonKernel_conv_iff_fibred {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk .sorted env kt store) (entries : StoreHasDefs env.tt store)
    {Γ : List (String × TTerm)} (hΓ : CtxDOk Γ) {P Q : TTerm} (plainP : Plain P) (plainQ : Plain Q)
    {ds gs : List Nat} {ts : TpList} (hts : PlainCtx ts) {p' q' : Tm}
    (hp : toTm .sorted [] ds gs P = some p') (hq : toTm .sorted [] ds gs Q = some q')
    (bcp : tmBindClosed p' = true) (bcq : tmBindClosed q' = true)
    (gp : TmGenProp env ts p') (gq : TmGenProp env ts q') :
    SDerivable (MegalodonTheory .sorted store) Γ (.app "conv" [P, Q]) ↔
      Conversion (stepDeclaration (TmStep env.tt) (FibredJoin.Formed env)) ts
        ⟨p', hts, gp, bcp⟩ ⟨q', hts, gq, bcq⟩ :=
  (megalodonKernel_conv_iff_convLazy henv hkt hacyc hstore entries hΓ plainP plainQ hts hp hq bcp
    bcq gp gq).trans
    (FibredJoin.convLazy_iff_fibred henv hacyc (x := ⟨p', hts, gp, bcp⟩) (y := ⟨q', hts, gq, bcq⟩))

/-! ## Axiom audit -/

#print axioms megalodonKernel_conv_iff_fibred

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelFibred
