module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Separators
public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Scoped
public import Mettapedia.GSLT.Compilation.Correctness.RedexSupport
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.Tools.KernelReflexivity
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.Parsing.ParserProfileSemantics
import all Mettapedia.GSLT.Parsing.ParserProfileSemantics
public meta import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
import all Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionCarrierPolicy
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionCarrierPolicy
public meta import Mettapedia.GSLT.LanguageDef.PositiveInterface
import all Mettapedia.GSLT.LanguageDef.PositiveInterface
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticSignature
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticSignature
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
import all Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public meta import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Presentation
import all Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Presentation
public meta import Mettapedia.OSLF.MeTTaIL.Substitution
import all Mettapedia.OSLF.MeTTaIL.Substitution
public meta import Mettapedia.OSLF.MeTTaIL.CollectionLaws
import all Mettapedia.OSLF.MeTTaIL.CollectionLaws
public meta import Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
public meta import Mettapedia.GSLT.LanguageDef.LanguageSortInference
import all Mettapedia.GSLT.LanguageDef.LanguageSortInference
public meta import Mettapedia.GSLT.LanguageDef.LogicExtension
import all Mettapedia.GSLT.LanguageDef.LogicExtension
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.Repr

@[expose] public section

/-!
# A separator on a language elaborated from its authored module

The module `CommBasic` below is the module text the runtime observer loads: processes `Nil`, a bag
`Par` with flattening and unit `Nil`, an output `Out(x, z)`, an input `Inp(x, ^body)` whose body is
an abstraction over names, two names `A` and `B`, the communication rule `Comm` and the congruence
`ParCong`. Module elaboration gives its `LanguageDef.Source`; the quoted language is certified against the
elaborated value (`language_loaded`) and validated (`language_valid`). With no relation provider and
the presentation reading it is a stage of the filtered execution (`authored`), so the soundness of
compiled certificates, `Scoped.compiled_sound`, applies to it as it stands.

The separator is the one the runtime presents for this module: the context `{ [] | a(y).0 }`, the
test `⟨⟩⊤`, the endpoints `a<a>` and `0`. The plugged output fires `Comm` (`comm_checked`, `fires`);
the plugged inert process has no step modulo the collection laws, because no representative contains
an output (`quiet`, by the constructor-support check of `RedexSupport`). The certificate
(`certificate`) separates in the source semantics (`separated`, `separated_fired`).

Negative controls: without the context neither endpoint can step (`identity_silent`), the experiment
does not separate in the other orientation (`reversed_fails`), and a hole of process sort under a
name slot is not a typed context (`out_of_sort_refused`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Authored

open HennessyMilner (Formula)
open IndexedOperational (logic)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open ModalReceipts (Question Readings Receipt Supplied)
open Scoped (typedContexts fired sourceLogic)

section Declarations

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

Module CommBasic {
  Theory CommBasic() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "Nil" .  |- "0" : Proc;
      "Par" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "Nil"];
      "Out" . x:Name, z:Name |- x "<" z ">" : Proc;
      "Inp" . x:Name, ^body:[Name -> Proc] |- x "(" "y" ")" "." body : Proc;
      "A" .  |- "a" : Name;
      "B" .  |- "b" : Name;
    }
    Rewrites {
      "Comm" . x:Name, body:Proc, z:Name |- {"Inp"(x, ^.body), "Out"(x, z), ...rest} ~> {[z/#0]body, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CommBasic()
}

end Declarations

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The elaborated language as a stage -/

/-- The language of the entry theory of `CommBasic`, as module elaboration computes it. -/
def language : LanguageDef.Source := module_language_view% CommBasic.language.toOption

/-- **The quoted language is the elaborated one.** -/
theorem language_loaded : CommBasic.language.toOption = some language := by kernel_reflexivity

/-- The elaborated language passes the declaration checks. -/
theorem language_valid : language.validate = [] := by decide +kernel

/-- **The authored language as a stage**: no relation provider, the presentation reading, every
site selected. -/
def authored : IndExecution.Language := ⟨⟨language, .empty, .presentation⟩, fun _ => true⟩

/-! ## The motivating separator -/

/-- The name `a`. -/
def nameA : Pattern := .apply "A" []

/-- The name `b`. -/
def nameB : Pattern := .apply "B" []

/-- The inert process `0`. -/
def inert : Pattern := .apply "Nil" []

/-- `x<z>`: an output of `z` on `x`. -/
def send (x z : Pattern) : Pattern := .apply "Out" [x, z]

/-- `x(y).0`: an input on `x` that continues with the inert process. -/
def listen (x : Pattern) : Pattern := .apply "Inp" [x, .lambda (some "y") inert]

/-- The context `{ [] | a(y).0 }`. -/
def beside : OneHoleContext := .collection .hashBag [] .hole [listen nameA] none

/-- The state after the communication: `{ 0 }`. -/
def reduct : Pattern := .collection .hashBag [inert] none

/-- The witness of the `Comm` step at `{ a<a> | a(y).0 }`, with the bindings the matcher returns. -/
def comm : Witness :=
  .rule 0 [("z", nameA), ("rest", .collection .hashBag [] none), ("body", inert), ("x", nameA)] []

theorem beside_typed :
    Typed.checkContext authored.stage.language [] "Proc" (.base "Proc") beside = true := by
  decide +kernel

theorem send_program : Typed.Program language "Proc" (send nameA nameA) :=
  Typed.checkProgram_iff.mp (by decide +kernel)

theorem inert_program : Typed.Program language "Proc" inert :=
  Typed.checkProgram_iff.mp (by decide +kernel)

/-- **The plugged output fires `Comm`**, checked by the reference step checker. -/
theorem comm_checked : checkStep .empty language (beside.fill (send nameA nameA)) comm = some reduct := by
  decide +kernel

theorem fires : authored.stage.source.Step (beside.fill (send nameA nameA)) reduct :=
  ⟨_, _, (equivalentSetoid .empty language).iseqv.refl _,
    ⟨comm, (checkStep_eq_some_iff .empty language comm).mp comm_checked⟩,
    (equivalentSetoid .empty language).iseqv.refl _⟩

/-- **The plugged inert process has no step**, at any representative modulo the collection laws:
no constructor outside `Par`, `Nil`, `Inp`, `A`, `B` occurs, and `Comm` needs an output. -/
theorem quiet : authored.stage.source.IsNormalForm (beside.fill inert) :=
  RedexSupport.compiled_normal (alphabet := ["Par", "Nil", "Inp", "A", "B"]) (names := [])
    .presentation (fun _ h => nomatch h) (by decide +kernel)

/-- The bare steps of the authored stage, read through the compiled machine. -/
abbrev Steps := bare (ScopedObservations.steps authored)

/-- The test `⟨⟩⊤`: some step is possible. -/
abbrev canStep : Question PEmpty.{1} := .dia () .top

/-- The accepting receipt: the `Comm` step reaches a state where `⊤` holds. -/
def accept : Receipt Steps canStep (beside.fill (send nameA nameA)) true :=
  .witness ⟨reduct, (ScopedObservations.outgoing_iff authored _ _).mpr fires⟩ .top

/-- The rejecting receipt: the empty frontier is complete. -/
def reject : Receipt Steps canStep (beside.fill inert) false :=
  .coverage [] (fun y step => (quiet ⟨y, (ScopedObservations.outgoing_iff authored _ _).mp step⟩).elim)
    (fun _ h => nomatch h)

/-- The experiment: the typed context `{ [] | a(y).0 }` and the test `⟨⟩⊤`. -/
def experiment : Experiment (typedContexts authored) PEmpty.{1} "Proc" :=
  ⟨"Proc", ⟨beside, beside_typed⟩, canStep⟩

/-- **The certificate on the authored language.** -/
def certificate :
    Certificate (typedContexts authored) Steps "Proc" (send nameA nameA) inert where
  experiment := experiment
  accept := accept
  reject := reject
  admittedLeft := send_program
  admittedRight := inert_program

/-- **The separator separates in the source semantics of the authored language**, by the soundness
of compiled certificates applied to the recorded fired instances. -/
theorem separated_fired :
    (sourceLogic authored).sat canStep (beside.fill (send nameA nameA)) ∧
      ¬ (sourceLogic authored).sat canStep (beside.fill inert) :=
  Scoped.compiled_sound authored (Scoped.recordFired authored certificate)

/-- The same statement through the replay of bare steps. -/
theorem separated :
    (sourceLogic authored).sat canStep (beside.fill (send nameA nameA)) ∧
      ¬ (sourceLogic authored).sat canStep (beside.fill inert) :=
  Scoped.bare_compiled_sound authored certificate

/-- The validated separator of fired instances. -/
noncomputable def separator :
    Separator (typedContexts authored) (fired authored) "Proc" (send nameA nameA) inert :=
  .ofCertificate (Scoped.recordFired authored certificate)

theorem not_bisimilar :
    ¬ ContextBisimilar (typedContexts authored) (fired authored).valuation "Proc"
      (send nameA nameA) inert :=
  separator.not_contextBisimilar

/-! ## Negative controls -/

theorem send_quiet : authored.stage.source.IsNormalForm (send nameA nameA) :=
  RedexSupport.compiled_normal (alphabet := ["Par", "Nil", "Out", "A", "B"]) (names := [])
    .presentation (fun _ h => nomatch h) (by decide +kernel)

theorem inert_quiet : authored.stage.source.IsNormalForm inert :=
  RedexSupport.compiled_normal (alphabet := ["Par", "Nil"]) (names := [])
    .presentation (fun _ h => nomatch h) (by decide +kernel)

/-- **Without the context neither endpoint can step**: the test alone does not separate them. -/
theorem identity_silent :
    ¬ (sourceLogic authored).sat canStep (send nameA nameA) ∧
      ¬ (sourceLogic authored).sat canStep inert :=
  ⟨fun ⟨y, step, _⟩ => send_quiet ⟨y, step⟩, fun ⟨y, step, _⟩ => inert_quiet ⟨y, step⟩⟩

/-- **The experiment does not separate in the other orientation.** -/
theorem reversed_fails :
    ¬ ((sourceLogic authored).sat canStep (beside.fill inert) ∧
      ¬ (sourceLogic authored).sat canStep (beside.fill (send nameA nameA))) :=
  fun ⟨yes, _⟩ => separated.2 yes

/-- **A hole of process sort under a name slot is not a typed context.** -/
theorem out_of_sort_refused :
    Typed.checkContext language [] "Proc" (.base "Proc") (.apply "Out" [] .hole [nameA]) = false := by
  decide +kernel

#print axioms language_loaded
#print axioms language_valid
#print axioms comm_checked
#print axioms quiet
#print axioms certificate
#print axioms separated_fired
#print axioms separated
#print axioms not_bisimilar
#print axioms identity_silent
#print axioms reversed_fails
#print axioms out_of_sort_refused

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Authored

end
