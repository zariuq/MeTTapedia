module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Authored
public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.DeclarationMaps
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapReader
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
# Separators along a map of authored declarations that merges two constructors

`CommLog` is the module of `Authored` with one more process constructor, `Log(x, z)`, written like
an output. No rule mentions it, so no step consumes a logged message. The language is
elaborated from its module text (`logLanguage_loaded`). The map of declarations that sends `Log` to
`Out` and fixes everything else is admitted from `CommLog` into `CommBasic` (`table_admits`), which
gives an interpretation of the typed contexts (`M`). The map is not injective: it identifies the
logged message `Log(a, a)` with the output `a<a>` (`merged_endpoints`). A merge into a declaration
of another signature is refused (`merge_into_input_refused`).

* **A merge that identifies the endpoints.** In `CommLog` the context `{ [] | a(y).0 }` and the test
  `⟨⟩⊤` separate `a<a>` from `Log(a, a)`: the output fires `Comm`, while no representative of the
  plugged logged message contains an output (`note_quiet`, `identified`). Along the merge the
  accepting half arrives and the recheck of the rejecting half fails, so the transport stays
  partial (`identified_partial`). The reason is proved: the two images are one program, so no
  experiment of `CommBasic` separates them (`identified_not_separable`), and the pending half can
  never be completed (`identified_pending_final`). Carrying a no answer as the yes answer of the
  recorded `Comm` step at the image, which is the constant readout translation, both halves arrive
  with one sign and the result is not carried (`identified_collapsed`).
* **A merge that keeps the distinction.** The motivating separator, `a<a>` against `0`, is carried
  and rechecked: the receiving joint check presents a separator of the mapped experiment with the
  source orientation (`kept_separator`, `kept_presented`). The constant readout translation finds
  no step at the image of the rejecting composite, so it leaves that half pending
  (`kept_collapsed_pending`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Merged

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ModalReceipts (Receipt)
open AuthoredStages.Structural (Table)
open Authored (language nameA inert send beside reduct comm canStep)
open DeclarationMaps (presented interpretation decisive rechecked Steps)
open Scoped (typedContexts)

section Declarations

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

Module CommLog {
  Theory CommLog() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "Nil" .  |- "0" : Proc;
      "Par" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "Nil"];
      "Out" . x:Name, z:Name |- x "<" z ">" : Proc;
      "Log" . x:Name, z:Name |- x "<" z ">" : Proc;
      "Inp" . x:Name, ^body:[Name -> Proc] |- x "(" "y" ")" "." body : Proc;
      "A" .  |- "a" : Name;
      "B" .  |- "b" : Name;
    }
    Rewrites {
      "Comm" . x:Name, body:Proc, z:Name |- {"Inp"(x, ^.body), "Out"(x, z), ...rest} ~> {[z/#0]body, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CommLog()
}

end Declarations

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The language with a logged message and the merge -/

/-- The language of `CommLog`, as module elaboration computes it. -/
def logLanguage : LanguageDef.Source := module_language_view% CommLog.language.toOption

theorem logLanguage_loaded : CommLog.language.toOption = some logLanguage := by kernel_reflexivity

theorem logLanguage_valid : logLanguage.validate = [] := by decide +kernel

/-- **The merge of declarations**: the logged message becomes an output; sorts, relations,
equations, rule labels and the other constructors are fixed, and every rule keeps its position. -/
def table : Table := { constructors := [("Log", "Out")] }

/-- The checker of declaration maps admits the merge from `CommLog` into `CommBasic`. -/
theorem table_admits : table.Admitted logLanguage language :=
  (table.verify_iff _ _).mp (by decide +kernel)

/-- **A merge into a declaration of another signature is refused**: the input binds a name in a
process, the logged message carries two names. -/
theorem merge_into_input_refused :
    ({ constructors := [("Log", "Inp")] } : Table).verify logLanguage language = false := by
  decide +kernel

/-- Every rule is selected. -/
abbrev always : Nat → Bool := fun _ => true

/-- The stage of `CommLog`. -/
abbrev logged := presented logLanguage .empty always

/-- The stage of `CommBasic`. -/
abbrev basic := presented language .empty always

/-- The presentation map of the merge. -/
abbrev merge := table_admits.presentation

/-- **The interpretation of typed contexts along the merge.** -/
abbrev M : Interpretation (typedContexts logged) (typedContexts basic) :=
  interpretation merge always always

/-- `Log(x, z)`: a logged message. -/
def note (x z : Pattern) : Pattern := .apply "Log" [x, z]

/-- **The merge identifies the logged message with the output.** -/
theorem merged_endpoints : merge.term (note nameA nameA) = merge.term (send nameA nameA) := by
  decide +kernel

/-- Both are the output `a<a>` of `CommBasic`. -/
theorem merged_output : merge.term (note nameA nameA) = send nameA nameA := by decide +kernel

/-! ## The experiment in `CommLog` -/

theorem beside_typed :
    Typed.checkContext logged.stage.language [] "Proc" (.base "Proc") beside = true := by
  decide +kernel

theorem send_program : Typed.Program logLanguage "Proc" (send nameA nameA) :=
  Typed.checkProgram_iff.mp (by decide +kernel)

theorem note_program : Typed.Program logLanguage "Proc" (note nameA nameA) :=
  Typed.checkProgram_iff.mp (by decide +kernel)

theorem inert_program : Typed.Program logLanguage "Proc" inert :=
  Typed.checkProgram_iff.mp (by decide +kernel)

/-- **In `CommLog` the plugged output fires `Comm`**, checked by the reference step checker. -/
theorem comm_checked :
    checkStep .empty logLanguage (beside.fill (send nameA nameA)) comm = some reduct := by
  decide +kernel

theorem fires : logged.stage.source.Step (beside.fill (send nameA nameA)) reduct :=
  ⟨_, _, (equivalentSetoid .empty logLanguage).iseqv.refl _,
    ⟨comm, (checkStep_eq_some_iff .empty logLanguage comm).mp comm_checked⟩,
    (equivalentSetoid .empty logLanguage).iseqv.refl _⟩

/-- **The plugged logged message has no step**, at any representative modulo the collection laws:
no output occurs, and `Comm` needs one. -/
theorem note_quiet : logged.stage.source.IsNormalForm (beside.fill (note nameA nameA)) :=
  RedexSupport.compiled_normal (alphabet := ["Par", "Nil", "Inp", "Log", "A", "B"]) (names := [])
    .presentation (fun _ h => nomatch h) (by decide +kernel)

/-- The plugged inert process has no step either. -/
theorem inert_quiet : logged.stage.source.IsNormalForm (beside.fill inert) :=
  RedexSupport.compiled_normal (alphabet := ["Par", "Nil", "Inp", "A", "B"]) (names := [])
    .presentation (fun _ h => nomatch h) (by decide +kernel)

/-- The experiment: the typed context `{ [] | a(y).0 }` and the test `⟨⟩⊤`. -/
def experiment : Experiment (typedContexts logged) PEmpty.{1} "Proc" :=
  ⟨"Proc", ⟨beside, beside_typed⟩, canStep⟩

/-- The accepting receipt: the `Comm` step reaches a state where `⊤` holds. -/
def accept : Receipt (Steps logLanguage .empty always) canStep (beside.fill (send nameA nameA)) true :=
  .witness ⟨reduct, (ScopedObservations.outgoing_iff logged _ _).mpr fires⟩ .top

/-- A rejecting receipt at a state without steps: the empty frontier is complete. -/
def silent {z : Pattern} (quiet : logged.stage.source.IsNormalForm z) :
    Receipt (Steps logLanguage .empty always) canStep z false :=
  .coverage [] (fun y step => (quiet ⟨y, (ScopedObservations.outgoing_iff logged _ _).mp step⟩).elim)
    (fun _ h => nomatch h)

/-- **The separator the merge identifies**: `a<a>` against `Log(a, a)`. -/
def identified :
    Separator (typedContexts logged) (Steps logLanguage .empty always) "Proc" (send nameA nameA)
      (note nameA nameA) :=
  ⟨experiment, .left, accept, silent note_quiet, send_program, note_program⟩

/-- **The separator the merge keeps**: `a<a>` against `0`. -/
def kept :
    Separator (typedContexts logged) (Steps logLanguage .empty always) "Proc" (send nameA nameA)
      inert :=
  ⟨experiment, .left, accept, silent inert_quiet, send_program, inert_program⟩

/-! ## Along the merge -/

/-- A yes answer to `⟨⟩⊤` at a state of `CommBasic` where the recorded `Comm` step applies. -/
def commYes (z : Pattern) : Option (Receipt (Steps language .empty always) canStep z true) :=
  match checked : checkStep .empty language z comm with
  | some y => some (.witness ⟨y, (ScopedObservations.outgoing_iff basic _ _).mpr
      ⟨_, _, (equivalentSetoid .empty language).iseqv.refl _,
        ⟨comm, (checkStep_eq_some_iff .empty language comm).mp checked⟩,
        (equivalentSetoid .empty language).iseqv.refl _⟩⟩ .top)
  | none => none

/-- **Carry along the merge with the readout translation constant `true`**: a decisive answer
arrives as it is, and a no answer to `⟨⟩⊤` arrives as the yes answer of the recorded `Comm` step
when that step applies at the image. Any other answer stays pending. -/
noncomputable def collapsed :
    Carrier M (Steps logLanguage .empty always) (Steps language .empty always) (fun _ => true) where
  carry {p z b} r :=
    match b, r with
    | true, r => (decisive merge always always).carry r
    | false, _ =>
      match p with
      | .dia () .top => commYes (merge.term z)
      | _ => none

/-- **Merged endpoints, partial transport**: the accepting half arrives, the recheck of the
rejecting half in `CommBasic` fails. -/
theorem identified_partial :
    (identified.carry M (rechecked merge always always)).shape = .pending (some true) none := by
  decide +kernel

/-- **The reason the separator is not carried: its images are one program**, so no experiment of
`CommBasic` separates them. -/
theorem identified_not_separable :
    ¬ Nonempty (Separator (typedContexts basic) (Steps language .empty always) (M.interface "Proc")
      (M.map.mapTerm (send nameA nameA)) (M.map.mapTerm (note nameA nameA))) := by
  rintro ⟨s'⟩
  have same : M.map.mapTerm (note nameA nameA) = M.map.mapTerm (send nameA nameA) :=
    merged_endpoints
  exact s'.distinguishes
    (iff_of_eq (congrArg (s'.experiment.holds (Steps language .empty always).valuation) same.symm))

/-- **The pending half can never be completed**: by `Separator.partial_transport` a no answer at
the image of the rejecting composite would complete a receiving separator, and there is none. -/
theorem identified_pending_final :
    ¬ Nonempty (Receipt (Steps language .empty always) (identified.experiment.map M).test
      ((typedContexts basic).plug (identified.experiment.map M).context
        (M.map.mapTerm (note nameA nameA))) false) := by
  obtain ⟨l, arrived⟩ := Option.isSome_iff_exists.mp
    (show ((rechecked merge always always).carry identified.left).isSome = true by decide +kernel)
  have missing : (rechecked merge always always).carry identified.right = none :=
    Option.isNone_iff_eq_none.mp (by decide +kernel)
  intro pending
  obtain ⟨s', -⟩ := (identified.partial_transport M _ arrived missing).2.2.mpr pending
  exact identified_not_separable ⟨s'⟩

/-- **Along the constant translation both halves arrive with one sign**: the result is not carried
(`Separator.carry_of_collapses`). -/
theorem identified_collapsed : (identified.carry M collapsed).shape = .notCarried true := by
  decide +kernel

/-- **The merge keeps the distinction of `a<a>` and `0`**: the accepting half arrives, the
rejecting half is rechecked in `CommBasic`, and the receiving joint check presents a separator. -/
theorem kept_separator :
    (kept.carry M (rechecked merge always always)).shape = .separator .left := by
  decide +kernel

/-- The receiving separator is a separator of the mapped experiment, with the source orientation. -/
theorem kept_presented :
    ∃ s', kept.carry M (rechecked merge always always) = .separator s' ∧
      s'.experiment = kept.experiment.map M ∧ s'.accepts = .left := by
  obtain ⟨l, arrivedLeft⟩ := Option.isSome_iff_exists.mp
    (show ((rechecked merge always always).carry kept.left).isSome = true by decide +kernel)
  obtain ⟨r, arrivedRight⟩ := Option.isSome_iff_exists.mp
    (show ((rechecked merge always always).carry kept.right).isSome = true by decide +kernel)
  obtain ⟨s', carried, same, orientation, _⟩ := kept.carry_of_arrived M _ arrivedLeft arrivedRight
  exact ⟨s', carried, same, orientation⟩

/-- **The constant translation does not invent answers**: at the image of `{ 0 | a(y).0 }` the
recorded `Comm` step does not apply, so that half stays pending. -/
theorem kept_collapsed_pending :
    (kept.carry M collapsed).shape = .pending (some true) none := by
  decide +kernel

#print axioms logLanguage_loaded
#print axioms logLanguage_valid
#print axioms table_admits
#print axioms merge_into_input_refused
#print axioms merged_endpoints
#print axioms merged_output
#print axioms note_quiet
#print axioms identified
#print axioms kept
#print axioms collapsed
#print axioms identified_partial
#print axioms identified_not_separable
#print axioms identified_pending_final
#print axioms identified_collapsed
#print axioms kept_separator
#print axioms kept_presented
#print axioms kept_collapsed_pending

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Merged

end
