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
# A separator along a map of authored declarations that changes constructors

`CommRenamed` is the module of `Authored` with the output declared as `Send` and the input as
`Recv`. `CommRenamedAlone` adds the rule `Alone`, with which an input proceeds without a partner,
as the growth stage of the runtime observer does. Both languages are elaborated from their module
text (`renamed_loaded`, `renamedAlone_loaded`). The map of declarations is a table of written
names that changes two constructors and fixes everything else (`table`). The checker of
declaration maps admits it into both languages (`table_admits`, `table_admits_alone`), which
gives presentation maps, and so interpretations of the typed contexts (`I`, `J`). The image of the
motivating experiment uses the new constructors (`image_left`, `image_context`).

* **Carried and rechecked.** Along `I` the accepting answer arrives with its sign. The rejecting
  answer used a complete frontier; it is recomputed from the declarations of `CommRenamed`, and
  the receiving joint check presents a separator of the mapped experiment with the source
  orientation (`renamed_separator`, `renamed_presented`). Without the recheck the rejecting half
  stays pending (`renamed_partial`).
* **Refused.** The same answers presented with the orientation swapped are refused before anything
  travels (`renamed_swapped`).
* **Growth invalidates the frontier.** Along `J` the recheck fails and the rejecting half stays
  pending (`alone_partial`). Both images step, by `Comm` and by `Alone` under `ParCong`
  (`alone_fires`, `alone_square`). So no receiving separator exists for the mapped experiment
  (`alone_not_carried`), and the pending half can never be completed (`alone_pending_final`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Renamed

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open ModalReceipts (Receipt)
open AuthoredStages.Structural (Table)
open Authored (language nameA inert send beside certificate accept reject fires)
open DeclarationMaps (presented interpretation decisive rechecked Steps)
open Scoped (typedContexts)

section Declarations

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

Module CommRenamed {
  Theory CommRenamed() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "Nil" .  |- "0" : Proc;
      "Par" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "Nil"];
      "Send" . x:Name, z:Name |- x "<" z ">" : Proc;
      "Recv" . x:Name, ^body:[Name -> Proc] |- x "(" "y" ")" "." body : Proc;
      "A" .  |- "a" : Name;
      "B" .  |- "b" : Name;
    }
    Rewrites {
      "Comm" . x:Name, body:Proc, z:Name |- {"Recv"(x, ^.body), "Send"(x, z), ...rest} ~> {[z/#0]body, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CommRenamed()
}

Module CommRenamedAlone {
  Theory CommRenamedAlone() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "Nil" .  |- "0" : Proc;
      "Par" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "Nil"];
      "Send" . x:Name, z:Name |- x "<" z ">" : Proc;
      "Recv" . x:Name, ^body:[Name -> Proc] |- x "(" "y" ")" "." body : Proc;
      "A" .  |- "a" : Name;
      "B" .  |- "b" : Name;
    }
    Rewrites {
      "Comm" . x:Name, body:Proc, z:Name |- {"Recv"(x, ^.body), "Send"(x, z), ...rest} ~> {[z/#0]body, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
      "Alone" . x:Name, body:Proc |- "Recv"(x, ^.body) ~> [x/#0]body;
    }
  }
  theory CommRenamedAlone()
}

end Declarations

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The two receiving languages and the map -/

/-- The language of `CommRenamed`, as module elaboration computes it. -/
def renamed : LanguageDef.Source := module_language_view% CommRenamed.language.toOption

theorem renamed_loaded : CommRenamed.language.toOption = some renamed := by kernel_reflexivity

/-- The language of `CommRenamedAlone`, as module elaboration computes it. -/
def renamedAlone : LanguageDef.Source := module_language_view% CommRenamedAlone.language.toOption

theorem renamedAlone_loaded : CommRenamedAlone.language.toOption = some renamedAlone := by
  kernel_reflexivity

theorem renamed_valid : renamed.validate = [] ∧ renamedAlone.validate = [] := by decide +kernel

/-- **The map of declarations**: the output and the input change their constructors; sorts,
relations, equations and rule labels are fixed, and every rule keeps its position. -/
def table : Table := { constructors := [("Out", "Send"), ("Inp", "Recv")] }

/-- The checker of declaration maps admits the table into `CommRenamed`. -/
theorem table_admits : table.Admitted language renamed :=
  (table.verify_iff _ _).mp (by decide +kernel)

/-- The checker of declaration maps admits the table into `CommRenamedAlone`. -/
theorem table_admits_alone : table.Admitted language renamedAlone :=
  (table.verify_iff _ _).mp (by decide +kernel)

/-- A constructor-changing table is refused where the image declarations are missing: `Out` is
not renamed into the source language itself. -/
theorem table_refused_at_source : table.verify language language = false := by decide +kernel

/-- Every rule is selected. -/
abbrev always : Nat → Bool := fun _ => true

/-- The source stage: the language of `Authored`, read at the presentation boundary. -/
abbrev source := presented language .empty always
/-- The renamed stage. -/
abbrev target := presented renamed .empty always
/-- The renamed stage with the rule `Alone`. -/
abbrev grown := presented renamedAlone .empty always

/-- The presentation map into `CommRenamed` given by the admitted table. -/
abbrev rename := table_admits.presentation

/-- The presentation map into `CommRenamedAlone` given by the admitted table. -/
abbrev renameAlone := table_admits_alone.presentation

/-- **The interpretation of typed contexts along the renaming.** -/
abbrev I : Interpretation (typedContexts source) (typedContexts target) :=
  interpretation rename always always

/-- The interpretation of typed contexts along the renaming into the grown language. -/
abbrev J : Interpretation (typedContexts source) (typedContexts grown) :=
  interpretation renameAlone always always

/-- The motivating separator of `Authored`, read over the steps themselves. -/
def separator : Separator (typedContexts source) (Steps language .empty always) "Proc"
    (send nameA nameA) inert :=
  .ofCertificate certificate

/-- The renamed input of the experiment. -/
def recv : Pattern := .apply "Recv" [nameA, .lambda (some "y") inert]

/-- **The image uses the new constructors**: the output becomes `Send`. -/
theorem image_left : rename.term (send nameA nameA) = .apply "Send" [nameA, nameA] := by
  decide +kernel

/-- **The image context uses the new constructors**: `{ [] | a(y).0 }` with the input `Recv`. -/
theorem image_context :
    (separator.experiment.map I).context.1 = .collection .hashBag [] .hole [recv] none := by
  decide +kernel

/-! ## Three outcomes along the renaming -/

/-- **Carried and rechecked**: the accepting half arrives along the renaming, the rejecting half is
recomputed from the declarations of `CommRenamed`, and the receiving joint check presents a
separator with the source orientation. -/
theorem renamed_separator :
    (separator.carry I (rechecked rename always always)).shape =
      .separator .left := by
  decide +kernel

/-- The receiving separator is a separator of the mapped experiment, with the source orientation. -/
theorem renamed_presented :
    ∃ s', separator.carry I (rechecked rename always always) = .separator s' ∧
      s'.experiment = separator.experiment.map I ∧ s'.accepts = .left := by
  obtain ⟨l, arrivedLeft⟩ := Option.isSome_iff_exists.mp
    (show ((rechecked rename always always).carry separator.left).isSome = true
      by decide +kernel)
  obtain ⟨r, arrivedRight⟩ := Option.isSome_iff_exists.mp
    (show ((rechecked rename always always).carry separator.right).isSome = true
      by decide +kernel)
  obtain ⟨s', carried, same, orientation, _⟩ := separator.carry_of_arrived I _ arrivedLeft arrivedRight
  exact ⟨s', carried, same, orientation⟩

/-- **Without the recheck the rejecting half is pending**: it used a complete frontier. -/
theorem renamed_partial :
    (separator.carry I (decisive rename always always)).shape =
      .pending (some true) none := by
  decide +kernel

/-- The motivating answers, presented with the orientation naming the rejected endpoint. -/
def swapped : Claim (typedContexts source) (Steps language .empty always) "Proc" :=
  ⟨separator.experiment, .right, ⟨_, _, _, accept⟩, ⟨_, _, _, reject⟩⟩

/-- **Refused before anything travels**: the swapped orientation. -/
theorem renamed_swapped :
    (swapped.transport I (rechecked rename always always)
      (send nameA nameA) inert).shape = .refused .swapped := by
  decide +kernel

/-! ## Growth along the renaming invalidates the frontier -/

/-- `Alone` under `ParCong` at the image of the rejecting composite. -/
def alone : Witness :=
  .rule 1 [("rest", .collection .hashBag [inert] none), ("S", recv)]
    [.premiseStep (.rule 2 [("body", inert), ("x", nameA)] []) inert [("T", inert)]
      [("T", inert), ("rest", .collection .hashBag [inert] none), ("S", recv)]]

/-- **In the grown language the image of the rejecting composite steps.** -/
theorem alone_fires :
    checkStep .empty renamedAlone
      ((typedContexts grown).plug (separator.experiment.map J).context (J.map.mapTerm inert))
      alone = some (.collection .hashBag [inert, inert] none) := by
  decide +kernel

theorem alone_step :
    (ScopedObservations.steps grown).Step
      ((typedContexts grown).plug (separator.experiment.map J).context (J.map.mapTerm inert))
      (.collection .hashBag [inert, inert] none) :=
  (ScopedObservations.outgoing_iff grown _ _).mpr
    ⟨_, _, (equivalentSetoid .empty renamedAlone).iseqv.refl _,
      ⟨alone, (checkStep_eq_some_iff .empty renamedAlone alone).mp alone_fires⟩,
      (equivalentSetoid .empty renamedAlone).iseqv.refl _⟩

/-- **Along the renaming into the grown language the recheck fails**: the rejecting half stays
pending. -/
theorem alone_partial :
    (separator.carry J (rechecked renameAlone always always)).shape =
      .pending (some true) none := by
  decide +kernel

/-- The accepting answer, carried into the grown language. -/
noncomputable def acceptCarried :
    Receipt (Steps renamedAlone .empty always) (separator.experiment.map J).test
      ((typedContexts grown).plug (separator.experiment.map J).context
        (J.map.mapTerm (send nameA nameA))) true :=
  carryPositive (R := Steps language .empty always) (D := Steps renamedAlone .empty always) J
    (fun {a} => a.elim) (fun e => ⟨_, J.map.mapStep e.2⟩) (fun _ => rfl) trivial separator.left

/-- **Both images step in the grown language**: the readout translation is the constant `true`. -/
theorem alone_square : separator.Square J (fun _ => true) (Steps renamedAlone .empty always) :=
  ⟨acceptCarried.sound.trans (iff_of_true rfl rfl), iff_of_true ⟨_, alone_step, trivial⟩ rfl⟩

/-- **No receiving separator exists for the mapped experiment** in the grown language, in either
orientation. -/
theorem alone_not_carried :
    ¬ ∃ s' : Separator (typedContexts grown) (Steps renamedAlone .empty always) "Proc"
        (J.map.mapTerm (send nameA nameA)) (J.map.mapTerm inert),
      s'.experiment = separator.experiment.map J :=
  fun ⟨s', same⟩ => separator.keeps_of_carried J alone_square s' same rfl

/-- **The pending half can never be completed**: the image of the rejecting composite has a yes
answer in the grown language, so it has no no answer. -/
theorem alone_pending_final :
    ¬ Nonempty (Receipt (Steps renamedAlone .empty always) (separator.experiment.map J).test
      ((typedContexts grown).plug (separator.experiment.map J).context (J.map.mapTerm inert))
      false) :=
  fun ⟨no⟩ => Receipt.consistent
    (Receipt.witness (R := Steps renamedAlone .empty always) ⟨_, alone_step⟩ .top) no

#print axioms renamed_loaded
#print axioms renamedAlone_loaded
#print axioms table_admits
#print axioms table_admits_alone
#print axioms table_refused_at_source
#print axioms image_left
#print axioms image_context
#print axioms renamed_separator
#print axioms renamed_presented
#print axioms renamed_partial
#print axioms renamed_swapped
#print axioms alone_fires
#print axioms alone_partial
#print axioms alone_square
#print axioms alone_not_carried
#print axioms alone_pending_final

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Renamed

end
