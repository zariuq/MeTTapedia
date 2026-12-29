module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AnchoredPrefix
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ExecutableWrittenCheckingControls
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableTowerNumbersWeakHead
import all Init.Prelude

/-!
# Domains learned from the rest of an application
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.AppliedSpineControls

open TypedEquality TypedEquality.Normalization
open ExecutableCheckingControls (level num zero sort)
open ExecutableWrittenCheckingControls (numA zeroA sortA)
open WrittenPrefix (spine)

def infer {n : Nat} (ctx : ExecutableWrittenChecking.SourceContext Tower.Head n)
    (f : ATm Tower.Head n) :=
  ExecutableTowerNumbersWeakHead.inferSource level 64 ctx f

def both : ATm Tower.Head 0 := .lamBare (.lamBare (.pair (.var 1) (.var 0)))

theorem prefix_alone : infer .nil (spine both [zeroA]) = none := by decide +kernel

theorem together :
    infer .nil (spine both [zeroA,zeroA]) = some (.sigma num num) := by decide +kernel

theorem first_only :
    AppliedSpine.cut both [zeroA] [zeroA] =
      .app (.lamBare (.pair zeroA (.var 0))) zeroA := by rfl

/-- The locally supplied argument belongs to the outermost bare
binder. The remaining operand is still the caller's variable. -/
def nested : ATm Tower.Head 2 :=
  .app (.app (.lamBare (.app (.lamBare (.lamBare (.refl (.var 0)))) (.var 0)))
       zeroA) (.var 0)

def dependent : ExecutableWrittenChecking.SourceContext Tower.Head 2 :=
  .snoc (.snoc .nil (sortA 0)) (.var 0)

theorem caller :
    infer dependent nested = some (.id (.var 1) (.var 0) (.var 0)) := by decide +kernel

/-- An operand needing a domain can be used after a written binder,
but it cannot by itself fill a missing domain. -/
def idFn : ATm Tower.Head 0 := .lamBare (.var 0)

def withDomain : ATm Tower.Head 0 :=
  .lamBare (.lamTyped (.pi numA numA) (.app (.var 0) (.var 1)))

theorem check_only_operand :
    infer .nil (spine withDomain [zeroA,idFn]) = some num := by decide +kernel

theorem no_domain :
    infer .nil (spine both [zeroA,idFn]) = none := by decide +kernel

def ignoreLast : ATm Tower.Head 0 := .lamBare (.lamBare (.var 1))

theorem invalid_unused :
    infer .nil (spine ignoreLast [zeroA,.app zeroA zeroA]) = none := by decide +kernel

def writtenFirst : ATm Tower.Head 0 := .lamTyped numA (.lamBare (.refl (.var 1)))

theorem written_first :
    infer .nil (spine writtenFirst [zeroA,numA]) = some (.id num zero zero) := by decide +kernel

theorem wrong_first :
    infer .nil (spine writtenFirst [numA,zeroA]) = none := by decide +kernel

def endo {n} : ATm Tower.Head n := .pi numA numA
def higher : ATm Tower.Head 0 := .pi endo endo
def user : ATm Tower.Head 0 := .lamTyped higher (.app (.var 0) (.lamBare (.var 0)))
def exactBody : ATm Tower.Head 0 := .app idFn idFn
def held : ATm Tower.Head 0 := .app (ATm.ascribe higher idFn) idFn

theorem call_typed : infer .nil (.app user idFn) = some endo.erase := by decide +kernel

theorem bare_result_has_no_synthesis : infer .nil exactBody = none := by decide +kernel

theorem held_result_synthesizes : infer .nil held = some endo.erase := by decide +kernel

theorem selected : AnchoredPrefix.Keep user [idFn] held :=
  .more (.written higher _ idFn) (.done _)

theorem same_reading : AEqual ExecutableCheckingControls.rules .nil exactBody held endo.erase := by
  let S := TowerNumbersModel.setting level (fun _ => 0)
  have source := (ExecutableTowerNumbersWeakHead.inferSource_sound level call_typed).2
  exact AnchoredPrefix.readings (S := S) (f := user) (early := [idFn]) (later := []) (u := held)
    (TowerNumbersModel.facts level) .nil (TowerNumbersModel.roots level)
    (TowerNumbersModel.heads level) source selected

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.AppliedSpineControls
