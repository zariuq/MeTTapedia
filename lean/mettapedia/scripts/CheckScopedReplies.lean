import Mettapedia.GSLT.Compilation.Correctness.ScopedReplyMatching
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import Lean

/-!
Run with REPLY_MODULE naming the authored ReplyMatching module.
Report the root observations of its compiled rules after replaying each
witness against the source. Only finite acyclic examples are used here.
-/

set_option autoImplicit false

open Lean Elab Command
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence
open Mettapedia.OSLF.MeTTaIL Syntax

namespace ReplyCheck

def atom (name : String) : Pattern := .apply name []

def allowed (terms : List Pattern) : Engine.RelationEnv where
  tuples name _ := if name == "allowed" then terms.map (fun x => [x]) else []

/- In proof order, including repeated uses of the same declaration. -/
mutual
def citations (l : LanguageDef.Source) : ReferenceStep.Witness → List String
  | .base _ => []
  | .rule i _ children =>
    ((l.rewrites[i]?).map (·.name) |>.getD "?") :: citedChildren l children
  | .premiseStep proof _ _ _ => citations l proof
  | .forAll children => citedChildren l children
termination_by structural w => w

def citedChildren (l : LanguageDef.Source) : List ReferenceStep.Witness → List String
  | [] => []
  | child :: children => citations l child ++ citedChildren l children
termination_by structural ws => ws
end

def observe (l : LanguageDef.Source) (label : String) (facts : List Pattern) (subject : Pattern) : IO Unit := do
  let env := allowed facts
  let image := ToTransform.translate env l
  let mut observed := []
  for reply in ToTransform.enumerate image 2 (.inl (.step subject)) do
    let .inl (.reduced (proof, target)) := reply | throw (IO.userError "expected a step")
    unless ReferenceStep.checkStep env l subject proof == some target do
      throw (IO.userError s!"{label} failed replay")
    observed := observed ++ [s!"{target}:{String.intercalate "," (citations l proof)}"]
  IO.println s!"reply\t{label}\t{observed.length}\t{String.intercalate "|" observed}"

unsafe def check : CommandElabM Unit := do
  let some file ← IO.getEnv "REPLY_MODULE" | throwError "expected REPLY_MODULE"
  let text ← IO.FS.readFile file
  let source ← Commands.readModuleText text file
  let .ok l := elaborate [] source | throwError "cannot elaborate ReplyMatching"
  let ok := [atom "B"]
  observe l "alternatives" [] (atom "Choose")
  observe l "later" [] (atom "Eligible")
  let permit : String → Pattern := fun other => .apply "Permit" [.fvar "a",.fvar other]
  observe l "combined" ok (permit "b")
  observe l "same-name" ok (permit "a")
  observe l "empty" [] (permit "b")
  let redex := Pattern.apply "Test" [atom "B"]
  observe l "vector-first" [] (.collection .vec [redex, atom "A"] none)
  observe l "vector-later" [] (.collection .vec [atom "A", redex] none)
  for (label, alternative) in [("neither", "{\"A\",\"A\"}"), ("duplicate", "{\"B\",\"B\"}")] do
    let replaced := text.replace "{\"A\",\"B\"}" alternative
    if replaced == text then throwError "expected Offer"
    let variant ← Commands.readModuleText replaced file
    let .ok l' := elaborate [] variant | throwError "cannot elaborate variant"
    observe l' label [] (atom "Eligible")

#eval check

end ReplyCheck
