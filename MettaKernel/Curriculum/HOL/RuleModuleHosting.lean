import Mettapedia.Languages.HOLLight.FirstOrder.NativePremises

/-! Controls for the portable HOL module, which goes through its validated reader and premise compiler. -/

open Mettapedia.Languages.HOLLight
open Mettapedia.Languages.OpenTheory Mettapedia.GSLT.LanguageDef
open FirstOrder InferenceChecker NativePremiseCompilation

private def portable (root : System.FilePath) : IO Unit := do
  let doc ← IO.FS.readFile (root / "metta/native_inference/HOLLightKernel.module")
  unless doc.trimAscii == (kernelModule []).trimAscii do throw (IO.userError "different portable HOL package")
  let some d := ModuleFormat.Portable.readValidatedCalculus? doc | throw (IO.userError "portable module refused")
  let t := DBTerm.free ⟨.global "p", .bool⟩
  let term := groundP (encodeTerm t)
  let bool := groundP (encodeTy .bool)
  let refl : RuleInstance := ⟨⟨"hol.refl"⟩, [term, bool]⟩
  let conclusion := thmJ (contextP []) (equalityTermP bool term term)
  unless instantiateRule? d refl == some ([typeOfJ (contextP []) term bool], conclusion) &&
      compile d (NativePremises.typeOf [] t) refl == some ([], conclusion) &&
      compile d (NativePremises.typeOf [] (.bound 0)) refl == instantiateRule? d refl do
    throw (IO.userError "REFL lost its source conclusion, premise or fallback")
  let some schema := d.1.lookupRule? refl.ruleId | throw (IO.userError "missing REFL schema")
  let some emitted := NativePremises.activation d (NativePremises.typeOf [] t)
        (.inl refl.ruleId) (.inl refl.arguments) | throw (IO.userError "REFL failed to emit")
  let ticket := Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceSchemaActivation.request
    refl.ruleId schema refl.arguments
  let output := Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceSchemaActivation.judgment conclusion
  unless emitted.take == [(.requests, ticket)] && emitted.read.isEmpty &&
      emitted.produce == [(.judgments, output)] do throw (IO.userError "wrong protected firing layout")
  if checkRaw d conclusion (.node refl []) then throw (IO.userError "erased proof was accepted as a source receipt")
  let bad := groundP (encodeTerm (.bound 0))
  let rejected : RuleInstance := ⟨⟨"hol.refl"⟩, [bad, bool]⟩
  unless (instantiateRule? d rejected).isSome &&
      (compile d (NativePremises.typeOf [] (.bound 0)) rejected).isNone do
    throw (IO.userError "out-of-scope index accepted")
  let body := SourceSubstitution.Controls.collisionSource.toDB []
  let entries := SourceSubstitution.Controls.identifyTypes
  let decideInst := NativePremises.instType entries body
  let ask (out : DBTerm) := termTyActJ (typeMapletsP entries) (groundP (encodeTerm body)) (groundP (encodeTerm out))
  unless decideInst (ask (SourceSubstitution.Controls.collisionSafe.toDB [])) == some true &&
      decideInst (ask (SourceSubstitution.Controls.collisionCaptured.toDB [])) == some false do
    throw (IO.userError "type instantiation captured a free variable")
  IO.println "Portable HOL module: REFL premise, fallback, scope and INST_TYPE collision controls passed"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected the root of the Mettapedia checkout")
  portable (← IO.FS.realPath root)
