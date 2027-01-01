module

public import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public meta import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls
public meta import Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RegexControls
public meta import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RegexControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Controls: CeTTa's core module format, read by the Lean reader

CeTTa's regex module (`RegexCore.module`) is written in the core rows of CeTTa's module format: a type with a carrier
(`Scalar = String;`), constructors with string labels, and rewrites with typed contexts and premises
(`"NULL-UNION". p:Regex, … | "rx:nullable"(p) ~> left, … |- "rx:nullable"("rx:union"(p, q)) ~> result;`). It declares
a theory and no entry.

- **The Lean reader reads it to the language CeTTa's reader elaborates** (`RegexControls.regex`, the transcription of
  CeTTa's elaboration), field for field; the reader qualifies the theory's name by its module.
- **A carrier without an interpretation is refused**, as CeTTa refuses it.
- **Sorts that constructors use and nothing declares are declared**, as CeTTa's reader declares them: GödelClaw's
  component schema has no `Types` block, and its rule rows use the token categories `String` and `Integer`.
- **The language has a core**: its evaluation premises, an instance of a pattern stepping to a pattern, are lowered
  (`LanguageDef.Source.toCore`), so the command line answers over it (`artifacts/oslf-languages/matrix.txt`).
-/


@[expose] public section

set_option autoImplicit false

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../artifacts/oslf-languages/RegexCore.module"
#module_file "../../../../../../metta/gslt/module/godelclaw/ComponentAPI.module"

namespace Mettapedia.OSLF.NativeTypes.Product.ReaderParityControls

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- The regex theory as the Lean reader reads it. -/
def read : Except Mettapedia.GSLT.LanguageDef.ModuleSource.Error LanguageDef.Source :=
  Mettapedia.GSLT.LanguageDef.ModuleSource.elaborateTheory RegexCore.library RegexCore.module ["RegexDerivatives"]

#guard match read with
  | .ok language =>
    language.«name» == "RegexCore.RegexDerivatives" &&
      decide (language.types = GeneratedLogic.RegexControls.regex.types) &&
      decide (language.terms = GeneratedLogic.RegexControls.regex.terms) &&
      decide (language.equations = GeneratedLogic.RegexControls.regex.equations) &&
      decide (language.rewrites = GeneratedLogic.RegexControls.regex.rewrites)
  | .error _ => false

#guard match read with
  | .ok language => decide (language.types.head? = some ⟨"Scalar", .builtinString⟩)
  | .error _ => false

#guard match read with
  | .ok language =>
    match Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source.toCore language with
    | .ok _ => true
    | .error _ => false
  | .error _ => false

/-- GödelClaw's component schema as CeTTa's module reader elaborates it: the rule category with the abstract syntax,
and the token categories of labelled BNF its rule rows use with raw token carriers, in order of first use. -/
def componentTypes : List TypeDecl := [⟨"Field", .ast⟩, ⟨"String", .tokenRaw⟩, ⟨"Integer", .tokenRaw⟩]

/-- Its constructors' parameters, as CeTTa's reader names and sorts them. -/
def componentParameters : List (String × List TermParam) :=
  [("CommandField", ["String", "String", "Integer", "Integer", "String", "String"].zipIdx.map fun (sort, index) =>
      .simple s!"argument:{index}" (.base sort)),
   ("SettingField", (List.replicate 9 "String").zipIdx.map fun (sort, index) =>
      .simple s!"argument:{index}" (.base sort))]

#guard match ComponentAPI.language with
  | .ok language =>
    decide (language.types = componentTypes) &&
      decide (language.terms.map (fun rule => (rule.label, rule.params)) = componentParameters)
  | .error _ => false

section
#module_file "../../../../artifacts/oslf-languages/Coins.module"
#module_file "../../../../artifacts/oslf-languages/FullLambda.module"

-- Both readings of the very same file. The ordinary elaborator keeps its single-sort contract.
#guard match Coins.language with
  | .error (.ruleSort "Reveal" (.illSorted "s" (.base "Side") (.base "Coin"))) => true
  | _ => false

open GeneratedLogic.JudgmentControls in
#guard match moduleInput Coins.library Coins.module none with
  | .ok (.observation l) =>
      l == coins && RootObservation.endpoints l showRule == some ("Coin", "Side") &&
        ((FileInput.observation l).atSubject (showing heads)).toOption.isSome &&
        ((FileInput.observation l).atSubject (showing zero)).toOption.isNone &&
        !(RootObservation.accepts { l with «rewrites» := [{ showRule with
          typeContext := [("s", .base "Nat")] }] })
  | _ => false

-- The complete presentation selects the certificate checker. A changed rule with the same name cannot.
#guard match moduleInput FullLambda.library FullLambda.module none with
  | .ok (.ordinary reading) =>
      let l := reading.presentation
      l == Executable.FiniteModelControls.fullLambda &&
        (certifiedPresentation { l with «rewrites» := l.rewrites.drop 1 }).isNone
  | _ => false
end

end Mettapedia.OSLF.NativeTypes.Product.ReaderParityControls

/-- error: the carrier `Float` needs an explicit interpretation -/
#guard_msgs in
Module Floats { Theory Measures() { Types { Length = Float; } } }
