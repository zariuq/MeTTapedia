module

public import Mettapedia.Languages.ProcessCalculi.MORK.SourceExecQuote

/-! Build the decoded directive from the same quotation that supplies its rule atom. -/


@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.MORK.SourceExecQuote

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

theorem emptyDirective_isSome (location : Atom) :
    (extractSupportedSourceExecFact (encode location [] [])).isSome := by
  cases location <;> simp [encode, extractSupportedSourceExecFact, extractRawExecFact,
    decodeSupportedSourceExec, parseSupportedInput, parseTemplate_output]

/-- Interpret the location once and attach the ordered input and output data. -/
def directive (location : Atom) (patterns : List Atom) (updates : List Update) : SourceExecFact :=
  let seed := (extractSupportedSourceExecFact (encode location [] [])).get
    (emptyDirective_isSome location)
  { seed with atom := encode location patterns updates
              rule := { seed.rule with input := .compat (mkPattern patterns)
                                       tmpl := mkTemplate (updates.map Update.toSink) } }

theorem extract_eq_directive (location : Atom) (patterns : List Atom) (updates : List Update) :
    extractSupportedSourceExecFact (encode location patterns updates) =
      some (directive location patterns updates) := by
  rw [extract_encode]
  exact congrArg (Option.map _) (Option.eq_some_of_isSome (emptyDirective_isSome location))

/-- A previously checked interpretation can be reused for an identical quotation. -/
theorem directive_eq_of_extract {location atom : Atom} {patterns : List Atom}
    {updates : List Update} {fact : SourceExecFact}
    (quoted : encode location patterns updates = atom)
    (parsed : extractSupportedSourceExecFact atom = some fact) :
    directive location patterns updates = fact :=
  Option.some.inj ((extract_eq_directive location patterns updates).symm.trans
    ((congrArg extractSupportedSourceExecFact quoted).trans parsed))

/-- Interpret any supported authored surface using its checked admission. -/
def ofSupportedAtom (atom : Atom) (admitted : (extractSupportedSourceExecFact atom).isSome) :
    SourceExecFact :=
  (extractSupportedSourceExecFact atom).get admitted

theorem extract_eq_ofSupportedAtom (atom : Atom)
    (admitted : (extractSupportedSourceExecFact atom).isSome) :
    extractSupportedSourceExecFact atom = some (ofSupportedAtom atom admitted) :=
  Option.eq_some_of_isSome admitted

example : (directive (.expression [.symbol "02", .symbol "step"]) [] []).rule.priority = 2 := rfl

example : (extractSupportedSourceExecFact (.expression
    [.symbol "exec", .expression [.symbol "2", .symbol "step"], .expression [.symbol ","],
     .expression [.symbol "O", .expression [.symbol "head", .symbol "0", .var "x"]]])).isSome =
    false := rfl

end Mettapedia.Languages.ProcessCalculi.MORK.SourceExecQuote
