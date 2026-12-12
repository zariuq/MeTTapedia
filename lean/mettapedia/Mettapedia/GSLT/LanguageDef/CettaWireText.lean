module

/-!
# Text primitives for CeTTa wire formats

The inputs to the list printer are already rendered element fragments.
The string primitive preserves the two escaping rules of the text wire.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.CettaWireText

/-- Quote a string, escaping backslashes and double quotes. -/
def quote (text : String) : String :=
  "\"" ++ (text.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

/-- Nest rendered elements in the wire's ordinary list constructors. -/
def renderList (entries : List String) : String :=
  entries.foldr (fun entry rest => s!"(LCons {entry} {rest})") "LNil"

end Mettapedia.GSLT.LanguageDef.CettaWireText
