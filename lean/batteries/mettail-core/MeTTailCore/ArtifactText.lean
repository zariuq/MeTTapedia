module

/-! Text conventions shared by the grammar, transition and rewrite artifacts. -/

@[expose] public section
namespace MeTTailCore.ArtifactText

/-- Escape quotes, backslashes, newlines, carriage returns and tabs in an artifact string. -/
def jsonEscape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | _ => String.singleton c) ""

def jsonStr (s : String) : String := "\"" ++ jsonEscape s ++ "\""

def jsonBool (b : Bool) : String := if b then "true" else "false"

def jsonNat (n : Nat) : String := toString n

def jsonOptStr : Option String → String
  | some s => jsonStr s
  | none => "null"

/-- Each Unicode scalar contributes one xor and one multiplication modulo 2⁶⁴. -/
def updateChecksum (state : UInt64) (text : String) : UInt64 :=
  text.toList.foldl (fun h c => (h ^^^ UInt64.ofNat c.toNat) * 1099511628211) state

def checksumText (text : String) : UInt64 := updateChecksum 14695981039346656037 text

theorem updateChecksum_append (state : UInt64) (left right : String) :
    updateChecksum state (left ++ right) = updateChecksum (updateChecksum state left) right := by
  simp only [updateChecksum, String.toList_append, List.foldl_append]

end MeTTailCore.ArtifactText
