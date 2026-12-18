import Mettapedia.Languages.MM0.LeanLogic.StatementReading

/-!
Derive MM0 statements and Micromath challenges from the same public questions.
The input is a theorem-only NDJSON export. Each interpreted constant expands to
the value of an earlier declaration, under its own closed scope. The emitted
C contains definitions only. The proof producer runs separately.
-/

open Lean4Lean Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.StatementReading

namespace Challenges

structure Code where
  refs : Std.HashMap String Nat := {}
  lines : Array String := #[]

abbrev Emit := StateT Code (Except String)

/-- Hash-cons the local expressions. Child definitions are emitted first. -/
def share (rhs : String) : Emit String := do
  let st ← get
  if let some i := st.refs[rhs]? then return s!"u{i}"
  let i := st.lines.size
  set (Code.mk (st.refs.insert rhs i) (st.lines.push s!"  Symbol u{i} = {rhs};"))
  return s!"u{i}"

abbrev Prefix := Std.HashMap Lean.Name Nat

def node (key x y : String) : Emit String :=
  share s!"definition_term(s,{key},{x},{y})"

def emit (earlier : Prefix) : VExpr → Emit String
  | .sort .zero => share "definition_symbol(s,\"set.Two\")"
  | .bvar i => do
    let mut x ← share "definition_symbol(s,\"context.Bvar0\")"
    for _ in [:i] do
      x ← share s!"definition_unary(s,definition_symbol(s,\"context.Lift\"),{x})"
    return x
  | .const c [] => do
    let some i := earlier[c]? | throw s!"unavailable constant {c}"
    share s!"definition_require(s,&value_{i})"
  | .app f a => do node "require_lean_app(s)" (← emit earlier f) (← emit earlier a)
  | .lam A b => do node "require_lean_lam(s)" (← emit earlier A) (← emit earlier b)
  | .forallE A b => do node "require_lean_pi(s)" (← emit earlier A) (← emit earlier b)
  | _ => throw "universe hierarchy not interpreted"

def chunk (name : String) (m : Emit String) : Except String String := do
  let (r,st) ← m.run {}
  return "static Symbol " ++ name ++ "(DefinitionState *s) {\n" ++
    String.intercalate "\n" st.lines.toList ++ "\n  return " ++ r ++ ";\n}\n"

def membership (a b : String) : Emit String := do
  let x ← share a
  let y ← share b
  node "definition_symbol(s,\"set.In\")" x y

def recipe (name functionName : String) : String :=
  "{\"" ++ name ++ "\",0,0,0," ++ functionName ++ ",0}"

def challenge (label functionName : String) : String :=
  "  {\"" ++ label ++ "\",\"set membership\"," ++
    recipe ("challenge.lean." ++ label ++ ".v1") functionName ++ "},"

def catalog (ss : List PublicStatement) : Except String String := do
  if ss.isEmpty then throw "expected a theorem"
  let mut earlier : Prefix := {}
  let mut chunks := #[]
  let mut rows := #[]
  for s in ss, i in [:ss.length] do
    let some ((A,U),(v,T)) := obligations s | throw s!"unsupported question {s.label}"
    if A ≠ T || U ≠ .sort .zero then throw s!"inconsistent obligations {s.label}"
    let label := s.label
    -- Only identifier characters can occur in the generated metadata.
    if label.isEmpty || !label.toList.all isIdentCont then throw "invalid label"
    if earlier.contains s.decl.name then throw "duplicate declaration"
    let typ := s!"type_{i}"
    let val := s!"build_value_{i}"
    let form := s!"formation_{i}"
    let check := s!"typing_{i}"
    chunks := chunks.push (← chunk typ (emit earlier A))
    chunks := chunks.push (← chunk val (emit earlier v))
    chunks := chunks.push ("static const DefinitionRecipe value_" ++ toString i ++ " = " ++
      recipe ("lean.value." ++ label ++ ".v1") val ++ ";\n")
    chunks := chunks.push (← chunk form (membership (typ ++ "(s)")
      "definition_symbol(s,\"set.Two\")"))
    chunks := chunks.push (← chunk check (membership s!"definition_require(s,&value_{i})" (typ ++ "(s)")))
    rows := rows.push (challenge (label ++ "-formation") form)
    rows := rows.push (challenge (label ++ "-typing") check)
    earlier := earlier.insert s.decl.name i
  return String.join chunks.toList ++ "static const DefinitionChallenge questions[] = {\n" ++
    String.intercalate "\n" rows.toList ++ "\n};\n"

def generate (bytes : ByteArray) : Except String (String × String) := do
  let input ← match decodeBytes bytes with
    | .ok e => pure e
    | .rejected msg => throw s!"invalid export: {msg}"
    | .declined msg => throw s!"unsupported export: {msg}"
  let decls ← input.decls.mapM theoremDecl
  let ss ← match buildStatements decls with
    | .ok ss => pure ss
    | .error (.declined msg) | .error (.rejected msg) => throw msg
  return (← renderSpecFile "import \"alpha.mm0\";" ss, ← catalog ss)

end Challenges

def main (args : List String) : IO Unit := do
  let [source,spec,includeFile] := args
    | throw (IO.userError "expected EXPORT.ndjson PUBLIC.mm0 QUESTIONS.inc")
  match Challenges.generate (← IO.FS.readBinFile source) with
  | .ok (mm0,questions) =>
    IO.FS.writeFile spec mm0
    IO.FS.writeFile includeFile questions
  | .error msg => throw (IO.userError msg)
