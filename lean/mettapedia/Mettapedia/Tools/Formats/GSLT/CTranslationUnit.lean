module

public import Mettapedia.GSLT.LanguageDef.NativeOpsCStatement

/-! # Reading a C translation unit -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.DriverSyntax

open Mettapedia.GSLT.LanguageDef.NativeOps.NativeC

def ident (text : String) : Token := .identifier text.toList

def tokens (text : String) : Except String (List Token) :=
  (lex text.toList).mapError fun _ => "invalid token in the generated C source"

def names (stem : String) : TypeNames :=
  ([stem ++ "_Ctx", "TbTerm", "TbList", "TbCallTable", "TbCallEntry", "bool", "void",
    "FILE", "uint64_t", "uint32_t", "uint16_t", "uint8_t", "size_t"]).map String.toList

def ctype (base : String) (pointers : Nat := 0) : CType := ⟨base.toList,pointers⟩

def parameter (base name : String) (pointers : Nat := 0) (pointeeConst : Bool := false) :
    CQualifiedParameter := ⟨⟨ctype base pointers,name.toList⟩,pointeeConst⟩

structure Definition where
  name : String
  result : CType
  parameters : List CQualifiedParameter
  body : List Token
  deriving DecidableEq, Repr

/-- Read one braced body while retaining every interior token. A quoted brace
cannot change the nesting depth. -/
def readBody : Nat → List Token → List Token → Except String (List Token × List Token)
  | _, _, [] => .error "unterminated function body"
  | depth, reverse, token :: rest =>
    if token = .punctuation ['}'] then
      if depth = 1 then .ok (reverse.reverse,rest)
      else readBody (depth - 1) (token :: reverse) rest
    else if token = .punctuation ['{'] then readBody (depth + 1) (token :: reverse) rest
    else readBody depth (token :: reverse) rest

theorem readBody_consumes {depth : Nat} {reverse input body rest : List Token}
    (read : readBody depth reverse input = .ok (body,rest)) :
    reverse.reverse ++ input = body ++ .punctuation ['}'] :: rest := by
  induction input generalizing depth reverse with
  | nil => simp [readBody] at read
  | cons token later ih =>
      by_cases last : token = .punctuation ['}']
      · subst token
        by_cases complete : depth = 1
        · simp only [readBody,complete,ite_true,Except.ok.injEq,Prod.mk.injEq] at read
          rcases read with ⟨rfl,rfl⟩
          rfl
        · have consumed := ih (by simpa [readBody,complete] using read)
          simpa [List.reverse_cons,List.append_assoc] using consumed
      · by_cases first : token = .punctuation ['{']
        · have consumed := ih (by simpa [readBody,last,first] using read)
          simpa [List.reverse_cons,List.append_assoc,first] using consumed
        · have consumed := ih (by simpa [readBody,last,first] using read)
          simpa [List.reverse_cons,List.append_assoc] using consumed

def declarationTokens (source : List Token) : List Token :=
  match ordinaryFunctionTokens source with
  | .identifier ['T','B','_','F','N'] :: rest => rest
  | rest => rest

def readDefinitions (types : TypeNames) : Nat → List Token → Except String (List Definition)
  | _, [] => pure []
  | 0, _ => throw "C source did not consume its top-level declarations"
  | fuel + 1, source => do
    let some (result, .identifier name :: .punctuation ['('] :: parameters) :=
      cType? types (declarationTokens source) | throw "invalid generated C declaration"
    let some (params, after) := parametersUsing? (qualifiedParameter? types) fuel parameters
      | throw s!"invalid parameter list of {String.ofList name}"
    match after with
    | .punctuation [';'] :: rest => readDefinitions types fuel rest
    | .punctuation ['{'] :: rest => do
      let (body,next) ← readBody 1 [] rest
      return ⟨String.ofList name,result,params,body⟩ :: (← readDefinitions types fuel next)
    | _ => throw s!"no definition or prototype terminator for {String.ofList name}"

def readSource (stem source : String) : Except String (List Definition) := do
  let all ← tokens source
  let .punctuation ['#'] :: .identifier ['i','n','c','l','u','d','e'] :: .quoted _ :: rest := all
    | throw "expected the emitted translation unit's include"
  let definitions ← readDefinitions (names stem) (rest.length + 1) rest
  unless (definitions.map (·.name)).Nodup do throw "two definitions share one generated C name"
  return definitions

def Definition.lookup (definitions : List Definition) (name : String) : Except String Definition :=
  match definitions.find? (·.name == name) with
  | some definition => .ok definition
  | none => .error s!"missing C definition {name}"

def nativeUInt (token : Token) : Option Nat := do
  let .number spelling := token | none
  let value ← unsignedChars? spelling
  if value < 2 ^ 32 then some value else none

end Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.DriverSyntax
