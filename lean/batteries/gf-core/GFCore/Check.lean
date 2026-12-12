/-
# GFCore.Check — Type-check RawTerm against GrammarSig

The most important function in the GF-Lean bridge:
  check : GrammarSig → RawTerm → Except CheckError CheckedExpr

Verifies that every function name exists in the signature,
arity matches, and child result categories match expected argument categories.
Literals (str/int/float) pass through as-is. Meta variables are rejected.
-/
module

public import GFCore.Syntax

@[expose] public section

namespace GFCore

/-- Look up a function declaration by name in a kernel-reducible declaration list. -/
def findFunInList? : List (String × FunDecl) → String → Option FunDecl
  | [], _ => none
  | (nm, decl) :: rest, target =>
      if nm == target then some decl else findFunInList? rest target

/-- Generic checker parameterized by a function-declaration lookup. -/
partial def checkUsing (lookup : String → Option FunDecl) (t : RawTerm) :
    Except CheckError CheckedExpr := do
  let funName := t.funName
  let decl ← match lookup funName with
    | some d => pure d
    | none   => throw (.unknownFun funName)
  let rawArgs := t.args
  if rawArgs.size != decl.arity then
    throw (.wrongArity funName decl.arity rawArgs.size)
  if let some hint := t.catHint? then
    if hint != decl.resultCat then
      throw (.inconsistentCatHint funName hint decl.resultCat)
  let mut checkedArgs : Array CheckedExpr := #[]
  for i in [:rawArgs.size] do
    let child ← checkUsing lookup rawArgs[i]!
    let expectedCat := decl.argCats[i]!
    if child.resultCat != expectedCat then
      throw (.catMismatch funName i expectedCat child.resultCat)
    checkedArgs := checkedArgs.push child
  pure (.node decl checkedArgs)

/-- Check a RawTerm against a GrammarSig, producing a CheckedExpr or an error.
    This is the trust boundary: RawTerm is untyped wire data from GF;
    CheckedExpr is verified and safe to reason over in Lean. -/
partial def check (sig : GrammarSig) (t : RawTerm) : Except CheckError CheckedExpr := do
  checkUsing sig.findFun? t

/-- Check a RawTerm against a kernel-reducible declaration list. This is
    theorem-friendly and pairs well with generated `funsList` signatures. -/
partial def checkFromFunsList (funsList : List (String × FunDecl)) (t : RawTerm) :
    Except CheckError CheckedExpr := do
  checkUsing (findFunInList? funsList) t

/-- Check a ParseCandidate, returning a checked tree or error. -/
def checkCandidate (sig : GrammarSig) (pc : ParseCandidate) : Except CheckError CheckedExpr :=
  check sig pc.tree

/-- Check multiple ParseCandidates, collecting results. -/
def checkCandidates (sig : GrammarSig) (pcs : Array ParseCandidate)
    : Array (ParseCandidate × Except CheckError CheckedExpr) :=
  pcs.map fun pc => (pc, checkCandidate sig pc)

end GFCore
