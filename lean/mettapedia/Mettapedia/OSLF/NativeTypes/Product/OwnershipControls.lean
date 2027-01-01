module

public import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public meta import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-!
# Allocated names, nested binders and lexical restrictions

The continuation of a loan uses the new loan at index zero and the
owner at index one. Returning the owner as if it were the loan must
fail. The same test applies when both binders display the same name.
Removing the three restriction laws leaves the declared bag unit in
force. It does not permit a vacuous restriction to disappear.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Product.OwnershipControls

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.Syntax

#module_file "../../../../artifacts/oslf-languages/ownership/OwningHO.module"
#module_file "../../../../artifacts/oslf-languages/ownership/OwningScope.module"

def world := moduleInput OwningHO.library OwningHO.module none
def scope := moduleInput OwningScope.library OwningScope.module none

def lexical (congruence : Bool := true) : Except String FileInput := do
  let .ordinary reading ← scope | throw "expected a rewrite language"
  let l := reading.presentation
  let rows := l.rewrites.filter (fun r => congruence || r.premises.isEmpty)
  return .ordinary (← issueModule (.ok { l with «equations» := [], «rewrites» := rows }))

def status (source : Except String FileInput) (subject formula : String)
    (settings : List String := []) (budget : ℕ := 8) : Option String := do
  let (l,cfg,q,t) ← (readQuestion source formula subject settings).toOption
  let a ← (answerFor cfg l q t budget none).toOption
  return statusKind a

def body (index : ℕ) :=
  "(Run (New (lam p (Lend (bvar 0) (lam p (Back (bvar " ++ toString index ++
    ") (Write (bvar 1) (Free (bvar 1) Done))))))))"

def allocated (index : ℕ) := "(World None (bag " ++ body index ++ "))"

def worldDone := "(reach (World (More (More None (fvar a)) (fvar aa)) (bag (Run Done))))"
def lexicalDone := "(reach (PiNu (lam (PiNu (lam (Run Done))))))"

#guard status world (allocated 0) worldDone ["allocate=FreshAtom","fuel=5"] == some "established"
#guard status world (allocated 1) worldDone ["allocate=FreshAtom","fuel=5"] == some "refuted"
#guard status (lexical true) (body 0) lexicalDone ["fuel=5"] == some "established"
#guard status (lexical true) (body 1) lexicalDone ["fuel=5"] == some "refuted"
#guard status (lexical true) (body 0) "(reach (Run Done))" ["fuel=5"] == some "refuted"
#guard status (lexical false) (body 0) "(dia (box bot))" ["fuel=5"] == some "established"
#guard status (lexical true) (body 0) "(dia (dia (dia top)))" ["fuel=1"] == some "suspended"
#guard status (lexical true) (body 0) lexicalDone ["fuel=5"] 2 == some "suspended"

def retained := "(Run (New (lam p (New (lam p (Free (bvar 0) Done))))))"
def retainedGoal := "(reach (PiNu (lam (bag (Owned (bvar 0)) (Run Done)))))"

#guard status scope (body 0) "(reach (Run Done))" ["fuel=5"] == some "established"
#guard status scope (body 1) "(reach (Run Done))" ["fuel=5"] == some "refuted"
#guard status scope retained retainedGoal ["fuel=5"] == some "established"
#guard status scope retained "(reach (Run Done))" ["fuel=5"] == some "refuted"
#guard status scope (body 0) "(reach (Run Done))" ["fuel=1"] == some "suspended"

/-- The first action is independent of every binder. The return action
uses two names, even though its syntax mentions only the loan. -/
def backAt (n : ℕ) :=
  let path := (List.range n).foldl (fun l _ => "(under ResCong " ++ l ++ ")") "(rule DoBack)"
  "(dia (dia (dia " ++ path ++ " top)))"

#guard status scope (body 0) "(dia (rule ResCong) top)" ["fuel=5"] == some "established"
#guard status (lexical true) (body 0) "(dia (rule ResCong) top)" ["fuel=5"] == some "refuted"
#guard status scope (body 0) (backAt 1) ["fuel=5"] == some "refuted"
#guard status scope (body 0) (backAt 2) ["fuel=5"] == some "established"
#guard status scope (body 0) (backAt 3) ["fuel=5"] == some "established"
#guard status scope (body 0) "(dia (under DoNew any) top)" ["fuel=5"] == some "refuted"

end Mettapedia.OSLF.NativeTypes.Product.OwnershipControls
