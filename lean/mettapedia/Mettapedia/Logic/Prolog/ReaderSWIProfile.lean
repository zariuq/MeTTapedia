module

public import Mettapedia.Logic.Prolog.ReaderConditional

/-!
# Pinned SWI read-time operator profile

This module records only the operator exports needed while reading the pinned
PeTTa Prolog source closure.  It is deliberately fail-closed: an import not in
the measured closure is an error rather than an assumption that the imported
source exports no operators.

The declarations come from the module headers shipped by SWI-Prolog V10.1.9.
`library(janus)` exports the prefix operators `@` and `#`; `library(clpfd)`
exports its finite-domain operator family.  The other pinned imports below
were measured to add no operators to the importing module.
-/


@[expose] public section

namespace Mettapedia.Logic.Prolog.ReaderSWIProfile

open ReaderDirective SourceSignature

inductive Error where
  | malformedImportSource
  | unclassifiedImport (source : String)
deriving DecidableEq, Repr

inductive ConditionError where
  | unclassifiedCondition
deriving DecidableEq, Repr

def update (priority : Nat) (specifier : ReaderOperator.Specifier)
    (name : String) : ReaderDirective.Update := {
  priority
  specifier
  names := [name]
}

/-- Operators exported by SWI V10.1.9 `library(janus)`. -/
def janusOperators : List ReaderDirective.Update := [
  update 200 .fy "@",
  update 50 .fx "#"
]

/-- Operators exported by SWI V10.1.9 `library(clpfd)`. -/
def clpfdOperators : List ReaderDirective.Update := [
  update 760 .yfx "#<==>",
  update 750 .xfy "#==>",
  update 750 .yfx "#<==",
  update 740 .yfx "#\\/",
  update 730 .yfx "#\\",
  update 720 .yfx "#/\\",
  update 710 .fy "#\\",
  update 700 .xfx "#>",
  update 700 .xfx "#<",
  update 700 .xfx "#>=",
  update 700 .xfx "#=<",
  update 700 .xfx "#=",
  update 700 .xfx "#\\=",
  update 700 .xfx "in",
  update 700 .xfx "ins",
  update 700 .xfx "in_set",
  update 450 .xfx ".."
]

def pathAux : Nat -> SourceSignature.Term -> Option String
  | 0, _ => none
  | _ + 1, .const (.atom name) => some name
  | fuel + 1, .app indicator arguments =>
      match indicator.name, List.ofFn arguments with
      | "/", [left, right] => do
          let leftPath <- pathAux fuel left
          let rightPath <- pathAux fuel right
          pure (leftPath ++ "/" ++ rightPath)
      | _, _ => none
  | _ + 1, _ => none

def path? (term : SourceSignature.Term) : Option String :=
  pathAux (term.size + 1) term

/-- Canonical stable spelling used by both the read-time operator profile and
source-unit dependency resolvers. -/
def sourceKey? (term : SourceSignature.Term) : Option String :=
  match term with
  | .const (.atom name) => some name
  | .app indicator arguments =>
      match indicator.name, List.ofFn arguments with
      | "library", [path] => return "library(" ++ (← path? path) ++ ")"
      | _, _ => none
  | _ => none

def operatorEmptyImports : List String := [
  "library(uuid)",
  "library(random)",
  "library(error)",
  "library(debug)",
  "library(listing)",
  "library(aggregate)",
  "library(thread)",
  "library(lists)",
  "library(pairs)",
  "library(yall)",
  "library(apply)",
  "library(apply_macros)",
  "library(process)",
  "library(filesex)",
  "library(readutil)",
  "library(pcre)",
  "library(dcg/basics)"
]

/-- Fail-closed read-time operator profile for the pinned PeTTa source
closure.  `metta` is a non-module source loaded by `main.pl`; reading it
imports Janus before CLP(FD), so its resulting reader environment contains
both exported operator families. -/
def pinnedPeTTa : ReaderDirective.ImportProfile Error := fun source =>
  match sourceKey? source with
  | none => .error .malformedImportSource
  | some "library(janus)" => .ok janusOperators
  | some "library(clpfd)" => .ok clpfdOperators
  | some "metta" => .ok (janusOperators ++ clpfdOperators)
  | some key =>
      if key ∈ operatorEmptyImports then .ok []
      else .error (.unclassifiedImport key)

def isPrivateBtreeIndicator : SourceSignature.Term -> Bool
  | .app indicator arguments =>
      match indicator.name, List.ofFn arguments with
      | "/", [.const (.atom "$btree_find_node"),
          .const (.integer (.ofNat 5))] => true
      | _, _ => false
  | _ => false

/-- Read-time condition profile needed by the pinned `library(assoc)` source.
The private C predicate `$btree_find_node/5` is absent from the verified
runtime, so the source loader selects the library's portable Prolog arm.
Pinned SWI itself provides that private predicate and selects its C-backed
arm; this profile records the verified runtime's environment, not an assertion
that both systems select the same source arm.
Every other condition remains an explicit unsupported boundary. -/
def pinnedPeTTaCondition :
    ReaderConditional.ConditionProfile ConditionError
  | .call atom =>
      match atom.symbol.name, List.ofFn atom.args with
      | "current_predicate", [indicator] =>
          if isPrivateBtreeIndicator indicator then .ok false
          else .error .unclassifiedCondition
      | _, _ => .error .unclassifiedCondition
  | _ => .error .unclassifiedCondition

end Mettapedia.Logic.Prolog.ReaderSWIProfile
