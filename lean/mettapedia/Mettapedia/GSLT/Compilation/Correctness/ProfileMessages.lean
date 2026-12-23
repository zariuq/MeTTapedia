module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes

/-!
# Lexical and scope profiles as ordered data

A profile is a closed message with data as its reply. The same label
can take several arities, even in one profile. Give each data label
one vector of its children. The inverse recovers the original data
tree including its order, duplicate children and nullary payloads.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ProfileMessages

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open MovementTelescopes

inductive Tree where
  | node (label : String) (children : List Tree)

def labels : Tree → List String
  | .node l xs => l :: xs.flatMap labels

def read : Pattern → Option Tree
  | .apply l xs => return .node l (← xs.mapM read)
  | _ => none

def original : Tree → Pattern
  | .node l xs => .apply l (xs.map original)

def encode : Tree → Pattern
  | .node l xs => .apply l [.collection .vec (xs.map encode) none]

def decode : Pattern → Option Tree
  | .apply l [.collection .vec xs none] => return .node l (← xs.mapM decode)
  | _ => none

theorem roundtrip (t : Tree) : decode (encode t) = some t := by
  induction t using Tree.rec (motive_2 := fun xs => (xs.map encode).mapM decode = some xs) with
  | node l xs ih => simp [encode,decode,ih]
  | nil => rfl
  | cons x xs h ih => simp [List.mapM_cons,h,ih]

theorem authored (t : Tree) : read (original t) = some t := by
  induction t using Tree.rec (motive_2 := fun xs => (xs.map original).mapM read = some xs) with
  | node l xs ih => simp [original,read,ih]
  | nil => rfl
  | cons x xs h ih => simp [List.mapM_cons,h,ih]

def message : String → String → String → Bool
  | "TokenProfileData","GetTokenProfile","TokenProfileV1"
  | "TokenProfileData","GetTokenProfile","TokenProfileV2"
  | "TokenProfileData","GetTokenProfile","BinaryTokenProfile"
  | "ScopeProfileData","GetScopeProfile","ScopeProfile" => true
  | _,_,_ => false

def symbol (sort label : String) : GrammarRule where
  label := label
  category := sort
  params := [.simple "children" (.collection .vec (.base sort))]
  syntaxPattern := []

/-- The declarations of ordinary computations stay closed. Only a
profile request gives its literal reply the profile's data signature. -/
def expand (s : Selection) : Option Selection := do
  let [.objects (.types [ty]),.objects (.terms [request] [])] := s.parts | none
  let [site] := s.sites | none
  let .movement r := site.statement | none
  let .apply head _ := r.right | none
  guard (request.params.isEmpty && request.category == ty.name &&
    message ty.name request.label head && !r.producesEquation &&
    r.context.isEmpty && r.premises.isEmpty &&
    (r.left == .apply request.label [] || r.left == .fvar request.label))
  let tree ← read r.right
  let ls := (labels tree).eraseDups
  guard (!(ls.contains request.label))
  let movement : Movement := {r with left := .apply request.label [],right := encode tree}
  return {parts := [.objects (.types [ty]),.objects (.terms (request :: ls.map (symbol ty.name)) ls)],
          sites := [{site with statement := .movement movement}],target := s.target,distinct := by simp}

#print axioms roundtrip
#print axioms authored

end Mettapedia.GSLT.Compilation.Correctness.ProfileMessages
