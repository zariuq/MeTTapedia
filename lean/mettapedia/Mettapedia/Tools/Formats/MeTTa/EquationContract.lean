module

public import Mettapedia.Tools.Formats.MeTTa.EquationMethod
public import Mettapedia.Tools.Formats.MeTTa.KernelArticle
public import Mettapedia.Validation.MeTTa.Relay.EquationContract

/-!
# A single request for method reuse and a dependent postcondition

The method side and the kernel side receive the very same replacement
declaration. The receiver constructs the goal from the caller's family,
the replacement name and the exact fixed argument. A packet cannot
supply an easier goal or a separate definition just for the proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.EquationContract

open Mettapedia.Validation.MeTTa.Relay.EquationContract
open Mettapedia.Validation.MeTTa.Relay.KernelReplay
open EquationMethod

/-- Count a submitted unary numeral, rather than expanding an unbounded
binary parameter into a term. -/
def numeral : ℕ → J → Option ℕ
  | 0,_ => none
  | n+1,t => do
    if t == .str "zero" then return 0
    let [.str "succ",u] ← fields t | none
    return (← numeral n u) + 1

abbrev Candidate := Slice × Mettapedia.Validation.MeTTa.Relay.EquationMethod.Plan

structure Target where
  fresh : Slice
  family : J
  rows : List J
  goal : J

def predicateType : J :=
  form "Pi" [.str "Nat",form "Pi" [.str "Nat",form "Sort" [.num 0]]]

def candidate (j : J) : Option Candidate := do
  let [.str "Candidate",old,param,method] ← fields j | none
  let (z,s) ← readSource old.compress.utf8ByteSize old
  return (⟨z,s,← nat param⟩,← readPlan method)

def target (fresh arg pred : J) : Option Target := do
  let fuel := fresh.compress.utf8ByteSize
  let [.str "ScopedRecords",header,a,b,compiled,proof] ← fields fresh | none
  let (u,v) ← readSource fuel (form "ScopedRecords" [header,a,b,compiled])
  let [.str "Contextual",_,decl] ← fields compiled | none
  let [.str ":",.str name,_] ← fields decl | none
  let [.str "Contextual",w,opaqueRow] ← fields proof | none
  guard (nat w == some 0)
  let [.str ":",.str label,body] ← fields opaqueRow | none
  let [.str "Opaque",_,_] ← fields body | none
  let y ← numeral arg.compress.utf8ByteSize arg
  let family := form "Has" [pred,predicateType]
  let output := form "Ref" [.str name,idx 0,arg]
  let atResult := form "App" [form "App" [pred,idx 0],output]
  let goal := form "Has" [form "Ref" [.str label],form "Pi" [.str "Nat",atResult]]
  return ⟨⟨u,v,y⟩,family,[decl,opaqueRow],goal⟩

/-- Only the sender's old sources, arguments and plans vary in a group.
A malformed candidate occupies its own position in the response. -/
def group (j : J) : Option (Option Target × List (Option Candidate)) := do
  match ← fields j with
  | [.str "EquationContract",old,param,method,fresh,arg,pred] =>
    return (target fresh arg pred,[candidate (form "Candidate" [old,param,method])])
  | .str "EquationContracts" :: fresh :: arg :: pred :: xs =>
    guard (!xs.isEmpty)
    return (target fresh arg pred,xs.map candidate)
  | _ => none

def assess (initial lifted : Snapshot KernelArticle.Catalog) (t : Target)
    (xs : List (Option Candidate)) : List (Result Unit) :=
  alternatives KernelArticle.reader initial lifted t.fresh t.family t.rows t.goal xs

end Mettapedia.Tools.Formats.MeTTa.EquationContract
