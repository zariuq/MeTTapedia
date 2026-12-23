module

public import Mettapedia.Validation.GSLT.InferenceReceipt
public import Mettapedia.Tools.Formats.GSLT.NamedArticles

/-!
# From unordered local facts to an ordered hypothetical judgment

A frequent rule binds a fresh argument, assumes a fact about that
argument, then asks a question. The rule fixes the scope order; the
article may list its bindings and assumptions in a different order.
Recover the order from the requests of the parent inference. In the
fragment here each local assumption has the newly bound variable as
its last input. A missing, extra or ambiguous field is a failure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.InferenceReceipt.Keyed

open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.Tools.Formats.GSLT.NamedArticles (named)
open Transport (Stage Certified)

abbrev Layout := List (Option String)

def binding (x : String) : Atom → Bool
  | .expr [.sym "binding",.sym y,_] => x == y
  | _ => false

def assumption (x : String) : Atom → Bool
  | .expr [.sym "hypothesis",_,_,.expr (.sym "arguments" :: inputs),_] =>
    inputs.getLast? == some (.sym x)
  | _ => false

/-- Positions refer to occurrences, not to values. -/
structure Exchange (fields : List Atom) where
  sites : List (Fin fields.length)
  complete : sites.Perm (List.finRange fields.length)

variable {fields : List Atom}

def Exchange.ordered (e : Exchange fields) : List Atom :=
  e.sites.map fields.get

theorem Exchange.preserves (e : Exchange fields) : e.ordered.Perm fields := by
  simpa only [ordered, List.map_get_finRange] using e.complete.map fields.get

/-- Both sides of an article number hypotheses from one. -/
def Exchange.follow (e : Exchange fields) (i : Nat) : Except String Nat :=
  match e.sites.findIdx? (fun p => p.val + 1 == i) with
  | none => .error "uncited assumption"
  | some k => .ok (k+1)

theorem Exchange.follow_same (e : Exchange fields) {i j : Nat}
    (h : e.follow i = .ok j) :
    ∃ a, fields[i-1]? = some a ∧ e.ordered[j-1]? = some a := by
  unfold follow at h
  split at h
  · contradiction
  · rename_i k hit
    cases h
    obtain ⟨len,eq,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    let pos := e.sites[k]
    have hi : pos.val + 1 = i := eq_of_beq eq
    refine ⟨fields.get pos, ?_, ?_⟩
    · simpa only [← hi, Nat.add_sub_cancel, List.get_eq_getElem] using List.getElem?_eq_getElem pos.isLt
    · simp [ordered, List.getElem?_eq_getElem len, pos]

def locateOne (xs : List Atom) (test : Atom → Bool) : Except String (Fin xs.length) := do
  let [i] := (List.finRange xs.length).filter (fun j => test (xs.get j))
    | throw "missing or ambiguous local field"
  return i

def arrange (xs : List Atom) (layout : Layout) : Except String (Exchange xs) := do
  let sites ← layout.zipIdx.mapM fun (entry,i) => do
    match entry with
    | some x => locateOne xs (binding x)
    | none =>
      let some (some x) := layout[i+1]? | throw "hypothesis without a key"
      locateOne xs (assumption x)
  if perm : sites.Perm (List.finRange xs.length) then return ⟨sites,perm⟩
  else throw "duplicated or unused local field"

def reorder (layout : Layout) : Atom → Except String Atom
  | .expr (op :: .expr [.sym "sequent",j,ins,outs,.expr (.sym "context" :: fields)] :: tail) => do
    let e ← arrange fields layout
    let q := Atom.expr [.sym "sequent",j,ins,outs,.expr (.sym "context" :: e.ordered)]
    match op,tail with
    | .sym "assumption",[slot] =>
      return .expr [op,q,.gnd (.int (← e.follow (← natural slot)))]
    | .sym "inference",_ => return .expr (op :: q :: tail)
    | _,_ => throw "unrecognized proof node"
  | _ => throw "missing sequent"

variable {p : Program}

def childrenAt (o : Order p) (layout : Layout) : Atom → Except String (List (Nat × Layout))
  | .expr [.sym "inference",_,slot,.expr [.sym "fresh",a,_],
      .expr (.sym "parents" :: refs),_,_] => do
    let some i := o.slots[← natural slot]? | throw "bad inference site"
    let (_,scopes) := requests (← natural a) layout (p.inferences.get i).premises
    unless refs.length = scopes.length do throw "premise count changed"
    return (← refs.mapM natural).zip scopes
  | .expr [.sym "assumption",_,_] => return []
  | _ => throw "unrecognized proof node"

/-- Run from the requested conclusion towards the leaves. Shared nodes
must receive one and the same scope from all their parents. -/
def linearize (o : Order p) : Atom → Except String Atom
  | .expr (.sym "derivation" :: entries) => do
    if entries.isEmpty then throw "missing root"
    let mut pending : Array (Option Layout) := (Array.replicate entries.length none).push (some [])
    let mut result := []
    for (entry,j) in entries.zipIdx.reverse do
      let some (some layout) := pending[j+1]? | throw "disconnected article"
      result := (← reorder layout entry) :: result
      for (k,scope) in ← childrenAt o layout entry do
        unless 0 < k && k ≤ j do throw "citation is not earlier"
        let some old := pending[k]? | throw "unknown citation"
        if let some previous := old then
          unless previous = scope do throw "shared citation in different scopes"
        else pending := pending.set! k (some scope)
    return .expr (.sym "derivation" :: result)
  | _ => throw "expected a derivation"

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (declIndex)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

/-- The requested judgment is an independent input, not a projection
of the submitted derivation. -/
def replay (S : Stage) (o : Order S.program) (level : Nat) (head : String)
    (args : List Pattern) (proof sub : Atom) : Except String (Certified S) := do
  let body ← named 0 proof
  let aligned ← linearize o body
  let fillings ← named 0 sub
  read S o level head args aligned fillings

theorem replay_sound {S : Stage} {o : Order S.program} {level : Nat}
    {head : String} {args : List Pattern} {proof sub : Atom} {result : Certified S}
    (ok : replay S o level head args proof sub = .ok result) :
    result.Supported ∧ ∃ j, declIndex S.heads head = some j ∧
      result.goal = ⟨(0:Nat),[],(j,args)⟩ ∧ Answer S.model S.heads S.rules result.goal := by
  unfold replay at ok
  obtain ⟨_,_,h⟩ := Except.bind_eq_ok ok
  obtain ⟨_,_,h'⟩ := Except.bind_eq_ok h
  obtain ⟨_,_,done⟩ := Except.bind_eq_ok h'
  exact read_sound done

end Mettapedia.Validation.GSLT.InferenceReceipt.Keyed
