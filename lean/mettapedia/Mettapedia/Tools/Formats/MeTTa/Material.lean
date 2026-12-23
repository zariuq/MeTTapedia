module

public import Lean.Data.Json
public import Mettapedia.Validation.MeTTa.Relay.Material
public import Mettapedia.Validation.MeTTa.Relay.FiniteObservation
public import Mettapedia.SetTheory.Hyperuniverse.FiniteScreens
public import Mettapedia.SetTheory.Hyperuniverse.PositiveInclusion
public import Mettapedia.SetTheory.Profiles.OrderedRows
public import Mettapedia.SetTheory.Profiles.StreamWindow

/-! # Closed material questions with a proposed certificate -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.Material

open Mettapedia.Validation.MeTTa.Relay.Material
open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open Lean

def picture (j : Json) : Option Checked := do
  let .arr #[.str "Picture",n,rows] := j | none
  let root ← n.getNat?.toOption
  let table ← (fromJson? (α := List (List Nat)) rows).toOption
  validate ⟨root,table⟩

def evidence : Json → Option Evidence
  | .arr #[.str "Yes",.arr #[.str "Bisimulation",cs,hits]] => do
    return .bisimulation (← (fromJson? cs).toOption) (← (fromJson? hits).toOption)
  | .arr #[.str "No",.arr #[.str "Separated",n,cs]] => do
    return .separated (← n.getNat?.toOption) (← (fromJson? cs).toOption)
  | _ => none

open Mettapedia.SetTheory.Hyperuniverse.PositiveTests

def compact : Json → Option Checked
  | .arr #[.str "Material",.str "compact",n,rows] => picture (.arr #[.str "Picture",n,rows])
  | _ => none

def query : ℕ → Json → Option (Query Checked)
  | 0,_ => none
  | _+1,.str "All" => some .all
  | _+1,.str "Self" => some .self
  | _+1,.arr #[.str "Is",p] => return .equal (← compact p)
  | _+1,.arr #[.str "Inside",p] => return .inside (← compact p)
  | _+1,.arr #[.str "Contains",p] => return .contains (← compact p)
  | n+1,.arr #[.str "Both",a,b] => return .both (← query n a) (← query n b)
  | n+1,.arr #[.str "Either",a,b] => return .either (← query n a) (← query n b)
  | _,_ => none

def classQuestion : Json → Option (Query Checked)
  | .arr #[.str "CompactClass",q] => query q.compress.utf8ByteSize q
  | _ => none

def replay (j : Json) : Option Bool := do
  if let .arr #[.str "StreamWindow",d,m,xs,decl] := j then
    let labels ← (fromJson? (α := List ℕ) xs).toOption
    return Mettapedia.SetTheory.Profiles.StreamWindow.review
      (← d.getNat?.toOption) (← m.getNat?.toOption) labels (← picture decl)
  if let .arr #[.str "Relation",m,ps,decl] := j then
    let rows ← (fromJson? (α := List (ℕ × ℕ)) ps).toOption
    return Mettapedia.SetTheory.Profiles.OrderedRows.review (← m.getNat?.toOption) rows
      (← picture decl)
  if let .arr #[.str "EqualClasses",a,b,.bool yes] := j then
    return Separation.equivalent (← classQuestion a) (← classQuestion b) == yes
  if let .arr #[.str "Included",a,b,.bool yes] := j then
    return Separation.inclusion (← classQuestion a) (← classQuestion b) == yes
  if let .arr #[.str "Separates",a,b,z] := j then
    let p ← compact z
    let x ← classQuestion a
    let y ← classQuestion b
    return decideAt p x && !decideAt p y
  if let .arr #[.str "InClass",a,b,.bool yes] := j then
    return decideClass (← classQuestion a) (← classQuestion b) == yes
  if let .arr #[.str "Member",src,q,.bool yes] := j then
    return decideAt (← compact src) (← classQuestion q) == yes
  if let .arr #[.str "Screen",src,q,k,.arr #[.str tag,m]] := j then
    let p ← compact src
    let f ← classQuestion q
    let d ← k.getNat?.toOption
    if d ≠ (← m.getNat?.toOption) then return false
    let pass := d == 0 || screen p (min (d-1) (bound p f)) f
    return tag == (if pass then "Open" else "Excluded")
  if let .arr #[.str "View",src,k,.arr #[.str "Shadow",m,ts]] := j then
    let p ← picture src
    let depth ← k.getNat?.toOption
    let horizon ← m.getNat?.toOption
    let rows ← (fromJson? (α := List (List (List Nat))) ts).toOption
    if depth ≠ horizon then return false
    return Mettapedia.Validation.MeTTa.Relay.FiniteObservation.accept p depth rows
  let .arr #[.str name,a,b,proof] := j | none
  let q ← match name with
    | "Equal" => some Question.equal
    | "Member" => some Question.member
    | _ => none
  return check (← picture a) (← picture b) q (← evidence proof)

end Mettapedia.Tools.Formats.MeTTa.Material

end
