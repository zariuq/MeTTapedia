module

public import Mettapedia.Validation.GSLT.DependentJudgments
public import Mettapedia.GSLT.Compilation.Correctness.DependentProofResolution

/-!
# Argument interpretations in the authored judgment theories

The same translation acts on an ordinary hypothesis, a hypothesis
under a fresh name and an index-changing dependent judgment. In each
case the receiving checker replays the transported instructions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ArgumentMaps

open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay (Move)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Validation.GSLT.DependentJudgments

variable {L K : Language}

def x := Pattern.fvar "port0"
def y := Pattern.fvar "port1"

def index (payload argument : Pattern) : Direct.Data :=
  ⟨[("mark",⟨"view",[.apply "Succ" [x],payload]⟩)],[(0,[argument])]⟩

def reorder (second : Pattern) : Direct.Data :=
  ⟨[("pair",⟨"put",[y,second]⟩),("saved",⟨"got",[y,x]⟩),("local",⟨"branch",[y,x]⟩)],
    [(0,[]),(1,[x,y]),(2,[x,y])]⟩

def bound (hint : String) (extra : Pattern) : Direct.Data :=
  let boxed := Pattern.apply "Box" [Pattern.lambda (some hint) (.apply "Fork" [.fvar hint,extra])]
  Direct.Data.mk [("hold",⟨"bind",[boxed]⟩),("inside",⟨"has",[x,boxed]⟩)] [(0,[x]),(1,[x])]

def load (L K : Language) (data : Direct.Data) : Decode (Direct L K) := do
  let some d := Direct.read L K data | throw "ill-scoped position or undeclared operation in a template"
  return d

def exchange (d : Direct L K) (source : Ticket L) (log : Record L) : Bool := Id.run do
  let some first := propose L.entry (allowance L.entry) L.declarations | return false
  let some second := propose K.entry (allowance K.entry) K.declarations | return false
  return (d.transfer (allowance K.entry) (result L source) first second log).isSome

def composite (d : Direct L K) (back : Direct K L) (root : Ticket L) : Bool := Id.run do
  let some src := propose L.entry (allowance L.entry) L.declarations | return false
  let some dst := propose K.entry (allowance K.entry) K.declarations | return false
  let input := result L root
  let some y := d.transfer (allowance K.entry) input src dst (leaf L root) | return false
  let some z := back.transfer (allowance L.entry) (d.templates.request input) dst src y | return false
  let some w := (d.compose back).transfer (allowance L.entry) input src src (leaf L root) | return false
  let [.enter first,.test,.yield ()] := z | return false
  let [.enter second,.test,.yield ()] := w | return false
  let expected := some [Tm.app (literal "Succ") (literal "Zero"),tag (Tm.app (literal "Succ") (literal "Zero"))]
  return arguments L (result L first) == expected && arguments L (result L second) == expected

/-- Two equal results occupy distinct positions. The last call cites the
second one. A citation of the still unfinished result must fail. -/
def shared (d : Direct L K) (seed use : Ticket L) : Bool := Id.run do
  let some src := propose L.entry (allowance L.entry) L.declarations | return false
  let some dst := propose K.entry (allowance K.entry) K.declarations | return false
  let call := result L seed
  let previous : Submission L := (call,leaf L seed)
  let entries := fun i => [previous,previous,(result L use,
      [.enter use,.test,.push call,.cite i call (),.pop (),.yield ()])]
  unless (submit L src (entries 1)).isSome do return false
  let some moved := d.entries (allowance K.entry) (entries 1) | return false
  let [_,_,(_, [.enter _,.test,.push a,.cite 1 b (),.pop (),.yield ()])] := moved | return false
  unless a = d.templates.request call ∧ b = a do return false
  let some invalid := d.entries (allowance K.entry) (entries 2) | return false
  return (submit K dst moved).isSome && (submit K dst invalid).isNone

/-- Use a derived proof of the caller's result in place of its rule.
The received proof introduces a local assumption and does not need
the image of Seed. That child still has to be checked. -/
def derived (L : Language) (seed use intro : Ticket L) (under : Record L) : Bool := Id.run do
  let data : Direct.Data :=
    ⟨[("pair",⟨"pair",[x,y]⟩),("saved",⟨"local",[x,y]⟩),("local",⟨"local",[x,y]⟩)],[]⟩
  let some rules := Direct.collect (Direct.header L L data) | return false
  let f : Templates L.judgments L.judgments := ⟨id,rules⟩
  let q := result L use
  let src := node L use [seed]
  let parts : Record L → List (Record L) := fun child => [under,[],[],child,[],[],[],[]]
  let some out := Graft.install f #[] q src (parts (leaf L seed)) | return false
  unless out.length = under.length ∧ out.length > src.length do return false
  unless review L #[] (result L intro) out do return false
  return (Graft.install f #[] q src (parts [])).isNone

/-- An open proof can cite exactly the selected premise. A reference
past that one-slot list must fail, even with a matching conclusion. -/
def plug (L : Language) (seed use : Ticket L) : Bool := Id.run do
  let f := Templates.identity L.judgments
  let q := result L use
  let src := node L use [seed]
  let c := result L seed
  let parts : Nat → List (Record L) := fun i =>
    [[.enter use,.test,.push c,.cite i c (),.pop (),.yield ()],[],[],leaf L seed,[],[],[],[]]
  let some out := Graft.install f #[] q src (parts 0) | return false
  unless review L #[] q out do return false
  return (Graft.install f #[] q src (parts 1)).isNone

/-- The same identity template permits two different records for the
same local judgment. The child can use either a hypothesis or an
inference with the same conclusion. Both records must replay with
their original assumption context, and a bad unused child must fail. -/
def alternatives (L : Language) (intro inner fromHyp fromRule : Ticket L) : Bool := Id.run do
  let f := Templates.identity L.judgments
  let q := result L intro
  let inside := result L inner
  let branch (last : Ticket L) : Record L :=
    [.enter intro,.test,.push inside] ++ node L inner [last] ++ [.pop (),.yield ()]
  let src := branch fromHyp
  let choose (last : Ticket L) (omitChild : Bool) (t : Ticket L) : Option (Record L) :=
    if result L t = q then some (branch last)
    else if result L t = inside then some (node L inner [fromHyp])
    else if omitChild then some [] else some (leaf L fromHyp)
  let run (last : Ticket L) (omitChild : Bool) :=
    Graft.Resolve.run f (choose last omitChild) 0 #[] q src
  let some (ps,u) := run fromHyp false | return false
  let some (qs,v) := run fromRule false | return false
  unless (Graft.install f #[] q src ps).isSome && (Graft.install f #[] q src qs).isSome do return false
  unless review L #[] q u && review L #[] q v do return false
  let some (Move.enter first) := (u : Record L)[6]? | return false
  let some (Move.enter second) := (v : Record L)[6]? | return false
  let .hypothesis .. := first.citation | return false
  let .rule .. := second.citation | return false
  return (run fromRule true).isNone

def marked (L K : Language) : Decode Nat := do
  let fuel := allowance K.entry
  let successor := Pattern.apply "Succ" [x]
  let payload := Pattern.apply "Tag" [successor]
  let change ← load L K (index payload successor)
  let wrong ← load L K (index y successor)
  let old ← load L K (index payload x)
  let back ← load K L ⟨[("view",⟨"mark",[x,y]⟩)],[(0,[x])]⟩
  let root ← chosen L "Make" .nil [literal "Zero"]
  let zero := literal (n := 0) "Zero"
  let value := Tm.app (literal "Succ") zero
  let expected := some [value,tag value]
  let input := result L root
  report "dependent argument" [
    ("typed interpretation",change.check fuel),
    ("wrong index",!Templates.check L K wrong.templates fuel),
    ("mistyped output",!wrong.check fuel),
    ("valid fields with wrong rule", Templates.check L K old.templates fuel && !old.check fuel),
    ("renaming in reverse",back.check (allowance L.entry)),
    ("target output",arguments K (change.templates.request input) == expected),
    ("composition",arguments L ((change.templates.thenMap back.templates).request input) == expected),
    ("composite log",composite change back root),
    ("replay",exchange change root (leaf L root)),
    ("missing type evidence",!exchange change root [.enter root,.yield ()]),
    ("unknown port",(Direct.read L K (index (.fvar "port9") successor)).isNone)]

def assumption (L K : Language) : Decode Nat := do
  let d ← load L K (reorder (.apply "Wrap" [x]))
  let wrong ← load L K (reorder x)
  let seed ← chosen L "Seed" .nil []
  let use ← chosen L "Use" .nil [literal "A",literal "Red"]
  let intro ← chosen L "Open" .nil [literal "A",literal "Red"]
  let [child] := (activate L intro.citation).obligations.children | throw "missing local goal"
  let some i := (List.finRange L.instructions.length).find? fun j => (atIndex L j).label == "Use"
    | throw "missing Use"
  let some inner := proposeAt L (allowance L.entry) i child.context child.assumptions [literal "A",literal "Red"]
    | throw "unavailable inner call"
  let [last] := (activate L inner.citation).obligations.children | throw "lost local premise"
  let some fromHyp := if h : 0 < last.assumptions.length then
      suggest L (allowance L.entry) (.hypothesis last.context last.assumptions ⟨0,h⟩)
    else none | throw "missing local hypothesis"
  let some seedIndex := (List.finRange L.instructions.length).find? fun j => (atIndex L j).label == "Seed"
    | throw "missing Seed"
  let some fromRule := proposeAt L (allowance L.entry) seedIndex last.context last.assumptions []
    | throw "unavailable local Seed"
  let start : Record L := [.enter intro,.test,.push child]
  let log := start ++ node L inner [fromHyp] ++ [.pop (),.yield ()]
  report "hypothesis transport" [
    ("reordering with a derived output",d.check (allowance K.entry)),
    ("missing constructor",!wrong.check (allowance K.entry)),
    ("repeated applications",exchange d use (node L use [seed])),
    ("ordered citations",shared d seed use),
    ("derived local rule",derived L seed use intro log),
    ("open premise use",plug L seed use),
    ("proof alternatives over identity",alternatives L intro inner fromHyp fromRule),
    ("open hypothesis",exchange d intro log),
    ("different lookup",!exchange d intro (start ++ node L inner [seed] ++ [.pop (),.yield ()])),
    ("ordered result",arguments K (d.templates.request (result L use)) ==
      some [literal "Red",literal "A"])]

def fresh (L K : Language) : Decode Nat := do
  let d ← load L K (bound "a" x)
  let renamed ← load L K (bound "r" x)
  let captured ← load L K (bound "a" (.fvar "a"))
  let root ← chosen L "Introduce" .nil [literal "A"]
  let [child] := (activate L root.citation).obligations.children | throw "missing fresh parameter"
  let some i := (List.finRange L.instructions.length).find? fun j => (atIndex L j).label == "Hold"
    | throw "missing Hold"
  let some hold := proposeAt L (allowance L.entry) i child.context child.assumptions [literal "A"]
    | throw "missing inner proof under the binder"
  let log := node L root [hold]
  let fuel := allowance K.entry
  report "scope transport" [
    ("open argument",d.check fuel),
    ("renaming",renamed.check fuel),
    ("typed shadowing",Templates.check L K captured.templates fuel),
    ("capture refused",!captured.check fuel),
    ("transport",exchange d root log),
    ("renamed transport",exchange renamed root log),
    ("refusal on capture",!exchange captured root log)]

def all (tree : Atom) : Decode Nat := do
  let language := fun name => read [] tree (some name)
  let a ← marked (← language "Mark") (← language "View")
  let b ← assumption (← language "Source") (← language "Target")
  let c ← fresh (← language "BinderSource") (← language "BinderTarget")
  return a + b + c

end Mettapedia.Validation.GSLT.ArgumentMaps
