module

public import Mettapedia.Validation.GSLT.OpenedCandidates
public import Mettapedia.Validation.GSLT.CollectionAddress
public import Mettapedia.Validation.GSLT.IndexedCertificate
public import Mettapedia.GSLT.Compilation.Correctness.Presentations.SourceInstallation
public import Mettapedia.Validation.GSLT.MovementReceiptJudgments

/-!
# Checking a native contextual movement

The source determines the allowed positions. At each address we open
the indicated binders and reconstruct the child sequent. At the hole
we replay the named rule with its actual inputs. A relation backed by
a step contributes its own line, with the supporting step as a premise.
The same line checker then handles the entire path or judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ContextualMovement

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open DependentJudgments
open IndCompiler.Contextual
open LbnfDecode (Decode)
open MovementReceipt (natural form)
open Motion (Query)

export SourceInstallation (route tuple service selection install)

variable (P : Program)

abbrev Line := P.Claim × Option P.Label
abbrev Piece := P.Claim × List (Line P)

def attach (q : Query P.root) (k : Program.Key) (inner : Piece P) : Decode (Piece P) := do
  let claim ← form P.root q
  let l : P.Label := .inr (.inl (k,claim,[],inner.1,[]))
  unless P.read claim l = some [inner.1] do throw "unlicensed context or provider"
  return (claim,inner.2 ++ [(claim,some l)])

/-- The issued rule still concludes its own instance. A separate
checked computation accounts for differences in displayed normal form. -/
def displayAs (q : Query P.root) (internal : Piece P) : Decode (Piece P) := do
  if q = internal.1.val then return internal
  let c ← form P.root q
  let l : P.Label := .inr (.inr (.inr (.inl (Motion.allowance P.root.entry),internal.1)))
  unless P.read c l = some [internal.1] do throw "the displayed sequent is not a computation of this instance"
  return (c,internal.2 ++ [(c,some l)])

/-- Recover a proposed display of a call after applying its bound
functions. displayAs independently checks the conversion at the call. -/
def normalizedCall (q : Query P.root) : Query P.root :=
  match q.goal with
  | .judgment c =>
    let reduce := DependentFormation.Standard.choices.normalize (Motion.allowance P.root.entry)
    {q with goal := .judgment {c with values := fun i => reduce (c.values i)}}
  | _ => q

/-- Only a declared service can mediate between a requested judgment and
the step reported by the provider. A changed channel or scope is rejected. -/
def connect (q : Query P.root) (child : Piece P) : Decode (Piece P) := do
  if q = child.1.val then return child
  if Motion.Display.agrees P.root (Motion.allowance P.root.entry) child.1.val q then
    return ← displayAs P q child
  let normalized := normalizedCall P q
  let choices := (List.range P.services.length).filterMap fun i =>
    (P.child (.inr i) normalized).map (i,·)
  let [(i,expected)] := choices | throw "no unique step provider for this premise"
  let fromStep ← attach P normalized (.inr i) (← displayAs P expected child)
  displayAs P q fromStep

def invoke (q : Query P.root) (ticket : AuthoredMotion.Native.Ticket P.root)
    (children : List (Piece P)) : Decode (Piece P) := do
  let some (_,ps) := AuthoredMotion.Native.children P.root q ticket
    | throw "invalid rule at this sequent"
  unless ps.length = children.length do throw "changed premise count"
  let checked ← (ps.zip children).mapM fun (p,c) => connect P p c
  let claim ← form P.root q
  let line := (claim,some (.inl (ticket,checked.map Prod.fst) : P.Label))
  return (claim,checked.flatMap Prod.snd ++ [line])

def below (width : Nat) (p : Pattern) : Decode Pattern := do
  let mut t := p
  let mut k := width
  for _ in [:width] do
    if k == 0 then break
    match t with
    | .lambda _ body =>
      t := body
      k := k - 1
    | .multiLambda count _ body =>
      unless count == k do throw "wrong grouping at a binding position"
      t := body
      k := 0
    | _ => throw "expected a binding field"
  return t

def ordered {n : Nat} (Γ : Context n) (actual : List (String × Term n))
    (ps : List (ParametricDecode.Hypothesis TypeExpr)) (rows : List Atom) : Decode (List Atom) := do
  unless ps.length = rows.length do throw "changed number of premise records"
  let pieces ← (ps.zip rows).mapM fun (p,r) =>
    match p with
    | .call _ | .absent .. => pure [r]
    | _ => MovementReceipt.port P.root Γ actual p r
  return pieces.flatten

/-- A table row keeps its original arguments under additional binders.
It cannot depend on the names introduced by the consumer. -/
def factUnder (supplied target : Query P.root) : Bool :=
  match supplied with
  | ⟨n,_,[],.judgment c⟩ =>
    if h : n ≤ target.depth then
      let shift : Assignment n target.depth := fun i =>
        .var ⟨i.val + (target.depth - n), by omega⟩
      decide (target = ⟨target.depth,target.context,[],.judgment (c.atSub shift)⟩)
    else false
  | _ => false

/-- Keep the exact table and row in the proof label. The line checker
compares every submitted equation with the corresponding source field,
the declared sort, and the argument of this call. -/
def presented (recur : Atom → Decode (Piece P)) (q : Query P.root)
    (fact : Atom) (proofs : List Atom) : Decode (Piece P) := do
  let .expression [.symbol "fact",.grounded (.string name),.expression (.symbol "sorts" :: sorts),row] := fact
    | throw "invalid presented tuple"
  let ts ← sorts.mapM (MovementReceipt.typeOf P.root 0 [])
  let xs ← tuple P.root ts row
  let some (provider,pos) := P.services.zipIdx.findSome? fun (s,j) => do
    let .table signature entries := s.types | none
    guard (s.name = name ∧ ts = signature)
    return (j,← entries.idxOf? xs)
    | throw "tuple absent from this provider"
  let legs ← proofs.mapM recur
  let claim ← form P.root q
  let label : P.Label := .inr (.inr (.inl (.inr (provider,pos,legs.map Prod.fst))))
  unless P.read claim label = some (legs.map Prod.fst) do throw "invalid argument conversion"
  return (claim,legs.flatMap Prod.snd ++ [(claim,some label)])

/-- The record names the freshness test. Its operands come from the
instantiated clause, and the structural rule checks the actual support. -/
def input (recur : Atom → Decode (Piece P)) (q : Query P.root) (row : Atom) :
    Decode (Piece P) := do
  if let .absent .. := q.goal then
    unless row == .expression [.symbol "fresh-proof"] do throw "expected a freshness check"
    let some t := Motion.suggest P.root (Motion.allowance P.root.entry) (.structural q)
      | throw "freshness test failed"
    return ← invoke P q (.inl (.inl t)) []
  if let .expression (.symbol "presented-fact" :: fact :: proofs) := row then
    return ← presented P recur q fact proofs
  let selection := match row with
    | .expression [.symbol "member-proof",index] => some (none,index)
    | .expression [.symbol "member-at",carrier,index] => some (some carrier,index)
    | _ => none
  if let some (carrier,index) := selection then
    let pos ← natural index
    let target := normalizedCall P q
    if let some shown := carrier then
      let .judgment c := target.goal | throw "a member needs a relation"
      let [first,_] := forward c.values | throw "missing collection argument"
      unless (← MovementReceipt.scopedValue P.root target.context shown) = first do
        throw "the membership address refers to another collection"
    let claim ← form P.root target
    let [service] := (List.range P.services.length).filter fun j =>
      P.services[j]?.any fun s => s.picks P.root target pos
      | throw "no unique membership provider at this position"
    let label : P.Label := .inr (.inr (.inl (.inr (service,pos,[]))))
    unless P.read claim label = some [] do throw "unlicensed membership"
    return ← displayAs P q (claim,[(claim,some label)])
  let prior ← recur row
  if let .expression [.symbol "fact",_,_,_] := row then
    if prior.1.val.depth < q.depth then
      unless factUnder P prior.1.val q do throw "the table row changed under a binder"
      let here ← form P.root q
      return (here,[(here,none)])
  return prior

def applyChoice (recur : Atom → Decode (Piece P)) (q : Query P.root) (rows : List Atom)
    (ticket : Motion.Ticket P.root) (assignment : List (String × Term q.depth))
    (premises : List (ParametricDecode.Hypothesis TypeExpr)) : Decode (Piece P) := do
    let ps ← ordered P q.context assignment premises rows
    let actual := (Motion.activate P.root ticket.citation).result
    let use : AuthoredMotion.Native.Ticket P.root := .inl (.inl ticket)
    let some (_,obligations) := AuthoredMotion.Native.children P.root actual use
      | throw "invalid rule instance"
    unless obligations.length = ps.length do throw "changed premise count"
    let answers ← (obligations.zip ps).mapM fun (child,row) => input P recur child row
    displayAs P q (← invoke P actual use answers)

/-- Two elaborations can propose different arguments for the same
source occurrence. Each choice must discharge the very same receipt.
The label alone cannot resolve an ambiguity among distinct sites. -/
def siteOf (ticket : Motion.Ticket P.root) : Option MovementTelescopes.Origin :=
  match ticket.citation with
  | .site i .. => some { (P.root.original i).origin with reading := 0 }
  | _ => none

/-- Recover a congruence which the native proof represents by a
member address. The emitted line still has to be an instance of the
actual declared rule with this exact subproof and this remainder. -/
def memberLift (q : Query P.root) (j : Nat) (sub : Piece P) : Decode (Piece P) := do
  let .step u v := q.goal | throw "expected a directed collection step"
  let some (_,kind,a,src) := collectionFields P.root u.value | throw "missing collection source"
  let some (_,_,_,dst) := collectionFields P.root v.value | throw "missing collection target"
  let some x := src[j]? | throw "missing selected member"
  let tail := src.eraseIdx j
  let some (k,_) := collectionArgument P.root j {q with goal := .equation u.type u.value v.value}
    | throw "different collection remainder"
  let some y := dst[k]? | throw "missing new member"
  let rem := ConstructorNames.collLit kind a tail
  let T := P.root
  let strip : Pattern → Pattern
    | .apply _ [p@(.collection ..)] => p
    | p => p
  for (i,s) in (List.finRange T.source.sites.length).zip T.source.sites do
    let .movement m := s.statement | continue
    let [.proving (.holds .step) [] _ (.fvar p) (.fvar r)] := m.premises | continue
    let .collection l ls (some left) := strip m.left | continue
    let .collection t rs (some right) := strip m.right | continue
    unless kind == l && l == t && left == right do continue
    let some actual := (show Option (List (String × Term q.depth)) from do
      if kind == Mettapedia.OSLF.MeTTaIL.Syntax.CollType.vec then
        guard (ls.length == j+1 && rs.length == j+1)
        guard (ls[j]? == some (Pattern.fvar p) && rs[j]? == some (Pattern.fvar r))
        let fixed ← ((ls.take j).zipIdx).mapM fun (f,k) => do
          let Pattern.fvar name := f | none
          guard (rs[k]? == some f)
          return (name,← src[k]?)
        return [(p,x),(r,y),(left,ConstructorNames.collLit kind a (src.drop (j+1)))] ++ fixed
      guard (ls == [Pattern.fvar p] && rs == [Pattern.fvar r])
      return [(p,x),(r,y),(left,rem)]) | continue
    let some args := m.context.mapM (fun (n,_) => actual.lookup n) | continue
    let some tk := ReceiptAssignment.ticket T i q.context q.assumptions args | continue
    let actualGoal := (Motion.activate T tk.citation).result
    if let .ok piece := invoke P actualGoal (.inl (.inl tk)) [sub] then
      if let .ok shown := displayAs P q piece then return shown
  throw "no declared rule for the selected collection member"

def members : Pattern → Option (List Pattern)
  | .collection _ xs none | .apply _ [.collection _ xs none] => some xs
  | _ => none

def directedMember (j : Nat) (q : Query P.root) :
    Option (Nat × Query P.root) := do
  let .step x y := q.goal | none
  guard (x.type = y.type)
  let (k,c) ← collectionArgument P.root j {q with goal := .equation x.type x.value y.value}
  let .equation a l r := c.goal | none
  return (k,{c with goal := .step ⟨a,l⟩ ⟨a,r⟩})

/-- Re-expose a group after a single equation has expanded one bag
member. Remove the unaffected siblings once each. The ordinary
congruence check validates the rebuilt context, and displayAs requires
the declared flattening law before the outer answer can be used. -/
def regroup (q : Query P.root) (j : Nat) (x y : Pattern) :
    Option (Query P.root × Query P.root × Pattern × Pattern) := do
  let .equation a u v := q.goal | none
  let (some owner,.hashBag,t,xs) ← collectionFields P.root u | none
  let (some target,.hashBag,b,ys) ← collectionFields P.root v | none
  guard (target = owner ∧ b = t ∧ xs.length < ys.length)
  let .apply head [.collection .hashBag ls none] := x | none
  let .apply other [.collection .hashBag rs none] := y | none
  guard (head == other && owner == head && xs.length == ls.length && ys.length == rs.length)
  let mut new := ys.zip rs
  for old in xs.eraseIdx j do
    let pos ← new.findIdx? fun pair => decide (pair.1 = old)
    new := new.eraseIdx pos
  let inner ← readHead P.root.entry owner [ConstructorNames.collLit .hashBag t (new.map Prod.fst)]
  let outer ← readHead P.root.entry owner [ConstructorNames.collLit .hashBag t (xs.set j inner)]
  let s := {q with goal := .equation a u outer}
  let some (_,child) := equationContext P.root j s | none
  return (s,child,← ls[j]?,.apply owner [.collection .hashBag (new.map Prod.snd) none])

/-- An occurrence number counts declarations of the same label and
direction before any candidate is matched. An ill-typed earlier
candidate must not silently renumber the remaining ones. -/
def occurrence (label : String) (law : Bool) (atIndex : Nat) :
    Option MovementTelescopes.Origin := do
  let origins := P.root.source.sites.filterMap fun site => do
    let .movement m := site.statement | none
    guard (m.label == label && m.producesEquation == law)
    return {site.origin with reading := 0}
  origins.eraseDups[atIndex]?

def atHole (recur : Atom → Decode (Piece P)) (label : String)
    (wanted : Option Nat) (rows : List Atom) :
    Nat → Query P.root → Pattern → Pattern → List Atom → Decode (Piece P)
  | 0,_,_,_,_ => throw "incomplete context address"
  | _+1,q,x,y,[] => do
    let law := match q.goal with | .equation .. => true | _ => false
    let proposals :=
      match MovementReceipt.candidates P.root q.context q law label x y rows with
      | [one] => [one]
      | _ =>
        let parents := rows.filterMap fun row => (recur row).toOption.map (fun v : Piece P => v.1.val)
        MovementReceipt.openedCandidates P.root q.context q law label x y rows q.goal q.assumptions parents
    let mut success := none
    let mut failure := s!"no checked instance of {label} at the hole"
    for (ticket,args,premises) in proposals do
      if let some k := wanted then
        let some expected := occurrence P label law k | throw "no such declaration occurrence"
        unless siteOf P ticket == some expected do continue
      match applyChoice P recur q (rows.take premises.length) ticket args premises with
      | .error msg => failure := msg
      | .ok piece =>
        let some origin := siteOf P ticket | throw "missing declaration position"
        if let some (other,_) := success then
          unless origin == other do throw s!"ambiguous declaration {label} at the hole"
        else success := some (origin,piece)
    let some (_,piece) := success | throw failure
    return piece
  | fuel+1,q,x,y,part :: js => do
    if let .expression _ := part then
      unless js.isEmpty || (match part with
        | .expression [.symbol "keep",_] => true
        | _ => false) do throw "a cut must end its address"
      let alternatives ← CollectionAddress.frames P.root q x y part
      let mut failed := "no legal collection grouping"
      for (outer,s,t,index) in alternatives do
        let path := Atom.grounded (.int index) :: js
        match atHole recur label wanted rows fuel outer s t path with
        | .error msg => failed := msg
        | .ok piece =>
          if let .ok shown := displayAs P q piece then return shown
      throw failed
    let j ← natural part
    if let some (middle,inner,l,r) := regroup P q j x y then
      let sub ← atHole recur label wanted rows fuel inner l r js
      let claim ← form P.root middle
      let code : P.Label := .inr (.inr (.inr (.inr j,sub.1)))
      unless P.read claim code = some [sub.1] do throw "unlicensed group replacement"
      return ← displayAs P q (claim,sub.2 ++ [(claim,some code)])
    if let some (k,z) := directedMember P j q then
      if let some xs := members x then
        if let some ys := members y then
          let some l := xs[j]? | throw "missing source member"
          let some r := ys[k]? | throw "missing target member"
          let sub ← atHole recur label wanted rows fuel z l r js
          return ← memberLift P q j sub
    let (xs,ys,rightSlot) ← match x,y with
      | .lambda _ b,.lambda _ c => pure ([b],[c],j)
      | .collection _ a _, .collection _ b _
      | .apply _ [.collection _ a _], .apply _ [.collection _ b _] =>
        if let some (k,_) := collectionArgument P.root j q then pure (a,b,k)
        else if let .apply head xs := x then
          let .apply other ys := y | throw "missing target constructor"
          unless head == other do throw "a surrounding constructor changed"
          pure (xs,ys,j)
        else throw "bad collection address"
      | .apply head xs,.apply other ys => do
        unless head == other do throw "a surrounding operator changed"
        pure (xs,ys,j)
      | _,_ => throw "the address crosses a non-operator"
    let some l := xs[j]? | throw "missing source field"
    let some r := ys[rightSlot]? | throw "missing target field"
    if let some (width,inner) := equationContext P.root j q then
      unless js.take width = List.replicate width (Atom.grounded (.int 0)) do throw "invalid equation binder address"
      let sub ← atHole recur label wanted rows fuel inner (← below width l) (← below width r) (js.drop width)
      let claim ← form P.root q
      let code : P.Label := .inr (.inr (.inr (.inr j,sub.1)))
      unless P.read claim code = some [sub.1] do throw "unlicensed congruence"
      return (claim,sub.2 ++ [(claim,some code)])
    let choices := P.source.sites.zipIdx.filterMap fun (s,i) => do
      let p ← position s
      guard (p.address P.root.entry s = some j)
      return (i,p.width,← P.child (.inl i) q)
    let (i,width,inner) :: _ := choices | throw s!"the declaration does not license {label} at field {j}"
    unless js.take width = List.replicate width (Atom.grounded (.int 0)) do throw "invalid binder address"
    let sub ← atHole recur label wanted rows fuel inner (← below width l) (← below width r) (js.drop width)
    attach P q (.inl i) sub

variable {n : Nat}

/-- A list of already checked equation uses gives a conversion at
one sort. A reversed law still needs a proof of the declared direction. -/
def convert (Γ : Context n) (hs : List (Call P.root.judgments n)) (x y : Motion.Endpoint n) (laws : List (Piece P))
    (reverse := false) : Decode (Piece P) := do
  unless x.type = y.type do throw "an equation changes sort"
  let T := P.root
  let some ticket := Motion.suggest T (Motion.allowance T.entry)
    (.conversion Γ hs x.type x.value y.value (laws.map fun leg => (leg.1.val,reverse)))
    | throw "disconnected conversion"
  invoke P ⟨n,Γ,hs,.equation x.type x.value y.value⟩ (.inl (.inl ticket)) laws

def directedEvent (recur : Atom → Decode (Piece P)) (Γ : Context n) (hs : List (Call P.root.judgments n)) (names : List (Option String))
    (sorts x evidence : Atom) : Decode (Piece P) := do
  let .expression (.symbol kind :: key :: .expression (.symbol "at" :: path) ::
      result :: rest) := evidence | throw "expected an addressed rule"
  let (label,position) ← match key with
    | .grounded (.string name) => pure (name,none)
    | .expression [.symbol "occurrence",i,.grounded (.string name)] =>
      pure (name,some (← natural i))
    | _ => throw "malformed rule occurrence"
  let rows ← match rest with
    | [] => pure []
    | [.expression (.symbol "premises" :: rows)] => pure rows
    | _ => throw "malformed premise evidence"
  let (a,b) ← MovementReceipt.endsAt P.root n names sorts x result
  let (s,l) ← MovementReceipt.endpoint P.root Γ names a x
  let (t,r) ← MovementReceipt.endpoint P.root Γ names b result
  let address := path
  let apply := atHole P recur label position rows (2 * address.length+1)
  match kind with
  | "rewrite" => apply ⟨n,Γ,hs,.step l r⟩ s t address
  | "forward" | "reverse" =>
    unless a = b do throw "an equation changes sort"
    if kind == "forward" then
      apply ⟨n,Γ,hs,.equation a l.value r.value⟩ s t address
    else
      let law ← apply ⟨n,Γ,hs,.equation a r.value l.value⟩ t s address
      convert P Γ hs l r [law] true
  | _ => throw "unknown event direction"

/-- A backwards search can meet a forward search in the middle.
A symmetry node carries the new endpoint and the whole opposite use.
The conversion checker verifies that its other end is the current point. -/
def event (recur : Atom → Decode (Piece P)) (Γ : Context n) (hs : List (Call P.root.judgments n)) (names : List (Option String))
    (sorts x : Atom) : Atom → Decode (Piece P)
  | .expression [.symbol "symmetry",result,body] => do
    let (a,b) ← MovementReceipt.endsAt P.root n names sorts x result
    let (_,u) ← MovementReceipt.endpoint P.root Γ names a x
    let (_,v) ← MovementReceipt.endpoint P.root Γ names b result
    let leg ← event recur Γ hs names sorts result body
    convert P Γ hs u v [leg] true
  | e => directedEvent P recur Γ hs names sorts x e

/-- Surround the same firing by equation uses. A direct citation keeps
its ordered premises. A context keeps its licensed hole and child.
Both cases check the assembled line with the program reader. -/
def atFiring (Γ : Context n) (hs : List (Call P.root.judgments n)) (x y : Motion.Endpoint n) (before : List (Piece P))
    (step : Piece P) (after : List (Piece P)) : Decode (Piece P) := do
  if before.isEmpty && after.isEmpty then return step
  let some (center,some label) := step.2.getLast? | throw "missing central firing"
  unless center = step.1 do throw "wrong central firing"
  let q ← form P.root ⟨n,Γ,hs,.step x y⟩
  let left := before.map Prod.fst
  let right := after.map Prod.fst
  let cited := fun xs : List P.Claim => xs.map fun z => (z.val,false)
  let wrap := fun (l : List P.Claim) (c : P.Claim) (r : List P.Claim) (ticket : Motion.Ticket P.root)
      (ps : List P.Claim) =>
    let use : PathConversion.Use (Query P.root) := ⟨cited l,c.val,cited r⟩
    (Sum.inl (.inl (.inr (use,ticket)),l ++ r ++ ps) : P.Label)
  let moved ← match label with
    | .inl (.inl (.inl t),ps) => pure (wrap left center right t ps)
    | .inl (.inl (.inr (old,t)),ps) => do
      let core ← form P.root old.center
      let rest := ps.drop old.left.length
      pure (wrap (left ++ ps.take old.left.length) core
        (rest.take old.right.length ++ right) t (rest.drop old.right.length))
    | .inr (.inl (k,c,l,inner,r)) => pure (.inr (.inl (k,c,left ++ l,inner,r ++ right)))
    | _ => throw "a path cannot serve as one firing"
  unless (P.read q moved).isSome do throw "equations do not meet the firing"
  return (q,before.flatMap Prod.snd ++ step.2.dropLast ++ after.flatMap Prod.snd ++ [(q,some moved)])

/-- A computation may have changed the representation of one end
of an equation. Keep the same equation proof and justify its adjusted
endpoint by the ordinary computation check. -/
def moveEquationEnd (Γ : Context n) (hs : List (Call P.root.judgments n)) (before : Bool)
    (inner : Motion.Endpoint n) (piece : Piece P) : Decode (Piece P) := do
  let law := piece.1.val
  if e : law.depth = n then
    let .equation a l r := (e ▸ law.goal : Motion.Goal P.root.judgments n)
      | throw "an adjacent proof is not an equation"
    unless a = inner.type do throw "the equation at the firing has another sort"
    let goal := if before then Motion.Goal.equation a l inner.value
      else Motion.Goal.equation a inner.value r
    displayAs P ⟨n,Γ,hs,goal⟩ piece
  else throw "the equation at the firing has another scope"

/-- A displayed step has a checked source claim. Move the adjacent
equation endpoints through its display, then surround that very firing.
A conversion or a general path can never supply the middle action. -/
def modulo (Γ : Context n) (hs : List (Call P.root.judgments n)) (x y : Motion.Endpoint n)
    (before : List (Piece P)) (step : Piece P) (after : List (Piece P)) : Decode (Piece P) := do
  let .step .. := step.1.val.goal | throw "a proper step requires one firing"
  if before.isEmpty && after.isEmpty then return step
  let mut lhs := x
  let mut rhs := y
  let mut left := before
  let mut right := after
  let mut central := step
  for _ in [:step.2.length] do
    let some (shown,some label) := central.2.getLast? | break
    let .inr (.inr (.inr (.inl _,original))) := label | break
    unless shown = central.1 ∧ P.read shown label = some [original] do
      throw "the display does not cite its original firing"
    let cite := fun xs : List (Piece P) => xs.map fun z => (z.1.val,false)
    let target : Query P.root := ⟨n,Γ,hs,.step lhs rhs⟩
    unless PathConversion.aligned Motion.observe target ⟨cite left,shown.val,cite right⟩ do
      throw "the equations do not meet the displayed firing"
    if e : original.val.depth = n then
      let .step a b := (e ▸ original.val.goal : Motion.Goal P.root.judgments n)
        | throw "the display does not represent a firing"
      if let some law := left.getLast? then
        left := left.dropLast ++ [← moveEquationEnd P Γ hs true a law]
      else lhs := a
      if let law :: more := right then
        right := (← moveEquationEnd P Γ hs false b law) :: more
      else rhs := b
      central := (original,central.2.dropLast)
    else throw "the firing changed its scope"
  let combined ← atFiring P Γ hs lhs rhs left central right
  displayAs P ⟨n,Γ,hs,.step x y⟩ combined

/-- A computed answer can give a flat list of oriented laws surrounding a
single rewrite. The middle rewrite is the only event allowed to change
the type. An empty list can witness reflexivity, never a step. -/
def chain (recur : Atom → Decode (Piece P)) (Γ : Context n) (hs : List (Call P.root.judgments n)) (names : List (Option String))
    (sorts x y : Atom) (op : String) (events : List Atom) : Decode (Piece P) := do
  let T := P.root
  let (a,b) ← MovementReceipt.endsAt T n names sorts x y
  let (_,u) ← MovementReceipt.endpoint T Γ names a x
  let (_,v) ← MovementReceipt.endpoint T Γ names b y
  let (domain,codomain) := match sorts with
    | .expression [.symbol "sorts",l,r] => (l,r)
    | t => (t,t)
  let mut previous := x
  let mut laws : List (Piece P) := []
  let mut center := none
  for e in events do
    let (firing,next) ← match e with
      | .expression [.symbol "symmetry",t,_] => pure (false,t)
      | .expression (.symbol kind :: _ :: _ :: t :: _) => pure (kind == "rewrite",t)
      | _ => throw "bad conversion event"
    let atType := if firing then sorts else if center.isNone then domain else codomain
    let leg ← event P recur Γ hs names atType previous e
    if firing then
      unless center.isNone && op == "~>" do throw "unexpected firing in a conversion"
      center := some (laws.reverse,leg)
      laws := []
    else laws := leg :: laws
    previous := next
  let (_,last) ← MovementReceipt.endpoint T Γ names b previous
  if let some (before,step) := center then
    let issued ← modulo P Γ hs u last before step laws.reverse
    return ← displayAs P ⟨n,Γ,hs,.step u v⟩ issued
  unless op == "=" && a == b do throw "a proper step requires a firing"
  let issued ← match laws with
    | [leg] => pure leg
    | _ => convert P Γ hs u last laws.reverse
  displayAs P ⟨n,Γ,hs,.equation a u.value v.value⟩ issued

def withAssumptions (recur : Atom → Decode (Piece P)) (Γ : Context n) (hs : List (Call P.root.judgments n))
    (names : List (Option String)) : Atom → Decode (Piece P)
  | .expression [.symbol "prove",sorts,x,.symbol "~>*",y,.expression (.symbol "witness" :: steps)] => do
    let (a,b) ← MovementReceipt.endsAt P.root n names sorts x y
    let (_,l) ← MovementReceipt.endpoint P.root Γ names a x
    let (_,r) ← MovementReceipt.endpoint P.root Γ names b y
    let legs ← steps.mapM fun part => do
      let .expression [.symbol "prove",ss,u,.symbol op,v,.expression (.symbol "witness" :: events)] := part
        | throw "expected a path component"
      let (s,t) ← MovementReceipt.endsAt P.root n names ss u v
      let (_,start) ← MovementReceipt.endpoint P.root Γ names s u
      let (_,stop) ← MovementReceipt.endpoint P.root Γ names t v
      return (start,stop,← chain P recur Γ hs names ss u v op events)
    if !legs.isEmpty && legs.all (fun (_,_,p) => match Motion.observe p.1.val with
        | .equation .. => true | _ => false) then
      let law ← convert P Γ hs l r (legs.map fun e => e.2.2)
      let claim ← form P.root ⟨n,Γ,hs,.path l r⟩
      let label : P.Label := .inr (.inr (.inl (.inl law.1)))
      unless P.read claim label = some [law.1] do throw "the conversion has different endpoints"
      return (claim,law.2 ++ [(claim,some label)])
    let path ← MovementReceipt.assemble P.root l r (fun b : Piece P => b.1.val) (modulo P Γ hs) legs
    invoke P ⟨n,Γ,hs,.path l r⟩ (.inr (path.map fun b => b.1.val)) path
  | .expression [.symbol "prove",sorts,x,.symbol op,y,.expression (.symbol "witness" :: events)] =>
    chain P recur Γ hs names sorts x y op events
  | .expression [.symbol "step",sorts,x,y,.expression (.symbol "witness" :: events)] =>
    chain P recur Γ hs names sorts x y "~>" events
  | _ => throw "expected a step, conversion or path"

def atScope (recur : Atom → Decode (Piece P)) (Γ : Context n)
    (names : List (Option String)) : Atom → Decode (Piece P) :=
  withAssumptions P recur Γ [] names

def descend : Nat → Atom → Decode (Piece P)
  | 0,_ => throw "incomplete subproof"
  | fuel+1,.expression [.symbol "scope",.expression (.symbol "sorts" :: sorts),body] => do
    let ⟨_,Γ,names,p⟩ ← MovementReceipt.enter P.root sorts .nil [] body
    atScope P (descend fuel) Γ names p
  | fuel+1,p => atScope P (descend fuel) .nil [] p

def movement (p : Atom) := descend P (MovementReceipt.height p) p

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

/-- A proof for a top-level movement may arrive as a single computed
node of the joint machine. Its sequent and slot are still checked. -/
def direct (request : Atom) (trace : List Atom) : Decode (Query P.root × Piece P) := do
  let .expression [.symbol "prove",sorts,x,op,y] := request | throw "bad movement request"
  let [evidence,.expression [.symbol "proof",.symbol "proved",.expression [.symbol "work",work]]] :=
      trace | throw "expected a proved movement"
  let _ ← natural work
  let q ← MovementReceipt.requested P.root sorts x op y
  let result ← match evidence with
    | .expression [.symbol "derivation",.expression [.symbol "computed",sequent,index,proof]] =>
      MovementReceipt.computed P.root (movement P) sequent index proof
    | .expression (.symbol "witness" :: _) =>
      movement P (.expression [.symbol "prove",sorts,x,op,y,evidence])
    | _ => throw "malformed movement evidence"
  return (q,result)

def ordinary (request : Atom) (trace : List Atom) : Decode (Query P.root × Piece P) := do
  -- Both certificate encodings end at the same line checker. An
  -- ordinary root packet retains its original action order.
  if (positions P.source).isEmpty && P.services.isEmpty then
    let r ← MovementReceipt.result P.root request trace
    let lines ← MovementReceipt.emitted P.root r
    let goal ← form P.root r.1
    return (r.1,goal,lines.map P.embed)
  match request with
  | .expression (.symbol "prove" :: _) => direct P request trace
  | .expression (.symbol "derive" :: .symbol label :: inputs) =>
    let .expression [.symbol "answer",.symbol _,outputs,_] :: _ := trace
      | throw "no positive answer"
    let outs ← MovementReceipt.arguments outputs
    let (q,_) ← MovementReceipt.assertion P.root label inputs outs
    let proof ← MovementReceipt.answered P.root (fun c t => invoke P c (.inl (.inl t)))
      (movement P) label trace outs
    return (q,proof)
  | _ => throw "expected a movement or a judgment"

/-- The printed derivation uses local positions while the evidence
identifiers refer to the full search. Follow the cited parents in
reverse order, then number that subgraph in its original order.
Repeated uses of a premise retain their order and multiplicity. -/
def slice (root : Nat) (table : List Atom) : Decode (List Atom) := do
  unless 0 < root ∧ root ≤ table.length do throw "no such evidence row"
  let mut needed := [root]
  let mut kept := []
  for (row,i) in table.zipIdx.reverse do
    let .expression (.symbol "evidence" :: key :: rawLabel ::
        .expression (.symbol "parents" :: refs) :: more) := row | throw "malformed evidence row"
    let some label := MovementReceipt.freeText rawLabel | throw "malformed evidence label"
    let k ← natural key
    let parents ← refs.mapM natural
    unless k == i+1 && parents.all (fun p => 0 < p && p < k) do throw "invalid evidence order"
    if needed.contains k then
      needed := parents ++ needed
      kept := (k,label,parents,more) :: kept
  let ids := kept.map Prod.fst
  let num := fun i => Atom.grounded (.int (Int.ofNat (i+1)))
  return kept.zipIdx.map fun ((_,label,parents,more),i) =>
    .expression (.symbol "evidence" :: num i :: .symbol label ::
      .expression (.symbol "parents" :: parents.map (fun p => num (ids.idxOf p))) :: more)

/-- Closed modes use separate argument and result vectors. A scheme
uses a single vector with the sort arguments first. Its declaration,
rather than the certificate, determines the input boundary. -/
def named (label : String) (sequent site proof : Atom) : Decode (Piece P) := do
  let T := P.root
  let .expression (.symbol "sequent" :: pred :: fields) := sequent | throw "missing sequent"
  let i ← MovementReceipt.mode T (← natural pred)
  if i == T.judgments.length && label == "prove" then
    return ← MovementReceipt.computed T (movement P) sequent site proof
  let some d := T.judgments[i]? | throw "unknown computed judgment"
  unless d.header.name == label && d.header.observation != .ordinary &&
      (← natural site) == MovementReceipt.producer T i do throw "wrong computation site"
  let (inputs,outputs) ← MovementReceipt.fieldsAt T i fields
  let (q,_) ← MovementReceipt.assertion T label inputs outputs
  connect P q (← movement P proof)

structure Reply where
  row : Nat
  outputs : List Atom
  nodes : List Atom

def replies (name : String) : List Atom → Decode (List Reply × List Atom)
  | .expression [.symbol "answer",.symbol label,outputs,.expression [.symbol "evidence",id]] ::
    .expression (.symbol "derivation" :: nodes) :: rest => do
    unless label == name do throw "a different judgment answered"
    let (others,rows) ← replies name rest
    return (⟨← natural id,← MovementReceipt.arguments outputs,nodes⟩ :: others,rows)
  | tail => return ([],tail)

/-- Validate each reported answer against its own reachable subgraph.
Unselected rows may describe alternatives that the query filtered out. -/
def alternatives (name : String) (fields trace : List Atom) :
    Decode (List (Query P.root × Piece P)) := do
  let (inputs,selected) := match fields.getLast? with
    | some (.expression (.symbol "out" :: vs)) => (fields.dropLast,some vs)
    | _ => (fields,none)
  let (answers,table) ← replies name trace
  unless !answers.isEmpty && (answers.map Reply.row).Nodup do
    throw "missing or repeated computed answer"
  unless table.getLast? == some (.expression [.symbol "queried",.symbol name,.symbol "answered"]) do
    throw "wrong computed answer status"
  answers.mapM fun answer => do
    unless selected.all (· == answer.outputs) do throw "the output differs from the request"
    let (q,_) ← MovementReceipt.assertion P.root name inputs answer.outputs
    let rows ← slice answer.row table.dropLast
    let proof ← MovementReceipt.graph P.root (fun c t => invoke P c (.inl (.inl t)))
      (movement P) answer.nodes rows (some (named P))
    return (q,proof)

def questions (request : Atom) (trace : List Atom) :
    Decode (List (Query P.root × Piece P)) := do
  if let .expression (.symbol "derive" :: .symbol label :: fields) := request then
    if P.root.judgments.any fun d => d.header.observation != .ordinary ||
        (d.header.name == label && d.header.fields.any (·.name != "")) then
      return ← alternatives P label fields trace
  return [← ordinary P request trace]

def question (request : Atom) (trace : List Atom) : Decode (Query P.root × Piece P) := do
  let [pair] ← questions P request trace | throw "expected a single answer"
  return pair

/-- The bucket key need only split likely conclusions. Distinct scopes,
assumption lists or universe heads in one bucket still undergo the full
equality test of the original line interpreter. -/
def termKey {n : Nat} : Term n → UInt64
  | .var i => mixHash 1 (hash i.val)
  | .const c => mixHash 2 (hash c)
  | .head _ => 3
  | .app f x => mixHash (mixHash 4 (termKey f)) (termKey x)
  | .lam b => mixHash 5 (termKey b)
  | .pi a b => mixHash (mixHash 6 (termKey a)) (termKey b)
  | .sigma a b => mixHash (mixHash 7 (termKey a)) (termKey b)
  | .pair a b => mixHash (mixHash 8 (termKey a)) (termKey b)
  | .id a b c => mixHash (mixHash (termKey a) (termKey b)) (termKey c)
  | .fst p => mixHash 10 (termKey p)
  | .snd p => mixHash 11 (termKey p)
  | .refl p => mixHash 12 (termKey p)

def claimKey (c : P.Claim) : UInt64 :=
  let mix := fun (a b : Term c.val.depth) => mixHash (termKey (n := c.val.depth) a) (termKey b)
  mixHash (hash c.val.depth) <| match c.val.goal with
    | .judgment j => (forward j.values).foldl (fun h a => mixHash h (termKey a)) (hash j.index.val)
    | .step x y => mixHash 1 (mix x.value y.value)
    | .path x y => mixHash 2 (mix x.value y.value)
    | .absent x y => mixHash 3 (mix x.value y.value)
    | .apart _ x y => mixHash 4 (mix x y)
    | .equation _ x y => mixHash 5 (mix x y)

def indexed (hs : List P.Claim) (c : P.Claim) (ls : List (Line P)) : Bool :=
  letI : Hashable P.Claim := ⟨claimKey P⟩
  RuleExecution.Indexed.check P.system P.read hs c ls

theorem indexed_eq (hs : List P.Claim) (c : P.Claim) (ls : List (Line P)) :
    indexed P hs c ls = RuleExecution.accepts P.system P.read hs c ls := by
  let _ : Hashable P.Claim := ⟨claimKey P⟩
  exact RuleExecution.Indexed.check_eq P.system P.read hs c ls

#print axioms indexed_eq

structure Verified where
  claim : P.Claim
  lines : List (Line P)
  accepted : RuleExecution.accepts P.system P.read [] claim lines

def check (q : Query P.root) (p : Piece P) : Decode (Verified P) := do
  unless q = p.1.val do throw "the certificate answers another request"
  if ok : indexed P [] p.1 p.2 then
    return ⟨p.1,p.2,(indexed_eq P [] p.1 p.2) ▸ ok⟩
  else throw "local rules or context permissions do not support this claim"

def result (request : Atom) (trace : List Atom) : Decode (Verified P) := do
  let (q,p) ← question P request trace
  check P q p

def results (request : Atom) (trace : List Atom) : Decode (List (Verified P)) := do
  (← questions P request trace).mapM fun (q,p) => check P q p

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

def entry (v : Verified P) : Query P.root × Piece P := (v.claim.val,v.claim,v.lines)

theorem checked_entry {q : Query P.root} {p : Piece P} {v : Verified P}
    (ok : check P q p = .ok v) : (q,p) = entry P v := by
  unfold check at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact Prod.ext (by assumption) rfl

/-- Every checked alternative recovers its own sequent and sequence of
local rule applications in the reported order. No proof of another
alternative can supply missing premises. -/
theorem executions (request : Atom) (trace : List Atom) (vs : List (Verified P))
    (ok : results P request trace = .ok vs) :
    questions P request trace = .ok (vs.map (entry P)) ∧
      ∀ v ∈ vs, (∃ n, P.code.issue ([],v.claim) n = some v.lines) ∧
        RuleExecution.proves P.system X a prior [] v.claim ∧
        P.consequence (fun _ => False) v.claim.val := by
  constructor
  · unfold results at ok
    obtain ⟨pairs,seen,checked⟩ := SortReadback.bind_ok ok
    rw [seen]
    congr 1
    change pairs.mapM (fun (q,p) => check P q p) = .ok vs at checked
    clear ok seen
    induction pairs generalizing vs with
    | nil => cases checked; rfl
    | cons pair pairs ih =>
      obtain ⟨q,p⟩ := pair
      rw [List.mapM_cons] at checked
      obtain ⟨v,h,rest⟩ := SortReadback.bind_ok checked
      obtain ⟨tail,accepted,eq⟩ := SortReadback.bind_ok rest
      cases eq
      rw [List.map_cons,checked_entry P h,ih tail accepted]
  · intro v _
    have run := (P.executes X a prior [] v.claim).mp ⟨v.lines,v.accepted⟩
    exact ⟨(P.code.issued _ _).mpr v.accepted,run,
      (P.derives_iff _ _).mp ((RuleExecution.closed _ X a prior _).mp run)⟩

theorem executes (request : Atom) (trace : List Atom) (v : Verified P)
    (ok : result P request trace = .ok v) :
    question P request trace = .ok (v.claim.val,v.claim,v.lines) ∧
      RuleExecution.proves P.system X a prior [] v.claim := by
  unfold result at ok
  obtain ⟨⟨q,p⟩,seen,checked⟩ := SortReadback.bind_ok ok
  change check P q p = .ok v at checked
  refine ⟨?_,(P.executes X a prior [] v.claim).mp ⟨v.lines,v.accepted⟩⟩
  exact seen.trans (congrArg Except.ok (checked_entry P checked))

/-- The selected source, grammar certificate and the exact local lines
of an accepted native reply are all recoverable. That same reply has a
Transform execution and follows from the open semantics of the declared
rules and permissions. This argument makes no use of the native count. -/
theorem from_source (parser : ModuleGrammar.Reader) (input : ModuleGrammar.Files String)
    (pick : Option String) (p : ModuleGrammar.Reader.Parse) (env : Atom)
    {A : Installation} (loaded : install parser input pick p env = .ok A)
    (request : Atom) (trace : List Atom) (v : Verified A.program)
    (ok : result A.program request trace = .ok v) :
    (∃ docs, parser.fileTrees input p = some docs ∧ (selection pick env).Provides docs A.program) ∧
    question A.program request trace = .ok (v.claim.val,v.claim,v.lines) ∧
    (∃ n, A.program.code.issue ([],v.claim) n = some v.lines) ∧
    RuleExecution.proves A.program.system X a prior [] v.claim ∧
    A.program.consequence (fun _ => False) v.claim.val := by
  obtain ⟨_,replay,_⟩ := Installation.submitted ⟨parser,input,selection pick env⟩ p
    (fun T => propose T.entry (Motion.allowance T.entry) T.declarations) loaded
  obtain ⟨decoded,runs⟩ := executes _ X a prior _ _ _ ok
  exact ⟨replay,decoded,(A.program.code.issued ([],v.claim) v.lines).mpr v.accepted,runs,
    (A.program.derives_iff _ _).mp ((RuleExecution.closed _ X a prior _).mp runs)⟩

#print axioms from_source
#print axioms executes
#print axioms executions

end Mettapedia.Validation.GSLT.ContextualMovement
