module

public import Mettapedia.GSLT.Compilation.Correctness.Families.NumberedRoutes
public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveQuestions

/-!
# Maps, agreement and postcomposition from written family expressions

Type a leg again when its suffix starts at an omitted stage.
A single continuation has to work for the whole intermediate
presentation. Failure to find one at this rank excludes only this
offer. The two sides of an agreement may reach different stages
before their final continuations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Cospan

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Document
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (ActionOf positive)
open LbnfDecode (Decode)
open SortReadback (bind_ok)
open Mettapedia.GSLT.FamilyInterpretation.Positive (Route followedBy followed_claim agree_iff_claims)

variable {L : Vertex → Decode Submission} {r : ModuleGrammar.Reader}

namespace Leg

variable (r : ModuleGrammar.Reader) (k : Nat)

/-- Each step of a route starts from the actual output of its
predecessor. Even a reused suffix must be well typed there. -/
def travel (p : Place L) : List (Place L × Atom) → Decode (Σ q, Leg p q)
  | [] => .ok ⟨p,.identity p⟩
  | (next,label) :: rows => do
    let a ← Interpreted.atRank r k p.input next.input label
    let ⟨z,tail⟩ ← travel next rows
    return ⟨z,(Leg.move a).thenGo tail⟩

def toPoint (p q : Place L) (rows : List (Place L × Atom)) : Decode (Leg p q) := do
  let ⟨endAt,leg⟩ ← travel r k p rows
  if e : endAt = q then return e ▸ leg
  else throw "the continuation ends at a different stage"

def stepsOf (L : Vertex → Decode Submission) (route : Atom) :
    Decode (List (Place L × Atom)) := do
  (← fields "via" route).mapM fun hop => do
    let [toSite,label] ← fields "to" hop | throw "a hop needs a stage and an interpretation"
    return (← Place.read L (← vertex toSite),label)

end Leg

namespace Transfer

variable (d : Transfer r L)

/-- Read a proposed map into this diagram. Its last hop can stop
at any named vertex. The chosen cone gives the remaining route. -/
def fromSite (k : Nat) (p : Place L) (route : Atom) : Decode (Leg p d.tip) := do
  let ⟨q,leg⟩ ← Leg.travel r k p (← Leg.stepsOf L route)
  if h : q ∈ d.target.sites then return leg.thenGo (d.onward.leg q h)
  else throw "a leg must end in the receiving support"

def extend (k : Nat) (b : Part r L) (legs : Atom) : Decode (b.Cone d.tip) := do
  let rows ← fields "legs" legs
  b.checked (← assign (S := fun p => Leg p d.tip) (d.fromSite k) b.sites rows)

def withLegs (k : Nat) (b : Part r L) (legs : Atom) : Decode (Transfer r L) := do
  return ⟨b,d.target,d.tip,← d.extend k b legs,d.onward⟩

/-- Compare both interpreted families on every declaration, including
ones absent from all of the submitted questions. -/
def compare (k : Nat) (b : Part r L) (left right : Atom) : Decode (Transfer r L) := do
  let a ← d.extend k b left
  let z ← d.extend k b right
  unless a.agree z do throw "the representatives have different actions at the common stage"
  return ⟨b,d.target,d.tip,a,d.onward⟩

theorem compared {k : Nat} {b : Part r L} {left right : Atom} {v : Transfer r L}
    (ok : d.compare k b left right = .ok v) :
    ∃ a z, d.extend k b left = .ok a ∧ d.extend k b right = .ok z ∧
      v = ⟨b,d.target,d.tip,a,d.onward⟩ ∧ ∀ raw, a.batch raw = z.batch raw := by
  obtain ⟨a,one,ok⟩ := bind_ok ok
  obtain ⟨z,two,ok⟩ := bind_ok ok
  split at ok
  · rename_i same
    exact ⟨a,z,one,two,(Except.ok.inj ok).symm,a.batch_agree same⟩
  · contradiction

/-- Suffixes are candidates for an omitted intermediate stage, never
a reason to drop its obligations. Keep the empty continuation. -/
def suffixes : List (List (Place L × Atom)) :=
  [] :: d.domain.sites.attach.flatMap fun p => (d.images.leg _ p.property).steps.tails

def continuations (k : Nat) (p : Place L) : List (Leg p d.tip) :=
  if here : p ∈ d.domain.sites then [d.images.leg _ here]
  else d.suffixes.filterMap fun xs => (Leg.toPoint r k p d.tip xs).toOption

def join (next : Transfer r L) (k : Nat) : Decode (Transfer r L) :=
  match (next.continuations k d.tip).findSome? (fun h => (d.compose next h).toOption) with
  | some result => .ok result
  | none => .error "no common continuation at this rank"

theorem joined {next v : Transfer r L} {k : Nat} (ok : d.join next k = .ok v) :
    ∃ h ∈ next.continuations k d.tip,
      d.segments next ∧ d.checks next h ∧
        v = ⟨d.domain,next.target,next.tip,d.images.follow h,next.onward⟩ := by
  unfold join at ok
  split at ok <;> try contradiction
  rename_i pick
  cases Except.ok.inj ok
  obtain ⟨h,listed,found⟩ := List.exists_of_findSome?_eq_some pick
  exact ⟨h,listed,d.composed next (to_option.mp found)⟩

#print axioms compared
#print axioms joined

end Transfer


/-! ### Reading finite maps -/

variable (r : ModuleGrammar.Reader) (lookup : String → Option Doc) (k : Nat)

/-- The reader for maps works on the typed family syntax. No language
is supplied by the caller, including at a newly visited intermediate site. -/
abbrev Selected := Transfer r (language r lookup)

def parseConeView : String → List Field → Decode (Selected r lookup)
  | "diagram",[sites,es,goal] => do
    (← Shape.read k "diagram" [sites,es]).cone r lookup k (← goal.value)
  | "fragment",[sites,es,ns,goal] => do
    (← Shape.read k "fragment" [sites,es,ns]).cone r lookup k (← goal.value)
  | _,_ => throw "expected a receiving diagram with its cone"

def parseCone (raw : Field) : Decode (Selected r lookup) := do
  let (tag,args) ← raw.view k 0
  parseConeView r lookup k tag args

/-- Source data of a map on a support need no cone of their own.
Any equations they state are checked at the source. -/
def parsePart (raw : Field) : Decode (Part r (language r lookup)) := do
  let (tag,args) ← raw.view k 0
  let s ← Shape.read k tag args
  let _ ← s.readLaws r lookup k
  s.part r lookup k

/-- Only the last target is supplied by a refinement. Intermediate
diagrams must stand on their own before a later map is considered. -/
def target (candidate : Option Shape.Routes) (tag : String) (args : List Field) :
    Decode (Selected r lookup) := do
  match candidate with
  | none => parseConeView r lookup k tag args
  | some words => (← Shape.read k tag args).propose r lookup k words

def receiving (candidate : Option Shape.Routes) (input : Field) : Decode (Selected r lookup) := do
  let (tag,args) ← input.view k 0
  target r lookup k candidate tag args

def mapAt : Option Shape.Routes → Nat → Field → Decode (Selected r lookup)
  | _,0,_ => .error "a higher rank is needed to read the composite"
  | candidate,n+1,input => do
    match ← input.view k 0 with
    | ("along",[src,legs,dst]) =>
      let a ← parseCone r lookup k src
      (← receiving r lookup k candidate dst).withLegs k a.domain (← legs.value)
    | ("supported",[src,legs,dst]) =>
      let part ← parsePart r lookup k src
      (← receiving r lookup k candidate dst).withLegs k part (← legs.value)
    | ("agree-at",[src,left,right,dst]) =>
      let part ← parsePart r lookup k src
      (← receiving r lookup k candidate dst).compare k part (← left.value) (← right.value)
    | ("then-map",[x,y]) =>
      let first ← mapAt none n x
      let next ← mapAt candidate n y
      first.join next k
    | (tag,args) => target r lookup k candidate tag args

def parseMap (x : Atom) : Decode (Selected r lookup) := mapAt r lookup k none (k+1) (.data x)

/-- The selected map, the index and alternative at each origin, and
the routes and triangle edits at the receiver vary independently. -/
structure Choices where
  index : Nat := 0
  origins : List (Nat × Nat) := []
  routes : Shape.Routes := ([],[])

def choices (n : Nat) : Choices :=
  let (i,legs,words) :=
    (Encodable.decode n : Option (Nat × List (Nat × Nat) × Shape.Routes)).getD (0,[],[],[])
  Choices.mk i legs words

theorem choices_reach (c : Choices) : ∃ n, choices n = c := by
  refine ⟨Encodable.encode (c.index,c.origins,c.routes),?_⟩
  simp only [choices, Encodable.encodek, Option.getD_some]

def representative (supply : Field) (v : Vertex) (key : Nat × Nat) : Decode (Atom × Vertex) := do
  let rows ← supply.offered key.1
  let some path := (Receiver.alternatives v rows)[key.2]?
    | throw "no such offered representative at this stage"
  return (path,← routeEnd v path)

def representatives (src supply dst : Field) (p : Choices) : Decode (Selected r lookup) := do
  let a ← parsePart r lookup k src
  unless !a.sites.isEmpty && p.origins.length == a.sites.length do
    throw "expected a choice at each stage of a nonempty support"
  let legs ← (a.sites.zip p.origins).mapM fun (v,key) => representative supply v.address key
  let (tag,args) ← dst.view k 0
  let t ← Shape.read k tag args
  unless t.sites.Nodup do throw "the receiving support repeats a stage"
  let sites := if t.fragment then (t.sites ++ legs.map Prod.snd).eraseDups else t.sites
  let dest ← ({t with sites} : Shape).propose r lookup k p.routes
  dest.withLegs k a (.expression (.symbol "legs" :: legs.map Prod.fst))

/-- This projection is for positive questions. A local visit carries
no authority to assert a universal or negative observation. -/
def selection (question : Atom) (pick : Choices) : Nat → Field → Decode (Selected r lookup)
  | 0,_ => .error "a higher rank is needed to read the listing"
  | n+1,input => do
    match ← input.view k pick.index with
    | ("fixed",[x]) | ("offered",[_,x]) => mapAt r lookup k none (k+1) x
    | ("some-stage",[inner]) => selection question pick n inner
    | ("postcompose",[inner,x]) =>
      let first ← selection question pick n inner
      first.join (← mapAt r lookup k none (k+1) x) k
    | ("refinements",[shape]) =>
      mapAt r lookup k (some pick.routes) (k+1) shape
    | ("generated",[edges]) =>
      let s ← Shape.specification k (← ownStages question) edges (some [])
      s.propose r lookup k pick.routes
    | ("representatives",[src,supply,dst]) => representatives r lookup k src supply dst pick
    | _ => throw "expected a listing of maps"

end Mettapedia.GSLT.FamilyInterpretation.Cospan
