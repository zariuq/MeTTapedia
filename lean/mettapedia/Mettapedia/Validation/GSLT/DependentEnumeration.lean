module

public import Mettapedia.GSLT.Compilation.Correctness.DependentPresentation
public import Mettapedia.GSLT.Compilation.Correctness.DependentChannelSources
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredSearchExamples
public import Mettapedia.Validation.GSLT.DependentJudgments

/-!
# Distinct receipts for one dependent request

A pair of parallel arrows leads to a second stage. The first request
compares maps, the second cites a sequent of the first stage at the
second, and the third asks for a contraction. Two differently named
rules prove that contraction. A third has the same telescope but
answers a different question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DependentEnumeration

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory
open WalkingParallelPair
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Validation.GSLT.DependentJudgments (report)
open AuthoredStages.Examples (parallel support full)
open Public (View Profile Probe)
open Public.ChannelMap (Support)
open Listing (heads roots)

def language : Decode Language := compile ["Signs"] [
  .judgments [⟨"has",[],[],.ordinary,none,false⟩,⟨"other",[],[],.ordinary,none,false⟩],
  .inferences [
    ⟨"Issue",[],[],⟨"has",[]⟩,none,[]⟩,
    ⟨"Again",[],[],⟨"has",[]⟩,none,[]⟩,
    ⟨"Other",[],[],⟨"other",[]⟩,none,[]⟩]]

def roles : Profile.Data :=
  { context := [],sort := .name "Type",first := "x",last := "y",moves := [⟨"has",[]⟩] }

def ground : Term 0 := .head .legacyGround

def domain : Term 0 := .head (.sort (.const 0))
def ambient : Context 1 := .snoc .nil domain

/-- An empty-context lookup and a variable in a one-member context use different
supplies. The latter also requires proof of the universe of its entry. -/
def lookup (e : Entry) (word : List Nat) (type : Term 1) :=
  let q := Check.field ambient (.var 0) type
  ((Listing.evidence q).atWord 6 word).any (Check.verify e q)

def entry := [1,2,0,0,0,1]

def beta (word : List Nat) :=
  let paths := Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration.conversions
    heads roots 0
  match paths.atWord 7 word with
  | none => false
  | some c =>
      let left : Term 0 := .app (.lam (.var 0)) ground
      c.check (· = ·) DependentFormation.Standard.decoder.decode left ground

def world (A : View 0) := (Functor.const WalkingParallelPair).obj A

def start : ↥support.toFinset := ⟨zero,full zero⟩
def finish : ↥support.toFinset := ⟨one,full one⟩

variable (A : View 0) (i : A.At .reduction) (x : A.State)

def requests : List (Probe.Question (Mixed.atSource (world A) support.toFinset)) :=
  [⟨.compare A start finish (𝟙 A) (𝟙 A),Support.identity A,Support.identity A⟩,
   ⟨.prove [⟨start,A.query .reduction i x x⟩] ⟨finish,A.query .reduction i x x⟩,()⟩,
   ⟨.observe .contraction ⟨start,x⟩ ⟨finish,x⟩,()⟩]

def receive (law : Bool) (d : Nat) (word : List Nat) :=
  Probe.submit (parallel law) (world A) (fun _ => Support.identity A)
    support (by decide) [0,1] (requests A i x).get 8 d word

/-- Enter a rule at depth zero with no local hypotheses or ordinary
arguments. Its telescope checks consume no tokens. -/
def leaf (position : Nat) :=
  [1,0,0,0,1,position,1,1,1,3,0,0]

def use (address : Nat) :=
  [1,5,address,0,0,0,0,0]

def oneStep (position : Nat) :=
  [0,0,2,0,0,0,2,0,0,0] ++ leaf position ++ [0]

def attempt (address position : Nat) :=
  [0] ++ use address ++ oneStep position

def checks : Decode Nat := do
  let claim := A.request .reduction i x x
  let openAt := fun index =>
    ((Listing.openProofs A.L [claim]).atWord 16 (use index)).any (Public.relativeCheck A.L [claim] claim)
  let applied := fun position =>
    ((Listing.submissions A .contraction).atWord 16 (oneStep position)).any
      (A.inspect .contraction ground ground)
  report "histories" [
    ("rule zero", applied 0),
    ("rule one", applied 1),
    ("other conclusion", !applied 2),
    ("available sequent", openAt 0),
    ("absent sequent", !openAt 1),
    ("first joint proof", (receive A i x true 16 (attempt 0 0)).isSome),
    ("second joint proof", (receive A i x true 16 (attempt 0 1)).isSome),
    ("no equation between routes", (receive A i x false 16 (attempt 0 0)).isNone),
    ("wrong address", (receive A i x true 16 (attempt 1 0)).isNone),
    ("wrong answer", (receive A i x true 16 (attempt 0 2)).isNone),
    ("incomplete", (receive A i x true 0 (attempt 0 0)).isNone),
    ("unread suffix", (receive A i x true 16 (attempt 0 1 ++ [3])).isNone)]

def run : Decode Nat := do
  let L ← language
  let some P := roles.prepare L 0 16 | throw "no checked role"
  let some t := (Listing.judgments 0).atWord 4 [0] | throw "no formation"
  let some s := P.read (ground,t) | throw "no typed endpoint"
  let j :: _ := List.finRange (P.profile.roles .reduction).length | throw "no movement"
  let d ← report "open syntax" [
    ("typed variable",lookup L.entry entry (.head (.sort (.const 0)))),
    ("wrong type",!lookup L.entry entry (.head .legacyGround)),
    ("missing variable",((Listing.terms 0).atWord 3 [0,0]).isNone),
    ("bound variable",decide ((Listing.terms 0).atWord 3 [6,0,0] = some (.lam (.var 0)))),
    ("outside binder",((Listing.terms 0).atWord 3 [6,0,1]).isNone),
    ("beta",beta [0,0,0,0,2,0]),
    ("wrong projection",!beta [0,1,0,0,2,0])]
  return d + (← checks P j s)

end Mettapedia.Validation.GSLT.DependentEnumeration
