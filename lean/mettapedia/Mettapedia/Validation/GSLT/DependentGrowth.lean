module

public import Mettapedia.Validation.GSLT.DependentMaps
public import Mettapedia.GSLT.Compilation.Correctness.DependentChannelSources

/-!
# Changing dependent observations across two signatures

In the open context n : Nat, a state has sort TagValue n. One map
takes mark(n,a) to view(Succ n,Tag(Succ n)). Both signatures expose
two occurrences of the same role. Swapping them is observable until
a subsequent map selects the same occurrence for both.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DependentGrowth

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Validation.GSLT.DependentJudgments (allowance literal chosen result leaf report)

def role (head : String) (index item : Pattern) : Profile.Data :=
  let q : Judgments.Call := ⟨head,[index,item]⟩
  { context := [⟨"n",[],.name "Nat"⟩]
    sort := .app (.name "TagValue") (.name "n")
    first := "a"
    last := "b"
    moves := [q,q] }

def initial := role "mark" (.fvar "n") (.fvar "a")

def next (keep : Bool) :=
  let k := Pattern.apply "Succ" [.fvar "n"]
  role "view" k (if keep then .fvar "a" else .apply "Tag" [k])

def shift (bad : Bool) (images : List Nat) : ChannelMap.Data :=
  let k := Pattern.apply "Succ" [ArgumentMaps.x]
  ChannelMap.Data.mk [] (ArgumentMaps.index (if bad then ArgumentMaps.y else .apply "Tag" [k]) k) [] images

def identify : ChannelMap.Data :=
  ⟨[],⟨[("view",⟨"view",[ArgumentMaps.x,ArgumentMaps.y]⟩)],[(0,[ArgumentMaps.x])]⟩,[],[0,0]⟩

variable (A B : View 1) (f : A ⟶ B) (hf : ChannelMap.Support f)

def atName : Term 1 := .var 0
def successor : Term 1 := .app (literal "Succ") atName
def tagged (k : Term 1) : Term 1 := .app (literal "Tag") k

def checkAssumption (L : Language) (hs : List (Request L.judgments)) (q : Request L.judgments)
    (position : Nat) : Bool := Id.run do
  let some typed := propose L.entry (allowance L.entry) (requirements L hs) | return false
  return relativeCheck L hs q (typed,[.cite position q ()])

def stage : Bool → View 1
  | false => A
  | true => B

def legs : ∀ i, stage A B i ⟶ B
  | false => f
  | true => 𝟙 B

def tables : ∀ i, ChannelMap.Support (legs A B f i)
  | false => hf
  | true => ChannelMap.Support.identity B

def changedType {n : Nat} : Context n → Context n
  | .nil => .nil
  | .snoc Γ _ => .snoc Γ (literal "MissingType")

def applications : Decode Nat := do
  let entry := A.L.entry
  let target := B.L.entry
  let value := tagged atName
  let some inputProof := Check.propose entry (allowance entry) (A.endpoint value)
    | throw "no proposal for the source state"
  let some x := A.read (value,inputProof)
    | throw "source endpoint did not check at TagValue n"
  let y := f.state x
  let some hp := Check.propose target (allowance target) (B.endpoint y.val)
    | throw "no proposal for the transported endpoint"
  let some declarations := propose target (allowance target) B.L.declarations
    | throw "lost target declarations"
  let targetTicket ← chosen B.L "Show" B.profile.context [successor]
  let wrongTicket ← chosen B.L "Show" B.profile.context [atName]
  let i :: _ := List.finRange (A.profile.roles .reduction).length | throw "missing input role"
  let j := f.locate .reduction i
  let point := (y.val,hp)
  let code := fun ticket => (hp,hp,point,[],point,(j,declarations,leaf B.L ticket),[])
  let x₀ : Mixed.State (stage A B) (original 1) := ⟨false,x⟩
  let y₁ : Mixed.State (stage A B) (original 1) := ⟨true,y⟩
  let q : Probe (stage A B) := .observe .contraction x₀ y₁
  let trace := Probe.check (legs A B f) (tables A B f hf) q ()
  let first : Mixed.Fact (stage A B) (facts 1) := ⟨false,A.query .reduction i x x⟩
  let later : Mixed.Fact (stage A B) (facts 1) := ⟨true,B.query .reduction j y y⟩
  let hs := [first,later,first]
  let qs := (hs.map (Mixed.moveFact (D := facts 1) (legs A B f))).map Subtype.val
  let some cert := propose target (allowance target) (requirements B.L qs)
    | throw "the moved assumptions were not formed"
  let proof := Probe.check (legs A B f) (tables A B f hf) (.prove hs later) ()
  let claim := result B.L targetTicket
  let extra := {claim with assumptions := [claim.goal]}
  let invalid := {claim with context := changedType claim.context}
  report "dependent execution" [
    ("moving proof",trace (code targetTicket)),
    ("wrong proof index", !trace (code wrongTicket)),
    ("malformed intermediate", !trace (hp,hp,(tagged successor,hp),[],point,
      (j,declarations,leaf B.L targetTicket),[])),
    ("same endpoint",B.inspect .same y.val y.val (hp,hp,.unit)),
    ("empty path with mismatched type",!B.inspect .reach (tagged successor) (tagged successor) (hp,hp,[])),
    ("first citation",proof (cert,[.cite 0 claim ()])),
    ("repeated citation",proof (cert,[.cite 2 claim ()])),
    ("missing citation",!proof (cert,[.cite 3 claim ()])),
    ("changed local context",!checkAssumption B.L [extra] claim 0),
    ("matching local context",checkAssumption B.L [extra] extra 0),
    ("unformed unused premise",!checkAssumption B.L [claim,invalid] claim 0)]

def compare (g : A ⟶ B) (hg : ChannelMap.Support g) (c : B ⟶ B)
    (hc : ChannelMap.Support c) : Decode Nat := do
  let pair : Probe (stage A B) := .compare A false true (𝟙 A) g
  let source : Probe.Tables pair := (ChannelMap.Support.identity A,hg)
  let joint := fun i => legs A B f i ≫ c
  let through := fun i => (tables A B f hf i).comp hc
  report "parallel interpretations" [
    ("distinct choices",!ChannelMap.same hf hg),
    ("initial comparison",!Probe.check (legs A B f) (tables A B f hf) pair source ()),
    ("agreement after identification",ChannelMap.same (hf.comp hc) (hg.comp hc)),
    ("receiving comparison",Probe.check joint through pair source ())]

def all (tree : Atom) : Decode Nat := do
  let L ← Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.read [] tree (some "Mark")
  let K ← Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.read [] tree (some "View")
  let fuel := allowance K.entry
  let some A := initial.prepare L 1 (allowance L.entry) | throw "ill-formed mark profile"
  let some B := (next false).prepare K 1 fuel | throw "ill-formed view profile"
  let some ⟨f,hf⟩ := ChannelMap.read A B (shift false [0,1]) fuel | throw "missing forward map"
  let some ⟨g,hg⟩ := ChannelMap.read A B (shift false [1,0]) fuel | throw "missing swapped map"
  let some ⟨c,hc⟩ := ChannelMap.read B B identify fuel | throw "missing identification"
  let extra := {shift false [0,1] with constants := [(`Unused,`Other)]}
  let some ⟨_,he⟩ := ChannelMap.read A B extra fuel | throw "unused name reading failed"
  let a ← report "channel formation" [
    ("wrong dependent field",((next true).prepare K 1 fuel).isNone),
    ("same endpoint name",({initial with last := "a"}.prepare L 1 fuel).isNone),
    ("wrong scope width",(initial.prepare L 0 fuel).isNone),
    ("wrong rule substitution",(ChannelMap.read A B (shift true [0,1]) fuel).isNone),
    ("missing channel",(ChannelMap.read A B (shift false [0]) fuel).isNone),
    ("unknown channel",(ChannelMap.read A B (shift false [0,2]) fuel).isNone),
    ("name action beyond the source", !ChannelMap.same hf he)]
  let b ← applications A B f hf
  let c ← compare A B f hf g hg c hc
  return a + b + c

end Mettapedia.Validation.GSLT.DependentGrowth
