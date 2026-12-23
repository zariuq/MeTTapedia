module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortReplay
public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedSelection
public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortReplayAction

/-!
# Reordering and expanding typed provider fields

The first action takes want(x,t) to got(t,Pair(x,x),Box(v.Pair(v,x)),x).
The second takes only the last and first fields. The same stage maps
operate at a nested argument, where the equation occurs below a second
binder. Every displayed path refers to the interpreted occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

def picked (name : String) :=
  (CertifiedStages.read (Batch.request name) trees).bind fun s =>
    (CertifiedStages.installs CertifiedStages.direct s).head?

open Native.Copying.Converting (Ledger Proof Request)

abbrev sites (s : Declaration) := s.installation.receiver.sites

def position (s : Declaration) (n : Nat) : Option (sites s).Site :=
  if h : n < s.language.rewrites.length then
    (s.installation.receiver.propose ⟨n,h⟩).toOption.map Subtype.val
  else none

def blue := Pattern.apply "Blue" []
def pairTerm (x y : Pattern) := Pattern.apply "Pair" [x,y]
def boxed (x : Pattern) := Pattern.apply "Box" [.lambda (some "v") x]
def field (x : Pattern) := boxed (pairTerm (.bvar 0) (Substitution.liftBVars 0 1 x))
def outputs (x : Pattern) := [blue,pairTerm x x,field x,x]

def four : Native.Copying.Fields.Scheme :=
  ⟨2,[⟨.bvar 1,by decide⟩,⟨pairTerm (.bvar 0) (.bvar 0),by decide⟩,
       ⟨boxed (pairTerm (.bvar 0) (.bvar 1)),by decide⟩,⟨.bvar 0,by decide⟩]⟩

def two : Native.Copying.Fields.Scheme := ⟨4,[⟨.bvar 3,by decide⟩,⟨.bvar 0,by decide⟩]⟩
def plan := Plan.templates [⟨"A",0,c,rfl⟩,⟨"B",0,d,rfl⟩] id
def many : Native.Copying.Fields.Action :=
  .templates ⟨plan,fun s => if s = "want" then "got" else s⟩
    (fun s => if s = "want" then some four else none)
def dropFields : Native.Copying.Fields.Action :=
  .templates ⟨Plan.templates [] (fun i => if i = 1 then 2 else i),
    fun s => if s = "got" then "kept" else s⟩
    (fun s => if s = "got" then some two else none)

def provide (name : String) (row : List Pattern) : RelationEnv :=
  ⟨fun r _ => if name = r then [row] else []⟩

def start (x : Pattern) := Pattern.apply "Run" [x,blue]
def finish := Pattern.apply "Out" [blue]
def initial (x : Pattern) : Bindings := [("t",blue),("x",x)]
def question : ContextualReduction.Judgment := ⟨.empty,[],obj,obj⟩

variable {I J : Type}

def original (i : I) (x reply : Pattern) : Native.Copying.Converting.Request I :=
  let q : TypedConversion.Query := ⟨⟨"want",[x,blue],[reply,blue]⟩,[x,blue],[],[x,blue]⟩
  Native.Copying.Converting.Request.mk question (start x)
    (.rule i (initial x) [.query q (initial x)]) finish

def edge (path : List Nat) (x y : Pattern) := Proof.infer (.edge path x y (.raw 0 .forward [] [] []))
  [.infer .nil []]

def nested (x : Pattern) := Pattern.apply "Box" [.lambda (some "z") (.apply "Tie" [.bvar 0,x])]
def under (inside : Bool) (x : Pattern) := if inside then nested x else x
def suffix (inside : Bool) := if inside then [0,0,1] else ([] : List Nat)
def oldProof (inside : Bool) : Ledger := [(0,edge (suffix inside) b a)]
def pairProof (inside : Bool) := Proof.trans (pairTerm (under inside c) (under inside d))
  (edge (0 :: suffix inside) d c) (edge (1 :: suffix inside) d c)
def newProof (inside : Bool) : Ledger :=
  [(1,pairProof inside),(2,edge ([0,0,1] ++ suffix inside) d c),(3,edge (suffix inside) d c)]
def finalProof (inside : Bool) : Ledger := [(0,edge (suffix inside) d c)]

def input (reply : Pattern) := provide "want" [reply,blue]
def middle (reply : Pattern) := provide "got" (outputs reply)
def finalProvider (reply : Pattern) := provide "kept" [reply,blue]


def selected (name : String) := (CertifiedStages.verify files (Batch.request name) parse).head?

theorem agrees (name : String) : (selected name).map (·.entry) = picked name :=
  Batch.verified_head _ _ _ parsed

theorem render (x t : Pattern) :
    four.render [x,t] = [t,pairTerm x x,field x,x] := by
  rfl

theorem composed (x t : Pattern) :
    two.render (four.render [x,t]) = [x,t] := rfl

theorem move (x : Pattern) :
    many.fields "want" [x,blue] = outputs (plan.term x) := rfl

theorem remove (x : Pattern) :
    dropFields.fields "got" (outputs x) = [x,blue] := by
  change [Control.OperatorTemplates.term [] x,blue] = _
  rw [Control.OperatorTemplates.unit]

#print axioms render
#print axioms composed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts
