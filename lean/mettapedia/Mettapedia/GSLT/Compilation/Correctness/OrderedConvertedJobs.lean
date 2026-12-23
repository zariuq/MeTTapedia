module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedReplay
public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptPrograms
public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchInstallation
public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionRuns

/-!
# The two receiving commitments of ConvertedJobs

The client proof identifies a specific reply B to each known(A)
request. Front uses two copies of the first call. Back uses the
second. Both select the reply D under the renamed relation and
present it as Wrap(C). Their exterior join is a separate equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj client server rival law)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

def picked (name : String) :=
  (CertifiedStages.read (Batch.request name) trees).bind fun s =>
    (CertifiedStages.installs CertifiedStages.direct s).head?

abbrev sites (s : Declaration) := s.installation.receiver.sites

structure Choice (s t : Declaration) where
  use : (sites s).Site
  launch : (sites s).Site
  front : (sites t).Site
  check : (sites t).Site
  back : (sites t).Site

def choose (s t : Declaration) : Option (Choice s t) := do
  let use ← ModuleReplay.accept s.installation.receiver {position := 0}
  let launch ← ModuleReplay.accept s.installation.receiver {position := 1}
  let front ← ModuleReplay.accept t.installation.receiver {position := 0}
  let check ← ModuleReplay.accept t.installation.receiver {position := 1}
  let back ← ModuleReplay.accept t.installation.receiver {position := 2}
  return ⟨use,launch,front,check,back⟩

def beginTerm := Pattern.apply "Begin" []
def endTerm := Pattern.apply "End" []
def start := Pattern.apply "Start" []
def pending := Pattern.apply "Pending" []
def resume := Pattern.apply "Resume" []
def stop := Pattern.apply "Stop" []

def clientLaw : Equation := ⟨"Alias@0",[],[],b,a,none⟩
def replyLaw : Equation := ⟨"Alias@0",[],[],d,c,none⟩
def join : Equation := ⟨"Join@0",[],[],pending,resume,none⟩

def question : ContextualReduction.Judgment := ⟨.empty,[],obj,obj⟩
def templates (x y : Pattern) (ok : x.isWellScopedAt 0) (good : y.isWellScopedAt 0) :
    Control.OperatorTemplates.Action :=
  [⟨"A",0,c,rfl⟩,⟨"B",0,d,rfl⟩,⟨"Begin",0,x,ok⟩,⟨"End",0,y,good⟩]

def first : Phase :=
  ⟨⟨Plan.templates (templates start pending rfl rfl) (fun i => if i = 0 then 1 else 0),
    Native.Converted.change.relation⟩,fun i n => if i = 1 then (if n = 0 then 2 else 0) else 1⟩

def last (m : Nat) : Phase :=
  ⟨⟨Plan.templates (templates resume stop rfl rfl) (fun i => if i = 0 then 1 else 2),
    Native.Converted.change.relation⟩,fun i n => if i = 1 then (if n = m then 1 else 0) else 1⟩

def outside := Plan.templates (templates start stop rfl rfl) id

variable {s t : Declaration}

def child (u : Choice s t) (reply : Pattern) : Receipt (sites s).Site :=
  .call ⟨a,a,b,b,b⟩ (.rule u.use [] [.query ⟨⟨"known",[a],[reply]⟩,[a],[],[a]⟩ []]) [] []

def request (u : Choice s t) (reply : Pattern) :
    Native.Copying.Converting.Request (sites s).Site :=
  ⟨question,beginTerm,.rule u.launch [] [child u reply,child u reply],endTerm⟩

def route (u : Choice s t) (m : Nat) : Native.Copying.Converting.Path (sites s).Site (sites t).Site :=
  ⟨outside.term,outside.natural,
    [⟨first,fun i => if index (sites s) i = 0 then u.check else u.front,obj,obj⟩,
     ⟨last m,fun i => if index (sites s) i = 0 then u.check else u.back,obj,obj⟩]⟩

def normalize (x : Pattern) : Pattern :=
  if x = pending then resume else if x = d then c else x

def verify : TypedConversion.Conversion (Setoid.ker normalize) :=
  fun x y => OpenTypingSearch.Test.exactTest (normalize x = normalize y)

def run (u : Choice s t) (m : Nat) (env : RelationEnv) :=
  (Native.Copying.Converting.replay client (sites s) env (sites t) (Native.Converted.test a b)
    verify (request u b) question (route u m)).run 0

def clientVisits (u : Choice s t) := [index (sites s) u.use,index (sites s) u.launch]
def serverVisits (u : Choice s t) :=
  [index (sites t) u.front,index (sites t) u.check,index (sites t) u.back]

def observation (u : Choice s t) :=
  [run u 1 server,run u 0 server,run u 1 rival,
    Control.OperatorTemplates.Typing.signature s.language t.language (templates start pending rfl rfl),
    Control.OperatorTemplates.Typing.signature s.language t.language (templates resume stop rfl rfl),
    Control.OperatorTemplates.Typing.signature s.language t.language (templates start stop rfl rfl),
    decide (clientVisits u = [0,1]),decide (serverVisits u = [0,1,2])]

def pair {α : Type} (inspect : Declaration → Declaration → α) := do
  let source ← picked "Client"
  let target ← picked "Server"
  return inspect source target

def inspect (s t : Declaration) :=
  (s.language.equations,t.language.equations,(choose s t).map observation)

def selected (name : String) := (CertifiedStages.verify files (Batch.request name) parse).head?

theorem agrees (name : String) : (selected name).map (·.entry) = picked name :=
  Batch.verified_head _ _ _ parsed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
