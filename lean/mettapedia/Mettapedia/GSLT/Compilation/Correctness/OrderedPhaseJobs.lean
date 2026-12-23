module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPhaseReplay
public import Mettapedia.GSLT.Compilation.Correctness.OrderedInterpretationChoices

/-!
# A separately chosen continuation for each intermediate event

Front becomes the pair Early and Late. Each consumes one of the
two independently issued child copies. Back becomes Finish and
keeps its one child. The query image changes Wrap(C) to a two-place
operation, and D to Token.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (b obj client server)
open ConvertedJobs (sites request route start stop pending resume before after old new choices
  original path question)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

def picked := (CertifiedStages.read none trees).bind fun s =>
  (CertifiedStages.installs CertifiedStages.direct s).head?

def selected := (CertifiedStages.verify files none parse).head?

theorem agrees : selected.map (·.entry) = picked := Batch.verified_head _ _ _ parsed

def seed := Pattern.apply "Seed" []
def token := Pattern.apply "Token" []
def twin := Pattern.apply "Twin" [seed,seed]
def between := Pattern.apply "Between" []

def provider := Native.Converted.provide "ready" twin token

def aliasLaw : Equation := ⟨"Alias@0",[],[],token,twin,none⟩
def joinLaw : Equation := ⟨"Join@0",[],[],pending,resume,none⟩

def operations : Control.OperatorTemplates.Action :=
  [⟨"Wrap",1,.apply "Twin" [.bvar 0,.bvar 0],by decide⟩,
   ⟨"C",0,seed,rfl⟩,⟨"D",0,token,rfl⟩]

def rename (r : String) := if r = "recorded" then "ready" else r

def atSite (root : Nat) (i : Nat) := if i = 1 then 1 else root

def early : Phase :=
  ⟨⟨Plan.templates (⟨"Pending",0,between,rfl⟩ :: operations) (atSite 0),rename⟩,
    fun i n => if i = 0 ∧ n ≠ 0 then 0 else 1⟩
def late : Phase :=
  ⟨⟨Plan.templates (⟨"Start",0,between,rfl⟩ :: operations) (atSite 2),rename⟩,
    fun i n => if i = 0 ∧ n ≠ 1 then 0 else 1⟩
def finish : Phase := ⟨⟨Plan.templates operations (atSite 3),rename⟩,fun _ _ => 1⟩
def overall := Plan.templates operations id

structure SitesAt (l : Declaration) where
  early : (sites l).Site
  localUse : (sites l).Site
  late : (sites l).Site
  finish : (sites l).Site

def choose (l : Declaration) : Option (SitesAt l) := do
  let r := l.installation.receiver
  return ⟨← ModuleReplay.accept r {position := 0},← ModuleReplay.accept r {position := 1},
    ← ModuleReplay.accept r {position := 2},← ModuleReplay.accept r {position := 3}⟩

variable {l k m : Declaration}

def continuation (stops : SitesAt m) :
    Native.Copying.Converting.Continuation (sites l).Site (sites k).Site (sites m).Site where
  term := overall.term
  natural := overall.natural
  types := id
  free := .empty
  ambient := []
  entries e :=
    let send := fun x i => if index (sites k) i = 1 then stops.localUse else x
    if e.phase.image.plan.site 1 = 0 then
      [⟨early,send stops.early,obj,obj⟩,⟨late,send stops.late,obj,obj⟩]
    else [⟨finish,send stops.finish,obj,obj⟩]

def normalize (x : Pattern) := if x = pending then resume else if x = token then twin else x
def test : TypedConversion.Conversion (Setoid.ker normalize) :=
  fun x y => OpenTypingSearch.Test.exactTest (normalize x = normalize y)

def replayNext (u : ConvertedJobs.Choice l k) (v : SitesAt m) :=
  let following := continuation (l := l) (k := k) v
  (route u 1).entries.all fun e =>
    (Native.Copying.Converting.replay server (sites k) provider (sites m) ConvertedJobs.verify test
      (e.request (index (sites l)) (request u b) question)
      (following.atEntry e) (following.path e)).run 0

def testAll (l k m : Declaration) := do
  let u ← ConvertedJobs.choose l k
  let v ← choose m
  return replayNext u v

def combined := do
  let l ← ConvertedJobs.picked "Client"
  let k ← ConvertedJobs.picked "Server"
  let m ← picked
  return (m.language.equations,testAll l k m)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases
