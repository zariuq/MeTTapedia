module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativeReflection

/-! # Exact finite publications of the emitted strategy machine

Values and complete ordered contraction histories agree with the independent
source judgment. A pending observation agrees with a source cursor reaching
its next contraction after the allowance is spent. Both implications concern
the entire public load and quantify over arbitrary physical payloads.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Control.LocalStrategy (Budget.Run Budget.pending_iff)
open Control.Sestoft (Term Derives)
open SestoftAgreement (recorded witness)
open Payload (publicObject)
open PortRules (cells)
open Sites (log)
open Publication (form)
open NativeControl (doneRow)
open SetExecution (rounds consequence)
variable {lib : ModuleProgram.Library} {doc : LanguageDef.ModuleSource.Document} {mode : Control.Sestoft.Reading}
variable {name text : String} {image : Frames.CheckedReading mode text}
variable (verified : Frames.verifyReading lib doc mode name text = .ok image)

def Answer (s : Bool) (mode : Control.Sestoft.Reading) (start : Pattern) (budget : Nat) (value history : Atom) : Prop :=
  ∃ (w : List Witness) (v : Pattern) (events : List Atom), Derives s (witness s) mode start w v ∧ w.length ≤ budget ∧
    value = publicObject v ∧ w.mapM (recorded s) = some events ∧ history = cells events.reverse

def Pending (image : Frames.CheckedReading mode text) (start : Pattern) (budget : Nat) (value history : Atom) : Prop :=
  ∃ (w : List Witness) (redex : Pattern) (e : Witness) (events : List Atom),
    Control.LocalStrategy.Budget.Run image.source.program.interface budget (.search (.eval (kind := mode.key) start .nil))
      w (.pending redex e) ∧ value = publicObject redex ∧ recorded image.functionLast e = some value ∧
      w.mapM (recorded image.functionLast) = some events ∧ history = cells events.reverse

private def agrees (image : Frames.CheckedReading mode text) (start : Pattern) (budget : Nat) : Atom → Prop
  | .expression [.symbol "w-done",v,h] => Answer image.functionLast mode start budget v h
  | .expression [.symbol "w-pending",v,h] => Pending image start budget v h
  | _ => True

private theorem agrees_of (image : Frames.CheckedReading mode text) {start budget q} (well : Term image.functionLast start)
    (interpreted : At image.source.program image.functionLast mode.key start budget q) : agrees image start budget q := by
  cases interpreted with
  | eval | run | ret | request | test | choice => trivial
  | @done v fuel hist trace =>
    obtain ⟨trail,exactRun⟩ := trace
    obtain ⟨path,spent,stored⟩ := Control.LocalStrategy.Cursor.Execution.exact.mp exactRun
    have independent := (image.source.bigStep well ..).mp path.readback
    refine ⟨trail.map Prod.snd,v,_,independent,by simp; omega,rfl,SestoftAgreement.read_history image.source.laws path,?_⟩
    simp [stored,log,List.map_reverse,List.map_map]
  | @pending m t k hist e v roots trace =>
    obtain ⟨trail,exactRun⟩ := trace
    obtain ⟨path,spent,stored⟩ := Control.LocalStrategy.Cursor.Execution.exact.mp exactRun
    have focused : Control.LocalStrategy.Path image.source.program.interface (.search (.eval (kind := mode.key) start .nil))
        (trail.map Prod.snd) (.focus k.frames (t,(e,v),[])) := by
      simpa only [Control.LocalStrategy.Cursor.read,Control.LocalStrategy.Cursor.Saved.frames,roots] using path.readback
    have last : Control.LocalStrategy.Path image.source.program.interface (.focus k.frames (t,(e,v),[])) []
        (.attempt k.frames (t,(e,v),[]) (e,v)) := .cons List.mem_cons_self .nil
    have cut := (Control.LocalStrategy.Budget.pending_iff (l := image.source.program.interface) budget
      (.search (.eval (kind := mode.key) start .nil)) (trail.map Prod.snd) t e).mpr
      ⟨by simpa using spent.symm,m,k.frames,(e,v),[],v,by simpa using focused.append last⟩
    refine ⟨_,t,e,_,cut,rfl,SestoftAgreement.from_root image.source.laws (roots ▸ List.mem_cons_self),
      SestoftAgreement.read_history image.source.laws path,?_⟩
    simp [stored,log,List.map_reverse,List.map_map]

include verified

/-- Every physical done observation reads back to a source value and
ordered witness list; every sufficiently budgeted source derivation
produces that observation. -/
theorem done_iff {start} (well : Term image.functionLast start) (budget : Nat) (value history : Atom) :
    (∃ j, doneRow value history ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key start budget} j) ↔
      Answer image.functionLast mode start budget value history := by
  constructor
  · rintro ⟨j,seen⟩
    exact agrees_of image well (reachable verified well j _ seen (by rfl))
  · rintro ⟨w,v,events,derivation,enough,rfl,record,rfl⟩
    obtain ⟨actual,same,published⟩ := NativeControl.source_publishes image well derivation budget enough
    rwa [Option.some.inj (same.symm.trans record)] at published

/-- A raw pending observation records precisely a reachable source budget
cut, including those on nonreturning runs. -/
theorem pending_iff {start} (well : Term image.functionLast start) (budget : Nat) (value history : Atom) :
    (∃ j, form "w-pending" [value,history] ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key start budget} j) ↔
      Pending image start budget value history := by
  constructor
  · rintro ⟨j,seen⟩
    exact agrees_of image well (reachable verified well j _ seen (by rfl))
  · rintro ⟨w,red,e,events,cut,rfl,_,record,rfl⟩
    obtain ⟨actual,same,_,published⟩ := NativeControl.Runs.budget_publication image well cut
    rwa [Option.some.inj (same.symm.trans record)] at published

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
