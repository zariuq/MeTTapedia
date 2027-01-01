module

public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
public import Mettapedia.GSLT.Compilation.GeneratedVariableNames
public import Mettapedia.GSLT.Control.DispatchMachine
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer

/-! # Ordered trials on an authored store

A guest supplies its guard and trial operations as ordinary rewrite rules.
The declaration selects an ordered list of nullary arm names and a commit
mode. The generator derives the scan, guard, trial and publication states
from that list. Each strict guard or trial is evaluated by the same frame
generator as any other guest operation. Effects here are observed upon the
explicit store, including the final store on failure or suspension.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime (parseSExpr)
open Mettapedia.GSLT.GuardedResolution.DispatchMachine (Mode)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open EvaluationMachineLowering (baseParam constructorRow controlRule)

structure Interface where
  world : String := "Store"
  arm : String := "Arm"
  answer : String := "Answer"
  guardSort : String := "Guard"
  trialSort : String := "Trial"
  guardOp : String := "GuardOf"
  liveOp : String := "LiveTrial"
  privateOp : String := "PrivateTrial"
  yes : String := "Proceed"
  no : String := "Skip"
  pending : String := "Suspend"
  hit : String := "Hit"
  miss : String := "Miss"

structure Declaration where
  mode : Mode
  arms : List String
  deriving Repr

def modeName : Mode → String
  | .immediate => "immediate"
  | .preview => "preview"
  | .speculative => "speculative-commit"

def readMode : String → Except String Mode
  | "immediate" => .ok .immediate
  | "preview" => .ok .preview
  | "speculative-commit" => .ok .speculative
  | other => .error ("unknown dispatch effect mode " ++ other)

def fields (arms : List Atom) (effect : String) : Except String Declaration := do
  return ⟨← readMode effect,← Control.AuthoredEvaluation.readLabels arms⟩

def read (text : String) : Except String Declaration := do
  match ← parseSExpr text with
  | .expr [.sym "dispatch",.expr (.sym "arms" :: arms),.expr [.sym "effects",.sym effect]]
  | .expr [.sym "dispatch",.expr [.sym "effects",.sym effect],.expr (.sym "arms" :: arms)] =>
    fields arms effect
  | _ => throw "expected a dispatch declaration with one arms field and one effects field"

def Written (text : String) (d : Declaration) : Prop :=
  let arms := Atom.expr (.sym "arms" :: d.arms.map (fun x => .gnd (.str x)))
  let effect := Atom.expr [.sym "effects",.sym (modeName d.mode)]
  parseSExpr text = .ok (.expr [.sym "dispatch",arms,effect]) ∨
    parseSExpr text = .ok (.expr [.sym "dispatch",effect,arms])

private theorem mode_iff (tag : String) (m : Mode) : readMode tag = .ok m ↔ tag = modeName m := by
  unfold readMode
  split <;> cases m <;> simp_all [modeName]

private theorem fields_iff (arms : List Atom) (tag : String) (d : Declaration) :
    fields arms tag = .ok d ↔ tag = modeName d.mode ∧ arms = d.arms.map (fun name => .gnd (.str name)) := by
  rw [← mode_iff,← Control.AuthoredEvaluation.readLabels_iff]
  obtain ⟨m,as⟩ := d
  cases h : readMode tag <;> cases k : Control.AuthoredEvaluation.readLabels arms <;> simp [fields,h,k,bind,Except.bind,pure,Except.pure]

theorem read_iff (text : String) (d : Declaration) : read text = .ok d ↔ Written text d := by
  constructor
  · intro parsed
    unfold read at parsed
    cases ast : parseSExpr text with
    | error err => simp [ast,bind,Except.bind] at parsed
    | ok expr =>
      simp only [ast,bind,Except.bind] at parsed
      split at parsed
      · obtain ⟨tag,arms⟩ := (fields_iff ..).mp parsed
        exact Or.inl (by simp [ast,tag,arms])
      · obtain ⟨tag,arms⟩ := (fields_iff ..).mp parsed
        exact Or.inr (by simp [ast,tag,arms])
      · cases parsed
  · intro written
    rcases written with ast | ast <;>
      simp only [read,ast,bind,Except.bind] <;> exact (fields_iff ..).mpr ⟨rfl,rfl⟩

def simpleType : TermParam → Option String
  | .simple _ (.base s) => some s
  | _ => none

def declared (l : LanguageDef.Source) (head result : String) (inputs : List String) : Bool :=
  l.terms.any fun row => row.label == head && row.category == result && row.params.mapM simpleType == some inputs

def HasOperation (l : LanguageDef.Source) (head result : String) (inputs : List String) : Prop :=
  ∃ g ∈ l.terms, g.label = head ∧ g.category = result ∧ List.Forall₂
    (fun p t => ∃ name, p = TermParam.simple name (.base t)) g.params inputs

private theorem simpleTypes_iff (ps : List TermParam) (ss : List String) :
    ps.mapM simpleType = some ss ↔ List.Forall₂ (fun p t => ∃ name, p = .simple name (.base t)) ps ss := by
  have item (p : TermParam) (t : String) : simpleType p = some t ↔ ∃ name, p = .simple name (.base t) := by
    cases p with
    | simple name ty => cases ty <;> simp [simpleType]
    | abstractionNamed | multiAbstractionNamed => simp [simpleType]
  induction ps generalizing ss with
  | nil => cases ss <;> simp [pure]
  | cons p ps ih =>
    cases ss with
    | nil =>
      rw [List.mapM_cons]
      cases simpleType p <;> cases ps.mapM simpleType <;> simp [bind,Option.bind,pure]
    | cons t ts =>
      have pair : (p::ps).mapM simpleType = some (t::ts) ↔ simpleType p = some t ∧ ps.mapM simpleType = some ts := by
        rw [List.mapM_cons]
        cases simpleType p <;> cases ps.mapM simpleType <;> simp [bind,Option.bind,pure]
      constructor
      · intro h
        obtain ⟨head,tail⟩ := pair.mp h
        exact .cons ((item p t).mp head) ((ih ts).mp tail)
      · intro h
        cases h with
        | cons head tail => exact pair.mpr ⟨(item p t).mpr head,(ih ts).mpr tail⟩

theorem declared_iff (l : LanguageDef.Source) (head result : String) (inputs : List String) :
    declared l head result inputs = true ↔ HasOperation l head result inputs := by
  simp [declared,HasOperation,simpleTypes_iff,and_assoc]

def Interface.operations (f : Interface) (d : Declaration) : List (String × String × List String) :=
  [(f.guardOp,f.guardSort,[f.arm,f.world]),(f.yes,f.guardSort,[]),(f.no,f.guardSort,[]),
   (f.pending,f.guardSort,[]),
   ((if d.mode == .immediate then f.liveOp else f.privateOp),f.trialSort,[f.arm,f.world]),
   (f.hit,f.trialSort,[f.answer,f.world]),(f.miss,f.trialSort,[f.world])] ++
   d.arms.map (fun a => (a,f.arm,[]))

def stageName (stem role : String) (index : Nat) := stem ++ role ++ "_" ++ toString index

structure Derived where
  module_ : Module
  strategy : String
  stem : String
  guest : LanguageDef.Source
  declaration : Declaration
  interface : Interface

def Derived.sort (d : Derived) := d.stem ++ "State"
def Derived.start (d : Derived) := stageName d.stem "Scan" 0
def Derived.commit (d : Derived) := d.stem ++ "Committed"
def Derived.wait (d : Derived) := d.stem ++ "Waiting"
def Derived.exhausted (d : Derived) := d.stem ++ "Exhausted"

inductive Error where
  | syntax (message : String)
  | presentation (failure : LanguageDef.ModuleSource.Error)
  | entry
  | operation (name result : String) (inputs : List String)
  | indistinctGuards
  | machine (failure : EvaluationMachineLowering.Refusal)

abbrev app := Pattern.apply
def atom (name : String) := Pattern.apply name []

/-- The six controls of each arm. Their order is part of the authored
module's rewrite inventory. -/
inductive Instruction where
  | enter | skip | wait | attempt | failed | won
  deriving DecidableEq, Repr

def Instruction.all : List Instruction := [.enter,.skip,.wait,.attempt,.failed,.won]

def Instruction.role : Instruction → String
  | .enter => "Enter" | .skip => "Skip" | .wait => "Wait" | .attempt => "Try" | .failed => "Failed" | .won => "Won"

structure RegisterNames where
  saved : String
  written : String
  answer : String
  separate : [saved,written,answer].Nodup

def RegisterNames.forLanguage (l : LanguageDef.Source) : RegisterNames := by
  let keys := ["w","v","a"]
  let pick := GeneratedVariableNames.choose (l.terms.map GrammarRule.label) keys
  have pair (x y : String) (hx : x ∈ keys) (hy : y ∈ keys) : pick x = pick y ↔ x = y :=
    GeneratedVariableNames.injective_on hx hy
  exact ⟨pick "w",pick "v",pick "a",by
    simp [pair "w" "v" (by decide) (by decide),pair "w" "a" (by decide) (by decide),
      pair "v" "a" (by decide) (by decide)]⟩

theorem RegisterNames.fresh (l : LanguageDef.Source) :
    ∀ x ∈ [(forLanguage l).saved,(forLanguage l).written,(forLanguage l).answer], x ∉ l.terms.map GrammarRule.label := by
  rintro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact GeneratedVariableNames.fresh _ _ _
  rcases List.mem_cons.mp hx with rfl | hx
  · exact GeneratedVariableNames.fresh _ _ _
  obtain rfl := List.mem_singleton.mp hx
  exact GeneratedVariableNames.fresh _ _ _

def Instruction.context (n : RegisterNames) (f : Interface) : Instruction → List (String × TypeExpr)
  | .failed => [(n.written,.base f.world),(n.saved,.base f.world)]
  | .won => [(n.answer,.base f.answer),(n.written,.base f.world),(n.saved,.base f.world)]
  | _ => [(n.saved,.base f.world)]

/-- Concrete register values or schema variables can inhabit the same
state constructors. A failed trial carries both its entry store and the
store it wrote. -/
def endpoints (p : String) (f : Interface) (mode : Mode) (arm : String) (i : Nat)
    (w v a : Pattern) : Instruction → Pattern × Pattern
  | .enter =>
    (app (stageName p "Scan" i) [w], app (stageName p "Guard" i) [app f.guardOp [atom arm,w],w])
  | .skip => (app (stageName p "Guard" i) [atom f.no,w], app (stageName p "Scan" (i+1)) [w])
  | .wait => (app (stageName p "Guard" i) [atom f.pending,w], app (p ++ "Waiting") [atom arm,w])
  | .attempt =>
    let op := if mode == .immediate then f.liveOp else f.privateOp
    (app (stageName p "Guard" i) [atom f.yes,w], app (stageName p "Trial" i) [app op [atom arm,w],w])
  | .failed =>
    (app (stageName p "Trial" i) [app f.miss [v],w],
      app (stageName p "Scan" (i+1)) [mode.isolation.afterFailure w v])
  | .won =>
    (app (stageName p "Trial" i) [app f.hit [a,v],w],
      app (p ++ "Committed") [atom arm,a,mode.afterSuccess w v])

def instructionRule (n : RegisterNames) (p : String) (f : Interface) (mode : Mode) (arm : String) (i : Nat) (op : Instruction) : RewriteRule :=
  let sides := endpoints p f mode arm i (.fvar n.saved) (.fvar n.written) (.fvar n.answer) op
  controlRule (stageName p op.role i) (op.context n f) sides.1 sides.2

def stages (n : RegisterNames) (p : String) (f : Interface) (d : Declaration) (arm : String) (i : Nat) :
    List GrammarRule × List RewriteRule :=
  let state := p ++ "State"
  let world := baseParam "world" f.world
  let grammar := [constructorRow (stageName p "Scan" i) state [world],
    constructorRow (stageName p "Guard" i) state [baseParam "g" f.guardSort,world],
    constructorRow (stageName p "Trial" i) state [baseParam "t" f.trialSort,world]]
  (grammar, Instruction.all.map (instructionRule n p f d.mode arm i))

def exhaustionRule (n : RegisterNames) (p : String) (f : Interface) (length : Nat) : RewriteRule :=
  controlRule (p ++ "End") [(n.saved,.base f.world)] (app (stageName p "Scan" length) [.fvar n.saved])
    (app (p ++ "Exhausted") [.fvar n.saved])

def controlInventory (n : RegisterNames) (p : String) (f : Interface) (d : Declaration) : List RewriteRule :=
  d.arms.zipIdx.flatMap (fun (arm,i) => Instruction.all.map (instructionRule n p f d.mode arm i)) ++
    [exhaustionRule n p f d.arms.length]

/-- Generate the extension of a resolved guest entry, preserving its parameters. -/
def build (m : Module) (l : LanguageDef.Source) (d : Declaration) (f : Interface)
    (entry : LanguageDef.ModuleSource.Path) (args : List LanguageDef.ModuleSource.Expr) : Derived := Id.run do
  let used := EvaluationMachineLowering.namespaceNames l ++ m.theories.map LanguageDef.ModuleSource.Theory.name
  let p := if used.any (·.startsWith "Dispatch") then
    "Dispatch" ++ String.ofList (List.replicate (Uniform.CollectionMatching.widest used + 1) '_') else "Dispatch"
  let state := p ++ "State"
  let finished := p ++ "Committed"
  let wait := p ++ "Waiting"
  let empty := p ++ "Exhausted"
  let last := stageName p "Scan" d.arms.length
  let n := RegisterNames.forLanguage l
  let chunks := d.arms.zipIdx.map fun (a,i) => stages n p f d a i
  let w := baseParam "world" f.world
  let a := baseParam "arm" f.arm
  let grammar := chunks.flatMap Prod.fst ++ [constructorRow last state [w],
    constructorRow finished state [a,baseParam "answer" f.answer,w],constructorRow wait state [a,w],constructorRow empty state [w]]
  let name := p ++ "Evaluation"
  let ext : LanguageDef.ModuleSource.Theory := ⟨name,[],.extend (some (.apply entry args))
      [.types [.plain state],.terms grammar,.rewrites (chunks.flatMap Prod.snd ++ [exhaustionRule n p f d.arms.length])]⟩
  let quoteName := LanguageDef.ModuleSource.Printer.stringLiteral
  let stricts := (List.range d.arms.length).flatMap fun i =>
    [stageName p "Guard" i,stageName p "Trial" i].map (fun c => "(strict " ++ quoteName c ++ " 0)")
  let values := [f.yes,f.no,f.pending,f.hit,f.miss,finished,wait,empty]
  let strategy := "(evaluation (values " ++ " ".intercalate (values.map quoteName) ++ ") " ++
    " ".intercalate stricts ++ ")"
  return ⟨{m with theories := m.theories ++ [ext],entry := some ([name],[])},strategy,p,l,d,f⟩

def missingOperation (l : LanguageDef.Source) (d : Declaration) (f : Interface) :=
  (f.operations d).find? fun row => !declared l row.1 row.2.1 row.2.2

def issue (l : LanguageDef.Source) (d : Declaration) (f : Interface) : Option Error :=
  if [f.yes,f.no,f.pending].Nodup then
    (missingOperation l d f).map fun (name,result,inputs) => .operation name result inputs
  else some .indistinctGuards

/-- Read and extend the selected module entry, preserving its theory arguments
and import library. Every additional row is generated from the strategy. -/
def derive (lib : ModuleProgram.Library) (m : Module) (text : String) (f : Interface := {})
    (policy : ApplicationPolicy := .nominal) : Except Error Derived := do
  let d ← (read text).mapError .syntax
  let l ← (LanguageDef.ModuleSource.elaborate lib m policy).mapError .presentation
  match m.entry with
  | none => .error .entry
  | some (path,args) =>
    match issue l d f with
    | some why => .error why
    | none => .ok (build m l d f path args)

def Supports (l : LanguageDef.Source) (d : Declaration) (f : Interface) : Prop :=
  [f.yes,f.no,f.pending].Nodup ∧
  ∀ op ∈ f.operations d, HasOperation l op.1 op.2.1 op.2.2

private theorem issue_iff (l : LanguageDef.Source) (d : Declaration) (f : Interface) :
    issue l d f = none ↔ Supports l d f := by
  by_cases separate : [f.yes,f.no,f.pending].Nodup <;>
    simp [issue,missingOperation,Supports,separate,List.find?_eq_none,declared_iff]

/-- Admission is relative to signatures in the independent guest grammar.
Both field orders describe the same program, even with no arms.
The Transform compiler checks its own requirements separately. -/
theorem derive_coverage (lib : ModuleProgram.Library) (m : Module) (text : String) (f : Interface)
    (policy : ApplicationPolicy) :
    (∃ d, derive lib m text f policy = .ok d) ↔
      ∃ source language, Written text source ∧ LanguageDef.ModuleSource.elaborate lib m policy = .ok language ∧
        m.entry.isSome = true ∧ Supports language source f := by
  simp only [← read_iff]
  cases src : read text with
  | error failure => simp [derive,src,Except.mapError,bind,Except.bind]
  | ok decl =>
    cases loaded : LanguageDef.ModuleSource.elaborate lib m policy with
    | error reason => simp [derive,src,loaded,Except.mapError,bind,Except.bind]
    | ok l =>
      cases selected : m.entry with
      | none => simp [derive,src,loaded,selected,Except.mapError,bind,Except.bind]
      | some entry =>
        obtain ⟨path,args⟩ := entry
        cases h : issue l decl f with
        | none =>
          have supported := (issue_iff ..).mp h
          simp [derive,src,loaded,selected,h,supported,Except.mapError,bind,Except.bind]
        | some why =>
          have unsupported := mt (issue_iff l decl f).mpr (by rw [h]; simp)
          simp [derive,src,loaded,selected,h,unsupported,Except.mapError,bind,Except.bind]

/-- Recover the exact extension constructor applied by the public reader. -/
theorem derive_build {lib : ModuleProgram.Library} {m : Module} {text : String} {f : Interface}
    {policy : ApplicationPolicy} {out : Derived} (returned : derive lib m text f policy = .ok out) :
    ∃ d l path args, Written text d ∧ LanguageDef.ModuleSource.elaborate lib m policy = .ok l ∧
      m.entry = some (path,args) ∧ Supports l d f ∧ out = build m l d f path args := by
  cases h : read text with
  | error err => simp [derive,h,Except.mapError,bind,Except.bind] at returned
  | ok d =>
    cases l : LanguageDef.ModuleSource.elaborate lib m policy with
    | error err => simp [derive,h,l,Except.mapError,bind,Except.bind] at returned
    | ok lang =>
      cases entry : m.entry with
      | none => simp [derive,h,l,entry,Except.mapError,bind,Except.bind] at returned
      | some pair =>
        obtain ⟨path,args⟩ := pair
        cases err : issue lang d f with
        | some why => simp [derive,h,l,entry,err,Except.mapError,bind,Except.bind] at returned
        | none =>
          simp only [derive,h,l,entry,err,Except.mapError,bind,Except.bind,Except.ok.injEq] at returned
          subst out
          exact ⟨d,lang,path,args,(read_iff ..).mp h,rfl,rfl,(issue_iff ..).mp err,rfl⟩


/-- The source operations used by a generated dispatch come from the original
selected module and the two fields written by its author. -/
theorem derive_reads {lib : ModuleProgram.Library} {m : Module} {text : String} {f : Interface}
    {policy : ApplicationPolicy} {out : Derived} (returned : derive lib m text f policy = .ok out) :
    Written text out.declaration ∧ LanguageDef.ModuleSource.elaborate lib m policy = .ok out.guest ∧ out.interface = f := by
  obtain ⟨_,_,_,_,written,loaded,_,_,rfl⟩ := derive_build returned
  exact ⟨written,loaded,rfl⟩

end Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
