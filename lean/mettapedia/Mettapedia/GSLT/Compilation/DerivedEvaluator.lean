module

public import Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
public import Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteRules
public import Mettapedia.GSLT.Compilation.RecursiveGuestLowering

/-! # From an authored evaluation declaration to an executable Transform program

An ordinary input supplies its sort and term. Dispatch takes its input store
and starts at the first declared arm. Both enter the same typed frame
lowering and public Transform compiler. The printed module can also be
loaded as a guest presentation in a runtime that supports its declarations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DerivedEvaluator
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime (parseSExpr)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open EvaluationMachineLowering (Code)

inductive Boundary where
  | term
  | dispatch (declaration : AuthoredDispatchMachine.Derived)

def Boundary.Input : Boundary → Type
  | .term => String × Pattern
  | .dispatch _ => Pattern

def Boundary.start (b : Boundary) : b.Input → String × Pattern :=
  match b with
  | .term => id
  | .dispatch d => fun w => (d.sort,.apply d.start [w])

inductive Backend where
  | uniform | forwardDeclarations
  deriving Repr, DecidableEq

/-- Each backend has its own admission theorem. Both return ordinary
Transform programs through the same module output type. -/
def Certifies (backend : Backend) (entry : ModuleProgram.Entry) (ty : TypeExpr)
    (names : List String) (out : ModuleProgram.Output ty) : Prop :=
  match backend with
  | .uniform => entry.compileAt ty names = .ok out
  | .forwardDeclarations => Uniform.DeclaredRewriteRules.compileAt? entry ty = some out

structure Installed (entry : ModuleProgram.Entry) (ty : TypeExpr) (names : List String) where
  backend : Backend
  target : ModuleProgram.Output ty
  evidence : Certifies backend entry ty names target

def install (entry : ModuleProgram.Entry) (ty : TypeExpr) (names : List String) :
    Except ModuleProgram.Error (Installed entry ty names) :=
  match standard : entry.compileAt ty names with
  | .ok out => .ok ⟨.uniform,out,standard⟩
  | .error reason =>
    match forward : Uniform.DeclaredRewriteRules.compileAt? entry ty with
    | some out => .ok ⟨.forwardDeclarations,out,forward⟩
    | none => .error reason

structure Output where
  boundary : Boundary
  code : Code
  names : List String
  entry : ModuleProgram.Entry
  read : ModuleProgram.read [] code.module_ = .ok entry
  installed : Installed entry (.base code.sort) names

abbrev Output.target (out : Output) := out.installed.target

def Output.load (out : Output) (input : out.boundary.Input) : Pattern :=
  let (s,t) := out.boundary.start input
  EvaluationMachineLowering.load out.code.layout s t

def Output.moduleText (out : Output) : String := LanguageDef.ModuleSource.Printer.print out.code.module_

inductive Error where
  | syntax (message : String)
  | evaluation (reason : EvaluationMachineLowering.Refusal)
  | guestHead (rule : String)
  | dispatch (reason : AuthoredDispatchMachine.Error)

/-- Read the caller’s evaluation boundary and recover the original module and
strategy, or lower a dispatch declaration to its synthesized evaluator source. -/
def prepared (library : ModuleProgram.Library) (m : Module) (text : String)
    (f : AuthoredDispatchMachine.Interface) (policy : ApplicationPolicy) :
    Except Error (Boundary × Module × String) := do
  match ← (parseSExpr text).mapError .syntax with
  | .expr (.sym "evaluation" :: _) => return (.term,m,text)
  | .expr (.sym "dispatch" :: _) =>
    let d ← (AuthoredDispatchMachine.derive library m text f policy).mapError .dispatch
    return (.dispatch d,d.module_,d.strategy)
  | _ => throw (.syntax "expected evaluation or dispatch")

def compile (library : ModuleProgram.Library) (m : Module) (text : String) (supply : List String)
    (interface : AuthoredDispatchMachine.Interface := {}) (policy : ApplicationPolicy := .nominal) :
    Except Error Output := do
  let (boundary,source,strategy) ← prepared library m text interface policy
  let search ← (Control.AuthoredEvaluation.RecursiveSearch.readModule library source strategy policy).mapError
    (fun err => .evaluation (.source err))
  let code ← (RecursiveGuestLowering.emit search).mapError fun
    | .unguardedGuestRule rule => .guestHead rule
    | .emission failure => .evaluation failure
  match read : ModuleProgram.read [] code.module_ with
  | .error e => throw (.evaluation (.compiler (.source e)))
  | .ok entry =>
    let installed ← (install entry (.base code.sort) supply).mapError (fun e => .evaluation (.compiler e))
    return ⟨boundary,code,supply,entry,read,installed⟩

theorem compiled_target (out : Output) :
    Certifies out.installed.backend out.entry (.base out.code.sort) out.names out.target :=
  out.installed.evidence

theorem Output.moded (out : Output) : ∀ c ∈ out.target.clauses, Uniform.DemandTransformation.Moded c := by
  have original := DerivedEvaluator.compiled_target out
  cases b : out.installed.backend with
  | uniform =>
    have standard : ModuleProgram.compileAt [] out.code.module_ (.base out.code.sort) out.names = .ok out.target := by
      simpa only [ModuleProgram.compileAt,out.read,b,DerivedEvaluator.Certifies] using original
    exact (Uniform.EquationRules.clausesOf_spec (((ModuleProgram.compileAt_iff ..).mp standard).2.2)).2.2.2
  | forwardDeclarations =>
    have direct : Uniform.DeclaredRewriteRules.compileAt? out.entry (.base out.code.sort) = some out.target := by
      simpa only [b,DerivedEvaluator.Certifies] using original
    exact Uniform.DeclaredRewriteRules.moded (Uniform.DeclaredRewriteRules.compileAt_spec direct).2

protected theorem bind_output {A B E : Type} {v : Except E A} {k : A → Except E B} {y : B} :
    (v >>= k) = .ok y ↔ ∃ x, v = .ok x ∧ k x = .ok y := by
  cases v <;> simp [bind,Except.bind]
open Mettapedia.GSLT.Compilation.DerivedEvaluator (bind_output)

/-- At the public dispatch port, the retained guest is the selected original
presentation and the arm order and effect mode are exactly the written ones. -/
theorem dispatch_origin {library : ModuleProgram.Library} {m : Module} {text : String} {supply : List String}
    {f : AuthoredDispatchMachine.Interface} {policy : ApplicationPolicy} {out : Output}
    (returned : compile library m text supply f policy = .ok out) {d : AuthoredDispatchMachine.Derived}
    (port : out.boundary = .dispatch d) :
    AuthoredDispatchMachine.Written text d.declaration ∧
      LanguageDef.ModuleSource.elaborate library m policy = .ok d.guest ∧ d.interface = f := by
  unfold compile at returned
  obtain ⟨⟨b,src,st⟩,prep,h⟩ := bind_output.mp returned
  dsimp only at h
  obtain ⟨_,_,h⟩ := bind_output.mp h
  obtain ⟨code,_,h⟩ := bind_output.mp h
  split at h
  · contradiction
  · obtain ⟨_,_,finished⟩ := bind_output.mp h
    obtain rfl := Except.ok.inj finished
    change b = .dispatch d at port
    subst b
    unfold prepared at prep
    obtain ⟨ast,_,branches⟩ := bind_output.mp prep
    split at branches
    · cases Except.ok.inj branches
    · obtain ⟨real,derived,last⟩ := bind_output.mp branches
      have ports := congrArg Prod.fst (Except.ok.inj last)
      change Boundary.dispatch real = .dispatch d at ports
      obtain rfl := Boundary.dispatch.inj ports
      cases deriv : AuthoredDispatchMachine.derive library m text f policy with
      | error e => simp [deriv,Except.mapError] at derived
      | ok actual =>
        simp only [deriv,Except.mapError,Except.ok.injEq] at derived
        subst actual
        exact AuthoredDispatchMachine.derive_reads deriv
    · contradiction

/-- A printed module can recover a binding declaration from its binder names.
Compare the executable presentations after reading both, including declarations
and relation signatures. Display names can differ. -/
def samePresentation (a b : ModuleProgram.Entry) : Bool :=
  decide (a.language.eraseBinderMetadata = b.language.eraseBinderMetadata ∧ a.signatures = b.signatures)

/-- The selected backend can certify the identical ordered clause list on
the reread entry. For the directional backend this includes its renaming
service and excludes a converse rule. -/
theorem recompiled (out : Output) (reread : ModuleProgram.Entry)
    (same : samePresentation reread out.entry = true) :
    Certifies out.installed.backend reread (.base out.code.sort) out.names ⟨reread,out.target.clauses⟩ := by
  obtain ⟨lang,sigs⟩ := of_decide_eq_true same
  have original := compiled_target out
  cases b : out.installed.backend <;> rw [b] at original
  · have compiled : ModuleProgram.compileAt [] out.code.module_ (.base out.code.sort) out.names = .ok out.target := by
      simpa only [ModuleProgram.compileAt,out.read,Certifies] using original
    obtain ⟨read,checks,clauses⟩ := (ModuleProgram.compileAt_iff ..).mp compiled
    have entryEq := Except.ok.inj (read.symm.trans out.read)
    rw [entryEq] at checks clauses
    change reread.compileAt (.base out.code.sort) out.names = .ok ⟨reread,out.target.clauses⟩
    simp only [Uniform.CompiledGSLT.checks,Bool.and_eq_true] at checks
    simp [ModuleProgram.Entry.compileAt,lang,sigs,checks.1,checks.2,clauses]
  · change Uniform.DeclaredRewriteRules.compileAt? reread (.base out.code.sort) = _
    change Uniform.DeclaredRewriteRules.compileAt? out.entry (.base out.code.sort) = some out.target at original
    dsimp only [Uniform.DeclaredRewriteRules.compileAt?] at original ⊢
    rw [lang]
    split at original
    · rename_i h
      simp only [h,↓reduceIte]
      obtain ⟨cl,found,equal⟩ := Option.map_eq_some_iff.mp original
      rw [found]
      exact congrArg some (congrArg (fun t : ModuleProgram.Output (.base out.code.sort) =>
        (⟨reread,t.clauses⟩ : ModuleProgram.Output (.base out.code.sort))) equal)
    · contradiction

end Mettapedia.GSLT.Compilation.DerivedEvaluator
