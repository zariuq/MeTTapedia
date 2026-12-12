module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGuardExecution

/-! # The physical beta discriminator, debit and pending row

The root instruction checks the function selected by the guest rewrite.
A zero allowance publishes the uncontracted redex. The positive transfer
joins an answer to the very same subject, debits one, keeps the current
stack and prepends the original subject to the history.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.RootExecution
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Publication (Cmd form isControl)
open PortRules (str cons state)
open Payload (publicObject)
open SetExecution (Instruction Firing)
open Frames (substitute substitute_form)
open Control.Sestoft
open Threads (Chain)
open SestoftAgreement (names)

def request (m t k fuel history : Atom) := form "w-contract" [m,t,k,fuel,history]
def answer (t v : Atom) := form "answer" [.symbol "w-guest",t,v]
def ask (t : Atom) := form "demand" [.symbol "w-guest",t]
def eval (m t k fuel history : Atom) := form "w-eval" [m,t,k,fuel,history]

def rootCommand (s : Bool) (r : String → Atom) : Cmd :=
  let f := r (if s then "second" else "first")
  let t := PortRules.object "App" [r "first",r "second"]
  let m := r "mode"
  let rest := r "rest"
  let k := r "stack"
  let fuel := r "fuel"
  let history := r "history"
  .transfer "words.try" [state m t (cons (.symbol "root") rest) k fuel history]
    (Guards.test f (str "Lam") (str "when") (request m t k fuel history) (state m t rest k fuel history))

private theorem root_template (s : Bool) : (rootCommand s Atom.var).syntax = Protocol.tryRule (names s) :=
  by cases s <;> rfl

theorem root_ground (s : Bool) (σ : String → Atom) :
    substitute σ (Protocol.tryRule (names s)) = (rootCommand s σ).syntax := by
  rw [←root_template]
  cases s <;> simp [rootCommand,Cmd.syntax,Guards.test,request,state,cons,PortRules.object,PortRules.cells,str,Frames.substitute]

/-- Three primitive firings: select the function, compare its head, and
apply the positive polarity. The physical layout is allowed to be reversed. -/
theorem select {p layout text} (image : Frames.Inspected p (names layout) text) {f : Pattern} (well : Term layout f) (a : Pattern)
    (mode : String) (rest : Control.LocalStrategy.Word) (k : Atom) (ground : isGroundAtom k = true)
    (fuel : Nat) (hist : List Pattern) (aux : Nat → Set Atom) (j : Nat) :
    let t := publicObject (app layout f a)
    let tail := Sites.word mode rest
    let run ops := state (str mode) t ops k (Payload.nat fuel) (Sites.log hist)
    let yes := request (str mode) t k (Payload.nat fuel) (Sites.log hist)
    let no := run tail
    ∃ commands, Chain image.rows aux j (run (cons (.symbol "root") tail)) commands (j+3)
      (if p.interface.hasHead f "Lam" then yes else no) := by
  intro t tail run yes no
  let σ : String → Atom
    | "first" => publicObject (if layout then a else f)
    | "second" => publicObject (if layout then f else a)
    | "mode" => str mode | "rest" => tail | "stack" => k | "fuel" => Payload.nat fuel
    | _ => Sites.log hist
  let src := run (cons (.symbol "root") tail)
  let probe := Guards.test (publicObject f) (str "Lam") (str "when") yes no
  have equation : (rootCommand layout σ).syntax = (Cmd.transfer "words.try" [src] probe).syntax := by
    cases layout <;> simp [src,probe,run,yes,no,t,app,rootCommand,σ]
  have ready : isGroundAtom (Cmd.transfer "words.try" [src] probe).syntax = true := by
    simp [Cmd.syntax,src,probe,Guards.test,yes,no,run,state,request,cons,t,tail,ground]
  have edge := Guards.fire_static image (template := Protocol.tryRule (names layout)) (.inr rfl)
    ⟨σ,(root_ground layout σ).trans equation⟩ ready (Instruction.transfer "words.try" [src] probe)
  have first := Guards.append_one (Chain.start (aux := aux) j src rfl) edge rfl rfl
  obtain ⟨subject,obj,head⟩ := Guards.subject_of_term (p := p) well
  obtain ⟨_,_,test⟩ := Guards.resolve image subject "Lam" true yes no (by rw [obj]; simp)
    (by simp [yes,request,t,ground]) (by simp [no,run,state,t,tail,ground]) rfl rfl aux (j+1)
  simp only [obj,head] at test
  exact ⟨_,first.append test⟩

def debit (r : String → Atom) : Cmd :=
  let m := r "mode"
  let t := r "subject"
  let k := r "stack"
  let f := r "fuel"
  let w := r "history"
  let u := r "reduct"
  .transfer "words.contract" [request m t k (form "s" [f]) w,answer t u] (eval m u k f (cons t w))

private theorem debit_coded : (debit Atom.var).syntax ∈ Protocol.rules := by decide
theorem debit_ground (σ : String → Atom) : substitute σ (debit Atom.var).syntax = (debit σ).syntax := by
  simp [debit,Cmd.syntax,request,answer,eval,cons]

/-- Characterization of the full two-read instruction. A reply with a
different subject cannot supply the joined answer even when its value is
identical. Arbitrary ground atoms are allowed in the machine registers. -/
theorem commit_iff {p n text} (image : Frames.Inspected p n text) (m t k fuel hist t' u out : Atom) :
    let inputs := [request m t k (form "s" [fuel]) hist,answer t' u]
    let cmd := (Cmd.transfer "words.contract" inputs out).syntax
    (∃ f : Firing image.rows, f.command = cmd ∧ f.reads = inputs ∧ f.made = out) ↔
      t' = t ∧ out = eval m u k fuel (cons t hist) ∧ isGroundAtom cmd = true := by
  intro inputs cmd
  obtain ⟨generated,built,_⟩ := (Frames.checkComplete_iff ..).mp image.complete
  have installed : (debit Atom.var).syntax ∈ generated := by
    cases guest : Guest.Wire.rules n with
    | none => simp [Frames.completeProgram,guest,bind,Option.bind] at built
    | some extra =>
      obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,guest,bind,Option.bind,pure] using built)
      simp [debit_coded]
  constructor
  · rintro ⟨f,eq,_,_⟩
    obtain ⟨σ,same⟩ := (image.named_instance built installed (key := "words.contract")
      (fun σ => by rw [debit_ground]; rfl) (cmd := cmd) rfl).mp (eq ▸ f.present)
    rw [debit_ground] at same
    simp only [cmd,inputs,debit,Cmd.syntax,request,answer,eval,cons,form,Atom.expression.injEq,
      List.cons.injEq,true_and,and_true] at same
    exact ⟨by grind,by grind [eval,cons,form],eq ▸ f.ground⟩
  · rintro ⟨rfl,rfl,good⟩
    let σ : String → Atom
      | "mode" => m | "subject" => t' | "stack" => k | "fuel" => fuel | "history" => hist | _ => u
    exact Guards.fire_static image (.inl debit_coded) ⟨σ,debit_ground σ⟩ good (.transfer _ _ _)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.RootExecution
