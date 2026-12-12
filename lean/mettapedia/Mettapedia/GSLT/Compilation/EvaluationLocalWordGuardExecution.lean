module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordCallReturn

/-! # Physical head tests and selection of a saved continuation

An application compares its actual head with the requested constructor.
A free or bound variable misses. The second raw firing interprets the
declared polarity and releases exactly the chosen continuation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guards
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Publication (Cmd form isControl)
open Frames (substitute substitute_form)
open PortRules (str)
open SetExecution (Firing Instruction)
open Threads (Chain)
open Payload (publicObject)

def bit (b : Bool) : Atom := .symbol (if b then "yes" else "no")
def polarity (b : Bool) := str (if b then "when" else "unless")
def test (subject target pol on off : Atom) := form "w-test" [subject,target,pol,on,off]
def choice (hit : Bool) (pol on off : Atom) := form "w-choice" [bit hit,pol,on,off]

inductive TestCase where | equal | different | free | bound

def compareRow (c : TestCase) (r : String → Atom) : Cmd :=
  let check (v h : Atom) := test v h (r "polarity") (r "on") (r "off")
  let branch (b : Bool) := choice b (r "polarity") (r "on") (r "off")
  let obj := form "ap" [r "head",r "args"]
  match c with
  | .equal => .transfer "words.test.y" [check obj (r "head")] (branch true)
  | .different => .apart "words.test.n" [check obj (r "other")] (branch false) (r "head") (r "other")
  | .free => .transfer "words.test.free" [check (form "fv" [r "name"]) (r "head")] (branch false)
  | .bound => .transfer "words.test.bound" [check (form "bv" [r "index"]) (r "head")] (branch false)

def chooseRow (positive hit : Bool) (r : String → Atom) : Cmd :=
  let name := (if positive then "words.when" else "words.unless") ++ (if hit then ".y" else ".n")
  .transfer name [choice hit (polarity positive) (r "on") (r "off")] (if hit = positive then r "on" else r "off")

private theorem compares (c : TestCase) : (compareRow c Atom.var).syntax ∈ Protocol.rules := by cases c <;> decide
private theorem chooses (p b : Bool) : (chooseRow p b Atom.var).syntax ∈ Protocol.rules := by cases p <;> cases b <;> decide

theorem cmp_ground (c : TestCase) (σ : String → Atom) :
    substitute σ (compareRow c Atom.var).syntax = (compareRow c σ).syntax := by
  cases c <;> simp [compareRow,Cmd.syntax,test,choice,bit]

theorem choose_ground (b h : Bool) (σ : String → Atom) :
    substitute σ (chooseRow b h Atom.var).syntax = (chooseRow b h σ).syntax := by
  cases b <;> cases h <;> simp [chooseRow,Cmd.syntax,choice,polarity,str,bit,Frames.substitute]

theorem fire_static {p n text} (image : Frames.Inspected p n text) {template command reads y}
    (used : template ∈ Protocol.rules ∨ template = Protocol.tryRule n) (instanced : ∃ σ, substitute σ template = command)
    (ground : isGroundAtom command = true) (instruction : Instruction command reads y) :
    ∃ f : Firing image.rows, f.command = command ∧ f.reads = reads ∧ f.made = y := by
  obtain ⟨code,built,_⟩ := (Frames.checkComplete_iff ..).mp image.complete
  have inside : template ∈ code := by
    cases guest : Guest.Wire.rules n with
    | none => simp [Frames.completeProgram,guest,bind,Option.bind] at built
    | some extra =>
      obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,guest,bind,Option.bind,pure] using built)
      rcases used with mem | rfl <;> simp_all
  exact ⟨⟨command,(image.instances built command).mpr ⟨template,inside,instanced⟩,ground,reads,y,instruction⟩,rfl,rfl,rfl⟩

theorem append_one {code aux k origin history j x y command}
    (path : Chain code aux k origin history j x) (real : ∃ f : Firing code, f.command = command ∧ f.reads = [x] ∧ f.made = y)
    (input : isControl x = true) (output : isControl y = true) : Chain code aux k origin (command :: history) (j+1) y := by
  obtain ⟨f,cmd,reads,made⟩ := real
  have path' := Chain.fire path f (by simp [reads,input])
    (by intro a member; rw [reads] at member; obtain rfl := List.mem_singleton.mp member; simp [input]) (made ▸ output)
  rwa [cmd,made] at path'

private theorem release {p n text} (image : Frames.Inspected p n text) (positive hit : Bool) (on off : Atom)
    (gon : isGroundAtom on = true) (goff : isGroundAtom off = true) (con : isControl on = true) (coff : isControl off = true)
    {aux k origin history j} (path : Chain image.rows aux k origin history j (choice hit (polarity positive) on off)) :
    ∃ command, Chain image.rows aux k origin (command :: history) (j+1) (if hit = positive then on else off) := by
  let σ : String → Atom := fun s => if s = "on" then on else off
  let cmd := (chooseRow positive hit σ).syntax
  refine ⟨cmd,append_one path (fire_static image (.inl (chooses positive hit)) ⟨σ,choose_ground ..⟩ ?_ ?_) rfl ?_⟩
  · cases positive <;> cases hit <;> simp [cmd,chooseRow,Cmd.syntax,choice,polarity,bit,σ,gon,goff]
  · cases positive <;> cases hit <;> exact .transfer _ _ _
  · split <;> assumption

inductive Subject where
  | app (head : String) (arguments : Atom)
  | free (name : String)
  | bound (index : Nat)

def Subject.atom : Subject → Atom
  | .app h xs => form "ap" [str h,xs]
  | .free name => form "fv" [str name]
  | .bound index => form "bv" [Payload.nat index]

def Subject.hit (h : String) : Subject → Bool
  | .app c _ => c == h
  | _ => false

private theorem compare {p n text} (image : Frames.Inspected p n text) (s : Subject) (h : String)
    (pol on off : Atom) (ground : isGroundAtom s.atom = true)
    (gp : isGroundAtom pol = true) (ga : isGroundAtom on = true) (gb : isGroundAtom off = true) :
    ∃ f : Firing image.rows, f.reads = [test s.atom (str h) pol on off] ∧ f.made = choice (s.hit h) pol on off := by
  let σ (head args name index : Atom) : String → Atom
    | "head" => head | "args" => args | "name" => name | "index" => index | "other" => str h
    | "polarity" => pol | "on" => on | _ => off
  have fact {c : TestCase} (a : String → Atom) {x y}
      (typed : isGroundAtom (compareRow c a).syntax = true) (cmd : Instruction (compareRow c a).syntax [x] y) :
      ∃ f : Firing image.rows, f.reads = [x] ∧ f.made = y := by
    obtain ⟨f,_,yes,out⟩ := fire_static image (.inl (compares c)) ⟨a,cmp_ground ..⟩ typed cmd
    exact ⟨f,yes,out⟩
  cases s with
  | free name =>
    apply fact (c := .free) (σ (str h) off (str name) off)
    · simp [compareRow,Cmd.syntax,test,choice,bit,σ,gp,ga,gb]
    · exact .transfer _ _ _
  | bound index =>
    apply fact (c := .bound) (σ (str h) off off (Payload.nat index))
    · simp [compareRow,Cmd.syntax,test,choice,bit,σ,gp,ga,gb]
    · exact .transfer _ _ _
  | app head args =>
    have argsGround : isGroundAtom args = true := by simpa [Subject.atom] using ground
    by_cases same : head = h
    · subst head
      simp only [Subject.hit,beq_self_eq_true]
      apply fact (c := .equal) (σ (str h) args off off)
      · simp [compareRow,Cmd.syntax,test,choice,bit,σ,gp,ga,gb,argsGround]
      · exact .transfer _ _ _
    · have apart : str head ≠ str h := by simpa [str] using same
      simp only [Subject.hit,beq_eq_false_iff_ne.mpr same]
      apply fact (c := .different) (σ (str head) args off off)
      · simp [compareRow,Cmd.syntax,test,choice,bit,σ,gp,ga,gb,argsGround]
      · exact .apart _ _ _ _ _ apart

/-- Two concrete synchronous rounds test the physical payload and release
the correct continuation for either polarity. No auxiliary calls are needed. -/
theorem resolve {p n text} (image : Frames.Inspected p n text) (s : Subject) (h : String) (positive : Bool)
    (on off : Atom) (gt : isGroundAtom s.atom = true) (ga : isGroundAtom on = true) (gb : isGroundAtom off = true)
    (ca : isControl on = true) (cb : isControl off = true) (aux : Nat → Set Atom) (j : Nat) :
    ∃ testCommand chooseCommand, Chain image.rows aux j (test s.atom (str h) (polarity positive) on off)
      [chooseCommand,testCommand] (j+2) (if s.hit h = positive then on else off) := by
  obtain ⟨f,reads,made⟩ := compare image s h (polarity positive) on off gt (by cases positive <;> rfl) ga gb
  have start := Chain.start (code := image.rows) (aux := aux) j (test s.atom (str h) (polarity positive) on off) rfl
  have observed := append_one start (command := f.command) ⟨f,rfl,reads,made⟩ rfl (show isControl (choice (s.hit h) (polarity positive) on off) = true from rfl)
  obtain ⟨released,path⟩ := release image positive (s.hit h) on off ga gb ca cb observed
  exact ⟨_,released,path⟩

theorem subject_of_term {p : Program} {s t} (well : Control.Sestoft.Term s t) :
    ∃ subject : Subject, subject.atom = publicObject t ∧ ∀ h, subject.hit h = p.interface.hasHead t h := by
  cases well with
  | free x => exact ⟨.free x,rfl,fun _ => rfl⟩
  | bound i => exact ⟨.bound i,rfl,fun _ => rfl⟩
  | ok => exact ⟨.app "Ok" (.symbol "nil"),rfl,fun _ => rfl⟩
  | @abs b d _ =>
    exact ⟨.app "Lam" (Payload.args [.lambda none b.eraseBinderMetadata]),rfl,fun _ => rfl⟩
  | @apply f a _ _ =>
    cases s
    · exact ⟨.app "App" (Payload.args [f.eraseBinderMetadata,a.eraseBinderMetadata]),rfl,fun _ => rfl⟩
    · exact ⟨.app "App" (Payload.args [a.eraseBinderMetadata,f.eraseBinderMetadata]),rfl,fun _ => rfl⟩

/-- A source sibling test takes three actual single-control firings, including
the constructor-specific field selection. Both continuations carry the same
source parent, outer stack, guest budget and entire history. -/
theorem site_guard {p n text layout} (image : Frames.Inspected p n text) (s : Sites.Site p)
    (childTerm : Control.Sestoft.Term layout s.child) (m field h : String) (sub : Option String)
    (positive : Bool) (rest : Control.LocalStrategy.Word) (stack : Atom) (ground : isGroundAtom stack = true)
    (fuel : Nat) (hist : List Pattern) (aux : Nat → Set Atom) (j : Nat) :
    let visit := Inventory.instruction m (.field field sub)
    let tail := Sites.word m rest
    let run ops := PortRules.state (str m) (publicObject s.parent) ops stack (Payload.nat fuel) (Sites.log hist)
    let guard := form "w-guard" [polarity positive,str s.key,str h,visit]
    ∃ commands, Chain image.rows aux j (run (PortRules.cons guard tail)) commands (j+3)
      (if p.interface.hasHead s.child h = positive then run (PortRules.cons visit tail) else run tail) := by
  intro visit tail run guard
  let on := run (PortRules.cons visit tail)
  let off := run tail
  let first := run (PortRules.cons guard tail)
  let probe := test (publicObject s.child) (str h) (polarity positive) on off
  have issued := (Sites.Site.guard_iff image s m field h sub positive rest stack ground fuel hist probe).mpr rfl
  have one := Threads.frame_step (Chain.start (aux := aux) j first rfl) issued rfl rfl
  obtain ⟨subject,code,head⟩ := subject_of_term (p := p) childTerm
  have visitGround : isGroundAtom visit = true := rfl
  have gn : isGroundAtom on = true := by simp [on,run,PortRules.state,PortRules.cons,visitGround,tail,ground]
  have gf : isGroundAtom off = true := by simp [off,run,PortRules.state,tail,ground]
  obtain ⟨_,_,remainder⟩ := resolve image subject h positive on off (by rw [code]; simp) gn gf rfl rfl aux (j+1)
  rw [code,head] at remainder
  exact ⟨_,one.append remainder⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guards
