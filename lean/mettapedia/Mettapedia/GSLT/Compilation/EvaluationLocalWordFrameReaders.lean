module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordControlOutputs
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSiteUniqueness

/-! # Exhaustive readers of running and returning native states

A running row can be stepped by the root discriminator, a constructor
port, the completed-word rule or the nonapplication root miss. A return
is either popped by its own port or published at the empty stack.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.ControlReaders
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule Pattern)
open Publication (form Cmd)
open Frames (substitute)
open SetExecution (Firing)
open NativeControl (administrative Admin)
open PortRules (Action Operates frame str state)
open RootExecution (rootCommand)

inductive FrameState where | run | ret

def FrameState.key : FrameState → String
  | .run => "w-run" | .ret => "w-ret"

def FrameState.admin : FrameState → List Admin
  | .run => [.finish,.skip]
  | .ret => [.publish]

inductive FrameReader (p : Program) (s : Bool) (tag : FrameState) (x cmd : Atom) (reads : List Atom) (out : Atom) : Prop where
  | port {g : GrammarRule} (ordinal : Nat) (i : Fin g.params.length) (a : Action) (registered : p.presentation.terms[ordinal]? = some g)
      (named : cmd = PortRules.transfer (a.label ordinal i.val) (x,out)) (unary : reads = [x]) (move : Operates g i a x out) :
      FrameReader p s tag x cmd reads out
  | admin (a : Admin) (σ : String → Atom) (listed : a ∈ tag.admin) (named : cmd = (administrative a σ).syntax)
      (inputs : reads = (administrative a σ).reads) (made : out = (administrative a σ).output) (guarded : CmdAllowed (administrative a σ)) :
      FrameReader p s tag x cmd reads out
  | root (σ : String → Atom) (running : tag = .run) (named : cmd = (rootCommand s σ).syntax)
      (inputs : reads = (rootCommand s σ).reads) (made : out = (rootCommand s σ).output) : FrameReader p s tag x cmd reads out

theorem frame_reader {mode text} (image : Frames.CheckedReading mode text) (tag : FrameState) (args : List Atom)
    (f : Firing image.installed.rows) (hit : form tag.key args ∈ f.reads) :
    FrameReader image.source.program image.functionLast tag (form tag.key args) f.command f.reads f.made := by
  obtain ⟨code,built,_⟩ := (Frames.checkComplete_iff ..).mp image.installed.complete
  obtain ⟨r,member,σ,eq⟩ := (image.installed.instances built f.command).mp f.present
  have step := eq.symm ▸ f.instruction
  have used := template_reads σ step hit
  have library (s : Bool) : (Guest.Wire.rules (SestoftAgreement.names s)).any (fun rs => rs.all fun rel => !(readsTag tag.key rel)) = true := by
    cases s <;> cases tag <;> decide_cbv
  obtain ⟨guest,written,no⟩ := (Option.any_eq_true ..).mp (library image.functionLast)
  obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,written,bind,Option.bind,pure] using built)
  simp only [List.mem_append,List.mem_singleton] at member
  rcases member with (((((rfl | plan) | field) | fixed) | rfl) | other)
  · contradiction
  · obtain ⟨e,_,found⟩ := List.mem_flatMap.mp plan
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp found
    contradiction
  · obtain ⟨⟨g,i⟩,number,ops⟩ := List.mem_flatMap.mp field
    obtain ⟨j,_,actions⟩ := List.mem_flatMap.mp ops
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp actions
    have declared := List.mk_mem_zipIdx_iff_getElem?.mp number
    let pair := PortRules.inputsOutputs a g j (PortRules.registers σ)
    have grounding := PortRules.ground_schema a g i j σ
    rw [grounding] at step eq
    obtain ⟨xs,y,_⟩ := instruction (c := .transfer (a.label i j.val) [pair.1] pair.2) step
    change [pair.1] = f.reads at xs
    change pair.2 = f.made at y
    obtain input := List.mem_singleton.mp (xs.symm ▸ hit)
    have output := (PortRules.schema_iff a g i j pair.1 pair.2).mp ⟨σ,grounding⟩
    have named : f.command = PortRules.transfer (a.label i j.val) (pair.1,pair.2) := eq.symm
    exact .port i j a declared (by simpa only [input,←y] using named) (by simpa only [input] using xs.symm)
      (by simpa only [input,←y] using output)
  · have all : Protocol.rules.filter (readsTag tag.key) = tag.admin.map (fun op => (administrative op Atom.var).syntax) := by
      cases tag <;> decide_cbv
    obtain ⟨a,listed,rfl⟩ := List.mem_map.mp (all ▸ List.mem_filter.mpr ⟨fixed,used⟩)
    rw [NativeControl.admin_ground] at step eq
    obtain ⟨ins,out,ok⟩ := instruction step
    exact .admin a σ listed eq.symm ins.symm out.symm ok
  · cases tag with
    | ret =>
      have disabled : readsTag FrameState.ret.key (Protocol.tryRule (SestoftAgreement.names image.functionLast)) = false := by cases image.functionLast <;> rfl
      rw [disabled] at used; contradiction
    | run =>
      rw [RootExecution.root_ground] at step eq
      obtain ⟨ins,out,_⟩ := instruction step
      exact .root σ rfl eq.symm ins.symm out.symm
  · have disabled := List.all_eq_true.mp no _ other
    rw [used] at disabled; contradiction

private def isPortInput : Atom → Bool
  | .expression [.symbol "w-run",_,_,.expression [.symbol "cell",.expression (.symbol key :: _),_],_,_,_] =>
      key == "visit" || key == "w-guard"
  | .expression [.symbol "w-ret",_,.expression (.symbol "w-frame" :: _),_,_] => true
  | _ => false

private theorem port_view {g i a x y} (step : Operates g i a x y) :
    isPortInput x = true ∧ ∃ (tag : FrameState) (args : List Atom), x = form tag.key args := by
  cases step with
  | push => exact ⟨rfl,.run,_,rfl⟩
  | pop => exact ⟨rfl,.ret,_,rfl⟩
  | guardField => exact ⟨rfl,.run,_,rfl⟩

private theorem admin_apart {tag : FrameState} {op : Admin} (member : op ∈ tag.admin) (σ : String → Atom) :
    (administrative op σ).reads.any isPortInput = false := by
  cases tag with
  | run =>
    rcases (by simpa [FrameState.admin] using member : op = _ ∨ op = _) with rfl | rfl <;> rfl
  | ret => obtain rfl := List.mem_singleton.mp member; rfl

/-- An arbitrary firing that reads a legitimate frame instruction gives
the same output as the named source operation, including when another
constructor or field has a rule in the same store. -/
theorem frame_output {mode text} (image : Frames.CheckedReading mode text) (site : Sites.Site image.source.program)
    {a x y} (intended : Operates site.grammar site.slot a x y) (f : Firing image.installed.rows) (hit : x ∈ f.reads) :
    f.made = y := by
  obtain ⟨port,tag,args,rfl⟩ := port_view intended
  have somePort := List.any_eq_true.mpr ⟨_,hit,port⟩
  cases frame_reader image tag args f hit with
  | port _ _ _ registered _ _ actual => exact (site.unique_operation intended (List.mem_of_getElem? registered) actual).2
  | admin op σ listed _ inputs _ _ =>
    rw [inputs,admin_apart listed] at somePort; contradiction
  | root σ _ _ inputs _ =>
    have none : (rootCommand image.functionLast σ).reads.any isPortInput = false := by cases image.functionLast <;> rfl
    rw [inputs,none] at somePort; contradiction

theorem outer_return {mode text} (image : Frames.CheckedReading mode text) (v fuel hist : Atom)
    (f : Firing image.installed.rows) (hit : NativeControl.ret v (.symbol "halt") fuel hist ∈ f.reads) :
    f.made = NativeControl.doneRow v hist := by
  cases frame_reader image .ret _ f hit with
  | port _ _ _ _ _ _ actual =>
    have port := (port_view actual).1
    contradiction
  | admin op σ listed _ inputs out _ =>
    obtain rfl : op = .publish := List.mem_singleton.mp listed
    rw [inputs] at hit
    have eq := List.mem_singleton.mp hit
    change NativeControl.ret v (.symbol "halt") fuel hist = NativeControl.ret (σ "subject") (.symbol "halt") (σ "fuel") (σ "history") at eq
    obtain ⟨term,_,past⟩ := (by simpa [NativeControl.ret,form] using eq : v = _ ∧ fuel = _ ∧ hist = _)
    change f.made = NativeControl.doneRow (σ "subject") (σ "history") at out
    rwa [←term,←past] at out
  | root _ running => contradiction

theorem empty_output {mode text} (image : Frames.CheckedReading mode text) (m t k fuel hist : Atom)
    (f : Firing image.installed.rows) (hit : state m t (.symbol "nil") k fuel hist ∈ f.reads) :
    f.made = NativeControl.ret t k fuel hist := by
  cases frame_reader image .run _ f hit with
  | port _ _ _ _ _ _ actual =>
    have port := (port_view actual).1
    contradiction
  | admin op σ listed _ inputs made _ =>
    rw [inputs] at hit
    rcases (by simpa [FrameState.admin] using listed : op = _ ∨ op = _) with rfl | rfl
    · have eq := List.mem_singleton.mp hit
      change state m t (.symbol "nil") k fuel hist = state _ _ (.symbol "nil") _ _ _ at eq
      obtain ⟨_,rfl,rfl,rfl,rfl⟩ := (by simpa [state,form] using eq :
        m = σ "mode" ∧ t = σ "subject" ∧ k = σ "stack" ∧ fuel = σ "fuel" ∧ hist = σ "history")
      exact made
    · simp [administrative,Cmd.reads,state,PortRules.cons,form] at hit
  | root σ _ _ inputs _ =>
    rw [inputs] at hit
    have eq := List.mem_singleton.mp hit
    simp [state,PortRules.cons,form] at eq

private theorem skipped {mode text} (image : Frames.CheckedReading mode text) (loaded : Pattern) (budget j : Nat)
    (f : Firing image.installed.rows) (σ : String → Atom) (reads : f.reads = (administrative .skip σ).reads)
    (ready : (↑(SetExecution.consequence f).read : Set Atom) ⊆ SetExecution.rounds (SetExecution.consequence (code := image.installed.rows))
      {RootExecution.eval (str mode.key) (Payload.publicObject loaded) (.symbol "halt") (Payload.nat budget) (.symbol "nil")} j)
    (diff : CmdAllowed (administrative .skip σ)) : σ "head" ≠ str "App" := by
  have data := DataOrigin.live_beta image loaded budget j (σ "app") (σ "lam") (ready (by
    change _ ∈ f.reads.toFinset; rw [reads]; exact List.mem_toFinset.mpr List.mem_cons_self))
  exact data.1 ▸ diff

private theorem root_wire (s : Bool) (σ : String → Atom) (m fn arg tail k fuel hist : Atom) :
    let t := PortRules.object "App" (if s then [arg,fn] else [fn,arg])
    state m t (PortRules.cons (.symbol "root") tail) k fuel hist ∈ (rootCommand s σ).reads →
    (rootCommand s σ).output = Guards.test fn (str "Lam") (str "when") (RootExecution.request m t k fuel hist) (state m t tail k fuel hist) := by
  cases s <;> intro t hit
  all_goals
    have eq := List.mem_singleton.mp hit
    simp [t,state,PortRules.object,PortRules.cells,PortRules.cons,form] at eq
    rcases eq with ⟨rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    rfl

/-- All firings reading an application's root attempt inspect its actual
function slot. The live declaration excludes a simultaneous root miss. -/
theorem application_root {mode text} (image : Frames.CheckedReading mode text) (loaded : Pattern) (budget j : Nat)
    (m fn arg tail k fuel hist : Atom) (f : Firing image.installed.rows) :
    let t := PortRules.object "App" (if image.functionLast then [arg,fn] else [fn,arg])
    let from_ := state m t (PortRules.cons (.symbol "root") tail) k fuel hist
    from_ ∈ f.reads →
    (↑(SetExecution.consequence f).read : Set Atom) ⊆ SetExecution.rounds (SetExecution.consequence (code := image.installed.rows))
      {RootExecution.eval (str mode.key) (Payload.publicObject loaded) (.symbol "halt") (Payload.nat budget) (.symbol "nil")} j →
    f.made = Guards.test fn (str "Lam") (str "when") (RootExecution.request m t k fuel hist) (state m t tail k fuel hist) := by
  intro t from_ hit available
  cases frame_reader image .run _ f hit with
  | port _ _ _ _ _ _ actual =>
    have port := (port_view actual).1
    contradiction
  | admin op σ listed _ inputs _ checked =>
    rcases (by simpa [FrameState.admin] using listed : op = _ ∨ op = _) with rfl | rfl
    · rw [inputs] at hit; simp [administrative,Cmd.reads,from_,state,PortRules.cons,form] at hit
    · have no := skipped image loaded budget j f σ inputs available checked
      rw [inputs] at hit
      simp [administrative,Cmd.reads,from_,t,state,PortRules.object,PortRules.cons,form] at hit
      exact False.elim (no hit.2.1.1.symm)
  | root σ _ _ inputs made =>
    exact made.trans (root_wire image.functionLast σ m fn arg tail k fuel hist (inputs ▸ hit))

/-- The nonapplication root miss advances the instruction suffix and keeps
the exact same object and registers. -/
theorem other_root {mode text} (image : Frames.CheckedReading mode text) (m args tail k fuel hist : Atom)
    (head : String) (different : head ≠ "App") (f : Firing image.installed.rows) :
    let t := form "ap" [str head,args]
    state m t (PortRules.cons (.symbol "root") tail) k fuel hist ∈ f.reads →
      f.made = state m t tail k fuel hist := by
  intro t hit
  cases frame_reader image .run _ f hit with
  | port _ _ _ _ _ _ actual =>
    have port := (port_view actual).1
    contradiction
  | admin op σ listed _ inputs made _ =>
    rw [inputs] at hit
    rcases (by simpa [FrameState.admin] using listed : op = _ ∨ op = _) with rfl | rfl
    · simp [administrative,Cmd.reads,state,PortRules.cons,form] at hit
    · simp [administrative,Cmd.reads,t,state,PortRules.cons,form] at hit
      obtain ⟨rfl,⟨key,rfl⟩,rfl,rfl,rfl,rfl⟩ := hit
      change f.made = state _ (form "ap" [σ "head",_]) _ _ _ _ at made
      rw [←key] at made
      exact made
  | root σ _ _ inputs _ =>
    rw [inputs] at hit; have eq := List.mem_singleton.mp hit
    simp [t,state,PortRules.object,PortRules.cons,str,form,different] at eq

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.ControlReaders
