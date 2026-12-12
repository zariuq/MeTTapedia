module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPlanKeys

/-! # Exhaustive readers of six native control states

The head of an actual read of a grounded firing must be admitted by its
template. For each of the six states below the complete emitted program
has a fixed list of possible reader instructions. The two published
states have no readers. Frame visits use their separate constructor table.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.ControlReaders
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Publication (form Cmd)
open Frames (substitute substitute_form)
open SetExecution (Firing Instruction)

inductive StateTag where | entry | request | test | choice | done_ | pending
  deriving DecidableEq, Repr

def StateTag.key : StateTag → String
  | .entry => "w-eval" | .request => "w-contract" | .test => "w-test" | .choice => "w-choice"
  | .done_ => "w-done" | .pending => "w-pending"

inductive Op where
  | admin (a : NativeControl.Admin)
  | debit
  | compare (c : Guards.TestCase)
  | choose (positive hit : Bool)

def Op.cmd (op : Op) (σ : String → Atom) : Cmd := match op with
  | .admin a => NativeControl.administrative a σ
  | .debit => RootExecution.debit σ
  | .compare c => Guards.compareRow c σ
  | .choose p b => Guards.chooseRow p b σ

def StateTag.ops : StateTag → List Op
  | .entry => [.admin .enter,.admin .free,.admin .bound]
  | .request => [.admin .exhausted,.admin .ask,.debit]
  | .test => [.compare .equal,.compare .different,.compare .free,.compare .bound]
  | .choice => [.choose true true,.choose true false,.choose false true,.choose false false]
  | .done_ | .pending => []

private theorem cmd_ground (op : Op) (σ : String → Atom) :
    substitute σ (op.cmd Atom.var).syntax = (op.cmd σ).syntax := by
  cases op with
  | admin a => exact NativeControl.admin_ground a σ
  | debit => exact RootExecution.debit_ground σ
  | compare c => exact Guards.cmp_ground c σ
  | choose p b => exact Guards.choose_ground p b σ

def CmdAllowed : Cmd → Prop
  | .apart _ _ _ a b => a ≠ b
  | _ => True

theorem instruction {c : Cmd} {rs out} (step : Instruction c.syntax rs out) :
    c.reads = rs ∧ c.output = out ∧ CmdAllowed c := by
  have observed {command xs y} (s : Instruction command xs y) :
      ∃ cert, Publication.parse command = some cert ∧ cert.reads = xs ∧ cert.output = y ∧ CmdAllowed cert := by
    cases s with
    | plan | beta | transfer => exact ⟨_,rfl,rfl,rfl,True.intro⟩
    | apart _ _ _ _ _ different => exact ⟨_,rfl,rfl,rfl,different⟩
  obtain ⟨c',read,rest⟩ := observed step
  have same : Publication.parse c.syntax = some c := by cases c <;> rfl
  obtain rfl := Option.some.inj (read.symm.trans same)
  exact rest

def mayMatch (tag : String) : Atom → Bool
  | .expression (.symbol k :: _) => k == tag
  | _ => true

def readsTag (tag : String) (r : Atom) : Bool :=
  ((Publication.parse r).map (fun c => c.reads.any (mayMatch tag))).getD true

private theorem may_match {tag a xs} (σ : String → Atom) (matched : substitute σ a = form tag xs) : mayMatch tag a = true := by
  unfold mayMatch; split <;> try rfl
  rename_i h args
  change substitute σ (form h args) = _ at matched
  rw [substitute_form] at matched
  exact beq_iff_eq.mpr (by simpa [form] using (List.cons.inj (Atom.expression.inj matched)).1)

theorem template_reads {tag r rs out args} (σ : String → Atom)
    (step : Instruction (substitute σ r) rs out) (port : form tag args ∈ rs) : readsTag tag r = true := by
  cases c : Publication.parse r with
  | none => simp [readsTag,c]
  | some cmd =>
    rw [Publication.parsed c] at step
    obtain ⟨ins,_⟩ := Publication.ground_ports cmd σ step
    rw [ins] at port
    obtain ⟨a,member,eq⟩ := List.mem_map.mp port
    simpa [readsTag,c] using (List.any_eq_true.mpr ⟨a,member,may_match σ eq⟩ : cmd.reads.any (mayMatch tag) = true)

private theorem templates {p : Program} {s : Bool} {code r} (tag : StateTag)
    (built : Frames.completeProgram p (SestoftAgreement.names s) = some code) (member : r ∈ code) (reads : readsTag tag.key r = true) :
    ∃ op ∈ tag.ops, (op.cmd Atom.var).syntax = r := by
  have library : (Guest.Wire.rules (SestoftAgreement.names s)).any (fun rs => rs.all fun rel => !(readsTag tag.key rel)) = true := by
    cases s <;> cases tag <;> decide_cbv
  obtain ⟨guest,written,no⟩ := (Option.any_eq_true ..).mp library
  obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,written,bind,Option.bind,pure] using built)
  simp only [List.mem_append,List.mem_singleton] at member
  rcases member with (((((rfl | plan) | field) | fixed) | rfl) | other)
  · contradiction
  · obtain ⟨e,_,found⟩ := List.mem_flatMap.mp plan
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp found
    contradiction
  · obtain ⟨⟨g,i⟩,_,ops⟩ := List.mem_flatMap.mp field
    obtain ⟨j,_,actions⟩ := List.mem_flatMap.mp ops
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp actions
    have disabled : readsTag tag.key (PortRules.schema a g i j) = false := by cases a <;> cases tag <;> rfl
    rw [disabled] at reads; contradiction
  · have all : Protocol.rules.filter (readsTag tag.key) = tag.ops.map (fun op => (op.cmd Atom.var).syntax) := by cases tag <;> decide_cbv
    exact List.mem_map.mp (all ▸ List.mem_filter.mpr ⟨fixed,reads⟩)
  · have disabled : readsTag tag.key (Protocol.tryRule (SestoftAgreement.names s)) = false := by cases s <;> cases tag <;> rfl
    rw [disabled] at reads; contradiction
  · have disabled := List.all_eq_true.mp no _ other
    rw [reads] at disabled; contradiction

/-- Classifies the complete firing, including all side reads, the only write
and the actual disequality guard. -/
theorem classified {mode text} (image : Frames.CheckedReading mode text) (tag : StateTag) (args : List Atom)
    (f : Firing image.installed.rows) (hit : form tag.key args ∈ f.reads) :
    ∃ op ∈ tag.ops, ∃ σ, f.command = (op.cmd σ).syntax ∧ f.reads = (op.cmd σ).reads ∧
      f.made = (op.cmd σ).output ∧ CmdAllowed (op.cmd σ) := by
  obtain ⟨code,built,_⟩ := (Frames.checkComplete_iff ..).mp image.installed.complete
  obtain ⟨r,member,σ,eq⟩ := (image.installed.instances built f.command).mp f.present
  have step := eq.symm ▸ f.instruction
  obtain ⟨op,listed,rfl⟩ := templates tag built member (template_reads σ step hit)
  rw [cmd_ground] at step eq
  have ⟨ins,out,ok⟩ := instruction step
  exact ⟨op,listed,σ,eq.symm,ins.symm,out.symm,ok⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.ControlReaders
