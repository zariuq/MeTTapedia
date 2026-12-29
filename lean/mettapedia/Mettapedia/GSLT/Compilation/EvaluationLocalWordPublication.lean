module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSetStore
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPublicationRules
public meta import Mettapedia.GSLT.Compilation.EvaluationLocalWordPublicationRules
public import Mettapedia.Languages.MeTTa.OSLFCore.Atom
public meta import Mettapedia.Languages.MeTTa.OSLFCore.Atom

/-! # Where a published value or pending redex came from

The two guard continuations in a reachable state lead only to evaluation
or contraction. Releasing one cannot publish an answer directly. A newly
published answer has a matching return at halt in the preceding snapshot.
The corresponding predecessor of a pending result has zero beta fuel.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Publication
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Frames (substitute substitute_form)
open SetExecution (Firing consequence round rounds)

def Supported (prior : Set Atom) (a : Atom) : Prop := match view a with
  | .ordinary => True
  | .alternatives x y => dynamic x = true ∧ dynamic y = true
  | .done v h => ∃ r ∈ prior, returned r = some (v,h)
  | .pending t h => ∃ r ∈ prior, exhausted r = some (t,h)
  | .invalid | .indirect => False

private theorem dynamic_ground (σ : String → Atom) {a} (h : dynamic a = true) :
    dynamic (substitute σ a) = true := by
  unfold dynamic at h; split at h
  · rename_i key xs
    rw [show Atom.expression (.symbol key :: xs) = form key xs from rfl,substitute_form]
    exact h
  · contradiction

private theorem dynamic_ordinary {a} (h : dynamic a = true) : view a = .ordinary := by
  unfold dynamic at h; split at h
  · obtain rfl | rfl := (by simpa using h : _ = _ ∨ _ = _ ) <;> rfl
  · contradiction

private theorem saved_ground (σ : String → Atom) {r x y} (h : branch r = some (x,y)) :
    view (substitute σ r) = .alternatives (substitute σ x) (substitute σ y) := by
  unfold branch at h; split at h <;> cases h
  all_goals change view (substitute σ (form _ _)) = _; rw [substitute_form]; rfl

theorem continued {reads : List Atom} {a : Atom} (σ : String → Atom) {prior : Set Atom}
    (valid : ∀ r ∈ reads, Supported prior (substitute σ r))
    (licensed : continuation reads a = true) : dynamic (substitute σ a) = true := by
  obtain fixed | selected := Bool.or_eq_true_iff.mp licensed
  · exact dynamic_ground σ fixed
  · obtain ⟨r,member,found⟩ := List.any_eq_true.mp selected
    obtain ⟨⟨x,y⟩,at_,selected⟩ := (Option.any_eq_true ..).mp found
    have both := valid r member
    rw [Supported,saved_ground σ at_] at both
    obtain rfl | rfl := (by simpa using selected : a = x ∨ a = y)
    · exact both.1
    · exact both.2

private theorem returned_ground (σ : String → Atom) {r v h} (read : returned r = some (v,h)) :
    returned (substitute σ r) = some (substitute σ v,substitute σ h) := by
  unfold returned at read; split at read <;> cases read
  change returned (substitute σ (form _ _)) = _
  rw [substitute_form]; simp [form,returned]

private theorem exhausted_ground (σ : String → Atom) {r t h} (read : exhausted r = some (t,h)) :
    exhausted (substitute σ r) = some (substitute σ t,substitute σ h) := by
  unfold exhausted at read; split at read <;> cases read
  change exhausted (substitute σ (form _ _)) = _
  rw [substitute_form]; simp [form,exhausted]

private def Output.replace (f : Atom → Atom) : Output → Output
  | .alternatives x y => .alternatives (f x) (f y)
  | .done v h => .done (f v) (f h)
  | .pending t h => .pending (f t) (f h)
  | a => a

private theorem map_view (f : Atom → Atom) (h : String) (xs : List Atom) :
    view (form h (xs.map f)) = (view (form h xs)).replace f := by
  by_cases testCase : h = "w-test"
  · subst h; rcases xs with _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, tail⟩⟩⟩⟩⟩⟩ <;> rfl
  by_cases choiceCase : h = "w-choice"
  · subst h; rcases xs with _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, tail⟩⟩⟩⟩⟩ <;> rfl
  by_cases doneCase : h = "w-done"
  · subst h; rcases xs with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, tail⟩⟩⟩ <;> rfl
  by_cases pendCase : h = "w-pending"
  · subst h; rcases xs with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, tail⟩⟩⟩ <;> rfl
  simp [form,view,testCase,choiceCase,doneCase,pendCase,Output.replace]

private theorem ordinary_form {a : Atom} (good : view a ≠ .invalid) (fixed : view a ≠ .indirect) :
    ∃ h xs, a = form h xs := by
  cases a with
  | var => contradiction
  | symbol | grounded => contradiction
  | expression xs => cases xs with
    | nil => contradiction
    | cons hd xs => cases hd with
      | symbol h => exact ⟨h,xs,rfl⟩
      | _ => contradiction

private theorem output_supported {reads out} (σ : String → Atom) (prior : Set Atom)
    (available : ∀ r ∈ reads, substitute σ r ∈ prior)
    (inputs : ∀ r ∈ reads, Supported prior (substitute σ r))
    (licensed : admissible reads out = true) : Supported prior (substitute σ out) := by
  cases seen : view out with
  | invalid => simp [admissible,seen] at licensed
  | indirect =>
    have active := continued σ inputs (by simpa [admissible,seen] using licensed)
    simp [Supported,dynamic_ordinary active]
  | ordinary | alternatives _ _ | done _ _ | pending _ _ =>
    obtain ⟨h,xs,rfl⟩ := ordinary_form (a := out) (by simp [seen]) (by simp [seen])
    rw [Supported,substitute_form,map_view,seen]
    simp only [admissible,seen] at licensed
    first
    | trivial
    | exact ⟨continued σ inputs (Bool.and_eq_true_iff.mp licensed).1,continued σ inputs (Bool.and_eq_true_iff.mp licensed).2⟩
    | obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp licensed
      exact ⟨substitute σ r,available r mem,returned_ground σ (beq_iff_eq.mp hit)⟩
    | obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp licensed
      exact ⟨substitute σ r,available r mem,exhausted_ground σ (beq_iff_eq.mp hit)⟩

def instantiate (σ : String → Atom) : Cmd → Cmd
  | .plan xs => .plan (xs.map (substitute σ))
  | .beta xs => .beta (xs.map (substitute σ))
  | .transfer key xs out => .transfer key (xs.map (substitute σ)) (substitute σ out)
  | .apart key xs out x y => .apart key (xs.map (substitute σ)) (substitute σ out) (substitute σ x) (substitute σ y)

theorem parse_substitute (c : Cmd) (σ : String → Atom) : parse (substitute σ c.syntax) = some (instantiate σ c) := by
  cases c <;> simp only [Cmd.syntax,substitute_form,List.map_cons,List.map_nil,Frames.substitute_symbol] <;> rfl

theorem instantiate_reads (c : Cmd) (σ : String → Atom) : (instantiate σ c).reads = c.reads.map (substitute σ) := by
  cases c <;> rfl

theorem ground_ports (c : Cmd) (σ : String → Atom) {xs y}
    (h : SetExecution.Instruction (substitute σ c.syntax) xs y) :
    xs = c.reads.map (substitute σ) ∧ y = substitute σ c.output := by
  have observe {a rs out} (step : SetExecution.Instruction a rs out) :
      ∃ cert, parse a = some cert ∧ cert.reads = rs ∧ cert.output = out := by
    cases step <;> exact ⟨_,rfl,rfl,rfl⟩
  have code := parse_substitute c σ
  obtain ⟨cert,read,rfl,rfl⟩ := observe h
  obtain rfl := Option.some.inj (read.symm.trans code)
  cases c <;> simp [instantiate,Cmd.reads,Cmd.output]

private theorem firing_supported {rows} (verified : check rows = true) (prior : Set Atom)
    (clean : ∀ a ∈ prior, Supported prior a) (f : Firing rows)
    (ready : (↑(consequence f).read : Set Atom) ⊆ prior) : Supported prior f.made := by
  obtain ⟨src,installed,σ,eq⟩ := f.present
  obtain ⟨c,read,licensed⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp verified src installed)
  rw [parsed read] at eq
  have firing := f.instruction
  rw [←eq] at firing
  obtain ⟨ins,pub⟩ := ground_ports c σ firing
  have present r (inside : r ∈ c.reads) : substitute σ r ∈ prior := by
    apply ready
    change substitute σ r ∈ f.reads.toFinset
    rw [ins]; exact List.mem_toFinset.mpr (List.mem_map_of_mem inside)
  rw [pub]
  exact output_supported σ prior present (fun r inside => clean _ (present r inside)) licensed

theorem supported_mono {a} {before after_ : Set Atom} (more : before ⊆ after_)
    (h : Supported before a) : Supported after_ a := by
  unfold Supported at *
  cases tagged : view a <;> rw [tagged] at h <;> first | exact h | (obtain ⟨r,hey,why⟩ := h; exact ⟨r,more hey,why⟩)

/-- At the next simultaneous round, even a result released by a saved
continuation owes its publication to the requisite previous state. -/
theorem next_supported {rows} (verified : check rows = true) (seed : Finset Atom)
    (initial : ∀ x ∈ seed, Supported (seed : Set Atom) x) (k : Nat) :
    ∀ x ∈ rounds (consequence (code := rows)) seed (k+1), Supported (rounds (consequence (code := rows)) seed k) x := by
  induction k with
  | zero =>
    rintro x (orig | ⟨f,ready,made⟩)
    · exact initial x orig
    · obtain rfl : x = f.made := Finset.mem_singleton.mp made
      exact firing_supported verified _ initial f ready
  | succ k ih =>
    let prior := rounds (consequence (code := rows)) seed (k+1)
    have clean : ∀ x ∈ prior, Supported prior x := fun x hx => supported_mono (fun _ h => Or.inl h) (ih x hx)
    rintro x (orig | ⟨f,ready,made⟩)
    · exact clean x orig
    · obtain rfl : x = f.made := Finset.mem_singleton.mp made
      exact firing_supported verified prior clean f ready

theorem done_origin {p n text} (image : Frames.Inspected p n text) (seed : Finset Atom)
    (initial : ∀ x ∈ seed, Supported (seed : Set Atom) x) (k : Nat) (v history : Atom)
    (published : form "w-done" [v,history] ∈ rounds (consequence (code := image.rows)) seed (k+1)) :
    ∃ fuel, form "w-ret" [v,.symbol "halt",fuel,history] ∈ rounds (consequence (code := image.rows)) seed k := by
  obtain ⟨r,inside,seen⟩ := next_supported image.publication seed initial k _ published
  unfold returned at seen; split at seen <;> cases seen
  exact ⟨_,inside⟩

theorem pending_origin {p n text} (image : Frames.Inspected p n text) (seed : Finset Atom)
    (initial : ∀ x ∈ seed, Supported (seed : Set Atom) x) (k : Nat) (t history : Atom)
    (published : form "w-pending" [t,history] ∈ rounds (consequence (code := image.rows)) seed (k+1)) :
    ∃ mode stack, form "w-contract" [mode,t,stack,.symbol "z",history] ∈
      rounds (consequence (code := image.rows)) seed k := by
  obtain ⟨r,inside,seen⟩ := next_supported image.publication seed initial k _ published
  unfold exhausted at seen; split at seen <;> cases seen
  exact ⟨_,_,inside⟩

/-- A load at the public evaluator's entry satisfies the seed condition for
every object, budget and mode. Facts declared by the program are zero-read
instructions in the set-store model. -/
theorem load_supported (mode term fuel : Atom) :
    let start := form "w-eval" [mode,term,.symbol "halt",fuel,.symbol "nil"]
    ∀ a ∈ ({start} : Finset Atom), Supported {start} a := by
  intro start a inside
  obtain rfl := Finset.mem_singleton.mp inside
  trivial

namespace Controls

def when_ : Atom := .grounded (.string "when")
private def select := form "transform" [.symbol "words.when.y",
  form "read" [form "w-choice" [.symbol "yes",when_,.var "on",.var "off"]],form "make" [.var "on"]]
private theorem installed : select ∈ Protocol.rules := by decide

def value := form "fv" [.grounded (.string "a")]
def fabricated := form "w-done" [value,.symbol "nil"]
def seedChoice := form "w-choice" [.symbol "yes",when_,fabricated,.symbol "idle"]

/-- Even the correct installed program will release a publication supplied
as a continuation in a fabricated initial choice. There was no prior return
in this store. The ordinary evaluation seed rules this case out. -/
theorem arbitrary_seed_publishes {p n text} (image : Frames.Inspected p n text) :
    fabricated ∈ rounds (consequence (code := image.rows)) {seedChoice} 1 ∧
      ∀ fuel, form "w-ret" [value,.symbol "halt",fuel,.symbol "nil"] ∉ ({seedChoice} : Finset Atom) := by
  obtain ⟨generated,built,_⟩ := (Frames.checkComplete_iff ..).mp image.complete
  have included : select ∈ generated := by
    cases guest : Guest.Wire.rules n with
    | none => simp [Frames.completeProgram,guest,bind,Option.bind] at built
    | some extra =>
      obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,guest,bind,Option.bind,pure] using built)
      simp [installed]
  let σ : String → Atom := fun k => if k = "on" then fabricated else .symbol "idle"
  let command := (Cmd.transfer "words.when.y" [seedChoice] fabricated).syntax
  have grounded : substitute σ select = command := by
    simp [select,seedChoice,command,Cmd.syntax,σ,substitute_form,when_,Frames.substitute]
  let firing : Firing image.rows := {
    command := command
    present := (image.instances built command).mpr ⟨select,included,σ,grounded⟩
    ground := by decide
    reads := [seedChoice]
    made := fabricated
    instruction := .transfer "words.when.y" [seedChoice] fabricated }
  constructor
  · exact Or.inr ⟨firing,by intro a h; simpa [firing,consequence,rounds] using h,Finset.mem_singleton_self _⟩
  · intro fuel
    simp [form,seedChoice]

#guard !admissible [] fabricated
#guard !admissible [] seedChoice
#guard admissible [form "w-ret" [value,.symbol "halt",.var "fuel",.symbol "nil"]] fabricated

end Controls

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Publication
