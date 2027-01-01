module

public import Mettapedia.Machines.TIsa.Questions.Retry
public import Mettapedia.Machines.TIsa.Places.Terminal

/-!
# A word program that returns to ask a question

Each visit runs a placed program. The interface reads only the
observable part of its exit frame. From those words it can deliver a
value, continue privately, or build a question and a continuation.
The continuation includes the return address and all saved values
which affect its next entry.

Each image may use a different physical bank, reject a different
set of entry states and use a different host service. A rejected
answer installation can leave arbitrarily many private writes behind.
Only a complete next frame can be entered.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Questions

open Mettapedia.Machines.ReadOnlyQuery


open SourceSyntax WordExecution FundedLoop

variable {S T Q V A : Type}

/-- Pack the entire continuation, including data returned on a miss.
Declining a reply is never the miss continuation itself. -/
def encode (pack : S → Option T) : Turn S Q V A → Issue T Q V A
  | .answer a => .answer a
  | .next s => match pack s with
    | some t => .next t
    | none => .decline
  | .ask q k => .ask q (pack ∘ k)

theorem encodes {R : S → T → Prop} {pack : S → Option T}
    (valid : ∀ s t, pack s = some t → R s t) (step : Turn S Q V A) :
    Represents R step (encode pack step) := by
  cases step with
  | answer => exact .answer _
  | next s =>
    rw [encode]
    cases packed : pack s with
    | none => exact .decline _
    | some t => exact .next (valid s t packed)
  | ask => exact .ask fun v t ok => valid _ _ ok

variable {P F E B : Type}

/-- What one image can read, what program it runs, and how its exit
words describe the next action. Either conversion can decline. -/
structure Interface (S E B Q V A : Type) where
  ops : E → Block
  code : Extended.Form E
  input : S → Option State
  next : State → B
  ret : State → B
  receive : Structured.Flow B → Option (Turn S Q V A)

variable {spec : Interface S E B Q V A} {source : S → Turn S Q V A}

def Interface.turn (spec : Interface S E B Q V A) (s : S) : Option (Turn S Q V A) := do
  let w ← spec.input s
  spec.receive (Places.observe spec.next spec.ret
    ((Extended.meaning spec.ops spec.code).close.run w))

/-- Local arithmetic or term operation. No premise about running a
continuation, an image, or even answering one host question. -/
def Interface.Partial (spec : Interface S E B Q V A) (source : S → Turn S Q V A) : Prop :=
  ∀ s t, spec.turn s = some t → t = source s

structure Placement (spec : Interface S E B Q V A) (P F : Type) where
  entry : Places.Edge P F
  normal : Places.Edge P F
  returned : Places.Edge P F
  code : Places.RegionCode P F
  assembly : Places.Emits spec.ops returned spec.code entry normal normal code
  readNext : Places.Respects normal spec.next
  readRet : Places.Respects returned spec.ret
  pack : State → Option (Places.Frame P F)
  installs : ∀ s m, pack s = some m → Places.Fits entry s m
  poll : Places.Frame P F → Bool

namespace Placement

variable (p : Placement spec P F)

def enter (s : S) : Option (Places.Frame P F) :=
  (spec.input s).bind p.pack

def ready (s : S) (m : Places.Frame P F) : Prop :=
  ∃ w, spec.input s = some w ∧ Places.Fits p.entry w m

theorem packed (s : S) (m : Places.Frame P F) (ok : p.enter s = some m) : p.ready s m := by
  obtain ⟨w,chosen,installed⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨w,chosen,p.installs w m installed⟩

/-- Only one assembly runs between host visits. A stop request takes
priority over entry into that assembly. -/
def issue (m : Places.Frame P F) : Issue (Places.Frame P F) Q V A :=
  if p.poll m then .interrupt else
    let atExit := (p.code Places.pass m).map (Places.readExit p.normal p.returned spec.next spec.ret)
    match atExit.bind spec.receive with
    | none => .decline
    | some t => encode p.enter t

theorem step (localLaw : spec.Partial source) (s : S) (m : Places.Frame P F)
    (visible : p.ready s m) : Represents p.ready (source s) (p.issue m) := by
  obtain ⟨w,chosen,holds⟩ := visible
  rw [issue]
  split
  · exact .interrupt _
  · simp only [(p.assembly.program holds).observe_eq p.readNext p.readRet,Option.bind_some]
    split
    · exact .decline _
    · rename_i t selected
      have proof : spec.turn s = some t := by
        simp only [Interface.turn, chosen, Option.bind_eq_bind, Option.bind_some,selected]
      rw [localLaw s t proof]
      exact encodes p.packed _

def image (localLaw : spec.Partial source) {world : Q → V} {service : Q → Option V}
    (answers : Answers world service) : Image source world (Places.Frame P F) where
  enter := p.enter
  issue := p.issue
  service := service
  represents := p.ready
  inputs := p.packed
  step := p.step localLaw
  replies := answers

end Placement

/-- The two versions may differ in program, intermediate operations,
decoder, target, polling policy, and set of questions they can answer. -/
theorem placements {E' B' P' F' : Type} {otherSpec : Interface S E' B' Q V A}
    (p : Placement spec P F) (q : Placement otherSpec P' F')
    (plain : spec.Partial source) (hosted : otherSpec.Partial source)
    {world : Q → V} {reader other : Q → Option V}
    (i : Answers world reader) (j : Answers world other) (n : ℕ) (s : S) :
    Image.route (p.image plain i) (q.image hosted j) world n s = .interrupted ∨
    Image.route (p.image plain i) (q.image hosted j) world n s =
      .observed (run world (cut source n s)).answer := by
  by_cases stopped : Image.route (p.image plain i) (q.image hosted j) world n s = .interrupted
  · exact .inl stopped
  · exact .inr (Image.same_world _ _ _ _ stopped)

end Mettapedia.Machines.TIsa.Questions
