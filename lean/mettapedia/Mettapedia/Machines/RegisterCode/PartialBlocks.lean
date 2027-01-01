module

public import Mettapedia.Machines.RegisterCode.PartialExecution

/-!
# Register regions with partial calls

A vertex connects existing deterministic blocks. Each block still
compiles by `RegisterCode.compile` and runs by `RegisterCode.exec`.
No sentinel value is placed in a register. Strict operands and tests
are ordinary calls with no absence arm. An explicit `empty` vertex
is distinct from a missing head, a failed admission or a failed
primitive. Those need an independent dispatch decision.

The control graph is indexed by the producer's labels. Both exits of
a protected operand resume in its caller's registers, with new
bindings made only on the ordinary exit. A dialect may deliver a
synthetic value on absence instead of jumping to an explicit arm.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.Partial

variable {V L O P H J A B : Type}

/-- What the selected dialect does with an exhausted scrutinee. -/
inductive Absence (V J : Type) where
  | escape
  | arm (whereTo : J)
  | token (value : V)

/-- A graph vertex for a lexical region. The label type and access to
the stored blocks are independent of their physical layout. -/
inductive Site (V L P H J A : Type) where
  | block (body : A)
  | empty
  | invoke (head : H) (args : List (Operand L))
  | test (key yes no : J)
  | bind (key : J) (pattern : P) (body : J) (miss : Absence V J)

def Site.map (f : A → B) : Site V L P H J A → Site V L P H J B
  | .block a => .block (f a)
  | .empty => .empty
  | .invoke h args => .invoke h args
  | .test k a b => .test k a b
  | .bind k pat next alt => .bind k pat next alt

/-- A missing entry cannot be treated as absence. For a known
no-match that *does* mean absence, enter a vertex with exit `empty`. -/
abbrev Entry (V H J : Type) := H → List V → Option (J × Regs V)
abbrev PC (V J : Type) := Option (J × Regs V)
abbrev Graph (V L P H J A : Type) := J → Site V L P H J A

def completed : Option V → Reply V
  | some x => .one x
  | none => .decline

variable (S : Sem V L O P H) (enter : Entry V H J)

def normal (pat : P) (body : J) (r : Regs V) (x : V) : PC V J :=
  (S.bindLet pat x r).map (body,·)

def exits (pat : P) (body : J) (r : Regs V) (miss : Absence V J) : Frame V (PC V J) :=
  ⟨normal S pat body r, match miss with
    | .escape => none
    | .arm label => some (some (label,r))
    | .token v => some (normal S pat body r v)⟩

def flow (blocks : Graph V L P H J A) (answer : A → Regs V → Option V) :
    Flow V (PC V J)
  | none => .finish .decline
  | some (atLabel,r) =>
    match blocks atLabel with
    | .block a => .finish (completed (answer a r))
    | .empty => .finish .empty
    | .invoke h args => .tail ((readAll S r args).bind (enter h))
    | .test k yes no => .ask (some (k,r))
        ⟨fun v => (S.truth v).map fun b => (if b then yes else no,r), none⟩
    | .bind k pat body miss => .ask (some (k,r)) (exits S pat body r miss)

variable (nodes : Graph V L P H J (Node L O P H))
  (width : J → ℕ) (fuse : O → ℕ → Bool)

/-- No extra tests, instructions, or slots are inserted into an
already admitted block. -/
def lower : Graph V L P H J (List (Instr L O P H)) :=
  fun j => (nodes j).map fun body => (compile fuse body true 0 (width j)).1

def source (ask : H → List V → Option V) : Flow V (PC V J) :=
  flow S enter nodes fun body r => (eval S ask r body).map Prod.fst

def target (ask : H → List V → Option V) : Flow V (PC V J) :=
  flow S enter (lower nodes width fuse) fun body r => answer (exec S ask body r)

def ScopedBlocks : Prop :=
  ∀ j body, nodes j = .block body → ∃ inputs, Scoped S.toPatterns (width j) inputs body ∧
    ∀ i ∈ inputs, i < width j

/-- Reuse the node-to-code theorem at exactly the ordinary regions
of the graph. Every other vertex has the same two successors. -/
theorem lower_eq (scopes : ScopedBlocks S nodes width) (ask : H → List V → Option V) :
    target S enter nodes width fuse ask = source S enter nodes ask := by
  funext pc
  match pc with
  | none => rfl
  | some (j,r) =>
    simp only [source,target,flow,lower]
    cases own : nodes j with
    | block body =>
      obtain ⟨inputs,fits,below⟩ := scopes j body own
      have agrees := lower_answers S ask fuse (R := r) (N := r) (dst := 0)
        fits below (fun _ _ => rfl) (le_refl _)
      simp only [Site.map,agrees.answer_eq]
    | _ => rfl

/-- From nested calls on the source equations to a finite prefix
of the residual register machine. The inner bound is the allowance
for ordinary calls in old blocks. A failed bound declines, even
inside a handler. The outer bound is resumable. -/
theorem lowered (scopes : ScopedBlocks S nodes width) (entries : EntersScoped S)
    (other : ℕ → H → List V → Regs V) (depth fuel : ℕ) (pc : PC V J)
    (r : Reply V) (n : ℕ) :
    slice (target S enter nodes width fuse (codeAnswer S fuse other depth)) fuel
        (.run pc (.root [])) = (.done r,n) ↔
      Returns (source S enter nodes (nodeAnswer S depth)) pc r n ∧ n ≤ fuel := by
  rw [lower_eq S enter nodes width fuse scopes,codeAnswer_eq_nodeAnswer S fuse entries other]
  exact completes_iff

end Mettapedia.Machines.RegisterCode.Partial
