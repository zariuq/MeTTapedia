module

public import Mettapedia.Machines.RegisterCode

/-! Read back retained values at a register boundary. Instructions execute
in the existing register machine. A representation-specific proof has to
check only what the admitted primitive operations can observe. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterReadback

open RegisterCode

variable {V W L O P H : Type}

def frame (decode : V → W) (regs : Regs V) : Regs W :=
  fun i => (regs i).map decode

def outcome (decode : V → W) : Outcome V → Outcome W
  | .next regs => .next (frame decode regs)
  | .ret value => .ret (decode value)

structure Primitives (decode : V → W) (encoded : Sem V L O P H) (exact : Sem W L O P H)
    (callEncoded : H → List V → Option V) (callExact : H → List W → Option W) where
  literal : ∀ lit, exact.lit lit = decode (encoded.lit lit)
  operation : ∀ op values, exact.op op (values.map decode) = (encoded.op op values).map decode
  branch : ∀ value, exact.truth (decode value) = encoded.truth value
  bind : ∀ pattern value regs,
    exact.bindLet pattern (decode value) (frame decode regs) =
      (encoded.bindLet pattern value regs).map (frame decode)
  call : ∀ head values, callExact head (values.map decode) = (callEncoded head values).map decode

variable {decode : V → W} {encoded : Sem V L O P H} {exact : Sem W L O P H}
variable {callEncoded : H → List V → Option V} {callExact : H → List W → Option W}
variable (p : Primitives decode encoded exact callEncoded callExact)

include p in
private theorem read_exact (regs : Regs V) (src : Operand L) :
    read exact (frame decode regs) src = (read encoded regs src).map decode := by
  cases src with
  | reg i => rfl
  | lit l =>
    change some (exact.lit l) = some (decode (encoded.lit l))
    exact congrArg some (p.literal l)

include p in
private theorem readAll_exact (regs : Regs V) (src : List (Operand L)) :
    readAll exact (frame decode regs) src = (readAll encoded regs src).map (List.map decode) := by
  induction src with
  | nil => rfl
  | cons a rest ih =>
    simp only [readAll, read_exact p, ih]
    cases read encoded regs a <;> cases readAll encoded regs rest <;> rfl

private theorem update_exact (regs : Regs V) (dst : Nat) (val : V) :
    Function.update (frame decode regs) dst (some (decode val)) =
      frame decode (Function.update regs dst (some val)) := by
  funext i
  by_cases h : i = dst
  · subst i
    simp [frame]
  · simp [frame, Function.update_of_ne h]

mutual
/-- The same instruction reads a local port or its host value. Refusal,
return and the live frame agree after decoding. -/
theorem step_exact (p : Primitives decode encoded exact callEncoded callExact) : ∀ (ins : Instr L O P H) (regs : Regs V),
    step exact callExact ins (frame decode regs) =
      (step encoded callEncoded ins regs).map (outcome decode)
  | .move dst src, regs => by
    simp only [step, read_exact p]
    cases read encoded regs src <;> simp [outcome, update_exact]
  | .op dst op src, regs => by
    simp only [step, readAll_exact p]
    cases readAll encoded regs src with
    | none => rfl
    | some values =>
      simp only [Option.map_some, Option.bind_some, p.operation]
      cases encoded.op op values <;> simp [outcome, update_exact]
  | .opRet op src, regs => by
    simp only [step, readAll_exact p]
    cases readAll encoded regs src with
    | none => rfl
    | some values =>
      simp only [Option.map_some, Option.bind_some, p.operation]
      cases encoded.op op values <;> rfl
  | .ite arg t f, regs => by
    simp only [step, read_exact p]
    cases read encoded regs arg with
    | none => rfl
    | some value =>
      simp only [Option.map_some, Option.bind_some, p.branch]
      cases encoded.truth value with
      | none => rfl
      | some b =>
        cases b
        · exact exec_exact p f regs
        · exact exec_exact p t regs
  | .iteOp op src t f, regs => by
    simp only [step, readAll_exact p]
    cases readAll encoded regs src with
    | none => rfl
    | some values =>
      simp only [Option.map_some, Option.bind_some, p.operation]
      cases encoded.op op values with
      | none => rfl
      | some value =>
        simp only [Option.map_some, Option.bind_some, p.branch]
        cases encoded.truth value with
        | none => rfl
        | some b =>
          cases b
          · exact exec_exact p f regs
          · exact exec_exact p t regs
  | .bind src pattern, regs => by
    simp only [step, read_exact p]
    cases read encoded regs src with
    | none => rfl
    | some value =>
      simp only [Option.map_some, Option.bind_some, p.bind]
      cases encoded.bindLet pattern value regs <;> rfl
  | .call dst head src, regs => by
    simp only [step, readAll_exact p]
    cases readAll encoded regs src with
    | none => rfl
    | some values =>
      simp only [Option.map_some, Option.bind_some, p.call]
      cases callEncoded head values <;> simp [outcome, update_exact]
  | .tailCall head src, regs => by
    simp only [step, readAll_exact p]
    cases readAll encoded regs src with
    | none => rfl
    | some values =>
      simp only [Option.map_some, Option.bind_some, p.call]
      cases callEncoded head values <;> rfl
  | .ret src, regs => by
    simp only [step, read_exact p]
    cases read encoded regs src <;> rfl

/-- A complete checked register interval can retain the invocation's
encoded values until the same boundary. -/
theorem exec_exact (p : Primitives decode encoded exact callEncoded callExact) : ∀ (code : List (Instr L O P H)) (regs : Regs V),
    exec exact callExact code (frame decode regs) =
      (exec encoded callEncoded code regs).map (outcome decode)
  | [], _ => rfl
  | ins :: rest, regs => by
    simp only [exec, step_exact p ins regs]
    cases step encoded callEncoded ins regs with
    | none => rfl
    | some value =>
      cases value with
      | ret value => rfl
      | next after => exact exec_exact p rest after
end

/-- Readback at the reached cut composes with the ordinary boxed suffix.
A stopped prefix gives the suffix the new frame. A return or refusal
keeps its own outcome. -/
theorem handback_exact (p : Primitives decode encoded exact callEncoded callExact)
    (front rest : List (Instr L O P H)) (regs : Regs V) :
    exec exact callExact (front ++ rest) (frame decode regs) =
      andThen ((exec encoded callEncoded front regs).map (outcome decode))
        (exec exact callExact rest) := by
  rw [exec_append, exec_exact p]

/-- A selected linear head takes its whole argument vector from the old
frame before installing the new locals. -/
def tailFrame (positions : Nat → Option Nat) (arguments : List V) : Regs V :=
  fun slot => (positions slot).bind fun index => arguments[index]?

private theorem tailFrame_exact (positions : Nat → Option Nat) (arguments : List V) :
    tailFrame positions (arguments.map decode) = frame decode (tailFrame positions arguments) := by
  funext slot
  simp only [tailFrame, frame, List.getElem?_map]
  cases positions slot <;> rfl

theorem staged_tail_exact (p : Primitives decode encoded exact callEncoded callExact)
    (positions : Nat → Option Nat) (operands : List (Operand L))
    (code : List (Instr L O P H)) (regs : Regs V) :
    ((readAll exact (frame decode regs) operands).bind fun args =>
      exec exact callExact code (tailFrame positions args)) =
    (((readAll encoded regs operands).bind fun args =>
      exec encoded callEncoded code (tailFrame positions args)).map (outcome decode)) := by
  rw [readAll_exact p]
  cases readAll encoded regs operands with
  | none => rfl
  | some args =>
    simp only [Option.map_some, Option.bind_some, tailFrame_exact]
    exact exec_exact p code (tailFrame positions args)

/-- A tier can offer the reached tail frame to a partial native executor.
A returned outcome must agree with the encoded machine. A refusal leaves
the same staged frame to the ordinary executor. -/
theorem staged_tail_with_refusal_exact
    (p : Primitives decode encoded exact callEncoded callExact)
    (positions : Nat → Option Nat) (operands : List (Operand L))
    (code : List (Instr L O P H)) (regs : Regs V)
    (tryNative : Regs V → Option (Outcome V))
    (sound : ∀ locals result, tryNative locals = some result →
      exec encoded callEncoded code locals = some result) :
    ((readAll exact (frame decode regs) operands).bind fun args =>
      exec exact callExact code (tailFrame positions args)) =
    ((readAll encoded regs operands).bind fun args =>
      let locals := tailFrame positions args
      match tryNative locals with
      | some result => some (outcome decode result)
      | none => exec exact callExact code (frame decode locals)) := by
  rw [staged_tail_exact p]
  cases readAll encoded regs operands with
  | none => rfl
  | some args =>
    simp only [Option.bind_some]
    split
    · rename_i result accepted
      rw [sound _ _ accepted]
      rfl
    · exact (exec_exact p code _).symm

section Controls

private inductive Value (Payload : Type) where
  | integer (n : Int)
  | held (payload : Payload)

private def Value.load {A B : Type} (fetch : A → B) : Value A → Value B
  | .integer n => .integer n
  | .held payload => .held (fetch payload)

private def decrement {A : Type} : List (Value A) → Option (Value A)
  | [.integer n] => some (.integer (n - 1))
  | _ => none

private def nonpositive {A : Type} : Value A → Option Bool
  | .integer n => some (decide (n ≤ 0))
  | .held _ => none

private def transport (A : Type) : Sem (Value A) Int Unit Nat Unit where
  patReads _ := []
  patSlots slot := [slot]
  lit := Value.integer
  op _ := decrement
  truth := nonpositive
  bindLet slot value regs := some (Function.update regs slot (some value))
  bindLet_frame := by
    intro slot _ _ _ bound i hi
    have ne : i ≠ slot := by simpa using hi
    rw [← Option.some.inj bound, Function.update_of_ne ne]
  bindLet_local := by
    intro slot _ _ _ _
    apply Option.Rel.some
    intro i hi
    have atSlot : i = slot := by simpa using hi
    subst i
    simp
  enter _ _ := none

private def noCall {A : Type} (_ : Unit) (_ : List (Value A)) : Option (Value A) := none

private theorem transport_exact {A B : Type} (fetch : A → B) :
    Primitives (Value.load fetch) (transport A) (transport B) noCall noCall where
  literal _ := rfl
  operation _ values := by
    rcases values with _ | ⟨v, _ | ⟨w, rest⟩⟩
    · rfl
    · cases v <;> rfl
    · cases v <;> rfl
  branch value := by cases value <;> rfl
  bind slot value regs := congrArg some (update_exact regs slot value)
  call _ _ := rfl

private def initial : Regs (Value (Fin 2)) :=
  fun i => [Value.held 0, .held 1, .integer 0][i]?

private def pick : List (Instr Int Unit Nat Unit) :=
  [.op 2 () [.reg 2], .ite (.reg 2) [.bind (.reg 1) 0] [], .ret (.reg 0)]

private def fetch (slot : Fin 2) : String := #["first", "second"][slot]

example : exec (transport String) noCall pick (frame (Value.load fetch) initial) =
    (exec (transport (Fin 2)) noCall pick initial).map (outcome (Value.load fetch)) :=
  exec_exact (transport_exact fetch) pick initial

example : exec (transport String) noCall pick (frame (Value.load fetch) initial) =
    some (.ret (.held "second")) := rfl

example : exec (transport String) noCall [.ite (.reg 1) [.ret (.reg 0)] []]
    (frame (Value.load fetch) initial) = none := rfl

end Controls

/-- Readback need not be injective. For example, two entry slots may loan
the same expression. An equality opcode on the slot indices is then
distinguishable from semantic equality on the two values. -/
example : (0 : Fin 2) ≠ 1 ∧ (fun _ : Fin 2 => "same") 0 = (fun _ : Fin 2 => "same") 1 := by
  decide +kernel

#print axioms step_exact
#print axioms exec_exact
#print axioms handback_exact
#print axioms staged_tail_exact
#print axioms staged_tail_with_refusal_exact
#print axioms transport_exact

end Mettapedia.Machines.RegisterReadback
