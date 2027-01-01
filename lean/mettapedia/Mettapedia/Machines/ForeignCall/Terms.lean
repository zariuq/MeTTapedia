module

public import Mettapedia.Machines.RegisterCode

/-!
# An effectful call inside a register computation

The source has a closed question, a returned value, ordered alternatives
and a higher-order binder. The distinction between a question and a value
is a mark at this occurrence. The payload can itself be executable syntax.

The register machine instead carries the destination and the saved
registers of each caller. A continuation can use the filled register
and the other captured locals. Decoding applies no host operation.

The host answers one visit at a time. It can supply several occurrences,
a residual question, both, or a terminal failure. A producer's empty
arm is available until the first delivered value. Merely making progress
does not discharge that arm or run it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ForeignCall

open RegisterCode (Regs)

variable {V Q W E : Type}

/-- An expression at the language's evaluation boundary. The argument
of `request` is closed over its environment, including any resumption
state already allocated by the host. -/
inductive Term (V Q : Type) where
  | ready (value : V)
  | empty
  | request (q : Q) (ifEmpty : Term V Q)
  | either (left right : Term V Q)
  | bind (producer : Term V Q) (body : V → Term V Q)

/-- A visit may consume effects before failing. -/
inductive Reply (V Q E : Type) where
  | page (values : List V) (more : Option Q)
  | failure (err : E)

structure Visit (V Q W E : Type) where
  world : W
  effects : List E
  reply : Reply V Q E

abbrev Host (V Q W E : Type) := Q → W → Visit V Q W E

inductive Pulse (V W E Task : Type) where
  | answer (value : V)
  | next (world : W) (effects : List E) (work : List Task)
  | failed (world : W) (effects : List E) (error : E)

namespace Term

def expand (miss : Term V Q) (v : Visit V Q W E) : Pulse V W E (Term V Q) :=
  match v.reply with
  | .failure e => .failed v.world v.effects e
  | .page [] none => .next v.world v.effects [miss]
  | .page [] (some q) => .next v.world v.effects [.request q miss]
  | .page (x :: xs) more => .next v.world v.effects
      (.ready x :: (xs.map .ready ++ more.toList.map (fun q => .request q .empty)))

/-- One source contraction pushes through as many surrounding lets
as necessary, then reconstructs each alternative in that context. -/
def reduce (host : Host V Q W E) (w : W) : Term V Q → Pulse V W E (Term V Q)
  | .ready v => .answer v
  | .empty => .next w [] []
  | .request q miss => expand miss (host q w)
  | .either a b => .next w [] [a,b]
  | .bind p k =>
    match reduce host w p with
    | .answer v => .next w [] [k v]
    | .next world events tasks => .next world events (tasks.map (fun t => .bind t k))
    | .failed world events error => .failed world events error

end Term

/-- A caller can distinguish its own initialized register from an
uninitialized slot. Reading the return slot requires no default value. -/
structure Filled (V : Type) (dst : ℕ) where
  file : Regs V
  assigned : (file dst).isSome

def fill (saved : Regs V) (dst : ℕ) (v : V) : Filled V dst :=
  ⟨Function.update saved dst (some v), by simp⟩

def Filled.value {dst : ℕ} (a : Filled V dst) := (a.file dst).get a.assigned

@[simp] theorem value_fill (saved : Regs V) (dst : ℕ) (v : V) :
    (fill saved dst v).value = v := by
  simp [Filled.value,fill]

theorem local_untouched (saved : Regs V) {dst r : ℕ} (v : V) (away : r ≠ dst) :
    (fill saved dst v).file r = saved r := by
  simp [fill,away]

/-- A register code boundary. Local pure regions can supply `returned`.
The scheduler retains a saved register file at a non-tail call. -/
inductive Code (V Q : Type) where
  | returned (v : V)
  | stop
  | foreign (q : Q) (miss : Code V Q)
  | split (a b : Code V Q)
  | store (p : Code V Q) (dst : ℕ) (saved : Regs V) (resume : Filled V dst → Code V Q)

def decode : Code V Q → Term V Q
  | .returned v => .ready v
  | .stop => .empty
  | .foreign q miss => .request q (decode miss)
  | .split a b => .either (decode a) (decode b)
  | .store p dst saved k => .bind (decode p) (fun v => decode (k (fill saved dst v)))

/-- Each lexical binder receives a fresh register on its descent.
The theorem also applies to an arbitrary initial local environment. -/
def lower (r : ℕ) (file : Regs V) : Term V Q → Code V Q
  | .ready x => .returned x
  | .empty => .stop
  | .request q miss => .foreign q (lower r file miss)
  | .either l t => .split (lower r file l) (lower r file t)
  | .bind p k => .store (lower r file p) r file
      (fun a => lower (r+1) a.file (k a.value))

theorem lower_decode (r : ℕ) (file : Regs V) (t : Term V Q) :
    decode (lower r file t) = t := by
  induction t generalizing r file with
  | ready | empty => rfl
  | request _ _ ih => simp [lower,decode,ih]
  | either _ _ ih jh => simp [lower,decode,ih,jh]
  | bind p k ih jh =>
    simp only [lower,decode,ih]
    congr 1
    funext x
    rw [value_fill,jh]

structure Frame (V Q : Type) where
  dst : ℕ
  saved : Regs V
  resume : Filled V dst → Code V Q

def Frame.receive (f : Frame V Q) (v : V) := f.resume (fill f.saved f.dst v)

def Frame.plug (f : Frame V Q) (hole : Term V Q) :=
  Term.bind hole (fun v => decode (f.receive v))

/-- The immediate caller comes first. -/
def plug : List (Frame V Q) → Term V Q → Term V Q
  | [], t => t
  | f :: fs, t => plug fs (f.plug t)

theorem plug_append (inside outside : List (Frame V Q)) (term : Term V Q) :
    plug (inside ++ outside) term = plug outside (plug inside term) := by
  induction inside generalizing term with
  | nil => rfl
  | cons _ _ ih => exact ih _

structure Job (V Q : Type) where
  code : Code V Q
  frames : List (Frame V Q)

def Job.readback (j : Job V Q) := plug j.frames (decode j.code)

theorem returned (v : V) (f : Frame V Q) (fs : List (Frame V Q)) :
    Job.readback ⟨.returned v,f :: fs⟩ = plug fs (f.plug (.ready v)) := by
  rw [Job.readback,decode,plug]

end Mettapedia.Machines.ForeignCall
