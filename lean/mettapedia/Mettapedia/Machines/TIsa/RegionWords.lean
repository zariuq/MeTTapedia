module

public import Mettapedia.Machines.TIsa.FundedEmbedding
public import Mettapedia.Machines.TIsa.FrameWords

/-!
# Scoped words over regions

A formal parameter denotes a read in the current store and, when passed a
place, a location to which the callee may assign. Two formals can denote
one location. Entering a local scope extends the space of locations. The
substitution laws below show why specialization under a local keeps both
the read and write parts of every argument.

Indices count elements. An access must fit in the capability before a
read or write takes place. The budget and receipt are separate from the
byte store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution

structure View where
  region : Region
  width : Width

structure Heap where
  regions : Region → Capability
  memory : ByteMemory
  budget : Word
  spent : Word

namespace Heap

def count (h : Heap) (a : View) : Word :=
  BitVec.ofNat 64 ((h.regions a.region).length.toNat / a.width.bytes)

def address (h : Heap) (a : View) (index : Word) : Option ℕ :=
  let c := h.regions a.region
  let offset := index.toNat * a.width.bytes
  if offset + a.width.bytes ≤ c.length.toNat then some (c.base.toNat + offset) else none

def get (h : Heap) (a : View) (index : Word) : Option Word :=
  if (h.regions a.region).mode = .absent then none
  else (h.address a index).bind fun addr => readNumber h.memory addr a.width.bytes

def put (h : Heap) (a : View) (index value : Word) : Option Heap :=
  if (h.regions a.region).mode = .readWrite then
    (h.address a index).map fun addr =>
      {h with memory := writeBytes h.memory addr (unpackBytes a.width.bytes value)}
  else none

def credit (h : Heap) : ℕ := h.budget.toNat - h.spent.toNat

def pay (h : Heap) (d : Funding.Grade) : Heap :=
  {h with spent := h.spent + d.word}

/-- A byte is protected if no writable capability covers it. This also
covers read-only regions disjoint from all writable regions. -/
def Protected (h : Heap) (addr : ℕ) : Prop :=
  ∀ r, (h.regions r).mode = .readWrite →
    addr < (h.regions r).base.toNat ∨
    (h.regions r).base.toNat + (h.regions r).length.toNat ≤ addr

theorem put_protected {h h' : Heap} {a : View} {i v : Word} {addr : ℕ}
    (put : h.put a i v = some h') (safe : h.Protected addr) :
    h'.regions = h.regions ∧ h'.memory addr = h.memory addr := by
  simp only [Heap.put, address] at put
  split_ifs at put with writable fits <;> try contradiction
  cases put
  refine ⟨rfl, writeBytes_outside _ _ _ _ ?_⟩
  rw [unpackBytes_length]
  have := safe a.region writable
  omega

end Heap

structure Store (n : ℕ) where
  locals : Fin n → Word
  heap : Heap

variable {l m n : ℕ} {tail : Bool}

def Store.push (s : Store n) (value : Word) : Store (n+1) :=
  ⟨Fin.cases value s.locals, s.heap⟩

def Store.pop (s : Store (n+1)) : Store n :=
  ⟨fun i => s.locals i.succ, s.heap⟩

def Store.set (s : Store n) (i : Fin n) (value : Word) : Store n :=
  {s with locals := Function.update s.locals i value}

def Store.pay (s : Store n) (d : Funding.Grade) : Store n :=
  {s with heap := s.heap.pay d}

structure Binding (n : ℕ) where
  read : Store n → Option Word
  place : Option (Fin n)

def Binding.slot (i : Fin n) : Binding n := ⟨fun s => some (s.locals i), some i⟩

def Binding.value (f : Store n → Option Word) : Binding n := ⟨f, none⟩

def Binding.under (b : Binding n) : Binding (n+1) :=
  ⟨fun s => b.read s.pop, b.place.map Fin.succ⟩

abbrev Env (m n : ℕ) := Fin m → Binding n

def Env.under (env : Env m n) : Env (m+1) (n+1) :=
  Fin.cases (Binding.slot 0) fun i => (env i).under

inductive Op where
  | binary (op : Binary)
  | compare (op : Comparison)

def Op.eval : Op → Word → Word → Word
  | .binary op, x, y => op.evaluate x y
  | .compare op, x, y => booleanWord (op.evaluate x y)

inductive Expr (m : ℕ) where
  | const (k : Word)
  | var (i : Fin m)
  | size (a : View)
  | get (a : View) (i : Expr m)
  | shift (op : Shift) (e : Expr m) (k : Fin 64)
  | pair (op : Op) (left right : Expr m)

abbrev Subst (m n : ℕ) := Fin m → Expr n

namespace Expr

def meaning (env : Env m n) : Expr m → Binding n
  | .const k => .value fun _ => some k
  | .var i => env i
  | .size a => .value fun s => some (s.heap.count a)
  | .get a i => .value fun s => ((i.meaning env).read s).bind (s.heap.get a)
  | .shift op e k => .value fun s =>
    ((e.meaning env).read s).map fun w => op.evaluate w k.val
  | .pair op x y => .value fun s =>
    ((x.meaning env).read s).bind fun l =>
      ((y.meaning env).read s).map fun r => op.eval l r

def bind (σ : Subst m n) : Expr m → Expr n
  | .const k => .const k
  | .var i => σ i
  | .size a => .size a
  | .get a i => .get a (i.bind σ)
  | .shift op e k => .shift op (e.bind σ) k
  | .pair op x y => .pair op (x.bind σ) (y.bind σ)

def weaken (e : Expr n) : Expr (n+1) := e.bind fun i => .var i.succ

def eval (e : Expr n) := (e.meaning Binding.slot).read

theorem meaning_bind (σ : Subst l m) (env : Env m n) (e : Expr l) :
    (e.bind σ).meaning env = e.meaning (fun i => (σ i).meaning env) := by
  induction e <;> simp_all only [bind, meaning]

theorem bind_bind (σ : Subst l m) (τ : Subst m n) (e : Expr l) :
    (e.bind σ).bind τ = e.bind (fun i => (σ i).bind τ) := by
  induction e <;> simp_all only [bind]

theorem meaning_weaken (e : Expr n) :
    e.weaken.meaning Binding.slot = (e.meaning Binding.slot).under := by
  induction e with
  | var | const | size => rfl
  | get a i ih =>
    change Binding.value (fun s => ((i.weaken.meaning Binding.slot).read s).bind (s.heap.get a)) = _
    rw [ih]
    rfl
  | shift op e k ih =>
    change Binding.value (fun s => ((e.weaken.meaning Binding.slot).read s).map
      (fun x => op.evaluate x k.val)) = _
    rw [ih]
    rfl
  | pair op x y hx hy =>
    change Binding.value (fun s => ((x.weaken.meaning Binding.slot).read s).bind fun l =>
      ((y.weaken.meaning Binding.slot).read s).map fun r => op.eval l r) = _
    rw [hx, hy]
    rfl

end Expr

def Subst.under (σ : Subst m n) : Subst (m+1) (n+1) :=
  Fin.cases (.var 0) fun i => (σ i).weaken

def Subst.meaning (σ : Subst m n) : Env m n := fun i => (σ i).meaning Binding.slot

theorem Subst.under_meaning (σ : Subst m n) :
    σ.under.meaning = σ.meaning.under := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (σ i).meaning_weaken

/-- An application composes syntax environments. Reads are still made at
the time of use and an assignment sees the argument's original location. -/
theorem Subst.apply_meaning (σ : Subst m n) (args : Subst l m) :
    Subst.meaning (fun i => (args i).bind σ) = fun i => (args i).meaning σ.meaning := by
  funext i
  exact Expr.meaning_bind σ Binding.slot (args i)

/-- The Boolean index marks positions that inherit the surrounding loop's
exit. A loop binds its own exit. A pause and a non-final sequence component
cannot leave the surrounding loop. -/
inductive Cmd : ℕ → Bool → Type where
  | skip {m : ℕ} {tail : Bool} : Cmd m tail
  | letCell {m : ℕ} {tail : Bool} (init : Expr m) (body : Cmd (m+1) tail) : Cmd m tail
  | set {m : ℕ} {tail : Bool} (place : Fin m) (value : Expr m) : Cmd m tail
  | put {m : ℕ} {tail : Bool} (a : View) (index value : Expr m) : Cmd m tail
  | seq {m : ℕ} {tail : Bool} (first : Cmd m false) (rest : Cmd m tail) : Cmd m tail
  | branch {m : ℕ} {tail : Bool} (test : Expr m) (yes no : Cmd m tail) : Cmd m tail
  | paid {m : ℕ} {tail : Bool} (price : Funding.Grade) (body : Cmd m true) (pause : Cmd m false) : Cmd m tail
  | leave {m : ℕ} : Cmd m true
  | ret {m : ℕ} {tail : Bool} (value : Expr m) : Cmd m tail
  | apply {m arity : ℕ} {tail : Bool} (body : Cmd arity tail) (arguments : Subst arity m) : Cmd m tail

inductive Signal : Bool → Type where
  | next {tail : Bool} : Signal tail
  | leave : Signal true
  | ret {tail : Bool} (status : ExitStatus) (value : Word) : Signal tail

def invalid : Signal tail := .ret .invalidInput ExitStatus.invalidInput.word

/-- Evaluate a store's two expressions against one snapshot. Both reads
are pure, and both faults give invalid input without touching a byte. -/
def writing (s : Store n) (a : View) (index value : Option Word) : Option Heap :=
  index.bind fun i => value.bind fun v => s.heap.put a i v

theorem writing_value_first (s : Store n) (a : View) (index value : Option Word) :
    writing s a index value = value.bind (fun v => index.bind fun i => s.heap.put a i v) := by
  cases index <;> cases value <;> rfl

/-- Big-step semantics over lexical stores. An entry tests its price
before the body. A continuing body starts another entry, a leaving body
reaches the common successor, and a return bypasses it. -/
inductive Run : {m n : ℕ} → {tail : Bool} →
    Env m n → Cmd m tail → Store n → Store n → Signal tail → Prop where
  | skip {m n : ℕ} {tail : Bool} (ρ : Env m n) (s : Store n) : Run (tail := tail) ρ .skip s s .next
  | leave {m n : ℕ} (ρ : Env m n) (s : Store n) : Run ρ .leave s s .leave
  | ret {m n : ℕ} {tail : Bool} {ρ : Env m n} {s : Store n} {e : Expr m} {v : Word}
      (value : (e.meaning ρ).read s = some v) :
      Run (tail := tail) ρ (.ret e) s s (.ret .completed v)
  | retFault {m n : ℕ} {tail : Bool} {ρ : Env m n} {s : Store n} {e : Expr m}
      (fault : (e.meaning ρ).read s = none) :
      Run (tail := tail) ρ (.ret e) s s invalid
  | set {m n : ℕ} {tail : Bool} {ρ : Env m n} {s : Store n} {x : Fin m} {i : Fin n} {e : Expr m} {v : Word}
      (target : (ρ x).place = some i) (value : (e.meaning ρ).read s = some v) :
      Run (tail := tail) ρ (.set x e) s (s.set i v) .next
  | setFault {m n : ℕ} {tail : Bool} {ρ : Env m n} {s : Store n} {x : Fin m} {e : Expr m}
      (fault : (e.meaning ρ).read s = none) :
      Run (tail := tail) ρ (.set x e) s s invalid
  | put {m n : ℕ} {tail : Bool} {ρ : Env m n} {s : Store n} {a : View} {i v : Expr m} {h : Heap}
      (write : writing s a ((i.meaning ρ).read s) ((v.meaning ρ).read s) = some h) :
      Run (tail := tail) ρ (.put a i v) s {s with heap := h} .next
  | putFault {m n : ℕ} {tail : Bool} {ρ : Env m n} {s : Store n} {a : View} {i v : Expr m}
      (fault : writing s a ((i.meaning ρ).read s) ((v.meaning ρ).read s) = none) :
      Run (tail := tail) ρ (.put a i v) s s invalid
  | letCell {m n : ℕ} {tail : Bool} {ρ : Env m n} {s : Store n} {t : Store (n+1)} {e : Expr m}
      {body : Cmd (m+1) tail} {v : Word} {exit : Signal tail}
      (value : (e.meaning ρ).read s = some v) (next : Run ρ.under body (s.push v) t exit) :
      Run ρ (.letCell e body) s t.pop exit
  | letFault {m n : ℕ} {tail : Bool} {ρ : Env m n} {s : Store n} {e : Expr m} (body : Cmd (m+1) tail)
      (fault : (e.meaning ρ).read s = none) :
      Run ρ (.letCell e body) s s invalid
  | seq {m n : ℕ} {tail : Bool} {ρ : Env m n} {s t u : Store n} {a : Cmd m false}
      {b : Cmd m tail} {exit : Signal tail}
      (first : Run ρ a s t .next) (rest : Run ρ b t u exit) :
      Run ρ (.seq a b) s u exit
  | stopped {m n : ℕ} {tail : Bool} {ρ : Env m n} {s t : Store n} {a : Cmd m false}
      {tag : ExitStatus} {v : Word} (b : Cmd m tail)
      (first : Run ρ a s t (.ret tag v)) :
      Run ρ (.seq a b) s t (.ret tag v)
  | branch {m n : ℕ} {tail : Bool} {ρ : Env m n} {s t : Store n} {e : Expr m} {yes no : Cmd m tail}
      {v : Word} {exit : Signal tail}
      (test : (e.meaning ρ).read s = some v)
      (arm : Run ρ (if v = 0 then no else yes) s t exit) :
      Run ρ (.branch e yes no) s t exit
  | testFault {m n : ℕ} {tail : Bool} {ρ : Env m n} {s : Store n} {e : Expr m} (yes no : Cmd m tail)
      (fault : (e.meaning ρ).read s = none) :
      Run ρ (.branch e yes no) s s invalid
  | apply {m n arity : ℕ} {tail : Bool} {ρ : Env m n} {s t : Store n} {body : Cmd arity tail}
      {args : Subst arity m} {exit : Signal tail}
      (call : Run (fun i => (args i).meaning ρ) body s t exit) :
      Run ρ (.apply body args) s t exit
  | pause {m n : ℕ} {tail : Bool} {ρ : Env m n} {s t : Store n} {d : Funding.Grade}
      (body : Cmd m true) {handler : Cmd m false}
      (short : ¬ d.units.toNat ≤ s.heap.credit)
      (next : Run ρ handler s t .next) :
      Run (tail := tail) ρ (.paid d body handler) s t .next
  | pauseReturn {m n : ℕ} {tail : Bool} {ρ : Env m n} {s t : Store n} {d : Funding.Grade}
      (body : Cmd m true) {handler : Cmd m false} {tag : ExitStatus} {v : Word}
      (short : ¬ d.units.toNat ≤ s.heap.credit)
      (stop : Run ρ handler s t (.ret tag v)) :
      Run (tail := tail) ρ (.paid d body handler) s t (.ret tag v)
  | again {m n : ℕ} {tail : Bool} {ρ : Env m n} {s t u : Store n} {d : Funding.Grade}
      {body : Cmd m true} {handler : Cmd m false} {exit : Signal tail}
      (fits : d.units.toNat ≤ s.heap.credit)
      (bodyRun : Run ρ body (s.pay d) t .next)
      (rest : Run ρ (.paid d body handler) t u exit) :
      Run ρ (.paid d body handler) s u exit
  | paidLeave {m n : ℕ} {tail : Bool} {ρ : Env m n} {s t : Store n} {d : Funding.Grade}
      {body : Cmd m true} (handler : Cmd m false)
      (fits : d.units.toNat ≤ s.heap.credit)
      (bodyRun : Run ρ body (s.pay d) t .leave) :
      Run (tail := tail) ρ (.paid d body handler) s t .next
  | paidReturn {m n : ℕ} {tail : Bool} {ρ : Env m n} {s t : Store n} {d : Funding.Grade}
      {body : Cmd m true} (handler : Cmd m false) {tag : ExitStatus} {v : Word}
      (fits : d.units.toNat ≤ s.heap.credit)
      (bodyRun : Run ρ body (s.pay d) t (.ret tag v)) :
      Run (tail := tail) ρ (.paid d body handler) s t (.ret tag v)

end Mettapedia.Machines.TIsa.RegionWords
