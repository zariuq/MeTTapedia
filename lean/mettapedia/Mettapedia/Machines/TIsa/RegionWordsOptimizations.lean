module

public import Mettapedia.Machines.TIsa.RegionWordsCorrectness

/-!
# Realizations of region guards, masks and destination reuse

The source observes the memory and receipt on every path. On a normal
continuation the live local registers must also agree. A failed operation
may have destroyed its destination, so the observation of a terminal
failure is the one defined by WordLiveness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution FundedLoop


variable {m n : ℕ} {ρ : Places n} {x : Store n} {s t : State}
    {d : Reg} {free : List Reg} {code : Code}

/-- The product is a natural number even when the index is a full
unsigned word. No successor or product is computed modulo a word. -/
theorem index_guard (i width bytes : ℕ) (positive : 0 < width) :
    (i + 1) * width ≤ bytes ↔ i < bytes / width :=
  (Nat.le_div_iff_mul_le positive).symm

theorem View.positive (a : View) : 0 < a.width.bytes := by
  cases a.width <;> decide

theorem Heap.address_iff (h : Heap) (a : View) (index : Word) (addr : ℕ) :
    h.address a index = some addr ↔
      index < h.count a ∧ addr = (h.regions a.region).base.toNat + index.toNat * a.width.bytes := by
  rw [BitVec.lt_def, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (lt_of_le_of_lt (Nat.div_le_self _ _) (h.regions a.region).length.isLt)]
  rw [← index_guard index.toNat _ _ a.positive, Nat.add_mul, Nat.one_mul]
  dsimp only [address]
  split <;> simp_all [eq_comm]

/-- Every in-range element has a non-wrapping scaled address. The shift
comparison tests exactly the same predicate as the full formation and
access checks, even for a byte length with a partial final element. -/
theorem View.shift_guard (a : View) (h : Heap) (i : Word)
    (fits : (h.regions a.region).base.toNat + (h.regions a.region).length.toNat < 2 ^ 64) :
    (((a.pointer (h.regions a.region) i).bind fun ptr =>
      (h.regions a.region).access? ptr 0 a.width.bytes).isSome = true) ↔
      i < (h.regions a.region).length >>> a.scale.val := by
  rw [a.pointer_access h i fits, a.count_eq, Option.isSome_iff_exists]
  simp [Heap.address_iff]

/-- A modular guard would accept an overflowing index. -/
theorem modular_guard_counterexample :
    ((0xffffffffffffffff#64 + 1) * 8 ≤ 0#64) ∧
    ¬ ((0xffffffffffffffff#64).toNat + 1) * 8 ≤ 0 := by decide

theorem low_mask (x : Word) (bits : ℕ) (limit : bits ≤ 64) :
    x &&& BitVec.ofNat 64 (2^bits - 1) = BitVec.ofNat 64 (x.toNat % 2^bits) := by
  have fits : 2^bits ≤ (2:ℕ)^64 := Nat.pow_le_pow_right (by decide) limit
  have mask : 2^bits - 1 < (2:ℕ)^64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le x.toNat (2^bits)) x.isLt)]

/-- Extraction realizes the literal mask on the actual word machine,
including when the destination aliases the source. -/
theorem Code.mask_extract (dst src : Reg) (bits : ℕ) (positive : 0 < bits)
    (limit : bits ≤ 64) (s : State) :
    run (pair (.binary .band) dst src (.immediate (BitVec.ofNat 64 (2^bits - 1)))) s =
      run (basic (.extract .u64 dst src 0 bits)) s := by
  rw [pair_run, BinaryOperand.value, Op.eval, Binary.evaluate, low_mask _ bits limit,
      basic_run, execute_instruction]
  simp only [instruction, scalarInstruction, Instruction.destination?, Instruction.reads, List.map_cons,
    List.map_nil, ScalarInstructions.evaluate, Nat.zero_add, positive, limit,
    and_self, ↓reduceIte, pow_zero, Nat.div_one, ScalarInstructions.normalize]

theorem Code.mask32 (dst src : Reg) (s : State) :
    run (pair (.binary .band) dst src (.immediate 4294967295)) s =
      run (basic (.extract .u64 dst src 0 32)) s :=
  mask_extract dst src 32 (by decide) (by decide) s

namespace Expr

/-- Compute support *after* specialization. Even a variable used only as
the index of a read must keep its old value. -/
def mentions (i : Fin n) : Expr n → Bool
  | .var j => decide (i = j)
  | .get _ e | .shift _ e _ => e.mentions i
  | .pair _ x y => x.mentions i || y.mentions i
  | .const _ | .size _ => false

theorem independent (i : Fin n) (e : Expr n) (absent : e.mentions i = false)
    (x : Store n) (v : Word) : e.eval (x.set i v) = e.eval x := by
  induction e with
  | const | size => rfl
  | var j =>
    have ne : j ≠ i := by simpa [mentions, ne_comm] using absent
    change some (Function.update x.locals i v j) = some (x.locals j)
    rw [Function.update_of_ne ne]
  | get a e ih =>
    change (e.eval (x.set i v)).bind (x.heap.get a) = (e.eval x).bind (x.heap.get a)
    rw [ih absent]
  | shift op e k ih => rw [eval_shift, eval_shift, ih absent]
  | pair op a b ia ib =>
    simp only [mentions, Bool.or_eq_false_iff] at absent
    rw [eval_pair, eval_pair, ia absent.1, ib absent.2]

theorem alias_counterexample (x : Store n) (i : Fin n) (v : Word) (changed : v ≠ x.locals i) :
    (var i).eval (x.set i v) ≠ (var i).eval x := by
  change some (Function.update x.locals i v i) ≠ some (x.locals i)
  rw [Function.update_self]
  exact fun eq => changed (Option.some.inj eq)

end Expr

theorem Realizes.edited (h : Realizes ρ x s) (l : Layout ρ free) (i : Fin n) (v : Word)
    (w : Writes (ρ i :: free) s t) (result : t.registers (ρ i) = v) :
    Realizes ρ (x.set i v) t := by
  refine ⟨?_, w.regions.trans h.regions, w.memory.trans h.bytes, w.budget.trans h.budget,
          w.spent.trans h.receipt, ?_, ?_, h.fits⟩
  · intro j
    by_cases same : j = i
    · subst j
      simpa only [Store.set, Function.update_self] using result
    · have ne : ρ j ≠ ρ i := mt (@l.distinct j i) same
      have outside : ρ j ∉ ρ i :: free := by simp [ne, l.apart j]
      rw [Store.set, w.kept _ outside, h.vars]
      exact (Function.update_of_ne same _ _).symm
  · unfold FrameWords.Coherent
    rw [w.frame, w.regions]
    exact h.coherent
  · rw [Valid, w.spent, w.budget]
    exact h.valid

def Code.commit (dst tmp : Reg) (code : Code) : Code :=
  .seq code (basic (.move .u64 dst tmp))

theorem Produced.commit {result : Option Word} (first : Produced s d free result (Code.run code s))
    (dst : Reg) : Produced s dst (d :: free) result (Code.run (Code.commit dst d code) s) := by
  obtain ⟨t, changes, done⟩ := first
  rw [Code.commit, Code.seq_run]
  cases result with
  | none =>
    rw [show Code.run code s = fail .invalidInput t from done]
    exact ⟨t, changes.cons dst, rfl⟩
  | some v =>
    obtain ⟨step, value⟩ := done
    rw [step, Structured.Flow.thenContinue, Code.move_run, value]
    exact ⟨_, (changes.cons dst).head _, rfl, Function.update_self ..⟩

theorem Produced.observes {result : Option Word} {left right : Flow}
    (a : Produced s d free result left) (b : Produced s d free result right)
    (live : Finset Reg) (outside : ∀ r ∈ live, r ∉ free) :
    WordLiveness.Observes live left right := by
  obtain ⟨u, wu, lu⟩ := a
  obtain ⟨v, wv, rv⟩ := b
  have data : WordLiveness.Storage u v :=
    ⟨wu.regions.trans wv.regions.symm, wu.frame.trans wv.frame.symm, wu.memory.trans wv.memory.symm,
     wu.budget.trans wv.budget.symm, wu.spent.trans wv.spent.symm⟩
  cases result with
  | none =>
    rw [show left = fail .invalidInput u from lu, show right = fail .invalidInput v from rv]
    exact .returned data
  | some value =>
    obtain ⟨first, reg⟩ := lu
    obtain ⟨second, other⟩ := rv
    rw [first, second]
    refine .continuing ⟨data, ?_⟩
    intro r present
    by_cases same : r = d
    · subst r
      exact reg.trans other.symm
    · have safe : r ∉ d :: free := by simp [same, outside r present]
      exact (wu.kept _ safe).trans (wv.kept _ safe).symm

/-- After computing the left operand in the destination, the temporary
pool can be reused for the right operand, provided that operand does not
read the overwritten place. The left implementation is arbitrary. -/
theorem reuse_destination {left right : Expr n} {a b : Code}
    (h : Realizes ρ x s) (l : Layout ρ (d :: free)) (i : Fin n) (op : Op)
    (absent : right.mentions i = false)
    (first : Produced s (ρ i) (d :: free) (left.eval x) (Code.run a s))
    (second : right.compile ρ d free = some b) :
    Produced s (ρ i) (d :: free) ((Expr.pair op left right).eval x)
      (Code.run (.seq a (.seq b (Code.pair op (ρ i) (ρ i) (.register d)))) s) := by
  rw [Expr.eval_pair]
  apply Produced.then_run first
  intro t w writes saved _
  have ready := h.edited l i w writes saved
  have effect := Produced.right op (l.apart i) (Expr.correct _ l ready second)
  rw [right.independent i absent x w, saved] at effect
  exact effect

/-- A concrete alternative to computing the entire pair in scratch.
Both subexpressions now use the same scratch registers. The right operand
may fail after the early write, so only storage and the result are
compared at terminal failures. -/
theorem compiled_reuse {left right : Expr n} {a b : Code}
    (h : Realizes ρ x s) (l : Layout ρ (d :: free)) (i : Fin n) (op : Op)
    (absent : right.mentions i = false)
    (first : left.compile ρ d free = some a)
    (second : right.compile ρ d free = some b)
    (original : (Expr.pair op left right).compile ρ d free = some code)
    (live : Finset Reg) (outside : ∀ r ∈ live, r ∉ d :: free) :
    WordLiveness.Observes live
      (Code.run (.seq (Code.commit (ρ i) d a) (.seq b (Code.pair op (ρ i) (ρ i) (.register d)))) s)
      (Code.run (Code.commit (ρ i) d code) s) := by
  have written := (Expr.correct left l h first).commit (ρ i)
  have short := reuse_destination (left := left) h l i op absent written second
  exact short.observes ((Expr.correct _ l h original).commit (ρ i)) live outside

/-- A self-update with a literal requires no scratch register at all. -/
theorem direct_literal (h : Realizes ρ x s) (i : Fin n) (op : Op) (k : Word) :
    Produced s (ρ i) [] ((Expr.pair op (.var i) (.const k)).eval x)
      (Code.run (Code.pair op (ρ i) (ρ i) (.immediate k)) s) := by
  rw [Code.pair_run, h.vars, BinaryOperand.value]
  exact Produced.write ..

/-! ## Assignment through a nested closure -/

namespace Examples

def increment : Cmd 1 false :=
  .set 0 (.pair (.binary .add) (.var 0) (.const 1))

/-- The caller's cell becomes index one under the local. The callee
increments that outer cell and the caller then adds the inner cell. -/
def nested : Cmd 1 false :=
  .letCell (.const 7) (.seq (.apply increment fun _ => .var 1)
    (.set 1 (.pair (.binary .add) (.var 1) (.var 0))))

def inside (x : Store 1) : Store 2 :=
  ((x.push 7).set 1 (x.locals 0 + 1)).set 1 (x.locals 0 + 1 + 7)

theorem nested_run (x : Store 1) :
    Run Binding.slot nested x (inside x).pop .next := by
  apply Run.letCell (v := 7) (t := inside x) rfl
  apply Run.seq (t := (x.push 7).set 1 (x.locals 0 + 1))
  · apply Run.apply
    exact Run.set (i := 1) rfl rfl
  · exact Run.set (i := 1) rfl rfl

/-- An arbitrary caller and its heap, with no restriction on the initial
temporary values. Only three temporaries are needed. -/
theorem nested_lowered (x : Store 1) (s : State) (ready : Realizes (fun _ => 1) x s) :
    ∃ c t, nested.compile Expr.var (fun _ => 1) [2,3,4] = some c ∧
      Code.run c s = .continuing t ∧ t.registers 1 = x.locals 0 + 1 + 7 ∧
      t.memory = s.memory ∧ t.spent = s.spent := by
  have success : (nested.compile Expr.var (fun _ => 1) [2,3,4]).isSome = true := by decide
  obtain ⟨c, compiled⟩ := Option.isSome_iff_exists.mp success
  have l : Layout (n := 1) (fun _ => 1) [2,3,4] := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, ?_, by decide, by decide⟩
    · intro
      decide
    · intro
      decide
  obtain ⟨t, after, run⟩ := (nested_run x).compositional (σ := Expr.var) rfl l ready compiled (.ofStmt .skip)
  exact ⟨c, t, compiled, run, after.vars 0, after.bytes.trans ready.bytes.symm,
         after.receipt.trans ready.receipt.symm⟩

/-- A value can be read but passing a literal to a mutable parameter
cannot manufacture a place. -/
theorem literal_assignment_refused (ρ : Places 0) :
    (Cmd.apply increment (fun _ => .const 42) : Cmd 0 false).compile Fin.elim0 ρ [1] = none := by
  simp [Cmd.compile, increment, Expr.bind, Expr.place]

theorem premature_reuse_changes_value (x : Store 1) (old : x.locals 0 = 9) :
    let op := Expr.pair (.binary .add) (.const 1) (.var 0)
    op.eval x = some 10 ∧ op.eval (x.set 0 1) = some 2 := by
  dsimp only
  constructor
  · change some (1 + x.locals 0) = some (10 : Word)
    rw [old]
    rfl
  · rfl

end Examples

/-! ## Fusing a finite prefix of a priced loop -/

/-- The continuation after any number of uninterrupted entries can be
chosen independently of the prefix. This includes a pause, a return, a
fault and another successful entry. -/
theorem Run.paid_prefix {env : Env m n} {price : Funding.Grade} {body : Cmd m true}
    {pause : Cmd m false} {last : Store n} {tail : Bool} {exit : Signal tail}
    (path : ℕ → Store n) (count : ℕ)
    (steps : ∀ j < count, price.units.toNat ≤ (path j).heap.credit ∧
      Run env body ((path j).pay price) (path (j+1)) .next)
    (suffix : Run env (.paid price body pause) (path count) last exit) :
    Run env (.paid price body pause) (path 0) last exit := by
  induction count generalizing path with
  | zero => exact suffix
  | succ k ih =>
    obtain ⟨fits, first⟩ := steps 0 (Nat.zero_lt_succ k)
    apply Run.again fits first
    exact ih (fun j => path (j+1)) (fun j hj => steps (j+1) (by omega)) suffix

namespace Scan

def price : Funding.Grade := ⟨1, by decide⟩

/-- The two stopping cases can run different continuations. Neither is
inspected by the block test. -/
def body (r : Region) (cursor : Fin n) (sentinel : BitVec 8)
    (finished found : Cmd n true) : Cmd n true :=
  .branch (.pair (.compare .equal) (.var cursor) (.size ⟨r, .byte⟩)) finished
    (.branch (.pair (.compare .equal) (.get ⟨r, .byte⟩ (.var cursor)) (.const (sentinel.zeroExtend 64)))
      found (.set cursor (.pair (.binary .add) (.var cursor) (.const 1))))

def loop (r : Region) (i : Fin n) (sentinel : BitVec 8) (finished found : Cmd n true)
    (pause : Cmd n false) : Cmd n false := .paid price (body r i sentinel finished found) pause

def advance (x : Store n) (i : Fin n) (count : ℕ) : Store n :=
  {locals := Function.update x.locals i (x.locals i + BitVec.ofNat 64 count)
   heap := {x.heap with spent := x.heap.spent + BitVec.ofNat 64 count}}

theorem zero (x : Store n) (i : Fin n) : advance x i 0 = x := by
  simp [advance, Function.update_eq_self]

theorem add (x : Store n) (i : Fin n) (j k : ℕ) :
    advance (advance x i j) i k = advance x i (j+k) := by
  simp only [advance, Function.update_self, Function.update_idem, BitVec.ofNat_add, BitVec.add_assoc]

/-- Test from the original memory. Missing or matching bytes both stop
the trial. The actual scalar entry decides what happens in either case. -/
def clearByte (sentinel : BitVec 8) : Option (BitVec 8) → Bool
  | some b => b != sentinel
  | none => false

def permit (x : Store n) (r : Region) (i : Fin n) (sentinel : BitVec 8) (count : ℕ) : Bool :=
  let c := x.heap.regions r
  let pos := (x.locals i).toNat
  decide (c.mode ≠ .absent ∧ pos + count ≤ c.length.toNat ∧ count ≤ x.heap.credit) &&
    (List.range count).all (fun j => clearByte sentinel (x.heap.memory (c.base.toNat + (pos+j))))

structure Clear (x : Store n) (r : Region) (i : Fin n) (sentinel : BitVec 8) (count : ℕ) : Prop where
  live : (x.heap.regions r).mode ≠ .absent
  room : (x.locals i).toNat + count ≤ (x.heap.regions r).length.toNat
  covered : count ≤ x.heap.credit
  bytes : ∀ j < count, ∃ b, x.heap.memory
    ((x.heap.regions r).base.toNat + ((x.locals i).toNat + j)) = some b ∧ b ≠ sentinel

variable {r : Region} {i : Fin n} {sentinel : BitVec 8} {count : ℕ}

theorem permit_iff : permit x r i sentinel count = true ↔ Clear x r i sentinel count := by
  have lane (b : Option (BitVec 8)) : clearByte sentinel b = true ↔ ∃ v, b = some v ∧ v ≠ sentinel := by
    cases b <;> simp [clearByte]
  simp only [permit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, lane]
  exact ⟨fun ⟨⟨mode, room, credit⟩, bytes⟩ => ⟨mode, room, credit, bytes⟩,
         fun h => ⟨⟨h.live, h.room, h.covered⟩, h.bytes⟩⟩

private theorem toNat_add {v : Word} {k : ℕ} (fits : v.toNat + k < 2 ^ 64) :
    (v + BitVec.ofNat 64 k).toNat = v.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt fits]

theorem Clear.exact (pass : Clear x r i sentinel count) {j : ℕ} (le : j ≤ count) :
    ((advance x i j).locals i).toNat = (x.locals i).toNat + j ∧
    (advance x i j).heap.spent.toNat = x.heap.spent.toNat + j := by
  have room := pass.room
  have covered := pass.covered
  have limit := (x.heap.regions r).length.isLt
  have budget := x.heap.budget.isLt
  have spent := x.heap.spent.isLt
  unfold Heap.credit at covered
  simp only [advance, Function.update_self]
  exact ⟨toNat_add (by omega), toNat_add (by omega)⟩

private theorem word_ne {x y : Word} (lt : x < y) : x ≠ y := by
  intro eq
  subst y
  rw [BitVec.lt_def] at lt
  exact Nat.lt_irrefl _ lt

private theorem widen_ne {a b : BitVec 8} (hne : a ≠ b) : a.zeroExtend 64 ≠ b.zeroExtend 64 := by
  intro eq
  have same := congrArg BitVec.toNat eq
  have low := a.isLt
  have high := b.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)] at same
  exact hne (BitVec.eq_of_toNat_eq same)

theorem one (x : Store n) (finished found : Cmd n true)
    (live : (x.heap.regions r).mode ≠ .absent)
    (inside : (x.locals i).toNat < (x.heap.regions r).length.toNat)
    (ok : ∃ b, x.heap.memory ((x.heap.regions r).base.toNat + (x.locals i).toNat) = some b ∧ b ≠ sentinel) :
    Run Binding.slot (body r i sentinel finished found) (x.pay price) (advance x i 1) .next := by
  obtain ⟨b, present, different⟩ := ok
  have count : x.heap.count ⟨r, .byte⟩ = (x.heap.regions r).length := by
    apply BitVec.eq_of_toNat_eq
    simp [Heap.count, Width.bytes]
  have lt : x.locals i < x.heap.count ⟨r, .byte⟩ := by rw [count, BitVec.lt_def]; exact inside
  have addr : x.heap.address ⟨r, .byte⟩ (x.locals i) =
      some ((x.heap.regions r).base.toNat + (x.locals i).toNat) := by
    rw [Heap.address_iff]
    exact ⟨lt, by simp [Width.bytes]⟩
  have read : x.heap.get ⟨r, .byte⟩ (x.locals i) = some (b.zeroExtend 64) := by
    rw [Heap.get, ite_eq_right live, addr, Option.bind_some]
    simp [readNumber, Width.bytes, readBytes, present, packBytes]
  apply Run.branch (v := 0)
  · change some (booleanWord (x.locals i == x.heap.count ⟨r, .byte⟩)) = some 0
    simp [booleanWord, word_ne lt]
  rw [ite_eq_left rfl]
  apply Run.branch (v := 0)
  · change (x.heap.get ⟨r, .byte⟩ (x.locals i)).bind
      (fun v => some (booleanWord (v == sentinel.zeroExtend 64))) = some 0
    simp [read, booleanWord, widen_ne different]
  rw [ite_eq_left rfl]
  exact Run.set (i := i) (v := x.locals i + 1) rfl rfl

theorem Clear.prefix (pass : Clear x r i sentinel count)
    {finished found : Cmd n true} {pause : Cmd n false} {y : Store n} {signal : Signal false}
    (suffix : Run Binding.slot (loop r i sentinel finished found pause) (advance x i count) y signal) :
    Run Binding.slot (loop r i sentinel finished found pause) x y signal := by
  have entries (j : ℕ) (lt : j < count) :
      price.units.toNat ≤ (advance x i j).heap.credit ∧
      Run Binding.slot (body r i sentinel finished found) ((advance x i j).pay price)
        (advance x i (j+1)) .next := by
    obtain ⟨pos, spent⟩ := pass.exact lt.le
    constructor
    · have covered := pass.covered
      unfold Heap.credit at covered
      rw [Heap.credit, spent]
      change 1 ≤ x.heap.budget.toNat - (x.heap.spent.toNat + j)
      omega
    · rw [← add]
      apply one (advance x i j) _ _ pass.live
      · rw [pos]
        exact lt_of_lt_of_le (Nat.add_lt_add_left lt _) pass.room
      · rw [pos]
        exact pass.bytes j lt
  simpa only [zero, loop] using
    (Run.paid_prefix (fun j => advance x i j) count entries suffix)

/-- Only the cursor and the receipt need to change. In particular the
trial neither writes memory nor replaces the caller's budget. -/
def jump (s : State) (cursor : Reg) (count : ℕ) : State :=
  {s.write cursor (s.registers cursor + BitVec.ofNat 64 count) with
    spent := s.spent + BitVec.ofNat 64 count}

theorem Clear.realizes (pass : Clear x r i sentinel count)
    (l : Layout ρ free) (h : Realizes ρ x s) :
    Realizes ρ (advance x i count) (jump s (ρ i) count) := by
  have next := h.set l i (x.locals i + BitVec.ofNat 64 count)
  rw [jump, h.vars]
  refine ⟨next.vars, h.regions, h.bytes, h.budget, ?_, h.coherent, ?_, h.fits⟩
  · exact congrArg (· + BitVec.ofNat 64 count) h.receipt
  · change (s.spent + BitVec.ofNat 64 count).toNat ≤ s.budget.toNat
    rw [h.receipt, h.budget]
    change (advance x i count).heap.spent.toNat ≤ _
    rw [(pass.exact le_rfl).2]
    have covered := pass.covered
    have initial := h.within
    unfold Heap.Within at initial
    unfold Heap.credit at covered
    omega

/-- At the credit boundary the exact next action is the unpaid arm.
A sentinel or a missing byte just beyond the block is not read. -/
theorem Clear.pause (pass : Clear x r i sentinel count) (last : count = x.heap.credit)
    (finished found : Cmd n true) {handler : Cmd n false} {y : Store n} {signal : Signal false}
    (unpaid : Run Binding.slot handler (advance x i count) y signal) :
    Run Binding.slot (loop r i sentinel finished found handler) x y signal := by
  have short : ¬ price.units.toNat ≤ (advance x i count).heap.credit := by
    rw [Heap.credit, (pass.exact le_rfl).2]
    change ¬ 1 ≤ x.heap.budget.toNat - (x.heap.spent.toNat + count)
    unfold Heap.credit at last
    omega
  apply pass.prefix
  cases signal with
  | next => exact .pause _ short unpaid
  | ret => exact .pauseReturn _ short unpaid

/-- Conversely a fault in an attempted next byte is paid for. Exactly
one extra entry is charged, no later one, and no store is committed. -/
theorem Clear.missing (pass : Clear x r i sentinel count) (more : count < x.heap.credit)
    (inside : (x.locals i).toNat + count < (x.heap.regions r).length.toNat)
    (gap : x.heap.memory ((x.heap.regions r).base.toNat + ((x.locals i).toNat + count)) = none)
    (finished found : Cmd n true) (handler : Cmd n false) :
    Run Binding.slot (loop r i sentinel finished found handler) x
      ((advance x i count).pay price) invalid := by
  let t := advance x i count
  obtain ⟨pos, spent⟩ := pass.exact (j := count) le_rfl
  have enough : price.units.toNat ≤ t.heap.credit := by
    rw [Heap.credit, show t.heap.spent.toNat = _ from spent]
    change 1 ≤ x.heap.budget.toNat - (x.heap.spent.toNat + count)
    unfold Heap.credit at more
    omega
  have lt : t.locals i < t.heap.count ⟨r, .byte⟩ := by
    have len : t.heap.count ⟨r, .byte⟩ = (t.heap.regions r).length := by
      apply BitVec.eq_of_toNat_eq
      simp [Heap.count, Width.bytes]
    rw [len, BitVec.lt_def, show (t.locals i).toNat = _ from pos]
    exact inside
  have address : t.heap.address ⟨r, .byte⟩ (t.locals i) =
      some ((x.heap.regions r).base.toNat + ((x.locals i).toNat + count)) := by
    rw [Heap.address_iff, show (t.locals i).toNat = _ from pos]
    exact ⟨lt, by simp [Width.bytes, t, advance]⟩
  have read : t.heap.get ⟨r, .byte⟩ (t.locals i) = none := by
    have live : (t.heap.regions r).mode ≠ .absent := pass.live
    rw [Heap.get, ite_eq_right live, address, Option.bind_some]
    change readNumber x.heap.memory _ 1 = none
    simp [readNumber, readBytes, gap]
  apply pass.prefix
  apply Run.paidReturn handler enough
  apply Run.branch (v := 0)
  · change some (booleanWord (t.locals i == t.heap.count ⟨r, .byte⟩)) = some 0
    simp [booleanWord, word_ne lt]
  rw [ite_eq_left rfl]
  apply Run.testFault
  change (t.heap.get ⟨r, .byte⟩ (t.locals i)).bind
      (fun v => some (booleanWord (v == sentinel.zeroExtend 64))) = none
  rw [read, Option.bind_none]

/-- At any block size, including 16, an accepted trial can jump straight
to the next entry. The whole suffix has identical visible state, status
and result. A failed trial leaves the original scalar run in place. -/
theorem trial (count : ℕ) (l : Layout ρ free) (h : Realizes ρ x s)
    {finished found : Cmd n true} {pause : Cmd n false}
    (make : (loop r i sentinel finished found pause).compile Expr.var ρ free = some code) :
    (Code.run code (if permit x r i sentinel count then jump s (ρ i) count else s)).map (snapshot ρ) =
      (Code.run code s).map (snapshot ρ) := by
  split
  · rename_i passed
    have ok := permit_iff.mp passed
    have ready := ok.realizes l h
    obtain ⟨y, result, suffix⟩ := Cmd.runs _ make _ ready.within
    have whole := ok.prefix (finished := finished) (found := found) (pause := pause) suffix
    obtain ⟨t, after, fused⟩ := suffix.compositional rfl l ready make (.ofStmt .skip)
    obtain ⟨u, final, ordinary⟩ := whole.compositional (σ := Expr.var) rfl l h make (.ofStmt .skip)
    rw [show Code.run code (jump s (ρ i) count) = result.finish (.ofStmt .skip) t from fused,
        show Code.run code s = result.finish (.ofStmt .skip) u from ordinary]
    cases result <;> simp only [Signal.finish, Block.ofStmt, execute_skip, Structured.Flow.map,
      after.snapshot_eq, final.snapshot_eq]
  · rfl

/-- Number of lanes preceding the first matching byte. There is a
deliberate read of the entire block. A missing lane anywhere makes the
trial inapplicable even if an earlier byte already matched. -/
def prefixLength (mem : ByteMemory) (key : BitVec 8) : ℕ → ℕ → Option ℕ
  | _, 0 => some 0
  | base, width + 1 => do
    let this ← mem base
    let later ← prefixLength mem key (base + 1) width
    some (if this = key then 0 else later + 1)

theorem prefix_spec {mem : ByteMemory} {key : BitVec 8} {base width len : ℕ}
    (read : prefixLength mem key base width = some len) :
    len ≤ width ∧ (∀ j < len, ∃ v, mem (base + j) = some v ∧ v ≠ key) ∧
    (len < width → mem (base + len) = some key) := by
  induction width generalizing base len with
  | zero =>
    simp [prefixLength] at read
    subst len
    simp
  | succ k ih =>
    simp only [prefixLength, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at read
    obtain ⟨byte, head, n, tail, rfl⟩ := read
    obtain ⟨limit, bytes, stop⟩ := ih tail
    by_cases first : byte = key
    · simp [first, head]
    · rw [ite_eq_right first]
      refine ⟨by omega, ?_, ?_⟩
      · intro j before
        cases j with
        | zero => exact ⟨byte, head, first⟩
        | succ j =>
          rw [show base + (j+1) = base + 1 + j by omega]
          exact bytes j (by omega)
      · intro short
        rw [show base + (n+1) = base + 1 + n by omega]
        exact stop (by omega)

theorem prefix_full {mem : ByteMemory} {key : BitVec 8} {base width : ℕ}
    (all : ∀ j < width, ∃ v, mem (base + j) = some v ∧ v ≠ key) :
    prefixLength mem key base width = some width := by
  induction width generalizing base with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b, read, ne⟩ := all 0 (Nat.zero_lt_succ _)
    have rest : ∀ j < k, ∃ v, mem (base + 1 + j) = some v ∧ v ≠ key := by
      intro j before
      rw [show base + 1 + j = base + (j+1) by omega]
      exact all (j+1) (by omega)
    simp only [Nat.add_zero] at read
    simp [prefixLength, read, ih rest, ne]

def choose (x : Store n) (r : Region) (i : Fin n) (key : BitVec 8) (width : ℕ) : Option ℕ :=
  let c := x.heap.regions r
  let pos := (x.locals i).toNat
  if c.mode ≠ .absent ∧ pos + width ≤ c.length.toNat ∧ width ≤ x.heap.credit then
    prefixLength x.heap.memory key (c.base.toNat + pos) width
  else none

theorem choice {width : ℕ} (take : choose x r i sentinel width = some count) :
    Clear x r i sentinel count ∧ count ≤ width ∧ width ≤ x.heap.credit ∧
    (count < width → x.heap.memory
      ((x.heap.regions r).base.toNat + ((x.locals i).toNat + count)) = some sentinel) := by
  dsimp only [choose] at take
  split at take
  · rename_i guard
    obtain ⟨mode, length, funds⟩ := guard
    obtain ⟨le, bytes, stop⟩ := prefix_spec take
    refine ⟨⟨mode, by omega, le.trans funds, ?_⟩, le, funds, ?_⟩
    · simpa only [Nat.add_assoc] using bytes
    · simpa only [Nat.add_assoc] using stop
  · contradiction

theorem full_iff {width : ℕ} :
    choose x r i sentinel width = some width ↔ permit x r i sentinel width = true := by
  rw [permit_iff]
  refine ⟨fun take => (choice take).1, ?_⟩
  intro pass
  dsimp only [choose]
  rw [ite_eq_left ⟨pass.live, pass.room, pass.covered⟩]
  apply prefix_full
  simpa only [Nat.add_assoc] using pass.bytes

/-! ## A scalar word loop with an observable comparison register -/

/-- The direct register recipe can be placed in any word context.
The exceptional arms and the pause may observe the last comparison. -/
def wordBody (r : Region) (cursor flag : Reg) (key : BitVec 8) (finished found : Code) : Code :=
  .seq (Code.basic (.loadFrame .u64 flag (FrameWords.lengthSlot r)))
    (.seq (Code.pair (.compare .equal) flag cursor (.register flag))
      (.branch flag finished
        (.seq ((Index.scaled cursor : Index ⟨r, .byte⟩).get flag flag)
          (.seq (Code.pair (.compare .equal) flag flag (.immediate (key.zeroExtend 64)))
            (.branch flag found (Code.pair (.binary .add) cursor cursor (.immediate 1)))))))

def wordLoop (r : Region) (cursor flag : Reg) (key : BitVec 8) (finished found : Code)
    (pause : Block) : Block :=
  OpenBlock.funded price (Code.meaning (wordBody r cursor flag key finished found)) pause

private theorem overwritten (s : State) (d : Reg) (x y : Word) :
    (s.write d x).write d y = s.write d y := by
  simp [State.write, Function.update_idem]

private theorem single {s t : State} {d : Reg} {v : Word} (h : Writes [d] s t)
    (value : t.registers d = v) : t = s.write d v := by
  apply WordLiveness.Agree.all
  refine ⟨⟨h.regions, h.frame, h.memory, h.budget, h.spent⟩, ?_⟩
  intro r _
  by_cases same : r = d
  · subst r
    simp [State.write, value]
  · simpa only [State.write, Function.update_of_ne same] using h.kept r (by simp [same])

private theorem false_branch (s : State) (d : Reg) (yes no : Code) (k : Block) :
    ((Code.meaning (.branch d yes no)).plug k).run (s.write d 0) =
      ((Code.meaning no).plug k).run (s.write d 0) := by
  simp [Code.meaning, Extended.meaning, OpenBlock.branch, Block.branch, State.write]

private theorem add_cursor (s : State) (cursor : Reg) (k : Block) :
    ((Code.meaning (Code.pair (.binary .add) cursor cursor (.immediate 1))).plug k).run s =
      k.run (s.write cursor (s.registers cursor + 1)) := by
  simp only [Code.meaning, Code.pair, Extended.literal, Extended.extra, Extended.meaning, Instruction.view]
  rfl

private theorem body_step (l : Layout ρ [d]) (h : Realizes ρ x s)
    (key : BitVec 8) (finished found : Code) (k : Block)
    (live : (x.heap.regions r).mode ≠ .absent)
    (inside : (x.locals i).toNat < (x.heap.regions r).length.toNat)
    (lane : ∃ b, x.heap.memory ((x.heap.regions r).base.toNat + (x.locals i).toNat) = some b ∧ b ≠ key) :
    ((Code.meaning (wordBody r (ρ i) d key finished found)).plug k).run s =
      k.run ((s.write d 0).write (ρ i) (s.registers (ρ i) + 1)) := by
  obtain ⟨b, present, different⟩ := lane
  let c := x.heap.regions r
  let a : View := ⟨r, .byte⟩
  let p : Index a := .scaled (ρ i)
  have length : s.frameWord (FrameWords.lengthSlot r) = c.length := h.length a
  have ne := l.unbound i
  have short : s.registers (ρ i) ≠ c.length := word_ne (by rw [h.vars, BitVec.lt_def]; exact inside)
  have checkEnd :
      Code.run (Code.pair (.compare .equal) d (ρ i) (.register d)) (s.write d c.length) =
        .continuing (s.write d 0) := by
    rw [Code.pair_run, BinaryOperand.value, Op.eval, Comparison.evaluate]
    simp [State.write, Function.update_of_ne ne, short, booleanWord, Function.update_idem]
  have addr : x.heap.address a (x.locals i) = some (c.base.toNat + (x.locals i).toNat) := by
    have same : x.heap.count a = c.length := by
      apply BitVec.eq_of_toNat_eq
      simp [Heap.count, a, c, Width.bytes]
    rw [Heap.address_iff, same, BitVec.lt_def]
    exact ⟨inside, by simp [a, c, Width.bytes]⟩
  have read : x.heap.get a (x.locals i) = some (b.zeroExtend 64) := by
    rw [Heap.get, ite_eq_right live, addr, Option.bind_some]
    change readNumber x.heap.memory _ 1 = _
    simp [c, readNumber, readBytes, present, packBytes]
  have load : Code.run (p.get d d) (s.write d 0) = .continuing (s.write d (b.zeroExtend 64)) := by
    have ready := h.scratch l (Writes.refl.head 0)
    have effect := p.get_run ready d d [] l (by simp [p, Index.reads, ne.symm]) List.mem_cons_self
    rw [show p.value (s.write d 0) = x.locals i from ready.vars i, read] at effect
    obtain ⟨t, writes, run, byte⟩ := effect
    rw [run, single writes byte, overwritten]
  have compare :
      Code.run (Code.pair (.compare .equal) d d (.immediate (key.zeroExtend 64)))
        (s.write d (b.zeroExtend 64)) = .continuing (s.write d 0) := by
    rw [Code.pair_run, BinaryOperand.value, Op.eval, Comparison.evaluate]
    simp [State.write, widen_ne different, booleanWord, Function.update_idem]
  rw [wordBody, Code.seq_plug, Code.frame_run _ _ _ _ (.inl rfl), length, Structured.Flow.thenContinue,
      Code.seq_plug, checkEnd, Structured.Flow.thenContinue, false_branch,
      Code.seq_plug, load, Structured.Flow.thenContinue,
      Code.seq_plug, compare, Structured.Flow.thenContinue, false_branch, add_cursor]
  simp [State.write, Function.update_of_ne ne]

/-- Resetting the comparison register before an entry is safe only when
the entry can pay. Its first instruction then overwrites the register. -/
private theorem reset (r : Region) (cursor flag : Reg) (key : BitVec 8)
    (finished found : Code) (pause : Block) (s : State) (valid : Valid s) (fits : 0 < credit s) :
    (wordLoop r cursor flag key finished found pause).run (s.write flag 0) =
      (wordLoop r cursor flag key finished found pause).run s := by
  have now : price.units.toNat ≤ credit s := fits
  have again : price.units.toNat ≤ credit (s.write flag 0) := fits
  rw [wordLoop, OpenBlock.step _ _ _ _ (show Valid (s.write flag 0) from valid),
      OpenBlock.step _ _ _ _ valid, ite_eq_left again, ite_eq_left now]
  rw [wordBody, Code.seq_plug, Code.seq_plug,
      Code.frame_run _ _ _ _ (.inl rfl), Code.frame_run _ _ _ _ (.inl rfl)]
  have same : pay (s.write flag 0) price.units = (pay s price.units).write flag 0 := rfl
  rw [same, overwritten]
  rfl

private theorem next_entry (s : State) (c d : Reg) (ne : c ≠ d) (j : ℕ) :
    let start := (jump s c j).write d 0
    let paid := pay start price.units
    (paid.write d 0).write c (paid.registers c + 1) = (jump s c (j+1)).write d 0 := by
  dsimp only [pay, State.write, jump]
  simp only [Function.update_idem, Function.update_of_ne ne, Function.update_self, BitVec.ofNat_add]
  rw [Function.update_comm ne.symm, Function.update_idem]
  simp only [BitVec.add_assoc]
  rfl

theorem Clear.shorter (pass : Clear x r i sentinel count) {j : ℕ} (le : j ≤ count) :
    Clear x r i sentinel j :=
  ⟨pass.live, (Nat.add_le_add_left le _).trans pass.room, le.trans pass.covered,
    fun k hk => pass.bytes k (lt_of_lt_of_le hk le)⟩

/-- All registers, including the comparison register, match at the
scalar re-entry. This allows handler code to use that register directly. -/
theorem Clear.word_prefix (pass : Clear x r i sentinel count) (l : Layout ρ [d])
    (h : Realizes ρ x s) (finished found : Code) (pause : Block) (funds : 0 < x.heap.credit) :
    (wordLoop r (ρ i) d sentinel finished found pause).run ((jump s (ρ i) count).write d 0) =
      (wordLoop r (ρ i) d sentinel finished found pause).run s := by
  induction count with
  | zero =>
    have same : jump s (ρ i) 0 = s := by simp [jump, State.write, Function.update_eq_self]
    rw [same]
    exact reset _ _ _ _ _ _ _ _ h.valid (by rw [h.credit_eq]; exact funds)
  | succ j ih =>
    let a := advance x i j
    let t := (jump s (ρ i) j).write d 0
    have short := pass.shorter (Nat.le_succ j)
    have ready : Realizes ρ a t := (short.realizes l h).scratch l (Writes.refl.head 0)
    obtain ⟨pos, spent⟩ := pass.exact (Nat.le_succ j)
    have enough : price.units.toNat ≤ a.heap.credit := by
      have total := pass.covered
      unfold Heap.credit at total
      rw [Heap.credit, show a.heap.spent.toNat = _ from spent]
      change 1 ≤ x.heap.budget.toNat - (x.heap.spent.toNat + j)
      omega
    have inside : (a.locals i).toNat < (a.heap.regions r).length.toNat := by
      rw [show (a.locals i).toNat = _ from pos]
      exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self j) _) pass.room
    have byte : ∃ b, a.heap.memory ((a.heap.regions r).base.toNat + (a.locals i).toNat) =
        some b ∧ b ≠ sentinel := by
      rw [show (a.locals i).toNat = _ from pos]
      exact pass.bytes j (Nat.lt_succ_self j)
    have step := body_step (i := i) (r := r) l (ready.paid price enough) sentinel
      finished found (wordLoop r (ρ i) d sentinel finished found pause) pass.live inside byte
    refine Eq.trans ?_ (ih short)
    symm
    rw [wordLoop, OpenBlock.step _ _ _ _ ready.valid, ready.credit_eq, ite_eq_left enough]
    exact step.trans (congrArg (wordLoop r (ρ i) d sentinel finished found pause).run
      (next_entry s (ρ i) d (l.unbound i) j))

/-- Decide the entire finite window before changing a register. When
a byte matches, only its predecessors are consumed. Even a match in lane
zero preserves the full result, since the width guard pays for the next
scalar entry. A failed trial keeps the complete original input. -/
theorem word_trial (width : ℕ) (positive : 0 < width)
    (l : Layout ρ [d]) (h : Realizes ρ x s) (r : Region) (i : Fin n) (sentinel : BitVec 8)
    (finished found : Code) (pause : Block) :
    let program := wordLoop r (ρ i) d sentinel finished found pause
    let start := match choose x r i sentinel width with
      | none => s
      | some n => (jump s (ρ i) n).write d 0
    program.run start = program.run s := by
  dsimp only
  cases test : choose x r i sentinel width with
  | none => rfl
  | some amount =>
    obtain ⟨clear, _, funds, _⟩ := choice test
    exact clear.word_prefix l h finished found pause (positive.trans_le funds)

/-- Without enough credit for even one byte, the old comparison register
can be observed immediately by the pause. A reset would change the return
value whenever that register is nonzero. -/
theorem unpaid_flag (r : Region) (cursor flag : Reg) (key : BitVec 8)
    (finished found : Code) (s : State) (valid : Valid s) (empty : credit s = 0) :
    let program := wordLoop r cursor flag key finished found (.ofStmt (.ret .completed flag))
    program.run s = .returned .completed (s.registers flag) s ∧
    program.run (s.write flag 0) = .returned .completed 0 (s.write flag 0) := by
  dsimp only
  have short : ¬ price.units.toNat ≤ credit s := by rw [empty]; decide
  have again : ¬ price.units.toNat ≤ credit (s.write flag 0) := short
  constructor
  · rw [wordLoop, OpenBlock.step _ _ _ _ valid, ite_eq_right short]
    rfl
  · rw [wordLoop, OpenBlock.step _ _ _ _ (show Valid (s.write flag 0) from valid), ite_eq_right again]
    simp [Block.ofStmt, execute_ret, State.write]

end Scan

end Mettapedia.Machines.TIsa.RegionWords
