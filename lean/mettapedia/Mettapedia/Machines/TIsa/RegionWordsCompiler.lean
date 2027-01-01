module

public import Mettapedia.Machines.TIsa.RegionWordsMemory

/-!
# Scoped lowering to paid word statements

Expression evaluation has a scratch frame. Statement compilation
reuses it across sequential commands and the two arms of a branch.
The only loops in the source are bounded by a positive price.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution FundedLoop

/-! ## Expression lowering -/

section

variable {m n : ℕ} {ρ : Places n} {x : Store n} {s : State}
    {d y : Reg} {free : List Reg} {code : Code}

namespace Produced

/-- Left-to-right composition. In particular a failed left operand
suppresses the entire computation of the right operand. -/
theorem then_run {a : Option Word} {b : Word → Option Word} {next : Code}
    (first : Produced s d free a (Code.run code s))
    (rest : ∀ t w, Writes (d :: free) s t → t.registers d = w → a = some w →
      Produced t d free (b w) (Code.run next t)) :
    Produced s d free (a.bind b) (Code.run (.seq code next) s) := by
  obtain ⟨t, writes, result⟩ := first
  rw [Code.seq_run]
  cases val : a with
  | none =>
    rw [val] at result
    exact ⟨t, writes, by rw [show Code.run code s = fail .invalidInput t from result]; rfl⟩
  | some w =>
    rw [val] at result
    obtain ⟨run, reg⟩ := result
    rw [run, Structured.Flow.thenContinue, Option.bind_some]
    obtain ⟨u, change, final⟩ := rest t w writes reg val
    exact ⟨u, writes.trans change, final⟩

theorem right {a : Option Word} (op : Op) (saved : d ∉ y :: free)
    (right : Produced s y free a (Code.run code s)) :
    Produced s d (y :: free) (a.map (op.eval (s.registers d)))
      (Code.run (.seq code (Code.pair op d d (.register y))) s) := by
  obtain ⟨t, writes, result⟩ := right
  rw [Code.seq_run]
  cases val : a with
  | none =>
    rw [val] at result
    exact ⟨t, writes.cons d, by rw [show Code.run code s = fail .invalidInput t from result]; rfl⟩
  | some w =>
    rw [val] at result
    obtain ⟨run, reg⟩ := result
    rw [run, Structured.Flow.thenContinue, Code.pair_run, BinaryOperand.value, writes.kept d saved, reg]
    exact ⟨_, (writes.cons d).head _, rfl, Function.update_self ..⟩

end Produced

namespace Expr

def literal : Expr n → Option Word
  | .const k => some k
  | _ => none

theorem literal_eval {e : Expr n} {k : Word} (h : e.literal = some k) (s : Store n) :
    e.eval s = some k := by
  cases e <;> simp only [literal, reduceCtorEq] at h
  exact h

def fixed (a : View) : Expr n → Option (Index a)
  | .const k =>
    if h : k.toNat * a.width.bytes < 2 ^ 31 then some (.fixed k h) else none
  | _ => none

theorem fixed_eval {a : View} {e : Expr n} {p : Index a} (h : e.fixed a = some p)
    (s : Store n) (t : State) : p.reads = [] ∧ e.eval s = some (p.value t) := by
  cases e <;> simp only [fixed, reduceCtorEq] at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · contradiction

/-- A direct literal needs no register for the right operand. During a
compound right operand the left result is reserved. The only other
scratch register needed at an indexed load holds the region pointer. -/
def compile (ρ : Places n) : Expr n → Reg → List Reg → Option Code
  | .const k, d, _ => some (Code.basic (.immediate .u64 d k))
  | .var i, d, _ => some (Code.basic (.move .u64 d (ρ i)))
  | .size a, d, _ =>
    let length := Code.basic (.loadFrame .u64 d (FrameWords.lengthSlot a.region))
    some (.seq length (Code.basic (.shift .rightUnsigned .u64 d d a.scale.val)))
  | .shift op e k, d, free => do
    let x ← compile ρ e d free
    return .seq x (Code.basic (.shift op .u64 d d k.val))
  | .get a i, d, free =>
    match i.fixed a with
    | some p => some (p.get d d)
    | none => match free with
      | [] => none
      | ptr :: rest => do
        let x ← compile ρ i d (ptr :: rest)
        return .seq x ((Index.scaled d : Index a).get d ptr)
  | .pair op x y, d, free => do
    let left ← compile ρ x d free
    match y.literal with
    | some k => return .seq left (Code.pair op d d (.immediate k))
    | none => match free with
      | [] => none
      | r :: rest => do
        let right ← compile ρ y r rest
        return .seq left (.seq right (Code.pair op d d (.register r)))

theorem eval_shift (op : Shift) (e : Expr n) (k : Fin 64) (x : Store n) :
    (shift op e k).eval x = (e.eval x).bind (fun w => some (op.evaluate w k.val)) := by
  change (e.eval x).map _ = _
  cases e.eval x <;> rfl

theorem eval_pair (op : Op) (l r : Expr n) (x : Store n) :
    (pair op l r).eval x =
      (l.eval x).bind (fun v => (r.eval x).map (fun w => op.eval v w)) := rfl

theorem compile_get (a : View) (i : Expr n) (ρ : Places n) (d : Reg) (free : List Reg) :
    (Expr.get a i).compile ρ d free =
      match i.fixed a with
      | some p => some (p.get d d)
      | none => match free with
        | [] => none
        | ptr :: rest => do
          let x ← compile ρ i d (ptr :: rest)
          return .seq x ((Index.scaled d : Index a).get d ptr) := by
  cases free <;> rw [compile]

theorem correct (e : Expr n) (l : Layout ρ (d :: free)) (h : Realizes ρ x s)
    (compiled : e.compile ρ d free = some code) :
    Produced s d free (e.eval x) (Code.run code s) := by
  induction e generalizing s d free code with
  | const k =>
    rw [compile] at compiled
    cases compiled
    rw [Code.immediate_run]
    exact Produced.write ..
  | var i =>
    rw [compile] at compiled
    cases compiled
    rw [Code.move_run, h.vars]
    exact Produced.write ..
  | size a =>
    rw [compile] at compiled
    cases compiled
    have narrow : a.scale.val < 64 := lt_trans a.scale.isLt (by decide)
    rw [Code.seq_run, Code.frame_run _ _ _ _ (.inl rfl), h.length a,
        Structured.Flow.thenContinue, Code.shift_run _ _ ⟨_, narrow⟩]
    simp only [State.write, Function.update_self, Shift.evaluate, a.count_eq]
    exact ⟨_, ((Writes.refl.head (r := d) _).head _), rfl, Function.update_self ..⟩
  | shift op e k ih =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff] at compiled
    obtain ⟨first, make, final⟩ := compiled
    cases final
    rw [eval_shift]
    apply Produced.then_run (ih l h make)
    intro t value _ reg _
    rw [Code.shift_run op _ k, reg]
    exact Produced.write ..
  | get a i ih =>
    rw [compile_get] at compiled
    cases fixedIndex : fixed a i with
    | some p =>
      rw [fixedIndex] at compiled
      cases compiled
      obtain ⟨unused, eval⟩ := fixed_eval fixedIndex x s
      change Produced s d free ((i.eval x).bind (x.heap.get a)) _
      rw [eval, Option.bind_some]
      exact p.get_run h d d free l (by simp [unused]) List.mem_cons_self
    | none =>
      rw [fixedIndex] at compiled
      cases free with
      | nil => contradiction
      | cons ptr rest =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at compiled
        obtain ⟨first, make, final⟩ := compiled
        cases final
        change Produced s d (ptr :: rest) ((i.eval x).bind (x.heap.get a)) _
        apply Produced.then_run (ih l h make)
        intro t value writes reg _
        have ne : d ≠ ptr := fun eq => (List.nodup_cons.mp l.fresh).1 (List.mem_cons.mpr (.inl eq))
        rw [← reg]
        exact (Index.scaled d : Index a).get_run (h.scratch l writes) d ptr _ l
          (by simp [Index.reads, ne.symm]) (by simp)
  | pair op left right il ir =>
    rw [compile, Option.bind_eq_bind, Option.bind_eq_some_iff] at compiled
    obtain ⟨first, make, more⟩ := compiled
    rw [eval_pair]
    cases literalRight : right.literal with
    | some k =>
      rw [literalRight] at more
      cases more
      rw [literal_eval literalRight x]
      apply Produced.then_run (il l h make)
      intro t value _ reg _
      rw [Code.pair_run, reg, BinaryOperand.value, Option.map_some]
      exact Produced.write ..
    | none =>
      rw [literalRight] at more
      cases free with
      | nil => contradiction
      | cons y rest =>
        simp only [Option.bind_eq_some_iff] at more
        obtain ⟨rhs, makeRight, final⟩ := more
        cases final
        apply Produced.then_run (il l h make)
        intro t value writes reg _
        rw [← reg]
        exact Produced.right op (List.nodup_cons.mp l.fresh).1 (ir l.tail (h.scratch l writes) makeRight)

theorem specialized (e : Expr m) (σ : Subst m n) (l : Layout ρ (d :: free)) (h : Realizes ρ x s)
    (compiled : (e.bind σ).compile ρ d free = some code) :
    Produced s d free ((e.meaning σ.meaning).read x) (Code.run code s) := by
  have reads := correct _ l h compiled
  rwa [eval, meaning_bind] at reads

end Expr

end

/-! ## Statement lowering -/

variable {m n : ℕ} {tail : Bool} {ρ : Places n} {x : Store n} {s : State}
    {d : Reg} {free : List Reg} {code : Code}

theorem Stored.after {a : Option Word} {b : Word → Option Heap} {next : Code}
    (l : Layout ρ (d :: free)) (h : Realizes ρ x s)
    (first : Produced s d free a (Code.run code s))
    (rest : ∀ t w, Realizes ρ x t → Writes (d :: free) s t → t.registers d = w →
      Stored ρ x (b w) (Code.run next t)) :
    Stored ρ x (a.bind b) (Code.run (.seq code next) s) := by
  obtain ⟨t, changes, result⟩ := first
  have ready := h.scratch l changes
  rw [Code.seq_run]
  cases val : a with
  | none =>
    rw [val] at result
    exact ⟨t, ready, by rw [show Code.run code s = fail .invalidInput t from result]; rfl⟩
  | some w =>
    rw [val] at result
    obtain ⟨run, reg⟩ := result
    rw [run, Structured.Flow.thenContinue, Option.bind_some]
    exact rest t w ready changes reg

def compilePut (ρ : Places n) (a : View) (index value : Expr n) : List Reg → Option Code
  | d :: ptr :: rest => do
    let first ← value.compile ρ d (ptr :: rest)
    match index.fixed a with
    | some p => some (.seq first (p.put d ptr))
    | none => match rest with
      | [] => none
      | q :: more => do
        let address ← index.compile ρ ptr (q :: more)
        some (.seq first (.seq address ((Index.scaled ptr : Index a).put d q)))
  | _ => none

theorem compilePut_correct (a : View) (i v : Expr n) (l : Layout ρ free) (h : Realizes ρ x s)
    (compiled : compilePut ρ a i v free = some code) :
    Stored ρ x (writing x a (i.eval x) (v.eval x)) (Code.run code s) := by
  match free with
  | [] | [_] => simp [compilePut] at compiled
  | d :: ptr :: rest =>
    rw [writing_value_first]
    rw [compilePut, Option.bind_eq_bind, Option.bind_eq_some_iff] at compiled
    obtain ⟨first, make, more⟩ := compiled
    have read := Expr.correct _ l h make
    have untouched := (List.nodup_cons.mp l.fresh).1
    cases fixedIndex : i.fixed a with
    | some p =>
      rw [fixedIndex] at more
      cases more
      apply Stored.after l h read
      intro t w ready _ reg
      obtain ⟨unused, eval⟩ := Expr.fixed_eval fixedIndex x t
      rw [eval, Option.bind_some, ← reg]
      exact p.put_run ready d ptr l.tail (by simp [unused]) fun eq =>
        untouched (List.mem_cons.mpr (.inl eq))
    | none =>
      rw [fixedIndex] at more
      cases rest with
      | nil => contradiction
      | cons q moreRegs =>
        simp only [Option.bind_eq_some_iff] at more
        obtain ⟨address, generate, final⟩ := more
        cases final
        apply Stored.after l h read
        intro t w ready _ reg
        apply Stored.after l.tail ready (Expr.correct _ l.tail ready generate)
        intro u j aligned changes loc
        have kept := (changes.kept d untouched).trans reg
        have apart := (List.nodup_cons.mp l.tail.fresh).1
        rw [← kept, ← loc]
        exact (Index.scaled ptr : Index a).put_run aligned d q l.tail.tail
          (by simp [Index.reads]; exact fun eq => apart (List.mem_cons.mpr (.inl eq.symm)))
          fun eq => untouched (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl eq)))

def Expr.place : Expr n → Option (Fin n)
  | .var i => some i
  | _ => none

theorem Expr.place_eq (e : Expr n) : (e.meaning Binding.slot).place = e.place := by
  cases e <;> rfl

namespace Cmd

def guard (r : Reg) : Code :=
  Code.basic (.compare .notEqual .u64 r r (.immediate 0))

/-- The arithmetic and memory code of a command uses only the currently
free registers. A local reserves its register in the rest of the block.
Applications substitute in the argument environment and generate no
argument-evaluation prelude. -/
def compile {m n : ℕ} {tail : Bool} (σ : Subst m n) (ρ : Places n) (free : List Reg) :
    Cmd m tail → Option Code
  | .skip => some .skip
  | .leave => some (Extended.extra .leave)
  | .apply body args => compile (fun i => (args i).bind σ) ρ free body
  | .letCell e body => do
    let d :: rest := free | none
    let value ← (e.bind σ).compile ρ d rest
    let next ← compile σ.under (ρ.push d) rest body
    some (.seq value next)
  | .set i e => do
    let d :: rest := free | none
    let target ← (σ i).place
    let value ← (e.bind σ).compile ρ d rest
    some (.seq value (Code.basic (.move .u64 (ρ target) d)))
  | .put a i v => do
    let update ← compilePut ρ a (i.bind σ) (v.bind σ) free
    some (.seq update .skip)
  | .seq first next => do
    let left ← compile σ ρ free first
    let right ← compile σ ρ free next
    some (.seq left right)
  | .branch test yes no => do
    let d :: rest := free | none
    let value ← (test.bind σ).compile ρ d rest
    let left ← compile σ ρ free yes
    let right ← compile σ ρ free no
    some (.seq value (.seq (guard d) (.branch d left right)))
  | .paid price body pause => do
    let b ← compile σ ρ free body
    let p ← compile σ ρ free pause
    some (Extended.funded price b p)
  | .ret e => do
    let d :: rest := free | none
    let value ← (e.bind σ).compile ρ d rest
    some (.seq value (.ret .completed d))

end Cmd

/-! ## Preservation of lexical loop scope -/

open FundedLoop.Extended

theorem Code.basic_scoped (tail : Bool) (i : Instr) : wellScoped tail (Code.basic i) = true :=
  embedded_scope _ _

theorem Code.pair_scoped (tail : Bool) (op : Op) (dst left : Reg) (right : Operand) :
    wellScoped tail (Code.pair op dst left right) = true := by
  cases op <;> cases right <;>
    simp [pair, literal, extra, wellScoped, basic_scoped]

theorem Index.setup_scoped (a : View) (p : Index a) (ptr : Reg) :
    wellScoped false (p.setup ptr) = true := by
  cases p <;> simp [setup, base, wellScoped, Code.basic_scoped]

theorem Index.get_scoped (a : View) (p : Index a) (d ptr : Reg) :
    wellScoped false (p.get d ptr) = true := by
  simp [get, setup_scoped, wellScoped, Code.basic_scoped]

theorem Index.put_scoped (a : View) (p : Index a) (d ptr : Reg) :
    wellScoped false (p.put d ptr) = true := by
  simp [put, setup_scoped, wellScoped, Code.basic_scoped]

theorem Expr.scoped (e : Expr n) (make : e.compile ρ d free = some code) :
    wellScoped false code = true := by
  induction e generalizing d free code with
  | const | var | size =>
    rw [compile] at make
    cases make
    simp [wellScoped, Code.basic_scoped]
  | shift op e k ih =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff] at make
    obtain ⟨_, first, final⟩ := make
    cases final
    simp [wellScoped, ih first, Code.basic_scoped]
  | get a i ih =>
    rw [compile_get] at make
    cases h : fixed a i with
    | some p =>
      rw [h] at make
      cases make
      exact Index.get_scoped ..
    | none =>
      rw [h] at make
      cases free with
      | nil => contradiction
      | cons ptr rest =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at make
        obtain ⟨_, first, final⟩ := make
        cases final
        simp [wellScoped, ih first, Index.get_scoped]
  | pair op left right il ir =>
    rw [compile, Option.bind_eq_bind, Option.bind_eq_some_iff] at make
    obtain ⟨_, first, more⟩ := make
    cases h : right.literal with
    | some k =>
      rw [h] at more
      cases more
      simp [wellScoped, il first, Code.pair_scoped]
    | none =>
      rw [h] at more
      cases free with
      | nil => contradiction
      | cons y rest =>
        simp only [Option.bind_eq_some_iff] at more
        obtain ⟨_, second, final⟩ := more
        cases final
        simp [wellScoped, il first, ir second, Code.pair_scoped]

theorem compilePut_scoped {a : View} {i v : Expr n}
    (make : compilePut ρ a i v free = some code) : wellScoped false code = true := by
  match free with
  | [] | [_] => simp [compilePut] at make
  | d :: ptr :: rest =>
    rw [compilePut, Option.bind_eq_bind, Option.bind_eq_some_iff] at make
    obtain ⟨_, first, more⟩ := make
    cases h : i.fixed a with
    | some p =>
      rw [h] at more
      cases more
      simp [wellScoped, Expr.scoped _ first, Index.put_scoped]
    | none =>
      rw [h] at more
      cases rest with
      | nil => contradiction
      | cons q next =>
        simp only [Option.bind_eq_some_iff] at more
        obtain ⟨_, second, final⟩ := more
        cases final
        simp [wellScoped, Expr.scoped _ first, Expr.scoped _ second, Index.put_scoped]

/-- Every successful compilation satisfies the loop-target discipline
of the existing extended word language, at the same inherited exit. -/
theorem Cmd.scoped {σ : Subst m n} {c : Cmd m tail}
    (make : c.compile σ ρ free = some code) : wellScoped tail code = true := by
  induction c generalizing n free code with
  | skip | leave =>
    rw [compile] at make
    cases make
    simp [extra, wellScoped]
  | apply _ _ ih =>
    rw [compile] at make
    exact ih make
  | ret e =>
    cases free with
    | nil => simp [compile] at make
    | cons d rest =>
      simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨_, value, rfl⟩ := make
      simp [wellScoped, Expr.scoped _ value]
  | set i e =>
    cases free with
    | nil => simp [compile] at make
    | cons d rest =>
      simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨_, _, _, value, rfl⟩ := make
      simp [wellScoped, Expr.scoped _ value, Code.basic_scoped]
  | put =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨_, update, rfl⟩ := make
    simp [wellScoped, compilePut_scoped update]
  | letCell _ _ ih =>
    cases free with
    | nil => simp [compile] at make
    | cons d rest =>
      simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨_, value, _, body, rfl⟩ := make
      simp [wellScoped, Expr.scoped _ value, ih body]
  | seq _ _ ia ib =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨_, first, _, next, rfl⟩ := make
    simp [wellScoped, ia first, ib next]
  | branch _ _ _ ia ib =>
    cases free with
    | nil => simp [compile] at make
    | cons d rest =>
      simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
      obtain ⟨_, value, _, left, _, right, rfl⟩ := make
      simp [wellScoped, Expr.scoped _ value, guard, Code.basic_scoped, ia left, ib right]
  | paid _ _ _ ia ib =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at make
    obtain ⟨_, body, _, handler, rfl⟩ := make
    simp [funded, extra, wellScoped, ia body, ib handler]

end Mettapedia.Machines.TIsa.RegionWords
