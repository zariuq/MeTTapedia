module

public import Mettapedia.Languages.MM0.Formats.MMB.ProofEncodingCorrectness

/-!
# DAG-Native MMB Proof Emission with Exact Tree-Emission Equivalence

Emits MMB proof commands directly from a topologically sorted `WitnessDAG` by caching
each DAG node's allocated heap slot (`nodeSlots : Array (Option Nat)`), visiting each
unique node at most once. A second index shares complete arguments within
one declaration. In an instantiated conclusion a reference to an argument
takes the place of traversing its syntax again.

## Main theorems

* `emit_substitution` proves that using an argument's heap address emits
  the same commands as substituting its entire expression.
* `encodeDAG_eq_encode`: for every topologically sorted `WitnessDAG` and root `root`,
  `encodeDAG` produces the exact same `(entry, proof, applications, heapSize, boundCount)`
  (or identical error) as `ProofEncoding.encode` on the unfolded tree `dag.unfold root`.
* `encodeDAG_read`: `Statements.theoremDecl terms r.entry = some d`.
* `encodeDAG_heap`: every emitted backward reference is strictly allocated before use.
* `encodeDAG_reference_allocated`: at every reachable `.ref idx` in the emitted stream,
  the MMB proof machine heap already contains cell `idx`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding

open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding

/-! ## Proof DAG representation and unfolding -/

/-- A single node in a shared MM0 proof DAG. Child indices reference strictly earlier nodes. -/
inductive DAGNode where
  | hyp (idx : Nat)
  | theoremApp (rule : Nat) (args : List Preterm) (children : List Nat)
  deriving BEq

/-- Array-backed proof DAG. -/
structure WitnessDAG where
  nodes : Array DAGNode := #[]

/-- Every child index in `dag` points strictly backwards (`c < i`). -/
def WitnessDAG.TopSorted (dag : WitnessDAG) : Prop :=
  ∀ i (hi : i < dag.nodes.size),
    match dag.nodes[i] with
    | .hyp _ => True
    | .theoremApp _ _ children => ∀ c ∈ children, c < i

/-- Unfold node `id` of `dag` to a tree-shaped `Kernel.ProofWitness` (specification). -/
def WitnessDAG.unfold (dag : WitnessDAG) (id : Nat) : ProofWitness :=
  if h : id < dag.nodes.size then
    match dag.nodes[id] with
    | .hyp idx => .hyp idx
    | .theoremApp rule args children =>
        .theoremApp rule args (children.map fun c =>
          if _ : c < id then dag.unfold c else .hyp 0)
  else .hyp 0
termination_by id

theorem WitnessDAG.unfold_hyp {dag : WitnessDAG} {id idx : Nat}
    (h : id < dag.nodes.size) (hnode : dag.nodes[id] = .hyp idx) :
    dag.unfold id = .hyp idx := by
  rw [WitnessDAG.unfold]
  simp [h, hnode]

theorem WitnessDAG.unfold_app {dag : WitnessDAG} {id rule : Nat}
    {args : List Preterm} {children : List Nat}
    (h : id < dag.nodes.size) (hnode : dag.nodes[id] = .theoremApp rule args children)
    (hlt : ∀ c ∈ children, c < id) :
    dag.unfold id = .theoremApp rule args (children.map dag.unfold) := by
  rw [WitnessDAG.unfold]
  simp only [h, ↓reduceDIte, hnode, ProofWitness.theoremApp.injEq, true_and]
  apply List.map_congr_left
  intro c hc
  simp [hlt c hc]

/-! ## DAG-native MMB emission -/

/-- Hashing only selects a bucket; lookup checks the entire preterm.
Bounded to 128 traversal steps via `ProofEncoding.hashUnifyPretermAux` so deeply
DAG-shared `Preterm`s never trigger exponential hashing in `emitArgument`. -/
def termHash (t : Preterm) : UInt64 :=
  (ProofEncoding.hashUnifyPretermAux t 128 17).2

local instance : Hashable Preterm := ⟨termHash⟩

abbrev ArgumentIndex := Std.HashMap Preterm Nat

structure DAGOutput where
  out : Output
  nodeSlots : Array (Option Nat)
  arguments : ArgumentIndex := {}

abbrev DAGEmit := StateT DAGOutput (Except String)

def liftEmit {α : Type} (x : Emit α) : DAGEmit α := fun ⟨out, nodeSlots, args⟩ =>
  match x.run out with
  | .ok (a, out') => .ok (a, ⟨out', nodeSlots, args⟩)
  | .error e => .error e

def getNodeSlot (id : Nat) : DAGEmit (Option (Option Nat)) := fun st =>
  .ok (st.nodeSlots[id]?, st)

def setNodeSlot (id slot : Nat) : DAGEmit Unit := fun st =>
  .ok ((), {st with nodeSlots := st.nodeSlots.setIfInBounds id (some slot)})

def getHypSlot (i : Nat) : DAGEmit (Option Nat) := fun st =>
  .ok (st.out.hypotheses[i]?, st)

def getKeySlot (k : Key) : DAGEmit (Option Nat) := fun st =>
  .ok (st.out.slots[k]?, st)

def incShared : DAGEmit Unit := fun st =>
  .ok ((), {st with out := {st.out with shared := st.out.shared + 1}})

def incApps : DAGEmit Unit := fun st =>
  .ok ((), {st with out := {st.out with applications := st.out.applications + 1}})

def pushHypCmd : DAGEmit Unit := fun st =>
  .ok ((), {st with out := {st.out with
    code := st.out.code.push .hyp
    hypotheses := st.out.hypotheses.push st.out.next
    next := st.out.next + 1}})

/-- Each successful heap insertion lasts for this one theorem. The key
is the full argument, including every variable number. -/
def emitArgument (n : Nat) (ds : Array Nat) (t : Preterm) : DAGEmit Nat :=
  fun ⟨out, nodes, args⟩ =>
    match args[t]? with
    | some k => (liftEmit (reference k)).run ⟨out, nodes, args⟩
    | none =>
      match (expression n ds t).run out with
      | .error e => .error e
      | .ok (k, out') => .ok (k, ⟨out', nodes, args.insert t k⟩)

/-! ## Emitting a substitution from earlier heap entries

Writing the theorem arguments gives each image of the substitution a
heap address. In the conclusion a variable stands for the entire image.
Use its address directly. For a variable at the head of a spine, retain
the ordinary operand reader, which also handles malformed applications.
-/

mutual
def instanceExpression (n : Nat) (ds slots : Array Nat) : Preterm → Preterm → Emit Nat
  | .var i, e => match slots[i]? with
    | some slot => reference slot
    | none => expression n ds e
  | .app u v, .app f x => do
    let start ← mark
    let (head, args) ← instanceOperands n ds slots u f
    let arg ← instanceExpression n ds slots v x
    internTerm start head (arg :: args)
  | _, e => expression n ds e
termination_by structural p _ => p

def instanceOperands (n : Nat) (ds slots : Array Nat) :
    Preterm → Preterm → Emit (Nat × List Nat)
  | .app u v, .app f x => do
    let (head, args) ← instanceOperands n ds slots u f
    let arg ← instanceExpression n ds slots v x
    return (head, arg :: args)
  | _, e => operands n ds e
termination_by structural p _ => p
end

mutual
/-- Emit a single DAG node, reusing its cached heap slot on any repeated visit. -/
def emitDAGNode (input : Input) (dag : WitnessDAG) (id : Nat) : DAGEmit Nat := do
  match (← getNodeSlot id) with
  | some (some slot) =>
    incShared
    liftEmit (reference slot)
  | _ =>
    if h : id < dag.nodes.size then
      let slot ← match dag.nodes[id] with
        | .hyp i => do
          let some k ← getHypSlot i | throw "MMB hypothesis index out of range"
          liftEmit (reference k)
        | .theoremApp rule args children => do
          let some decl := input.premises rule | throw "unknown MMB theorem"
          unless args.length = decl.arguments.length && children.length = decl.hypotheses.length do
            throw "wrong theorem arity"
          let start ← liftEmit mark
          let ps ← emitDAGChildren input dag id children
          let as ← args.mapM (emitArgument input.publicCount input.dummies)
          let key := Key.proof rule as ps
          if let some k ← getKeySlot key then
            incShared
            liftEmit (reuse start k)
          else
            let some result := decl.conclusion.substitute (Substitution.ofList args)
              | throw "theorem substitution failed"
            let _ ← liftEmit (instanceExpression input.publicCount input.dummies
              as.toArray decl.conclusion result)
            incApps
            liftEmit (save key (.thmSave rule))
      setNodeSlot id slot
      return slot
    else
      throw "DAG node index out of range"
termination_by (id, 1, 0)

def emitDAGChildren (input : Input) (dag : WitnessDAG) (parent : Nat) :
    List Nat → DAGEmit (List Nat)
  | [] => pure []
  | c :: cs => do
    if _ : c < parent then
      let k ← emitDAGNode input dag c
      let ks ← emitDAGChildren input dag parent cs
      return k :: ks
    else
      throw "non-topological DAG reference"
termination_by cs => (parent, 0, cs.length)
end

def emitDAG (input : Input) (hs : List Preterm) (dag : WitnessDAG) (root : Nat) : DAGEmit Unit := do
  for h in hs do
    let _ ← liftEmit (expression input.publicCount #[] h)
    pushHypCmd
  let _ ← emitDAGNode input dag root

/-- Encode a topologically sorted proof DAG directly into MMB proof commands. -/
def encodeDAG (rules : TheoremSignature) (statement : TheoremDecl)
    (dummies : Array Nat) (dag : WitnessDAG) (root : Nat) : Except String Encoded := do
  let entry ← declaration statement
  let n := entry.args.length
  let initOut : Output := {next := n, bound := entry.args.countP (·.bound)}
  let initState : DAGOutput := {out := initOut, nodeSlots := Array.replicate dag.nodes.size none}
  let (_, st) ← (emitDAG ⟨rules, n, dummies⟩ statement.hypotheses dag root).run initState
  return ⟨entry, st.out.code.toList, st.out.applications, st.out.shared, st.out.next, st.out.bound⟩

/-! ## Exact equivalence with tree emission (`ProofEncoding.encode`) -/

private theorem list_nat_beq_iff (xs ys : List Nat) : (xs.beq ys = true) ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.beq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.beq]
    | cons y ys => simp [List.beq, ih]

private theorem key_beq_iff (a b : Key) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [BEq.beq, ProofEncoding.instBEqKey.beq, list_nat_beq_iff]

instance : LawfulBEq Key where
  eq_of_beq h := (key_beq_iff _ _).mp h
  rfl := (key_beq_iff _ _).mpr rfl

@[simp] private theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

@[simp] private theorem except_bind_error {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = .error e := rfl

@[simp] private theorem except_pure_eq {ε α : Type} (a : α) :
    (pure a : Except ε α) = .ok a := rfl

@[simp] private theorem except_map_ok {ε α β : Type} (f : α → β) (a : α) :
    (f <$> (Except.ok a : Except ε α)) = .ok (f a) := rfl

@[simp] private theorem except_map_error {ε α β : Type} (f : α → β) (e : ε) :
    (f <$> (Except.error e : Except ε α)) = .error e := rfl

@[simp] private theorem stateT_run_throw {α : Type} (e : String) (s : Output) :
    (throw e : Emit α).run s = .error e := rfl

@[simp] private theorem dag_stateT_run_throw {α : Type} (e : String) (s : DAGOutput) :
    (throw e : DAGEmit α).run s = .error e := rfl

@[simp] private theorem liftEmit_run {α : Type} (x : Emit α) (s : DAGOutput) :
    (liftEmit x).run s = match x.run s.out with
      | .ok (a, out') => .ok (a, {s with out := out'})
      | .error e => .error e := by cases s; rfl

@[simp] private theorem getNodeSlot_run (id : Nat) (s : DAGOutput) :
    (getNodeSlot id).run s = .ok (s.nodeSlots[id]?, s) := by cases s; rfl

@[simp] private theorem setNodeSlot_run (id slot : Nat) (s : DAGOutput) :
    (setNodeSlot id slot).run s = .ok ((), {s with nodeSlots := s.nodeSlots.setIfInBounds id (some slot)}) := by
  cases s; rfl

@[simp] private theorem getHypSlot_run (i : Nat) (s : DAGOutput) :
    (getHypSlot i).run s = .ok (s.out.hypotheses[i]?, s) := by cases s; rfl

@[simp] private theorem getKeySlot_run (k : Key) (s : DAGOutput) :
    (getKeySlot k).run s = .ok (s.out.slots[k]?, s) := by cases s; rfl

@[simp] private theorem incShared_run (s : DAGOutput) :
    incShared.run s = .ok ((), {s with out := {s.out with shared := s.out.shared + 1}}) := by
  cases s; rfl

@[simp] private theorem incApps_run (s : DAGOutput) :
    incApps.run s = .ok ((), {s with out := {s.out with applications := s.out.applications + 1}}) := by
  cases s; rfl

@[simp] private theorem pushHypCmd_run (s : DAGOutput) :
    pushHypCmd.run s = .ok ((), {s with out := {s.out with
      code := s.out.code.push .hyp
      hypotheses := s.out.hypotheses.push s.out.next
      next := s.out.next + 1}}) := by
  cases s; rfl

@[simp] private theorem mark_run (s : Output) :
    mark.run s = .ok (⟨s.code.size, s.next⟩, s) := rfl

/-- Core emission state equivalence (all emitted fields match; `shared` statistic may differ). -/
def SameCore (a b : Output) : Prop :=
  a.code = b.code ∧ a.slots = b.slots ∧ a.next = b.next ∧
  a.bound = b.bound ∧ a.hypotheses = b.hypotheses ∧ a.applications = b.applications

theorem SameCore.refl (a : Output) : SameCore a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameCore.symm {a b : Output} (h : SameCore a b) : SameCore b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

theorem SameCore.trans {a b c : Output} (h1 : SameCore a b) (h2 : SameCore b c) : SameCore a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

/-- Monotone heap & cache growth: earlier slot assignments are never overwritten. -/
def SlotsMono (a b : Output) : Prop :=
  a.next ≤ b.next ∧ a.hypotheses = b.hypotheses ∧
  ∀ (k : Key) (v : Nat), a.slots[k]? = some v → b.slots[k]? = some v

theorem SlotsMono.refl (a : Output) : SlotsMono a a :=
  ⟨Nat.le_refl _, rfl, fun _ _ h => h⟩

theorem SlotsMono.of_code (a : Output) (c : Array ProofCmd) :
    SlotsMono a {a with code := c} :=
  ⟨Nat.le_refl _, rfl, fun _ _ h => h⟩

theorem SlotsMono.of_code_shared (a : Output) (c : Array ProofCmd) (sh : Nat) :
    SlotsMono a {a with code := c, shared := sh} :=
  ⟨Nat.le_refl _, rfl, fun _ _ h => h⟩

theorem SlotsMono.trans {a b c : Output} (h1 : SlotsMono a b) (h2 : SlotsMono b c) : SlotsMono a c :=
  ⟨Nat.le_trans h1.1 h2.1, h1.2.1.trans h2.2.1, fun k v hk => h2.2.2 k v (h1.2.2 k v hk)⟩

theorem SlotsMono.of_sameCore {a b : Output} (h : SameCore a b) : SlotsMono a b :=
  ⟨h.2.2.1 ▸ Nat.le_refl _, h.2.2.2.2.1, fun _ _ hk => h.2.1 ▸ hk⟩

private theorem array_shrink_append_len {α : Type} (a : Array α) (xs : List α) :
    (a ++ xs.toArray).shrink a.size = a := by
  apply Array.ext'
  simp

private theorem array_shrink_self {α : Type} (a : Array α) :
    a.shrink a.size = a := by
  apply Array.ext'
  simp

private theorem array_push_as_append {α : Type} (a : Array α) (x : α) :
    a.push x = a ++ #[x] := by
  apply Array.ext'
  simp

private theorem push_shrink_eq {α : Type} (a b : Array α) (n : Nat)
    (h : ∃ tail : List α, b = a ++ tail.toArray) (hn : n = a.size) :
    b.shrink n = a := by
  obtain ⟨tail, rfl⟩ := h
  subst hn
  exact array_shrink_append_len a tail

/-- An expression already interned in `o` at `slot`. -/
def CachedExpr (n : Nat) (ds : Array Nat) (o : Output) (e : Preterm) (slot : Nat) : Prop :=
  slot < o.next ∧
  ∀ s : Output, SlotsMono o s →
    (expression n ds e).run s = .ok (slot, {s with code := s.code.push (.ref slot)})

/-- An operand spine already interned in `o`. -/
def CachedOperands (n : Nat) (ds : Array Nat) (o : Output) (e : Preterm)
    (head : Nat) (args : List Nat) : Prop :=
  ∀ s : Output, SlotsMono o s →
    ∃ tail : List ProofCmd,
      (operands n ds e).run s = .ok ((head, args), {s with code := s.code ++ tail.toArray})

/-- A proof already interned in `o` at `slot`. -/
def CachedProof (input : Input) (o : Output) (p : ProofWitness) (slot : Nat) : Prop :=
  slot < o.next ∧
  ∀ s : Output, SlotsMono o s →
    ∃ sh', (witness input p).run s =
      .ok (slot, {s with code := s.code.push (.ref slot), shared := sh'})

private theorem CachedExpr.mono {n : Nat} {ds : Array Nat} {o₁ o₂ : Output} {e : Preterm} {slot : Nat}
    (h : CachedExpr n ds o₁ e slot) (hm : SlotsMono o₁ o₂) : CachedExpr n ds o₂ e slot :=
  ⟨Nat.lt_of_lt_of_le h.1 hm.1, fun s hs => h.2 s (hm.trans hs)⟩

private theorem CachedOperands.mono {n : Nat} {ds : Array Nat} {o₁ o₂ : Output} {e : Preterm}
    {head : Nat} {args : List Nat}
    (h : CachedOperands n ds o₁ e head args) (hm : SlotsMono o₁ o₂) :
    CachedOperands n ds o₂ e head args :=
  fun s hs => h s (hm.trans hs)

private theorem CachedProof.mono {input : Input} {o₁ o₂ : Output} {p : ProofWitness} {slot : Nat}
    (h : CachedProof input o₁ p slot) (hm : SlotsMono o₁ o₂) : CachedProof input o₂ p slot :=
  ⟨Nat.lt_of_lt_of_le h.1 hm.1, fun s hs => h.2 s (hm.trans hs)⟩

private theorem split_emit {α β : Type} {x : Emit α} {f : α → Emit β}
    {a b : Output} {y : β} (ok : (x >>= f).run a = .ok (y, b)) :
    ∃ z t, x.run a = .ok (z, t) ∧ (f z).run t = .ok (y, b) := by
  rw [StateT.run_bind] at ok
  cases h : x.run a with
  | error e => rw [h] at ok; cases ok
  | ok r => rw [h] at ok; exact ⟨r.1, r.2, rfl, ok⟩

private theorem reference_run_lt {i : Nat} {s : Output} (hlt : i < s.next) :
    (reference i).run s = .ok (i, {s with code := s.code.push (.ref i)}) := by
  simp [reference, StateT.run_bind, StateT.run_get, StateT.run_modify, Nat.not_le.mpr hlt]

private theorem reference_ok_inv {i r : Nat} {a b : Output}
    (ok : (reference i).run a = .ok (r, b)) :
    r = i ∧ i < a.next ∧ b = {a with code := a.code.push (.ref i)} := by
  by_cases hlt : i < a.next
  · rw [reference_run_lt hlt] at ok
    cases ok
    exact ⟨rfl, hlt, rfl⟩
  · have hge : i ≥ a.next := Nat.le_of_not_lt hlt
    simp [reference, StateT.run_bind, StateT.run_get, hge] at ok

private theorem save_slotsMono {k : Key} {c : ProofCmd} {a b : Output} {r : Nat}
    (hfresh : a.slots[k]? = none) (ok : (save k c).run a = .ok (r, b)) :
    r = a.next ∧ r < b.next ∧ b.slots[k]? = some r ∧ SlotsMono a b := by
  simp only [save, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind,
    StateT.run_pure] at ok
  cases ok
  refine ⟨rfl, Nat.lt_succ_self _, ?_, Nat.le_succ _, rfl, ?_⟩
  · simp
  · intro k' v hk'
    by_cases hEq : k' = k
    · subst hEq; rw [hfresh] at hk'; cases hk'
    · rw [Std.HashMap.getElem?_insert]
      simp [beq_false_of_ne (Ne.symm hEq), hk']

private theorem reuse_ok_inv {start : Mark} {slot r : Nat} {a b : Output}
    (ok : (reuse start slot).run a = .ok (r, b)) :
    a.next = start.next ∧ r = slot ∧ slot < a.next ∧
    b = {a with code := (a.code.shrink start.offset).push (.ref slot)} := by
  by_cases heq : a.next = start.next
  · have hstep : (reference slot).run {a with code := a.code.shrink start.offset} = .ok (r, b) := by
      simpa only [reuse, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind, heq,
        ↓reduceIte] using ok
    obtain ⟨rfl, hlt, rfl⟩ := reference_ok_inv hstep
    exact ⟨heq, rfl, hlt, rfl⟩
  · simp [reuse, StateT.run_bind, StateT.run_get, heq] at ok

private theorem reuse_run_eq {start : Mark} {slot : Nat} {s : Output}
    (heq : s.next = start.next) (hlt : slot < s.next) :
    (reuse start slot).run s = .ok (slot, {s with code := (s.code.shrink start.offset).push (.ref slot)}) := by
  rw [reuse]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, heq, ↓reduceIte, StateT.run_modify]
  simpa [heq] using reference_run_lt (s := {s with code := s.code.shrink start.offset}) hlt

private theorem variableSlot_cached {n : Nat} {ds : Array Nat} {i r : Nat} {a b : Output}
    (ok : (variableSlot n ds i).run a = .ok (r, b)) :
    SlotsMono a b ∧ CachedExpr n ds b (.var i) r := by
  by_cases hpub : i < n
  · have href : (reference i).run a = .ok (r, b) := by
      simpa [variableSlot, hpub] using ok
    obtain ⟨rfl, hlt, rfl⟩ := reference_ok_inv href
    refine ⟨SlotsMono.of_code a _, hlt, fun s hs => ?_⟩
    simp only [expression, variableSlot, hpub, ↓reduceIte]
    exact reference_run_lt (Nat.lt_of_lt_of_le hlt hs.1)
  · simp only [variableSlot, hpub, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at ok
    cases hsl : a.slots[Key.dummy i]? with
    | some k =>
      rw [hsl] at ok
      obtain ⟨rfl, hlt, rfl⟩ := reference_ok_inv ok
      refine ⟨SlotsMono.of_code a _, hlt, fun s hs => ?_⟩
      have hsl' : s.slots[Key.dummy i]? = some r := hs.2.2 _ _ hsl
      simp only [expression, variableSlot, hpub, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, hsl']
      exact reference_run_lt (Nat.lt_of_lt_of_le hlt hs.1)
    | none =>
      rw [hsl] at ok
      cases hd : ds[i - n]? with
      | none => simp [hd] at ok
      | some sort =>
        simp only [hd, StateT.run_bind, StateT.run_get, pure_bind] at ok
        by_cases hlim : sort ≥ 128 ∨ a.bound ≥ 55
        · simp [hlim] at ok
        · have hlimB : (decide (sort ≥ 128) || decide (a.bound ≥ 55)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp hlim
          simp only [hlimB, Bool.false_eq_true, ↓reduceIte] at ok
          obtain ⟨rfl, hlt, hslot, hmono⟩ := save_slotsMono (a := {a with bound := a.bound + 1}) hsl ok
          refine ⟨⟨hmono.1, hmono.2.1, hmono.2.2⟩, hlt, fun s hs => ?_⟩
          have hsl' : s.slots[Key.dummy i]? = some a.next := hs.2.2 _ _ hslot
          simp only [expression, variableSlot, hpub, ↓reduceIte, StateT.run_bind, StateT.run_get,
            pure_bind, hsl']
          exact reference_run_lt (Nat.lt_of_lt_of_le hlt hs.1)

private theorem internTerm_cached {start : Mark} {f r : Nat} {xs : List Nat} {a b : Output}
    (ok : (internTerm start f xs).run a = .ok (r, b)) :
    SlotsMono a b ∧ r < b.next ∧ b.slots[Key.term f xs]? = some r := by
  simp only [internTerm, StateT.run_bind, StateT.run_get, pure_bind] at ok
  cases hsl : a.slots[Key.term f xs]? with
  | some k =>
    rw [hsl] at ok
    obtain ⟨_, rfl, hlt, rfl⟩ := reuse_ok_inv ok
    exact ⟨SlotsMono.of_code a _, hlt, hsl⟩
  | none =>
    rw [hsl] at ok
    obtain ⟨rfl, hlt, hslot, hmono⟩ := save_slotsMono hsl ok
    exact ⟨hmono, hlt, hslot⟩

private theorem expression_and_operands_cached (n : Nat) (ds : Array Nat) (e : Preterm) :
    (∀ {a b r}, (expression n ds e).run a = .ok (r, b) →
      SlotsMono a b ∧ CachedExpr n ds b e r) ∧
    (∀ {a b head args}, (operands n ds e).run a = .ok ((head, args), b) →
      SlotsMono a b ∧ CachedOperands n ds b e head args) := by
  induction e with
  | var i =>
    refine ⟨fun ok => variableSlot_cached ok, fun ok => ?_⟩
    simp [operands] at ok
  | term f =>
    refine ⟨fun {a b r} ok => ?_, fun {a b head args} ok => ?_⟩
    · simp only [expression, StateT.run_bind, mark_run, except_bind_ok] at ok
      obtain ⟨hmono, hlt, hslot⟩ := internTerm_cached ok
      refine ⟨hmono, hlt, fun s hs => ?_⟩
      have hslot' : s.slots[Key.term f []]? = some r := hs.2.2 _ _ hslot
      simp only [expression, StateT.run_bind, mark_run, except_bind_ok, internTerm, StateT.run_get,
        pure_bind, hslot']
      rw [reuse_run_eq rfl (Nat.lt_of_lt_of_le hlt hs.1), array_shrink_self]
    · simp only [operands, StateT.run_pure, except_pure_eq, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ok
      exact ⟨SlotsMono.refl _, fun s _ => ⟨[], by simp [operands]⟩⟩
  | app f x ihf ihx =>
    constructor
    · intro a b r ok
      rw [expression] at ok
      obtain ⟨stMark, t0, hm, ok⟩ := split_emit ok
      simp only [mark_run, Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨⟨head, args⟩, t1, hop, ok⟩ := split_emit ok
      obtain ⟨arg, t2, harg, hi⟩ := split_emit ok
      obtain ⟨hm1, hcop⟩ := ihf.2 hop
      obtain ⟨hm2, hce⟩ := ihx.1 harg
      obtain ⟨hm3, hlt, hslot⟩ := internTerm_cached hi
      have hmono := hm1.trans (hm2.trans hm3)
      have hcop' := hcop.mono (hm2.trans hm3)
      have hce' := hce.mono hm3
      refine ⟨hmono, hlt, fun s hs => ?_⟩
      obtain ⟨tail, hrunOp⟩ := hcop' s hs
      have hrunArg := hce'.2 {s with code := s.code ++ tail.toArray} (hs.trans (SlotsMono.of_code s _))
      have hslot' : s.slots[Key.term head (arg :: args)]? = some r := hs.2.2 _ _ hslot
      simp only [expression, StateT.run_bind, mark_run, except_bind_ok, hrunOp, hrunArg,
        internTerm, StateT.run_get, pure_bind, hslot']
      rw [reuse_run_eq (s := {s with code := (s.code ++ tail.toArray).push (.ref arg)}) rfl (Nat.lt_of_lt_of_le hlt hs.1)]
      have hsh : ((s.code ++ tail.toArray).push (.ref arg)).shrink s.code.size = s.code := by
        rw [array_push_as_append, Array.append_assoc]
        exact push_shrink_eq s.code _ s.code.size ⟨tail ++ [.ref arg], by simp⟩ rfl
      rw [hsh]
    · intro a b head args ok
      rw [operands] at ok
      obtain ⟨⟨h0, xs⟩, t1, hop, ok⟩ := split_emit ok
      obtain ⟨arg, t2, harg, hpure⟩ := split_emit ok
      simp only [StateT.run_pure, except_pure_eq, Except.ok.injEq, Prod.mk.injEq] at hpure
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpure
      obtain ⟨hm1, hcop⟩ := ihf.2 hop
      obtain ⟨hm2, hce⟩ := ihx.1 harg
      refine ⟨hm1.trans hm2, fun s hs => ?_⟩
      obtain ⟨tail, hrunOp⟩ := hcop s (hm2.trans hs)
      have hrunArg := hce.2 {s with code := s.code ++ tail.toArray} (hs.trans (SlotsMono.of_code s _))
      refine ⟨tail ++ [.ref arg], ?_⟩
      simp only [operands, StateT.run_bind, hrunOp, hrunArg, StateT.run_pure, except_bind_ok,
        except_pure_eq]
      have hcode : (s.code ++ tail.toArray).push (ProofCmd.ref arg) =
          s.code ++ (tail ++ [ProofCmd.ref arg]).toArray := by
        apply Array.ext'; simp
      rw [hcode]

private theorem expressions_cached (n : Nat) (ds : Array Nat) (args : List Preterm) :
    ∀ {a b xs}, (args.mapM (expression n ds)).run a = .ok (xs, b) →
      SlotsMono a b ∧
      ∀ s : Output, SlotsMono b s →
        ∃ tail : List ProofCmd,
          (args.mapM (expression n ds)).run s = .ok (xs, {s with code := s.code ++ tail.toArray}) := by
  induction args with
  | nil =>
    intro a b xs ok
    simp only [List.mapM_nil, StateT.run_pure, except_pure_eq, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨SlotsMono.refl _, fun s _ => ⟨[], by simp [List.mapM_nil]⟩⟩
  | cons x rest ih =>
    intro a b xs ok
    rw [List.mapM_cons] at ok
    obtain ⟨v, t1, hx, ok⟩ := split_emit ok
    obtain ⟨vs, t2, hrest, hpure⟩ := split_emit ok
    simp only [StateT.run_pure, except_pure_eq, Except.ok.injEq, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl⟩ := hpure
    obtain ⟨hm1, hce⟩ := (expression_and_operands_cached n ds x).1 hx
    obtain ⟨hm2, hcr⟩ := ih hrest
    refine ⟨hm1.trans hm2, fun s hs => ?_⟩
    have h1 := hce.2 s (hm2.trans hs)
    obtain ⟨tail, h2⟩ := hcr {s with code := s.code.push (.ref v)} (hs.trans (SlotsMono.of_code s _))
    refine ⟨.ref v :: tail, ?_⟩
    simp only [List.mapM_cons, StateT.run_bind, h1, h2, StateT.run_pure, except_bind_ok,
      except_pure_eq]
    have hcode : s.code.push (.ref v) ++ tail.toArray = s.code ++ (.ref v :: tail).toArray := by
      apply Array.ext'; simp
    rw [hcode]

private theorem argument_cached {n : Nat} {ds : Array Nat} {args : List Preterm}
    {a b : Output} {xs : List Nat} (ok : (args.mapM (expression n ds)).run a = .ok (xs, b))
    {i : Nat} {t : Preterm} (arg : args[i]? = some t) :
    ∃ k, xs[i]? = some k ∧ CachedExpr n ds b t k := by
  induction args generalizing i a xs with
  | nil => simp at arg
  | cons x rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v, t1, hx, ok⟩ := split_emit ok
    obtain ⟨vs, t2, hrest, hpure⟩ := split_emit ok
    simp only [StateT.run_pure, except_pure_eq, Except.ok.injEq, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl⟩ := hpure
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at arg
      subst t
      exact ⟨v, rfl, ((expression_and_operands_cached n ds x).1 hx).2.mono
        (expressions_cached n ds rest hrest).1⟩
    | succ i => exact ih hrest arg

/-- Substitution commutes with emission. All earlier heap addresses remain
available while the conclusion is built, including across nested spines. -/
theorem emit_substitution {n : Nat} {ds : Array Nat} {args : List Preterm}
    {a b : Output} {xs : List Nat} (ok : (args.mapM (expression n ds)).run a = .ok (xs, b))
    {p e : Preterm} (subst : Preterm.Substitutes (Substitution.ofList args) p e) :
    ∀ s, SlotsMono b s →
      (instanceExpression n ds xs.toArray p e).run s = (expression n ds e).run s ∧
      (instanceOperands n ds xs.toArray p e).run s = (operands n ds e).run s := by
  induction subst with
  | var lookup =>
    obtain ⟨k, hk, hc⟩ := argument_cached ok lookup
    intro s hs
    constructor
    · simp only [instanceExpression, List.getElem?_toArray, hk]
      exact (reference_run_lt (Nat.lt_of_lt_of_le hc.1 hs.1)).trans (hc.2 s hs).symm
    · simp [instanceOperands]
  | term i =>
    intro s _
    simp only [instanceExpression, instanceOperands, and_self]
  | @app u v f x _ _ ihf ihx =>
    intro s hs
    have hop := (ihf s hs).2
    simp only [instanceExpression, instanceOperands, expression, operands, StateT.run_bind,
      mark_run, except_bind_ok, hop]
    rcases hr : (operands n ds f).run s with err | ⟨⟨head, as⟩, t⟩
    · simp
    · have hmono := (expression_and_operands_cached n ds f).2 hr
      have harg := (ihx t (hs.trans hmono.1)).1
      simp only [except_bind_ok, harg, and_self]

private theorem expression_preserves_proof_slot {n : Nat} {ds : Array Nat} (e : Preterm)
    {r : Nat} {as ps : List Nat} :
    (∀ {a b v}, (expression n ds e).run a = .ok (v, b) →
      b.slots[Key.proof r as ps]? = a.slots[Key.proof r as ps]?) ∧
    (∀ {a b v}, (operands n ds e).run a = .ok (v, b) →
      b.slots[Key.proof r as ps]? = a.slots[Key.proof r as ps]?) := by
  induction e with
  | var i =>
    refine ⟨fun {a b v} ok' => ?_, fun {a b v} ok' => by simp [operands] at ok'⟩
    by_cases hpub : i < n
    · have href : (reference i).run a = .ok (v, b) := by simpa [expression, variableSlot, hpub] using ok'
      obtain ⟨_, _, rfl⟩ := reference_ok_inv href; rfl
    · simp only [expression, variableSlot, hpub, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at ok'
      cases hs0 : a.slots[Key.dummy i]? with
      | some _ => rw [hs0] at ok'; obtain ⟨_, _, rfl⟩ := reference_ok_inv ok'; rfl
      | none =>
        rw [hs0] at ok'
        cases hd0 : ds[i - n]? with
        | none => simp [hd0] at ok'
        | some sort =>
          simp only [hd0, StateT.run_bind, StateT.run_get, pure_bind] at ok'
          by_cases hlim : sort ≥ 128 ∨ a.bound ≥ 55
          · simp [hlim] at ok'
          · have hlimB : (decide (sort ≥ 128) || decide (a.bound ≥ 55)) = false := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp hlim
            simp only [hlimB, Bool.false_eq_true, ↓reduceIte, StateT.run_modify, pure_bind,
              save, StateT.run_bind, StateT.run_get, StateT.run_pure] at ok'
            cases ok'
            simp [Std.HashMap.getElem?_insert, BEq.beq, ProofEncoding.instBEqKey.beq]
  | term f =>
    refine ⟨fun {a b v} ok' => ?_, fun {a b v} ok' => ?_⟩
    · simp only [expression, StateT.run_bind, mark_run, except_bind_ok, internTerm, StateT.run_get,
        pure_bind] at ok'
      cases hs0 : a.slots[Key.term f []]? with
      | some _ => rw [hs0] at ok'; obtain ⟨_, _, _, rfl⟩ := reuse_ok_inv ok'; rfl
      | none =>
        rw [hs0] at ok'
        simp only [save, StateT.run_bind, StateT.run_get, StateT.run_modify,
          pure_bind, StateT.run_pure] at ok'
        cases ok'
        simp [Std.HashMap.getElem?_insert, BEq.beq, ProofEncoding.instBEqKey.beq]
    · simp only [operands, StateT.run_pure] at ok'
      cases ok'; rfl
  | app f' x' ihf' ihx' =>
    constructor
    · intro a' b' v' ok'
      rw [expression] at ok'
      obtain ⟨stMark, t0, hm, ok'⟩ := split_emit ok'
      simp only [mark, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure] at hm
      cases hm
      obtain ⟨⟨hd0, xs0⟩, u1, hop', ok'⟩ := split_emit ok'
      obtain ⟨ag0, u2, harg', hi'⟩ := split_emit ok'
      have h1 := ihf'.2 hop'
      have h2 := ihx'.1 harg'
      simp only [internTerm, StateT.run_bind, StateT.run_get, pure_bind] at hi'
      cases hs0 : u2.slots[Key.term hd0 (ag0 :: xs0)]? with
      | some _ =>
        rw [hs0] at hi'; obtain ⟨_, _, _, rfl⟩ := reuse_ok_inv hi'; exact h2.trans h1
      | none =>
        rw [hs0] at hi'
        simp only [save, StateT.run_bind, StateT.run_get, StateT.run_modify,
          pure_bind, StateT.run_pure] at hi'
        cases hi'
        simp only [Std.HashMap.getElem?_insert, BEq.beq, ProofEncoding.instBEqKey.beq,
          Bool.false_eq_true, ↓reduceIte]
        exact h2.trans h1
    · intro a' b' v' ok'
      rw [operands] at ok'
      obtain ⟨_, u1, hop', ok'⟩ := split_emit ok'
      obtain ⟨_, u2, harg', hp'⟩ := split_emit ok'
      simp only [StateT.run_pure] at hp'
      cases hp'
      exact (ihx'.1 harg').trans (ihf'.2 hop')

mutual
private theorem witness_cached (input : Input) (p : ProofWitness) :
    ∀ {a b r}, (witness input p).run a = .ok (r, b) →
      SlotsMono a b ∧ CachedProof input b p r := by
  cases p with
  | hyp idx =>
    intro a b r ok
    simp only [witness, StateT.run_bind, StateT.run_get, pure_bind] at ok
    cases hh : a.hypotheses[idx]? with
    | none => simp [hh] at ok
    | some k =>
      rw [hh] at ok
      obtain ⟨rfl, hlt, rfl⟩ := reference_ok_inv ok
      refine ⟨SlotsMono.of_code a _, hlt, fun s hs => ⟨s.shared, ?_⟩⟩
      have hh' : s.hypotheses[idx]? = some r := hs.2.1 ▸ hh
      simp only [witness, StateT.run_bind, StateT.run_get, pure_bind, hh']
      exact reference_run_lt (Nat.lt_of_lt_of_le hlt hs.1)
  | conversion =>
    intro a b r ok
    simp [witness] at ok
  | theoremApp rule args children =>
    intro a b r ok
    rw [witness] at ok
    cases hpr : input.premises rule with
    | none => simp [hpr] at ok
    | some decl =>
      simp only [hpr] at ok
      cases har : (decide (args.length = decl.arguments.length) && decide (children.length = decl.hypotheses.length)) with
      | false => simp [har] at ok
      | true =>
        simp only [har, ↓reduceIte] at ok
        obtain ⟨stMark, t0, hm, ok⟩ := split_emit ok
        simp only [mark_run, Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨ps, t1, hps, ok⟩ := split_emit ok
        obtain ⟨as, t2, has, ok⟩ := split_emit ok
        obtain ⟨hm1, hcps⟩ := witnesses_cached input children hps
        obtain ⟨hm2, hcas⟩ := expressions_cached input.publicCount input.dummies args has
        let key := Key.proof rule as ps
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at ok
        cases hsl : t2.slots[key]? with
        | some k =>
          rw [hsl] at ok
          obtain ⟨_, rfl, hlt, rfl⟩ := reuse_ok_inv ok
          refine ⟨hm1.trans (hm2.trans (SlotsMono.of_code_shared t2 _ _)), hlt, fun s hs => ?_⟩
          obtain ⟨sh1, tail1, hrunPs⟩ := hcps s (hm2.trans ((SlotsMono.of_code_shared t2 _ _).trans hs))
          obtain ⟨tail2, hrunAs⟩ := hcas {s with code := s.code ++ tail1.toArray, shared := sh1}
            (((SlotsMono.of_code_shared t2 _ _).trans hs).trans (SlotsMono.of_code_shared s _ _))
          have hslot' : s.slots[Key.proof rule as ps]? = some r := hs.2.2 _ _ hsl
          refine ⟨sh1 + 1, ?_⟩
          rw [witness]
          simp only [hpr, har, ↓reduceIte, StateT.run_bind, mark_run, except_bind_ok,
            hrunPs, hrunAs, StateT.run_get, pure_bind]
          simp only [hslot', StateT.run_bind, StateT.run_modify, pure_bind]
          rw [reuse_run_eq (s := {s with code := (s.code ++ tail1.toArray) ++ tail2.toArray, shared := sh1 + 1}) rfl (Nat.lt_of_lt_of_le hlt hs.1)]
          have hsh : ((s.code ++ tail1.toArray) ++ tail2.toArray).shrink s.code.size = s.code := by
            rw [Array.append_assoc]
            exact push_shrink_eq s.code _ s.code.size ⟨tail1 ++ tail2, by simp⟩ rfl
          rw [hsh]
        | none =>
          rw [hsl] at ok
          cases hsub : decl.conclusion.substitute (Substitution.ofList args) with
          | none => simp [hsub] at ok
          | some result =>
            rw [hsub] at ok
            obtain ⟨_, t3, hres, ok⟩ := split_emit ok
            obtain ⟨hm3, _⟩ := (expression_and_operands_cached input.publicCount input.dummies result).1 hres
            have hresSlot : t3.slots[key]? = none :=
              ((expression_preserves_proof_slot result).1 hres).trans hsl
            simp only [StateT.run_bind, StateT.run_modify, pure_bind] at ok
            obtain ⟨rfl, hlt, hslot, hm4⟩ := save_slotsMono (a := {t3 with applications := t3.applications + 1}) hresSlot ok
            have hm34 : SlotsMono t3 b := ⟨hm4.1, hm4.2.1, hm4.2.2⟩
            have hmono : SlotsMono a b := hm1.trans (hm2.trans (hm3.trans hm34))
            refine ⟨hmono, hlt, fun s hs => ?_⟩
            obtain ⟨sh1, tail1, hrunPs⟩ := hcps s (hm2.trans (hm3.trans (hm34.trans hs)))
            obtain ⟨tail2, hrunAs⟩ := hcas {s with code := s.code ++ tail1.toArray, shared := sh1}
              ((hm3.trans (hm34.trans hs)).trans (SlotsMono.of_code_shared s _ _))
            have hslot' : s.slots[Key.proof rule as ps]? = some t3.next := hs.2.2 _ _ hslot
            refine ⟨sh1 + 1, ?_⟩
            rw [witness]
            simp only [hpr, har, ↓reduceIte, StateT.run_bind, mark_run, except_bind_ok,
              hrunPs, hrunAs, StateT.run_get, pure_bind]
            simp only [hslot', StateT.run_bind, StateT.run_modify, pure_bind]
            rw [reuse_run_eq (s := {s with code := (s.code ++ tail1.toArray) ++ tail2.toArray, shared := sh1 + 1}) rfl (Nat.lt_of_lt_of_le hlt hs.1)]
            have hsh : ((s.code ++ tail1.toArray) ++ tail2.toArray).shrink s.code.size = s.code := by
              rw [Array.append_assoc]
              exact push_shrink_eq s.code _ s.code.size ⟨tail1 ++ tail2, by simp⟩ rfl
            rw [hsh]

private theorem witnesses_cached (input : Input) (ps : List ProofWitness) :
    ∀ {a b ks}, (witnesses input ps).run a = .ok (ks, b) →
      SlotsMono a b ∧
      ∀ s : Output, SlotsMono b s →
        ∃ (sh' : Nat) (tail : List ProofCmd),
          (witnesses input ps).run s = .ok (ks, {s with code := s.code ++ tail.toArray, shared := sh'}) := by
  cases ps with
  | nil =>
    intro a b ks ok
    simp only [witnesses, StateT.run_pure, except_pure_eq, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨SlotsMono.refl _, fun s _ => ⟨s.shared, [], by simp [witnesses]⟩⟩
  | cons p rest =>
    intro a b ks ok
    rw [witnesses] at ok
    obtain ⟨v, t1, hp, ok⟩ := split_emit ok
    obtain ⟨vs, t2, hrest, hpure⟩ := split_emit ok
    simp only [StateT.run_pure, except_pure_eq, Except.ok.injEq, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl⟩ := hpure
    obtain ⟨hm1, hcp⟩ := witness_cached input p hp
    obtain ⟨hm2, hcr⟩ := witnesses_cached input rest hrest
    refine ⟨hm1.trans hm2, fun s hs => ?_⟩
    obtain ⟨sh1, h1⟩ := hcp.2 s (hm2.trans hs)
    obtain ⟨sh2, tail, h2⟩ := hcr {s with code := s.code.push (.ref v), shared := sh1}
      (hs.trans (SlotsMono.of_code_shared s _ _))
    refine ⟨sh2, .ref v :: tail, ?_⟩
    simp only [witnesses, StateT.run_bind, h1, h2, StateT.run_pure, except_bind_ok, except_pure_eq]
    have hcode : s.code.push (.ref v) ++ tail.toArray = s.code ++ (.ref v :: tail).toArray := by
      apply Array.ext'; simp
    rw [hcode]
end

/-! ## `SameCore` congruence for `ProofEncoding` primitives -/

private theorem emit_sameCore_reference {i : Nat} {a₁ a₂ : Output} (hc : SameCore a₁ a₂) :
    match (reference i).run a₁, (reference i).run a₂ with
    | .ok (r₁, b₁), .ok (r₂, b₂) => r₁ = r₂ ∧ SameCore b₁ b₂
    | .error e₁, .error e₂ => e₁ = e₂
    | _, _ => False := by
  by_cases hlt : i < a₁.next
  · have hlt2 : i < a₂.next := hc.2.2.1 ▸ hlt
    rw [reference_run_lt hlt, reference_run_lt hlt2]
    exact ⟨rfl, by rw [hc.1], hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  · have hge1 : i ≥ a₁.next := Nat.le_of_not_lt hlt
    have hge2 : i ≥ a₂.next := hc.2.2.1 ▸ hge1
    simp [reference, StateT.run_bind, StateT.run_get, hge1, hge2, stateT_run_throw]

private theorem emit_sameCore_save {k : Key} {c : ProofCmd} {a₁ a₂ : Output} (hc : SameCore a₁ a₂) :
    match (save k c).run a₁, (save k c).run a₂ with
    | .ok (r₁, b₁), .ok (r₂, b₂) => r₁ = r₂ ∧ SameCore b₁ b₂
    | .error e₁, .error e₂ => e₁ = e₂
    | _, _ => False := by
  simp only [save, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind, StateT.run_pure]
  exact ⟨hc.2.2.1, by rw [hc.1], by rw [hc.2.1, hc.2.2.1], by rw [hc.2.2.1], hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

private theorem emit_sameCore_reuse {start : Mark} {slot : Nat} {a₁ a₂ : Output} (hc : SameCore a₁ a₂) :
    match (reuse start slot).run a₁, (reuse start slot).run a₂ with
    | .ok (r₁, b₁), .ok (r₂, b₂) => r₁ = r₂ ∧ SameCore b₁ b₂
    | .error e₁, .error e₂ => e₁ = e₂
    | _, _ => False := by
  by_cases heq : a₁.next = start.next
  · have heq2 : a₂.next = start.next := hc.2.2.1.symm.trans heq
    have hc' : SameCore {a₁ with code := a₁.code.shrink start.offset}
        {a₂ with code := a₂.code.shrink start.offset} :=
      ⟨by rw [hc.1], hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
    have href := emit_sameCore_reference (i := slot) hc'
    unfold reuse
    simp only [StateT.run_bind, StateT.run_get, pure_bind, heq, heq2, ↓reduceIte, StateT.run_modify]
    simpa [heq, heq2] using href
  · have hne2 : a₂.next ≠ start.next := fun h => heq (hc.2.2.1.trans h)
    simp [reuse, StateT.run_bind, StateT.run_get, heq, hne2]

private theorem emit_sameCore_variableSlot {n i : Nat} {ds : Array Nat} {a₁ a₂ : Output}
    (hc : SameCore a₁ a₂) :
    match (variableSlot n ds i).run a₁, (variableSlot n ds i).run a₂ with
    | .ok (r₁, b₁), .ok (r₂, b₂) => r₁ = r₂ ∧ SameCore b₁ b₂
    | .error e₁, .error e₂ => e₁ = e₂
    | _, _ => False := by
  by_cases hpub : i < n
  · simp only [variableSlot, hpub, ↓reduceIte]
    exact emit_sameCore_reference hc
  · simp only [variableSlot, hpub, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, ← hc.2.1]
    cases a₁.slots[Key.dummy i]? with
    | some k => exact emit_sameCore_reference hc
    | none =>
      cases ds[i - n]? with
      | none => simp
      | some sort =>
        by_cases hlim : sort ≥ 128 ∨ a₁.bound ≥ 55
        · have hlim2 : sort ≥ 128 ∨ a₂.bound ≥ 55 := hc.2.2.2.1 ▸ hlim
          simp [hlim, hlim2]
        · have hlimB1 : (decide (sort ≥ 128) || decide (a₁.bound ≥ 55)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp hlim
          have hlimB2 : (decide (sort ≥ 128) || decide (a₂.bound ≥ 55)) = false := by
            rw [← hc.2.2.2.1]; exact hlimB1
          have hc' : SameCore {a₁ with bound := a₁.bound + 1} {a₂ with bound := a₂.bound + 1} :=
            ⟨hc.1, hc.2.1, hc.2.2.1, by rw [hc.2.2.2.1], hc.2.2.2.2.1, hc.2.2.2.2.2⟩
          have hsv := emit_sameCore_save (k := Key.dummy i) (c := .dummy sort) hc'
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hlimB1, hlimB2, Bool.false_eq_true,
            ↓reduceIte, StateT.run_modify]
          exact hsv

private theorem emit_sameCore_internTerm {start : Mark} {f : Nat} {xs : List Nat}
    {a₁ a₂ : Output} (hc : SameCore a₁ a₂) :
    match (internTerm start f xs).run a₁, (internTerm start f xs).run a₂ with
    | .ok (r₁, b₁), .ok (r₂, b₂) => r₁ = r₂ ∧ SameCore b₁ b₂
    | .error e₁, .error e₂ => e₁ = e₂
    | _, _ => False := by
  simp only [internTerm, StateT.run_bind, StateT.run_get, pure_bind, ← hc.2.1]
  cases a₁.slots[Key.term f xs]? with
  | some k => exact emit_sameCore_reuse hc
  | none => exact emit_sameCore_save hc

private theorem emit_sameCore_expr_op (n : Nat) (ds : Array Nat) (e : Preterm) :
    (∀ {a₁ a₂ : Output}, SameCore a₁ a₂ →
      match (expression n ds e).run a₁, (expression n ds e).run a₂ with
      | .ok (r₁, b₁), .ok (r₂, b₂) => r₁ = r₂ ∧ SameCore b₁ b₂
      | .error e₁, .error e₂ => e₁ = e₂
      | _, _ => False) ∧
    (∀ {a₁ a₂ : Output}, SameCore a₁ a₂ →
      match (operands n ds e).run a₁, (operands n ds e).run a₂ with
      | .ok (r₁, b₁), .ok (r₂, b₂) => r₁ = r₂ ∧ SameCore b₁ b₂
      | .error e₁, .error e₂ => e₁ = e₂
      | _, _ => False) := by
  induction e with
  | var i => exact ⟨fun hc => emit_sameCore_variableSlot hc, fun _ => rfl⟩
  | term f =>
    refine ⟨fun {a₁ a₂} hc => ?_, fun {a₁ a₂} hc => ⟨rfl, hc⟩⟩
    simp only [expression, mark, StateT.run_bind, StateT.run_get, pure_bind, ← hc.1, ← hc.2.2.1]
    exact emit_sameCore_internTerm hc
  | app f x ihf ihx =>
    constructor
    · intro a₁ a₂ hc
      simp only [expression, StateT.run_bind, mark_run, except_bind_ok, ← hc.1, ← hc.2.2.1]
      have hop := ihf.2 hc
      rcases h1 : (operands n ds f).run a₁ with e1 | ⟨⟨hd1, xs1⟩, t1⟩ <;>
      rcases h2 : (operands n ds f).run a₂ with e2 | ⟨⟨hd2, xs2⟩, t2⟩ <;>
        simp [h1, h2] at hop ⊢
      · exact hop
      · obtain ⟨⟨rfl, rfl⟩, hc1⟩ := hop
        have hx := ihx.1 hc1
        rcases hx1 : (expression n ds x).run t1 with e1 | ⟨v1, u1⟩ <;>
        rcases hx2 : (expression n ds x).run t2 with e2 | ⟨v2, u2⟩ <;>
          simp [hx1, hx2] at hx ⊢
        · exact hx
        · obtain ⟨rfl, hc2⟩ := hx
          exact emit_sameCore_internTerm hc2
    · intro a₁ a₂ hc
      simp only [operands, StateT.run_bind]
      have hop := ihf.2 hc
      rcases h1 : (operands n ds f).run a₁ with e1 | ⟨⟨hd1, xs1⟩, t1⟩ <;>
      rcases h2 : (operands n ds f).run a₂ with e2 | ⟨⟨hd2, xs2⟩, t2⟩ <;>
        simp [h1, h2] at hop ⊢
      · exact hop
      · obtain ⟨⟨rfl, rfl⟩, hc1⟩ := hop
        have hx := ihx.1 hc1
        rcases hx1 : (expression n ds x).run t1 with e1 | ⟨v1, u1⟩ <;>
        rcases hx2 : (expression n ds x).run t2 with e2 | ⟨v2, u2⟩ <;>
          simp [hx1, hx2] at hx ⊢
        · exact hx
        · obtain ⟨rfl, hc2⟩ := hx
          exact ⟨rfl, hc2⟩

private theorem emit_sameCore_exprs (n : Nat) (ds : Array Nat) (args : List Preterm) :
    ∀ {a₁ a₂ : Output}, SameCore a₁ a₂ →
      match (args.mapM (expression n ds)).run a₁, (args.mapM (expression n ds)).run a₂ with
      | .ok (r₁, b₁), .ok (r₂, b₂) => r₁ = r₂ ∧ SameCore b₁ b₂
      | .error e₁, .error e₂ => e₁ = e₂
      | _, _ => False := by
  induction args with
  | nil => intro a₁ a₂ hc; exact ⟨rfl, hc⟩
  | cons x xs ih =>
    intro a₁ a₂ hc
    simp only [List.mapM_cons, StateT.run_bind]
    have hx := (emit_sameCore_expr_op n ds x).1 hc
    rcases h1 : (expression n ds x).run a₁ with e1 | ⟨v1, t1⟩ <;>
    rcases h2 : (expression n ds x).run a₂ with e2 | ⟨v2, t2⟩ <;>
      simp [h1, h2] at hx ⊢
    · exact hx
    · obtain ⟨rfl, hc1⟩ := hx
      have hxs := ih hc1
      rcases hr1 : (xs.mapM (expression n ds)).run t1 with e1 | ⟨vs1, u1⟩ <;>
      rcases hr2 : (xs.mapM (expression n ds)).run t2 with e2 | ⟨vs2, u2⟩ <;>
        simp [hr1, hr2] at hxs ⊢
      · exact hxs
      · obtain ⟨rfl, hc2⟩ := hxs
        exact ⟨rfl, hc2⟩

/-- Each address recorded for an argument still denotes that expression in
any extension of the heap, for this declaration and its own dummy variables. -/
def ArgumentsValid (n : Nat) (ds : Array Nat) (o : Output) (m : ArgumentIndex) : Prop :=
  ∀ t k, m[t]? = some k → CachedExpr n ds o t k

private theorem ArgumentsValid.mono {n : Nat} {ds : Array Nat} {o p : Output} {m : ArgumentIndex}
    (h : ArgumentsValid n ds o m) (hm : SlotsMono o p) : ArgumentsValid n ds p m :=
  fun t k htk => (h t k htk).mono hm

private def SameEmission {α : Type} (n : Nat) (ds : Array Nat) (s : DAGOutput)
    (actual : Except String (α × DAGOutput)) : Except String (α × Output) → Prop
  | .error e => actual = .error e
  | .ok (a, o) => ∃ m, actual = .ok (a, {s with out := o, arguments := m}) ∧ ArgumentsValid n ds o m

private theorem emitArgument_eq {n : Nat} {ds : Array Nat} {s : DAGOutput}
    (h : ArgumentsValid n ds s.out s.arguments) (t : Preterm) :
    SameEmission n ds s ((emitArgument n ds t).run s) ((expression n ds t).run s.out) := by
  obtain ⟨o, nodes, m⟩ := s
  change ArgumentsValid n ds o m at h
  simp only [emitArgument, StateT.run]
  cases hit : m[t]? with
  | some k =>
    have cached := h t k hit
    have replay := cached.2 o (SlotsMono.refl o)
    simp only [StateT.run] at replay
    rw [replay]
    refine ⟨m, ?_, h.mono (SlotsMono.of_code o _)⟩
    change (liftEmit (reference k)).run ⟨o, nodes, m⟩ = _
    simp only [liftEmit_run, reference_run_lt cached.1]
  | none =>
    rcases he : expression n ds t o with e | ⟨i, p⟩
    · rfl
    · have info := (expression_and_operands_cached n ds t).1 he
      refine ⟨m.insert t i, rfl, ?_⟩
      intro u k hu
      rw [Std.HashMap.getElem?_insert] at hu
      split at hu
      · next eq =>
        have : t = u := eq_of_beq eq
        subst u
        exact Option.some.inj hu ▸ info.2
      · exact h.mono info.1 u k hu

private theorem emitArguments_eq {n : Nat} {ds : Array Nat} {s : DAGOutput}
    (h : ArgumentsValid n ds s.out s.arguments) (ts : List Preterm) :
    SameEmission n ds s ((ts.mapM (emitArgument n ds)).run s)
      ((ts.mapM (expression n ds)).run s.out) := by
  induction ts generalizing s with
  | nil =>
    simp only [List.mapM_nil, StateT.run_pure, except_pure_eq, SameEmission]
    exact ⟨_, rfl, h⟩
  | cons t ts ih =>
    simp only [List.mapM_cons, StateT.run_bind]
    have first := emitArgument_eq h t
    rcases he : (expression n ds t).run s.out with e | ⟨i, o⟩
    · rw [he, SameEmission] at first
      rw [first]; rfl
    · rw [he, SameEmission] at first
      obtain ⟨m, hm, valid⟩ := first
      simp only [hm, except_bind_ok]
      have rest := ih (s := {s with out := o, arguments := m}) valid
      rcases ht : (ts.mapM (expression n ds)).run o with e | ⟨is, p⟩
      · simp only [ht, SameEmission] at rest
        rw [rest]; rfl
      · simp only [ht, SameEmission] at rest
        obtain ⟨m', hb, h'⟩ := rest
        simp only [hb, except_bind_ok, StateT.run_pure, except_pure_eq, SameEmission]
        exact ⟨_, rfl, h'⟩

/-- The two indexes store heap slots for complete expressions and proofs. -/
def DAGInv (input : Input) (dag : WitnessDAG) (st : DAGOutput) : Prop :=
  st.nodeSlots.size = dag.nodes.size ∧
  ArgumentsValid input.publicCount input.dummies st.out st.arguments ∧
  ∀ j, j < dag.nodes.size → ∀ slot,
    st.nodeSlots[j]? = some (some slot) → CachedProof input st.out (dag.unfold j) slot

private theorem DAGInv.mono {input : Input} {dag : WitnessDAG} {st : DAGOutput} {out' : Output}
    (hinv : DAGInv input dag st) (hm : SlotsMono st.out out') :
    DAGInv input dag {st with out := out'} :=
  ⟨hinv.1, hinv.2.1.mono hm, fun j hj slot h => (hinv.2.2 j hj slot h).mono hm⟩

private theorem DAGInv.set {input : Input} {dag : WitnessDAG} {st : DAGOutput}
    {id slot : Nat} (hinv : DAGInv input dag st)
    (hcp : CachedProof input st.out (dag.unfold id) slot) :
    DAGInv input dag {st with nodeSlots := st.nodeSlots.setIfInBounds id (some slot)} := by
  refine ⟨by simp [hinv.1], hinv.2.1, fun j hj sl hget => ?_⟩
  by_cases hEq : j = id
  · subst hEq
    have hlt : j < st.nodeSlots.size := hinv.1 ▸ hj
    rw [Array.getElem?_setIfInBounds] at hget
    simp only [hlt, ↓reduceIte, Option.some.injEq] at hget
    subst hget
    exact hcp
  · have hne : id ≠ j := Ne.symm hEq
    simp only [Array.getElem?_setIfInBounds, hne, ↓reduceIte] at hget
    exact hinv.2.2 j hj sl hget

private theorem emitDAGNode_eq_witness (input : Input) (dag : WitnessDAG) (htop : dag.TopSorted) :
    ∀ (id : Nat), id < dag.nodes.size →
      ∀ (st : DAGOutput) (out₂ : Output),
        DAGInv input dag st → SameCore st.out out₂ →
        match (emitDAGNode input dag id).run st, (witness input (dag.unfold id)).run out₂ with
        | .ok (r₁, st'), .ok (r₂, out₂') =>
            r₁ = r₂ ∧ SameCore st'.out out₂' ∧ SlotsMono st.out st'.out ∧ DAGInv input dag st'
        | .error e₁, .error e₂ => e₁ = e₂
        | _, _ => False := by
  intro id
  induction id using Nat.strong_induction_on with
  | ind id ih =>
    intro hid st out₂ hinv hcore
    have hchildrenEq :
        ∀ (cs : List Nat), (∀ c ∈ cs, c < id) →
          ∀ (s0 : DAGOutput) (o0 : Output),
            DAGInv input dag s0 → SameCore s0.out o0 →
            match (emitDAGChildren input dag id cs).run s0,
                  (witnesses input (cs.map dag.unfold)).run o0 with
            | .ok (r₁, s'), .ok (r₂, o') =>
                r₁ = r₂ ∧ SameCore s'.out o' ∧ SlotsMono s0.out s'.out ∧ DAGInv input dag s'
            | .error e₁, .error e₂ => e₁ = e₂
            | _, _ => False := by
      intro cs
      induction cs with
      | nil =>
        intro _ s0 o0 hi0 hc0
        unfold emitDAGChildren witnesses
        exact ⟨rfl, hc0, SlotsMono.refl _, hi0⟩
      | cons c cs ihcs =>
        intro hcs s0 o0 hi0 hc0
        have hcLt : c < id := hcs c List.mem_cons_self
        have hcSz : c < dag.nodes.size := Nat.lt_trans hcLt hid
        unfold emitDAGChildren witnesses
        simp only [hcLt, ↓reduceDIte, List.map_cons, StateT.run_bind]
        have hhead := ih c hcLt hcSz s0 o0 hi0 hc0
        rcases hr1 : (emitDAGNode input dag c).run s0 with e1 | ⟨v1, s1⟩ <;>
        rcases hr2 : (witness input (dag.unfold c)).run o0 with e2 | ⟨v2, o1⟩ <;>
          simp [hr1, hr2] at hhead ⊢
        · exact hhead
        · obtain ⟨rfl, hc1, hm1, hi1⟩ := hhead
          have htail := ihcs (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) s1 o1 hi1 hc1
          rcases ht1 : (emitDAGChildren input dag id cs).run s1 with e1 | ⟨vs1, s2⟩ <;>
          rcases ht2 : (witnesses input (cs.map dag.unfold)).run o1 with e2 | ⟨vs2, o2⟩ <;>
            simp [ht1, ht2] at htail ⊢
          · exact htail
          · obtain ⟨rfl, hc2, hm2, hi2⟩ := htail
            exact ⟨rfl, hc2, hm1.trans hm2, hi2⟩
    unfold emitDAGNode
    simp only [StateT.run_bind, getNodeSlot_run, except_bind_ok]
    cases hslot : st.nodeSlots[id]? with
    | some oSlot =>
      cases oSlot with
      | some slot =>
        have hcp := hinv.2.2 id hid slot hslot
        obtain ⟨sh', hwit⟩ := hcp.2 out₂ (SlotsMono.of_sameCore hcore)
        have hlt : slot < st.out.next := hcp.1
        have href : (reference slot).run {st.out with shared := st.out.shared + 1} =
            .ok (slot, {st.out with code := st.out.code.push (.ref slot), shared := st.out.shared + 1}) :=
          reference_run_lt hlt
        simp only [StateT.run_bind, incShared_run, except_bind_ok, liftEmit_run, href, hwit]
        refine ⟨trivial, ⟨by rw [hcore.1], hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
          hcore.2.2.2.2.2⟩, SlotsMono.of_code_shared st.out _ _,
          hinv.mono (SlotsMono.of_code_shared st.out _ _)⟩
      | none =>
        simp only [hid, ↓reduceDIte]
        cases hnode : dag.nodes[id] with
        | hyp idx =>
          rw [WitnessDAG.unfold_hyp hid hnode, witness]
          simp only [StateT.run_bind, StateT.run_get, getHypSlot_run, pure_bind, except_bind_ok,
            ← hcore.2.2.2.2.1]
          cases hh : st.out.hypotheses[idx]? with
          | none => simp
          | some k =>
            have href := emit_sameCore_reference (i := k) hcore
            rcases hr1 : (reference k).run st.out with e1 | ⟨v1, o1⟩ <;>
            rcases hr2 : (reference k).run out₂ with e2 | ⟨v2, o2⟩ <;>
              simp [hr1, hr2, StateT.run_map] at href ⊢
            · exact href
            · obtain ⟨rfl, hc1⟩ := href
              obtain ⟨rfl, hlt, rfl⟩ := reference_ok_inv hr1
              have hcp : CachedProof input {st.out with code := st.out.code.push (.ref v1)}
                  (.hyp idx) v1 :=
                ⟨hlt, fun s hs => ⟨s.shared, by
                  have hh' : s.hypotheses[idx]? = some v1 := hs.2.1 ▸ hh
                  simp only [witness, StateT.run_bind, StateT.run_get, pure_bind, hh']
                  exact reference_run_lt (Nat.lt_of_lt_of_le hlt hs.1)⟩⟩
              have hcpUnf : CachedProof input {st.out with code := st.out.code.push (.ref v1)}
                  (dag.unfold id) v1 := by
                rw [WitnessDAG.unfold_hyp hid hnode]; exact hcp
              exact ⟨rfl, hc1, SlotsMono.of_code st.out _,
                (hinv.mono (SlotsMono.of_code st.out _)).set hcpUnf⟩
        | theoremApp rule args children =>
          have hltC : ∀ c ∈ children, c < id := by
            have := htop id hid; rw [hnode] at this; exact this
          rw [WitnessDAG.unfold_app hid hnode hltC]
          cases hpr : input.premises rule with
          | none =>
            rw [witness]; simp [hpr]
          | some decl =>
            cases har : (decide (args.length = decl.arguments.length) && decide (children.length = decl.hypotheses.length)) with
            | false =>
              rw [witness]; simp [hpr, har]
            | true =>
              have hmark1 : (liftEmit mark).run st = .ok (⟨st.out.code.size, st.out.next⟩, st) := by
                cases st; rfl
              have hmarkEq : (⟨st.out.code.size, st.out.next⟩ : Mark) = ⟨out₂.code.size, out₂.next⟩ := by
                rw [hcore.1, hcore.2.2.1]
              simp only [hpr, har, ↓reduceIte, StateT.run_bind, hmark1, except_bind_ok]
              rw [witness]
              simp only [hpr, List.length_map, har, ↓reduceIte,
                StateT.run_bind, mark_run, except_bind_ok]
              have hps := hchildrenEq children hltC st out₂ hinv hcore
              rcases hp1 : (emitDAGChildren input dag id children).run st with e1 | ⟨ps1, s1⟩ <;>
              rcases hp2 : (witnesses input (children.map dag.unfold)).run out₂ with e2 | ⟨ps2, o1⟩ <;>
                simp [hp1, hp2] at hps ⊢
              · exact hps
              · obtain ⟨rfl, hc1, hm1, hi1⟩ := hps
                have fast := emitArguments_eq hi1.2.1 args
                have has := emit_sameCore_exprs input.publicCount input.dummies args hc1
                rcases ha1 : (args.mapM (expression input.publicCount input.dummies)).run s1.out with e1 | ⟨as1, u1⟩ <;>
                rcases ha2 : (args.mapM (expression input.publicCount input.dummies)).run o1 with e2 | ⟨as2, u2⟩ <;>
                  simp [ha1, ha2] at has ⊢
                · rw [ha1, SameEmission] at fast
                  simp [fast, has]
                · rw [ha1, SameEmission] at fast
                  obtain ⟨m, hm, hvalid⟩ := fast
                  simp only [hm, except_bind_ok]
                  obtain ⟨rfl, hc2⟩ := has
                  obtain ⟨hm2, _⟩ := expressions_cached input.publicCount input.dummies args ha1
                  have hi2 : DAGInv input dag {s1 with out := u1, arguments := m} :=
                    ⟨hi1.1, hvalid,(hi1.mono hm2).2.2⟩
                  let key := Key.proof rule as1 ps1
                  simp only [← hc2.2.1]
                  cases hsl : u1.slots[key]? with
                  | some k =>
                    simp only [StateT.run_bind, StateT.run_modify, pure_bind, ← hmarkEq]
                    have hre := emit_sameCore_reuse (start := ⟨st.out.code.size, st.out.next⟩) (slot := k)
                      (a₁ := {u1 with shared := u1.shared + 1}) (a₂ := {u2 with shared := u2.shared + 1})
                      ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1, hc2.2.2.2.2.1, hc2.2.2.2.2.2⟩
                    rcases hr1 : (reuse ⟨st.out.code.size, st.out.next⟩ k).run {u1 with shared := u1.shared + 1} with e1 | ⟨rv1, ro1⟩ <;>
                    rcases hr2 : (reuse ⟨st.out.code.size, st.out.next⟩ k).run {u2 with shared := u2.shared + 1} with e2 | ⟨rv2, ro2⟩ <;>
                      simp [hr1, hr2, StateT.run_map] at hre ⊢
                    · exact hre
                    · obtain ⟨rfl, hc3⟩ := hre
                      obtain ⟨_, rfl, _, rfl⟩ := reuse_ok_inv hr1
                      have hwRun : (witness input (dag.unfold id)).run out₂ = .ok (rv1, ro2) := by
                        rw [WitnessDAG.unfold_app hid hnode hltC, witness]
                        have hsl2 : u2.slots[Key.proof rule as1 ps1]? = some rv1 := hc2.2.1 ▸ hsl
                        simp [hpr, har, ← hmarkEq, hp2, ha2, hsl2, hr2]
                      have hcp2 := (witness_cached input (dag.unfold id) hwRun).2
                      have hcp1 : CachedProof input _ (dag.unfold id) rv1 :=
                        hcp2.mono (SlotsMono.of_sameCore hc3.symm)
                      have hmReuse : SlotsMono s1.out
                          {u1 with code := (u1.code.shrink st.out.code.size).push (.ref rv1),
                                   shared := u1.shared + 1} :=
                        hm2.trans (SlotsMono.of_code_shared u1 _ _)
                      exact ⟨rfl, hc3, hm1.trans hmReuse, (hi2.mono (SlotsMono.of_code_shared u1 _ _)).set hcp1⟩
                  | none =>
                    cases hsub : decl.conclusion.substitute (Substitution.ofList args) with
                    | none => simp
                    | some result =>
                      have hinst := (emit_substitution ha1 (Preterm.substitute_sound hsub)
                        u1 (SlotsMono.refl _)).1
                      have hres := (emit_sameCore_expr_op input.publicCount input.dummies result).1 hc2
                      rcases he1 : (expression input.publicCount input.dummies result).run u1 with e1 | ⟨ev1, eo1⟩ <;>
                      rcases he2 : (expression input.publicCount input.dummies result).run u2 with e2 | ⟨ev2, eo2⟩ <;>
                        simp [hinst, he1, he2] at hres ⊢
                      · exact hres
                      · obtain ⟨rfl, hc3⟩ := hres
                        obtain ⟨hm3, _⟩ := (expression_and_operands_cached input.publicCount input.dummies result).1 he1
                        have hsv := emit_sameCore_save (k := key) (c := .thmSave rule)
                          (a₁ := {eo1 with applications := eo1.applications + 1})
                          (a₂ := {eo2 with applications := eo2.applications + 1})
                          ⟨hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2.1, hc3.2.2.2.2.1, by rw [hc3.2.2.2.2.2]⟩
                        rcases hs1 : (save key (.thmSave rule)).run {eo1 with applications := eo1.applications + 1} with e1 | ⟨sv1, so1⟩ <;>
                        rcases hs2 : (save key (.thmSave rule)).run {eo2 with applications := eo2.applications + 1} with e2 | ⟨sv2, so2⟩ <;>
                          simp [hs1, hs2] at hsv ⊢
                        · exact hsv
                        · obtain ⟨rfl, hc4⟩ := hsv
                          have hfresh1 : eo1.slots[key]? = none :=
                            ((expression_preserves_proof_slot result).1 he1).trans hsl
                          obtain ⟨_, _, _, hm4⟩ := save_slotsMono (a := {eo1 with applications := eo1.applications + 1}) hfresh1 hs1
                          have hmStep : SlotsMono s1.out so1 :=
                            hm2.trans (hm3.trans ⟨hm4.1, hm4.2.1, hm4.2.2⟩)
                          have hwRun : (witness input (dag.unfold id)).run out₂ = .ok (sv1, so2) := by
                            rw [WitnessDAG.unfold_app hid hnode hltC, witness]
                            have hsl2 : u2.slots[Key.proof rule as1 ps1]? = none := hc2.2.1 ▸ hsl
                            simpa [hpr, har, ← hmarkEq, hp2, ha2, hsl2, hsub, he2] using hs2
                          have hcp2 := (witness_cached input (dag.unfold id) hwRun).2
                          have hcp1 : CachedProof input so1 (dag.unfold id) sv1 :=
                            hcp2.mono (SlotsMono.of_sameCore hc4.symm)
                          exact ⟨rfl, hc4, hm1.trans hmStep, (hi2.mono (hm3.trans ⟨hm4.1, hm4.2.1, hm4.2.2⟩)).set hcp1⟩
    | none =>
      exfalso
      have hlt : id < st.nodeSlots.size := hinv.1.symm ▸ hid
      rw [Array.getElem?_eq_getElem hlt] at hslot
      cases hslot

private def emitHypsDAG (n : Nat) (hs : List Preterm) : DAGEmit Unit :=
  forIn hs () fun h _ => do
    let _ ← liftEmit (expression n #[] h)
    pushHypCmd
    pure (.yield ())

private def emitHypsTree (n : Nat) (hs : List Preterm) : Emit Unit :=
  forIn hs () fun h _ => do
    let _ ← expression n #[] h
    modify fun s => {s with
      code := s.code.push .hyp
      hypotheses := s.hypotheses.push s.next
      next := s.next + 1}
    pure (.yield ())

private theorem emitHyps_eq (n : Nat) (hs : List Preterm) (sz : Nat) :
    ∀ (out₀ : Output),
      match (emitHypsDAG n hs).run ⟨out₀, Array.replicate sz none, {}⟩,
            (emitHypsTree n hs).run out₀ with
      | .ok (_, st'), .ok (_, out') =>
          st'.out = out' ∧ st'.nodeSlots = Array.replicate sz none ∧ st'.arguments = {}
      | .error e₁, .error e₂ => e₁ = e₂
      | _, _ => False := by
  induction hs with
  | nil =>
    intro out₀
    simp [emitHypsDAG, emitHypsTree, except_pure_eq]
  | cons h hs ih =>
    intro out₀
    simp only [emitHypsDAG, emitHypsTree, List.forIn_cons, StateT.run_bind, liftEmit_run]
    cases he : (expression n #[] h).run out₀ with
    | error e => simp [except_bind_error]
    | ok pair =>
      simp only [StateT.run_modify, StateT.run_pure, pushHypCmd_run, except_bind_ok, except_pure_eq]
      exact ih {pair.2 with
        code := pair.2.code.push .hyp
        hypotheses := pair.2.hypotheses.push pair.2.next
        next := pair.2.next + 1}

/-- **Exact byte-for-byte equivalence between DAG emission and tree emission:**
for every topologically sorted `WitnessDAG` and valid root `root`, `encodeDAG` produces
the exact same MMB `entry`, `proof` command stream, `applications`, `heapSize`, and
`boundCount` (or identical error) as `ProofEncoding.encode` on `dag.unfold root`. -/
theorem encodeDAG_eq_encode
    (rules : TheoremSignature) (statement : TheoremDecl)
    (dummies : Array Nat) (dag : WitnessDAG) (root : Nat)
    (htop : dag.TopSorted) (hroot : root < dag.nodes.size) :
    (encodeDAG rules statement dummies dag root).map
        (fun r => (r.entry, r.proof, r.applications, r.heapSize, r.boundCount)) =
      (encode rules statement dummies (dag.unfold root)).map
        (fun r => (r.entry, r.proof, r.applications, r.heapSize, r.boundCount)) := by
  unfold encodeDAG encode
  cases hd : declaration statement with
  | error e => rfl
  | ok entry =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    let initOut : Output := {next := entry.args.length, bound := entry.args.countP (·.bound)}
    have hhyps := emitHyps_eq entry.args.length statement.hypotheses dag.nodes.size initOut
    have hDAG : (emitDAG ⟨rules, entry.args.length, dummies⟩ statement.hypotheses dag root).run
        ⟨initOut, Array.replicate dag.nodes.size none, {}⟩ =
        ((emitHypsDAG entry.args.length statement.hypotheses) >>= fun _ =>
          (emitDAGNode ⟨rules, entry.args.length, dummies⟩ dag root >>= fun _ => pure ())).run
        ⟨initOut, Array.replicate dag.nodes.size none, {}⟩ := rfl
    have hTree : (emit ⟨rules, entry.args.length, dummies⟩ statement.hypotheses (dag.unfold root)).run
        initOut =
        ((emitHypsTree entry.args.length statement.hypotheses) >>= fun _ =>
          (witness ⟨rules, entry.args.length, dummies⟩ (dag.unfold root) >>= fun _ => pure ())).run
        initOut := rfl
    rw [hDAG, hTree, StateT.run_bind, StateT.run_bind]
    rcases hh1 : (emitHypsDAG entry.args.length statement.hypotheses).run
        ⟨initOut, Array.replicate dag.nodes.size none, {}⟩ with e1 | ⟨u1, st1⟩ <;>
    rcases hh2 : (emitHypsTree entry.args.length statement.hypotheses).run initOut with e2 | ⟨u2, out1⟩ <;>
      simp only [hh1, hh2] at hhyps
    · exact congrArg Except.error hhyps
    · obtain ⟨houtEq, hnsEq, hargs⟩ := hhyps
      have hinv0 : DAGInv ⟨rules, entry.args.length, dummies⟩ dag st1 := by
        refine ⟨by rw [hnsEq]; simp, ?_, fun j hj slot hget => ?_⟩
        · intro t k h
          simp [hargs] at h
        rw [hnsEq, Array.getElem?_replicate] at hget
        split at hget <;> cases hget
      have hnode := emitDAGNode_eq_witness ⟨rules, entry.args.length, dummies⟩ dag htop
        root hroot st1 out1 hinv0 (houtEq ▸ SameCore.refl _)
      simp only [StateT.run_bind, StateT.run_pure, except_bind_ok, except_pure_eq]
      rcases hn1 : (emitDAGNode ⟨rules, entry.args.length, dummies⟩ dag root).run st1 with e1 | ⟨rv1, st2⟩ <;>
      rcases hn2 : (witness ⟨rules, entry.args.length, dummies⟩ (dag.unfold root)).run out1 with e2 | ⟨rv2, out2⟩ <;>
        simp only [hn1, hn2] at hnode
      · exact congrArg Except.error hnode
      · obtain ⟨_, hc, _, _⟩ := hnode
        simp [Except.map, hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2]

/-- Successful DAG compilation preserves the entire public theorem statement. -/
theorem encodeDAG_read {sig : TermSignature} {terms : List TermEntry} {d : TheoremDecl}
    {rules : TheoremSignature} {dummies : Array Nat} {dag : WitnessDAG} {root : Nat}
    {r : Encoded}
    (htop : dag.TopSorted) (hroot : root < dag.nodes.size)
    (arities : ∀ i td, sig i = some td → Statements.arityOf terms i = some td.arguments.length)
    (ht : ∃ s, Preterm.HasType sig d.arguments d.conclusion [] s)
    (hyps : ∀ h ∈ d.hypotheses, ∃ s, Preterm.HasType sig d.arguments h [] s)
    (ok : encodeDAG rules d dummies dag root = .ok r) :
    Statements.theoremDecl terms r.entry = some d := by
  have heq := encodeDAG_eq_encode rules d dummies dag root htop hroot
  rw [ok] at heq
  cases h2 : encode rules d dummies (dag.unfold root) with
  | error e => rw [h2] at heq; simp [Except.map] at heq
  | ok r₂ =>
    rw [h2] at heq
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at heq
    rw [heq.1]
    exact encode_read arities ht hyps h2

/-- All heap references emitted by `encodeDAG` point strictly backwards, with exact final heap size. -/
theorem encodeDAG_heap {rules : TheoremSignature} {d : TheoremDecl}
    {ds : Array Nat} {dag : WitnessDAG} {root : Nat} {r : Encoded}
    (htop : dag.TopSorted) (hroot : root < dag.nodes.size)
    (ok : encodeDAG rules d ds dag root = .ok r) :
    r.proof.foldlM heapStep r.entry.args.length = some r.heapSize := by
  have heq := encodeDAG_eq_encode rules d ds dag root htop hroot
  rw [ok] at heq
  cases h2 : encode rules d ds (dag.unfold root) with
  | error e => rw [h2] at heq; simp [Except.map] at heq
  | ok r₂ =>
    rw [h2] at heq
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨h1, h2p, _, h4, _⟩ := heq
    rw [h1, h2p, h4]
    exact encode_heap h2

/-- At every reachable `.ref idx` in a DAG-emitted MMB program, the machine heap has already
allocated `idx`. -/
theorem encodeDAG_reference_allocated {rules : TheoremSignature} {d : TheoremDecl}
    {ds : Array Nat} {dag : WitnessDAG} {root : Nat} {r : Encoded}
    (htop : dag.TopSorted) (hroot : root < dag.nodes.size)
    (ok : encodeDAG rules d ds dag root = .ok r)
    {before after : List ProofCmd} {idx : Nat}
    (atRef : r.proof = before ++ .ref idx :: after)
    {t : Tables} {m : Mode} {a b : State}
    (size : a.heap.length = r.entry.args.length)
    (executed : run t m a before = some b) :
    ∃ cell, b.heap[idx]? = some cell := by
  have heq := encodeDAG_eq_encode rules d ds dag root htop hroot
  rw [ok] at heq
  cases h2 : encode rules d ds (dag.unfold root) with
  | error e => rw [h2] at heq; simp [Except.map] at heq
  | ok r₂ =>
    rw [h2] at heq
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨h1, h2p, _, _, _⟩ := heq
    exact reference_allocated h2 (h2p.symm.trans atRef) (size.trans (congrArg (fun e => e.args.length) h1)) executed

/-! ## Verified reference-counted heap pruning

`encodeDAG` saves every allocated term and theorem application into the MMB heap (`termSave` /
`thmSave`) so later nodes can share them via `.ref`. In practice, ~75–80% of emitted heap slots are
never referenced again. Because `termSave` vs `term` (and `thmSave` vs `thm`) differ *only* in
whether `state.heap` grows by 1, turning unreferenced saves into non-saving commands and compacting
`.ref` indices preserves exact MMB machine execution (`checkAssertion`) while shrinking the heap
within stock `mm0-c`'s fixed `HEAP_SIZE = 65536`. -/

def countRefsStep (counts : Array Nat) (cmd : ProofCmd) : Array Nat :=
  match cmd with
  | .ref idx =>
      if h : idx < counts.size then
        let n := counts[idx]
        counts.set idx (n + 1)
      else counts
  | _ => counts

/-- Count how many `.ref idx` commands in `cmds` target each heap slot `< cap`. -/
def countRefs (cap : Nat) (cmds : List ProofCmd) : Array Nat :=
  cmds.foldl countRefsStep (Array.replicate cap 0)

/-- One step of reference-counted heap pruning: turns unreferenced `.termSave`/`.thmSave`
into `.term`/`.thm`, compacts allocated slots through `slotMap`, and remaps `.ref` targets. -/
def pruneStep (counts : Array Nat) (slotMap : Array Nat) (newSlot : Nat)
    (cmd : ProofCmd) : ProofCmd × Array Nat × Nat :=
  match cmd with
  | .termSave t =>
      if counts.getD slotMap.size 0 != 0 then
        (.termSave t, slotMap.push newSlot, newSlot + 1)
      else
        (.term t, slotMap.push 0, newSlot)
  | .thmSave T =>
      if counts.getD slotMap.size 0 != 0 then
        (.thmSave T, slotMap.push newSlot, newSlot + 1)
      else
        (.thm T, slotMap.push 0, newSlot)
  | .dummy s => (.dummy s, slotMap.push newSlot, newSlot + 1)
  | .hyp => (.hyp, slotMap.push newSlot, newSlot + 1)
  | .convSave => (.convSave, slotMap.push newSlot, newSlot + 1)
  | .save => (.save, slotMap.push newSlot, newSlot + 1)
  | .ref idx =>
      if h : idx < slotMap.size then
        (.ref slotMap[idx], slotMap, newSlot)
      else
        (.ref newSlot, slotMap, newSlot)
  | other => (other, slotMap, newSlot)

/-- Tail-recursive accumulator loop for `pruneHeap` (safe for million-command streams). -/
def pruneLoop (counts : Array Nat) (slotMap : Array Nat) (newSlot : Nat)
    (acc : Array ProofCmd) : List ProofCmd → Array ProofCmd × Nat
  | [] => (acc, newSlot)
  | cmd :: rest =>
      let (cmd', slotMap', newSlot') := pruneStep counts slotMap newSlot cmd
      pruneLoop counts slotMap' newSlot' (acc.push cmd') rest

/-- Reference-counted heap pruning on an MMB proof command stream. -/
def pruneHeap (numArgs : Nat) (cmds : List ProofCmd) : List ProofCmd × Nat :=
  let counts := countRefs (numArgs + cmds.length) cmds
  let initMap := Array.range numArgs
  let (out, finalHeap) := pruneLoop counts initMap numArgs #[] cmds
  (out.toList, finalHeap)

private theorem pruneLoop_acc (counts slotMap : Array Nat) (newSlot : Nat)
    (acc : Array ProofCmd) (cmds : List ProofCmd) :
    (pruneLoop counts slotMap newSlot acc cmds).1.toList =
      acc.toList ++ (pruneLoop counts slotMap newSlot #[] cmds).1.toList ∧
    (pruneLoop counts slotMap newSlot acc cmds).2 =
      (pruneLoop counts slotMap newSlot #[] cmds).2 := by
  induction cmds generalizing slotMap newSlot acc with
  | nil => simp [pruneLoop]
  | cons cmd rest ih =>
    simp only [pruneLoop]
    rcases pruneStep counts slotMap newSlot cmd with ⟨cmd', slotMap', newSlot'⟩
    have h1 := ih slotMap' newSlot' (acc.push cmd')
    have h2 := ih slotMap' newSlot' (#[].push cmd')
    constructor
    · rw [h1.1, h2.1]; simp [List.append_assoc]
    · rw [h1.2, h2.2]

private theorem pruneLoop_cons (counts slotMap : Array Nat) (newSlot : Nat)
    (cmd : ProofCmd) (rest : List ProofCmd) :
    let (cmd', slotMap', newSlot') := pruneStep counts slotMap newSlot cmd
    (pruneLoop counts slotMap newSlot #[] (cmd :: rest)).1.toList =
      cmd' :: (pruneLoop counts slotMap' newSlot' #[] rest).1.toList ∧
    (pruneLoop counts slotMap newSlot #[] (cmd :: rest)).2 =
      (pruneLoop counts slotMap' newSlot' #[] rest).2 := by
  simp only [pruneLoop]
  rcases pruneStep counts slotMap newSlot cmd with ⟨cmd', slotMap', newSlot'⟩
  have h := pruneLoop_acc counts slotMap' newSlot' (#[].push cmd') rest
  simpa using h

private theorem array_getD_eq (a : Array Nat) (j : Nat) :
    a.getD j 0 = if h : j < a.size then a[j] else 0 := by
  simp only [Array.getD]
  split <;> rfl

private theorem countRefsStep_size (counts : Array Nat) (cmd : ProofCmd) :
    (countRefsStep counts cmd).size = counts.size := by
  cases cmd with
  | ref idx =>
    simp only [countRefsStep]
    split
    · simp
    · rfl
  | _ => rfl

private theorem countRefsStep_mono (counts : Array Nat) (cmd : ProofCmd) (j : Nat) :
    counts.getD j 0 ≤ (countRefsStep counts cmd).getD j 0 := by
  cases cmd with
  | ref idx =>
    simp only [countRefsStep]
    split
    · rename_i hlt
      simp only [array_getD_eq, Array.size_set]
      by_cases hj : j < counts.size
      · simp only [hj, ↓reduceDIte]
        by_cases heq : idx = j
        · subst heq; simp
        · simp [Array.getElem_set_ne hlt hj heq]
      · simp [hj]
    · exact Nat.le_refl _
  | _ => exact Nat.le_refl _

private theorem countRefsStep_ref_pos (counts : Array Nat) (idx : Nat) (h : idx < counts.size) :
    0 < (countRefsStep counts (.ref idx)).getD idx 0 := by
  simp only [countRefsStep, h, ↓reduceDIte, array_getD_eq, Array.size_set, Array.getElem_set_self]
  omega

private theorem foldl_countRefsStep_size (counts : Array Nat) (cmds : List ProofCmd) :
    (cmds.foldl countRefsStep counts).size = counts.size := by
  induction cmds generalizing counts with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ih, countRefsStep_size]

private theorem foldl_countRefsStep_mono (counts : Array Nat) (cmds : List ProofCmd) (j : Nat) :
    counts.getD j 0 ≤ (cmds.foldl countRefsStep counts).getD j 0 := by
  induction cmds generalizing counts with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (countRefsStep_mono counts c j) (ih _ )

private theorem foldl_countRefsStep_pos (counts : Array Nat) (cmds : List ProofCmd) (idx : Nat)
    (h : idx < counts.size) (hmem : .ref idx ∈ cmds) :
    0 < (cmds.foldl countRefsStep counts).getD idx 0 := by
  induction cmds generalizing counts with
  | nil => cases hmem
  | cons c cs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact Nat.lt_of_lt_of_le (countRefsStep_ref_pos counts idx h)
        (foldl_countRefsStep_mono _ cs idx)
    · exact ih (countRefsStep counts c) (by rw [countRefsStep_size]; exact h) htail

private theorem countRefs_pos (cap : Nat) (cmds : List ProofCmd) (idx : Nat)
    (h : idx < cap) (hmem : .ref idx ∈ cmds) :
    0 < (countRefs cap cmds).getD idx 0 := by
  unfold countRefs
  exact foldl_countRefsStep_pos (Array.replicate cap 0) cmds idx (by simpa using h) hmem

private structure PruneRel (counts slotMap : Array Nat) (newSlot : Nat)
    (s₁ s₂ : State) : Prop where
  store : s₂.store = s₁.store
  stack : s₂.stack = s₁.stack
  hyps : s₂.hyps = s₁.hyps
  nextBound : s₂.nextBound = s₁.nextBound
  varCount : s₂.varCount = s₁.varCount
  oldLen : s₁.heap.length = slotMap.size
  newLen : s₂.heap.length = newSlot
  heapMap : ∀ i (hi : i < slotMap.size),
    0 < counts.getD i 0 →
      slotMap[i] < newSlot ∧ s₂.heap[slotMap[i]]? = s₁.heap[i]?

private theorem popExpr_heap_indep (store : List Alloc) (stack : List Elem)
    (h₁ h₂ : List Elem) (hyps : List Nat) (nb vc : Nat) :
    match (⟨store, stack, h₁, hyps, nb, vc⟩ : State).popExpr,
          (⟨store, stack, h₂, hyps, nb, vc⟩ : State).popExpr with
    | none, none => True
    | some (e₁, u₁), some (e₂, u₂) =>
        e₁ = e₂ ∧ u₁.heap = h₁ ∧ u₂ = { u₁ with heap := h₂ }
    | _, _ => False := by
  cases stack with
  | nil => simp [State.popExpr, State.pop]
  | cons x xs =>
    cases x <;> simp [State.popExpr, State.pop]

private theorem popExprs_heap_indep (n : Nat) :
    ∀ (store : List Alloc) (stack : List Elem) (h₁ h₂ : List Elem)
      (hyps : List Nat) (nb vc : Nat),
    match (⟨store, stack, h₁, hyps, nb, vc⟩ : State).popExprs n,
          (⟨store, stack, h₂, hyps, nb, vc⟩ : State).popExprs n with
    | none, none => True
    | some (es₁, u₁), some (es₂, u₂) =>
        es₁ = es₂ ∧ u₁.heap = h₁ ∧ u₂ = { u₁ with heap := h₂ }
    | _, _ => False := by
  induction n with
  | zero =>
    intro store stack h₁ h₂ hyps nb vc
    simp [State.popExprs]
  | succ k ih =>
    intro store stack h₁ h₂ hyps nb vc
    simp only [State.popExprs]
    have hp := popExpr_heap_indep store stack h₁ h₂ hyps nb vc
    rcases h1 : (⟨store, stack, h₁, hyps, nb, vc⟩ : State).popExpr with _ | ⟨e₁, m₁⟩ <;>
    rcases h2 : (⟨store, stack, h₂, hyps, nb, vc⟩ : State).popExpr with _ | ⟨e₂, m₂⟩ <;>
      simp [h1, h2] at hp ⊢
    obtain ⟨rfl, hm1h, rfl⟩ := hp
    rcases m₁ with ⟨ms, mst, mh, mhy, mnb, mvc⟩
    dsimp only at hm1h
    subst mh
    have hrest := ih ms mst h₁ h₂ mhy mnb mvc
    rcases hr1 : (⟨ms, mst, h₁, mhy, mnb, mvc⟩ : State).popExprs k with _ | ⟨es₁, u₁⟩ <;>
    rcases hr2 : (⟨ms, mst, h₂, mhy, mnb, mvc⟩ : State).popExprs k with _ | ⟨es₂, u₂⟩ <;>
      simp [hr1, hr2] at hrest ⊢
    obtain ⟨rfl, hu1h, rfl⟩ := hrest
    exact ⟨rfl, hu1h, rfl⟩

private theorem stepTerm_heap_indep (tables : Tables) (mode : Mode)
    (store : List Alloc) (stack : List Elem) (h₁ h₂ : List Elem)
    (hyps : List Nat) (nb vc : Nat) (t : Nat) (save₁ save₂ : Bool) :
    match stepTerm tables mode ⟨store, stack, h₁, hyps, nb, vc⟩ t save₁,
          stepTerm tables mode ⟨store, stack, h₂, hyps, nb, vc⟩ t save₂ with
    | none, none => True
    | some u₁, some u₂ =>
        u₂.store = u₁.store ∧ u₂.stack = u₁.stack ∧ u₂.hyps = u₁.hyps ∧
        u₂.nextBound = u₁.nextBound ∧ u₂.varCount = u₁.varCount ∧
        ∃ e, u₁.heap = (if save₁ then h₁ ++ [.expr e] else h₁) ∧
             u₂.heap = (if save₂ then h₂ ++ [.expr e] else h₂)
    | _, _ => False := by
  unfold stepTerm
  cases tables.terms[t]? with
  | none => trivial
  | some entry =>
    dsimp only [bind, Option.bind]
    have hp := popExprs_heap_indep entry.args.length store stack h₁ h₂ hyps nb vc
    rcases h1 : (⟨store, stack, h₁, hyps, nb, vc⟩ : State).popExprs entry.args.length with _ | ⟨es₁, m₁⟩ <;>
    rcases h2 : (⟨store, stack, h₂, hyps, nb, vc⟩ : State).popExprs entry.args.length with _ | ⟨es₂, m₂⟩ <;>
      simp [h1, h2] at hp ⊢
    obtain ⟨rfl, hm1h, rfl⟩ := hp
    have htype : m₁.typeOf = ({ m₁ with heap := h₂ } : State).typeOf := rfl
    rw [← htype]
    cases es₁.mapM m₁.typeOf with
    | none => simp
    | some types =>
      dsimp only [bind, Option.bind]
      by_cases hfit : (types.zip entry.args).all (fun (source, target) => source.fits target) = true
      · simp only [hfit, ↓reduceIte]
        cases save₁ <;> cases save₂ <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, m₁.store.length, by simp [State.alloc, State.push, hm1h], by simp [State.alloc, State.push]⟩
      · simp [hfit]

private theorem stepThm_heap_indep (tables : Tables)
    (store : List Alloc) (stack : List Elem) (h₁ h₂ : List Elem)
    (hyps : List Nat) (nb vc : Nat) (T : Nat) (save₁ save₂ : Bool) :
    match stepThm tables ⟨store, stack, h₁, hyps, nb, vc⟩ T save₁,
          stepThm tables ⟨store, stack, h₂, hyps, nb, vc⟩ T save₂ with
    | none, none => True
    | some u₁, some u₂ =>
        u₂.store = u₁.store ∧ u₂.stack = u₁.stack ∧ u₂.hyps = u₁.hyps ∧
        u₂.nextBound = u₁.nextBound ∧ u₂.varCount = u₁.varCount ∧
        ∃ e, u₁.heap = (if save₁ then h₁ ++ [.proof e] else h₁) ∧
             u₂.heap = (if save₂ then h₂ ++ [.proof e] else h₂)
    | _, _ => False := by
  unfold stepThm
  cases tables.thms[T]? with
  | none => trivial
  | some entry =>
    dsimp only [bind, Option.bind]
    have hp1 := popExpr_heap_indep store stack h₁ h₂ hyps nb vc
    rcases h1 : (⟨store, stack, h₁, hyps, nb, vc⟩ : State).popExpr with _ | ⟨e₁, m₁⟩ <;>
    rcases h2 : (⟨store, stack, h₂, hyps, nb, vc⟩ : State).popExpr with _ | ⟨e₂, m₂⟩ <;>
      simp [h1, h2] at hp1 ⊢
    obtain ⟨rfl, hm1h, rfl⟩ := hp1
    rcases m₁ with ⟨ms, mst, mh, mhy, mnb, mvc⟩
    dsimp only at hm1h
    subst mh
    have hp2 := popExprs_heap_indep entry.args.length ms mst h₁ h₂ mhy mnb mvc
    rcases hs1 : (⟨ms, mst, h₁, mhy, mnb, mvc⟩ : State).popExprs entry.args.length with _ | ⟨es₁, k₁⟩ <;>
    rcases hs2 : (⟨ms, mst, h₂, mhy, mnb, mvc⟩ : State).popExprs entry.args.length with _ | ⟨es₂, k₂⟩ <;>
      simp [hs1, hs2] at hp2 ⊢
    obtain ⟨rfl, hk1h, rfl⟩ := hp2
    have htype : k₁.typeOf = ({ k₁ with heap := h₂ } : State).typeOf := rfl
    rw [← htype]
    cases es₁.mapM k₁.typeOf with
    | none => simp
    | some types =>
      dsimp only [bind, Option.bind]
      by_cases hfit : ((types.zip entry.args).all (fun (source, target) => source.fits target) &&
          thmArgsDisjoint entry.args types) = true
      · simp only [hfit, ↓reduceIte]
        cases unifyRun k₁.store .apply ⟨[e₁], es₁.map (·, false), k₁.stack, k₁.hyps⟩ entry.unify with
        | none => simp
        | some u =>
          cases save₁ <;> cases save₂ <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, e₁, by simp [hk1h], by simp⟩
      · simp [hfit]

private theorem pruneRel_push_kept {counts slotMap : Array Nat} {newSlot : Nat}
    {s₁ s₂ u₁ u₂ : State} {elem : Elem}
    (hrel : PruneRel counts slotMap newSlot s₁ s₂)
    (hstore : u₂.store = u₁.store) (hstack : u₂.stack = u₁.stack)
    (hhyps : u₂.hyps = u₁.hyps) (hnb : u₂.nextBound = u₁.nextBound)
    (hvc : u₂.varCount = u₁.varCount)
    (hh1 : u₁.heap = s₁.heap ++ [elem]) (hh2 : u₂.heap = s₂.heap ++ [elem]) :
    PruneRel counts (slotMap.push newSlot) (newSlot + 1) u₁ u₂ := by
  refine ⟨hstore, hstack, hhyps, hnb, hvc,
    by rw [hh1, List.length_append, hrel.oldLen]; simp,
    by rw [hh2, List.length_append, hrel.newLen]; simp, ?_⟩
  intro i hi hpos
  simp only [Array.size_push] at hi
  by_cases hlt : i < slotMap.size
  · rw [Array.getElem_push_lt hlt]
    obtain ⟨hsm, hget⟩ := hrel.heapMap i hlt hpos
    have hOld := hrel.oldLen
    have hNew := hrel.newLen
    refine ⟨Nat.lt_succ_of_lt hsm, ?_⟩
    rw [hh1, hh2, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), hget]
  · have hiEq : i = slotMap.size := by omega
    subst hiEq
    rw [Array.getElem_push_eq]
    refine ⟨Nat.lt_succ_self _, ?_⟩
    rw [hh1, hh2, ← hrel.newLen, ← hrel.oldLen,
      List.getElem?_append_right (Nat.le_refl _),
      List.getElem?_append_right (Nat.le_refl _)]
    simp

private theorem pruneRel_push_dropped {counts slotMap : Array Nat} {newSlot : Nat}
    {s₁ s₂ u₁ u₂ : State} {elem : Elem}
    (hrel : PruneRel counts slotMap newSlot s₁ s₂)
    (hzero : counts.getD slotMap.size 0 = 0)
    (hstore : u₂.store = u₁.store) (hstack : u₂.stack = u₁.stack)
    (hhyps : u₂.hyps = u₁.hyps) (hnb : u₂.nextBound = u₁.nextBound)
    (hvc : u₂.varCount = u₁.varCount)
    (hh1 : u₁.heap = s₁.heap ++ [elem]) (hh2 : u₂.heap = s₂.heap) :
    PruneRel counts (slotMap.push 0) newSlot u₁ u₂ := by
  refine ⟨hstore, hstack, hhyps, hnb, hvc,
    by rw [hh1, List.length_append, hrel.oldLen]; simp,
    by rw [hh2, hrel.newLen], ?_⟩
  intro i hi hpos
  simp only [Array.size_push] at hi
  by_cases hlt : i < slotMap.size
  · rw [Array.getElem_push_lt hlt]
    obtain ⟨hsm, hget⟩ := hrel.heapMap i hlt hpos
    have hOld := hrel.oldLen
    refine ⟨hsm, ?_⟩
    rw [hh1, hh2, List.getElem?_append_left (by omega), hget]
  · have hiEq : i = slotMap.size := by omega
    subst hiEq
    omega

private theorem pruneRel_same_heap {counts slotMap : Array Nat} {newSlot : Nat}
    {s₁ s₂ u₁ u₂ : State}
    (hrel : PruneRel counts slotMap newSlot s₁ s₂)
    (hstore : u₂.store = u₁.store) (hstack : u₂.stack = u₁.stack)
    (hhyps : u₂.hyps = u₁.hyps) (hnb : u₂.nextBound = u₁.nextBound)
    (hvc : u₂.varCount = u₁.varCount)
    (hh1 : u₁.heap = s₁.heap) (hh2 : u₂.heap = s₂.heap) :
    PruneRel counts slotMap newSlot u₁ u₂ := by
  refine ⟨hstore, hstack, hhyps, hnb, hvc,
    by rw [hh1, hrel.oldLen], by rw [hh2, hrel.newLen], ?_⟩
  intro i hi hpos
  rw [hh1, hh2]
  exact hrel.heapMap i hi hpos

private theorem pruneStep_sim (tables : Tables) (mode : Mode)
    (counts slotMap : Array Nat) (newSlot : Nat) (s₁ s₂ : State) (cmd : ProofCmd)
    (hrel : PruneRel counts slotMap newSlot s₁ s₂)
    (href : ∀ idx, cmd = .ref idx → idx < slotMap.size → 0 < counts.getD idx 0) :
    let (cmd', slotMap', newSlot') := pruneStep counts slotMap newSlot cmd
    match step tables mode s₁ cmd, step tables mode s₂ cmd' with
    | none, none => True
    | some u₁, some u₂ => PruneRel counts slotMap' newSlot' u₁ u₂
    | _, _ => False := by
  rcases s₁ with ⟨store, stack, h₁, hyps, nb, vc⟩
  rcases s₂ with ⟨store₂, stack₂, h₂, hyps₂, nb₂, vc₂⟩
  have hst := hrel.store; have hsk := hrel.stack; have hhy := hrel.hyps
  have hnb := hrel.nextBound; have hvc := hrel.varCount
  dsimp only at hst hsk hhy hnb hvc
  subst store₂; subst stack₂; subst hyps₂; subst nb₂; subst vc₂
  cases cmd with
  | term t =>
    simp only [pruneStep, step]
    have h := stepTerm_heap_indep tables mode store stack h₁ h₂ hyps nb vc t false false
    rcases h1 : stepTerm tables mode ⟨store, stack, h₁, hyps, nb, vc⟩ t false with _ | u₁ <;>
    rcases h2 : stepTerm tables mode ⟨store, stack, h₂, hyps, nb, vc⟩ t false with _ | u₂ <;>
      simp [h1, h2] at h ⊢
    obtain ⟨hs, hk, hh, hnb, hvc, hu1, hu2⟩ := h
    exact pruneRel_same_heap hrel hs hk hh hnb hvc hu1 hu2
  | termSave t =>
    simp only [pruneStep]
    by_cases hkeep : counts.getD slotMap.size 0 != 0
    · simp only [hkeep, ↓reduceIte, step]
      have h := stepTerm_heap_indep tables mode store stack h₁ h₂ hyps nb vc t true true
      rcases h1 : stepTerm tables mode ⟨store, stack, h₁, hyps, nb, vc⟩ t true with _ | u₁ <;>
      rcases h2 : stepTerm tables mode ⟨store, stack, h₂, hyps, nb, vc⟩ t true with _ | u₂ <;>
        simp [h1, h2] at h ⊢
      obtain ⟨hs, hk, hh, hnb, hvc, _, hu1, hu2⟩ := h
      exact pruneRel_push_kept hrel hs hk hh hnb hvc hu1 hu2
    · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, step]
      have hzero : counts.getD slotMap.size 0 = 0 := by
        simpa [bne_iff_ne] using hkeep
      have h := stepTerm_heap_indep tables mode store stack h₁ h₂ hyps nb vc t true false
      rcases h1 : stepTerm tables mode ⟨store, stack, h₁, hyps, nb, vc⟩ t true with _ | u₁ <;>
      rcases h2 : stepTerm tables mode ⟨store, stack, h₂, hyps, nb, vc⟩ t false with _ | u₂ <;>
        simp [h1, h2] at h ⊢
      obtain ⟨hs, hk, hh, hnb, hvc, ⟨_, hu1⟩, hu2⟩ := h
      exact pruneRel_push_dropped hrel hzero hs hk hh hnb hvc hu1 hu2
  | thm T =>
    simp only [pruneStep, step]
    by_cases hm : mode = .assertion
    · simp only [hm, ↓reduceIte]
      have h := stepThm_heap_indep tables store stack h₁ h₂ hyps nb vc T false false
      rcases h1 : stepThm tables ⟨store, stack, h₁, hyps, nb, vc⟩ T false with _ | u₁ <;>
      rcases h2 : stepThm tables ⟨store, stack, h₂, hyps, nb, vc⟩ T false with _ | u₂ <;>
        simp [h1, h2] at h ⊢
      obtain ⟨hs, hk, hh, hnb, hvc, hu1, hu2⟩ := h
      exact pruneRel_same_heap hrel hs hk hh hnb hvc hu1 hu2
    · simp [hm]
  | thmSave T =>
    simp only [pruneStep]
    by_cases hkeep : counts.getD slotMap.size 0 != 0
    · simp only [hkeep, ↓reduceIte, step]
      by_cases hm : mode = .assertion
      · simp only [hm, ↓reduceIte]
        have h := stepThm_heap_indep tables store stack h₁ h₂ hyps nb vc T true true
        rcases h1 : stepThm tables ⟨store, stack, h₁, hyps, nb, vc⟩ T true with _ | u₁ <;>
        rcases h2 : stepThm tables ⟨store, stack, h₂, hyps, nb, vc⟩ T true with _ | u₂ <;>
          simp [h1, h2] at h ⊢
        obtain ⟨hs, hk, hh, hnb, hvc, _, hu1, hu2⟩ := h
        exact pruneRel_push_kept hrel hs hk hh hnb hvc hu1 hu2
      · simp [hm]
    · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, step]
      have hzero : counts.getD slotMap.size 0 = 0 := by
        simpa [bne_iff_ne] using hkeep
      by_cases hm : mode = .assertion
      · simp only [hm, ↓reduceIte]
        have h := stepThm_heap_indep tables store stack h₁ h₂ hyps nb vc T true false
        rcases h1 : stepThm tables ⟨store, stack, h₁, hyps, nb, vc⟩ T true with _ | u₁ <;>
        rcases h2 : stepThm tables ⟨store, stack, h₂, hyps, nb, vc⟩ T false with _ | u₂ <;>
          simp [h1, h2] at h ⊢
        obtain ⟨hs, hk, hh, hnb, hvc, ⟨_, hu1⟩, hu2⟩ := h
        exact pruneRel_push_dropped hrel hzero hs hk hh hnb hvc hu1 hu2
      · simp [hm]
  | ref idx =>
    simp only [pruneStep]
    by_cases hlt : idx < slotMap.size
    · simp only [hlt, ↓reduceDIte, step]
      have hpos := href idx rfl hlt
      obtain ⟨_, hget⟩ := hrel.heapMap idx hlt hpos
      dsimp only at hget
      rw [hget]
      cases h₁[idx]? with
      | none => trivial
      | some elem =>
        cases elem with
        | conv l r =>
          cases stack with
          | nil => trivial
          | cons top rest =>
            cases top with
            | goal l' r' =>
              by_cases hlr : l' = l ∧ r' = r
              · simp only [hlr]
                exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
              · simp [hlr]
            | _ => trivial
        | expr e => exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
        | proof e => exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
        | goal l r => exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
    · simp only [hlt, ↓reduceDIte, step]
      have hnone1 : h₁[idx]? = none := List.getElem?_eq_none (by have := hrel.oldLen; dsimp at this; omega)
      have hnone2 : h₂[newSlot]? = none := List.getElem?_eq_none (by have := hrel.newLen; dsimp at this; omega)
      simp [hnone1, hnone2]
  | dummy s =>
    simp only [pruneStep, step]
    cases tables.sorts[s]? with
    | none => trivial
    | some info =>
      by_cases hsf : info.strict = false ∧ info.free = false
      · simp only [hsf]
        exact pruneRel_push_kept hrel rfl rfl rfl rfl rfl rfl rfl
      · simp [hsf]
  | hyp =>
    simp only [pruneStep, step]
    by_cases hm : mode = .assertion
    · simp only [hm, ↓reduceIte]
      dsimp only [bind, Option.bind]
      have hp := popExpr_heap_indep store stack h₁ h₂ hyps nb vc
      rcases h1 : (⟨store, stack, h₁, hyps, nb, vc⟩ : State).popExpr with _ | ⟨e₁, m₁⟩ <;>
      rcases h2 : (⟨store, stack, h₂, hyps, nb, vc⟩ : State).popExpr with _ | ⟨e₂, m₂⟩ <;>
        simp [h1, h2] at hp ⊢
      obtain ⟨rfl, hm1h, rfl⟩ := hp
      have htype : m₁.typeOf = ({ m₁ with heap := h₂ } : State).typeOf := rfl
      rw [← htype]
      cases m₁.typeOf e₁ with
      | none => simp
      | some ty =>
        dsimp only
        cases tables.sorts[ty.sort]? with
        | none => simp
        | some info =>
          dsimp only
          by_cases hpr : info.provable = true
          · simp only [hpr, ↓reduceIte]
            exact pruneRel_push_kept hrel rfl rfl rfl rfl rfl (by simp [hm1h]) rfl
          · simp [hpr]
    · simp [hm]
  | conv =>
    simp only [pruneStep, step]
    cases stack with
    | nil => trivial
    | cons a rest =>
      cases a with
      | proof r =>
        cases rest with
        | nil => trivial
        | cons b rest' =>
          cases b with
          | expr l => exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
          | _ => trivial
      | _ => trivial
  | refl =>
    simp only [pruneStep, step]
    cases stack with
    | nil => trivial
    | cons a rest =>
      cases a with
      | goal l r =>
        by_cases hlr : l = r
        · simp only [hlr, ↓reduceIte]
          exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
        · simp [hlr]
      | _ => trivial
  | symm =>
    simp only [pruneStep, step]
    cases stack with
    | nil => trivial
    | cons a rest =>
      cases a with
      | goal l r => exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
      | _ => trivial
  | cong =>
    simp only [pruneStep, step]
    cases stack with
    | nil => trivial
    | cons a rest =>
      cases a with
      | goal l r =>
        dsimp only [bind, Option.bind]
        cases store[l]? with
        | none => trivial
        | some la =>
          dsimp only
          cases store[r]? with
          | none => trivial
          | some ra =>
            dsimp only
            cases la.node <;> cases ra.node <;> try trivial
            rename_i t₁ _ t₂ _
            by_cases htt : t₁ = t₂
            · simp only [htt, ↓reduceIte]
              exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
            · simp [htt]
      | _ => trivial
  | unfold =>
    simp only [pruneStep, step]
    cases stack with
    | nil => trivial
    | cons a rest =>
      cases a with
      | expr e =>
        cases rest with
        | nil => trivial
        | cons b rest' =>
          cases b with
          | goal l r =>
            dsimp only [bind, Option.bind]
            cases store[l]? with
            | none => trivial
            | some la =>
              dsimp only
              cases la.node with
              | var _ => trivial
              | app t args =>
                dsimp only
                cases tables.terms[t]? with
                | none => trivial
                | some entry =>
                  dsimp only
                  cases entry.value with
                  | none => trivial
                  | some val =>
                    dsimp only
                    cases unifyRun store .definition ⟨[e], args.map (·, false), rest', hyps⟩ val with
                    | none => trivial
                    | some u => exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
          | _ => trivial
      | _ => trivial
  | convCut =>
    simp only [pruneStep, step]
    cases stack with
    | nil => trivial
    | cons a rest =>
      cases a with
      | goal l r => exact pruneRel_same_heap hrel rfl rfl rfl rfl rfl rfl rfl
      | _ => trivial
  | convSave =>
    simp only [pruneStep, step]
    cases stack with
    | nil => trivial
    | cons a rest =>
      cases a with
      | conv l r => exact pruneRel_push_kept hrel rfl rfl rfl rfl rfl rfl rfl
      | _ => trivial
  | save =>
    simp only [pruneStep, step]
    cases stack with
    | nil => trivial
    | cons a rest =>
      cases a with
      | goal l r => trivial
      | expr e => exact pruneRel_push_kept hrel rfl rfl rfl rfl rfl rfl rfl
      | proof e => exact pruneRel_push_kept hrel rfl rfl rfl rfl rfl rfl rfl
      | conv l r => exact pruneRel_push_kept hrel rfl rfl rfl rfl rfl rfl rfl

private theorem pruneStep_size (counts slotMap : Array Nat) (newSlot : Nat) (cmd : ProofCmd) :
    (pruneStep counts slotMap newSlot cmd).2.1.size ≤ slotMap.size + 1 := by
  cases cmd <;> simp [pruneStep] <;> split <;> simp

private theorem pruneLoop_run (tables : Tables) (mode : Mode) (counts : Array Nat) (cap : Nat)
    (cmds : List ProofCmd) :
    ∀ (slotMap : Array Nat) (newSlot : Nat) (s₁ s₂ : State),
      slotMap.size + cmds.length ≤ cap →
      (∀ idx, idx < cap → .ref idx ∈ cmds → 0 < counts.getD idx 0) →
      PruneRel counts slotMap newSlot s₁ s₂ →
      match run tables mode s₁ cmds,
            run tables mode s₂ (pruneLoop counts slotMap newSlot #[] cmds).1.toList with
      | none, none => True
      | some u₁, some u₂ =>
          u₂.store = u₁.store ∧ u₂.stack = u₁.stack ∧ u₂.hyps = u₁.hyps ∧
          u₂.nextBound = u₁.nextBound ∧ u₂.varCount = u₁.varCount
      | _, _ => False := by
  induction cmds with
  | nil =>
    intro slotMap newSlot s₁ s₂ _ _ hrel
    simp [pruneLoop, run]
    exact ⟨hrel.store, hrel.stack, hrel.hyps, hrel.nextBound, hrel.varCount⟩
  | cons cmd rest ih =>
    intro slotMap newSlot s₁ s₂ hcap hrc hrel
    have hcons := pruneLoop_cons counts slotMap newSlot cmd rest
    have hsim := pruneStep_sim tables mode counts slotMap newSlot s₁ s₂ cmd hrel
      (fun idx hEq hlt => hrc idx (by simp at hcap; omega) (by rw [← hEq]; exact List.mem_cons_self))
    have hsz := pruneStep_size counts slotMap newSlot cmd
    rcases hps : pruneStep counts slotMap newSlot cmd with ⟨cmd', slotMap', newSlot'⟩
    simp only [hps] at hcons hsim hsz
    rw [hcons.1, run, run]
    rcases h1 : step tables mode s₁ cmd with _ | m₁ <;>
    rcases h2 : step tables mode s₂ cmd' with _ | m₂ <;>
      simp [h1, h2] at hsim ⊢
    exact ih slotMap' newSlot' m₁ m₂
      (by simp at hcap; omega)
      (fun idx hi hm => hrc idx hi (List.mem_cons_of_mem _ hm))
      hsim

private theorem loadArgs_heap_length (sorts : List SortInfo) (args : List ExprType)
    (loaded : State) (h : loadArgs sorts args = some loaded) :
    loaded.heap.length = args.length := by
  unfold loadArgs at h
  suffices ∀ (xs : List (ExprType × Nat)) (init res : State),
      xs.foldlM (fun state (type, position) => do
        let info ← sorts[type.sort]?
        if type.bound then
          if info.strict = false ∧ type.deps = {state.nextBound} then
            let (state, e) := state.alloc ⟨.var position, type⟩
            some { state with
              heap := state.heap ++ [.expr e], nextBound := state.nextBound + 1
              varCount := state.varCount + 1 }
          else none
        else if type.deps ⊆ Finset.range state.nextBound then
            let (state, e) := state.alloc ⟨.var position, type⟩
            some { state with heap := state.heap ++ [.expr e], varCount := state.varCount + 1 }
          else none) init = some res →
      res.heap.length = init.heap.length + xs.length by
    have := this args.zipIdx ⟨[], [], [], [], 0, 0⟩ loaded h
    simpa using this
  intro xs
  induction xs with
  | nil =>
    intro init res hfold
    simp at hfold; subst hfold; simp
  | cons p rest ih =>
    intro init res hfold
    rw [List.foldlM_cons] at hfold
    obtain ⟨mid, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hfold
    have hmid : mid.heap.length = init.heap.length + 1 := by
      rcases p with ⟨type, position⟩
      cases hs : sorts[type.sort]? with
      | none => simp [hs] at hstep
      | some info =>
        simp only [hs, bind, Option.bind] at hstep
        by_cases hb : type.bound
        · simp only [hb, ↓reduceIte] at hstep
          split at hstep
          · cases hstep; simp [State.alloc]
          · cases hstep
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep
          split at hstep
          · cases hstep; simp [State.alloc]
          · cases hstep
    have := ih mid res hrest
    simp [hmid] at this ⊢; omega

/-- **Exact machine equivalence of `pruneHeap`**: reference-counted heap pruning leaves
`Machine.checkAssertion` strictly identical for every MMB table, theorem entry, command
stream, and axiom flag. -/
theorem pruneHeap_checkAssertion (tables : Tables) (entry : ThmEntry)
    (cmds : List ProofCmd) (isAxiom : Bool) :
    checkAssertion tables entry (pruneHeap entry.args.length cmds).1 isAxiom =
      checkAssertion tables entry cmds isAxiom := by
  unfold checkAssertion pruneHeap
  dsimp only
  cases hload : loadArgs tables.sorts entry.args with
  | none => rfl
  | some loaded =>
    simp only [Option.bind_some]
    have hlen := loadArgs_heap_length tables.sorts entry.args loaded hload
    let counts := countRefs (entry.args.length + cmds.length) cmds
    have hrel0 : PruneRel counts (Array.range entry.args.length) entry.args.length loaded loaded := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [hlen], hlen, ?_⟩
      intro i hi _
      simp only [Array.size_range] at hi
      simp [hi]
    have hrun := pruneLoop_run tables .assertion counts (entry.args.length + cmds.length) cmds
      (Array.range entry.args.length) entry.args.length loaded loaded
      (by simp)
      (fun idx hi hm => countRefs_pos (entry.args.length + cmds.length) cmds idx hi hm)
      hrel0
    rcases hr1 : run tables .assertion loaded cmds with _ | u₁ <;>
    rcases hr2 : run tables .assertion loaded
        (pruneLoop counts (Array.range entry.args.length) entry.args.length #[] cmds).1.toList with _ | u₂ <;>
      simp [hr1, hr2] at hrun ⊢
    obtain ⟨hs, hk, hh, _, _⟩ := hrun
    unfold finishAssertion State.typeOf
    rw [hs, hk, hh]

private theorem pruneLoop_heap (counts : Array Nat) (cap : Nat) (cmds : List ProofCmd) :
    ∀ (slotMap : Array Nat) (newSlot finalOld : Nat),
      slotMap.size + cmds.length ≤ cap →
      newSlot ≤ slotMap.size →
      (∀ idx, idx < cap → .ref idx ∈ cmds → 0 < counts.getD idx 0) →
      (∀ i (hi : i < slotMap.size), 0 < counts.getD i 0 → slotMap[i] < newSlot) →
      cmds.foldlM heapStep slotMap.size = some finalOld →
      (pruneLoop counts slotMap newSlot #[] cmds).1.toList.foldlM heapStep newSlot =
        some (pruneLoop counts slotMap newSlot #[] cmds).2 ∧
      (pruneLoop counts slotMap newSlot #[] cmds).2 ≤ finalOld := by
  induction cmds with
  | nil =>
    intro slotMap newSlot finalOld _ hle _ _ hfold
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
    subst hfold
    simpa [pruneLoop] using hle
  | cons cmd rest ih =>
    intro slotMap newSlot finalOld hcap hle hrc hmap hfold
    have hcons := pruneLoop_cons counts slotMap newSlot cmd rest
    rcases hps : pruneStep counts slotMap newSlot cmd with ⟨cmd', slotMap', newSlot'⟩
    simp only [hps] at hcons
    rw [hcons.1, hcons.2, List.foldlM_cons]
    rw [List.foldlM_cons] at hfold
    obtain ⟨midOld, hstepOld, hrestOld⟩ := Option.bind_eq_some_iff.mp hfold
    have htailRC : ∀ idx, idx < cap → .ref idx ∈ rest → 0 < counts.getD idx 0 :=
      fun idx hi hm => hrc idx hi (List.mem_cons_of_mem _ hm)
    cases cmd with
    | ref idx =>
      simp only [heapStep] at hstepOld
      split at hstepOld
      · rename_i hlt
        cases hstepOld
        simp only [pruneStep, hlt, ↓reduceDIte, Prod.mk.injEq] at hps
        obtain ⟨rfl, rfl, rfl⟩ := hps
        have hpos := hrc idx (by simp at hcap; omega) List.mem_cons_self
        have hltNew := hmap idx hlt hpos
        simp only [heapStep, hltNew, ↓reduceIte, bind, Option.bind]
        exact ih slotMap newSlot finalOld (by simp at hcap; omega) hle htailRC hmap hrestOld
      · cases hstepOld
    | termSave t =>
      simp only [heapStep, ProofCmd.heapGrowth, Option.some.injEq] at hstepOld
      subst hstepOld
      simp only [pruneStep] at hps
      by_cases hkeep : counts.getD slotMap.size 0 != 0
      · simp only [hkeep, ↓reduceIte, Prod.mk.injEq] at hps
        obtain ⟨rfl, rfl, rfl⟩ := hps
        simp only [heapStep, ProofCmd.heapGrowth, bind, Option.bind]
        refine ih (slotMap.push newSlot) (newSlot + 1) finalOld
          (by simp at hcap ⊢; omega) (by simp; omega) htailRC ?_ (by simpa using hrestOld)
        intro i hi hpos
        simp only [Array.size_push] at hi
        by_cases hlt : i < slotMap.size
        · rw [Array.getElem_push_lt hlt]; exact Nat.lt_succ_of_lt (hmap i hlt hpos)
        · have hiEq : i = slotMap.size := by omega
          subst hiEq; rw [Array.getElem_push_eq]; exact Nat.lt_succ_self _
      · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hps
        obtain ⟨rfl, rfl, rfl⟩ := hps
        have hzero : counts.getD slotMap.size 0 = 0 := by simpa [bne_iff_ne] using hkeep
        simp only [heapStep, ProofCmd.heapGrowth, Nat.add_zero, bind, Option.bind]
        refine ih (slotMap.push 0) newSlot finalOld
          (by simp at hcap ⊢; omega) (by simp; omega) htailRC ?_ (by simpa using hrestOld)
        intro i hi hpos
        simp only [Array.size_push] at hi
        by_cases hlt : i < slotMap.size
        · rw [Array.getElem_push_lt hlt]; exact hmap i hlt hpos
        · have hiEq : i = slotMap.size := by omega
          subst hiEq; omega
    | thmSave T =>
      simp only [heapStep, ProofCmd.heapGrowth, Option.some.injEq] at hstepOld
      subst hstepOld
      simp only [pruneStep] at hps
      by_cases hkeep : counts.getD slotMap.size 0 != 0
      · simp only [hkeep, ↓reduceIte, Prod.mk.injEq] at hps
        obtain ⟨rfl, rfl, rfl⟩ := hps
        simp only [heapStep, ProofCmd.heapGrowth, bind, Option.bind]
        refine ih (slotMap.push newSlot) (newSlot + 1) finalOld
          (by simp at hcap ⊢; omega) (by simp; omega) htailRC ?_ (by simpa using hrestOld)
        intro i hi hpos
        simp only [Array.size_push] at hi
        by_cases hlt : i < slotMap.size
        · rw [Array.getElem_push_lt hlt]; exact Nat.lt_succ_of_lt (hmap i hlt hpos)
        · have hiEq : i = slotMap.size := by omega
          subst hiEq; rw [Array.getElem_push_eq]; exact Nat.lt_succ_self _
      · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hps
        obtain ⟨rfl, rfl, rfl⟩ := hps
        have hzero : counts.getD slotMap.size 0 = 0 := by simpa [bne_iff_ne] using hkeep
        simp only [heapStep, ProofCmd.heapGrowth, Nat.add_zero, bind, Option.bind]
        refine ih (slotMap.push 0) newSlot finalOld
          (by simp at hcap ⊢; omega) (by simp; omega) htailRC ?_ (by simpa using hrestOld)
        intro i hi hpos
        simp only [Array.size_push] at hi
        by_cases hlt : i < slotMap.size
        · rw [Array.getElem_push_lt hlt]; exact hmap i hlt hpos
        · have hiEq : i = slotMap.size := by omega
          subst hiEq; omega
    | dummy _ | hyp | convSave | save =>
      simp only [heapStep, ProofCmd.heapGrowth, Option.some.injEq] at hstepOld
      subst hstepOld
      simp only [pruneStep, Prod.mk.injEq] at hps
      obtain ⟨rfl, rfl, rfl⟩ := hps
      simp only [heapStep, ProofCmd.heapGrowth, bind, Option.bind]
      refine ih (slotMap.push newSlot) (newSlot + 1) finalOld
        (by simp at hcap ⊢; omega) (by simp; omega) htailRC ?_ (by simpa using hrestOld)
      intro i hi hpos
      simp only [Array.size_push] at hi
      by_cases hlt : i < slotMap.size
      · rw [Array.getElem_push_lt hlt]; exact Nat.lt_succ_of_lt (hmap i hlt hpos)
      · have hiEq : i = slotMap.size := by omega
        subst hiEq; rw [Array.getElem_push_eq]; exact Nat.lt_succ_self _
    | term _ | thm _ | conv | refl | symm | cong | unfold | convCut =>
      simp only [heapStep, ProofCmd.heapGrowth, Nat.add_zero, Option.some.injEq] at hstepOld
      subst hstepOld
      simp only [pruneStep, Prod.mk.injEq] at hps
      obtain ⟨rfl, rfl, rfl⟩ := hps
      simp only [heapStep, ProofCmd.heapGrowth, Nat.add_zero, bind, Option.bind]
      exact ih slotMap newSlot finalOld (by simp at hcap; omega) hle htailRC hmap hrestOld

/-- All heap references in a pruned stream remain strictly backwards, with final heap size
no larger than the unpruned stream. -/
theorem pruneHeap_heap (numArgs : Nat) (cmds : List ProofCmd) {h : Nat}
    (ok : cmds.foldlM heapStep numArgs = some h) :
    (pruneHeap numArgs cmds).1.foldlM heapStep numArgs = some (pruneHeap numArgs cmds).2 ∧
    (pruneHeap numArgs cmds).2 ≤ h := by
  unfold pruneHeap
  dsimp only
  refine pruneLoop_heap (countRefs (numArgs + cmds.length) cmds) (numArgs + cmds.length) cmds
    (Array.range numArgs) numArgs h (by simp) (by simp)
    (fun idx hi hm => countRefs_pos (numArgs + cmds.length) cmds idx hi hm)
    (fun i hi _ => by simp only [Array.size_range] at hi; simpa using hi)
    (by simpa using ok)

/-- DAG-native MMB proof encoder with verified reference-counted heap pruning.
Turns unreferenced `.termSave`/`.thmSave` commands into `.term`/`.thm` and compacts `.ref`
indices while preserving `checkAssertion` semantics and public statements identically. -/
def encodeDAGPruned (rules : TheoremSignature) (statement : TheoremDecl)
    (dummies : Array Nat) (dag : WitnessDAG) (root : Nat) : Except String Encoded := do
  let r ← encodeDAG rules statement dummies dag root
  let (pruned, heapSz) := pruneHeap r.entry.args.length r.proof
  return { r with proof := pruned, heapSize := heapSz }

/-- Successful pruned DAG compilation preserves the entire public theorem statement. -/
theorem encodeDAGPruned_read {sig : TermSignature} {terms : List TermEntry} {d : TheoremDecl}
    {rules : TheoremSignature} {dummies : Array Nat} {dag : WitnessDAG} {root : Nat}
    {r : Encoded}
    (htop : dag.TopSorted) (hroot : root < dag.nodes.size)
    (arities : ∀ i td, sig i = some td → Statements.arityOf terms i = some td.arguments.length)
    (ht : ∃ s, Preterm.HasType sig d.arguments d.conclusion [] s)
    (hyps : ∀ h ∈ d.hypotheses, ∃ s, Preterm.HasType sig d.arguments h [] s)
    (ok : encodeDAGPruned rules d dummies dag root = .ok r) :
    Statements.theoremDecl terms r.entry = some d := by
  unfold encodeDAGPruned at ok
  cases hraw : encodeDAG rules d dummies dag root with
  | error e => simp [hraw, bind, Except.bind] at ok
  | ok r0 =>
    simp [hraw, bind, Except.bind, pure, Except.pure] at ok
    subst r
    dsimp only
    exact encodeDAG_read htop hroot arities ht hyps hraw

/-- All heap references emitted by `encodeDAGPruned` point strictly backwards, with exact
final pruned heap size. -/
theorem encodeDAGPruned_heap {rules : TheoremSignature} {d : TheoremDecl}
    {ds : Array Nat} {dag : WitnessDAG} {root : Nat} {r : Encoded}
    (htop : dag.TopSorted) (hroot : root < dag.nodes.size)
    (ok : encodeDAGPruned rules d ds dag root = .ok r) :
    r.proof.foldlM heapStep r.entry.args.length = some r.heapSize := by
  unfold encodeDAGPruned at ok
  cases hraw : encodeDAG rules d ds dag root with
  | error e => simp [hraw, bind, Except.bind] at ok
  | ok r0 =>
    simp [hraw, bind, Except.bind, pure, Except.pure] at ok
    subst r
    exact (pruneHeap_heap r0.entry.args.length r0.proof (encodeDAG_heap htop hroot hraw)).1

/-- At every reachable `.ref idx` in a pruned DAG-emitted MMB program, the machine heap has
already allocated `idx`. -/
theorem encodeDAGPruned_reference_allocated {rules : TheoremSignature} {d : TheoremDecl}
    {ds : Array Nat} {dag : WitnessDAG} {root : Nat} {r : Encoded}
    (htop : dag.TopSorted) (hroot : root < dag.nodes.size)
    (ok : encodeDAGPruned rules d ds dag root = .ok r)
    {before after : List ProofCmd} {idx : Nat}
    (atRef : r.proof = before ++ .ref idx :: after)
    {t : Tables} {m : Mode} {a b : State}
    (size : a.heap.length = r.entry.args.length)
    (executed : run t m a before = some b) :
    ∃ cell, b.heap[idx]? = some cell := by
  have hheap := encodeDAGPruned_heap htop hroot ok
  rw [atRef, List.foldlM_append] at hheap
  obtain ⟨mid, hbefore, hafter⟩ := Option.bind_eq_some_iff.mp hheap
  have hblen := heapStep_run (size ▸ hbefore) executed
  rw [List.foldlM_cons] at hafter
  obtain ⟨_, href, _⟩ := Option.bind_eq_some_iff.mp hafter
  simp only [heapStep] at href
  split at href
  · rename_i hlt
    exact ⟨b.heap[idx]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  · cases href

/-- **End-to-end equivalence between pruned DAG encoding and tree encoding**: `encodeDAGPruned`
succeeds with the exact same `entry`, `applications`, and `boundCount` as `ProofEncoding.encode`
on `dag.unfold root`, with `rPruned.heapSize ≤ rTree.heapSize` and identical `checkAssertion`
result on every table and axiom flag. -/
theorem encodeDAGPruned_checkAssertion_eq_encode
    {rules : TheoremSignature} {d : TheoremDecl}
    {ds : Array Nat} {dag : WitnessDAG} {root : Nat}
    {rPruned rTree : Encoded}
    (htop : dag.TopSorted) (hroot : root < dag.nodes.size)
    (okP : encodeDAGPruned rules d ds dag root = .ok rPruned)
    (okT : encode rules d ds (dag.unfold root) = .ok rTree)
    (tables : Tables) (isAxiom : Bool) :
    rPruned.entry = rTree.entry ∧
    rPruned.heapSize ≤ rTree.heapSize ∧
    checkAssertion tables rPruned.entry rPruned.proof isAxiom =
      checkAssertion tables rTree.entry rTree.proof isAxiom := by
  unfold encodeDAGPruned at okP
  cases hraw : encodeDAG rules d ds dag root with
  | error e => simp [hraw, bind, Except.bind] at okP
  | ok r0 =>
    simp [hraw, bind, Except.bind, pure, Except.pure] at okP
    subst rPruned
    have heq := encodeDAG_eq_encode rules d ds dag root htop hroot
    rw [hraw, okT] at heq
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨hEntry, hProof, _, hHeap, _⟩ := heq
    refine ⟨hEntry, ?_, ?_⟩
    · dsimp only
      have hle := (pruneHeap_heap r0.entry.args.length r0.proof (encodeDAG_heap htop hroot hraw)).2
      omega
    · dsimp only
      rw [pruneHeap_checkAssertion, hEntry, hProof]

end Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding
