module

public import Mettapedia.Logic.TierZero.QDag.Forest

/-!
# Postorder compilation of one pure component

A leaf names a shared input. All other edges are local: the compiler
evaluates siblings right to left so that the operands are fetched left to
right, even for two operands of one sort. The operator always receives
the original argument order. The semantics distinguishes failure from
success but does not choose an observable first failure among siblings.
This scheduling freedom belongs only to a pure region.

The frame law quantifies over *arbitrary* stacks. Consuming the result
restores every entry of every stack and bank. A shared root may be saved
after that step. Bank inputs remain available throughout the component.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag

variable {S Op α : Type}

/-- An internal wire is read from the stack. A cut wire has an address. -/
inductive Wire (S : Type) where
  | localValue (s : S)
  | shared (s : S) (index : Nat)

def Wire.port : Wire S → Port S
  | .localValue s => (s, .pop)
  | .shared s i => (s, .keep i)

structure Instruction (S Op : Type) where
  output : S
  op : Op
  args : List (Wire S)

inductive Tree (S Op : Type) where
  | ref (s : S) (slot : Nat)
  | node (s : S) (op : Op) (children : List (Tree S Op))

namespace Tree

def wire : Tree S Op → Wire S
  | .ref s i => .shared s i
  | .node s _ _ => .localValue s

mutual
  def code : Tree S Op → List (Instruction S Op)
    | .ref .. => []
    | .node s f ts => forest ts ++ [⟨s, f, ts.map wire⟩]

  def forest : List (Tree S Op) → List (Instruction S Op)
    | [] => []
    | t :: ts => forest ts ++ code t
end

variable (applyOp : Op → List α → Option α)

mutual
  def meaning (env : S → Bank α) : Tree S Op → Option α
    | .ref s i => Bank.lookup (env s) i
    | .node _ f ts => (arguments env ts).bind (applyOp f)

  def arguments (env : S → Bank α) : List (Tree S Op) → Option (List α)
    | [] => some []
    | t :: ts => do
      let x ← meaning env t
      let xs ← arguments env ts
      return x :: xs
end

variable [DecidableEq S]

def fire (m : Store S α) (i : Instruction S Op) : Option (Store S α) := do
  let (xs, n) ← m.fetch (i.args.map Wire.port)
  let a ← applyOp i.op xs
  return n.write (i.output, .push) a

def exec (m : Store S α) : List (Instruction S Op) → Option (Store S α)
  | [] => some m
  | i :: is => (fire applyOp m i).bind fun n => exec n is

theorem exec_append (m : Store S α) (p q : List (Instruction S Op)) :
    exec applyOp m (p ++ q) = (exec applyOp m p).bind fun n => exec applyOp n q := by
  induction p generalizing m with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, exec]
    cases fire applyOp m i <;> simp [ih]

theorem fetch_bank (ws : List (Wire S)) {m n : Store S α} {xs : List α}
    (h : m.fetch (ws.map Wire.port) = some (xs,n)) : n.bank = m.bank := by
  induction ws generalizing m xs with
  | nil => simp [Store.fetch] at h; exact congrArg Store.bank h.2.symm
  | cons w ws ih =>
    simp [Store.fetch, Option.bind_eq_some_iff] at h
    obtain ⟨a,u,r,ys,f,rfl⟩ := h
    refine (ih f).trans ?_
    cases w with
    | localValue s =>
      simp only [Wire.port, Store.read] at r
      split at r
      · contradiction
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj r)
        rfl
    | shared s i =>
      simp [Wire.port, Store.read] at r
      obtain ⟨_,_,_,rfl⟩ := r
      rfl

theorem exec_bank (is : List (Instruction S Op)) {m n : Store S α}
    (h : exec applyOp m is = some n) : n.bank = m.bank := by
  induction is generalizing m with
  | nil => simp only [exec, Option.some.injEq] at h; rw [h]
  | cons i is ih =>
    simp only [exec, Option.bind_eq_some_iff] at h
    obtain ⟨u, first, rest⟩ := h
    refine (ih rest).trans ?_
    simp [fire, Option.bind_eq_some_iff] at first
    obtain ⟨xs,v,f,_,_,rfl⟩ := first
    exact fetch_bank i.args (n := v) f

def readOne (m : Store S α) (t : Tree S Op) : Option (α × Store S α) :=
  (exec applyOp m t.code).bind fun n => n.read t.wire.port

def readMany (m : Store S α) (ts : List (Tree S Op)) : Option (List α × Store S α) :=
  (exec applyOp m (forest ts)).bind fun n => n.fetch ((ts.map wire).map Wire.port)

theorem readMany_cons (m : Store S α) (t : Tree S Op) (ts : List (Tree S Op)) :
    readMany applyOp m (t :: ts) =
      ((exec applyOp m (forest ts)).bind fun n => do
        let (x,v) ← readOne applyOp n t
        let (xs,z) ← v.fetch ((ts.map wire).map Wire.port)
        return (x :: xs,z)) := by
  simp only [readMany, readOne, forest, exec_append, List.map_cons, Store.fetch]
  cases exec applyOp m (forest ts) with
  | none => rfl
  | some n =>
    cases he : exec applyOp n t.code <;> simp [he]

theorem exec_node (m : Store S α) (s : S) (f : Op) (ts : List (Tree S Op)) :
    exec applyOp m (code (.node s f ts)) =
      (do
        let (xs,n) ← readMany applyOp m ts
        let a ← applyOp f xs
        return n.write (s,.push) a) := by
  simp [code, exec_append, exec, fire, readMany, Option.bind_assoc]

mutual
  theorem frame (m : Store S α) (t : Tree S Op) :
      readOne applyOp m t = (meaning applyOp m.bank t).map fun x => (x,m) := by
    cases t with
    | ref s i => rfl
    | node s f ts =>
      unfold readOne
      rw [exec_node, frames]
      simp only [meaning, wire, Wire.port]
      cases arguments applyOp m.bank ts with
      | none => rfl
      | some xs =>
        cases h : applyOp f xs <;> simp [h]

  theorem frames (m : Store S α) (ts : List (Tree S Op)) :
      readMany applyOp m ts = (arguments applyOp m.bank ts).map fun xs => (xs,m) := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [readMany_cons, arguments]
      have rest := frames m ts
      unfold readMany at rest
      cases h : exec applyOp m (forest ts) with
      | none =>
        rw [h] at rest
        cases e : arguments applyOp m.bank ts <;>
          cases meaning applyOp m.bank t <;> simp_all
      | some n =>
        rw [h] at rest
        have bank := exec_bank applyOp _ h
        simp at rest
        cases em : meaning applyOp m.bank t <;> simp [frame n t, bank, em, rest]
        cases arguments applyOp m.bank ts <;> rfl
end

/-- One successful root pushes its value and changes nothing else. -/
theorem stack_effect (m : Store S α) (s : S) (f : Op) (ts : List (Tree S Op)) :
    exec applyOp m (code (.node s f ts)) =
      (meaning applyOp m.bank (.node s f ts)).map fun a => m.write (s,.push) a := by
  rw [exec_node, frames, meaning]
  cases arguments applyOp m.bank ts <;> simp [Option.map_eq_bind, Function.comp_def]

end Tree
end Mettapedia.Logic.TierZero.QDag
