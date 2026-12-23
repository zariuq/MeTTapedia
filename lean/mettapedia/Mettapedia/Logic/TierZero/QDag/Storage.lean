module

public import Mettapedia.Logic.TierZero.QDag.Bank

/-!
# Sorted stacks and reusable bank slots

Each sort has an independent stack and bank. Access preserves operand order
and multiplicity. A failed operation can occupy a cell just like a value.
Erasure to Unit computes the entire storage discipline without inspecting
the contents of a single cell.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag

inductive Access where
  | pop
  | borrow
  | keep (slot : Nat)
  | take (slot : Nat)
  deriving DecidableEq, Repr

inductive Place where
  | push
  | save
  | discard
  deriving DecidableEq, Repr

abbrev Port (S : Type) := S × Access
abbrev Target (S : Type) := S × Place

structure Store (S α : Type) where
  stack : S → List α
  bank : S → Bank α

variable {S α β : Type}

namespace Store

def empty : Store S α := ⟨fun _ => [], fun _ => []⟩

def map (f : α → β) (m : Store S α) : Store S β :=
  ⟨fun s => (m.stack s).map f, fun s => Bank.map f (m.bank s)⟩

abbrev shape (m : Store S α) : Store S Unit := m.map fun _ => ()

def width (m : Store S α) (s : S) : Nat := (m.bank s).length

def depth (m : Store S α) (s : S) : Nat := (m.stack s).length

def clear (m : Store S α) : Prop :=
  ∀ s, m.depth s = 0 ∧ Bank.live (m.bank s) = 0

@[simp] theorem width_map (f : α → β) (m : Store S α) (s : S) :
    (m.map f).width s = m.width s := by simp [width, map, Bank.map]

@[simp] theorem depth_map (f : α → β) (m : Store S α) (s : S) :
    (m.map f).depth s = m.depth s := by simp [depth, map]

@[simp] theorem live_map (f : α → β) (m : Store S α) (s : S) :
    Bank.live ((m.map f).bank s) = Bank.live (m.bank s) := by
  simp only [map, Bank.live, Bank.map, List.countP_map]
  have h : (Option.isSome ∘ Option.map f) = @Option.isSome α := by
    funext x
    cases x <;> rfl
  rw [h]

@[simp] theorem clear_map (f : α → β) (m : Store S α) :
    (m.map f).clear ↔ m.clear := by simp [clear]

variable [DecidableEq S]

def setStack (m : Store S α) (s : S) (xs : List α) : Store S α :=
  { m with stack := fun t => if t = s then xs else m.stack t }

def setBank (m : Store S α) (s : S) (xs : Bank α) : Store S α :=
  { m with bank := fun t => if t = s then xs else m.bank t }

def write (m : Store S α) (target : Target S) (a : α) : Store S α :=
  match target.2 with
  | .push => m.setStack target.1 (a :: m.stack target.1)
  | .save => m.setBank target.1 (Bank.save a (m.bank target.1))
  | .discard => m

def read (m : Store S α) (p : Port S) : Option (α × Store S α) :=
  match p.2 with
  | .pop => match m.stack p.1 with
    | [] => none
    | a :: xs => some (a, m.setStack p.1 xs)
  | .borrow => (m.stack p.1).head?.map fun a => (a, m)
  | .keep i => (Bank.lookup (m.bank p.1) i).map fun a => (a, m)
  | .take i => (Bank.lookup (m.bank p.1) i).map fun a =>
      (a, m.setBank p.1 (Bank.release (m.bank p.1) i))

def fetch (m : Store S α) : List (Port S) → Option (List α × Store S α)
  | [] => some ([], m)
  | p :: ps => do
    let (a, n) ← m.read p
    let (xs, u) ← n.fetch ps
    return (a :: xs, u)

@[simp] theorem pop_push (m : Store S α) (s : S) (a : α) :
    (m.write (s, .push) a).read (s, .pop) = some (a, m) := by
  have up : (fun t => if t = s then m.stack s else
      if t = s then a :: m.stack s else m.stack t) = m.stack := by
    funext t
    by_cases h : t = s <;> simp [h]
  simp [write, read, setStack, up]

@[simp] theorem borrow_push (m : Store S α) (s : S) (a : α) :
    (m.write (s, .push) a).read (s, .borrow) = some (a, m.write (s, .push) a) := by
  simp [write, read, setStack]

theorem take_invalidates (m : Store S α) (s : S) (i : Nat)
    {a : α} {n} (ok : m.read (s,.take i) = some (a,n)) :
    n.read (s,.keep i) = none ∧ n.read (s,.take i) = none := by
  simp [read] at ok
  obtain ⟨_, _, _, eq⟩ := ok
  subst n
  simp [read, setBank, Bank.released]

theorem map_stack (f : α → β) (m : Store S α) (s : S) (xs : List α) :
    (m.setStack s xs).map f = (m.map f).setStack s (xs.map f) := by
  simp only [setStack, map]
  congr 1
  funext t
  split <;> rfl

theorem map_bank (f : α → β) (m : Store S α) (s : S) (xs : Bank α) :
    (m.setBank s xs).map f = (m.map f).setBank s (Bank.map f xs) := by
  simp only [setBank, map]
  congr 1
  funext t
  split <;> rfl

theorem write_map (f : α → β) (m : Store S α) (t : Target S) (a : α) :
    (m.map f).write t (f a) = (m.write t a).map f := by
  rcases t with ⟨s, p⟩
  cases p <;> simp only [write, map_stack, map_bank, Bank.map_save, List.map_cons] <;> rfl

theorem read_map (f : α → β) (m : Store S α) (p : Port S) :
    (m.map f).read p = (m.read p).map (fun (a, n) => (f a, n.map f)) := by
  rcases p with ⟨s, r⟩
  cases r with
  | pop =>
    simp only [read, show (m.map f).stack s = (m.stack s).map f from rfl]
    cases m.stack s <;> simp [map_stack]
  | borrow =>
    simp only [read, show (m.map f).stack s = (m.stack s).map f from rfl]
    cases m.stack s <;> rfl
  | keep i | take i =>
    simp only [read, show (m.map f).bank s = Bank.map f (m.bank s) from rfl,
      Bank.lookup_map]
    cases Bank.lookup (m.bank s) i <;> simp [map_bank, Bank.map_release]

theorem fetch_map (f : α → β) (m : Store S α) (ps : List (Port S)) :
    (m.map f).fetch ps = (m.fetch ps).map (fun (xs, n) => (xs.map f, n.map f)) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    simp only [fetch, read_map]
    cases m.read p with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a,n⟩
      simp [ih]
      cases n.fetch ps <;> rfl

end Store
end Mettapedia.Logic.TierZero.QDag
