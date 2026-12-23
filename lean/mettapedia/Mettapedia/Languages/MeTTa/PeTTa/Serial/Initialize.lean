module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Clear

/-!
# Initialization by literal writes

A list of initial values determines a transformation of the store.
The checker recognizes the corresponding sequence of PeTTa effects,
allowing arbitrary patterns for their acknowledgements. A successful
sequence performs every write in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open Mettapedia.Languages.ProcessCalculi.MORK
  (isGroundAtom applySubst_nil applySubst_ground_ext)

inductive Write where
  | cell (name : String) (value : Atom)
  | row (slot : NamedSpaces.Name) (value : Atom)

def Write.value : Write → Atom
  | .cell _ v | .row _ v => v

def Write.code : Write → Atom
  | .cell name v => form "change-state!" [.symbol name, v]
  | .row key v => form "add-atom" [.symbol key.1, v]

def Write.put (s : State) : Write → State
  | .cell name v => s.putCell name v
  | .row key v => replaceRows s key (rowsAt s key ++ [v])

def Write.isCode (op : Write) (e : Atom) := isGroundAtom op.value && e == op.code

def initializes : List Write → Atom → Bool
  | [], _ => false
  | [op], e => op.isCode e
  | op :: next :: rest, e =>
    match e with
    | .expression [.symbol "let", _, first, body] =>
        op.isCode first && initializes (next :: rest) body
    | _ => false

variable {p : Program} {s t : State} {b : Subst} {a e : Atom}

theorem closed_value (b : Subst) (ground : isGroundAtom e = true) : applySubst b e = e := by
  have extendsNil : b.lookupExtends [] := by intro n v impossible; contradiction
  have empty := applySubst_nil e
  exact (applySubst_ground_ext extendsNil (empty.symm ▸ ground : isGroundAtom (applySubst [] e) = true)).trans empty

theorem Write.written {op : Write} (code : op.isCode e = true) (run : Gives p s b e t a) :
    t = Write.put s op ∧ a = Effects.boolean true := by
  simp only [isCode, Bool.and_eq_true, beq_iff_eq] at code
  obtain ⟨ground, rfl⟩ := code
  cases op with
  | cell name v =>
    have ack := Gives.put run
    rw [closed_value b (e := v) ground] at ack
    exact ack
  | row key v =>
    obtain ⟨effect, ack⟩ := Gives.insert key run
    rw [closed_value b (e := v) ground] at effect
    exact ⟨(Option.some.inj effect).symm, ack⟩

theorem initialized :
    ∀ {ops : List Write} {b s t e a},
      initializes ops e = true → Gives p s b e t a →
      t = ops.foldl Write.put s ∧ a = Effects.boolean true
  | [], _, _, _, _, _, checked, _ => by cases checked
  | [op], _, _, _, _, _, checked, run => Write.written (op := op) checked run
  | op :: next :: rest, _, _, _, _, _, checked, run => by
    rw [initializes.eq_def] at checked
    split at checked <;> rename_i shape <;> cases shape
    split at checked
    · obtain ⟨u, _, _, first, _, tail⟩ := Gives.bind run
      obtain ⟨ok, later⟩ := Bool.and_eq_true _ _ |>.mp checked
      have effect := (Write.written ok first).1
      subst u
      exact initialized (ops := next :: rest) later tail
    · contradiction

end Mettapedia.Languages.MeTTa.PeTTa.Serial
