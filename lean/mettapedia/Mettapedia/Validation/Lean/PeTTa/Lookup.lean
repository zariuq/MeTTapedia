module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Invocation

/-!
# Unique entries of the Lean export

The export table is keyed by a section and an index. A successful lookup
requires exactly one matching occurrence. The result below applies to all
contents, including inconsistent tables and repeated identical entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

def only : List Atom → List Atom
  | [v] => [v]
  | _ => []

theorem only_one {xs : List Atom} {v : Atom} : only xs = [v] ↔ xs = [v] := by
  match xs with
  | [] => simp [only]
  | [_] => simp [only]
  | _ :: _ :: _ => simp [only]

def atPattern := form "At" [.var "table", .var "id", .var "x"]
def atBody := form "kernel:only" [form "collapse"
  [form "match" [.symbol "&kernel:file", atPattern, .var "x"]]]

/-- Only the source equations are constrained here. Neither a lookup result
nor a semantic contract of another function is assumed. -/
structure LookupSource (p : Program) : Prop where
  unique : Definition p "kernel:only" [form "cons" [.var "x", .expression []]] (.var "x")
  entry : Definition p "kernel:at" [.var "table", .var "id"] atBody

variable {p : Program} {s : State}

theorem LookupSource.only (source : LookupSource p) (xs : List Atom) :
    Applies p s "kernel:only" [.expression xs] s (PeTTa.only xs) := by
  match xs with
  | [] => exact source.unique.miss rfl (by with_unfolding_all rfl)
  | [v] =>
    exact source.unique.invoke (b := [("x", v)]) (by with_unfolding_all rfl)
      (Returns.variable p s [("x", v)] "x")
  | _ :: _ :: _ => exact source.unique.miss rfl (by with_unfolding_all rfl)

def fileRows (s : State) : List Atom := (s.namedSpaces.lookup "&kernel:file").getD s.namedEmpty

def keys (table index : Atom) : Subst := [("id", index), ("table", table)]

def values (rows : List Atom) (table index : Atom) : List Atom :=
  rows.filterMap fun row =>
    (SpaceSemantics.matchValue (keys table index) atPattern row).map
      (fun env => applySubst env (.var "x"))

theorem LookupSource.entry_query (source : LookupSource p) (s : State) (table index : Atom) :
    Returns p s (keys table index) atBody s (PeTTa.only (values (fileRows s) table index)) := by
  apply source.unique.dispatch.unary (by with_unfolding_all rfl) _ (source.only _)
  exact Returns.query (rows := fileRows s) (Returns.symbol _ _ _ "&kernel:file") rfl
    (fun env => applySubst env (.var "x")) (fun _ env _ => Returns.variable p s env "x")

theorem LookupSource.lookup (source : LookupSource p) (s : State) (table index : Atom) :
    Applies p s "kernel:at" [table, index] s (PeTTa.only (values (fileRows s) table index)) :=
  source.entry.invoke (by with_unfolding_all rfl) (source.entry_query s table index)

structure Entry where
  table : Atom
  index : Atom
  value : Atom

def Entry.row (e : Entry) := form "At" [e.table, e.index, e.value]

def hits (entries : List Entry) (table index : Atom) :=
  entries.filterMap fun e =>
    if e.table = table ∧ e.index = index then some e.value else none

theorem values_of_entries (entries : List Entry) (table index : Atom) :
    values (entries.map Entry.row) table index = hits entries table index := by
  induction entries with
  | nil => rfl
  | cons e entries ih =>
    simp only [values, hits, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [ih]
    simp [Entry.row, atPattern, keys, form, SpaceSemantics.matchValue,
      SpaceSemantics.matchValue.matchValues, Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,
      Subst.lookup, applySubst]
    split_ifs <;> simp_all


def ask (table index : Atom) :=
  form "kernel:at" [Serial.quoteAtom table, Serial.quoteAtom index]

theorem LookupSource.ask_returns (source : LookupSource p)
    {entries : List Entry} (stored : fileRows s = entries.map Entry.row) (table index : Atom) :
    Returns p s [] (ask table index) s (PeTTa.only (hits entries table index)) := by
  have act := source.lookup s table index
  rw [stored, values_of_entries] at act
  exact source.entry.dispatch.binary (by with_unfolding_all rfl)
    (Returns.quoteAtom p s table) (Returns.quoteAtom p s index) act

theorem LookupSource.ask_iff (source : LookupSource p)
    {entries : List Entry} (stored : fileRows s = entries.map Entry.row)
    (table index v : Atom) (after : State) :
    (DeclarativeSpec.Runs p (Eval.start s (ask table index)) (.complete after [v] [] []) ↔
      after = s ∧ hits entries table index = [v]) ∧
    ((∃ n, EagerDFS.run p n (EagerDFS.start s (ask table index)) =
      .complete (EagerDFS.closed (Serial.world after) [v])) ↔
      after = s ∧ hits entries table index = [v]) := by
  have h := (source.ask_returns stored table index).completed after [v]
  have result : [v] = PeTTa.only (hits entries table index) ↔ hits entries table index = [v] :=
    eq_comm.trans only_one
  rw [result] at h
  exact h

theorem LookupSource.duplicate (source : LookupSource p) (e : Entry)
    (stored : fileRows s = [e.row, e.row]) :
    Returns p s [] (ask e.table e.index) s [] := by
  have h := source.ask_returns (entries := [e, e]) stored e.table e.index
  simpa [hits, PeTTa.only] using h

end Mettapedia.Validation.Lean.PeTTa
