module

public import Mettapedia.Validation.Lean.PeTTa.Allocation
public import Mettapedia.Validation.Lean.PeTTa.Replay

/-!
# Name paths through an expanding pair table

A name is a path from zero. String components and numeral components
keep their sorts. Once a path has been interned, every larger table
still reads back the same components, in the same order.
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


open _root_.Lean (Name)

namespace Intern

/-- Components in the order printed by the driver. -/
def parts : Name → List Atom
  | .anonymous => []
  | .str n k => parts n ++ [text k]
  | .num n i => parts n ++ [number i]

theorem parts_injective : Function.Injective parts := by
  intro n
  induction n with
  | anonymous =>
    intro m eq
    cases m <;> simp [parts] at *
  | str n k ih =>
    intro m eq
    cases m with
    | anonymous => simp [parts] at eq
    | str m s =>
      obtain ⟨prior, last⟩ := List.append_inj' (show parts n ++ [text k] = parts m ++ [text s] from eq) rfl
      simp only [text, List.cons.injEq, Atom.grounded.injEq, and_true] at last
      rw [ih prior, (by simpa using last : k = s)]
    | num m i =>
      have diff := (List.append_inj' (show parts n ++ [text k] = parts m ++ [number i] from eq) rfl).2
      cases diff
  | num n i ih =>
    intro m eq
    cases m with
    | anonymous => simp [parts] at eq
    | str m s =>
      have diff := (List.append_inj' (show parts n ++ [number i] = parts m ++ [text s] from eq) rfl).2
      cases diff
    | num m j =>
      obtain ⟨prior, last⟩ := List.append_inj' (show parts n ++ [number i] = parts m ++ [number j] from eq) rfl
      rw [ih prior, (by simpa [number_inj] using last : i = j)]

inductive Path (m : Table) : List Atom → Atom → Prop
  | empty : Path m [] (number 0)
  | extend {prefixParts : List Atom} {a part c : Atom} :
      Path m prefixParts a → Linked m a part c → Path m (prefixParts ++ [part]) c

variable {m q : Table} {s : State} {xs ys : List Atom} {a b c d : Atom} {n k : Name}

theorem Path.more (h : Path m xs c) (step : Grows m q) : Path q xs c := by
  induction h with
  | empty => exact .empty
  | extend _ edge ih => exact .extend ih (edge.more step)

theorem Path.spells (h : Path m xs c) (view : Holds m s) : Spells s c xs := by
  induction h with
  | empty => exact .anon
  | extend _ edge ih =>
    exact .next (edge.nonzero view.toValid) ((view.reverse _).trans (edge.id view.toValid)) ih

theorem Path.same (h : Path m xs c) (ok : Valid m) (j : Path m ys c) : xs = ys := by
  induction h generalizing ys with
  | empty =>
    cases j with
    | empty => rfl
    | extend _ edge => exact (edge.nonzero ok rfl).elim
  | extend h edge ih =>
    cases j with
    | empty => exact (edge.nonzero ok rfl).elim
    | extend k link =>
      obtain ⟨rfl,rfl⟩ := edge.injective ok link
      rw [ih k]

theorem Path.unique (h : Path m xs c) (ok : Valid m) (j : Path m xs d) : c = d := by
  generalize eq : xs = zs at j
  induction h generalizing zs d with
  | empty =>
    cases j with
    | empty => rfl
    | extend => simp at eq
  | extend h edge ih =>
    cases j with
    | empty => simp at eq
    | extend k link =>
      obtain ⟨prior, last⟩ := List.append_inj' eq rfl
      cases last
      cases ih _ prior k
      exact edge.unique ok link

theorem Path.name_equal (h : Path m (parts n) c) (ok : Valid m) (j : Path m (parts k) c) :
    n = k := parts_injective (h.same ok j)

theorem Path.agreement (h : Path m (parts n) c) (ok : Valid m) (j : Path m (parts k) d) :
    c = d ↔ n = k := by
  constructor
  · rintro rfl
    exact h.name_equal ok j
  · rintro rfl
    exact h.unique ok j

theorem Path.readout (h : Path m xs c) (view : Holds m s)
    (read : Spells s c ys) : ys = xs := read.unique (h.spells view)

/-- A list of names in the same order as the identifiers in the table. -/
def Named (m : Table) (ids : List Atom) (ns : List Name) :=
  List.Forall₂ (fun id n => Path m (parts n) id) ids ns

theorem Named.more {ns : List Name} (h : Named m xs ns) (step : Grows m q) :
    Named q xs ns := by
  induction h with
  | nil => exact .nil
  | cons path _ ih => exact .cons (path.more step) ih

theorem Named.readout {ns : List Name} {shown : List (List Atom)} (h : Named m xs ns)
    (view : Holds m s) (read : List.Forall₂ (Spells s) xs shown) : shown = ns.map parts := by
  induction h generalizing shown with
  | nil => cases read; rfl
  | cons path _ ih =>
    cases read with
    | cons spell rest => rw [List.map_cons, path.readout view spell, ih rest]

theorem Named.display {policy : Atom} {ns : List Name} {t : State} {extra : Option Atom}
    {p : Program} {input witnesses : List Atom} {count : Nat}
    (h : Named m (idsAt t) ns) (view : Holds m t)
    (trace : Replay p policy s input witnesses t count extra) : extra = displayed (ns.map parts) := by
  cases trace with
  | file _ _ _ _ _ _ _ _ read => rw [h.readout view read]

open Serial (Gives Invokes Computes Finishes FunctionAt casesOn singletonPattern)

namespace Syntax

def appendName := form "kernel:name-in" [form "kernel:pair" [.var "prefix", .var "part"],
  .var "more"]
def nameIn := casesOn (.var "parts") [(.expression [], .var "prefix"),
  (form "cons" [.var "part", .var "more"], appendName)]
def fromZero := form "kernel:name-in" [number 0, .var "parts"]

end Syntax

structure NameBuilder (p : Program) : Prop where
  allocation : Code p
  step : Definition p "kernel:name-in" [.var "prefix", .var "parts"] Syntax.nameIn
  root : Definition p "kernel:name" [.var "parts"] Syntax.fromZero

variable {p : Program} {t : State}

theorem NameBuilder.build_from (code : NameBuilder p) (view : Holds m s)
    (before : Path m ys c)
    (run : Invokes p s "kernel:name-in" [c, .expression xs] t [a]) :
    ∃ q, Extension m s q t ∧ Path q (ys ++ xs) a := by
  induction xs generalizing s c m ys with
  | nil =>
    obtain ⟨mid, value, env, action, arg, chosen, act⟩ :=
      Gives.casesOn (code.step.binary_vars (by decide) run)
    obtain ⟨same, input⟩ := arg.lookup (v := .expression []) rfl
    subst mid value
    rcases Serial.select_cons chosen with ⟨empty, rfl⟩ | ⟨fail, _⟩
    · obtain ⟨_, rfl⟩ := Serial.match_empty empty
      obtain ⟨same, result⟩ := act.lookup (v := c) rfl
      subst t a
      exact ⟨m, .refl view, by simpa⟩
    · simp [SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues] at fail
  | cons part more ih =>
    obtain ⟨mid, value, env, action, arg, chosen, act⟩ :=
      Gives.casesOn (code.step.binary_vars (by decide) run)
    obtain ⟨same, input⟩ := arg.lookup (v := .expression (part :: more)) rfl
    subst mid value
    rcases Serial.select_cons chosen with ⟨empty, _⟩ | ⟨_, last⟩
    · cases (Serial.match_empty empty).1
    obtain ⟨fields, rfl⟩ := Serial.select_single last
    obtain ⟨x, xs, eq, tag, tail⟩ := Serial.matched_cons_vars fields
    cases eq
    have old := SpaceSemantics.matchValue_lookup_extends fields "prefix" c rfl
    obtain ⟨u, h, v, rest, insert, remain, follow⟩ := code.step.dispatch.binary_inv rfl act
    have pairRun := insert.arguments code.allocation.dispatch rfl old tag
    obtain ⟨next, edge⟩ := code.allocation.intern view pairRun
    obtain ⟨same, valueEq⟩ := remain.lookup tail
    subst v rest
    have extended := Path.extend (before.more edge.grows) edge.linked
    obtain ⟨out, step, path⟩ := ih (edge.holds view) extended follow
    exact ⟨out, (edge.extension view).trans step, by simpa using path⟩

theorem NameBuilder.build (code : NameBuilder p) (view : Holds m s)
    (run : Invokes p s "kernel:name" [.expression xs] t [a]) :
    ∃ q, Extension m s q t ∧ Path q xs a := by
  obtain ⟨u, init, v, rest, left, right, call⟩ :=
    code.step.dispatch.binary_inv rfl (code.root.unary_var run)
  obtain ⟨rfl, rfl⟩ := left.grounded
  obtain ⟨same, input⟩ := right.lookup (v := .expression xs) rfl
  subst v rest
  exact code.build_from view .empty call

theorem Link.row_injective : Function.Injective Link.row := by
  rintro ⟨x,y,i⟩ ⟨u,v,j⟩ eq
  simpa [Link.row, form, number_inj] using eq

theorem Holds.includes {t : State} (h : Holds m s) (k : Holds q t)
    (keep : Serial.rowsAt s pairSlot ⊆ Serial.rowsAt t pairSlot) : m.links ⊆ q.links := by
  rw [h.rows, k.rows] at keep
  intro l mem
  obtain ⟨l', prev, eq⟩ := List.mem_map.mp (keep (List.mem_map_of_mem mem))
  rwa [← Link.row_injective eq]

theorem Holds.unique (h : Holds m s) (j : Holds q s) : m = q := by
  have idEq := number_inj.mp (Option.some.inj (h.cell.symm.trans j.cell))
  have rowsEq := List.map_injective_iff.mpr Link.row_injective (h.rows.symm.trans j.rows)
  cases m
  cases q
  exact congrArg₂ Table.mk idEq rowsEq

theorem Path.kept (h : Path m xs c) (keep : m.links ⊆ q.links) : Path q xs c := by
  induction h with
  | empty => exact .empty
  | extend _ edge ih =>
    obtain ⟨n, mem, rfl⟩ := edge
    exact .extend ih ⟨n, keep mem, rfl⟩

theorem NameBuilder.round_trip (code : NameBuilder p) (reader : PeTTa.NameCode p)
    (view : Holds m s) {u v : State} {r : Table}
    (write : Invokes p s "kernel:name" [.expression xs] t [a])
    (later : Holds r u) (preserve : Serial.rowsAt t pairSlot ⊆ Serial.rowsAt u pairSlot)
    (read : Invokes p u "check:spelled" [a] v [b]) :
    b = .expression xs ∧ v = u := by
  obtain ⟨q, extension, path⟩ := code.build view write
  obtain ⟨seen, rfl, spelling, same⟩ := reader.spell_one read
  have stable := path.kept (extension.view.includes later preserve)
  exact ⟨congrArg Atom.expression (stable.readout later spelling), same⟩

end Intern

end Mettapedia.Validation.Lean.PeTTa
