module

public import Mettapedia.Validation.Lean.PeTTa.Protocol
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Initialize

/-!
# Freshness of a replay session

The source is inspected for a complete sweep of the kernel's tables and a
fixed list of initial writes. Even a store that already holds proofs, names
and assumption rows can be reused when the rows have their declared formats.
This premise follows immediately for the freshly loaded program.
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

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

open Serial (Table Aligned clear rowsAt replaceRows Write)

def fileSlot : NamedSpaces.Name := ⟨"&kernel:file", by decide⟩
def assumptionSlot : NamedSpaces.Name := ⟨"&kernel:assumptions", by decide⟩
def lineSlot : NamedSpaces.Name := ⟨"&kernel:lines", by decide⟩
def pairSlot : NamedSpaces.Name := ⟨"&kernel:pairs", by decide⟩
def constantSlot : NamedSpaces.Name := ⟨"&kernel:constants", by decide⟩
def termSlot : NamedSpaces.Name := ⟨"&kernel:terms", by decide⟩
def nodeSlot : NamedSpaces.Name := ⟨"&kernel:nodes", by decide⟩

def tables : List Table := [
  ⟨pairSlot, "Pair", 3⟩, ⟨nodeSlot, "Node", 2⟩, ⟨termSlot, "Term", 3⟩,
  ⟨⟨"&kernel:images", by decide⟩, "Image", 4⟩, ⟨lineSlot, "Line", 5⟩,
  ⟨constantSlot, "Constant", 3⟩, ⟨⟨"&kernel:equations", by decide⟩, "Equation", 6⟩,
  ⟨⟨"&kernel:inductives", by decide⟩, "Inductive", 3⟩, ⟨assumptionSlot, "Assumption", 1⟩,
  ⟨⟨"&kernel:licences", by decide⟩, "Licence", 4⟩, ⟨fileSlot, "At", 3⟩,
  ⟨⟨"&kernel:expanded", by decide⟩, "Expanded", 3⟩]

def anonymousName : Entry := ⟨.grounded (.string "in"), number 0, number 0⟩
def zeroLevel : Entry := ⟨.grounded (.string "il"), number 0, .symbol "Zero"⟩

def initialWrites : List Write := [
  .cell "&kernel:next" (number 1),
  .cell "&kernel:line" (number 0),
  .cell "&kernel:claims" (.expression []),
  .cell "&kernel:numbers" (Effects.boolean false),
  .cell "&kernel:asked" (.symbol "Nothing"),
  .row fileSlot anonymousName.row,
  .row fileSlot zeroLevel.row]

/-- An execution plan with extra tables must clear those as well. -/
def restartWith (layout : List Table) (s : State) :=
  initialWrites.foldl Write.put (clear s layout)

def restart (s : State) := restartWith tables s

def afterClear : Atom → Bool
  | .expression [.symbol "let", _, .expression [.symbol "kernel:forget"], rest] =>
      Serial.initializes initialWrites rest
  | _ => false

def begins : Atom → Bool
  | .expression [.symbol "let*", .expression pairs, body] =>
      (Eval.nestedLets pairs body).any afterClear
  | _ => false

def checksLayout (p : Program) (layout : List Table) :=
  (Serial.equation? p "kernel:forget" []).any (Serial.clearsAll layout) &&
  (Serial.equation? p "kernel:start" []).any begins

def checksStart (p : Program) := checksLayout p tables

variable {p : Program} {s t : State} {answer : Atom}

theorem loaded_aligned (p : Program) : Aligned (Effects.loaded p) tables := by
  intro table _ row mem
  cases mem

theorem restartWith_eq {layout : List Table} (checked : checksLayout p layout = true) (aligned : Aligned s layout)
    (started : Invokes p s "kernel:start" [] t [answer]) :
    t = restartWith layout s ∧ answer = Effects.boolean true := by
  simp only [checksLayout, Bool.and_eq_true] at checked
  cases erase : Serial.equation? p "kernel:forget" [] with
  | none => simp [erase] at checked
  | some reset =>
    cases launch : Serial.equation? p "kernel:start" [] with
    | none => simp [launch] at checked
    | some init =>
      simp only [erase, launch, Option.any_some] at checked
      obtain ⟨sweep, writes⟩ := checked
      have cmd := (Serial.equation_found launch).invoked (b := []) (by simp [matchValue.matchValues]) started
      unfold begins at writes
      split at writes
      · rename_i pairs body
        cases expanded : Eval.nestedLets pairs body with
        | none => simp [expanded] at writes
        | some nested =>
          simp only [expanded, Option.any_some] at writes
          have whole := Gives.lets cmd expanded
          unfold afterClear at writes
          split at writes
          · obtain ⟨u, v, b, first, _, tail⟩ := Gives.bind whole
            have forget := Serial.equation_found erase
            have executed := forget.dispatch.enter (es := []) rfl first
            have before := forget.invoked (b := []) (by simp [matchValue.matchValues])
              (s := s) (t := u) (values := []) (xs := [v]) ⟨[], 0, executed⟩
            have same := Serial.clears_all sweep aligned before
            subst u
            exact Serial.initialized writes tail
          · contradiction
      · contradiction

theorem restart_eq (checked : checksStart p = true) (aligned : Aligned s tables)
    (started : Invokes p s "kernel:start" [] t [answer]) :
    t = restart s ∧ answer = Effects.boolean true :=
  restartWith_eq checked aligned started

/-- The state inspected by the first record of a new export. -/
structure Initial (t : State) : Prop where
  rows : ∀ slot ∈ tables.map Table.slot, rowsAt t slot =
    if slot = fileSlot then [anonymousName.row, zeroLevel.row] else []
  next : t.cells "&kernel:next" = some (number 1)
  line : t.cells "&kernel:line" = some (number 0)
  claims : t.cells "&kernel:claims" = some (.expression [])
  numbers : t.cells "&kernel:numbers" = some (Effects.boolean false)
  question : t.cells "&kernel:asked" = some (.symbol "Nothing")

theorem restartRows {layout : List Table} {slot : NamedSpaces.Name}
    (used : slot ∈ layout.map Table.slot) (s : State) :
    rowsAt (restartWith layout s) slot =
      if slot = fileSlot then [anonymousName.row, zeroLevel.row] else [] := by
  have blank : ∀ key ∈ layout.map Table.slot, rowsAt (clear s layout) key = [] :=
    fun key member => by rw [Serial.clear_read, ite_eq_left member]
  unfold restartWith
  generalize clear s layout = wiped at blank ⊢
  let inputs := wiped.putCell "&kernel:next" (number 1)
  let base := ((((inputs.putCell "&kernel:line" (number 0)).putCell "&kernel:claims"
    (.expression [])).putCell "&kernel:numbers" (Effects.boolean false)).putCell
      "&kernel:asked" (.symbol "Nothing"))
  have startSlot : rowsAt base slot = [] := blank slot used
  let withName := replaceRows base fileSlot (rowsAt base fileSlot ++ [anonymousName.row])
  change rowsAt (replaceRows withName fileSlot (rowsAt withName fileSlot ++ [zeroLevel.row])) slot = _
  simp only [withName, Serial.rows_replace, startSlot, ↓reduceIte]
  split
  · subst slot
    rw [startSlot]
    rfl
  · rfl

theorem restartWith_initial {layout : List Table}
    (included : ∀ key ∈ tables.map Table.slot, key ∈ layout.map Table.slot) (s : State) :
    Initial (restartWith layout s) := by
  constructor
  · intro key member
    exact restartRows (included key member) s
  all_goals with_unfolding_all rfl

theorem restart_initial (s : State) : Initial (restart s) :=
  restartWith_initial (layout := tables) (fun _ m => m) s

theorem Initial.file (initial : Initial t) :
    fileRows t = [anonymousName, zeroLevel].map Entry.row := by
  have before := initial.rows fileSlot (by decide +kernel)
  rw [ite_eq_left rfl] at before
  exact before

theorem Initial.empty (initial : Initial t) {slot : NamedSpaces.Name}
    (used : slot ∈ tables.map Table.slot) (other : slot ≠ fileSlot) :
    rowsAt t slot = [] := by rw [initial.rows _ used, ite_eq_right other]

theorem startup (checked : checksStart p = true) (aligned : Aligned s tables)
    (started : Invokes p s "kernel:start" [] t [answer]) : Initial t := by
  rw [(restart_eq checked aligned started).1]
  exact restart_initial s

theorem Initial.no_lines (init : Initial t) : rowsAt t lineSlot = [] :=
  init.empty (by decide +kernel) (by decide +kernel)

theorem Initial.no_assumptions (init : Initial t) : rowsAt t assumptionSlot = [] :=
  init.empty (by decide +kernel) (by decide +kernel)

theorem Initial.no_constants (init : Initial t) : rowsAt t constantSlot = [] :=
  init.empty (by decide +kernel) (by decide +kernel)

theorem Initial.base_name (init : Initial t) (source : LookupSource p) :
    Returns p t [] (ask (.grounded (.string "in")) (number 0)) t [number 0] := by
  have reply := source.ask_returns init.file (.grounded (.string "in")) (number 0)
  exact reply

theorem Initial.base_level (init : Initial t) (source : LookupSource p) :
    Returns p t [] (ask (.grounded (.string "il")) (number 0)) t [.symbol "Zero"] :=
  source.ask_returns init.file (.grounded (.string "il")) (number 0)

theorem Initial.no_expression (init : Initial t) (source : LookupSource p) (index : Atom) :
    Returns p t [] (ask (.grounded (.string "ie")) index) t [] :=
  source.ask_returns init.file (.grounded (.string "ie")) index

theorem first_session (checked : checksStart p = true)
    (started : Invokes p (Effects.loaded p) "kernel:start" [] t [answer]) : Initial t :=
  startup checked (loaded_aligned p) started

end Mettapedia.Validation.Lean.PeTTa

