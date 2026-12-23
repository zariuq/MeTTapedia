module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Store

/-!
# Clearing a collection of named spaces

A sweep removes every row of a given constructor and arity. To check a
sweep from source, each field has to be a distinct variable, still free at
the point of removal. This rules out accidentally filtering the old rows
by a previous acknowledgement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open Mettapedia.Languages.ProcessCalculi.MORK (matchAtom)
open NamedSpaces (Handle)

structure Table where
  slot : NamedSpaces.Name
  head : String
  arity : Nat

def rowsAt (s : State) (slot : NamedSpaces.Name) : List Atom :=
  (s.namedSpaces.lookup slot.1).getD s.namedEmpty

def replaceRows (s : State) (slot : NamedSpaces.Name) (rows : List Atom) : State :=
  {s with namedSpaces := (slot.1, rows) :: s.namedSpaces.filter (fun row => row.1 != slot.1)}

theorem rows_replace (s : State) (key slot : NamedSpaces.Name) (rows : List Atom) :
    rowsAt (replaceRows s key rows) slot = if slot = key then rows else rowsAt s slot := by
  by_cases same : slot = key
  · subst slot
    rw [ite_eq_left rfl]
    exact Option.some.inj (NamedSpaces.Store.write_reads_back s (.namedSpace key)
      rows (replaceRows s key rows) rfl)
  · rw [ite_eq_right same]
    have dif : Handle.namedSpace slot ≠ Handle.namedSpace key := by simpa using same
    exact Option.some.inj (NamedSpaces.Store.write_read_other s (.namedSpace key) (.namedSpace slot)
      rows (replaceRows s key rows) rfl dif)

def Table.filled (table : Table) (s : State) : Prop :=
  ∀ r ∈ rowsAt s table.slot, ∃ fields, r = form table.head fields ∧ fields.length = table.arity

def Aligned (s : State) (tables : List Table) : Prop := ∀ t ∈ tables, t.filled s

def clear (s : State) (tables : List Table) :=
  tables.foldl (fun u table => replaceRows u table.slot []) s

theorem clear_read (s : State) (tables : List Table) (key : NamedSpaces.Name) :
    rowsAt (clear s tables) key =
      if key ∈ tables.map Table.slot then [] else rowsAt s key := by
  induction tables generalizing s with
  | nil => simp [clear]
  | cons t ts ih =>
    change rowsAt (clear (replaceRows s t.slot []) ts) key = _
    rw [ih, rows_replace]
    simp only [List.map_cons, List.mem_cons]
    split_ifs <;> grind

theorem clear_cells (s : State) (tables : List Table) : (clear s tables).cells = s.cells := by
  induction tables generalizing s with
  | nil => rfl
  | cons t ts ih => exact ih (replaceRows s t.slot [])

def Unbound (b : Subst) (used : List String) : Prop :=
  ∀ name ∉ used, b.lookup name = none

variable {p : Program} {s t : State} {b bound : Subst} {used : List String}
  {key : String} {a e : Atom} {tables : List Table}

theorem Unbound.binding (scope : Unbound b used)
    (matched : SpaceSemantics.matchBinding b (.var key) a = some bound) :
    Unbound bound (key :: used) := by
  intro name absent
  have diff : name ≠ key := fun eq => absent (by simp [eq])
  have out := scope name (fun mem => absent (List.mem_cons_of_mem _ mem))
  rw [SpaceSemantics.matchBinding_var] at matched
  rw [SpaceSemantics.matchValue_lookup_outside matched]
  · exact out
  · simp [Mettapedia.Languages.ProcessCalculi.MORK.atomFreeVars, diff]

def fieldNames : List Atom → Option (List String)
  | [] => some []
  | .var name :: rest => (name :: ·) <$> fieldNames rest
  | _ => none

theorem fieldNames_spec {fields : List Atom} {names : List String}
    (eq : fieldNames fields = some names) : fields = names.map Atom.var := by
  induction fields generalizing names with
  | nil => cases eq; rfl
  | cons field rest ih =>
    cases field with
    | var name =>
      rw [fieldNames] at eq
      obtain ⟨tail, known, rfl⟩ := Option.map_eq_some_iff.mp eq
      rw [ih known]
      rfl
    | _ => contradiction

theorem free_fields {names : List String} (free : ∀ n ∈ names, b.lookup n = none) :
    applySubst.applySubstList b (names.map Atom.var) = names.map Atom.var := by
  induction names with
  | nil => rfl
  | cons n rest ih =>
    have ready := List.forall_mem_cons.mp free
    simp [applySubst.applySubstList, applySubst, ready.1, ih ready.2]

theorem fields_match {names : List String} {fields : List Atom}
    (free : ∀ n ∈ names, b.lookup n = none) (linear : names.Nodup)
    (size : fields.length = names.length) :
    (matchAtom.matchAtomList b (names.map Atom.var) fields).isSome := by
  induction names generalizing b fields with
  | nil =>
    have := List.eq_nil_of_length_eq_zero size
    subst fields
    rfl
  | cons n rest ih =>
    obtain ⟨fresh, others⟩ := List.forall_mem_cons.mp free
    obtain ⟨distinct, linear⟩ := List.nodup_cons.mp linear
    cases fields with
    | nil => contradiction
    | cons x fields =>
      have free' : ∀ key ∈ rest, Subst.lookup ((n, x) :: b) key = none := by
        intro key member
        have different : n ≠ key := fun same => distinct (same.symm ▸ member)
        simpa [Subst.lookup, different] using others key member
      have matched : matchAtom b (.var n) x = some ((n, x) :: b) := by
        simp [matchAtom, fresh]
      simp only [List.map_cons, matchAtom.matchAtomList, matched]
      exact ih free' linear (Nat.succ.inj size)

def clearsOne (table : Table) (used : List String) : Atom → Bool
  | .expression [.symbol "remove-atom", .symbol slot, .expression (.symbol name :: fields)] =>
    slot == table.slot.1 && name == table.head && name != "=" &&
    (fieldNames fields).any fun names =>
      names.length == table.arity && decide names.Nodup && names.all (fun n => !(used.contains n))
  | _ => false

theorem cleared_one {row : Table} (code : clearsOne row used e = true)
    (scope : Unbound b used) (aligned : row.filled s) (observed : Gives p s b e t a) :
    t = replaceRows s row.slot [] := by
  unfold clearsOne at code
  split at code
  · rename_i slot head fields
    cases selected : fieldNames fields with
    | none => simp [selected] at code
    | some names =>
      simp only [selected, Option.any_some, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff] at code
      obtain ⟨⟨⟨rfl, rh⟩, ordinary⟩, ⟨count, nodup⟩, fresh⟩ := code
      subst head
      rw [fieldNames_spec selected] at observed
      have free : ∀ key ∈ names, b.lookup key = none :=
        fun n mem => scope n (fun memUsed => fresh n mem (List.contains_iff_mem.mpr memUsed))
      have literal : applySubst b (form row.head (names.map Atom.var)) =
          form row.head (names.map Atom.var) := by
        simp [form, applySubst, applySubst.applySubstList, free_fields free]
      have specified : Effects.removalNeedsValue (applySubst b (form row.head (names.map Atom.var))) =
          false := by
        rw [literal]
        simp [Effects.removalNeedsValue, form, ordinary]
      have erased := (Gives.erase (e := form row.head (names.map Atom.var)) row.slot observed specified).1
      rw [literal] at erased
      have empty : (rowsAt s row.slot).filter (fun r =>
          !Effects.removalMatches (form row.head (names.map Atom.var)) r) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r mem
        obtain ⟨fields, rfl, size⟩ := aligned r mem
        have matchesAll := fields_match (b := []) (names := names) (fields := fields)
          (by intros; rfl) nodup (size.trans count.symm)
        obtain ⟨env, found⟩ := Option.isSome_iff_exists.mp matchesAll
        simp [Effects.removalMatches, form, matchAtom, matchAtom.matchAtomList, found]
      change some (replaceRows s row.slot ((rowsAt s row.slot).filter (fun r =>
        !Effects.removalMatches (form row.head (names.map Atom.var)) r))) = some t at erased
      rw [empty] at erased
      exact (Option.some.inj erased).symm
  · contradiction

def sweep : List Table → List String → Atom → Bool
  | [table], used, operation => clearsOne table used operation
  | table :: next :: rest, used, e =>
    match e with
    | .expression [.symbol "let", .var name, first, body] =>
        clearsOne table used first && sweep (next :: rest) (name :: used) body
    | _ => false
  | [], _, _ => false

theorem Aligned.tail {table : Table} (aligned : Aligned s (table :: tables)) :
    Aligned (replaceRows s table.slot []) tables := by
  intro t mem r stored
  rw [rows_replace] at stored
  split at stored
  · contradiction
  · exact aligned t (List.mem_cons_of_mem _ mem) r stored

theorem sweep_clears :
    ∀ {tables : List Table} {used b s t e a},
      sweep tables used e = true → Unbound b used → Aligned s tables →
      Gives p s b e t a → t = clear s tables
  | [], _, _, _, _, _, _, code, _, _, _ => by cases code
  | [table], _, _, _, _, _, _, code, scope, aligned, run =>
      cleared_one code scope (aligned table List.mem_cons_self) run
  | table :: next :: rest, _, _, _, _, _, _, code, scope, aligned, run => by
      rw [sweep.eq_def] at code
      split at code <;> rename_i h <;> cases h
      split at code
      · obtain ⟨mid, value, env, action, bind, tail⟩ := Gives.bind run
        obtain ⟨first, others⟩ := Bool.and_eq_true _ _ |>.mp code
        have eq := cleared_one first scope (aligned _ List.mem_cons_self) action
        subst mid
        exact sweep_clears (tables := next :: rest) others (scope.binding bind) aligned.tail tail
      · contradiction

/-- Recognition of a sequence of removals written as a single `let*`. -/
def clearsAll (tables : List Table) : Atom → Bool
  | .expression [.symbol "let*", .expression pairs, body] =>
    (Eval.nestedLets pairs body).any (sweep tables [])
  | _ => false

theorem clears_all (code : clearsAll tables e = true)
    (aligned : Aligned s tables) (run : Gives p s [] e t a) :
    t = clear s tables := by
  unfold clearsAll at code
  split at code
  · rename_i pairs body
    cases expanded : Eval.nestedLets pairs body with
    | none => simp [expanded] at code
    | some nested =>
      simp only [expanded, Option.any_some] at code
      exact sweep_clears code (by intro name _; rfl) aligned (Gives.lets run expanded)
  · contradiction

namespace ClearControls

def edge : Table := ⟨⟨"&graph", by decide⟩, "Edge", 2⟩
def remove (x y : Atom) := form "remove-atom" [.symbol "&graph", form "Edge" [x,y]]

theorem fresh_fields : clearsOne edge ["done"] (remove (.var "x") (.var "y")) = true := by
  decide +kernel

/-- This pattern would delete just the loops. -/
theorem repeated_field : clearsOne edge [] (remove (.var "x") (.var "x")) = false := by
  decide +kernel

theorem captured_field : clearsOne edge ["x"] (remove (.var "x") (.var "y")) = false := by
  decide +kernel

end ClearControls

end Mettapedia.Languages.MeTTa.PeTTa.Serial
