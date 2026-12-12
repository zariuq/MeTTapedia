module

public import Mettapedia.Languages.MeTTa.PeTTa.Eval
public import Mathlib.Data.List.Basic

/-! # Ordered projections of PeTTa programs

Filtering source rows preserves each retained occurrence. Restriction to one
head separates call dispatch from the ordering of unrelated definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Eval

open SpaceSemantics (Program)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- The ordered equations and arrow declarations visible for a group of call heads. -/
def retainedRows (allowed : String → Bool) (program : Program) : List SpaceSemantics.Equation × List Atom :=
  (program.equations.filter (fun row => allowed row.head),
    program.declarations.filter (retainedCallDeclaration allowed))

theorem retainedRows_append (allowed : String → Bool) (left right : Program) :
    retainedRows allowed (left.append right) =
      ((retainedRows allowed left).1 ++ (retainedRows allowed right).1,
       (retainedRows allowed left).2 ++ (retainedRows allowed right).2) := by
  simp only [retainedRows, Program.append, List.filter_append]

/-- A load sequence can be checked from the rows retained in each source. -/
theorem retainedRows_load {α : Type} (allowed : String → Bool) (initial : Program)
    (program : α → Program) (sources : List α) :
    retainedRows allowed (sources.foldl (fun p s => p.append (program s)) initial) =
      let blocks := retainedRows allowed initial :: sources.map (fun s => retainedRows allowed (program s))
      (blocks.flatMap Prod.fst, blocks.flatMap Prod.snd) := by
  induction sources generalizing initial with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, ih, retainedRows_append, List.map_cons, List.flatMap_cons,
      List.append_assoc]

/-- An empty retained projection is decidable from the row heads alone. -/
theorem retainedRows_empty_of_all {allowed : String → Bool} {p : Program}
    (eqs : p.equations.all (fun e => !allowed e.head) = true)
    (decls : p.declarations.all (fun d => !retainedCallDeclaration allowed d) = true) :
    retainedRows allowed p = ([], []) := by
  apply Prod.ext
  · apply List.filter_eq_nil_iff.mpr
    intro e mem kept
    simpa [kept] using List.all_eq_true.mp eqs e mem
  · apply List.filter_eq_nil_iff.mpr
    intro d mem kept
    simpa [kept] using List.all_eq_true.mp decls d mem

theorem retainedRows_load_empty {α : Type} (allowed : String → Bool) (initial : Program)
    (program : α → Program) (sources : List α)
    (empty : ∀ s ∈ sources, retainedRows allowed (program s) = ([], [])) :
    retainedRows allowed (sources.foldl (fun p s => p.append (program s)) initial) =
      retainedRows allowed initial := by
  induction sources generalizing initial with
  | nil => rfl
  | cons s rest ih =>
    rw [List.foldl_cons, ih _ (fun x mem => empty x (.tail _ mem)),
      retainedRows_append, empty s List.mem_cons_self]
    simp

theorem agreement_of_retainedRows {allowed : String → Bool} {left right : Program}
    (rows : retainedRows allowed left = retainedRows allowed right) : ProgramAgreementOn allowed left right :=
  programAgreementOn_of_retained_rows _ _ _ (congrArg Prod.fst rows) (congrArg Prod.snd rows)

/-- Checking two sets of call heads separately suffices even where they overlap. -/
theorem ProgramAgreementOn.union {f g : String → Bool} {left right : Program}
    (first : ProgramAgreementOn f left right) (second : ProgramAgreementOn g left right) :
    ProgramAgreementOn (fun head => f head || g head) left right where
  dispatch head h := (Bool.or_eq_true_iff.mp h).elim (first.dispatch head) (second.dispatch head)
  demand head i h := (Bool.or_eq_true_iff.mp h).elim (first.demand head i) (second.demand head i)
  bodies head args h := (Bool.or_eq_true_iff.mp h).elim (first.bodies head args) (second.bodies head args)

/-- Dispatch, demand and applied bodies can be compared one call head at a time.
Rows for different heads may be interleaved differently in the two programs. -/
theorem agreement_of_namedRows {allowed : String → Bool} {left right : Program}
    (rows : ∀ head, allowed head = true →
      retainedRows (· == head) left = retainedRows (· == head) right) :
    ProgramAgreementOn allowed left right := by
  have named (head : String) (h : allowed head = true) :
      ProgramAgreementOn (· == head) left right := agreement_of_retainedRows (rows head h)
  exact ⟨fun head h => (named head h).dispatch head (by simp),
    fun head index h => (named head h).demand head index (by simp),
    fun head values h => (named head h).bodies head values (by simp)⟩

/-- An equal row observation survives appending the same source, including repeated rows. -/
theorem retainedRows_append_congr {allowed : String → Bool} {left right : Program}
    (same : retainedRows allowed left = retainedRows allowed right) (suffix : Program) :
    retainedRows allowed (left.append suffix) = retainedRows allowed (right.append suffix) := by
  simp only [retainedRows_append, same]

/-- Addresses can be found by comparing only the observed fields of each row. -/
def retainedPositions {α : Type} (keep : α → Bool) (rows : List α) : List Nat :=
  rows.zipIdx.filterMap fun (row, index) => if keep row then some index else none

theorem filter_eq_retainedPositions {α : Type} (keep : α → Bool) (rows : List α) :
    rows.filter keep = (retainedPositions keep rows).filterMap (fun i => rows[i]?) := by
  unfold retainedPositions
  rw [List.filterMap_filterMap]
  conv_lhs => rw [← List.zipIdx_map_fst 0 rows]
  rw [List.filter_map, ← List.filterMap_eq_map', List.filterMap_filter]
  apply List.filterMap_congr
  intro row present
  by_cases kept : keep row.1
  · simp [kept, List.mem_zipIdx_iff_getElem?.mp present]
  · simp [kept]

/-- The two ordered address lists need no equality test on equation bodies. -/
def retainedAddresses (allowed : String → Bool) (program : Program) : List Nat × List Nat :=
  (retainedPositions (fun equation => allowed equation.head) program.equations,
   retainedPositions (retainedCallDeclaration allowed) program.declarations)

/-- Read the actual ordered rows. A certified address plan uses only positions
which its source's retained-address computation supplies. -/
def readRowsAt (program : Program) (addresses : List Nat × List Nat) :
    List SpaceSemantics.Equation × List Atom :=
  (addresses.1.filterMap (fun i => program.equations[i]?),
   addresses.2.filterMap (fun i => program.declarations[i]?))

theorem retainedRows_eq_readRowsAt (allowed : String → Bool) (program : Program) :
    retainedRows allowed program = readRowsAt program (retainedAddresses allowed program) := by
  unfold retainedRows readRowsAt retainedAddresses
  rw [← filter_eq_retainedPositions, ← filter_eq_retainedPositions]

/-- Check each source's address plan before assembling its observation. The
concatenation keeps order and repeated occurrences from the source sequence. -/
theorem retainedRows_load_of_addresses (allowed : String → Bool) (initial : Program)
    (sources : List Program) (addresses : Fin (initial :: sources).length → List Nat × List Nat)
    (checked : ∀ i, retainedAddresses allowed ((initial :: sources).get i) = addresses i) :
    let blocks := List.ofFn (fun i => readRowsAt ((initial :: sources).get i) (addresses i))
    retainedRows allowed (sources.foldl Program.append initial) =
      (blocks.flatMap Prod.fst, blocks.flatMap Prod.snd) := by
  let blocks := List.ofFn (fun i => readRowsAt ((initial :: sources).get i) (addresses i))
  have rows : (initial :: sources).map (retainedRows allowed) = blocks := by
    apply List.ext_getElem (by simp [blocks])
    intro n within other
    have bound : n < (initial :: sources).length := by simpa [blocks] using other
    rw [List.getElem_map]
    change retainedRows allowed ((initial :: sources).get ⟨n, bound⟩) = _
    rw [retainedRows_eq_readRowsAt, checked ⟨n, bound⟩]
    unfold blocks
    rw [List.getElem_ofFn]
  change retainedRows allowed (sources.foldl (fun p source => p.append (id source)) initial) = _
  rw [retainedRows_load]
  simpa only [List.map_cons, id_eq] using congrArg (fun rs => (rs.flatMap Prod.fst, rs.flatMap Prod.snd)) rows

end Mettapedia.Languages.MeTTa.PeTTa.Eval
