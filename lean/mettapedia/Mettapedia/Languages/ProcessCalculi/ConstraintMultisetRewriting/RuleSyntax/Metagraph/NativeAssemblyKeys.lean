module

public import Mettapedia.Algorithms.Compression.SharedGroundAliases
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedBindingLoans
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredDialectComparison

/-!
# Construct by reference and key by exact representation

A parent record contains child handles, not copies of child values. A call
chooses its key namespace by its exact value's admission, never by which route
delivered that value. Matching may use a different and coarser comparison.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NativeAssemblyKeys

open Mettapedia.Algorithms.Compression.CompactDag
open Mettapedia.Algorithms.Compression.FramedTree (Tree encode encode_injective)
open Mettapedia.Algorithms.Compression.SharedGroundAliases
open ScopedBindingLoans
open KolmogorovComplexity (BinString)

/-- Recording the parent once suffices, even if several of its ports
name the same child. Old recorded values are untouched. -/
theorem assemble_exact {heap : Heap} {values kids : List Tree}
    (layout : Layout heap values) (tag : BinString) (ports : List Nat)
    (gathered : gather values ports = some kids) :
    Layout (heap ++ [.node tag ports]) (values ++ [.node tag kids]) ∧
      (values ++ [.node tag kids])[heap.length]? = some (.node tag kids) ∧
      ∀ old : Nat, old < values.length →
        (values ++ [.node tag kids])[old]? = values[old]? := by
  have resolved : resolve values (.node tag ports) = some (.node tag kids) := by
    simp [resolve, gathered]
  refine ⟨Layout.push layout resolved, ?_, ?_⟩
  · simp [layout.length_eq]
  · intro old held
    exact List.getElem?_append_left held

theorem assemble_from_loans (live : Scope) (values : List Tree) (ports : List Nat) :
    collect live values (ports.map (.loan live)) = gather values ports := by
  induction ports with
  | nil => rfl
  | cons port ports ih =>
    cases h : values[port]? <;> cases tail : gather values ports <;>
      simp [collect, observe, gather, h, ih, tail]

theorem unresolved_port_has_no_constructor (values : List Tree) (tag : BinString)
    (port : Nat) (ports : List Nat) (missing : values.length ≤ port) :
    resolve values (.node tag (port :: ports)) = none := by
  simp [resolve, gather, List.getElem?_eq_none_iff.mpr missing]

def recordWidth : Record → Nat
  | .leaf _ => 0
  | .node _ ports => ports.length

def valueWidth : Tree → Nat
  | .leaf _ => 0
  | .node _ kids => kids.length

theorem recorded_width_exact {heap : Heap} {values : List Tree}
    (layout : Layout heap values) (address : Nat) :
    (heap[address]?).map recordWidth = (values[address]?).map valueWidth := by
  cases stored : heap[address]? with
  | none =>
    have absent : values[address]? = none := List.getElem?_eq_none_iff.mpr (by
      rw [← layout.length_eq]
      exact List.getElem?_eq_none_iff.mp stored)
    rw [absent]
    rfl
  | some record =>
    obtain ⟨tree, found, resolved⟩ := layout.record stored
    rw [found]
    cases record with
    | leaf bits =>
      simp [resolve] at resolved
      subst tree
      rfl
    | node tag ports =>
      cases r : gather values ports with
      | none => simp [resolve, r] at resolved
      | some kids =>
        simp [resolve, r] at resolved
        subst tree
        simp [recordWidth, valueWidth, gather_length values kids ports r]

/-- A structural width threshold is the same decision for a loaned
argument word and for its materialized values. It cannot split a key. -/
theorem wide_arguments_exact {heap : Heap} {values args : List Tree}
    (layout : Layout heap values) (ports : List Nat)
    (loaded : gather values ports = some args) (threshold : Nat) :
    ports.any (fun p => decide (threshold ≤ ((heap[p]?).map recordWidth).getD 0)) =
      args.any (fun arg => decide (threshold ≤ valueWidth arg)) := by
  induction ports generalizing args with
  | nil =>
    simp [gather] at loaded
    subst args
    rfl
  | cons port ports ih =>
    cases first : values[port]? with
    | none => simp [gather, first] at loaded
    | some arg =>
      cases more : gather values ports with
      | none => simp [gather, first, more] at loaded
      | some tail =>
        simp [gather, first, more] at loaded
        subst args
        simp [recorded_width_exact layout port, first, ih more]

private theorem consecutive_issue {A : Type} [DecidableEq A] (b : Book A) (valid : Exact b)
    (left right : A) :
    (issue b left).1 = (issue (issue b left).2 right).1 ↔ left = right := by
  constructor
  · intro shared
    have first := issue_reads valid left
    have held := (List.getElem?_eq_some_iff.mp first).choose
    have next := existing_slot_preserved (issue b left).2 right held
    have second := issue_reads (issue_exact valid left) right
    rw [← shared] at second
    rw [next, first] at second
    exact Option.some.inj (Option.some.inj second)
  · rintro rfl
    exact (repeat_uses_same_handle valid left).symm

inductive Key where
  | native (id : Nat)
  | planner (id : Nat)
  deriving DecidableEq

structure Tables (A : Type) where
  native : Book A
  planner : Book A

def Tables.Valid {A : Type} (tables : Tables A) : Prop :=
  Exact tables.native ∧ Exact tables.planner

/-- Both suppliers use this decision on the exact decoded value. The
two physical numbering systems may reuse the same integer. -/
def keyFor {A : Type} [DecidableEq A] (plain : A → Bool) (tables : Tables A)
    (value : A) : Key × Tables A :=
  if plain value then
    let found := issue tables.native value
    (.native found.1, ⟨found.2, tables.planner⟩)
  else
    let found := issue tables.planner value
    (.planner found.1, ⟨tables.native, found.2⟩)

theorem keyFor_valid {A : Type} [DecidableEq A] (plain : A → Bool) (tables : Tables A)
    (valid : tables.Valid) (value : A) : (keyFor plain tables value).2.Valid := by
  cases h : plain value
  · simpa [keyFor, h, Tables.Valid] using
      (And.intro valid.1 (issue_exact valid.2 value))
  · simpa [keyFor, h, Tables.Valid] using
      (And.intro (issue_exact valid.1 value) valid.2)

/-- Repeated same calls hit across routes; different exact values do
not become a hit even across overlapping numerical handle ranges. -/
theorem keyFor_exact {A : Type} [DecidableEq A] (plain : A → Bool) (tables : Tables A)
    (valid : tables.Valid) (left right : A) :
    (keyFor plain tables left).1 = (keyFor plain (keyFor plain tables left).2 right).1 ↔
      left = right := by
  cases hl : plain left <;> cases hr : plain right
  · simpa [keyFor, hl, hr] using consecutive_issue tables.planner valid.2 left right
  · simp [keyFor, hl, hr]
    intro same
    simp_all
  · simp [keyFor, hl, hr]
    intro same
    simp_all
  · simpa [keyFor, hl, hr] using consecutive_issue tables.native valid.1 left right

private theorem issue_extends {A : Type} [DecidableEq A] (b : Book A) (v : A) :
    b.slots <+: (issue b v).2.slots := by
  apply List.prefix_iff_exists_append_eq.mpr
  cases h : b.aliasFor v with
  | none => exact ⟨[some v], by simp [issue, h]⟩
  | some _ => exact ⟨[], by simp [issue, h]⟩

theorem keyFor_extends_both {A : Type} [DecidableEq A] (plain : A → Bool)
    (tables : Tables A) (value : A) :
    tables.native.slots <+: (keyFor plain tables value).2.native.slots ∧
      tables.planner.slots <+: (keyFor plain tables value).2.planner.slots := by
  cases h : plain value
  · refine ⟨?_, ?_⟩
    · simp [keyFor, h]
    · simpa [keyFor, h] using issue_extends tables.planner value
  · refine ⟨?_, ?_⟩
    · simpa [keyFor, h] using issue_extends tables.native value
    · simp [keyFor, h]

def register {A : Type} [DecidableEq A] (plain : A → Bool) (extra : List A)
    (tables : Tables A) : Tables A :=
  extra.foldl (fun t v => (keyFor plain t v).2) tables

theorem register_extends_both {A : Type} [DecidableEq A] (plain : A → Bool)
    (extra : List A) (tables : Tables A) (valid : tables.Valid) :
    (register plain extra tables).Valid ∧
      tables.native.slots <+: (register plain extra tables).native.slots ∧
      tables.planner.slots <+: (register plain extra tables).planner.slots := by
  induction extra generalizing tables with
  | nil => exact ⟨valid, List.prefix_rfl, List.prefix_rfl⟩
  | cons next extra ih =>
    obtain ⟨n, p⟩ := keyFor_extends_both plain tables next
    obtain ⟨later, nn, pp⟩ := ih (keyFor plain tables next).2
      (keyFor_valid plain tables valid next)
    exact ⟨later, n.trans nn, p.trans pp⟩

private theorem issue_stays {A : Type} [DecidableEq A] (before after : Book A)
    (v : A) (valid : Exact before) (later : Exact after)
    (prefixHeld : (issue before v).2.slots <+: after.slots) :
    (issue after v).1 = (issue before v).1 := by
  have seen := (issue_exact valid v v (issue before v).1).mpr (issue_reads valid v)
  have next := alias_survives_extension (issue_exact valid v) later prefixHeld seen
  simp [issue, next]

/-- Intervening demands can extend either book. They cannot change the
named call, so the two suppliers still find the same earlier entry. -/
theorem call_hit_after_intervening_demands {A : Type} [DecidableEq A]
    (plain : A → Bool) (tables : Tables A) (valid : tables.Valid) (seed : A) (extra : List A) :
    let first := keyFor plain tables seed
    (keyFor plain (register plain extra first.2) seed).1 = first.1 := by
  obtain ⟨later, n, p⟩ := register_extends_both plain extra (keyFor plain tables seed).2
    (keyFor_valid plain tables valid seed)
  cases h : plain seed
  · have prefixHeld : (issue tables.planner seed).2.slots <+:
        (register plain extra (keyFor plain tables seed).2).planner.slots := by
      simpa only [keyFor, h, Bool.false_eq_true, ite_false] using p
    have same := issue_stays tables.planner _ seed valid.2 later.2 prefixHeld
    simpa [keyFor, h] using congrArg Key.planner same
  · have prefixHeld : (issue tables.native seed).2.slots <+:
        (register plain extra (keyFor plain tables seed).2).native.slots := by
      simpa only [keyFor, h, ite_true] using n
    have same := issue_stays tables.native _ seed valid.1 later.1 prefixHeld
    simpa [keyFor, h] using congrArg Key.native same

/-- Applying the exact admission to framed structural values does not
give a different key to a borrowed parent and an owned value. -/
theorem assembled_key_exact {heap : Heap} {values kids : List Tree}
    (layout : Layout heap values) (tag : BinString) (ports : List Nat)
    (gathered : gather values ports = some kids) (live : Scope)
    (plain : BinString → Bool) (tables : Tables BinString) (valid : tables.Valid)
    (owned : Tree) :
    let first := (observe live (values ++ [.node tag kids]) (.loan live heap.length)).map encode
    ∃ call, first = some call ∧
      ((keyFor plain tables call).1 =
        (keyFor plain (keyFor plain tables call).2 (encode owned)).1 ↔
        (.node tag kids : Tree) = owned) := by
  obtain ⟨_, actual, _⟩ := assemble_exact layout tag ports gathered
  refine ⟨encode (.node tag kids), by simp [observe, actual], ?_⟩
  rw [keyFor_exact plain tables valid]
  exact ⟨fun h => encode_injective h, congrArg encode⟩

/-- A coarser matching observation cannot replace the exact table key.
The return operation can still observe the different numeric spellings. -/
theorem he_matching_is_not_key_identity :
    let a := StoredDialectComparison.Leaf.small 0
    let b := StoredDialectComparison.Leaf.floatBits
      Mettapedia.Machines.AdmissionRewriting.Binary64Order.negZeroBits
    StoredDialectComparison.test .heExact (fun _ => 0) (.const a) (.const b) = true ∧
      a ≠ b := by decide +kernel

theorem one_physical_zero_does_not_merge_two_namespaces :
    let a := StoredDialectComparison.Leaf.small 0
    let b := StoredDialectComparison.Leaf.floatBits
      Mettapedia.Machines.AdmissionRewriting.Binary64Order.negZeroBits
    let admits : StoredDialectComparison.Leaf → Bool := fun leaf => leaf == a
    let books : Tables StoredDialectComparison.Leaf := ⟨empty, empty⟩
    let first := keyFor admits books a
    first.1 = .native 0 ∧ (keyFor admits first.2 b).1 = .planner 0 := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NativeAssemblyKeys
