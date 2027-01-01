module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Tags

/-!
# Reading a finite graph of immutable records

A payload describes ground data. Continuations and the scoped language
in which the data occur remain separate. The set of starts is a
mathematical witness for record boundaries. It is not a run-time
bitmap. No expression may be read from its tag alone.

The representation is inductive in the reachable payload. Two
references can share a record. No address order is imposed on the
graph, so a copying collector may choose either traversal order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

inductive Payload where
  | atom (a : Literal)
  | foreign (slot : BitVec 61)
  | tuple (parts : List Payload)

structure Heap where
  cells : Nat → Word
  starts : Finset Nat
  used : Nat
  fits : used < 2^61

structure Row (h : Heap) (p n : Nat) : Prop where
  start : p ∈ h.starts
  whole : p + 1 + n ≤ h.used
  length : h.cells p = BitVec.ofNat 64 n

def field (h : Heap) (p i : Nat) := h.cells (p + 1 + i)

/-- The constructor takes all child occurrences, including repeated
references to one and the same record. -/
inductive Holds (h : Heap) : Word → Payload → Prop where
  | atom (a : Literal) : Holds h a.word (.atom a)
  | foreign (slot : BitVec 61) : Holds h (foreignWord slot) (.foreign slot)
  | tuple {p : Nat} {xs : List Payload} : Row h p xs.length →
      (∀ i : Fin xs.length, Holds h (field h p i.val) (xs.get i)) →
      Holds h (ptr p) (.tuple xs)

variable {h g : Heap} {p q n m : Nat} {x y : Payload} {w : Word} {a : Literal}

theorem Row.base (row : Row h p n) : p < 2^61 := by
  have := row.whole
  have := h.fits
  omega

theorem Row.width (row : Row h p n) : n < 2^61 := by
  have := row.whole
  have := h.fits
  omega

theorem Row.size (r : Row h p n) : (h.cells p).toNat = n := by
  rw [r.length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := r.width;omega)]

theorem Row.unique (r : Row h p n) (s : Row h p m) : n = m := r.size.symm.trans s.size

theorem Row.at_ptr (r : Row h p n) (s : Row h q m) (eq : ptr p = ptr q) :
    p = q ∧ n = m := by
  have same := ptr_inj r.base s.base eq
  subst q
  exact ⟨rfl,r.unique s⟩

theorem no_ptr (a : Literal) (p : Nat) : a.word ≠ ptr p := by
  intro eq
  exact (native a).1 ((congrArg tag eq).trans (ptr_kind p).1)

theorem atom_iff : Holds h w (.atom a) ↔ w = a.word := by
  constructor
  · intro hv;cases hv;rfl
  · rintro rfl;exact .atom _

theorem foreign_iff {slot : BitVec 61} :
    Holds h w (.foreign slot) ↔ w = foreignWord slot := by
  constructor
  · intro hv;cases hv;rfl
  · rintro rfl;exact .foreign _

theorem tuple_iff {xs : List Payload} :
    Holds h w (.tuple xs) ↔ ∃ p, w = ptr p ∧ Row h p xs.length ∧
      ∀ i : Fin xs.length, Holds h (field h p i.val) (xs.get i) := by
  constructor
  · intro hv
    cases hv with
    | tuple row all => exact ⟨_,rfl,row,all⟩
  · rintro ⟨p,rfl,row,all⟩;exact .tuple row all

theorem Holds.unique (left : Holds h w x) (right : Holds h w y) : x = y := by
  induction left generalizing y with
  | atom a =>
    cases y with
    | foreign b => exact (foreign_not_literal b a (foreign_iff.mp right).symm).elim
    | atom b => exact congrArg Payload.atom (word_inj.mp (atom_iff.mp right))
    | tuple ys =>
      obtain ⟨_,eq,_⟩ := tuple_iff.mp right
      exact (no_ptr _ _ eq).elim
  | foreign a =>
    cases y with
    | foreign b => exact congrArg Payload.foreign (foreign_inj (foreign_iff.mp right))
    | atom b => exact (foreign_not_literal a b (atom_iff.mp right)).elim
    | tuple ys =>
      obtain ⟨_,eq,_⟩ := tuple_iff.mp right
      exact (foreign_not_ptr _ _ eq).elim
  | @tuple p xs row _ ih =>
    cases y with
    | foreign b => exact (foreign_not_ptr b _ (foreign_iff.mp right).symm).elim
    | atom b => exact (no_ptr _ _ (atom_iff.mp right).symm).elim
    | tuple ys =>
      obtain ⟨q,eq,other,all⟩ := tuple_iff.mp right
      obtain ⟨rfl,len⟩ := row.at_ptr other eq
      refine congrArg Payload.tuple (List.ext_getElem len ?_)
      intro i hi hj
      exact ih ⟨i,hi⟩ (all ⟨i,hj⟩)

/-- The exact observation that can be implemented by direct word equality. -/
theorem Holds.literal (encoded : Holds h w x) (a : Literal) :
    w = a.word ↔ x = .atom a := by
  constructor
  · rintro rfl; exact encoded.unique (.atom a)
  · rintro rfl; exact atom_iff.mp encoded

theorem Holds.foreign_tag_iff (encoded : Holds h w x) :
    tag w = 7 ↔ ∃ slot, x = .foreign slot := by
  cases encoded with
  | atom a => exact iff_of_false (native a).2 (by simp)
  | foreign slot => exact iff_of_true (foreign_tag slot) ⟨_,rfl⟩
  | @tuple p _ _ _ => rw [(ptr_kind p).1];simp

/-- An extension preserves the old bytes and their record boundaries. -/
structure Extends (h g : Heap) : Prop where
  extent : h.used ≤ g.used
  starts : h.starts ⊆ g.starts
  same : ∀ i < h.used, g.cells i = h.cells i

theorem Extends.refl (h : Heap) : Extends h h := ⟨le_rfl,Finset.Subset.refl _,fun _ _ => rfl⟩

theorem Extends.trans {k : Heap} (a : Extends h g) (b : Extends g k) : Extends h k :=
  ⟨a.extent.trans b.extent,fun _ mem => b.starts (a.starts mem),
   fun i hi => (b.same i (hi.trans_le a.extent)).trans (a.same i hi)⟩

theorem Row.later (row : Row h p n) (kept : Extends h g) : Row g p n := by
  have := row.whole
  exact ⟨kept.starts row.start,row.whole.trans kept.extent,
    (kept.same _ (by omega)).trans row.length⟩

theorem Holds.later (encoded : Holds h w x) (kept : Extends h g) : Holds g w x := by
  induction encoded with
  | atom => exact .atom _
  | foreign => exact .foreign _
  | tuple row _ ih =>
    refine .tuple (row.later kept) (fun i => ?_)
    rw [field,kept.same _ (by have := row.whole; omega)]
    exact ih i

end Mettapedia.Machines.TIsa.EquationCompiler.Records
