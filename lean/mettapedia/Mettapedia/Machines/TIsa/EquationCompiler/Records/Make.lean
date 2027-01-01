module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Open

/-!
# Allocating one record

Construction writes a zero for the host, then the length and each
field once in a previously unused interval. The term word points to
the length, so the host can use the preceding word as a cache. Only the returned heap publishes its
new extent. An unencodable integer or an unsuccessful reservation
gives no new term word to its continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

variable {h g : Heap} {p q n : Nat} {xs : List Payload}

def emptyHeap : Heap := ⟨fun _ => 0,∅,0,by decide⟩

/-- Occupied intervals are complete, distinct and do not overlap. -/
structure Layout (h : Heap) : Prop where
  written : ∀ p ∈ h.starts, ∃ n, Row h p n
  host : ∀ p ∈ h.starts, 0 < p
  apart : ∀ {p q m n}, Row h p m → Row h q n → p < q → p + 1 + m < q

theorem layout_empty : Layout emptyHeap := by
  constructor
  · simp [emptyHeap]
  · simp [emptyHeap]
  · intro p q m n a
    have := a.start
    simp [emptyHeap] at this

def append (h : Heap) (parts : Fin n → Word)
    (room : h.used + 2 + n < 2^61) : Heap where
  cells i :=
    if i = h.used then 0
    else if i = h.used + 1 then BitVec.ofNat 64 n
    else if inside : h.used + 1 < i ∧ i < h.used + 2 + n then
      parts ⟨i - (h.used+2),by omega⟩
    else h.cells i
  starts := insert (h.used + 1) h.starts
  used := h.used + 2 + n
  fits := room

variable {parts : Fin n → Word} {room : h.used + 2 + n < 2^61}

theorem append_extends : Extends h (append h parts room) := by
  refine ⟨by simp [append];omega,Finset.subset_insert ..,?_⟩
  intro i before
  simp only [append,ite_eq_right (Nat.ne_of_lt before),ite_eq_right (show i ≠ h.used + 1 by omega),
    dite_eq_right (show ¬(h.used + 1 < i ∧ i < h.used + 2 + n) by omega)]

theorem append_header : Row (append h parts room) (h.used+1) n :=
  ⟨Finset.mem_insert_self ..,le_rfl,by simp [append]⟩

theorem host_empty : (append h parts room).cells h.used = 0 := by simp [append]

theorem append_field (i : Fin n) : field (append h parts room) (h.used+1) i.val = parts i := by
  have inside : h.used + 1 < h.used + 1 + 1 + i.val ∧ h.used + 1 + 1 + i.val < h.used + 2 + n := by omega
  simp only [field,append,ite_eq_right (show h.used+1+1+i.val ≠ h.used by omega),
    ite_eq_right (Nat.ne_of_gt inside.1),dite_eq_left inside]
  congr 1
  exact Fin.ext (by simp)

theorem append_after (i : Nat) (later : h.used + 2 + n ≤ i) :
    (append h parts room).cells i = h.cells i := by
  simp only [append,ite_eq_right (show i ≠ h.used by omega),ite_eq_right (show i ≠ h.used + 1 by omega),
    dite_eq_right (show ¬(h.used + 1 < i ∧ i < h.used + 2 + n) by omega)]

theorem Layout.add (well : Layout h) : Layout (append h parts room) := by
  constructor
  · intro p mem
    rcases Finset.mem_insert.mp mem with rfl|prior
    · exact ⟨_,append_header⟩
    obtain ⟨k,saved⟩ := well.written _ prior
    exact ⟨_,saved.later append_extends⟩
  · intro p mem
    rcases Finset.mem_insert.mp mem with rfl|prior
    · exact Nat.succ_pos _
    · exact well.host p prior
  · intro p q m k left right lt
    have next : q ≤ h.used+1 := by
      rcases Finset.mem_insert.mp right.start with rfl|old
      · exact le_rfl
      obtain ⟨_,row⟩ := well.written _ old
      have := row.whole
      omega
    obtain ⟨width,older⟩ := well.written p
      ((Finset.mem_insert.mp left.start).resolve_left (by omega))
    have same := left.unique (older.later append_extends)
    subst width
    rcases Finset.mem_insert.mp right.start with rfl|old
    · exact Nat.lt_succ_of_le older.whole
    obtain ⟨_,newer⟩ := well.written _ old
    exact well.apart older newer lt

def make (limit : Nat) (h : Heap) (parts : Fin n → Word) : Option (Word × Heap) :=
  if available : h.used + 2 + n ≤ limit ∧ h.used + 2 + n < 2^61 then
    some (ptr (h.used+1),append h parts available.2)
  else none

theorem make_none (limit : Nat) (fits : limit < 2^61) :
    make limit h parts = none ↔ limit < h.used + 2 + n := by
  unfold make
  split
  · simp;omega
  · simp;omega

theorem make_ok (limit : Nat) (args : Fin xs.length → Word) (well : Layout h)
    (roots : ∀ i, Holds h (args i) (xs.get i))
    (fits : limit < 2^61) (size : h.used + 2 + xs.length ≤ limit) :
    ∃ g, make limit h args = some (ptr (h.used+1),g) ∧ Layout g ∧ Extends h g ∧
      g.used = h.used + 2 + xs.length ∧ Holds g (ptr (h.used+1)) (.tuple xs) := by
  let enough := size.trans_lt fits
  refine ⟨append h args enough,?_,well.add,append_extends,rfl,.tuple append_header ?_⟩
  · rw [make,dite_eq_left ⟨size,enough⟩]
  · intro i
    rw [append_field]
    exact (roots i).later append_extends

/-- Whole-register arithmetic has one bit more than numeric payloads. -/
def pack (w : Word) : Option Word :=
  let v := BitVec.ofInt 63 w.toInt
  if v.signExtend 64 = w then some (Literal.integer v).word else none

theorem pack_ok (w : Word) : (pack w).isSome ↔ encodable w.toInt := by
  simp only [pack]
  split
  · rename_i eq
    exact iff_of_true rfl ((encodable_iff _).mpr ⟨_,(signed_value _).symm.trans
      (congrArg BitVec.toInt eq)⟩)
  · rename_i fail
    refine iff_of_false (by decide) (fun range => fail ?_)
    apply BitVec.toInt_inj.mp
    rw [signed_value,BitVec.toInt_ofInt_eq_self (by decide) range.1 range.2]

end Mettapedia.Machines.TIsa.EquationCompiler.Records
