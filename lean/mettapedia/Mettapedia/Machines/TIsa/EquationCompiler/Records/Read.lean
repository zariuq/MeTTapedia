module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Heap
public import Mettapedia.Machines.TIsa.EquationCompiler.WordSpan

/-!
# Shape tests and field loads

A tag test guards the length read. Success of the length test guards
every statically requested field. Part zero is the length. Part one
is the head when there is a head. No predicate here compares the
contents of two compound terms by their different addresses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

open WordExecution

def part (h : Heap) (w : Word) (i : Nat) : Option Word :=
  let atWord := (index w + BitVec.ofNat 64 i).toNat
  if atWord < h.used then some (h.cells atWord) else none

inductive Shape where
  | is (a : Literal)
  | tuple (n : Nat)

def test (h : Heap) (w : Word) : Shape → Option Bool
  | .is a => some (w == a.word)
  | .tuple n =>
    if tag w = 3 then (part h w 0).map (· == BitVec.ofNat 64 n) else some false

def Shape.Fits : Shape → Prop
  | .is a => a.word.toNat < 2^64
  | .tuple n => n < 2^64

def agrees : Payload → Shape → Bool
  | .atom a, .is b => decide (a = b)
  | .tuple xs, .tuple n => xs.length == n
  | _, _ => false

def Payload.number : Payload → Option Int
  | .atom (.integer x) => some x.toInt
  | _ => none

variable {h : Heap} {w : Word} {x : Payload} {p n i : Nat}

theorem Row.part (row : Row h p n) (le : i ≤ n) :
    Records.part h (ptr p) i = some (h.cells (p+i)) := by
  have := row.whole
  have := h.fits
  simp only [Records.part,ptr_add row.base (show p+i < 2^64 by omega),ite_eq_left
    (show p+i < h.used by omega)]

theorem Row.header (row : Row h p n) :
    Records.part h (ptr p) 0 = some (BitVec.ofNat 64 n) := by
  rw [row.part (Nat.zero_le n),Nat.add_zero,row.length]

theorem Row.child (row : Row h p n) (i : Fin n) :
    Records.part h (ptr p) (i.val+1) = some (field h p i.val) := by
  rw [row.part i.isLt,field,show p + (i.val+1) = p + 1 + i.val by omega]

theorem Holds.count (encoded : Holds h w x) :
    (counted w).map BitVec.toInt = x.number := by
  cases encoded with
  | atom a =>
    cases a with
    | integer x => exact integer_roundtrip x
    | name n => rw [count_name];rfl
    | truth b => rw [count_truth];rfl
  | foreign slot => rw [foreign_count];rfl
  | @tuple p _ _ _ => rw [(ptr_kind p).2];rfl

theorem Holds.test_eq (encoded : Holds h w x) (q : Shape) (valid : q.Fits) :
    test h w q = some (agrees x q) := by
  cases q with
  | «is» a =>
    cases encoded with
    | foreign slot => simp [test,agrees,foreign_not_literal slot a]
    | atom b =>
      by_cases eq : b = a
      · subst b; simp [test,agrees]
      · simp [test,agrees,eq,show b.word ≠ a.word from mt word_inj.mp eq]
    | tuple row _ => simp [test,agrees,Ne.symm (no_ptr a _)]
  | tuple n =>
    cases encoded with
    | foreign slot => rw [test,foreign_tag,ite_eq_right (by decide)];rfl
    | atom a => rw [test,ite_eq_right (native a).1]; rfl
    | @tuple p xs row _ =>
      have fit : n < 2^64 := valid
      have value : BitVec.ofNat 64 xs.length = BitVec.ofNat 64 n ↔ xs.length = n := by
        rw [← BitVec.toNat_inj]
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := row.width;omega),
          Nat.mod_eq_of_lt fit]
      rw [test,ite_eq_left (ptr_kind p).1,row.header,Option.map_some,agrees]
      by_cases eq : xs.length = n
      · rw [eq];simp
      · simp [eq,mt value.mp eq]

theorem Holds.seen {n : Nat} (encoded : Holds h w x) (fit : n < 2^64)
    (yes : test h w (.tuple n) = some true) :
    ∃ p xs, x = .tuple xs ∧ xs.length = n ∧ w = ptr p ∧ Row h p n ∧
      ∀ i : Fin xs.length, Holds h (field h p i.val) (xs.get i) := by
  rw [encoded.test_eq (.tuple n) fit] at yes
  cases encoded with
  | atom | foreign => simp [agrees] at yes
  | @tuple p xs row all =>
    have len : xs.length = n := by simpa [agrees] using yes
    subst n
    exact ⟨_,_,rfl,rfl,rfl,row,all⟩

theorem Holds.read {n : Nat} (encoded : Holds h w x) (fit : n < 2^64)
    (yes : test h w (.tuple n) = some true) (i : Fin n) :
    ∃ xs v, x = .tuple xs ∧ part h w (i.val + 1) = some v ∧
      ∃ y, xs[i.val]? = some y ∧ Holds h v y := by
  obtain ⟨p,xs,rfl,rfl,rfl,row,all⟩ := encoded.seen fit yes
  exact ⟨xs,_,rfl,row.child i,xs.get i,List.getElem?_eq_getElem i.isLt,all i⟩

theorem Holds.access {cap : Capability} {limit n : Nat}
    (encoded : Holds h w x) (fit : n < 2^64)
    (yes : test h w (.tuple n) = some true)
    (region : WordSpan.RegionFits cap limit) (space : h.used ≤ limit)
    (small : 8*(n+1) ≤ 2^31) :
    let start := (index w).toNat
    WordSpan.form cap start (n+1) = some (WordSpan.addr cap start) ∧
      ∀ i ≤ n, Access cap (WordSpan.pointer cap start) (WordSpan.offset i)
        8 (WordSpan.addr cap (start+i)) := by
  obtain ⟨p,xs,_,_,rfl,row,_⟩ := encoded.seen fit yes
  have endOk := row.whole.trans space
  have formed := (WordSpan.form_iff region small (base := p)).mpr (by omega)
  simp only [ptr_index row.base]
  exact ⟨formed,(WordSpan.one_check region small).mp formed⟩

end Mettapedia.Machines.TIsa.EquationCompiler.Records
