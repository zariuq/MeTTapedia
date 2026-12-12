module

public import Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness

/-! The structural producers consumed by Megalodon's WF_VAR, TY_DB and HYP.
Digits encode 2n+1 and 2n+2, so every finite constructor tree is canonical.
Successor and strict order have no host premises. List cells are proposals:
the matching constructor and earlier certified premises determine the answer.
The two list instances are compared with the guest's own unary judgments. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonIndexEvidence
open Mettapedia.Languages.Megalodon.RuleModuleBindings (Tp Tm UNat NatCmp natCmp_iff cmpOfOrdering_compare)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness (TpPoly)

inductive Num where
  | zero
  | digit (upper : Bool) (rest : Num)
  deriving DecidableEq, Repr

def Num.value : Num → Nat
  | .zero => 0
  | .digit d a => 2*a.value + (if d then 2 else 1)

def Num.next : Num → Num
  | .zero => .digit false .zero
  | .digit false a => .digit true a
  | .digit true a => .digit false a.next

theorem Num.value_next (a : Num) : a.next.value = a.value + 1 := by
  induction a with
  | zero => rfl
  | digit d a ih =>
    cases d <;> simp [Num.next,Num.value,ih]
    omega

theorem Num.value_injective : Function.Injective Num.value := by
  intro a
  induction a with
  | zero =>
    intro b eq
    cases b with
    | zero => rfl
    | digit d b => cases d <;> simp [Num.value] at eq
  | digit d a ih =>
    intro b eq
    cases b with
    | zero => cases d <;> simp [Num.value] at eq
    | digit e b =>
      cases d <;> cases e <;> simp [Num.value] at eq <;> first | exact congrArg _ (ih (by omega)) | omega

def Num.encode : Nat → Num
  | 0 => .zero
  | n+1 => (encode n).next

theorem Num.value_encode (n : Nat) : (Num.encode n).value = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Num.encode,Num.value_next,ih]

inductive Successor : Num → Num → Prop where
  | seed : Successor .zero (.digit false .zero)
  | low {a b} : Successor a b → Successor (.digit false a) (.digit true a)
  | high {a b} : Successor a b → Successor (.digit true a) (.digit false b)

theorem successor_next (a : Num) : Successor a a.next := by
  induction a with
  | zero => exact .seed
  | digit d a ih => cases d <;> first | exact .low ih | exact .high ih

theorem successor_iff {a b : Num} : Successor a b ↔ b.value = a.value+1 := by
  constructor
  · intro h
    induction h with
    | seed => rfl
    | low _ ih => simp [Num.value]
    | high _ ih => simp [Num.value,ih]; omega
  · intro eq
    have same : a.next = b := Num.value_injective (a.value_next.trans eq.symm)
    exact same ▸ successor_next a

inductive Less : Num → Num → Prop where
  | zero (d : Bool) {a b} : Successor a b → Less .zero (.digit d a)
  | adjacent {a} : Successor (.digit false a) (.digit true a) → Less (.digit false a) (.digit true a)
  | lift (d e : Bool) {a b} : Less a b → Less (.digit d a) (.digit e b)

theorem less_iff {a b : Num} : Less a b ↔ a.value < b.value := by
  constructor
  · intro h
    induction h with
    | zero d _ => cases d <;> simp [Num.value]
    | adjacent h => have := successor_iff.mp h; omega
    | lift d e _ ih => cases d <;> cases e <;> simp [Num.value] <;> omega
  · induction a generalizing b with
    | zero =>
      cases b with
      | zero => intro h; exact (Nat.lt_irrefl _ h).elim
      | digit e b => exact fun _ => .zero e (successor_next b)
    | digit d a ih =>
      cases b with
      | zero => simp [Num.value]
      | digit e b =>
        intro h
        by_cases small : a.value < b.value
        · exact .lift d e (ih small)
        · cases d <;> cases e <;> simp [Num.value] at h <;> try omega
          obtain rfl : a = b := Num.value_injective (by omega)
          exact .adjacent (successor_next (.digit false a))

theorem less_guest_iff (a b : Num) :
    Less a b ↔ NatCmp (UNat.ofNat a.value) (UNat.ofNat b.value) .lt := by
  rw [less_iff,natCmp_iff,UNat.toNat_ofNat,UNat.toNat_ofNat,cmpOfOrdering_compare]
  by_cases lt : a.value < b.value
  · simp [lt]
  · by_cases eq : a.value = b.value <;> simp [lt,eq]

inductive Lookup {α : Type} : List α → Num → α → Prop where
  | head (x xs) : Lookup (x :: xs) .zero x
  | tail {xs i y j} (x) : Lookup xs i y → Successor i j → Lookup (x :: xs) j y

theorem lookup_iff {α : Type} {xs : List α} {i : Num} {y : α} :
    Lookup xs i y ↔ xs[i.value]? = some y := by
  constructor
  · intro h
    induction h with
    | head => rfl
    | tail _ _ s ih => simpa [successor_iff.mp s] using ih
  · induction xs generalizing i with
    | nil => simp
    | cons x xs ih =>
      cases ix : i.value with
      | zero =>
        intro q
        obtain rfl : i = Num.zero := Num.value_injective ix
        cases q
        exact .head _ _
      | succ n =>
        intro q
        have prev := Num.value_encode n
        apply Lookup.tail (i := Num.encode n) x
        · apply ih
          simpa [prev] using q
        · exact successor_iff.mpr (ix.trans (by rw [prev]))

def types : TpList → List Tp
  | .nil => []
  | .cons x xs => x :: types xs

def terms : TmList → List Tm
  | .nil => []
  | .cons x xs => x :: terms xs

theorem lookup_types_iff (xs : TpList) (i : Num) (y : Tp) :
    Lookup (types xs) i y ↔ TpsNth xs (UNat.ofNat i.value) y := by
  rw [lookup_iff,tpsNth_iff,UNat.toNat_ofNat]
  suffices h : ∀ n, (types xs)[n]? = tpsNthFn xs n by rw [h]
  induction xs with
  | nil => intro n; rfl
  | cons x xs ih => intro n; cases n <;> simp [types,tpsNthFn,ih]

theorem lookup_terms_iff (xs : TmList) (i : Num) (y : Tm) :
    Lookup (terms xs) i y ↔ TmsNth xs (UNat.ofNat i.value) y := by
  rw [lookup_iff,tmsNth_iff,UNat.toNat_ofNat]
  suffices h : ∀ n, (terms xs)[n]? = tmsNthFn xs n by rw [h]
  induction xs with
  | nil => intro n; rfl
  | cons x xs ih => intro n; cases n <;> simp [terms,tmsNthFn,ih]

/-- The sealed polymorphic parameter producers. The zero producer can read a
formation at any depth. The declaration itself also reads formation at the
exact requested depth. -/
inductive Wrap (body : Tp) : Num → Tp → Prop where
  | start {d} : TpPlain d body .t → Wrap body .zero body
  | step {i j r} : Wrap body i r → Successor i j → Wrap body j (.all r)

def quantify : Nat → Tp → Tp
  | 0, t => t
  | n+1, t => .all (quantify n t)

theorem wrapped_type {body r : Tp} {i : Num} (h : Wrap body i r) : r = quantify i.value body := by
  induction h with
  | start _ => rfl
  | step _ succ ih => simp [successor_iff.mp succ, quantify, ih]

theorem wrap_iff {body r : Tp} {i : Num} {d : UNat} (formed : TpPlain d body .t) :
    Wrap body i r ↔ r = quantify i.value body := by
  refine ⟨wrapped_type, ?_⟩
  rintro rfl
  have build (n : Nat) : Wrap body (Num.encode n) (quantify n body) := by
    induction n with
    | zero => exact .start formed
    | succ n ih => exact .step ih (successor_next _)
  have canonical : Num.encode i.value = i := Num.value_injective (Num.value_encode _)
  have cert := build i.value
  rw [canonical] at cert
  exact cert

private theorem quantified_formed (level offset : Nat) (body : Tp)
    (formed : TpPlain (UNat.ofNat (offset+level)) body .t) :
    TpPoly (UNat.ofNat offset) (quantify level body) .t := by
  induction level generalizing offset with
  | zero =>
    simp only [Nat.add_zero] at formed
    cases body with
    | var => exact .var formed
    | prop => exact .prop
    | base => exact .base
    | arr => exact .arr formed
    | all => cases formed
  | succ n ih =>
    apply TpPoly.all
    apply ih (offset+1)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using formed

theorem declared_type_formed {body r : Tp} {i : Num}
    (formed : TpPlain (UNat.ofNat i.value) body .t) (cert : Wrap body i r) :
    TpPoly .z r .t := by
  rw [wrapped_type cert]
  exact quantified_formed i.value 0 body (by simpa using formed)

example : ¬ Wrap Tp.prop (.digit true .zero) (.all .prop) := by
  intro h; cases wrapped_type h

example : Lookup [7,9,7] (.digit false .zero) 9 := lookup_iff.mpr rfl
example : ¬ Lookup [7,9,7] (.digit false .zero) 7 := by rw [lookup_iff]; decide

end Mettapedia.Logic.TierZero.Adequacy.MegalodonIndexEvidence
