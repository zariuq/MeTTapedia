module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenOriginRelocation
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication

/-!
# An observed opening word is not an occurrence receipt

This canary moves only a fact. The two pending alternatives still have
identical bodies and ordered caller bindings, and the same scope numbers.
They do not have the same raw public locations. The native trace control
checks the corresponding observation independently.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenOriginRelocation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Equation)
open PeTTaOpenEquationOrigins (View Location Opening select)
open PeTTaOpenEquationPublication (Packet)

/-- Relocate a packet across two entry presentations. This operation
is not part of resuming a retained old entry. -/
def relocatePacket (move : Location → Location) (p : Packet) : Packet :=
  {p with first := opening move p.first, tail := p.tail.map (opening move)}

theorem relocation_receipt (move : Location → Location) (p : Packet) :
    (relocatePacket move p).receipt = p.receipt ↔
      move p.first.occurrence.location = p.first.occurrence.location := by
  constructor
  · intro same
    have first := (PeTTaOpenEquationPublication.receipt_exact.mp same).2
    exact congrArg (fun o : Opening => o.occurrence.location) first
  · intro same
    have first : opening move p.first = p.first := by
      cases h : p.first with
      | mk at_ use env =>
        cases at_ with
        | mk loc schema =>
          change move p.first.occurrence.location = p.first.occurrence.location at same
          simp only [h] at same
          simp [opening,occurrence,same]
    exact PeTTaOpenEquationPublication.receipt_exact.mpr
      ⟨by simp [relocatePacket,Packet.cite,first],first⟩

theorem inserted_fact_changes_receipt (p : Packet) (start count i : Nat)
    (location : p.first.occurrence.location = .stored i) (past : start ≤ i) (nonempty : 0 < count) :
    (relocatePacket (pad start count) p).receipt ≠ p.receipt := by
  rw [ne_eq,relocation_receipt,location,pad,ite_eq_left past]
  intro shifted
  have wrong := Location.stored.inj shifted
  omega

/-- For an opening after the insertion point, each padding length
really does require a distinct original receipt. -/
theorem receipt_family (p : Packet) (start slot : Nat)
    (which : p.first.occurrence.location = .stored slot) (past : start ≤ slot) :
    Function.Injective (fun n : Nat => (relocatePacket (pad start n) p).receipt) := by
  intro i j repeated
  have original := (PeTTaOpenEquationPublication.receipt_exact.mp repeated).2
  have location := congrArg (fun o : Opening => o.occurrence.location) original
  change pad start i p.first.occurrence.location = pad start j p.first.occurrence.location at location
  rw [which,pad,pad,ite_eq_left past,ite_eq_left past] at location
  exact Nat.add_left_cancel (Location.stored.inj location)

/-- A finite token alphabet that can authenticate the `n` padded
entry views must have at least `n` distinguishable values.
This is a fixed-alphabet bound, not a byte-cost model. -/
theorem receipt_alphabet_lower_bound {A : Type} [Fintype A] (p : Packet) (start slot n : Nat)
    (which : p.first.occurrence.location = .stored slot) (past : start ≤ slot)
    (token : Fin n → A)
    (receipt : A → Mettapedia.Algorithms.Compression.FramedTree.Tree)
    (sound : ∀ i, receipt (token i) = (relocatePacket (pad start i.val) p).receipt) :
    n ≤ Fintype.card A := by
  have distinct : Function.Injective token := by
    intro i j eq
    apply Fin.ext
    apply receipt_family p start slot which past
    exact (sound i).symm.trans ((congrArg receipt eq).trans (sound j))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective token distinct

namespace Controls

def row (label : String) : Equation :=
  ⟨"observe",[.symbol label,.var "n"],.var "n"⟩

def missed : Equation := ⟨"observe",[.symbol "elsewhere",.symbol "no"],.symbol "unused"⟩
def declarations := [missed.toAtom,(row "left").toAtom,(row "right").toAtom,(row "right").toAtom]
def factual : Atom := .expression [.symbol "origin-pad",.symbol "untouched"]
def input : List Atom := [.var "out#1",.symbol "payload"]

def before := select [] input 4 ((⟨[factual]++declarations,[]⟩ : View).candidates "observe" 2)
def after := select [] input 4 ((⟨declarations++[factual],[]⟩ : View).candidates "observe" 2)
def controls (xs : Option (List Opening)) := xs.map (List.map Opening.control)
def slots (xs : Option (List Opening)) := xs.map (List.map (·.occurrence.location))

private theorem noEquation : ∀ a ∈ [factual], PeTTaPresentation.readEquation a = none := by
  intro a present
  obtain rfl : a=factual := by simpa using present
  rfl

theorem same_control_word : controls before = controls after := by
  have a := insertion_keeps_controls [] [factual] declarations [] noEquation [] "observe" input 4
  have b := insertion_keeps_controls declarations [factual] [] [] noEquation [] "observe" input 4
  simpa [controls,before,after,input] using a.trans b.symm

theorem different_origins :
    slots before = some [.stored 2,.stored 3,.stored 4] ∧
    slots after = some [.stored 1,.stored 2,.stored 3] := by
  decide +kernel

/-- No function of the completed control word alone can recover
the exact origins in both legal entry presentations. -/
theorem cannot_recover_original_slots
    (recover : Option (List Unifying.Control) → Option (List Location))
    (first : recover (controls before) = slots before)
    (second : recover (controls after) = slots after) : False := by
  have equal := first.symm.trans ((congrArg recover same_control_word).trans second)
  rw [different_origins.1,different_origins.2] at equal
  cases equal

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenOriginRelocation
