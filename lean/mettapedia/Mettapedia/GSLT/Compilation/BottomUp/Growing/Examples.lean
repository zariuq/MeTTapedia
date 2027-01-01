module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.BagCalls
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Callability
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Price

/-!
# Controls for a growing definition

An equation need not be a candidate for the current arguments to
change whether an expression is a call. A repeated occurrence can
leave the analysis unchanged while changing the bag. Moving the last
occurrence in a physical table can change its order without changing
the bag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Examples

open Mettapedia.Machines.ReadOnlyQuery (bind)
open Mettapedia.Machines.CallabilityTranslation (Source capture compile refresh)

structure Equation where
  head : Nat
  arg : Option Nat
  answer : Nat

def key (e : Equation) := e.arg.map (fun x => (e.head,x))
def comp (e : Equation) := (e.head,e.answer)
def offers (e : Equation) (f : Nat) := decide (e.head = f)

def initial : Book Equation := [(1,⟨1,some 5,22⟩),(0,⟨1,some 5,21⟩)]

def entry : Row Equation := (2,⟨1,some 6,30⟩)
def generic : Row Equation := (3,⟨1,none,40⟩)
def duplicate : Row Equation := (4,⟨1,some 5,22⟩)

def examine (rs : Book Equation) (k : Nat) :=
  (candidates (index key comp rs) (1,k)).map (fun r => r.2.2)

theorem duplicate_matters :
    Analysis.summary (fun r => r.answer) (duplicate::initial) =
      Analysis.summary (fun r => r.answer) initial ∧
    examine initial 5 = [21,22] ∧ examine (duplicate::initial) 5 = [21,22,22] := by
  constructor
  · decide +kernel
  · simp [examine,candidates,index,key,comp,prepare,initial,duplicate]

theorem interleaving :
    examine (duplicate::generic::entry::initial) 5 = [21,22,40,22] ∧
    examine (duplicate::generic::entry::initial) 6 = [30,40] ∧
    examine (dropAt 1 (duplicate::generic::entry::initial)) 5 = [21,40,22] := by
  simp [examine,candidates,index,key,comp,prepare,initial,entry,duplicate,generic,dropAt,newest]

def original := index key comp initial
def clock : Clock (Nat × Nat) := fun _ => 0
def checked (q : Reads.Query (Nat × Nat) (Nat × Nat) (Book (Nat × Nat))) (e : Row Equation) :=
  Reads.check (Reads.record q original clock) (revisions key clock [.put e])

/-- An empty second key is part of the reader's footprint. -/
theorem hidden_lookup :
    let root : Reads.Query (Nat × Nat) (Nat × Nat) (Book (Nat × Nat)) := Reads.lookup (1,5)
    let helper := bind root fun _ => Reads.lookup (1,6)
    checked root entry = true ∧ checked root generic = false ∧ checked root duplicate = false ∧
      (Reads.record helper original clock).length = 3 ∧ checked helper entry = false := by
  decide +kernel

def caller : Source Nat Nat := .apply 1 (.cons (.value 9) .nil)
def available := Callability.live offers (fun _ => false)

/-- The argument 9 still has no matching equations. The first
equation of the head nevertheless changes the plan of the wrapper. -/
theorem first_appearance :
    examine [] 9 = [] ∧ examine [entry] 9 = [] ∧
    (capture (available []) caller).plan ≠ compile (available [entry]) caller ∧
    refresh (available [entry]) (capture (available []) caller) =
      .apply (true,1) (.cons (.value 9) .nil) := by
  refine ⟨by simp [examine,candidates,index],by simp [examine,candidates,index,key,entry],?_,rfl⟩
  intro eq
  cases eq

theorem one_support_remains :
    available (duplicate::initial) 1 = true ∧ available (dropAt 1 (duplicate::initial)) 1 = true ∧
    available (dropAt 4 [duplicate]) 1 = false := by
  decide +kernel

def gone : Row Equation := (0,⟨1,some 4,11⟩)
def middle : Book Equation := [(3,⟨1,some 4,12⟩),(2,⟨1,some 5,22⟩),(1,⟨1,some 5,21⟩)]
def last : Row Equation := (4,⟨1,some 5,23⟩)

theorem moved :
    let before := last :: (middle ++ [gone])
    let now := middle ++ [(gone.1,last.2)]
    examine before 5 = [21,22,23] ∧ examine now 5 = [23,21,22] ∧
    stamp (tick key clock (.erase gone)) (1,5) = stamp clock (1,5) ∧
    stamp (Swap.note key clock gone last) (1,5) ≠ stamp clock (1,5) := by
  simp only
  refine ⟨?_,?_,by decide +kernel,by decide +kernel⟩ <;>
    simp [examine,candidates,index,key,comp,prepare,last,gone,middle]

end Examples

end Mettapedia.GSLT.Compilation.BottomUp.Growing
