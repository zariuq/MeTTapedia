module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentReader

/-!
# What a durable receipt keeps

Changing a catalogue may change the meaning of an index. A client
can pin a specific source occurrence, the complete receiving block,
and a separate application observation. The proof reader evaluates
only the proposed locator.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Reader

variable {κ α : Type}
local instance : DecidableEq Event := eventEq

/-- A locator is separate from the claim it must still justify. -/
structure Record (α : Type) where
  input : Event
  evidence : α
  image : List Event
  deriving DecidableEq

/-- The extra observation can contain the actual typed reply tuple,
proof of conversion, or occurrence selection. -/
abbrev Annotated (f : State A → State B) (κ α : Type) :=
  (e : Firing A) → κ → Option (α × Output f e)

def forget (read : Annotated f κ α) : Reader f κ :=
  fun e k => (read e k).map Prod.snd

def write (e : Firing A) (a : α) (b : Output f e) : Record α :=
  ⟨e.val,a,word b.val⟩

def issue (read : Annotated f κ α) (e : Firing A) (k : κ) :=
  (read e k).map fun p => write e p.1 p.2

variable [DecidableEq α]

def retained (read : Annotated f κ α) : Reader f (κ × Record α) :=
  fun e k => do
    if e.val ≠ k.2.input then none else
    let h ← read e k.1
    if h.1 = k.2.evidence ∧ word h.2.val = k.2.image then some h.2 else none

theorem retained_iff (read : Annotated f κ α) (e : Firing A) (k : κ)
    (claim : Record α) (b : Output f e) :
    retained read e (k,claim) = some b ↔
      read e k = some (claim.evidence,b) ∧ claim.input = e.val ∧ claim.image = word b.val := by
  by_cases src : e.val = claim.input
  · simp only [retained,ne_eq,src,not_true_eq_false,ite_false,true_and,bind]
    cases hit : read e k with
    | none => simp
    | some ans =>
      obtain ⟨a,z⟩ := ans
      simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq]
      split
      · rename_i h
        simp [h.1,eq_comm]
        rintro rfl
        exact h.2.symm
      · rename_i h
        simp only [reduceCtorEq,false_iff]
        rintro ⟨⟨rfl,rfl⟩,eq⟩
        exact h ⟨rfl,eq.symm⟩
  simp [retained,src,Ne.symm src]

/-- A reader at a different stage can use a different locator or even
a different key type. The observation it delivers must agree. -/
theorem reuse {A' B' : Stage} {f' : State A' → State B'} {ι : Type}
    (read : Annotated f κ α) (now : Annotated f' ι α)
    (e : Firing A) (a : α) (b : Output f e) (k : κ)
    (old : read e k = some (a,b))
    (current : Firing A') (i : ι) (d : Output f' current) :
    (issue read e k).bind (fun prior => retained now current (i,prior)) = some d ↔
      now current i = some (a,d) ∧ e.val = current.val ∧ word b.val = word d.val := by
  rw [issue,old,Option.map_some,Option.bind_some,retained_iff]
  rfl

theorem same_policy (read : Annotated f κ α) :
    permits (retained read) = permits (forget read) := by
  funext row
  obtain ⟨e,b⟩ := row
  apply propext
  constructor
  · rintro ⟨⟨k,claim⟩,yes⟩
    exact ⟨k,Option.map_eq_some_iff.mpr ⟨_,((retained_iff ..).mp yes).1,rfl⟩⟩
  · rintro ⟨k,ok⟩
    change (read e k).map Prod.snd = some b at ok
    obtain ⟨⟨a,z⟩,hit,same⟩ := Option.map_eq_some_iff.mp ok
    change z = b at same
    subst b
    exact ⟨(k,write e a z),(retained_iff ..).mpr ⟨hit,rfl,rfl⟩⟩

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
