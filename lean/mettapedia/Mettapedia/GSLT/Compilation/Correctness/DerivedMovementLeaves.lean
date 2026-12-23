module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementBracket

/-!
# Replay equivalence for bracketed conversion claims

A reader may check the rows separately and require all the indicated
cuts. This is equivalent to checking their composite with the original
inference tree. Rebracketing preserves the level and the number of
requests. Erasing the bracketing loses the proof of transitivity.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Equality.Shape

open EngineCoded.Schematic.Uniform.Conversion (Label)
variable {s : Shape} {x y : Pattern} {p : Proof} {xs : Word}

theorem layout (h : Spells s x y p xs) :
    Joined x y xs ∧ Silent xs ∧ xs.length = s.leaves := by
  induction h with
  | one => exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  | @compose l r x y z p q xs ys left right ihL ihR =>
    obtain ⟨u,v,w⟩ := ihL
    obtain ⟨a,b,c⟩ := ihR
    have chain {i j k : Pattern} {ws : Word} (t : Joined i j ws) (endAt : Joined j k ys) :
        Joined i k (ws ++ ys) := by
      induction ws generalizing i with
      | nil => exact (show i = j from t).symm ▸ endAt
      | cons _ _ ih => exact ⟨t.1,ih t.2⟩
    refine ⟨chain u a,?_,by rw [List.length_append,w,c,leaves]⟩
    simp only [Silent,proper] at v b ⊢
    rw [List.filterMap_append,v,b];rfl

theorem verify (A : Stage) (h : Spells s x y p xs) :
    p.verify A.provider A.definition (.conv x y) ↔ Checked A x y xs := by
  induction h with
  | one =>
    rw [cons,nil]
    exact ⟨fun ok => ⟨rfl,ok,rfl⟩,fun ok => ok.2.1⟩
  | compose left _ ihL ihR =>
    rw [Proof.trans_iff,ihL,ihR,Movement.split]
    constructor
    · exact fun ⟨u,v⟩ => ⟨_,u,v⟩
    · rintro ⟨_,u,v⟩
      obtain rfl := end_unique (layout left).1 u.1
      exact ⟨u,v⟩

theorem fold (h : Spells s x y p xs) (z : Pattern) (n : ℕ) :
    xs.foldr (prepend z) (.quiet n) = .quiet (max p.depth n) := by
  induction h generalizing n with
  | one => rfl
  | compose _ _ ihL ihR =>
    rw [List.foldr_append,ihR,ihL]
    simp [Proof.trans,Proof.depth,Proof.depthList,Label.cost,max_assoc]

theorem depth (h : Spells s x y p xs) : summarize y xs = .quiet p.depth := by
  rw [summarize,fold h,Nat.max_zero]

def requests : Word → ℕ
  | [] => 0
  | .convert _ _ p::ys => Check.nodes p + requests ys
  | .fire _::ys => requests ys

theorem joined_cost (xs ys : Word) :
    requests (xs ++ ys) = requests xs + requests ys := by
  induction xs with
  | nil => simp [requests]
  | cons c _ ih => cases c <;> simp only [List.cons_append,requests,ih,Nat.add_assoc]

/-- Every internal binary cut contributes exactly one inference call
when restoring the original proof. -/
theorem cost (h : Spells s x y p xs) :
    Check.nodes p + 1 = requests xs + xs.length := by
  induction h with
  | one => simp [requests]
  | compose _ _ ihL ihR =>
    simp only [Proof.trans,Check.nodes,Check.nodesList,joined_cost,List.length_append]
    omega

end Equality.Shape

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
