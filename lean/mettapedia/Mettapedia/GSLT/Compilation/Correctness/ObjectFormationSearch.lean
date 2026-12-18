module

public import Mettapedia.GSLT.Compilation.Correctness.DependentGrammar
public import Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch

/-!
# Finding a dependent type at an object occurrence

The requested category constrains the outer form of a type. The type
itself and the application at that type still need a joint derivation.
One proof uses the supplied types and receipts first. Independent
enumeration covers every finite formation, including at an open term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open OpenTypingSearch (Test)

variable {n : Nat} (e : Entry) (Γ : Context n) (p : Pattern) (u : TypeExpr)

/-- Only the category is supplied by the grammar at an internal site.
An observer of a specific dependent type can request it separately. -/
def Inhabits := ∃ a : Term n, shape e a = some u ∧ Admissible e Γ p a

abbrev Suggestions := {n : Nat} → Context n → Pattern → TypeExpr → List (Term n)

structure Advice where
  candidates : Suggestions := fun _ _ _ => []
  prove : Proposal := fun _ => none

/-- Use the types already present at the checked input, including
instantiated field types. A remainder such as an empty bag has no
elements from which its index could be inferred. -/
def Formed.advice {e : Entry} {Γ : Context n} {p : Pattern} {a : Term n}
    (x : Formed e Γ p a) (b : Term n) (fuel : Nat) : Advice where
  prove := DependentJudgments.propose e fuel
  candidates := fun {m} Δ term _ =>
    let inferred := (expressionAt e (n := m) none (fun _ => none) term).bind
      (Motion.synthesize e fuel Δ)
    let endpoints := if same : n = m then [same ▸ a,same ▸ b] else []
    let fields := x.fields.filterMap fun
      | .scope _ => none
      | @Check.field j _ _ u => if same : j = m then some (same ▸ u) else none
    (inferred.toList ++ endpoints ++ fields).eraseDups

def proposed (h : Advice) : Bool :=
  (h.candidates Γ p u).any fun a =>
    decide (shape e a = some u) && (admitWith e Γ p a h.prove).isSome

theorem proposed_sound {h} (yes : proposed e Γ p u h) : Inhabits e Γ p u := by
  obtain ⟨a,_,ok⟩ := List.any_eq_true.mp yes
  obtain ⟨ty,existsValue⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨a,of_decide_eq_true ty,(formed_iff ..).mp ⟨(admitWith e Γ p a h.prove).get existsValue⟩⟩

def trials (n : Nat) : Enumeration (Term n × Nat) :=
  (Listing.terms n).product (Enumeration.encodable Nat)

def attempt (rank : Nat) : Bool :=
  ((trials n).atRank rank).any fun (a,k) =>
    decide (shape e a = some u) && (search e Γ p a k).isSome

theorem attempts : (∃ i, attempt e Γ p u i) ↔ Inhabits e Γ p u := by
  unfold attempt
  rw [Enumeration.search_iff]
  constructor
  · rintro ⟨⟨a,k⟩,ok⟩
    obtain ⟨ty,found⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨a,of_decide_eq_true ty,(search_iff ..).mp ⟨k,found⟩⟩
  · rintro ⟨a,h,ok⟩
    obtain ⟨k,found⟩ := (search_iff ..).mpr ok
    exact ⟨(a,k),Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,found⟩⟩

def find (h : Advice) : Test (Inhabits e Γ p u) where
  run k := proposed e Γ p u h || (List.range (k+1)).any (attempt e Γ p u)
  sound _ ok := by
    obtain first | later := Bool.or_eq_true_iff.mp ok
    · exact proposed_sound e Γ p u first
    · obtain ⟨j,_,found⟩ := List.any_eq_true.mp later
      exact (attempts ..).mp ⟨j,found⟩
  complete ok := by
    obtain ⟨j,found⟩ := (attempts ..).mpr ok
    exact ⟨j,fun m le => Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le le),found⟩))⟩

/-- Synthesis has exactly the same eventual answers as enumeration
alone. It can change the first bound at which an answer appears. -/
theorem find_iff (h : Advice) : (∃ k, (find e Γ p u h).run k) ↔ Inhabits e Γ p u :=
  ⟨fun ⟨k,f⟩ => (find e Γ p u h).sound k f,fun ok => by
    obtain ⟨j,found⟩ := (find e Γ p u h).complete ok
    exact ⟨j,found j le_rfl⟩⟩

#print axioms find_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects
