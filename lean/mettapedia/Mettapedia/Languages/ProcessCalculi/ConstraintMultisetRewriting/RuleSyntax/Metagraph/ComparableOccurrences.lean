module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparableFiringFrame

/-! # What a comparable frame may observe in an unrestricted occurrence store
Projecting a single matching operation preserves its witnesses. The rest
of the store is *not* removed. Projecting the set of allowable solutions
is a different operation and can invalidate universal guards. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparableOccurrences
open Mettapedia.Logic.LP PartialTermComparison ComparableFiringFrame
variable {σ : LPSignature.{0,0,0,0}} {K I : Type} [DecidableEq σ.vars]
  [DecidableEq σ.functionSymbols] [DecidableEq K]
variable (key : σ.constants → Option K)
local notation "X" => OneFrame.frames (action key)

def domain (label : I → Term σ) (xs : Finset I) := xs.filter fun i => good? key (label i)

def packed (default_ : Carrier key) (t : Term σ) : Carrier key :=
  if h : good? key t then ⟨t,(good_exact ..).mp h⟩ else default_

def raw (label : I → Term σ) (xs : Finset I) (θ : Subst σ) (q : Term σ) :=
  xs.filter fun i => accepts key (θ.applyTerm q) (θ.applyTerm (label i))

/-- The order-independent set of matching occurrence IDs agrees for every
admitted substitution; two equal occurrences still have different IDs. -/
theorem witnesses (label : I → Term σ) (xs : Finset I) (θ : Assignment key) (q : Carrier key) :
    matchesAt (a := PUnit.unit) (b := PUnit.unit) X θ (fun i => packed key q (label i)) (domain key label xs) q =
      raw key label xs θ.val q.val := by
  ext i
  rw [mem_matchesAt]
  simp only [domain,raw,Finset.mem_filter,matches_exact]
  change ((i ∈ xs ∧ good? key (label i) = true) ∧
    Rel key (θ.val.applyTerm q.val) (θ.val.applyTerm (packed key q (label i)).val)) ↔ _
  constructor
  · rintro ⟨⟨live,ok⟩,rel⟩; exact ⟨live,by simpa [packed,ok] using rel⟩
  · rintro ⟨live,rel⟩
    have target := ((comparison_exact ..).mp (symmetric rel)).1
    have ok := (good_exact key (label i)).mpr ((good_subst ..).mp target).1
    exact ⟨⟨live,ok⟩,by simpa [packed,ok] using rel⟩

theorem count_exact (label : I → Term σ) (xs : Finset I) (θ : Assignment key) (q : Carrier key) (n : Nat) :
    checkHolds (a := PUnit.unit) (b := PUnit.unit) X θ (fun i => packed key q (label i))
      (domain key label xs) (.count q n) ↔ (raw key label xs θ.val q.val).card = n := by
  change (matchesAt ..).card = n ↔ _
  rw [witnesses]

theorem any_exact (label : I → Term σ) (xs : Finset I) (θ : Assignment key) (q : Carrier key) :
    checkHolds (a := PUnit.unit) (b := PUnit.unit) X θ (fun i => packed key q (label i))
      (domain key label xs) (.predicate .any q) ↔ (raw key label xs θ.val q.val).Nonempty := by
  rw [← witnesses key label xs θ q]
  change (∃ i ∈ domain key label xs, _) ↔ ∃ i, i ∈ matchesAt ..
  simp only [mem_matchesAt]

theorem none_exact (label : I → Term σ) (xs : Finset I) (θ : Assignment key) (q : Carrier key) :
    checkHolds (a := PUnit.unit) (b := PUnit.unit) X θ (fun i => packed key q (label i))
      (domain key label xs) (.predicate .none q) ↔ raw key label xs θ.val q.val = ∅ := by
  rw [none_iff_count_zero,count_exact,Finset.card_eq_zero]

/-- At one live occurrence labelled by the same variable as the query,
every comparable substitution has a match. Over the *original* set of
substitutions the very same claim is false. Thus the frame construction
does not license restricting all-model semantics of a mixed space. -/
theorem all_models_boundary {bad : σ.constants} (missing : key bad = none) (v : σ.vars) :
    (∀ θ : Assignment key, (raw key (fun _ : Unit => .var v) {()} θ.val (.var v)).Nonempty) ∧
    ¬ (∀ θ : Subst σ, (raw key (fun _ : Unit => .var v) {()} θ (.var v)).Nonempty) := by
  constructor
  · intro θ; refine ⟨(),Finset.mem_filter.mpr ⟨by simp,?_⟩⟩
    exact (matches_exact (σ := σ) key _ _).mpr ((self_iff _).mpr (θ.property v))
  · intro all
    obtain ⟨_,m⟩ := all (fun _ => .const bad)
    have h := (matches_exact (σ := σ) key _ _).mp (Finset.mem_filter.mp m).2
    have nope : Good key (.const bad) := (self_iff _).mp h
    simp [Good,missing] at nope

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparableOccurrences
