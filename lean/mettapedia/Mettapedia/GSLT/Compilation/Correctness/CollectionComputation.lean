module

public import Mettapedia.GSLT.Compilation.Correctness.DisplaySearch

/-!
# Changing the display of a positive sequent

The same context and the same set of assumptions are required. The
predicate and the observation agree. All fields are compared at one
finite rank, including both endpoint sorts in a step or path.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

variable (T : Theory) {n : Nat}

def sameFacts (xs ys : List (Call T.judgments n)) : Bool :=
  xs.all (fun a => decide (a ∈ ys)) && ys.all (fun b => decide (b ∈ xs))

theorem sameFacts_iff {xs ys : List (Call T.judgments n)} :
    sameFacts T xs ys ↔ ∀ a, a ∈ xs ↔ a ∈ ys := by
  simp only [sameFacts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨f,g⟩ a => ⟨f a,g a⟩,fun e => ⟨fun a => (e a).mp,fun a => (e a).mpr⟩⟩

def agrees (fuel : Nat) (x y : Sequent T.judgments) : Bool :=
  if h : x.depth = y.depth then
    let g : Goal T.judgments x.depth := h.symm ▸ y.goal
    let hs : List (Call T.judgments x.depth) := h.symm ▸ y.assumptions
    (decide ({x with assumptions := hs, goal := g} = y) && sameFacts T x.assumptions hs) &&
      ((fields x.goal g).any fun ps => ps.all fun p => (compared T fuel p.1 p.2).isSome)
  else false

theorem agrees_sound {fuel : Nat} {x y : Sequent T.judgments} (ok : agrees T fuel x y) :
    ∃ (g : Goal T.judgments x.depth) (hs : List (Call T.judgments x.depth))
      (ps : List (Term x.depth × Term x.depth)),
      {x with assumptions := hs, goal := g} = y ∧ (∀ p, p ∈ x.assumptions ↔ p ∈ hs) ∧
        fields x.goal g = some ps ∧
        ∀ p ∈ ps, Related T p.1 p.2 := by
  unfold agrees at ok
  split at ok
  · rename_i eq
    let g : Goal T.judgments x.depth := eq.symm ▸ y.goal
    rw [Bool.and_eq_true] at ok
    obtain ⟨same,seen⟩ := ok
    change (fields x.goal g).any _ = true at seen
    cases h : fields x.goal g with
    | none => simp [h] at seen
    | some ps =>
      simp only [h,Option.any_some,List.all_eq_true] at seen
      rw [Bool.and_eq_true] at same
      obtain ⟨eqv,mem⟩ := same
      refine ⟨g,_,ps,of_decide_eq_true eqv,(sameFacts_iff T).mp mem,h,fun p mem => ?_⟩
      obtain ⟨v,_⟩ := Option.isSome_iff_exists.mp (seen p mem)
      exact v.down
  · contradiction

theorem agrees_complete {Γ : Context n} {hs ks : List (Call T.judgments n)}
    {g h : Goal T.judgments n} {ps : List (Term n × Term n)}
    (facts : ∀ p, p ∈ hs ↔ p ∈ ks) (seen : fields g h = some ps)
    (all : ∀ p ∈ ps, Related T p.1 p.2) :
    ∃ k, agrees T k ⟨_,Γ,hs,g⟩ ⟨_,Γ,ks,h⟩ := by
  obtain ⟨k,ready⟩ := simultaneous all
  refine ⟨k,?_⟩
  simp only [agrees,dite_true,Bool.and_eq_true,decide_eq_true_eq,sameFacts_iff,
    seen,Option.any_some,List.all_eq_true]
  exact ⟨⟨trivial,facts⟩,ready k le_rfl⟩

#print axioms agrees_sound
#print axioms agrees_complete

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
