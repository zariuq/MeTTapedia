module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Bags
public import Mathlib.Data.Multiset.Bind

/-!
# When a fold can consume a bag

The combining operation takes the next input, then the accumulator.
Each invocation can return any finite bag, including zero, one or
several equal continuations. The observation includes all resulting
accumulators. Visible effects must be included in the observed state
for these laws to say anything about them.

At a fixed initial bag it suffices to check adjacent exchanges on
reachable states. For arbitrary initial values the criterion reduces
to a two-step equation on individual accumulators.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.BagFold

universe u v
variable {X : Type u} {A : Type v}

abbrev Combine (X : Type u) (A : Type v) := X → A → Multiset A

variable (f : Combine X A)

def run (states : Multiset A) : List X → Multiset A
  | [] => states
  | x :: xs => run (states.bind (f x)) xs

theorem append (xs ys : List X) (s : Multiset A) :
    run f s (xs ++ ys) = run f (run f s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

def Stable (s : Multiset A) :=
  ∀ xs ys : List X, xs.Perm ys → run f s xs = run f s ys

def Exchanges (s : Multiset A) :=
  ∀ pre x y, let t := run f s pre
             (t.bind (f x)).bind (f y) = (t.bind (f y)).bind (f x)

theorem stable_iff (s : Multiset A) : Stable f s ↔ Exchanges f s := by
  constructor
  · intro order pre x y
    have swap : (pre ++ [x,y]).Perm (pre ++ [y,x]) := List.Perm.append_left _ (.swap ..)
    have same := order _ _ swap
    rwa [append,append] at same
  · intro commute xs ys perm
    suffices ∀ pre, run f (run f s pre) xs = run f (run f s pre) ys from this []
    induction perm with
    | nil => exact fun _ => rfl
    | cons x _ ih =>
      intro pre
      have h := ih (pre ++ [x])
      rw [append] at h
      exact h
    | swap x y rest =>
      intro pre
      exact congrArg (fun t => run f t rest) (commute pre y x)
    | trans _ _ left right => exact fun pre => (left pre).trans (right pre)

def Commutes :=
  ∀ x y a, (f x a).bind (f y) = (f y a).bind (f x)

theorem all_initial_iff : (∀ a, Stable f {a}) ↔ Commutes f := by
  constructor
  · intro all x y a
    have eq := (stable_iff f {a}).mp (all a) [] x y
    simpa [run] using eq
  · intro step a
    apply (stable_iff ..).mpr
    intro pre x y
    dsimp only
    rw [Multiset.bind_assoc,Multiset.bind_assoc]
    exact congrArg (Multiset.bind (run f {a} pre)) (funext (step x y))

/-- With this hypothesis there is an actual function on bags.
No distinguished ordering of the occurrences is chosen. -/
def fold (s : Multiset A) (safe : Stable f s) (b : Multiset X) : Multiset A :=
  Quot.liftOn b (run f s) safe

theorem fold_list (s : Multiset A) (safe : Stable f s) (xs : List X) :
    fold f s safe ↑xs = run f s xs := rfl

/-- Only a completed producer can supply the input bag. -/
def Result (source : Search X) (s b : Multiset A) :=
  ∃ xs, source (.done xs) ∧ run f s xs = b

theorem result_iff (source : Search X) (s b : Multiset A) (safe : Stable f s) :
    Result f source s b ↔ ∃ m, Search.ends source m ∧ fold f s safe m = b := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    exact ⟨xs,⟨xs,h,rfl⟩,rfl⟩
  · rintro ⟨_,⟨xs,h,rfl⟩,ok⟩
    exact ⟨xs,h,ok⟩

/-- Every pair of bag-equivalent producers is interchangeable here
exactly under the reachable-state exchange law. -/
theorem replacement_iff (s : Multiset A) :
    (∀ p q : Search X, (∀ m, Search.ends p m ↔ Search.ends q m) →
      ∀ b, Result f p s b ↔ Result f q s b) ↔ Exchanges f s := by
  constructor
  · intro replace
    apply (stable_iff ..).mp
    intro xs ys perm
    have eq : ∀ m, Search.ends (Search.exactList xs) m ↔ Search.ends (Search.exactList ys) m := by
      intro m
      simp only [Search.ends,Search.exactList,Report.done.injEq,exists_eq_left,
        Multiset.coe_eq_coe.mpr perm]
    obtain ⟨zs,ok,h⟩ := (replace _ _ eq _).mp ⟨xs,rfl,rfl⟩
    obtain rfl : zs = ys := Report.done.inj ok
    exact h.symm
  · intro same p q eq b
    have stable := (stable_iff ..).mpr same
    simp only [result_iff f _ s b stable,eq]

namespace Controls

def difference (x a : Int) : Multiset Int := {x - a}

theorem difference_iff (x y a : Int) :
    run difference {a} [x,y] = run difference {a} [y,x] ↔ x = y := by
  simp [run,difference]
  omega

def twice (x a : Nat) : Multiset Nat := {x+a,x+a}

theorem duplicates_commute : Commutes twice := by
  intro x y a
  simp [twice,Nat.add_left_comm x y]

theorem four_copies (x y a : Nat) :
    run twice {a} [x,y] = Multiset.replicate 4 (y+(x+a)) := by
  simp [run,twice,Multiset.replicate_succ]

end Controls
end Mettapedia.GSLT.Compilation.AnswerSearch.BagFold
