module

public import Mettapedia.Machines.VisiblePrefixAdapter

/-! # What every pair of answer and inspection budgets observes
For equally long candidate schedules, every raw-slot projection
(including misses) must agree to preserve all bounded answer words.
This is stricter than agreement after the complete traversal. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Machines.VisiblePrefixAdapter
variable {A B C : Type*}

def exposed (f : A → Option B) (s : State A B) : State (Option B) B :=
  ⟨s.remaining,s.source.map f,s.reversed,s.inspected⟩

theorem expose_step (f : A → Option B) (s : State A B) : exposed f (step f s)=step id (exposed f s) := by
  rcases s with ⟨n,ss,rev,count⟩
  cases n with
  | zero => rfl
  | succ n => cases ss with
    | nil => rfl
    | cons a rest => cases hit : f a <;> simp [step,exposed,hit]

theorem expose_run (f : A → Option B) (s : State A B) (fuel : Nat) :
    exposed f (run f fuel s)=run id fuel (exposed f s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih => rw [run,run,← expose_step,ih]

theorem prefix_answers (f : A → Option B) (s : State A B) (fuel : Nat) (enough : fuel ≤ s.remaining) :
    answers (run f fuel s)=answers s ++ (s.source.take fuel).filterMap f := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rcases s with ⟨left,src,rev,count⟩
    cases left with
    | zero => cases enough
    | succ left =>
      cases src with
      | nil =>
        rw [run_terminal f _ _ (.inr rfl)]
        simp
      | cons a rest =>
        have small : n ≤ left := Nat.le_of_succ_le_succ enough
        cases h : f a with
        | none =>
          simpa [run,step,h,answers] using ih ⟨left+1,rest,rev,count+1⟩ (Nat.le_succ_of_le small)
        | some b =>
          simpa [run,step,h,answers,List.append_assoc] using ih ⟨left,rest,b::rev,count+1⟩ small

private theorem raw_iff (f : A → Option C) (g : B → Option C) (xs : List A) (ys : List B)
    (len : xs.length=ys.length) :
    (∀ n, (xs.take n).filterMap f=(ys.take n).filterMap g) ↔ xs.map f=ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      have l := Nat.succ.inj len
      constructor
      · intro same
        have first := same 1
        have at_ : f x=g y := by
          cases a : f x <;> cases b : g y <;> simp_all
        refine congrArg₂ List.cons at_ ((ih ys l).mp ?_)
        intro n
        have eq := same (n+1)
        cases h : f x <;> simpa [List.filterMap_cons,← at_,h] using eq
      · intro same n
        have ⟨hd,tl⟩ := List.cons.inj same
        cases n with
        | zero => rfl
        | succ k =>
          have tail := (ih ys l).mpr tl k
          cases h : f x <;> simp [← hd,h,tail]

theorem all_budgets_iff (f : A → Option C) (g : B → Option C) (xs : List A) (ys : List B)
    (len : xs.length=ys.length) :
    (∀ demand fuel, answers (run f fuel (start demand xs))=answers (run g fuel (start demand ys))) ↔
      xs.map f=ys.map g := by
  constructor
  · intro words; apply (raw_iff f g xs ys len).mp; intro n
    have same := words n n
    rw [prefix_answers f (start n xs) n (Nat.le_refl n),prefix_answers g (start n ys) n (Nat.le_refl n)] at same
    simpa [answers,start] using same
  · intro eq demand fuel
    have e : exposed f (start demand xs)=exposed g (start demand ys) := by simp [exposed,start,eq]
    have same := (expose_run f (start demand xs) fuel).trans
      ((congrArg (run id fuel) e).trans (expose_run g (start demand ys) fuel).symm)
    exact congrArg answers same

end Mettapedia.Machines.VisiblePrefixAdapter

