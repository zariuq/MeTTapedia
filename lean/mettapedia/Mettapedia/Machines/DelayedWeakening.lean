module

/-!
# Weakening through application

A sequence of applications and context extensions can be kept as a tree
of suspended arguments. Read it with one accumulated offset. A language
supplies the action of weakening on an atom. It may keep binders and
other forms as atoms and use its own capture-avoiding operation there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines

inductive DelayedWeakening (A : Type) where
  | leaf (a : A)
  | app (f a : DelayedWeakening A)
  | shift (n : Nat) (t : DelayedWeakening A)

namespace DelayedWeakening

variable {A E : Type}

def read (atom : Nat → A → E) (join : E → E → E) : DelayedWeakening A → Nat → E
  | .leaf x, n => atom n x
  | .app f a, n => join (read atom join f n) (read atom join a n)
  | .shift m t, n => read atom join t (m+n)

/-- Readback commutes with weakening. The second hypothesis is essential
at binding forms, where weakening has to act at a different cutoff in
the body. Such forms can instead use the atom action. -/
theorem merge (atom : Nat → A → E) (join : E → E → E) (weaken : Nat → E → E)
    (action : ∀ a i j, atom (i+j) a = weaken j (atom i a))
    (distribute : ∀ f a n, join (weaken n f) (weaken n a) = weaken n (join f a))
    (t : DelayedWeakening A) (i j : Nat) :
    read atom join t (i+j) = weaken j (read atom join t i) := by
  induction t generalizing i with
  | leaf a => exact action a i j
  | app f a ihf iha => rw [read,read,ihf,iha,distribute]
  | shift m t ih => rw [read,read,← Nat.add_assoc,ih]

/-- Count a visit for each suspension, application and atom. This
excludes the cost of the atom action itself. -/
def visits : DelayedWeakening A → Nat
  | .leaf _ => 1
  | .app f a => visits f + visits a + 1
  | .shift _ t => visits t + 1

/-- Apply the previous function in a scope with one more argument. -/
def extend (t : DelayedWeakening A) (x : A) : DelayedWeakening A :=
  .app (.shift 1 t) (.leaf x)

theorem chain (xs : List A) (t : DelayedWeakening A) :
    (xs.foldl extend t).visits = t.visits + 3 * xs.length := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.length_cons,extend,visits,visits,visits]
    omega

end DelayedWeakening
end Mettapedia.Machines
