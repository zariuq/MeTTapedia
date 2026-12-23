module

public import Mettapedia.Logic.TierZero.QDag.Linearize

/-!
# Left-to-right emission with inverse operand pops

Reversing the traversal order reverses the order of the values popped at
each application. Undo this permutation *locally* before applying the
operator. This works even if the operation is not commutative. No order
on values, comparison of values, or uniqueness of premises is needed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag.Tree

variable {S Op α : Type}

mutual
  def mirror : Tree S Op → Tree S Op
    | .ref s i => .ref s i
    | .node s f ts => .node s f (revForest ts)

  def revForest : List (Tree S Op) → List (Tree S Op)
    | [] => []
    | t :: ts => revForest ts ++ [mirror t]
end

def reverseArgs (f : Op → List α → Option α) (op : Op) (xs : List α) : Option α :=
  f op xs.reverse

variable (f : Op → List α → Option α)

theorem args_snoc (b : S → Bank α) (ts : List (Tree S Op)) (t : Tree S Op) :
    arguments f b (ts ++ [t]) =
      (do
        let vs ← arguments f b ts
        let v ← meaning f b t
        return vs ++ [v]) := by
  induction ts with
  | nil => simp [arguments]
  | cons u us ih =>
    rw [List.cons_append, arguments, ih, arguments]
    cases meaning f b u <;> cases arguments f b us <;> cases meaning f b t <;> rfl

mutual
  theorem mirror_value (b : S → Bank α) (t : Tree S Op) :
      meaning (reverseArgs f) b t.mirror = meaning f b t := by
    cases t with
    | ref s i => rfl
    | node s op ts =>
      rw [mirror, meaning, meaning, reverse_values]
      cases arguments f b ts <;> simp [reverseArgs]

  theorem reverse_values (b : S → Bank α) (ts : List (Tree S Op)) :
      arguments (reverseArgs f) b (revForest ts) = (arguments f b ts).map List.reverse := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [revForest, args_snoc, reverse_values b ts, mirror_value b t, arguments]
      cases arguments f b ts <;> cases meaning f b t <;> simp
end

/-- Each child is emitted before the next, although the operand vector is
in pop order. A reference emits no instruction. -/
theorem forest_snoc (ts : List (Tree S Op)) (t : Tree S Op) :
    forest (ts ++ [t]) = code t ++ forest ts := by
  induction ts with
  | nil => simp [forest]
  | cons u us ih => simp only [List.cons_append, forest, ih, List.append_assoc]

theorem left_first (t : Tree S Op) (ts : List (Tree S Op)) :
    forest (revForest (t :: ts)) = code (mirror t) ++ forest (revForest ts) := by
  rw [revForest, forest_snoc]

/-- The order on the stack is physical. The result uses the original
ordered operands and restores the entire input store on consumption. -/
theorem postorder [DecidableEq S] (m : Store S α) (t : Tree S Op) :
    readOne (reverseArgs f) m t.mirror = (meaning f m.bank t).map fun a => (a,m) := by
  rw [frame, mirror_value]

theorem push_postorder [DecidableEq S] (m : Store S α) (s : S) (op : Op)
    (ts : List (Tree S Op)) :
    exec (reverseArgs f) m (code (mirror (.node s op ts))) =
      (meaning f m.bank (.node s op ts)).map fun a => m.write (s,.push) a := by
  rw [← mirror_value f m.bank (.node s op ts), mirror, stack_effect]

/-- A semantic invariant on cut inputs only has to be closed under each
local operation. Its transport to a whole forest requires no induction
on runtime instructions. -/
def Preserves (P : α → Prop) : Prop :=
  ∀ op xs a, (∀ x ∈ xs, P x) → f op xs = some a → P a

variable {f} {P : α → Prop} {b : S → Bank α}
mutual
  theorem invariant (localLaw : Preserves f P)
      (inputs : ∀ s i a, Bank.lookup (b s) i = some a → P a) (t : Tree S Op) {a} (h : meaning f b t = some a) : P a := by
    cases t with
    | ref s i => exact inputs s i a h
    | node s op ts =>
      rw [meaning, Option.bind_eq_some_iff] at h
      obtain ⟨xs,hs,eq⟩ := h
      exact localLaw op xs a (invariants localLaw inputs ts hs) eq

  theorem invariants (localLaw : Preserves f P)
      (inputs : ∀ s i a, Bank.lookup (b s) i = some a → P a) (ts : List (Tree S Op)) {xs} (h : arguments f b ts = some xs) :
      ∀ a ∈ xs, P a := by
    cases ts with
    | nil => simp [arguments] at h; subst xs; simp
    | cons t ts =>
      simp [arguments, Option.bind_eq_some_iff] at h
      obtain ⟨a,ha,ys,hy,rfl⟩ := h
      intro x hx
      rcases List.mem_cons.mp hx with eq | mem
      · exact eq.symm ▸ invariant localLaw inputs t ha
      · exact invariants localLaw inputs ts hy x mem
end

end Mettapedia.Logic.TierZero.QDag.Tree
