module

public import Mettapedia.OSLF.Syntax.SchemeSkeletons

/-!
# Reading values off an instance

`fill` supplies the unknowns of a scheme with values. `proposals` is the way back. It goes through a scheme and a tree
together. Where an unknown stands at distinct variables of the binders above it, the tree at this place is a value of
the unknown, with its variables named differently, and `back` gives them their names again.

On an instance of the scheme this finds the value of every unknown that the instance determines (`proposals_fill`). The
tree may also be no instance at all, and then the proposals mean nothing. So a program that uses them has to compute the
instance with the proposed values, and to compare it with the tree. `Term.equal` is this comparison.

The last part is about the arguments of a typed term. Each of them is the tree of a typed term again
(`exists_child`), and together they determine the term (`args_of_children`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

/-! ## Trees can be compared -/

section Comparing
variable {K : Type} [DecidableEq K]

mutual
/-- Whether two trees are equal. The result is a truth value, and nothing is moved along an equation of operations. So
it can be evaluated in the kernel also where two operations are equal without being the same expression. -/
def Term.equal : Term K → Term K → Bool
  | .idx i, .idx j => decide (i = j)
  | .node h fields, .node h' fields' => decide (h = h') && fields.equal fields'
  | _, _ => false
termination_by structural t => t

def Fields.equal : Fields K → Fields K → Bool
  | .nil, .nil => true
  | .cons n t rest, .cons n' t' rest' => decide (n = n') && t.equal t' && rest.equal rest'
  | _, _ => false
termination_by structural fields => fields
end

mutual
theorem Term.equal_iff : ∀ t u : Term K, t.equal u = true ↔ t = u
  | .idx _, .idx _ => by simp [Term.equal]
  | .node _ fields, .node _ fields' => by simp [Term.equal, Fields.equal_iff fields fields']
  | .idx _, .node _ _ | .node _ _, .idx _ => by simp [Term.equal]

theorem Fields.equal_iff : ∀ fields others : Fields K, fields.equal others = true ↔ fields = others
  | .nil, .nil => by simp [Fields.equal]
  | .cons _ t rest, .cons _ t' rest' => by
      simp [Fields.equal, Term.equal_iff t t', Fields.equal_iff rest rest', and_assoc]
  | .nil, .cons _ _ _ | .cons _ _ _, .nil => by simp [Fields.equal]
end

instance : DecidableEq (Term K) := fun t u => decidable_of_iff _ (Term.equal_iff t u)
instance : DecidableEq (Fields K) := fun fields others => decidable_of_iff _ (Fields.equal_iff fields others)

end Comparing

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

variable {P K N : Type}

/-! ## An unknown at variables -/

/-- An unknown at variables is its value, with the variables renamed. -/
theorem fill_variables (operation : P → K) (value : N → Term K) (depth : Nat) (n : N) {fields : Fields (P ⊕ N)}
    {is : List Nat} (found : variables? fields = some is) :
    fill operation value depth (.node (.inr n) fields) = Term.renameMany (position depth is) (value n) := by
  rw [fill, children_variables operation value depth fields is found, supplied_variables, Term.substituteMany_renaming]

/-- An unknown at all variables of the binders above it, in their order, is its value. -/
theorem fill_own (operation : P → K) (value : N → Term K) {depth : Nat} (n : N) {fields : Fields (P ⊕ N)}
    (own : variables? fields = some (List.range' 0 depth)) :
    fill operation value depth (.node (.inr n) fields) = value n := by
  have fixed : position depth (List.range' 0 depth) = id := by
    funext i
    unfold position
    by_cases below : i < depth
    · simp [below]
    · simp only [List.length_range', id_eq]
      rw [List.getElem?_eq_none (by simpa using below), Option.getD_none]
      omega
  rw [fill_variables operation value depth n own, fixed, Term.renameMany_id]

/-- The variable of a value that stands at a given place of the instance. -/
def back (depth : Nat) (is : List Nat) (j : Nat) : Nat :=
  if j ∈ is then is.idxOf j else j - depth + is.length

theorem back_position {depth : Nat} {is : List Nat} (below : ∀ i ∈ is, i < depth) (nodup : is.Nodup) (i : Nat) :
    back depth is (position depth is i) = i := by
  unfold back position
  by_cases inside : i < is.length
  · rw [List.getElem?_eq_getElem inside, Option.getD_some, ite_eq_left (List.getElem_mem inside), nodup.idxOf_getElem]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt inside), Option.getD_none, ite_eq_right]
    · omega
    · intro mem
      have := below _ mem
      omega

/-! ## Proposals -/

mutual
/-- What a tree below `depth` binders proposes for the unknowns of a scheme. -/
def proposals (depth : Nat) : Term (P ⊕ N) → Term K → List (N × Term K)
  | .node (.inl _) fields, .node _ fields' => proposalsFields depth fields fields'
  | .node (.inr n) fields, tree =>
      if distinct depth fields then [(n, Term.renameMany (back depth ((variables? fields).getD [])) tree)] else []
  | _, _ => []

def proposalsFields (depth : Nat) : Fields (P ⊕ N) → Fields K → List (N × Term K)
  | .cons binders scheme rest, .cons _ tree rest' =>
      proposals (depth + binders) scheme tree ++ proposalsFields depth rest rest'
  | _, _ => []
end

/-- The unknowns in a list of heads. -/
def unknowns (hs : List (P ⊕ N)) : List N := hs.filterMap (Sum.elim (fun _ => none) some)

mutual
/-- **An instance proposes the value of every rigid unknown**, and nothing else. -/
theorem proposals_fill (operation : P → K) (value : N → Term K) (depth : Nat) (scheme : Term (P ⊕ N)) :
    proposals depth scheme (fill operation value depth scheme) =
      (unknowns (rigid depth scheme)).map fun n => (n, value n) := by
  match scheme with
  | .idx _ => simp [proposals, rigid, unknowns]
  | .node (.inl p) fields =>
      simp only [fill, proposals, proposalsFields_fill operation value depth fields, rigid]
      rfl
  | .node (.inr n) fields =>
      unfold proposals rigid
      by_cases pattern : distinct depth fields = true
      · rw [ite_eq_left pattern, ite_eq_left pattern]
        unfold distinct at pattern
        split at pattern
        · rename_i is found
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at pattern
          rw [fill_variables operation value depth n found, found, Option.getD_some]
          exact congrArg (fun tree => [(n, tree)])
            (Term.renameMany_leftInverse _ _ (back_position pattern.1 pattern.2) (value n))
        · contradiction
      · rw [ite_eq_right pattern, ite_eq_right pattern]
        rfl

theorem proposalsFields_fill (operation : P → K) (value : N → Term K) (depth : Nat) (fields : Fields (P ⊕ N)) :
    proposalsFields depth fields (fillFields operation value depth fields) =
      (unknowns (rigidFields depth fields)).map fun n => (n, value n) := by
  match fields with
  | .nil => simp [proposalsFields, rigidFields, unknowns]
  | .cons binders tree rest =>
      simp only [fillFields, proposalsFields, proposals_fill operation value (depth + binders) tree,
        proposalsFields_fill operation value depth rest, rigidFields, unknowns, List.filterMap_append, List.map_append]
end

/-! ## Examples -/

namespace Examples

/-- An instance of `^x. f x`: the value of `f` is found. -/
theorem value_found : proposals 0 atVariable (K := Nat) (.node 1 (.cons 1 (.node 2 (.cons 0 (.idx 0) .nil)) .nil)) =
    [(true, .node 2 (.cons 0 (.idx 0) .nil))] := rfl

/-- `f a` for two unknowns: neither of them is found. -/
theorem nothing_found (tree : Term Nat) : proposals 0 atTerm tree = [] := rfl

/-- The scheme `g(c, c)` with one unknown `c`. -/
def twice : Term (Unit ⊕ Unit) := .node (.inl ()) (.cons 0 (.node (.inr ()) .nil) (.cons 0 (.node (.inr ()) .nil) .nil))

/-- The tree `g(1, 2)` is no instance of `g(c, c)`. There are proposals all the same, and with none of them does the
scheme give the tree. -/
theorem no_instance : proposals 0 twice (.node 0 (.cons 0 (.node 1 .nil) (.cons 0 (.node 2 .nil) .nil))) =
      [((), .node 1 .nil), ((), .node 2 .nil)] ∧
    ∀ value : Unit → Term Nat, fill (fun _ => 0) value 0 twice ≠
      .node 0 (.cons 0 (.node 1 .nil) (.cons 0 (.node 2 .nil) .nil)) := by
  refine ⟨rfl, fun value same => ?_⟩
  simp only [twice, fill, fillFields, Term.node.injEq, Fields.cons.injEq, true_and, and_true] at same
  have := same.1.symm.trans same.2
  simp at this

end Examples

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

/-! ## The arguments of a typed term -/

namespace Mettapedia.OSLF.Binding.CommonABT

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (children)

variable {S : Signature} {Γ : Ctx S}

/-- A term whose tree has an operation at the root. -/
theorem op_of_lower {s : S.Srt} {t : Term S Γ s} {h : Head S} {fields : SignatureIndexedABT.Fields (Head S)}
    (same : lower t = .node h fields) : ∃ o xs, t = .op o xs ∧ h = ⟨s, o⟩ ∧ fields = lowerArgs xs := by
  cases t with
  | var x => cases same
  | op o xs =>
      obtain ⟨rfl, rfl⟩ := SignatureIndexedABT.Term.node.inj same
      exact ⟨o, xs, rfl, rfl, rfl⟩

/-- **Every argument of a typed term is typed**, at the sort and below the binders of its place. -/
theorem exists_child : ∀ {as : List (MetaArity S)} (xs : Args S as Γ) {i : Nat} {a : MetaArity S},
    as[i]? = some a → ∃ x : Term S (a.1 ++ Γ) a.2, (children (lowerArgs xs))[i]? = some (lower x)
  | _, .nil, _, _, found => by simp at found
  | _, .cons x _, 0, _, found => by
      obtain rfl := Option.some.inj found
      exact ⟨x, rfl⟩
  | _, .cons _ rest, _ + 1, _, found => exists_child rest found

theorem length_children : ∀ {as : List (MetaArity S)} (xs : Args S as Γ), (children (lowerArgs xs)).length = as.length
  | _, .nil => rfl
  | _, .cons _ rest => congrArg Nat.succ (length_children rest)

/-- Arguments are given by their trees. -/
theorem args_of_children : ∀ {as : List (MetaArity S)} (xs ys : Args S as Γ),
    children (lowerArgs xs) = children (lowerArgs ys) → xs = ys
  | _, .nil, .nil, _ => rfl
  | _, .cons x xs, .cons y ys, same => by
      obtain ⟨first, others⟩ := List.cons.inj same
      rw [lower_injective x y first, args_of_children xs ys others]

end Mettapedia.OSLF.Binding.CommonABT
