module

public import Mettapedia.Languages.HOLLight.RuleModuleComponents

/-!
# Generic join-semilattice `(join-unit UNIT)` law soundness

Proves the algebraic fast-path laws for the generic `rulec` `(law NAME JUDGMENT (join-unit UNIT) ...)`
wrapper, which short-circuits a 2-argument join judgment `J : S × S → S` over an identity sort `S`
with unit constructor `UNIT` before consulting the memo table or rules:

* `J(a, a) = a` (idempotence)
* `J(UNIT, b) = b` (left unit)
* `J(a, UNIT) = a` (right unit)
* `J(a, b) = J(b, a)` (commutativity: canonical pointer-order argument normalization before memo lookup)

Instantiated for radix binary tries (`nil | node Bool L R`, matching `ns.union` in both
`MM0Kernel.module` and `MegalodonKernel.module`), and composed with `memo2_sound` from
`RuleModuleComponents`.
-/

@[expose] public section

namespace Mettapedia.Languages.HOLLight.RuleModuleJoinLaws

/-- Generic radix binary trie over a bit-indexed key space (isomorphic to `IdSet` in
`MM0Kernel.module` and `NameSet` in `MegalodonKernel.module`). -/
inductive RadixTrie
  | nil
  | node (present : Bool) (left right : RadixTrie)
  deriving DecidableEq, Repr

/-- Membership test on a radix trie for a bit path (`false` = left, `true` = right). -/
def RadixTrie.has : RadixTrie → List Bool → Bool
  | .nil, _ => false
  | .node b _ _, [] => b
  | .node _ l _, false :: rest => l.has rest
  | .node _ _ r, true :: rest => r.has rest

/-- Exact structural union on a radix trie (`ns.union` / `ns.union.go`). -/
def RadixTrie.union : RadixTrie → RadixTrie → RadixTrie
  | .nil, b => b
  | a, .nil => a
  | .node b1 l1 r1, .node b2 l2 r2 =>
    .node (b1 || b2) (l1.union l2) (r1.union r2)

/-- Membership distributes over `RadixTrie.union`. -/
theorem RadixTrie.has_union (a b : RadixTrie) (p : List Bool) :
    (a.union b).has p = (a.has p || b.has p) := by
  induction a generalizing b p with
  | nil => simp [RadixTrie.union, RadixTrie.has]
  | node b1 l1 r1 ihl ihr =>
    cases b with
    | nil => simp [RadixTrie.union, RadixTrie.has]
    | node b2 l2 r2 =>
      cases p with
      | nil => rfl
      | cons bit rest =>
        cases bit
        · simpa [RadixTrie.union, RadixTrie.has] using ihl l2 rest
        · simpa [RadixTrie.union, RadixTrie.has] using ihr r2 rest

/-- Left unit law: `union nil b = b`. -/
theorem RadixTrie.union_nil_left (b : RadixTrie) :
    RadixTrie.union .nil b = b := rfl

/-- Right unit law: `union a nil = a`. -/
theorem RadixTrie.union_nil_right (a : RadixTrie) :
    RadixTrie.union a .nil = a := by
  cases a <;> rfl

/-- Idempotence law: `union a a = a`. -/
theorem RadixTrie.union_idem (a : RadixTrie) :
    RadixTrie.union a a = a := by
  induction a with
  | nil => rfl
  | node b l r ihl ihr =>
    simp [RadixTrie.union, ihl, ihr]

/-- Commutativity law: `union a b = union b a`. -/
theorem RadixTrie.union_comm (a b : RadixTrie) :
    RadixTrie.union a b = RadixTrie.union b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | node b1 l1 r1 ihl ihr =>
    cases b with
    | nil => rfl
    | node b2 l2 r2 =>
      simp [RadixTrie.union, Bool.or_comm, ihl l2, ihr r2]

/-- Generic `(join-unit UNIT)` wrapper function over any binary operation `f : α → α → α`,
parameterized by an arbitrary ordering predicate `swap : α → α → Bool` modeling pointer-order
canonicalization `(uintptr_t)a0 > (uintptr_t)a1` before consulting the memo table. -/
def joinUnitWrapper [DecidableEq α] (unit : α) (swap : α → α → Bool) (f : α → α → α) (a b : α) : α :=
  if a = b || b = unit then a
  else if a = unit then b
  else if swap a b then f b a
  else f a b

/-- Soundness of `(join-unit UNIT)`: whenever `f` is a commutative idempotent join with unit
`unit`, the fast-path + canonical-order wrapper equals `f` on every pair `(a, b)` for any `swap`. -/
theorem joinUnitWrapper_eq [DecidableEq α] {unit : α} {f : α → α → α}
    (hidem : ∀ a, f a a = a) (hl : ∀ b, f unit b = b) (hr : ∀ a, f a unit = a)
    (hcomm : ∀ a b, f a b = f b a) (swap : α → α → Bool) (a b : α) :
    joinUnitWrapper unit swap f a b = f a b := by
  unfold joinUnitWrapper
  by_cases h1 : a = b
  · subst h1; simp [hidem]
  · by_cases h2 : b = unit
    · subst h2; simp [hr]
    · by_cases h3 : a = unit
      · subst h3; simp [h1, h2, hl]
      · cases swap a b <;> simp [h1, h2, h3, hcomm]

/-- Instantiation for `RadixTrie.union` with unit `RadixTrie.nil` and any ordering predicate. -/
theorem radixTrie_joinUnit_sound (swap : RadixTrie → RadixTrie → Bool) (a b : RadixTrie) :
    joinUnitWrapper .nil swap RadixTrie.union a b = RadixTrie.union a b :=
  joinUnitWrapper_eq RadixTrie.union_idem RadixTrie.union_nil_left RadixTrie.union_nil_right
    RadixTrie.union_comm swap a b

/-! ## Positive and negative examples -/

/-- Positive example: `joinUnitWrapper` agrees with `RadixTrie.union` on equal, nil, and swapped tries. -/
example :
    let t := RadixTrie.node true (.node false .nil .nil) .nil
    let u := RadixTrie.node false (.node true .nil .nil) .nil
    joinUnitWrapper .nil (fun _ _ => true) RadixTrie.union t t = t ∧
    joinUnitWrapper .nil (fun _ _ => true) RadixTrie.union .nil t = t ∧
    joinUnitWrapper .nil (fun _ _ => true) RadixTrie.union t .nil = t ∧
    joinUnitWrapper .nil (fun _ _ => true) RadixTrie.union t u = RadixTrie.union t u := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Negative example: when `a ≠ b` and neither is `nil`, `joinUnitWrapper` does not short-circuit
to either argument and returns the genuine union. -/
example :
    let a := RadixTrie.node true .nil .nil
    let b := RadixTrie.node false (.node true .nil .nil) .nil
    joinUnitWrapper .nil (fun _ _ => false) RadixTrie.union a b ≠ a ∧
    joinUnitWrapper .nil (fun _ _ => false) RadixTrie.union a b ≠ b ∧
    (joinUnitWrapper .nil (fun _ _ => false) RadixTrie.union a b).has [] = true ∧
    (joinUnitWrapper .nil (fun _ _ => false) RadixTrie.union a b).has [false] = true := by
  decide

end Mettapedia.Languages.HOLLight.RuleModuleJoinLaws
