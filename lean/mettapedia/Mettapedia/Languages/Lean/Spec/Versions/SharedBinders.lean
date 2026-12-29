module

public import Mettapedia.Languages.Lean.Spec.Versions.MinorSelection
public import Mettapedia.Languages.Lean.Spec.NestedNaturality

/-!
# The shared domains of recursor signatures and equations

A signature binds the parameters, motives and minors with products. An
equation binds the same telescope with abstractions. The field types
and the indices after that boundary need not agree. The observation
uses all the domains, including domains that are themselves propositions.
It survives the restoration of a nested family at its original parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Recursors

open Lean4Lean Expr Nested

/-- Compare exactly the first `n` domains, keeping their binder order. -/
def shared : Nat → Expr → Expr → Bool
  | 0, _, _ => true
  | n+1, .forallE A T, .lam B v => decide (A = B) && shared n T v
  | _+1, _, _ => false

theorem shared_prefix (xs : List Expr) (T v : Expr) :
    shared xs.length (forallTel xs T) (lamTel xs v) = true := by
  induction xs with
  | nil => rfl
  | cons A xs ih => simp [shared, forallTel, lamTel, ih]

theorem shared_iff (n : Nat) (T v : Expr) :
    shared n T v = true ↔ ∃ xs : List Expr, xs.length = n ∧
      ∃ U w, T = forallTel xs U ∧ v = lamTel xs w := by
  constructor
  · intro test
    induction n generalizing T v with
    | zero => exact ⟨[], rfl, T, v, rfl, rfl⟩
    | succ n ih =>
      cases T <;> try contradiction
      cases v <;> try contradiction
      rename_i A U B w
      rw [shared, Bool.and_eq_true, decide_eq_true_eq] at test
      obtain ⟨rfl, next⟩ := test
      obtain ⟨xs, length, T, v, rfl, rfl⟩ := ih U w next
      exact ⟨A :: xs, by simp [length], T, v, rfl, rfl⟩
  · rintro ⟨xs, rfl, U, w, rfl, rfl⟩
    exact shared_prefix xs U w

/-- An altered domain cannot be hidden behind a long matching prefix.
Changing only the bodies has no effect on this observation. -/
theorem changed_domain (xs : List Expr) {A B : Expr} (different : A ≠ B) (U w : Expr) :
    shared (xs.length+1) (forallTel xs (.forallE A U)) (lamTel xs (.lam B w)) = false := by
  induction xs with
  | nil => simp [forallTel, lamTel, shared, different]
  | cons C xs ih => simp [forallTel, lamTel, shared, ih]

/-- Restoration acts only after the common parameters. The other domains
are restored at increasing depths, equally in the type and the equation. -/
theorem shared_restored (p : Expansion) {T v : Expr} {n : Nat}
    (inside : p.auxiliary.nparams ≤ n) (ok : shared n T v = true) :
    shared n (restoreForall p T) (restoreLambda p v) = true := by
  obtain ⟨xs, rfl, U, w, rfl, rfl⟩ := (shared_iff _ _ _).mp ok
  let ps := xs.take p.auxiliary.nparams
  let tail := xs.drop p.auxiliary.nparams
  have count : ps.length = p.auxiliary.nparams := by simp [ps, Nat.min_eq_left inside]
  have split : xs = ps ++ tail := (List.take_append_drop _ _).symm
  rw [split, forallTel_append, lamTel_append, restoreForall, restoreLambda,
    ← count, peelForall_forallTel, peelLam_lamTel]
  simp only [restore_forallTel, restore_lamTel, ← forallTel_append, ← lamTel_append]
  rw [← show (ps ++ restoreTel p 0 tail).length = (ps ++ tail).length by simp]
  exact shared_prefix _ _ _

variable (d : InductDecl) (q : Policy)

theorem Policy.shared_rhs (j m : Nat) (c : Constructor) :
    shared (d.nparams + d.ntypes + d.nminors) (q.signature d j) (q.rhs d m c) = true := by
  unfold signature rhs
  rw [forallTel_append, lamTel_append, ← q.prefix_length d]
  exact shared_prefix _ _ _

/-- The selected branch and the common binders are independent necessary
conditions on every rule, including those for auxiliary recursors. -/
theorem Policy.shared_rule {j : Nat} {r : RecRule} (present : r ∈ q.rules d j) :
    shared (d.nparams + d.ntypes + d.nminors) (q.signature d j) r.rhs = true := by
  unfold rules at present
  split at present
  · obtain ⟨⟨⟨_, c⟩, m⟩, _, rfl⟩ := List.mem_map.mp present
    exact q.shared_rhs d j m c
  · contradiction

theorem Policy.shared_nested (p : Expansion) {j : Nat} {r : RecRule}
    (present : r ∈ q.rules p.auxiliary j) :
    shared (p.auxiliary.nparams + p.auxiliary.ntypes + p.auxiliary.nminors)
      (restoreForall p (q.signature p.auxiliary j)) (restoreLambda p r.rhs) = true :=
  shared_restored p (by omega) (q.shared_rule p.auxiliary present)

/-- Number of fields and induction hypotheses accepted by a minor. -/
def inputs : Expr → Nat
  | .forallE _ B => inputs B + 1
  | _ => 0

/-- Look up the selected domain by its position, rather than assuming
a minor belongs to the constructor for the first family in the block. -/
def fullCall (depth fields : Nat) (type rhs : Expr) : Bool :=
  match peelForall depth type, peelLam (depth + fields) rhs with
  | some (ds, _), some (_, e) =>
    match unApp e with
    | (.bvar i, args) =>
      fields ≤ i && i < depth + fields &&
        (ds[depth + fields - (i+1)]?).any fun minor => inputs minor == args.length
    | _ => false
  | _, _ => false

private theorem inputs_lift (t : Expr) (k b : Nat) :
    inputs (t.liftN k b) = inputs t := by
  induction t generalizing b <;> simp [Expr.liftN, inputs, *]

private theorem inputs_forall (xs : List Expr) (t : Expr) :
    inputs (forallTel xs t) = xs.length + inputs t := by
  induction xs with
  | nil => simp [forallTel]
  | cons a xs ih => simp only [forallTel, inputs, ih, List.length_cons]; omega

theorem Policy.minor_inputs (j : Nat) (c : Constructor) :
    inputs (q.minor d j c) = c.fields.length + (InductDecl.recFields c.fields).length := by
  simp [Policy.minor, inputs_forall, inputs]

private theorem indep_inputs {xs : List Expr} {i : Nat} {t : Expr}
    (mem : xs[i]? = some t) (k : Nat) :
    ((indepTel k xs)[i]?).map inputs = some (inputs t) := by
  induction xs generalizing k i with
  | nil => simp at mem
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at mem
      subst t
      simp [inputs_lift]
    | succ i =>
      simp at mem
      simpa using ih mem (k+1)

theorem Policy.chosen_domain {j m : Nat} {c : Constructor} (mem : d.ctors[m]? = some (j,c)) :
    ((q.prefixTel d)[d.nparams + d.ntypes + m]?).map inputs =
      some (c.fields.length + (InductDecl.recFields c.fields).length) := by
  have length : (d.params.map (q.liftLevels d) ++ q.motives d).length = d.nparams + d.ntypes := by
    simp [Policy.motives, InductDecl.nparams]
  rw [Policy.prefixTel, List.getElem?_append_right (by rw [length]; omega),
    length, Nat.add_sub_cancel_left, ← q.minor_inputs d j c]
  apply indep_inputs
  rw [List.getElem?_map, mem]
  rfl

theorem Policy.full_rhs {j m : Nat} {c : Constructor} (mem : d.ctors[m]? = some (j,c)) :
    fullCall (d.nparams + d.ntypes + d.nminors) c.fields.length
      (q.signature d j) (q.rhs d m c) = true := by
  have bound : m < d.nminors := (List.getElem?_eq_some_iff.mp mem).1
  have depth := q.prefix_length d
  let fs := liftTel (d.ntypes + d.nminors) 0 (c.fields.map fun f => q.liftLevels d f.type)
  have length : (q.prefixTel d ++ fs).length = (q.prefixTel d).length + c.fields.length := by
    simp [fs]
  let i := c.fields.length + (d.nminors - 1 - m)
  have lo : c.fields.length ≤ i := by unfold i; omega
  have hi : i < (q.prefixTel d).length + c.fields.length := by unfold i; omega
  have index : (q.prefixTel d).length + c.fields.length - (i + 1) = d.nparams + d.ntypes + m := by
    unfold i
    omega
  have line := q.chosen_domain d mem
  obtain ⟨minor, atMinor, count⟩ := Option.map_eq_some_iff.mp line
  unfold fullCall Policy.signature Policy.rhs
  rw [forallTel_append, ← depth, peelForall_forallTel, ← length, peelLam_lamTel]
  simp only [unApp_appN, unApp, length]
  change (decide (c.fields.length ≤ i) && decide (i < (q.prefixTel d).length + c.fields.length) &&
    ((q.prefixTel d)[(q.prefixTel d).length + c.fields.length - (i + 1)]?).any _) = true
  rw [index, atMinor]
  simp [lo, hi, count]

theorem Policy.full_rule {j : Nat} {r : RecRule} (present : r ∈ q.rules d j) :
    fullCall (d.nparams + d.ntypes + d.nminors) r.nfields (q.signature d j) r.rhs = true := by
  unfold rules at present
  split at present
  · obtain ⟨⟨⟨k,c⟩,m⟩, kept, rfl⟩ := List.mem_map.mp present
    obtain ⟨inside, test⟩ := List.mem_filter.mp kept
    obtain rfl : k = j := of_decide_eq_true test
    exact q.full_rhs d (List.mem_zipIdx_iff_getElem?.mp inside)
  · contradiction

/-- The selected minor is the same in these two terms. One omits
a required argument. Checking only the variable would miss this. -/
theorem full_controls (A : Expr) :
    let T := forallTel [.forallE A (.forallE A A)] A
    let r := fun xs => lamTel [.forallE A (.forallE A A), A] (appN (.bvar 1) xs)
    inputs A = 0 →
    fullCall 1 1 T (r [.bvar 0, .bvar 0]) = true ∧
    fullCall 1 1 T (r [.bvar 0]) = false := by
  dsimp only
  intro h
  change ((inputs (.forallE A (.forallE A A)) == 2) = true ∧
    (inputs (.forallE A (.forallE A A)) == 1) = false)
  simp [inputs, h]

end Mettapedia.Languages.Lean.Spec.Recursors
