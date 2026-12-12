module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ValueSorts
public import Mettapedia.GSLT.Compilation.PositionedEvaluation

/-!
# The licence of an evaluation declaration as a policy

An evaluation declaration gives each constructor its strict positions, in evaluation order. Its licence permits
descent into port `q` of a node when `q` is a position of the constructor's order and every earlier position of
the order holds a value. This is a function of the node's tag, its children and the port: a `Policy`. It reads
sibling values, so it is in general not a replacement map.

* `context_iff_lowered`: on the encoding of a source term, contracting a ready redex at a path permitted by the
  licence is exactly the declaration's step (redex rule and congruence), for every root contraction.
* `licence_top`: a declaration without strict positions has the licence `top`.
* `licence_bit`: the licence never descends into an unknown.
* `probe_refused`, `probe_tree`, `edit_instantiate`: a path that descends where the policy refuses reads nothing;
  a part of an encoded term is an encoded term; a substitution acts on an edit of an encoded term at the edited
  part only.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
open Mettapedia.GSLT.Compilation.PositionedEvaluation (reaction)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Metagraph (Path Edit)
open RuleSyntax.Metagraph.RulePositions (Policy probe ContextStep top)

variable (d : Declaration TermView.ofPattern)

/-- Whether child `q` holds a value. -/
def settled (xs : List Tree) (q : Nat) : Bool := (xs[q]?).any (valueLike d)

/-- Whether port `q` is reached along an evaluation order: it is a position of the order, and every earlier
position of the order holds a value. -/
def reaches (xs : List Tree) (q : Nat) : List Nat → Bool
  | [] => false
  | first :: later => first == q || (settled d xs first && reaches xs q later)

/-- **The licence of an evaluation declaration**: a function of the node's constructor, children and port. -/
def licence : Policy := fun tg xs q =>
  match name tg with
  | some c => reaches d xs q (d.strict c)
  | none => false

theorem settled_trees (args : List Pattern) (q : Nat) :
    settled d (args.map tree) q = true ↔ ∃ v, args[q]? = some v ∧ d.isValue v = true := by
  unfold settled
  rw [List.getElem?_map]
  cases args[q]? with
  | none => simp
  | some v => simp [valueLike_tree]

/-- The licence at an encoded application is the premise of the declaration's congruence rule. -/
theorem reaches_iff (args : List Pattern) (q : Nat) : ∀ order : List Nat,
    reaches d (args.map tree) q order = true ↔
      ∃ i : Nat, order[i]? = some q ∧
        ∀ j : Nat, j < i → ∀ q' : Nat, order[j]? = some q' → ∃ v, args[q']? = some v ∧ d.isValue v = true
  | [] => by simp [reaches]
  | first :: later => by
      rw [reaches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, settled_trees, reaches_iff args q later]
      constructor
      · rintro (rfl | ⟨value, i, at', earlier⟩)
        · exact ⟨0, rfl, fun j below => absurd below (Nat.not_lt_zero j)⟩
        · refine ⟨i + 1, by simpa using at', fun j below q' at'' => ?_⟩
          cases j with
          | zero =>
              obtain rfl : first = q' := by simpa using at''
              exact value
          | succ j => exact earlier j (Nat.lt_of_succ_lt_succ below) q' (by simpa using at'')
      · rintro ⟨i, at', earlier⟩
        cases i with
        | zero => exact .inl (by simpa using at')
        | succ i =>
            exact .inr ⟨earlier 0 (Nat.succ_pos i) first rfl, i, by simpa using at',
              fun j below q' at'' => earlier (j + 1) (Nat.succ_lt_succ below) q' (by simpa using at'')⟩

theorem licence_tree (c : String) (args : List Pattern) (q : Nat) :
    licence d (tag c) (args.map tree) q = reaches d (args.map tree) q (d.strict c) := by
  simp [licence]

/-- **The licence never descends into an unknown.** -/
theorem licence_bit (b : Bool) (xs : List Tree) (q : Nat) : licence d [b] xs q = false := by
  simp [licence, name_bit]

/-- **Without strict positions the licence is `top`**: no descent at all. -/
theorem licence_top (lazy : ∀ c, d.strict c = []) : licence d = top := by
  funext tg xs q
  unfold licence top
  cases name tg with
  | none => rfl
  | some c => simp [lazy c, reaches]

/-! ## Parts and edits of encoded terms -/

/-- **A path that descends where the policy refuses reads nothing.** -/
theorem probe_refused {m : Policy} {tg : KolmogorovComplexity.BinString} {xs : List Tree} {i : Nat}
    (refused : m tg xs i = false) (p : Path) : probe m (.node tg xs) (i :: p) = none := by
  simp [probe, refused]

/-- **A part of an encoded term is an encoded term**, under every policy. -/
theorem probe_tree (m : Policy) : ∀ (p : Path) (s : Pattern) (a : Tree), probe m (tree s) p = some a → ∃ r, a = tree r
  | [], s, a, read => ⟨s, by simpa [probe] using read.symm⟩
  | i :: p, s, a, read => by
      cases s with
      | apply c args =>
          simp only [tree_apply, probe] at read
          split at read
          · rw [List.getElem?_map] at read
            cases at' : args[i]? with
            | none => simp [at'] at read
            | some x =>
                rw [at'] at read
                exact probe_tree m p x a (by simpa using read)
          · cases read
      | bvar _ => simp [tree, probe] at read
      | fvar _ => simp [tree, probe] at read
      | lambda _ _ => simp [tree, probe] at read
      | multiLambda _ _ _ => simp [tree, probe] at read
      | subst _ _ => simp [tree, probe] at read
      | collection _ _ _ => simp [tree, probe] at read

/-- **A substitution acts on an edit of an encoded term at the edited part only.** -/
theorem edit_instantiate (τ : Bool → List Tree → Tree) {t : Tree} {p : Path} {u v : Tree} (edit : Edit t p u v) :
    ∀ s : Pattern, t = tree s → Edit t p (instantiate τ u) (instantiate τ v) := by
  induction edit with
  | root t u => exact fun _ _ => .root _ _
  | child get _ ih =>
      intro s eq
      cases s with
      | apply c args =>
          rw [tree_apply] at eq
          obtain ⟨rfl, rfl⟩ := node_inj eq.symm
          rw [List.getElem?_map] at get
          obtain ⟨x, at', rfl⟩ := Option.map_eq_some_iff.mp get
          have inner := ih x rfl
          have fixed : (args.map tree).map (instantiate τ) = args.map tree := by
            rw [List.map_map]
            exact List.map_congr_left fun a _ => instantiate_tree τ a
          rw [instantiate_node, List.map_set, fixed]
          exact .child (by rw [List.getElem?_map, at']; rfl) inner
      | bvar _ => simp [tree] at eq
      | fvar _ => simp [tree] at eq
      | lambda _ _ => simp [tree] at eq
      | multiLambda _ _ _ => simp [tree] at eq
      | subst _ _ => simp [tree] at eq
      | collection _ _ _ => simp [tree] at eq

/-! ## Exactness against the declaration's step -/

/-- A contraction at a licensed path of an encoded term is a step of the declaration. -/
theorem lowered_of_context (root : Pattern → Pattern → Prop) {t : Tree} {p : Path} {z : Tree}
    (step : ContextStep (licence d) (reaction d root) t p z) :
    ∀ s : Pattern, t = tree s → ∃ v, d.Lowered root s v ∧ tree v = z := by
  induction step with
  | root contracts =>
      rintro s rfl
      obtain ⟨r, u, same, rfl, ready, rooted⟩ := contracts
      obtain rfl := tree_injective same
      exact ⟨u, .rule ready rooted, rfl⟩
  | child get allowed _ ih =>
      intro s eq
      cases s with
      | apply c args =>
          rw [tree_apply] at eq
          obtain ⟨rfl, rfl⟩ := node_inj eq.symm
          rw [List.getElem?_map] at get
          obtain ⟨x, at', rfl⟩ := Option.map_eq_some_iff.mp get
          obtain ⟨y, lowered, rfl⟩ := ih x rfl
          rw [licence_tree] at allowed
          obtain ⟨index, strictAt, earlier⟩ := (reaches_iff d args _ _).mp allowed
          refine ⟨.apply c (args.set _ y), Declaration.Lowered.congruence strictAt earlier at' lowered, ?_⟩
          rw [tree_apply, List.map_set]
      | bvar _ => simp [tree] at eq
      | fvar _ => simp [tree] at eq
      | lambda _ _ => simp [tree] at eq
      | multiLambda _ _ _ => simp [tree] at eq
      | subst _ _ => simp [tree] at eq
      | collection _ _ _ => simp [tree] at eq

/-- A step of the declaration is a contraction at a licensed path of the encoded term. -/
theorem context_of_lowered (root : Pattern → Pattern → Prop) {s v : TermView.ofPattern.Term}
    (step : d.Lowered root s v) :
    ∃ p, ContextStep (licence d) (reaction d root) (tree s) p (tree v) := by
  induction step with
  | rule ready rooted => exact ⟨[], .root ⟨_, _, rfl, rfl, ready, rooted⟩⟩
  | @congruence c args i q x y strictAt earlier argument _ ih =>
      obtain ⟨p, inner⟩ := ih
      refine ⟨q :: p, ?_⟩
      show ContextStep _ _ (tree (.apply c args)) _ (tree (.apply c (args.set q y)))
      rw [tree_apply, tree_apply, List.map_set]
      refine .child (by rw [List.getElem?_map, argument]; rfl) ?_ inner
      rw [licence_tree]
      exact (reaches_iff d args q (d.strict c)).mpr ⟨i, strictAt, earlier⟩

/-- **The licence is the declaration's evaluation contexts**: on an encoded term, contracting a ready redex at a
path the licence permits is exactly the declaration's step, and the result is an encoded term. -/
theorem context_iff_lowered (root : Pattern → Pattern → Prop) (s : Pattern) (z : Tree) :
    (∃ p, ContextStep (licence d) (reaction d root) (tree s) p z) ↔ ∃ v, d.Lowered root s v ∧ tree v = z :=
  ⟨fun ⟨_, step⟩ => lowered_of_context d root step s rfl,
    fun ⟨_, step, same⟩ => same ▸ context_of_lowered d root step⟩

#print axioms context_iff_lowered
#print axioms licence_top
#print axioms licence_bit

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
