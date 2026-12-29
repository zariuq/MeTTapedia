module

public import Mettapedia.GSLT.Dedukti.Apartness
public import Mettapedia.GSLT.Dedukti.Commutativity
public import Mettapedia.GSLT.Dedukti.FactsOfPatterns

/-!
# Occurrences that no solution to a pattern can erase

A path from the root to a variable crosses applications headed by local names
or constants that have no defining equation. The function and argument of
each such application remain visible after instantiating the pattern.
An occurrence in an arbitrary argument of a defined function has no such
guarantee.

The two uses of a path have different hypotheses. Missing a required bound
variable is an obstruction even without normalization. A cycle through a
proper subterm excludes *normalizing* solutions. It suffices to normalize
one term on the cycle.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.PatternConflict

open Mettapedia.GSLT.LanguageDef LF
open LFTyping (lift subst)
open Commutativity (occurs subst_eq_of_occurs_eq_false)
open Mettapedia.Logic.Relation (Confluent IsNormal IsNormalFormOf)

variable {θ : Theory} {d k i : Nat} {s : Bool} {a b f g x y z n : Term}

/-- The head is a bound name or a constant that cannot unfold. -/
inductive Firm (θ : Theory) (d : Nat) : Term → Prop where
  | bound {i : Nat} : i < d → Firm θ d (.var i)
  | symbol {c : String} : ¬ θ.Defines c → Firm θ d (.con c)
  | app {f a : Term} : Firm θ d f → Firm θ d (.app f a)

theorem Firm.neutral (σ : Nat → Term) (h : Firm θ d f) :
    Neutral θ (instantiate σ d f) := by
  induction h with
  | bound small => rw [instantiate, ite_eq_left small]; exact .var _
  | symbol fixed => exact .con fixed
  | app _ ih => exact .app _ ih

/-- A position in the pattern. The flag records a proper descent. -/
inductive At (θ : Theory) (d i : Nat) : Term → Bool → Prop where
  | here : At θ d i (.var i) false
  | function {f a : Term} {s : Bool} : Firm θ d f → At θ d i f s → At θ d i (.app f a) true
  | argument {f a : Term} {s : Bool} : Firm θ d f → At θ d i a s → At θ d i (.app f a) true

/-- The subterm visible at such a position in an instance. -/
inductive Inside (θ : Theory) : Term → Bool → Term → Prop where
  | here {x : Term} : Inside θ x false x
  | function {f a x : Term} {s : Bool} :
      Neutral θ f → Inside θ f s x → Inside θ (.app f a) true x
  | argument {f a x : Term} {s : Bool} :
      Neutral θ f → Inside θ a s x → Inside θ (.app f a) true x

theorem At.inside (σ : Nat → Term) (h : At θ d i x s) :
    Inside θ (instantiate σ d x) s (instantiate σ d (.var i)) := by
  induction h with
  | here => exact .here
  | function firm _ ih => exact .function (firm.neutral σ) ih
  | argument firm _ ih => exact .argument (firm.neutral σ) ih

/-- Lifting cannot put an occurrence inside the gap it just opened. -/
theorem gap (t : Term) (lo : k ≤ i) (hi : i < k + d) : occurs i (lift d k t) = false := by
  induction t generalizing i k with
  | var j =>
    simp only [lift, occurs, beq_eq_false_iff_ne]
    split <;> omega
  | srt | con => rfl
  | pi _ _ left right | lam _ _ left right =>
    simp only [lift, occurs, left lo hi, right (Nat.succ_le_succ lo)
      (show i + 1 < (k + 1) + d by omega), Bool.or_self]
  | app _ _ left right => simp only [lift, occurs, left lo hi, right lo hi, Bool.or_self]

/-- A substitution can mention a local name only through the arguments
already supplied at the pattern occurrence. -/
theorem local_occurs (σ : Nat → Term) (t : Term) (h : i < d) :
    occurs i (instantiate σ d t) = occurs i t := by
  induction t generalizing i d with
  | var j =>
    simp only [instantiate]
    split
    · rfl
    · rw [gap _ (Nat.zero_le i) (by omega)]
      simp [occurs, show j ≠ i by omega]
  | srt | con => rfl
  | pi _ _ left right | lam _ _ left right =>
    simp only [instantiate, occurs, left h, right (Nat.succ_lt_succ h)]
  | app _ _ left right => simp only [instantiate, occurs, left h, right h]

theorem neutral_subst (h : Neutral θ f) (i j : Nat) :
    Neutral θ (subst i (.var j) f) := by
  induction h with
  | var =>
    simp only [subst]
    split
    · exact .var _
    · split <;> exact .var _
  | con fixed => exact .con fixed
  | app _ _ ih => exact .app _ ih

/-- Conversion after each of two substitutions forces conversion at the
distinguished occurrence. -/
theorem Inside.cancel (conf : Confluent (Step θ)) (head : θ.Headed)
    (position : Inside θ x s y) (u v : Nat)
    (eq : Conv θ (subst i (.var u) x) (subst i (.var v) x)) :
    Conv θ (subst i (.var u) y) (subst i (.var v) y) := by
  induction position with
  | here => exact eq
  | @function f a _ _ stable _ ih | @argument f a _ _ stable _ ih =>
    have parts := (conv_app_iff conf
      ((Neutral.app (subst i (.var u) a) (neutral_subst stable i u)).rootStable head)
      ((Neutral.app (subst i (.var v) a) (neutral_subst stable i v)).rootStable head)).mp eq
    first | exact ih parts.1 | exact ih parts.2

theorem missing (conf : Confluent (Step θ)) (head : θ.Headed) (closed : θ.ClosedBodies)
    (bound : i < d) (path : At θ d i a s) (absent : occurs i b = false) (σ : Nat → Term) :
    ¬ Conv θ (instantiate σ d a) (instantiate σ d b) := by
  intro eq
  have found := path.inside σ
  rw [show instantiate σ d (.var i) = .var i by rw [instantiate, ite_eq_left bound]] at found
  have one := eq.subst closed i (.var 0)
  have two := eq.subst closed i (.var 1)
  rw [subst_eq_of_occurs_eq_false _ i (.var 1) (.var 0)
    ((local_occurs σ b bound).trans absent)] at two
  have clash := found.cancel (i := i) conf head 0 1 (.trans _ _ _ one (.symm _ _ two))
  simp only [subst, ite_true] at clash
  exact not_conv_of_normal conf (var_normal head 0) (var_normal head 1) (by decide) clash

/-! ## A strict edge on a cycle -/

/-- Confluence transports one given normal form across a conversion.
No normalization assumption on the second term is required. -/
theorem transport (conf : Confluent (Step θ)) (eq : Conv θ x y)
    (nf : IsNormalFormOf (Step θ) x n) : IsNormalFormOf (Step θ) y n := by
  obtain ⟨z, first, second⟩ :=
    (conv_iff_joinable conf).mp (.trans _ _ _ (.symm _ _ eq) nf.eqvGen)
  rw [nf.2.reflTransGen_eq second] at first
  exact ⟨first, nf.2⟩

/-- Subterms selected through a rigid spine have normal forms at the same
positions. Crossing even one application buys a strict decrease. -/
theorem Inside.descend (head : θ.Headed) (path : Inside θ x s y)
    (nf : IsNormalFormOf (Step θ) x n) :
    ∃ m, IsNormalFormOf (Step θ) y m ∧ sizeOf m + s.toNat ≤ sizeOf n := by
  induction path generalizing n with
  | here => exact ⟨n, nf, Nat.le_refl _⟩
  | @function f a _ _ stable _ ih =>
    obtain ⟨f', a', rfl, fstep, _⟩ := ((stable.app a).rootStable head).app_inv nf.1
    have fn : IsNormal (Step θ) f' := fun _ step => nf.2 _ (step.plug (.appFunction .hole a'))
    obtain ⟨m, norm, le⟩ := ih ⟨fstep, fn⟩
    exact ⟨m, norm, by simp only [Term.app.sizeOf_spec, Bool.toNat_true]; omega⟩
  | @argument f a _ _ stable _ ih =>
    obtain ⟨f', a', rfl, _, astep⟩ := ((stable.app a).rootStable head).app_inv nf.1
    have an : IsNormal (Step θ) a' := fun _ step => nf.2 _ (step.plug (.appArgument f' .hole))
    obtain ⟨m, norm, le⟩ := ih ⟨astep, an⟩
    exact ⟨m, norm, by simp only [Term.app.sizeOf_spec, Bool.toNat_true]; omega⟩

/-- A pattern equation can give an alias or a proper dependency. -/
def Link (θ : Theory) (x y : Term) : Prop :=
  ∃ t s, Conv θ x t ∧ Inside θ t s y

theorem Link.of_conv (h : Conv θ x y) : Link θ x y := ⟨y, false, h, .here⟩

theorem Link.nonincreasing (conf : Confluent (Step θ)) (head : θ.Headed)
    (chain : Relation.ReflTransGen (Link θ) x y) (nf : IsNormalFormOf (Step θ) x n) :
    ∃ m, IsNormalFormOf (Step θ) y m ∧ sizeOf m ≤ sizeOf n := by
  induction chain with
  | refl => exact ⟨n, nf, Nat.le_refl _⟩
  | tail _ step ih =>
    obtain ⟨t, s, eq, path⟩ := step
    obtain ⟨m, norm, before⟩ := ih
    obtain ⟨u, last, bound⟩ := path.descend head (transport conf eq norm)
    exact ⟨u, last, by omega⟩

/-- One strict edge rules out *every* finite path back to a normalizing
source, even through aliases. -/
theorem cycle (conf : Confluent (Step θ)) (head : θ.Headed)
    (eq : Conv θ x z) (strict : Inside θ z true y)
    (back : Relation.ReflTransGen (Link θ) y x) : ¬ IsNormalFormOf (Step θ) x n := by
  intro nf
  obtain ⟨m, sub, smaller⟩ := strict.descend head (transport conf eq nf)
  obtain ⟨u, last, bound⟩ := Link.nonincreasing conf head back sub
  have same := normal_form_unique conf last.1 last.2 nf.1 nf.2
  rw [same] at bound
  simp only [Bool.toNat_true] at smaller
  omega

theorem At.solution (σ : Nat → Term) (position : At θ 0 i a s)
    (eq : Conv θ x (inst σ a)) : Link θ x (σ i) := by
  have inside := position.inside σ
  rw [show instantiate σ 0 (.var i) = σ i from inst_var σ i] at inside
  exact ⟨_, s, eq, inside⟩

theorem At.impossible (conf : Confluent (Step θ)) (head : θ.Headed)
    (σ : Nat → Term) (position : At θ 0 i a true) (eq : Conv θ x (inst σ a))
    (back : Relation.ReflTransGen (Link θ) (σ i) x) :
    ¬ IsNormalFormOf (Step θ) x n := by
  have inside := position.inside σ
  rw [show instantiate σ 0 (.var i) = σ i from inst_var σ i] at inside
  exact cycle conf head eq inside back

/-! ## Separating examples -/

namespace Examples

/-- A pattern variable outside a binder cannot supply the binder's name. -/
theorem scope (σ : Nat → Term) :
    ¬ Conv Theory.empty (.app (.con "s") (.var 0))
      (.app (.con "s") (lift 1 0 (σ 0))) := by
  have fixed : Firm Theory.empty 1 (.con "s") :=
    .symbol (by simp [Theory.Defines, Theory.empty])
  have position : At Theory.empty 1 0 (.app (.con "s") (.var 0)) true :=
    .argument fixed .here
  exact missing (confluent_of_orthogonal Theory.empty_orthogonal) Theory.empty_headed
    (by intro c t h; cases h) (by decide) position (b := .app (.con "s") (.var 1)) rfl σ

/-- Passing the variable as an argument changes the answer. -/
theorem supplied (θ : Theory) :
    Conv θ (.app (.con "s") (.var 0))
      (instantiate (fun _ => .lam (.con "A") (.var 0)) 1
        (.app (.con "s") (.app (.var 1) (.var 0)))) :=
  .symm _ _ (Conv.app (.refl _) (Conv.beta (.con "A") (.var 0) (.var 0)))

/-- A confluent recursive definition whose reduct contains the source. -/
def unfoldOnce : RewriteRule := ⟨.con "r", .app (.con "s") (.con "r")⟩
def recursiveTheory := Theory.ofSig [] [unfoldOnce]

theorem orthogonal : recursiveTheory.Orthogonal :=
  orthogonal_of_check [unfoldOnce] (fun _ membership => membership) (fun _ => rfl) (by decide)

theorem unfolds : Conv recursiveTheory (.con "r") (.app (.con "s") (.con "r")) := by
  have h := Conv.rule (theory := recursiveTheory) (rule := unfoldOnce)
    (List.mem_singleton.mpr rfl) Term.var
  simpa [unfoldOnce] using h

/-- Even orthogonality leaves the recursive solution possible. The
conclusion is exactly failure of normalization at this term. -/
theorem infinite (m : Term) :
    ¬ IsNormalFormOf (Step recursiveTheory) (.con "r") m := by
  have fixed : Neutral recursiveTheory (.con "s") := .con (by
    simp [Theory.Defines, recursiveTheory, Theory.ofSig, LFTyping.lookupBody, unfoldOnce, headConst])
  exact cycle (confluent_of_orthogonal orthogonal) orthogonal.leftAlgebraic.headed
    unfolds (.argument fixed .here) .refl

end Examples

end Mettapedia.GSLT.Dedukti.PatternConflict
