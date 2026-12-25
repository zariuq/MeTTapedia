module

public import Mettapedia.GSLT.Dedukti.SumRules
public import Mettapedia.GSLT.Core.WebSemanticsControls
public import Mettapedia.GSLT.GraphTheory.Interpretation
public import Mathlib.Algebra.Group.Pointwise.Set.Lattice

/-!
# The λΠ-calculus modulo rewriting in graph models

To show that two terms are not convertible one compares their normal forms, and this needs that computing is confluent.
The rules of a symbol that is associative and commutative have no normal forms. Here terms are read in a graph model
instead. A term stands for a set of tokens: an abstraction for the finite observations of its body, and a type for no
token at all.

* `Models.conv`: where the constants are read such that the definitions and the rewrite rules hold, convertible terms
  have the same reading. So terms with different readings are not convertible, whatever the rules are.
* `binary`, `pointwise`: a symbol for a continuous function of two arguments, and for an operation on tokens.
* `addition`: a symbol that adds, in a model whose tokens can be added. It satisfies the rules of a symbol that is
  associative and commutative (`addition_commutes`, `addition_associates`), and a term that stands for zero is its unit
  (`addition_absorbs`). A sum of constants that stand for one number each stands for the sum of these numbers. So two
  sums with different parts can be told apart.
* `valueAt`: a symbol that applies its argument to a fixed one. It takes a constant function to its value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.GraphModels

open Mettapedia.GSLT.Core (GraphModel)
open Mettapedia.GSLT.GraphTheory (Env)
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0)
open Mettapedia.GSLT.LanguageDef.LFContextualBetaEta (Context)

variable {D : GraphModel} (constants : String → Set D.Carrier)

/-- **The tokens that a term stands for**, where `ρ` reads the variables. A type stands for no token. -/
noncomputable def reading (ρ : Env D) : Term → Set D.Carrier
  | .srt _ => ∅
  | .con name => constants name
  | .var index => ρ index
  | .pi _ _ => ∅
  | .lam _ body => D.abstraction fun argument => reading (ρ.extend argument) body
  | .app function argument => D.apply (reading ρ function) (reading ρ argument)

/-! ## Substitution -/

theorem reading_lift (term : Term) (ρ : Env D) (amount cutoff : Nat) :
    reading constants ρ (lift amount cutoff term) = reading constants (ρ.skip D cutoff amount) term := by
  induction term generalizing ρ cutoff with
  | srt _ => rfl
  | con _ => rfl
  | pi _ _ _ _ => rfl
  | var n =>
      simp only [lift, reading, Env.skip]
      split <;> rfl
  | lam _ body _ ih =>
      simp only [lift, reading]
      congr 1
      funext argument
      rw [ih, Env.skip_extend]
  | app _ _ function argument => simp only [lift, reading, function, argument]

/-- A term below a new variable keeps its reading. -/
theorem reading_lift_extend (term : Term) (ρ : Env D) (argument : Set D.Carrier) :
    reading constants (ρ.extend argument) (lift 1 0 term) = reading constants ρ term := by
  rw [reading_lift, Env.skip_extend_zero]

theorem reading_subst (term replacement : Term) (ρ : Env D) (index : Nat) :
    reading constants ρ (subst index replacement term) =
      reading constants (ρ.insert D index (reading constants ρ replacement)) term := by
  induction term generalizing ρ index replacement with
  | srt _ => rfl
  | con _ => rfl
  | pi _ _ _ _ => rfl
  | var n =>
      simp only [subst, reading, Env.insert]
      split_ifs <;> first | rfl | omega
  | lam _ body _ ih =>
      simp only [subst, reading]
      congr 1
      funext argument
      rw [ih, reading_lift_extend, Env.insert_extend]
  | app _ _ function argument => simp only [subst, reading, function, argument]

/-- Terms for all free variables, below `depth` binders. -/
theorem reading_instantiate (assignment : Nat → Term) (term : Term) (ρ : Env D) (depth : Nat) :
    reading constants ρ (instantiate assignment depth term) = reading constants (fun index =>
      if index < depth then ρ index else reading constants (fun n => ρ (n + depth)) (assignment (index - depth)))
      term := by
  induction term generalizing ρ depth with
  | srt _ => rfl
  | con _ => rfl
  | pi _ _ _ _ => rfl
  | var n =>
      simp only [instantiate, reading]
      split
      · rfl
      · rw [reading_lift]
        congr 1
  | lam _ body _ ih =>
      simp only [instantiate, reading]
      congr 1
      funext argument
      rw [ih]
      congr 1
      funext index
      cases index with
      | zero => rfl
      | succ n =>
          refine if_congr Nat.succ_lt_succ_iff rfl ?_
          rw [Nat.succ_sub_succ]
          rfl
  | app _ _ function argument => simp only [instantiate, reading, function, argument]

/-- **An instance of a term** has the reading of the term where the variables stand for the readings of its terms. -/
theorem reading_inst (assignment : Nat → Term) (term : Term) (ρ : Env D) :
    reading constants ρ (inst assignment term) =
      reading constants (fun index => reading constants ρ (assignment index)) term :=
  reading_instantiate constants assignment term ρ 0

/-! ## Computing -/

private theorem continuous_at {ι α : Type*} [Preorder α] (i : ι) : ScottContinuous fun f : ι → α => f i :=
  fun _ _ _ _ least => isLUB_pi.mp least i

private theorem continuous_pi {ι α β : Type*} [Preorder α] [Preorder β] (f : α → ι → β)
    (each : ∀ i, ScottContinuous fun a => f a i) : ScottContinuous f := by
  intro family nonempty directed value least
  refine isLUB_pi.mpr fun i => ?_
  simpa only [Set.image_image, Function.comp_def, Function.eval] using each i nonempty directed least

/-- A reading is continuous in the readings of the variables. -/
theorem reading_continuous (term : Term) : ScottContinuous fun ρ : Env D => reading constants ρ term := by
  induction term with
  | srt _ => exact ScottContinuous.const _
  | con _ => exact ScottContinuous.const _
  | pi _ _ _ _ => exact ScottContinuous.const _
  | var n => exact continuous_at n
  | lam _ body _ ih =>
      exact ScottContinuous.comp (f := fun ρ : Env D => fun argument => reading constants (ρ.extend argument) body)
        (g := D.abstraction)
        (continuous_pi _ fun argument => (Env.scottContinuous_extend_outer D argument).comp ih)
        D.scottContinuous_abstraction
  | app _ _ function argument => exact (function.prodMk argument).comp D.scottContinuous_apply_pair

theorem reading_beta (domain body argument : Term) (ρ : Env D) :
    reading constants ρ (.app (.lam domain body) argument) = reading constants ρ (subst0 argument body) := by
  have continuous : ScottContinuous fun x => reading constants (ρ.extend x) body :=
    (Env.scottContinuous_extend_argument D ρ).comp (reading_continuous constants body)
  simp only [reading]
  rw [D.apply_abstraction _ continuous, subst0, reading_subst, Env.insert_zero]

/-- Parts with the same reading can be exchanged. -/
theorem reading_plug (context : Context) {source target : Term}
    (same : ∀ ρ : Env D, reading constants ρ source = reading constants ρ target) :
    ∀ ρ : Env D, reading constants ρ (context.plug source) = reading constants ρ (context.plug target) := by
  induction context with
  | hole => exact same
  | piDomain _ _ _ => exact fun _ => rfl
  | piBody _ _ _ => exact fun _ => rfl
  | lamDomain _ _ _ => exact fun _ => rfl
  | lamBody _ _ ih => intro ρ; simp only [Context.plug, reading, ih]
  | appFunction _ _ ih => intro ρ; simp only [Context.plug, reading, ih]
  | appArgument _ _ ih => intro ρ; simp only [Context.plug, reading, ih]

/-- **The constants are read such that the definitions and the rewrite rules of a theory hold.** -/
structure Models (theory : Theory) : Prop where
  body : ∀ name term, theory.body name = some term → ∀ ρ : Env D, constants name = reading constants ρ term
  rule : ∀ r, theory.rule r → ∀ ρ : Env D, reading constants ρ r.lhs = reading constants ρ r.rhs

variable {constants}

/-- **Convertible terms have the same reading.** -/
theorem Models.conv {theory : Theory} (models : Models constants theory) {left right : Term}
    (convertible : Conv theory left right) (ρ : Env D) :
    reading constants ρ left = reading constants ρ right := by
  induction convertible with
  | rel _ _ step =>
      cases step with
      | inContext context root =>
          refine reading_plug constants context (fun ρ => ?_) ρ
          cases root with
          | beta domain body argument => exact reading_beta constants domain body argument ρ
          | delta found => exact models.body _ _ found ρ
          | rule assignment member =>
              rw [reading_inst, reading_inst]
              exact models.rule _ member _
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-! ## A symbol that takes functions to values -/

/-- The tokens of a symbol that applies its argument to `x`. -/
def valueAt (x : Set D.Carrier) : Set D.Carrier := D.abstraction fun f => D.apply f x

theorem apply_valueAt (x f : Set D.Carrier) : D.apply (valueAt x) f = D.apply f x := by
  have continuous : ScottContinuous fun f : Set D.Carrier => D.apply f x :=
    (ScottContinuous.id.prodMk (ScottContinuous.const x)).comp D.scottContinuous_apply_pair
  exact D.apply_abstraction _ continuous f

/-- A constant function is taken to its value. -/
theorem apply_valueAt_const (x y : Set D.Carrier) : D.apply (valueAt x) (D.abstraction fun _ => y) = y :=
  (apply_valueAt x _).trans (D.apply_abstraction (fun _ : Set D.Carrier => y) (ScottContinuous.const y) x)

/-! ## A symbol with two arguments -/

/-- The tokens of a symbol that takes `x` and `y` to `f x y`. -/
def binary (f : Set D.Carrier → Set D.Carrier → Set D.Carrier) : Set D.Carrier :=
  D.abstraction fun x => D.abstraction (f x)

theorem apply_binary {f : Set D.Carrier → Set D.Carrier → Set D.Carrier}
    (left : ∀ y, ScottContinuous fun x => f x y) (right : ∀ x, ScottContinuous (f x)) (x y : Set D.Carrier) :
    D.apply (D.apply (binary f) x) y = f x y := by
  have outer : ScottContinuous fun x => D.abstraction (f x) :=
    (continuous_pi _ left).comp D.scottContinuous_abstraction
  rw [binary, D.apply_abstraction _ outer, D.apply_abstraction _ (right x)]

private theorem continuous_of_unions {α β : Type*} {f : Set α → Set β} (unions : ∀ S, f (⋃₀ S) = ⋃ s ∈ S, f s) :
    ScottContinuous f := by
  intro family _ _ value least
  rw [least.unique (isLUB_sSup family), show sSup family = ⋃₀ family from rfl, unions, ← Set.sUnion_image]
  exact isLUB_sSup _

/-- The tokens of a symbol for an operation on tokens: from two sets it makes the set of all values. -/
def pointwise (op : D.Carrier → D.Carrier → D.Carrier) : Set D.Carrier := binary (Set.image2 op)

theorem apply_pointwise (op : D.Carrier → D.Carrier → D.Carrier) (x y : Set D.Carrier) :
    D.apply (D.apply (pointwise op) x) y = Set.image2 op x y :=
  apply_binary (fun y => continuous_of_unions fun S => Set.image2_sUnion_left op S y)
    (fun x => continuous_of_unions fun S => Set.image2_sUnion_right op x S) x y

/-! ### A symbol that adds -/

section Addition
open scoped Pointwise
variable [AddCommMonoid D.Carrier]

variable (D) in
/-- **The tokens of a symbol that adds**: the sum of two sets has the sums of their tokens. -/
def addition : Set D.Carrier := pointwise (· + ·)

theorem apply_addition (x y : Set D.Carrier) : D.apply (D.apply (addition D) x) y = x + y :=
  (apply_pointwise _ x y).trans Set.image2_add

variable {c : String} (adds : constants c = addition D) (ρ : Env D)
include adds

/-- **A sum stands for the sums of the tokens of its parts.** -/
theorem reading_sum (x y : Term) :
    reading constants ρ (sum c x y) = reading constants ρ x + reading constants ρ y := by
  simp only [reading, adds, apply_addition]

theorem addition_commutes :
    reading constants ρ (commutes c).lhs = reading constants ρ (commutes c).rhs := by
  simp only [commutes, reading_sum adds, add_comm]

theorem addition_associates :
    reading constants ρ (associates c).lhs = reading constants ρ (associates c).rhs := by
  simp only [associates, reading_sum adds, add_assoc]

theorem addition_absorbs {u : Term} (zero : ∀ ρ : Env D, reading constants ρ u = 0) :
    reading constants ρ (absorbs c u).lhs = reading constants ρ (absorbs c u).rhs := by
  simp only [absorbs, reading_sum adds, zero, add_zero]
end Addition

/-! ## Numbers as tokens -/

/-- In this model the tokens are the natural numbers. -/
abbrev Token : Type := Core.GraphModel.naturalModel.Carrier

instance : AddCommMonoid Token := inferInstanceAs (AddCommMonoid Nat)

/-- The set with one number. -/
def number (n : Nat) : Set Token := ({n} : Set Nat)

theorem number_injective {m n : Nat} (same : number m = number n) : m = n := Set.singleton_injective (α := Nat) same

theorem pointwise_number (op : Nat → Nat → Nat) (m n : Nat) :
    Set.image2 (α := Token) (β := Token) (γ := Token) op (number m) (number n) = number (op m n) :=
  Set.image2_singleton (α := Nat) (β := Nat) (γ := Nat)

end Mettapedia.GSLT.Dedukti.GraphModels
