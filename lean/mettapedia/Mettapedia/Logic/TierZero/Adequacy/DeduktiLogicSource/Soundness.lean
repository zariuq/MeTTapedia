module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Encoding

/-!
# What the page derives holds in the λΠ-calculus modulo rewriting

A signature `Θ` adds three things to the page (`Declared Θ`): a constant has its type, a defined constant is
equal to its definition, and the two sides of a rewrite rule are equal, whatever expressions are put for the
variables of the rule. With these and the inferences of equality the page derives sequents with variables and
hypotheses.

Such a sequent holds in the λΠ-calculus modulo `Θ` (`Valid`) if the following is true in every context and for
all terms put for its variables: if the hypotheses are true of these terms, so is the conclusion. Here
`t ∈ A` means that `t` has the type `A` modulo `Θ`, and `l == r` that the two are convertible. The calculus
has the inferences of the page in this sense (`valid_closed`), and those of equality (`valid_equality`), so
what the page derives holds (`valid_of_derives`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0 Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory Conv RootStep Step HasType LambdaPiModulo lift_zero)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open HypotheticalJudgments (JudgmentAt)
open FamilyFormation (below equation equations Instances EqualityLaw Equality DerivesWith writtenHyps_eq)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} (nm : B.Names → String) (Θ : Theory)
  {Γ : List (Ty H V)}

/-! ## What a judgment says -/

/-- The first of two terms has the second as its type. -/
def Typing (Δ : Ctx) : List LF.Term → Prop
  | [t, A] => LambdaPiModulo Θ Δ t A
  | _ => False

/-- Two terms are convertible. -/
def Convertible : List LF.Term → Prop
  | [l, r] => Conv Θ l r
  | _ => False

/-- What a judgment of the page says in the context `Δ`, for given terms of its variables. The page uses no
other judgment of the framework than equations. -/
def Says (Δ : Ctx) (ν : Env Γ) : J B Γ → Prop
  | ⟨⟨.inl _, _⟩, xs⟩ => Typing Θ Δ (readArgs nm ν xs)
  | ⟨⟨.inr (.holds .equation), _⟩, xs⟩ => Convertible Θ (readArgs nm ν xs)
  | ⟨⟨.inr _, _⟩, _⟩ => False

section
variable {Δ : Ctx} {ν : Env Γ}

theorem says_typed (t A : T B Γ expr) :
    Says nm Θ Δ ν (typed t A) = LambdaPiModulo Θ Δ (read nm ν t) (read nm ν A) := by kernel_rfl

theorem says_equation {s : Ty H V} (l r : T B Γ s) :
    Says nm Θ Δ ν (equation (js := judgments) l r) = Conv Θ (read nm ν l) (read nm ν r) := by kernel_rfl
end

variable {Θ}

section
variable (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
include bodies

theorem convertible_lift {a b : Ty H V} : ∀ {vs : List LF.Term}, Convertible Θ vs →
    Convertible Θ (atPlaces (lift 1) 0 [([], a), ([], b)] vs)
  | [_, _], h => Conv.lift bodies h 1 0
  | [], h => h
  | [_], h => h.elim
  | _ :: _ :: _ :: _, h => h.elim

include types

theorem typing_lift {Δ : Ctx} (A : LF.Term) {a b : Ty H V} : ∀ {vs : List LF.Term}, Typing Θ Δ vs →
    Typing Θ (A :: Δ) (atPlaces (lift 1) 0 [([], a), ([], b)] vs)
  | [_, _], h => HasType.weaken bodies types A h
  | [], h => h
  | [_], h => h.elim
  | _ :: _ :: _ :: _, h => h.elim

/-- What is said remains true in a longer context. -/
theorem says_weaken {Δ : Ctx} {ν : Env Γ} (A : LF.Term) :
    (j : J B Γ) → Says nm Θ Δ ν j → Says nm Θ (A :: Δ) (ν.push [expr])
      (show J B ([expr] ++ Γ) from JudgmentAt.weaken [expr] j)
  | ⟨⟨.inl (0 : Fin 1), τ⟩, xs⟩, h =>
    have same := (readArgs_rename nm (Γ := Γ) (Δ := expr :: Γ) (fun _ x => .succ x) (ν.push [expr]) xs).trans
      (readArgs_uniform nm (uniform_lift 1) 0 ν xs)
    kernel! (congrArg (Typing Θ (A :: Δ)) same).mpr (kernel! typing_lift bodies types A
      (a := (expr : Ty H (Parameter [])).subst τ) (b := (expr : Ty H (Parameter [])).subst τ) h)
  | ⟨⟨.inr (.holds .equation), τ⟩, xs⟩, h =>
    have same := (readArgs_rename nm (Γ := Γ) (Δ := expr :: Γ) (fun _ x => .succ x) (ν.push [expr]) xs).trans
      (readArgs_uniform nm (uniform_lift 1) 0 ν xs)
    kernel! (congrArg (Convertible Θ) same).mpr (kernel! convertible_lift bodies
      (a := τ ⟨"A", by decide⟩) (b := τ ⟨"B", by decide⟩) h)
  | ⟨⟨.inr (.holds .step), _⟩, _⟩, h => h
  | ⟨⟨.inr .path, _⟩, _⟩, h => h
  | ⟨⟨.inr .apart, _⟩, _⟩, h => h

end

/-! ## Sequents that hold -/

variable (Θ) in
/-- A sequent of the page holds in the λΠ-calculus modulo `Θ`: in every context and for all terms of its
variables, sorts for its universes, the conclusion is true if the hypotheses are. -/
def Valid (q : Query Judged B) : Prop :=
  ∀ (Δ : Ctx) (ν : Env q.context), Sorted ν → (∀ j ∈ q.hypotheses, Says nm Θ Δ ν j) → Says nm Θ Δ ν q.conclusion

section
variable (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) {Δ : Ctx} {ν : Env Γ} {hs : Facts Judged B Γ}
include bodies types

theorem below_says (A : LF.Term) (holds : ∀ j ∈ hs, Says nm Θ Δ ν j) :
    ∀ j ∈ below expr hs, Says nm Θ (A :: Δ) (ν.push [expr]) j := by
  intro j mem
  obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
  exact says_weaken nm bodies types A i (holds i original)

theorem assuming_says (A : T B Γ expr) (holds : ∀ j ∈ hs, Says nm Θ Δ ν j) :
    ∀ j ∈ assuming A hs, Says nm Θ (read nm ν A :: Δ) (ν.push [expr]) j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | mem
  · rw [says_typed, read_weaken]
    exact .var rfl
  · exact below_says nm bodies types _ holds j mem
end

theorem product_sort (u : LF.Srt) :
    (⟨.type, u, u⟩ : LFProfile.ProductRule) ∈ LFProfile.standardLF.products := by
  cases u
  · exact .head _
  · exact .tail _ (.head _)

/-- **The λΠ-calculus modulo `Θ` has β and the five inferences of the page.** -/
theorem valid_closed (exprs : ∀ i, (B.arity i).2 = expr) (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) :
    Closed (Valid nm Θ) where
  hypothesis mem _ _ _ holds := holds _ mem
  beta hs A t a Δ ν _ _ := by
    rw [says_equation, read_App, read_Lam, read_inst]
    exact .beta _ _ _
  «universe» hs Δ ν _ _ := by
    rw [says_typed, read_sort, read_sort, read_type, read_kind]
    exact .sort rfl
  product hs A P s typeA typeP Δ ν sorted holds := by
    have typeA := typeA Δ ν sorted holds
    have typeP := typeP _ (ν.push [expr]) sorted.push (assuming_says nm bodies types A holds)
    obtain ⟨u, same⟩ := read_univ nm exprs sorted s
    rw [says_typed, read_sort, read_type] at typeA
    rw [says_typed, read_sort, read_weaken, same] at typeP
    rw [says_typed, read_Pi, read_sort, same]
    exact .pi typeA typeP (product_sort u)
  abstraction hs A t P s typeA typeP typeT Δ ν sorted holds := by
    have typeA := typeA Δ ν sorted holds
    have typeP := typeP _ (ν.push [expr]) sorted.push (assuming_says nm bodies types A holds)
    have typeT := typeT _ (ν.push [expr]) sorted.push (assuming_says nm bodies types A holds)
    obtain ⟨u, same⟩ := read_univ nm exprs sorted s
    rw [says_typed, read_sort, read_type] at typeA
    rw [says_typed, read_sort, read_weaken, same] at typeP
    rw [says_typed] at typeT
    rw [says_typed, read_Lam, read_Pi]
    exact .lam typeA typeP (product_sort u) typeT
  application hs f a A P typeF typeA Δ ν sorted holds := by
    have typeF := typeF Δ ν sorted holds
    have typeA := typeA Δ ν sorted holds
    rw [says_typed, read_Pi] at typeF
    rw [says_typed] at typeA
    rw [says_typed, read_App, read_inst]
    exact .app typeF typeA
  conversion hs t A A' s typeT same typeA Δ ν sorted holds := by
    have typeT := typeT Δ ν sorted holds
    have same := same Δ ν sorted holds
    have typeA := typeA Δ ν sorted holds
    obtain ⟨u, sort⟩ := read_univ nm exprs sorted s
    rw [says_typed] at typeT
    rw [says_equation] at same
    rw [says_typed, read_sort, sort] at typeA
    rw [says_typed]
    exact .conv typeT same typeA

/-! ### Equality -/

theorem former_convertible : (i : Fin 6) → {vs ws : List LF.Term} → List.Forall₂ (Conv Θ) vs ws →
    Conv Θ (former i vs) (former i ws)
  | 0, _, _, _ => .refl _
  | 1, _, _, _ => .refl _
  | 2, _, _, .nil => .refl _
  | 2, _, _, .cons h .nil => h
  | 2, _, _, .cons _ (.cons _ _) => .refl _
  | 3, _, _, .nil => .refl _
  | 3, _, _, .cons _ .nil => .refl _
  | 3, _, _, .cons h (.cons k .nil) => .pi h k
  | 3, _, _, .cons _ (.cons _ (.cons _ _)) => .refl _
  | 4, _, _, .nil => .refl _
  | 4, _, _, .cons _ .nil => .refl _
  | 4, _, _, .cons h (.cons k .nil) => .lam h k
  | 4, _, _, .cons _ (.cons _ (.cons _ _)) => .refl _
  | 5, _, _, .nil => .refl _
  | 5, _, _, .cons _ .nil => .refl _
  | 5, _, _, .cons h (.cons k .nil) => .app h k
  | 5, _, _, .cons _ (.cons _ (.cons _ _)) => .refl _

/-- An operation of the page has its arguments below no binder, or below one for an expression. -/
theorem places_simple : (i : Fin 6) → (τ : Parameter (constructors.get i).names → Ty H V) →
    ∀ p ∈ Occurrence.arity Constructor.fields (ds := Terms) ⟨.inl i, τ⟩, p.1 = [] ∨ p.1 = [expr]
  | 0, _ => kernel! show ∀ p ∈ ([] : List (List (Ty H V) × Ty H V)), p.1 = [] ∨ p.1 = [expr] by simp
  | 1, _ => kernel! show ∀ p ∈ ([] : List (List (Ty H V) × Ty H V)), p.1 = [] ∨ p.1 = [expr] by simp
  | 2, _ => kernel! show ∀ p ∈ ([([], univ)] : List (List (Ty H V) × Ty H V)), p.1 = [] ∨ p.1 = [expr] by simp
  | 3, _ => kernel! show ∀ p ∈ ([([], expr), ([expr], expr)] : List (List (Ty H V) × Ty H V)),
      p.1 = [] ∨ p.1 = [expr] by simp
  | 4, _ => kernel! show ∀ p ∈ ([([], expr), ([expr], expr)] : List (List (Ty H V) × Ty H V)),
      p.1 = [] ∨ p.1 = [expr] by simp
  | 5, _ => kernel! show ∀ p ∈ ([([], expr), ([], expr)] : List (List (Ty H V) × Ty H V)),
      p.1 = [] ∨ p.1 = [expr] by simp

section
variable (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
include bodies types

theorem arguments_convertible {Δ : Ctx} {ν : Env Γ} (sorted : Sorted ν) {hs : Facts Judged B Γ}
    (holds : ∀ j ∈ hs, Says nm Θ Δ ν j) : {places : List (List (Ty H V) × Ty H V)} →
      (xs ys : Args (ParametricSource.ParameterTerms Terms B) places Γ) →
        (∀ p ∈ places, p.1 = [] ∨ p.1 = [expr]) → (∀ q ∈ equations hs xs ys, Valid nm Θ q) →
          List.Forall₂ (Conv Θ) (readArgs nm ν xs) (readArgs nm ν ys)
  | _, .nil, .nil, _, _ => .nil
  | _, .cons (bs := bs) (s := s) x xs, .cons y ys, simple, all => by
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp all
    refine .cons ?_ (arguments_convertible sorted holds xs ys (fun p mem => simple p (.tail _ mem)) rest)
    obtain rfl | rfl : bs = [] ∨ bs = [expr] := simple _ (.head _)
    · have h := first Δ ν sorted fun j mem => holds j ((writtenHyps_eq hs).subst (motive := (j ∈ ·)) mem)
      exact (says_equation nm Θ (Γ := Γ) (s := s) x y).mp h
    · have h := first (.srt .type :: Δ) (ν.push [expr]) sorted.push (below_says nm bodies types _ holds)
      exact (says_equation nm Θ (Γ := expr :: Γ) (s := s) x y).mp h

theorem valid_congr {hs : Facts Judged B Γ} {s : Ty H V} :
    (o : (ParametricSource.ParameterTerms Terms B).Op s) →
      (xs ys : Args (ParametricSource.ParameterTerms Terms B) ((ParametricSource.ParameterTerms Terms B).arity o) Γ) →
        (∀ q ∈ equations hs xs ys, Valid nm Θ q) →
          Valid nm Θ ⟨Γ, hs, equation (js := judgments) (.op o xs) (.op o ys)⟩
  | .inr (.mk _), _, _, _, _, _, _, _ => (says_equation nm Θ _ _).mpr (.refl _)
  | .inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩, xs, ys, all, _, _, sorted, holds => (says_equation nm Θ _ _).mpr
      (former_convertible i (arguments_convertible nm bodies types sorted holds xs ys (places_simple i τ) all))
  | .inl ⟨.declared ⟨.inr _, _⟩, _⟩, _, _, _, _, _, _, _ => (says_equation nm Θ _ _).mpr (.refl _)
  | .inl ⟨.lambda _ _, _⟩, _, _, _, _, _, _, _ => (says_equation nm Θ _ _).mpr (.refl _)
  | .inl ⟨.multiLambda _ _ _, _⟩, _, _, _, _, _, _, _ => (says_equation nm Θ _ _).mpr (.refl _)
  | .inl ⟨.substitute _ _, _⟩, _, _, _, _, _, _, _ => (says_equation nm Θ _ _).mpr (.refl _)
  | .inl ⟨.collection _ _ _, _⟩, _, _, _, _, _, _, _ => (says_equation nm Θ _ _).mpr (.refl _)

/-- **Convertibility has the inferences of equality.** -/
theorem valid_equality : Equality (js := judgments) (Valid (B := B) nm Θ) where
  refl _ _ _ _ _ _ _ := (says_equation nm Θ _ _).mpr (.refl _)
  symm h Δ ν sorted holds :=
    (says_equation nm Θ _ _).mpr (.symm _ _ ((says_equation nm Θ _ _).mp (h Δ ν sorted holds)))
  trans h k Δ ν sorted holds := (says_equation nm Θ _ _).mpr
    (.trans _ _ _ ((says_equation nm Θ _ _).mp (h Δ ν sorted holds)) ((says_equation nm Θ _ _).mp (k Δ ν sorted holds)))
  congr o _ _ all := valid_congr nm bodies types o _ _ all
end

/-! ## Signatures -/

variable (Θ) in
/-- **What a signature adds to the page**: the type of every constant, the equation between a defined constant
and its definition, and the equations between the two sides of every rewrite rule. The variables of a rule are
unknowns, for which any expressions can be put. -/
inductive Declared : Instances Judged (names (V := V))
  | constant {Γ : List (Ty H V)} (hs : Facts Judged names Γ) (κ : Choice Γ) {c : String} {A : LF.Term} :
      Θ.constType c = some A → Declared [] ⟨Γ, hs, typed (constant c) (encode κ A)⟩
  | definition {Γ : List (Ty H V)} (hs : Facts Judged names Γ) (κ : Choice Γ) {c : String} {t : LF.Term} :
      Θ.body c = some t → Declared [] ⟨Γ, hs, equation (js := judgments) (constant c) (encode κ t)⟩
  | rule {Γ : List (Ty H V)} (hs : Facts Judged names Γ) (κ : Choice Γ) {r : Mettapedia.GSLT.Dedukti.RewriteRule} :
      Θ.rule r → Declared [] ⟨Γ, hs, equation (js := judgments) (encode κ r.lhs) (encode κ r.rhs)⟩

theorem valid_declared (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) :
    Instances.Holds (Declared Θ) (Valid (V := V) self Θ) := by
  rintro _ _ (⟨hs, κ, found⟩ | ⟨hs, κ, found⟩ | @⟨_, hs, κ, r, member⟩) _ Δ ν _ _
  · rw [says_typed, read_encode_scoped (types _ _ found) (by simp)]
    exact .con found
  · rw [says_equation, read_encode_scoped (bodies _ _ found) (by simp)]
    exact .rel _ _ (.root (.delta found))
  · have chosen : ∀ i, read self ν (κ i) =
        Mettapedia.GSLT.Dedukti.instantiate (fun i => read self ν (κ i)) 0 (.var i) := fun i =>
      (lift_zero (read self ν (κ i)) 0).symm
    rw [says_equation, read_encode _ r.lhs 0 κ ν chosen, read_encode _ r.rhs 0 κ ν chosen]
    exact .rule member _

/-- **What the page derives with a signature holds in the λΠ-calculus modulo it.** -/
theorem valid_of_derives [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))}
    (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) {q : Query Judged (names (V := V))}
    (derived : DerivesWith (FamilyFormation.reconstructed signature) names C (EqualityLaw ⊔ Declared Θ) q) :
    Valid self Θ q :=
  (derives_iff _ q).mp derived _ (valid_closed self (fun _ => rfl) bodies types)
    ((Instances.holds_sup _ _ _).mpr
      ⟨(FamilyFormation.equality_iff _).mpr (valid_equality self bodies types), valid_declared bodies types⟩)

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
