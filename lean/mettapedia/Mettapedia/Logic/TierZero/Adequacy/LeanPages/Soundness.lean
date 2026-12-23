module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.Encoding
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Developments
public import Mettapedia.Logic.TierZero.Adequacy.LeanPres
public import Lean4Lean.Theory.Typing.Lemmas

/-!
# What Lean's core page derives holds in Lean's typed equality

An environment gives the page a set of closed facts (`Line`): two levels with the same values are equal, a constant has
its type at equal levels, and an equation holds at all levels. They are lines of a development (`Lines`), judgments
without premises that hold in every context. With these lines the page derives sequents with variables and hypotheses.

Such a sequent holds in Lean's typed equality (`Valid`) if the following is true in every context and for all values put
for its variables: if the hypotheses are true of these values, so is the conclusion. Here `e ≡ f : A` is lean4lean's
judgment `VEnv.IsDefEq`. `x ∈ A` says that `x` is a variable of the context and `A` its type, and `l ≈ m` that the two
levels are well formed and have the same values.

Typed equality has the eleven inferences in this sense (`valid_closed`) and contains the lines (`valid_lines`), so what
the page derives holds (`valid_of_derives`). Hypotheses are needed below binders, and there typed equality has to be
weakened. The terms of the environment have to be closed for this, and nothing else is asked of it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core

open Lean4Lean (VExpr VLevel VEnv VConstant VDefEq Lookup Ctx.LiftN)
open LeanCore (EnvClosed)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs (Lines ClosedJudgment everywhere)
open Mettapedia.OSLF.Binding
open GuardedPremises (Query Facts)
open HypotheticalJudgments (JudgmentAt)
open FamilyFormation (below Instances DerivesWith)

variable {V : Type} {Γ : List (Ty H V)}

/-! ## Weakening typed equality -/

/-- **Typed equality is kept by `n` further variables below `k` others**, in every environment of closed terms. -/
theorem isDefEq_liftN {env : VEnv} {U : Nat} (closed : EnvClosed env) {Δ Δ' : List VExpr} {e f A : VExpr} {n k : Nat}
    (more : Ctx.LiftN n k Δ Δ') (h : env.IsDefEq U Δ e f A) :
    env.IsDefEq U Δ' (e.liftN n k) (f.liftN n k) (A.liftN n k) := by
  induction h generalizing k Δ' with
  | bvar found => exact .bvar (found.weakN more)
  | symm _ ih => exact .symm (ih more)
  | trans _ _ ih ih' => exact .trans (ih more) (ih' more)
  | sortDF wf wf' same => exact .sortDF wf wf' same
  | constDF found wf wf' length same =>
    rw [(closed.constants _ _ found).instL.liftN_eq (Nat.zero_le _)]
    exact .constDF found wf wf' length same
  | appDF _ _ ih ih' => exact VExpr.liftN_inst_hi .. ▸ .appDF (ih more) (ih' more)
  | lamDF _ _ ih ih' => exact .lamDF (ih more) (ih' more.succ)
  | forallEDF _ _ ih ih' => exact .forallEDF (ih more) (ih' more.succ)
  | defeqDF _ _ ih ih' => exact .defeqDF (ih more) (ih' more)
  | beta _ _ ih ih' =>
    exact VExpr.liftN_inst_hi .. ▸ VExpr.liftN_instN_hi .. ▸ .beta (ih more.succ) (ih' more)
  | eta _ ih =>
    have h := VEnv.IsDefEq.eta (ih more)
    simp only [VExpr.liftN, Lean4Lean.liftVar_zero]
    rwa [← VExpr.lift_liftN']
  | proofIrrel _ _ _ ih ih' ih'' => exact .proofIrrel (ih more) (ih' more) (ih'' more)
  | extra found wf length =>
    obtain ⟨left, right, type⟩ := closed.defeqs _ found
    rw [left.instL.liftN_eq (Nat.zero_le _), right.instL.liftN_eq (Nat.zero_le _),
      type.instL.liftN_eq (Nat.zero_le _)]
    exact .extra found wf length

/-! ## What a judgment says -/

section
variable (env : VEnv) (U : Nat)

/-- What the three judgments of the page say of the values of their arguments, in the context `Δ`. -/
def Means (Δ : List VExpr) : (i : Fin 3) → (τ : Parameter (Judged.entry (.inl i)).names → Ty H V) →
    Values (Occurrence.arity Relation.fields (ds := Judged) ⟨.inl i, τ⟩) → Prop
  | 0, _ => kernel! fun (v : VExpr × VExpr × VExpr × Unit) => env.IsDefEq U Δ v.1 v.2.1 v.2.2.1
  | 1, _ => kernel! fun (v : VExpr × VExpr × Unit) => ∃ i, v.1 = .bvar i ∧ Lookup Δ i v.2.1
  | 2, _ => kernel! fun (v : VLevel × VLevel × Unit) => v.1.WF U ∧ v.2.1.WF U ∧ v.1 ≈ v.2.1

/-- What a judgment says in the context `Δ`, for given values of its variables. The page uses no judgment of the
framework. -/
def Says (Δ : List VExpr) (ν : Env Γ) : J names Γ → Prop
  | ⟨⟨.inl i, τ⟩, xs⟩ => Means env U Δ i τ (readArgs ν xs)
  | ⟨⟨.inr _, _⟩, _⟩ => False

variable (Δ : List VExpr) (ν : Env Γ)

theorem says_equal (e f A : T names Γ expr) :
    Says env U Δ ν (equal e f A) = env.IsDefEq U Δ (term ν e) (term ν f) (term ν A) := by kernel_rfl

theorem says_lookup (x A : T names Γ expr) :
    Says env U Δ ν (lookup x A) = ∃ i, term ν x = .bvar i ∧ Lookup Δ i (term ν A) := by kernel_rfl

theorem says_sameLevel (l m : T names Γ level) :
    Says env U Δ ν (sameLevel l m) =
      ((levelOf ν l).WF U ∧ (levelOf ν m).WF U ∧ levelOf ν l ≈ levelOf ν m) := by kernel_rfl

/-- A sequent of the page holds in Lean's typed equality: in every context and for all values of its variables, the
conclusion is true if the hypotheses are. -/
def Valid (q : Query Judged (names (V := V))) : Prop :=
  ∀ (Δ : List VExpr) (ν : Env q.context), (∀ j ∈ q.hypotheses, Says env U Δ ν j) → Says env U Δ ν q.conclusion
end

variable {env : VEnv} {U : Nat} (closed : EnvClosed env)
include closed

theorem means_lift {Δ : List VExpr} (A : VExpr) :
    (i : Fin 3) → (τ : Parameter (Judged.entry (.inl i)).names → Ty H V) →
      (v : Values (Occurrence.arity Relation.fields (ds := Judged) ⟨.inl i, τ⟩)) →
        Means env U Δ i τ v → Means env U (A :: Δ) i τ (atPlaces (fun n e => e.liftN 1 n) 0 _ v)
  | 0, _ => kernel! fun (v : VExpr × VExpr × VExpr × Unit) (h : env.IsDefEq U Δ v.1 v.2.1 v.2.2.1) =>
      isDefEq_liftN closed (.one (A := A)) h
  | 1, _ => kernel! fun (v : VExpr × VExpr × Unit) (h : ∃ i, v.1 = .bvar i ∧ Lookup Δ i v.2.1) =>
      show ∃ i, v.1.lift = .bvar i ∧ Lookup (A :: Δ) i v.2.1.lift from
        h.elim fun i h => ⟨i + 1, (congrArg VExpr.lift h.1).trans (congrArg VExpr.bvar Lean4Lean.liftVar_base'),
          .succ h.2⟩
  | 2, _ => kernel! fun (v : VLevel × VLevel × Unit) (h : v.1.WF U ∧ v.2.1.WF U ∧ v.1 ≈ v.2.1) => h

/-- What is said remains true in a longer context. -/
theorem says_weaken {Δ : List VExpr} {ν : Env Γ} (A : VExpr) :
    (j : J names Γ) → Says env U Δ ν j → Says env U (A :: Δ) (ν.push [expr])
      (show J names ([expr] ++ Γ) from JudgmentAt.weaken [expr] j)
  | ⟨⟨.inl i, τ⟩, xs⟩, h =>
    have same := (readArgs_rename (Γ := Γ) (Δ := expr :: Γ) (fun _ x => .succ x) (ν.push [expr]) xs).trans
      (readArgs_uniform (uniform_lift 1) 0 ν xs)
    kernel! (congrArg (Means env U (A :: Δ) i τ) same).mpr (means_lift closed A i τ _ h)
  | ⟨⟨.inr _, _⟩, _⟩, h => h

section
variable {Δ : List VExpr} {ν : Env Γ} {hs : Facts Judged names Γ}

theorem below_says (A : VExpr) (holds : ∀ j ∈ hs, Says env U Δ ν j) :
    ∀ j ∈ below expr hs, Says env U (A :: Δ) (ν.push [expr]) j := by
  intro j mem
  obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
  exact says_weaken closed A i (holds i original)

theorem assuming_says (A : T names Γ expr) (holds : ∀ j ∈ hs, Says env U Δ ν j) :
    ∀ j ∈ assuming A hs, Says env U (term ν A :: Δ) (ν.push [expr]) j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | mem
  · rw [says_lookup, term_weaken]
    exact ⟨0, rfl, .zero⟩
  · exact below_says closed _ holds j mem
end

/-! ## Typed equality has the inferences of the page -/

/-- **Lean's typed equality has the eleven inferences of the page**, in every environment of closed terms. -/
theorem valid_closed : Closed (Valid (V := V) env U) where
  hypothesis mem _ _ holds := holds _ mem
  «variable» h Δ ν holds := by
    obtain ⟨i, same, found⟩ := (says_lookup ..).mp (h Δ ν holds)
    rw [says_equal, same]
    exact .bvar found
  symmetry h Δ ν holds := by
    have h := h Δ ν holds
    rw [says_equal] at h ⊢
    exact .symm h
  transitivity h k Δ ν holds := by
    have h := h Δ ν holds
    have k := k Δ ν holds
    rw [says_equal] at h k ⊢
    exact .trans h k
  universes h Δ ν holds := by
    obtain ⟨wf, wf', same⟩ := (says_sameLevel ..).mp (h Δ ν holds)
    rw [says_equal, term_sort, term_sort, term_sort, levelOf_succ]
    exact .sortDF wf wf' same
  application h k Δ ν holds := by
    have h := h Δ ν holds
    have k := k Δ ν holds
    rw [says_equal, term_pi] at h
    rw [says_equal] at k
    rw [says_equal, term_app, term_app, term_inst]
    exact .appDF h k
  abstraction h k Δ ν holds := by
    have h := h Δ ν holds
    have k := k _ (ν.push [expr]) (assuming_says closed _ holds)
    rw [says_equal, term_sort] at h
    rw [says_equal] at k
    rw [says_equal, term_lam, term_lam, term_pi]
    exact .lamDF h k
  product h k Δ ν holds := by
    have h := h Δ ν holds
    have k := k _ (ν.push [expr]) (assuming_says closed _ holds)
    rw [says_equal, term_sort] at h
    rw [says_equal, term_sort, levelOf_weaken] at k
    rw [says_equal, term_pi, term_pi, term_sort, levelOf_imax]
    exact .forallEDF h k
  conversion h k Δ ν holds := by
    have h := h Δ ν holds
    have k := k Δ ν holds
    rw [says_equal, term_sort] at h
    rw [says_equal] at k ⊢
    exact .defeqDF h k
  beta h k Δ ν holds := by
    have h := h _ (ν.push [expr]) (assuming_says closed _ holds)
    have k := k Δ ν holds
    rw [says_equal] at h k
    rw [says_equal, term_app, term_lam, term_inst, term_inst]
    exact .beta h k
  eta h Δ ν holds := by
    have h := h Δ ν holds
    rw [says_equal, term_pi] at h
    rw [says_equal, term_lam, term_app, term_weaken, term_pi]
    exact .eta h
  irrelevance h k k' Δ ν holds := by
    have h := h Δ ν holds
    have k := k Δ ν holds
    have k' := k' Δ ν holds
    rw [says_equal, term_sort, levelOf_zero] at h
    rw [says_equal] at k k' ⊢
    exact .proofIrrel h k k'

/-! ## Environments -/

omit closed

/-- An expression for each index of a closed term. None is used. -/
def noVariable : Choice Γ := fun _ => sort levelZero

variable (env U) in
/-- **What an environment adds to the page**: levels with the same values are equal, a constant has its declared type at
equal levels, and an equation holds at all levels. The levels have at most `U` parameters. -/
inductive Line : ClosedJudgment Judged (names (V := V)) → Prop
  | level {l m : VLevel} : l.WF U → m.WF U → l ≈ m → Line (sameLevel (encodeLevel l) (encodeLevel m))
  | constant {c : Lean.Name} {ci : VConstant} {ls ms : List VLevel} : env.constants c = some ci →
      (∀ l ∈ ls, l.WF U) → (∀ m ∈ ms, m.WF U) → ls.length = ci.uvars → List.Forall₂ (· ≈ ·) ls ms →
        Line (equal (encode noVariable (.const c ls)) (encode noVariable (.const c ms))
          (encode noVariable (ci.type.instL ls)))
  | equation {df : VDefEq} {ls : List VLevel} : env.defeqs df → (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      Line (equal (encode noVariable (df.lhs.instL ls)) (encode noVariable (df.rhs.instL ls))
        (encode noVariable (df.type.instL ls)))

section
variable {Γ Γ' : List (Ty H V)} (r : Ren (ParametricSource.ParameterTerms Terms names) Γ Γ')

theorem renamed_equal (e f A : T names Γ expr) :
    SuppliedJudgments.renamed r (equal e f A) = equal (rename r e) (rename r f) (rename r A) := by kernel_rfl

theorem renamed_sameLevel (l m : T names Γ level) :
    SuppliedJudgments.renamed r (sameLevel l m) = sameLevel (rename r l) (rename r m) := by kernel_rfl
end

/-- A constant has no variables. -/
theorem closed_const (c : Lean.Name) (ls : List VLevel) : (VExpr.const c ls).ClosedN := trivial

/-- Levels are written in the same way in every context. -/
theorem everywhere_sameLevel (l m : VLevel) :
    everywhere Γ (sameLevel (encodeLevel l) (encodeLevel m)) = sameLevel (encodeLevel l) (encodeLevel m) :=
  (renamed_sameLevel _ _ _).trans (congrArg₂ sameLevel (rename_encodeLevel _ l) (rename_encodeLevel _ m))

/-- **Closed terms are written in the same way in every context**, whatever the expressions for the variables. -/
theorem everywhere_equal (κ : Choice Γ) {e f A : VExpr} (left : e.ClosedN) (right : f.ClosedN) (type : A.ClosedN) :
    everywhere Γ (equal (encode noVariable e) (encode noVariable f) (encode noVariable A)) =
      equal (encode κ e) (encode κ f) (encode κ A) := by
  refine (renamed_equal _ _ _ _).trans ?_
  rw [rename_encode, rename_encode, rename_encode]
  have none {κ' : Choice Γ} : ∀ i < 0, κ' i = κ i := fun _ none => absurd none (Nat.not_lt_zero _)
  rw [encode_congr e left none, encode_congr f right none, encode_congr A type none]

/-- The lines of an environment hold in Lean's typed equality. -/
theorem valid_lines (closed : EnvClosed env) :
    Instances.Holds (Lines (Line env U)) (Valid (V := V) env U) := by
  have back {Γ : List (Ty H V)} (ν : Env Γ) {e : VExpr} (inScope : e.ClosedN) :
      term ν (encode noVariable e) = e :=
    term_encode e inScope fun _ none => absurd none (Nat.not_lt_zero _)
  rintro _ _ ⟨hs, line⟩ _ Δ ν _
  cases line with
  | level wf wf' same =>
    rw [everywhere_sameLevel, says_sameLevel, levelOf_encode, levelOf_encode]
    exact ⟨wf, wf', same⟩
  | @constant c ci ls ms found wf wf' length same =>
    have type : (ci.type.instL ls).ClosedN := (closed.constants _ _ found).instL
    rw [everywhere_equal noVariable (closed_const c ls) (closed_const c ms) type, says_equal,
      back ν (closed_const c ls), back ν (closed_const c ms), back ν type]
    exact .constDF found wf wf' length same
  | equation found wf length =>
    obtain ⟨left, right, type⟩ := closed.defeqs _ found
    rw [everywhere_equal noVariable left.instL right.instL type.instL, says_equal, back ν left.instL,
      back ν right.instL, back ν type.instL]
    exact .extra found wf length

/-- **What the page derives with an environment holds in Lean's typed equality**, for every sequent of the page. -/
theorem valid_of_derives [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))} (closed : EnvClosed env)
    {q : Query Judged (names (V := V))}
    (derived : DerivesWith (FamilyFormation.reconstructed signature) names C (Lines (Line env U)) q) :
    Valid env U q :=
  (derives_iff _ q).mp derived _ (valid_closed closed) (valid_lines closed)

end Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core
