module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Files
public import Mettapedia.GSLT.Dedukti.GraphModels
public import Mettapedia.GSLT.Core.WebSemanticsControls
public import Mettapedia.GSLT.Dedukti.ConfluenceApplied
public import Mettapedia.GSLT.Dedukti.LeanMinusExplicit
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# Premises that the kernel's page needs

The inferences of the page have derivations in the logic (`kernel_sound`). Here inferences of the page lose one premise
(`withoutPremise`), or two arguments of their conclusion are exchanged (`exchanged`), and then they have none, whatever
derivation is offered (`Wrong`, `Wrong.no_derivation`). So a page with such an inference is not a kernel for the logic,
and its proof cannot be compiled.

In each case there are a signature and terms for the unknowns. The premises that are left hold there, and the conclusion
does not. Terms are told apart in two ways.

* `not_follows_of_apart`: they are different normal forms, and computing is confluent. A test decides both.
* `not_follows_of_numbers`: the constants stand for numbers, and the symbol `c` that is associative and commutative
  stands for addition. Terms with different values are not convertible.

The last section is about what a file may tell. A symbol is associative and commutative, or has a unit, only if the
file declares it so (`sum_of_told`, `unit_of_told`), and the premise of a rewrite rule that speaks about a term below a
binder cannot be left out (`told_below`, `not_told_below`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo RewriteRule sum commutes associates absorbs orthogonalCheck
  orthogonal_of_check normalTest normal_of_normalTest wellScopedTest wellScoped_of_test closedBodies_of_test
  closedTypes_of_test confluent_of_orthogonal not_conv_of_normal)
open Mettapedia.GSLT.Dedukti.GraphModels (reading Models addition reading_sum valueAt apply_valueAt
  apply_valueAt_const Token number number_injective)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts unit empty supply request)
open CodedDerivations (Kernel TermsFor readAt askedBy withRules found codeProved derivesClause numberOf Concerns)
open SortInstantiation (strictAt strictUnder)
open FamilyFormation (forall_nil forall_one forall_two forall_three readings)
open FamilyFormation.WrittenOut (T noSorts)
open DeduktiLogicSource (InScope)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Changed inferences -/

/-- An inference without the premise at the place `n`. -/
def withoutPremise (r : Scheme K ParametricDecode.Rule) (n : Nat) : Scheme K ParametricDecode.Rule :=
  { r with body := { r.body with hypotheses := r.body.hypotheses.eraseIdx n } }

/-- A list with the entries at the places `m` and `n` exchanged. -/
def exchangedAt {α : Type} (m n : Nat) (l : List α) : List α :=
  l.mapIdx fun i t => bif i == m then l.getD n t else bif i == n then l.getD m t else t

/-- An inference with the arguments at the places `m` and `n` of its conclusion exchanged. -/
def exchanged (r : Scheme K ParametricDecode.Rule) (m n : Nat) : Scheme K ParametricDecode.Rule :=
  { r with body := { r.body with goal := match r.body.goal with
      | .judgment j => .judgment { j with args := exchangedAt m n j.args }
      | other => other } }

/-- The inference of the page with this name. -/
scoped macro "page% " name:str : term =>
  `((kernel.rules[evaluated% (inferenceNames.idxOf $name)]'(by decide +kernel)))

/-- **An inference is wrong** if it has no derivation from the logic, the laws of equality and what the judgments of
the kernel mean. -/
def Wrong (r : Scheme K ParametricDecode.Rule) : Prop := ¬ Kernel formers logic levels meanings table [] [r]

/-- In numbers: no derivation passes the check. -/
theorem Wrong.no_derivation {r : Scheme K ParametricDecode.Rule} (wrong : Wrong r)
    (accepted : (readings (withRules kernel [r])).isOk = true) :
    ¬ ∀ c ∈ found (withRules kernel [r]), ∃ p, derivesClause table (codeProved formers c) p = true :=
  fun derived => wrong (kernel_sound.change accepted derived)

section
set_option smartUnfolding false

/-- An inference is wrong if at some terms its premises hold and its conclusion does not. The conclusion and the
premises are given for any sort arguments of their operations, and there are none. -/
theorem Wrong.at {r : Scheme K ParametricDecode.Rule} (fit : fits (withRules kernel [r]) = true) {Θ : Theory}
    (σ : Parameter (readAt fit ⟨0, Nat.zero_lt_one⟩).names → Ty K Empty)
    (terms : TermsFor (readAt fit ⟨0, Nat.zero_lt_one⟩) σ (names (V := Empty)) [])
    (conclusion : (Parameter [] → Ty K Empty) → J (names (V := Empty)) [])
    (premises : (Parameter [] → Ty K Empty) → List (Query Judged (names (V := Empty))))
    (concludes : supply terms.assigned (unit names) (empty names)
      (strictAt σ (readAt fit ⟨0, Nat.zero_lt_one⟩).body.2) = conclusion supplied)
    (asks : (askedBy (readAt fit ⟨0, Nat.zero_lt_one⟩)).map (fun p =>
      request terms.assigned (unit names) (empty names) [] (strictUnder σ p)) = premises supplied)
    (given : ∀ q ∈ premises noSorts, Follows Θ q) (fails : ¬ Follows Θ ⟨[], [], conclusion noSorts⟩) : Wrong r :=
  fun wrong => fails (wrong.use (follows_holds Θ) fit ⟨0, Nat.zero_lt_one⟩ [] σ terms
    (concludes.trans (congrArg conclusion supplied_eq)) (asks.trans (congrArg premises supplied_eq)) given)
end

namespace NecessaryPremises

/-! ## Terms that are told apart -/

/-- The variables of a context. -/
abbrev variablesOf (Δ : Ctx) : Choice (V := Empty) (scopeIn Δ) := fun i => expression Δ (.var i)

section
variable {Θ : Theory} (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) {Δ : Ctx} (context : InScope Δ)
  {l r : LF.Term} (left : LF.WellScoped Δ.length l) (right : LF.WellScoped Δ.length r)
include bodies types context left right

theorem convertible_of_equation
    (follows : Follows Θ ⟨scopeIn Δ, [], equals (instanceAt (variablesOf Δ) l) (instanceAt (variablesOf Δ) r)⟩) :
    Conv Θ l r :=
  convertible_of_follows (V := Empty) bodies types hasContext_nil context left right
    (cast (congrArg₂ (fun l r => Follows Θ ⟨scopeIn Δ, [], equals l r⟩) (expression_eq Δ l).symm
      (expression_eq Δ r).symm) follows)

theorem typed_of_judgment
    (follows : Follows Θ ⟨scopeIn Δ, [], typed (instanceAt (variablesOf Δ) l) (instanceAt (variablesOf Δ) r)⟩) :
    LambdaPiModulo Θ Δ l r :=
  typed_of_follows (V := Empty) bodies types hasContext_nil context left right
    (cast (congrArg₂ (fun l r => Follows Θ ⟨scopeIn Δ, [], typed l r⟩) (expression_eq Δ l).symm
      (expression_eq Δ r).symm) follows)
end

/-- The rewrite rules pass the test for confluence, and the terms are different normal forms. -/
def apart (n : Nat) (rules : List RewriteRule) (l r : LF.Term) : Bool :=
  orthogonalCheck rules && wellScopedTest n l && wellScopedTest n r && normalTest (fun _ => true) rules l &&
    normalTest (fun _ => true) rules r && decide (l ≠ r)

theorem not_follows_of_apart_in (rules : List RewriteRule) {Δ : Ctx} (context : InScope Δ) {l r : LF.Term}
    (test : apart Δ.length rules l r = true) : ¬ Follows (.ofSig [] rules)
      ⟨scopeIn Δ, [], equals (instanceAt (variablesOf Δ) l) (instanceAt (variablesOf Δ) r)⟩ := by
  simp only [apart, Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨⟨orthogonal, left⟩, right⟩, leftNormal⟩, rightNormal⟩, different⟩ := test
  let cover := Theory.coverOfRules [] rules fun _ => rfl
  exact fun follows => not_conv_of_normal
    (confluent_of_orthogonal (orthogonal_of_check rules (fun _ member => member) (fun _ => rfl) orthogonal))
    (normal_of_normalTest cover _ leftNormal) (normal_of_normalTest cover _ rightNormal) (of_decide_eq_true different)
    (convertible_of_equation (closedBodies_of_test rules rfl) (closedTypes_of_test rules rfl) context
      (wellScoped_of_test _ _ left) (wellScoped_of_test _ _ right) follows)

/-- The same for closed terms. -/
theorem not_follows_of_apart (rules : List RewriteRule) {l r : LF.Term} (test : apart 0 rules l r = true) :
    ¬ Follows (.ofSig [] rules) ⟨[], [], equals (instanceAt (variablesOf []) l) (instanceAt (variablesOf []) r)⟩ :=
  not_follows_of_apart_in rules (Δ := []) trivial test

/-- A signature in which `c` is associative and commutative with the unit `u`. -/
def sums : Theory := .ofSig [] [commutes "c", associates "c", absorbs "c" (.con "u")]

theorem sums_isSum : sums.IsSum "c" := ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem sums_hasUnit : sums.HasUnit "c" (.con "u") :=
  ⟨.con, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- A signature in which `c` has the unit `u` and is neither associative nor commutative. -/
def halfUnit : List RewriteRule := [absorbs "c" (.con "u")]

section
open scoped Pointwise

theorem number_add (m n : Nat) : number m + number n = number (m + n) := Set.singleton_add_singleton (α := Nat)

/-- Constants that stand for numbers, the symbol `c` for addition, and `all` for the value of a function at zero. -/
noncomputable def numbers : String → Set Token
  | "c" => addition _
  | "all" => valueAt (number 0)
  | "u" => number 0
  | "a" => number 1
  | "b" => number 2
  | "d" => number 4
  | _ => number 8

/-- The three rules of `c` hold for addition. -/
theorem numbers_sums : Models numbers sums where
  body := fun _ _ found => by cases found
  rule := fun r member ρ => by
    rcases List.mem_cons.mp member with rfl | member
    · exact Dedukti.GraphModels.addition_commutes (constants := numbers) rfl ρ
    rcases List.mem_cons.mp member with rfl | member
    · exact Dedukti.GraphModels.addition_associates (constants := numbers) rfl ρ
    obtain rfl := List.mem_singleton.mp member
    exact Dedukti.GraphModels.addition_absorbs (constants := numbers) rfl ρ fun _ => rfl

/-- What a closed term stands for. -/
noncomputable abbrev value (t : LF.Term) : Set Token := reading numbers (fun _ => ∅) t

theorem value_sum (x y : LF.Term) : value (sum "c" x y) = value x + value y :=
  reading_sum (constants := numbers) rfl _ x y

theorem value_a : value (.con "a") = number 1 := rfl
theorem value_b : value (.con "b") = number 2 := rfl
theorem value_d : value (.con "d") = number 4 := rfl
end

theorem not_follows_of_numbers {rules : List RewriteRule} (models : Models numbers (.ofSig [] rules)) {l r : LF.Term}
    (m n : Nat) (left : value l = number m) (right : value r = number n)
    (test : (wellScopedTest 0 l && wellScopedTest 0 r && decide (m ≠ n)) = true) :
    ¬ Follows (.ofSig [] rules) ⟨[], [], equals (instanceAt (variablesOf []) l) (instanceAt (variablesOf []) r)⟩ := by
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨leftScoped, rightScoped⟩, different⟩ := test
  exact fun follows => of_decide_eq_true different (number_injective (left.symm.trans
    ((models.conv (convertible_of_equation (closedBodies_of_test rules rfl) (closedTypes_of_test rules rfl)
      (Δ := []) trivial (wellScoped_of_test _ _ leftScoped) (wellScoped_of_test _ _ rightScoped) follows) _).trans
      right)))

/-- Compute the value of a sum of constants. -/
local macro "values" : tactic => `(tactic| simp only [value_sum, value_a, value_b, value_d, number_add])

/-! ## Constants of the examples -/

abbrev c : T (names (V := Empty)) [] expr := constant "c"
abbrev u : T (names (V := Empty)) [] expr := constant "u"
abbrev a : T (names (V := Empty)) [] expr := constant "a"
abbrev b : T (names (V := Empty)) [] expr := constant "b"
abbrev d : T (names (V := Empty)) [] expr := constant "d"
/-- The same constants below a binder. -/
abbrev a' : T (names (V := Empty)) [expr] expr := constant "a"
abbrev b' : T (names (V := Empty)) [expr] expr := constant "b"
/-- How many parts a sum has. -/
abbrev one : T (names (V := Empty)) [] size := One
abbrev two : T (names (V := Empty)) [] size := More one
abbrev three : T (names (V := Empty)) [] size := More two
/-- No variable is bound. -/
abbrev here : T (names (V := Empty)) [] depth := Here
/-- A sum in an inference, and in its instances. -/
abbrev plusAt (τ : Parameter [] → Ty K Empty) (x y : T (names (V := Empty)) [] expr) := AppAt τ (AppAt τ c x) y
abbrev plus (x y : T (names (V := Empty)) [] expr) := App (App c x) y

/-- There are no sort arguments. -/
local macro "plain" : term => `(kernel! (noSorts : Parameter [] → Ty K Empty))

section
set_option smartUnfolding false

theorem told_ac : Follows sums ⟨[], [], ac c⟩ :=
  follows_ac (closedBodies_of_test _ rfl) (closedTypes_of_test _ rfl) sums_isSum

theorem told_unit : Follows sums ⟨[], [], unitOf c u⟩ :=
  follows_unit (closedBodies_of_test _ rfl) (closedTypes_of_test _ rfl) sums_hasUnit (variablesOf [])

theorem told_halfUnit : Follows (.ofSig [] halfUnit) ⟨[], [], unitOf c u⟩ :=
  follows_unit (closedBodies_of_test _ rfl) (closedTypes_of_test _ rfl) ⟨.con, List.mem_cons_self⟩ (variablesOf [])

/-! ## Computing and comparing -/

/-- From `a = a` does not follow `b = a`, if `b` has not been rewritten. -/
theorem headFires : Wrong (withoutPremise (page% "HeadFires") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (b, a, a, ())) (fun τ => headAt τ b a)
    (fun τ => [⟨[], [], headAt τ a a⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_one.mpr ((head_iff (follows_holds _)).mpr (.refl a)))
    fun h => not_follows_of_apart [] (l := .con "b") (r := .con "a") (by decide)
      (kernel! (head_iff (follows_holds _)).mp h)

/-- A function cannot be computed without computing below its binder. -/
theorem insideBelow : Wrong (withoutPremise (page% "InsideBelow") 1) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (here, Lam a a', a, a', b', ()))
    (fun τ => insideAt τ (belowAt τ here) (Lam a a') (LamAt τ a b'))
    (fun τ => [⟨[], [], headAt τ (Lam a a') (LamAt τ a a')⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_one.mpr ((head_iff (follows_holds _)).mpr (.refl _)))
    fun h => not_follows_of_apart [] (l := .lam (.con "a") (.con "a")) (r := .lam (.con "a") (.con "b")) (by decide)
      (kernel! (inside_iff (follows_holds _)).mp h)

/-- Two applications cannot be compared without comparing their arguments. -/
theorem meetsApplication : Wrong (withoutPremise (page% "MeetsApplication") 1) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (a, a, a, b, ()))
    (fun τ => meetsAt τ (AppAt τ a a) (AppAt τ a b)) (fun τ => [⟨[], [], meetsAt τ a a⟩]) (by kernel_rfl)
    (by kernel_rfl) (forall_one.mpr ((meets_iff (follows_holds _)).mpr (.refl a)))
    fun h => not_follows_of_apart [] (l := .app (.con "a") (.con "a")) (r := .app (.con "a") (.con "b")) (by decide)
      (kernel! (meets_iff (follows_holds _)).mp h)

/-- Two functions cannot be compared without comparing their values, below the binder. -/
theorem meetsLam : Wrong (withoutPremise (page% "MeetsLam") 1) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (a, a, a', b', ()))
    (fun τ => meetsAt τ (LamAt τ a a') (LamAt τ a b')) (fun τ => [⟨[], [], sameAt τ a a⟩]) (by kernel_rfl)
    (by kernel_rfl) (forall_one.mpr ((same_iff (follows_holds _)).mpr (.refl a)))
    fun h => not_follows_of_apart [] (l := .lam (.con "a") (.con "a")) (r := .lam (.con "a") (.con "b")) (by decide)
      (kernel! (meets_iff (follows_holds _)).mp h)

/-- That a variable does not stand in a term is not known before the term is computed, below the binder. -/
theorem withoutHead : Wrong (withoutPremise (page% "Without") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (b', a', a, ())) (fun τ => withoutAt τ b' a)
    (fun τ => [⟨[], [], outsideAt τ a' a⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_one.mpr ((outside_iff (follows_holds _)).mpr
      (kernel! Follows.refl (Θ := .ofSig [] []) (hs := []) a')))
    fun h => not_follows_of_apart_in [] (Δ := [.srt .type]) ⟨.srt, trivial⟩ (l := .con "b") (r := .con "a") (by decide)
      (kernel! (without_iff (follows_holds _)).mp h)

/-! ## Sums -/

/-- `c a b` is `a` only if `b` is a unit. -/
theorem firesLeft : Wrong (withoutPremise (page% "FiresLeft") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (c, a, b, b, ())) (fun τ => firesAt τ (plusAt τ a b) a)
    (fun τ => [⟨[], [], sameAt τ b b⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_one.mpr ((same_iff (follows_holds _)).mpr (.refl b)))
    fun h => not_follows_of_apart [] (l := sum "c" (.con "a") (.con "b")) (r := .con "a") (by decide)
      (kernel! (fires_iff (follows_holds _)).mp h)

/-- The unit can be left out on the left only if the symbol is commutative. -/
theorem firesRight : Wrong (withoutPremise (page% "FiresRight") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] halfUnit) plain (kernel! (c, u, b, u, ())) (fun τ => firesAt τ (plusAt τ u b) b)
    (fun τ => [⟨[], [], unitAt τ c u⟩, ⟨[], [], sameAt τ u u⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_two.mpr ⟨told_halfUnit, (same_iff (follows_holds _)).mpr (.refl u)⟩)
    fun h => not_follows_of_apart halfUnit (l := sum "c" (.con "u") (.con "b")) (r := .con "b") (by decide)
      (kernel! (fires_iff (follows_holds _)).mp h)

/-- `a + b` and `a + d` are flat sums, and they are not the same. -/
theorem meetsSum : Wrong (withoutPremise (page% "MeetsSum") 3) :=
  .at (by kernel_rfl) (Θ := sums) plain (kernel! (c, a, b, a, d, two, plus a b, plus a d, ()))
    (fun τ => meetsAt τ (plusAt τ a b) (plusAt τ a d))
    (fun τ => [⟨[], [], acAt τ c⟩, ⟨[], [], flatAt τ c (plusAt τ a b) two (plus a b)⟩,
      ⟨[], [], flatAt τ c (plusAt τ a d) two (plus a d)⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_three.mpr ⟨told_ac, (flat_iff (follows_holds _)).mpr (.refl _), (flat_iff (follows_holds _)).mpr (.refl _)⟩)
    fun h => not_follows_of_numbers numbers_sums (l := sum "c" (.con "a") (.con "b"))
      (r := sum "c" (.con "a") (.con "d")) 3 5 (by values) (by values) (by decide)
      (kernel! (meets_iff (follows_holds _)).mp h)

/-- The parts of a sum cannot be put before other parts without associativity. -/
theorem ontoSum : Wrong (withoutPremise (page% "OntoSum") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain
    (kernel! (c, plus a b, one, d, a, b, two, plus b d, three, plus a (plus b d), ()))
    (fun τ => ontoAt τ c (plus a b) one d three (plus a (plus b d)))
    (fun τ => [⟨[], [], headAt τ (plus a b) (plusAt τ a b)⟩, ⟨[], [], ontoAt τ c b one d two (plus b d)⟩,
      ⟨[], [], ontoAt τ c a two (plus b d) three (plus a (plus b d))⟩]) (by kernel_rfl)
    (by kernel_rfl)
    (forall_three.mpr ⟨(head_iff (follows_holds _)).mpr (.refl _), (onto_iff (follows_holds _)).mpr (.refl _),
      (onto_iff (follows_holds _)).mpr (.refl _)⟩)
    fun h => not_follows_of_apart [] (l := sum "c" (sum "c" (.con "a") (.con "b")) (.con "d"))
      (r := sum "c" (.con "a") (sum "c" (.con "b") (.con "d"))) (by decide) (kernel! (onto_iff (follows_holds _)).mp h)

/-- A part cannot be put after the other parts. -/
theorem ontoPart : Wrong (exchanged (page% "OntoPart") 1 3) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (c, a, one, b, ()))
    (fun τ => ontoAt τ c b one a (moreAt τ one) (plusAt τ a b)) (fun _ => []) (by kernel_rfl) (by kernel_rfl)
    (forall_nil.mpr trivial)
    fun h => not_follows_of_apart [] (l := sum "c" (.con "b") (.con "a")) (r := sum "c" (.con "a") (.con "b"))
      (by decide) (kernel! (onto_iff (follows_holds _)).mp h)

/-- The last part of a sum can be taken only if the symbol is commutative. -/
theorem amongLast : Wrong (withoutPremise (page% "AmongLast") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (c, a, b, ()))
    (fun τ => amongAt τ c (moreAt τ (oneAt τ)) (plusAt τ a b) b (oneAt τ) a) (fun _ => []) (by kernel_rfl)
    (by kernel_rfl) (forall_nil.mpr trivial)
    fun h => not_follows_of_apart [] (l := sum "c" (.con "a") (.con "b")) (r := sum "c" (.con "b") (.con "a"))
      (by decide) (kernel! (among_iff (follows_holds _)).mp h)

/-- After the only part there is a unit left, and nothing else. -/
theorem amongOnly : Wrong (withoutPremise (page% "AmongOnly") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (c, a, u, ()))
    (fun τ => amongAt τ c (oneAt τ) a a (oneAt τ) u) (fun _ => []) (by kernel_rfl) (by kernel_rfl)
    (forall_nil.mpr trivial)
    fun h => not_follows_of_apart [] (l := .con "a") (r := sum "c" (.con "a") (.con "u")) (by decide)
      (kernel! (among_iff (follows_holds _)).mp h)

/-- A unit can be taken from a sum only if the symbol is commutative. -/
theorem takenUnit_commutes : Wrong (withoutPremise (page% "TakenUnit") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] halfUnit) plain (kernel! (c, one, a, u, ())) (fun τ => takenAt τ c one a u one a)
    (fun τ => [⟨[], [], unitAt τ c u⟩]) (by kernel_rfl) (by kernel_rfl) (forall_one.mpr told_halfUnit)
    fun h => not_follows_of_apart halfUnit (l := .con "a") (r := sum "c" (.con "u") (.con "a")) (by decide)
      (kernel! (taken_iff (follows_holds _)).mp h)

/-- And only a unit can be taken any number of times. -/
theorem takenUnit_unit : Wrong (withoutPremise (page% "TakenUnit") 1) :=
  .at (by kernel_rfl) (Θ := sums) plain (kernel! (c, one, a, a, ())) (fun τ => takenAt τ c one a a one a)
    (fun τ => [⟨[], [], acAt τ c⟩]) (by kernel_rfl) (by kernel_rfl) (forall_one.mpr told_ac)
    fun h => not_follows_of_numbers numbers_sums (l := .con "a") (r := sum "c" (.con "a") (.con "a")) 1 2 (by values)
      (by values) (by decide) (kernel! (taken_iff (follows_holds _)).mp h)

/-- The part that has been taken has to be the one that is taken away. -/
theorem minusPart : Wrong (withoutPremise (page% "MinusPart") 1) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (c, two, plus a b, d, a, one, b, ()))
    (fun τ => minusAt τ c two (plus a b) (oneAt τ) d one b)
    (fun τ => [⟨[], [], takenAt τ c two (plus a b) a one b⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_one.mpr ((taken_iff (follows_holds _)).mpr (.refl _)))
    fun h => not_follows_of_apart [] (l := sum "c" (.con "a") (.con "b")) (r := sum "c" (.con "d") (.con "b"))
      (by decide) (kernel! (minus_iff (follows_holds _)).mp h)

/-- Two sums are not the same because they have as many parts. -/
theorem equalMore : Wrong (withoutPremise (page% "EqualMore") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (c, one, plus a d, b, d, d, ()))
    (fun τ => equalAt τ c (moreAt τ one) (plus a d) (plusAt τ b d)) (fun τ => [⟨[], [], equalAt τ c one d d⟩])
    (by kernel_rfl) (by kernel_rfl) (forall_one.mpr ((equal_iff (follows_holds _)).mpr (.refl _)))
    fun h => not_follows_of_apart [] (l := sum "c" (.con "a") (.con "d")) (r := sum "c" (.con "b") (.con "d"))
      (by decide) (kernel! (equal_iff (follows_holds _)).mp h)

/-- The first part of a sum goes with parts of the others only if the symbol is associative. -/
theorem dividedWith : Wrong (withoutPremise (page% "DividedWith") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (c, two, a, plus b d, b, one, d, ()))
    (fun τ => dividedAt τ c (moreAt τ two) (plusAt τ a (plus b d)) (plusAt τ a b) one d)
    (fun τ => [⟨[], [], dividedAt τ c two (plus b d) b one d⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_one.mpr ((divided_iff (follows_holds _)).mpr (.refl _)))
    fun h => not_follows_of_apart [] (l := sum "c" (.con "a") (sum "c" (.con "b") (.con "d")))
      (r := sum "c" (sum "c" (.con "a") (.con "b")) (.con "d")) (by decide)
      (kernel! (divided_iff (follows_holds _)).mp h)

/-- Beside the whole sum there is a unit, and nothing else. -/
theorem someAll : Wrong (withoutPremise (page% "SomeAll") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (c, one, a, u, ()))
    (fun τ => someAt τ c one a a (oneAt τ) u) (fun _ => []) (by kernel_rfl) (by kernel_rfl)
    (forall_nil.mpr trivial)
    fun h => not_follows_of_apart [] (l := .con "a") (r := sum "c" (.con "a") (.con "u")) (by decide)
      (kernel! (some_iff (follows_holds _)).mp h)

/-- `x + q[x]` is found part by part only if `q` takes sums to sums. This is a premise below two binders. Here `q[x]` is
`b`, and `a + (b + (d + b))` is not `(a + d) + b`. -/
theorem fitsMore : Wrong (withoutPremise (page% "FitsMore") 3) :=
  .at (by kernel_rfl) (Θ := sums) plain
    (kernel! (c, three, a, plus b (plus d b), one, b', two, plus d b, d, ()))
    (fun τ => fitsAt τ c (moreAt τ three) (plusAt τ a (plus b (plus d b))) one b' (plusAt τ a d))
    (fun τ => [⟨[], [], acAt τ c⟩,
      ⟨[], [], minusAt τ c three (plus b (plus d b)) one b two (plus d b)⟩,
      ⟨[], [], fitsAt τ c two (plus d b) one b' d⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_three.mpr ⟨told_ac, (minus_iff (follows_holds _)).mpr (.refl _),
      (fits_iff (follows_holds _)).mpr (kernel! Follows.refl (Θ := sums) (hs := []) (plus d b))⟩)
    fun h => not_follows_of_numbers numbers_sums
      (l := sum "c" (.con "a") (sum "c" (.con "b") (sum "c" (.con "d") (.con "b"))))
      (r := sum "c" (sum "c" (.con "a") (.con "d")) (.con "b")) 9 7 (by values) (by values) (by decide)
      (kernel! (fits_iff (follows_holds _)).mp h)

/-! ## Typing -/

/-- A constant has no type if it has not been declared. -/
theorem typeDeclared : Wrong (withoutPremise (page% "TypeDeclared") 0) :=
  .at (by kernel_rfl) (Θ := .ofSig [] []) plain (kernel! (a, b, ())) (fun τ => typeOfAt τ a a b) (fun _ => [])
    (by kernel_rfl) (by kernel_rfl) (forall_nil.mpr trivial) fun h => by
      obtain ⟨_, found, _⟩ := Dedukti.HasType.con_inv (typed_of_judgment (Θ := .ofSig [] [])
        (closedBodies_of_test [] rfl) (closedTypes_of_test [] rfl) (Δ := []) trivial (l := .con "a") (r := .con "b")
        .con .con (kernel! (typeOf_iff (follows_holds _)).mp h))
      cases found

/-- Two types, and an element `x` of the first one. -/
def twoTypes : LFTyping.Sig := [.const "a" (.srt .type), .const "b" (.srt .type), .const "x" (.con "a")]

theorem told_twoTypes {n : String} {A : LF.Term} (found : (Theory.ofSig twoTypes []).constType n = some A) :
    Follows (.ofSig twoTypes []) ⟨scopeIn [], [], declares (constant n) (instanceAt (variablesOf []) A)⟩ :=
  follows_constant (closedBodies_of_test _ rfl) (closedTypes_of_test _ rfl) found _

/-- `x` and `Type` on the page. -/
abbrev x : T (names (V := Empty)) [] expr := constant "x"
abbrev small : T (names (V := Empty)) [] univ := type

/-- An element of `a` is no element of `b`. The two types have to be compared. -/
theorem checksOther : Wrong (withoutPremise (page% "ChecksOther") 1) :=
  .at (by kernel_rfl) (Θ := .ofSig twoTypes []) plain (kernel! (x, x, b, a, small, ()))
    (fun τ => checksAt τ (constant "x") b (constant "x"))
    (fun τ => [⟨[], [], typeOfAt τ (constant "x") (constant "x") a⟩, ⟨[], [], sortedAt τ b b type⟩]) (by kernel_rfl)
    (by kernel_rfl)
    (forall_two.mpr ⟨(typeOf_iff (follows_holds _)).mpr ((declares_iff (follows_holds _)).mp
        (kernel! told_twoTypes (n := "x") (A := .con "a") rfl)),
      (sorted_iff (follows_holds _)).mpr ((declares_iff (follows_holds _)).mp
        (kernel! told_twoTypes (n := "b") (A := .srt .type) rfl))⟩)
    fun h => by
      obtain ⟨A, found, same⟩ := Dedukti.HasType.con_inv (typed_of_judgment (Θ := .ofSig twoTypes [])
        (closedBodies_of_test [] rfl) (closedTypes_of_test [] rfl) (Δ := []) trivial (l := .con "x") (r := .con "b")
        .con .con (kernel! (checks_iff (follows_holds _)).mp h))
      obtain rfl : LF.Term.con "a" = A := Option.some.inj found
      let cover := Theory.coverOfRules twoTypes [] fun _ => rfl
      exact not_conv_of_normal (confluent_of_orthogonal (orthogonal_of_check [] (fun _ member => member)
          (fun _ => rfl) rfl)) (normal_of_normalTest cover _ (by decide)) (normal_of_normalTest cover _ (by decide))
        (by decide) same

/-! ## What a file may tell -/

section
variable {V : Type} {Γ : List (Ty K V)} {hs : Facts Judged (names (V := V)) Γ} {Θ : Theory}
  {ps : List (Query Judged (names (V := V)))}

/-- The name of a constant. -/
def nameOf {s : Ty K V} : T (names (V := V)) Γ s → Option String
  | .op (.inr (.mk c)) _ => some c
  | _ => none

/-- The first argument. -/
def firstName {as : List (List (Ty K V) × Ty K V)} :
    Args (ParametricSource.ParameterTerms Terms (names (V := V))) as Γ → Option String
  | .nil => none
  | .cons a _ => nameOf a

/-- The name of the constant that a judgment is about. -/
def subject (q : Query Judged (names (V := V))) : Option String := firstName q.conclusion.arguments

/-- The judgment has this number on the page. -/
def isJudgment (n : Nat) (q : Query Judged (names (V := V))) : Bool := numberOf formers q.conclusion == n

/-- **A symbol is associative and commutative only if the file declares it so.** -/
theorem sum_of_told {c : String} (told : Tells Θ ps ⟨Γ, hs, ac (constant c)⟩) : ps = [] ∧ Θ.IsSum c := by
  generalize same : (⟨Γ, hs, ac (constant c)⟩ : Query Judged names) = q at told
  cases told with
  | @sum c' declared _ _ =>
    have names_same : some c = some c' := kernel! congrArg subject same
    exact ⟨rfl, Option.some.inj names_same ▸ declared⟩
  | claimless nothing =>
    subst same
    exact absurd (show claimed _ = true by kernel_rfl) nothing
  | _ => exact Bool.noConfusion (show true = false from kernel! congrArg (isJudgment 10) same)

/-- **It has a unit only if the file declares one.** -/
theorem unit_of_told {c : String} {e : T (names (V := V)) Γ expr} (told : Tells Θ ps ⟨Γ, hs, unitOf (constant c) e⟩) :
    ps = [] ∧ ∃ u, Θ.HasUnit c u := by
  generalize same : (⟨Γ, hs, unitOf (constant c) e⟩ : Query Judged names) = q at told
  cases told with
  | @unit c' u declared _ _ _ =>
    have names_same : some c = some c' := kernel! congrArg subject same
    exact ⟨rfl, u, Option.some.inj names_same ▸ declared⟩
  | claimless nothing =>
    subst same
    exact absurd (show claimed _ = true by kernel_rfl) nothing
  | _ => exact Bool.noConfusion (show true = false from kernel! congrArg (isJudgment 11) same)

/-- The rewrite rule `all (λx:A. t) → t` for a `t` in which `x` does not stand. The variable `0` is `t`, and `1` is
`A`, which a file does not write. -/
def constantFunction : List RewriteRule := [⟨.app (.con "all") (.lam (.var 1) (.var 1)), .var 0⟩]

/-- **What the file tells about this rule**: `all (λx:A. t[x])` can be replaced by `u` where `t[x]` has been computed to
`u`, below the binder. -/
theorem told_below [DecidableEq V] (A : T (names (V := V)) Γ expr) (t : T names (expr :: Γ) expr)
    (v : T names Γ expr) : Tells (.ofSig [] constantFunction) [⟨Γ, hs, without t v⟩]
      ⟨Γ, hs, fires (App (constant "all") (Lam A t)) v⟩ :=
  .rewrite (premises := [without t v]) (List.mem_singleton.mpr rfl) hs (fun | 0 => v | _ => A)
    (fun _ mem => List.mem_singleton.mp mem ▸ (show claimed _ = true by kernel_rfl))
    (kernel! Follows.app (.refl (constant "all")) (.lam (.refl A)
      (.without (follows_assumed (Θ := .empty) (List.mem_singleton.mpr (rfl : without t v = without t v))))))
    (.refl v)
end

/-- The rule holds if `all` takes a function to its value at zero. -/
theorem numbers_constantFunction : Models numbers (.ofSig [] constantFunction) where
  body := fun _ _ found => by cases found
  rule := fun r member ρ => by
    obtain rfl := List.mem_singleton.mp member
    exact apply_valueAt_const (number 0) (ρ 0)

/-- **Without this premise it cannot be told**: `all (λx:a. x)` is not `b`. -/
theorem not_told_below : ¬ Tells (.ofSig [] constantFunction) []
    ⟨[], [], fires (App (constant "all") (Lam a (.var .zero))) b⟩ := fun told =>
  not_follows_of_numbers numbers_constantFunction (l := .app (.con "all") (.lam (.con "a") (.var 0)))
    (r := .con "b") 0 2
    ((apply_valueAt (number 0) _).trans (Core.GraphModel.apply_abstraction _ (fun x => x) ScottContinuous.id _)) rfl
    (by decide)
    (kernel! (fires_iff (follows_holds _)).mp (follows_told (closedBodies_of_test _ rfl) (closedTypes_of_test _ rfl)
      told (show claimed _ = true by kernel_rfl) (forall_nil.mpr trivial)))
end

end NecessaryPremises
end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
