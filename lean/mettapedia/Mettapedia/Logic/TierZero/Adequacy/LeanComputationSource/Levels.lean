module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.LanguageDef.SchemeSubstitution
import all Lean.Level
import Mathlib.Tactic.Tauto
public import Mettapedia.Languages.Lean.Spec.LevelInferences
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Table
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Table

/-!
# The values of universe levels

Lean's kernel compares universe levels by their values. Its page has five judgments for this that have no definition in
the logic: `parameter`, `nonzero`, `leveled`, `lower` and `within`. Here they get a meaning (`levelSemantics`).

* A level is a tree of the four operations over variables that equal themselves (`IsLevel`). The judgments `≈`,
  `levels`, `productlevel`, `parameter` and `leveled` are about such trees.
* The variables have numbers as their values, and so every level has one (`value`). `nonzero`, `lower` and `within` say
  something about these values.

The page needs two facts that no derivation in the logic gives, and both hold with this meaning.

* `keeps_aboutLevels`: every inference about levels keeps the semantics. So does the fact `FactParameter`, which says
  that a level is a `parameter` of the logic.
* `derives_equal`: the logic derives `l ≈ m` for all levels `l` and `m` with `l ≤ m` and `m ≤ l` at all values. This is
  the fact `FactEqual`. The equations of levels that the logic has are complete (`LevelInferences.equal_iff`), and with
  them the derivation is built from the values.
* `everyParameter_fails`, `halfEqual_fails`: without `leveled(l)` the first fact fails, and with `l ≤ m` alone the
  second one does.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields supplied children)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Places in the text -/

/-- The operations of levels are the first ones of the text. -/
theorem level_operations : operationNames.take 4 = ["lean:zero", "lean:succ", "lean:max", "lean:imax"] := by
  decide +kernel

/-- The sort of levels. -/
def levelSort : SortCode := .former 1 []

/-- The place of `l ≈ m`. -/
def equalAt : Nat := evaluated% (judgmentNames.idxOf "level")

def levelsAt : Nat := evaluated% (judgmentNames.idxOf "levels")

def productAt : Nat := evaluated% (judgmentNames.idxOf "productlevel")

def parameterAt : Nat := evaluated% (judgmentNames.idxOf "parameter")

def nonzeroAt : Nat := evaluated% (judgmentNames.idxOf "nonzero")

def leveledAt : Nat := evaluated% (judgmentNames.idxOf "leveled")

def lowerAt : Nat := evaluated% (judgmentNames.idxOf "lower")

def withinAt : Nat := evaluated% (judgmentNames.idxOf "within")

/-! ## Levels -/

/-- Whether an operation makes a level from so many levels. -/
def makesLevel : HeadCode → Nat → Prop
  | .operation 0 [], n => n = 0
  | .operation 1 [], n => n = 1
  | .operation 2 [], n => n = 2
  | .operation 3 [], n => n = 2
  | _, _ => False

/-- The number of fields. -/
def count {K : Type} : Fields K → Nat
  | .nil => 0
  | .cons _ _ rest => count rest + 1

mutual
/-- **A level**: a tree of the four operations whose variables are `good`. -/
def IsLevel (good : Nat → Prop) : Tree → Prop
  | .idx i => good i
  | .node h fields => makesLevel h (count fields) ∧ AreLevels good fields

def AreLevels (good : Nat → Prop) : Fields HeadCode → Prop
  | .nil => True
  | .cons 0 l rest => IsLevel good l ∧ AreLevels good rest
  | .cons (_ + 1) _ _ => False
end

/-- The value of an operation at the values of its fields. -/
def operate : HeadCode → List Nat → Nat
  | .operation 1 _, [l] => l + 1
  | .operation 2 _, [l, m] => max l m
  | .operation 3 _, [l, m] => Lean.Nat.imax l m
  | _, _ => 0

mutual
/-- **The value of a level** whose variables have the values `ρ`. A tree that is no level has some value, too. -/
def value (ρ : Nat → Nat) : Tree → Nat
  | .idx i => ρ i
  | .node h fields => operate h (values ρ fields)

def values (ρ : Nat → Nat) : Fields HeadCode → List Nat
  | .nil => []
  | .cons 0 l rest => value ρ l :: values ρ rest
  | .cons (_ + 1) _ rest => 0 :: values ρ rest
end

/-! ### More variables -/

theorem count_lift (c n : Nat) : ∀ fields : Fields HeadCode, count (Term.Fields.lift c n fields) = count fields
  | .nil => rfl
  | .cons _ _ rest => congrArg (· + 1) (count_lift c n rest)

mutual
theorem isLevel_lift {good good' : Nat → Prop} {c n : Nat} (all : ∀ i, good i → good' (if i < c then i else i + n)) :
    ∀ t : Tree, IsLevel good t → IsLevel good' (t.lift c n)
  | .idx i, here => by
      have there := all i here
      by_cases small : i < c <;> simp only [Term.lift, small, ite_true, ite_false] at there ⊢ <;> exact there
  | .node _ fields, ⟨made, here⟩ => ⟨(count_lift c n fields).symm ▸ made, areLevels_lift all fields here⟩

theorem areLevels_lift {good good' : Nat → Prop} {c n : Nat}
    (all : ∀ i, good i → good' (if i < c then i else i + n)) :
    ∀ fields : Fields HeadCode, AreLevels good fields → AreLevels good' (Term.Fields.lift c n fields)
  | .nil, _ => trivial
  | .cons 0 l rest, ⟨first, others⟩ => ⟨isLevel_lift all l first, areLevels_lift all rest others⟩
  | .cons (_ + 1) _ _, no => no.elim
end

mutual
theorem value_lift {ρ ρ' : Nat → Nat} {c n : Nat} (all : ∀ i, ρ' (if i < c then i else i + n) = ρ i) :
    ∀ t : Tree, value ρ' (t.lift c n) = value ρ t
  | .idx i => by
      have there := all i
      by_cases small : i < c <;> simp only [Term.lift, small, ite_true, ite_false] at there ⊢ <;> exact there
  | .node h fields => congrArg (operate h) (values_lift all fields)

theorem values_lift {ρ ρ' : Nat → Nat} {c n : Nat} (all : ∀ i, ρ' (if i < c then i else i + n) = ρ i) :
    ∀ fields : Fields HeadCode, values ρ' (Term.Fields.lift c n fields) = values ρ fields
  | .nil => rfl
  | .cons 0 l rest => congrArg₂ List.cons (value_lift all l) (values_lift all rest)
  | .cons (_ + 1) _ rest => congrArg (List.cons 0) (values_lift all rest)
end

/-! ### Terms for variables -/

theorem count_substitute (f : Nat → Tree) : ∀ fields : Fields HeadCode, count (substituteFields f fields) = count fields
  | .nil => rfl
  | .cons _ _ rest => by rw [substitute_fields_cons, count, count, count_substitute f rest]

mutual
/-- A level at other terms is a level if these terms are levels where the variables were good. -/
theorem isLevel_substitute {good : Nat → Prop} (f : Nat → Tree) :
    ∀ t : Tree, IsLevel good (t.substituteMany f) ↔ IsLevel (fun i => IsLevel good (f i)) t
  | .idx i => by rw [Term.substituteMany_idx, IsLevel]
  | .node _ fields => by
      rw [substitute_node, IsLevel, IsLevel, count_substitute]
      exact and_congr_right' (areLevels_substitute f fields)

theorem areLevels_substitute {good : Nat → Prop} (f : Nat → Tree) :
    ∀ fields : Fields HeadCode,
      AreLevels good (substituteFields f fields) ↔ AreLevels (fun i => IsLevel good (f i)) fields
  | .nil => Iff.rfl
  | .cons 0 l rest => by
      rw [substitute_fields_cons, underBinders_zero, AreLevels, AreLevels]
      exact and_congr (isLevel_substitute f l) (areLevels_substitute f rest)
  | .cons (_ + 1) _ _ => by rw [substitute_fields_cons]; exact Iff.rfl
end

mutual
/-- The value of a level at other terms: the variables have the values of these terms. -/
theorem value_substitute {ρ : Nat → Nat} (f : Nat → Tree) :
    ∀ t : Tree, value ρ (t.substituteMany f) = value (fun i => value ρ (f i)) t
  | .idx i => by rw [Term.substituteMany_idx, value]
  | .node h fields => congrArg (operate h) (values_substitute f fields)

theorem values_substitute {ρ : Nat → Nat} (f : Nat → Tree) :
    ∀ fields : Fields HeadCode, values ρ (substituteFields f fields) = values (fun i => value ρ (f i)) fields
  | .nil => rfl
  | .cons 0 l rest => by
      rw [substitute_fields_cons, underBinders_zero]
      exact congrArg₂ List.cons (value_substitute f l) (values_substitute f rest)
  | .cons (_ + 1) _ rest => by
      rw [substitute_fields_cons]
      exact congrArg (List.cons 0) (values_substitute f rest)
end

/-! ## What the judgments mean -/

/-- `l ≈ m` as a tree. -/
def equal (l m : Tree) : Tree := .node (.judgment equalAt []) (.cons 0 l (.cons 0 m .nil))

/-- The judgments that ask for levels. -/
def aboutTrees : List Nat := evaluated% [equalAt, levelsAt, productAt, parameterAt, leveledAt]

/-- The values of the variables, with one more variable. -/
def push (n : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => n
  | i + 1 => ρ i

/-- The value of a function of levels at a number, where it is written as a function. -/
def valueAt (ρ : Nat → Nat) (n : Nat) : Tree → Nat
  | .node (.lambda _ _) (.cons 1 s .nil) => value (push n ρ) s
  | _ => 0

/-- A variable that counts as a level: it has the sort of levels, and it equals itself. -/
def Good (Γ : List SortCode) (d : Tree → Prop) (i : Nat) : Prop := Γ[i]? = some levelSort ∧ d (equal (.idx i) (.idx i))

/-- **What a judgment asks of its terms**: `≈`, `levels`, `productlevel`, `parameter` and `leveled` ask for levels. -/
def Formed (Γ : List SortCode) (d : Tree → Prop) : Tree → Prop
  | .node (.judgment i _) fields => i ∈ aboutTrees → AreLevels (Good Γ d) fields
  | _ => True

/-- **What a judgment says where the variables have the values `ρ`.** `nonzero u`: the value of `u` is not zero.
`within t m`: the value of `t` is at most that of `m`. `lower s l m`: the value of `s` at the value of `l` is at most
that of `m`. The other judgments say nothing. -/
def Says (ρ : Nat → Nat) : Tree → Prop
  | .node (.judgment i _) (.cons 0 u .nil) => i = nonzeroAt → 1 ≤ value ρ u
  | .node (.judgment i _) (.cons 0 t (.cons 0 m .nil)) => i = withinAt → value ρ t ≤ value ρ m
  | .node (.judgment i _) (.cons 0 s (.cons 0 l (.cons 0 m .nil))) =>
      i = lowerAt → valueAt ρ (value ρ l) s ≤ value ρ m
  | _ => True

/-- Whether a premise assumes `x ≈ x` for one of its variables. -/
def declaresLevel (bs : List SortCode) : SchemeTree → Bool
  | .node (.inl (.judgment i [])) (.cons 0 (.idx x) (.cons 0 (.idx y) .nil)) =>
      i == equalAt && (x == y && decide (bs[x]? = some levelSort))
  | _ => false

/-- The judgments without a definition speak of values. -/
def isDerived (i : Nat) : Bool := !levelJudgments.contains i

/-- The judgments that hold wherever they are derived. -/
def asksNothing (i : Nat) : Bool := isDerived i && !aboutTrees.contains i

theorem isDerived_of_asksNothing {i : Nat} (passes : asksNothing i = true) : isDerived i = true :=
  (Bool.and_eq_true_iff.mp passes).1

/-- The judgments that say something about values. -/
def aboutValues : List Nat := evaluated% [nonzeroAt, lowerAt, withinAt]

theorem says_of_other (ρ : Nat → Nat) {t : Tree} {i : Nat} (states : statedBy t = some i) (other : i ∉ aboutValues) :
    Says ρ t := by
  unfold Says
  split <;> first
    | (obtain rfl := Option.some.inj states
       exact fun same => absurd (same ▸ (by decide +kernel : _ ∈ aboutValues)) other)
    | trivial

theorem derived_not_aboutValues : ∀ i ∈ aboutValues, isDerived i = false := by decide +kernel

theorem says_of_derived (ρ : Nat → Nat) {t : Tree} {i : Nat} (states : statedBy t = some i)
    (derived : isDerived i = true) : Says ρ t :=
  says_of_other ρ states fun mem => Bool.false_ne_true ((derived_not_aboutValues i mem).symm.trans derived)

theorem push_lift (n a : Nat) (ρ : Nat → Nat) (i : Nat) :
    push a ρ (if i < 1 then i else i + n) = push a (fun i => ρ (i + n)) i := by
  cases i with
  | zero => rfl
  | succ i =>
      rw [ite_eq_right (show ¬ i + 1 < 1 by omega), show i + 1 + n = (i + n) + 1 by omega]
      rfl

theorem valueAt_lift (n a : Nat) (ρ : Nat → Nat) (s : Tree) :
    valueAt ρ a (s.lift 0 n) = valueAt (fun i => ρ (i + n)) a s := by
  match s with
  | .idx _ => exact rfl
  | .node (.lambda _ _) fields =>
      match fields with
      | .nil => exact rfl
      | .cons 0 _ _ => exact rfl
      | .cons 1 s .nil => exact value_lift (push_lift n a ρ) s
      | .cons 1 _ (.cons ..) => exact rfl
      | .cons (_ + 2) _ _ => exact rfl
  | .node (.judgment ..) _ => exact rfl
  | .node (.operation ..) _ => exact rfl
  | .node (.splice ..) _ => exact rfl
  | .node (.multiLambda ..) _ => exact rfl
  | .node (.substitute ..) _ => exact rfl
  | .node (.collection ..) _ => exact rfl
  | .node (.unknown ..) _ => exact rfl
  | .node (.test ..) _ => exact rfl

/-- More variables around a judgment: it speaks of the others. -/
theorem says_lift_iff (n : Nat) (ρ : Nat → Nat) (t : Tree) : Says ρ (t.lift 0 n) ↔ Says (fun i => ρ (i + n)) t := by
  have here (t : Tree) : value ρ (t.lift 0 n) = value (fun i => ρ (i + n)) t := value_lift (fun _ => rfl) t
  match t with
  | .idx i => exact Iff.rfl
  | .node (.judgment i _) fields =>
      match fields with
      | .nil => exact Iff.rfl
      | .cons 0 u .nil => exact imp_congr_right fun _ => iff_of_eq (congrArg (1 ≤ ·) (here u))
      | .cons 0 t (.cons 0 m .nil) => exact imp_congr_right fun _ => iff_of_eq (congrArg₂ (· ≤ ·) (here t) (here m))
      | .cons 0 s (.cons 0 l (.cons 0 m .nil)) =>
          refine imp_congr_right fun _ => iff_of_eq (congrArg₂ (· ≤ ·) ?_ (here m))
          exact (valueAt_lift n _ ρ s).trans (congrArg (valueAt _ · s) (here l))
      | .cons 0 _ (.cons 0 _ (.cons 0 _ (.cons ..))) => exact Iff.rfl
      | .cons 0 _ (.cons 0 _ (.cons (_ + 1) _ _)) => exact Iff.rfl
      | .cons 0 _ (.cons (_ + 1) _ _) => exact Iff.rfl
      | .cons (_ + 1) _ _ => exact Iff.rfl
  | .node (.operation ..) _ => exact Iff.rfl
  | .node (.splice ..) _ => exact Iff.rfl
  | .node (.lambda ..) _ => exact Iff.rfl
  | .node (.multiLambda ..) _ => exact Iff.rfl
  | .node (.substitute ..) _ => exact Iff.rfl
  | .node (.collection ..) _ => exact Iff.rfl
  | .node (.unknown ..) _ => exact Iff.rfl
  | .node (.test ..) _ => exact Iff.rfl

theorem formed_lift {Γ : List SortCode} {d : Tree → Prop} {t : Tree} (formed : Formed Γ d t) (Δ : List SortCode)
    {d' : Tree → Prop} (more : ∀ u, d u → d' (u.lift 0 Δ.length)) : Formed (Δ ++ Γ) d' (t.lift 0 Δ.length) := by
  have good (i : Nat) (here : Good Γ d i) : Good (Δ ++ Γ) d' (if i < 0 then i else i + Δ.length) :=
    ⟨by rw [ite_eq_right (Nat.not_lt_zero i), List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
        exact here.1,
      more _ here.2⟩
  match t, formed with
  | .idx _, _ => exact trivial
  | .node (.judgment _ _) fields, formed => exact fun mem => areLevels_lift good fields (formed mem)
  | .node (.operation ..) _, _ => exact trivial
  | .node (.splice ..) _, _ => exact trivial
  | .node (.lambda ..) _, _ => exact trivial
  | .node (.multiLambda ..) _, _ => exact trivial
  | .node (.substitute ..) _, _ => exact trivial
  | .node (.collection ..) _, _ => exact trivial
  | .node (.unknown ..) _, _ => exact trivial
  | .node (.test ..) _, _ => exact trivial

theorem getElem?_substAll (sorts : List SortCode) : ∀ (bs : List SortCode) (i : Nat),
    (SortCode.substAll sorts bs)[i]? = bs[i]?.map (SortCode.subst sorts)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, i + 1 => getElem?_substAll sorts bs i

theorem formed_declared {bs : List SortCode} {h : SchemeTree} (declares : declaresLevel bs h = true)
    (sorts : List SortCode) (values : List Tree) (Γ : List SortCode) (d : Tree → Prop)
    (derived : d (instanceOf sorts values bs.length h)) :
    Formed (SortCode.substAll sorts bs ++ Γ) d (instanceOf sorts values bs.length h) := by
  unfold declaresLevel at declares
  split at declares
  · rename_i i x y
    obtain ⟨place, others⟩ := Bool.and_eq_true_iff.mp declares
    obtain ⟨one, sort⟩ := Bool.and_eq_true_iff.mp others
    obtain rfl := eq_of_beq place
    obtain rfl := eq_of_beq one
    have found : (SortCode.substAll sorts bs)[x]? = some levelSort := by
      rw [getElem?_substAll, of_decide_eq_true sort]; rfl
    have inside : (SortCode.substAll sorts bs ++ Γ)[x]? = some levelSort := by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1, found]
    exact fun _ => ⟨⟨inside, derived⟩, ⟨inside, derived⟩, trivial⟩
  · cases declares

theorem formed_of_asksNothing {t : Tree} {i : Nat} (states : statedBy t = some i) (passes : asksNothing i = true)
    (Γ : List SortCode) (d : Tree → Prop) : Formed Γ d t := by
  have no : aboutTrees.contains i = false := Bool.not_eq_true' _ ▸ (Bool.and_eq_true_iff.mp passes).2
  unfold Formed
  split
  · obtain rfl := Option.some.inj states
    exact fun mem => absurd (List.contains_iff_mem.mpr mem) (Bool.eq_false_iff.mp no)
  · trivial

/-- **The values of universe levels as the meaning of the judgments about them.** -/
def levelSemantics : Semantics where
  old := isDerived
  usual := asksNothing
  usual_old := isDerived_of_asksNothing
  State := Nat → Nat
  Says := Says
  says_old states derived ρ := says_of_derived ρ states derived
  says_lift all n ρ := (says_lift_iff n ρ _).mpr (all _)
  Formed := Formed
  formed_usual := formed_of_asksNothing
  formed_lift formed Δ _ more := formed_lift formed Δ more
  assumable := declaresLevel
  formed_assumable := formed_declared

/-! ## Instances of the inferences about levels -/

/-- The inference of the text with this name. -/
def codeOf (name : String) : InferenceCode := (codes[names.idxOf name]?).getD ⟨0, [], [], .idx 0⟩

theorem here (t : Tree) : t.substituteMany (supplied 0 []) = t := Term.substituteMany_ids t

theorem value_at (ρ : Nat → Nat) (a s : Tree) :
    value ρ (s.substituteMany (supplied 0 [a])) = value (push (value ρ a) ρ) s :=
  (value_substitute _ s).trans (congrArg (value · s) (funext fun | 0 => rfl | _ + 1 => rfl))

theorem value_below (n : Nat) (ρ : Nat → Nat) (a s : Tree) :
    value (push n ρ) (s.substituteMany (supplied 1 [a])) = value (push (value (push n ρ) a) ρ) s :=
  (value_substitute _ s).trans (congrArg (value · s) (funext fun | 0 => rfl | _ + 1 => rfl))

theorem imax_eq (l m : Nat) : Lean.Nat.imax l m = if m = 0 then 0 else max l m := by
  unfold Lean.Nat.imax
  rfl

/-- What holds at two numbers holds at the greater one. -/
theorem at_max {P : Nat → Prop} {a b : Nat} (first : P a) (second : P b) : P (max a b) := by
  rcases Nat.le_total a b with less | less
  · rwa [Nat.max_eq_right less]
  · rwa [Nat.max_eq_left less]

theorem at_imax {P : Nat → Prop} {a b : Nat} (zero : b = 0 → P 0) (first : 1 ≤ b → P a) (second : 1 ≤ b → P b) :
    P (Lean.Nat.imax a b) := by
  rw [imax_eq]
  split
  · exact zero ‹_›
  · exact at_max (first (by omega)) (second (by omega))

/-- What holds at both of two numbers holds at a number that is one of them. -/
theorem at_either {P : Nat → Prop} {n a b : Nat} (either : n = a ∨ n = b) (first : P a) (second : P b) : P n :=
  either.elim (· ▸ first) (· ▸ second)

theorem imax_max (a b c : Nat) :
    Lean.Nat.imax a (max b c) = Lean.Nat.imax a b ∨ Lean.Nat.imax a (max b c) = Lean.Nat.imax a c := by
  simp only [imax_eq]
  split <;> split <;> split <;> omega

theorem imax_imax (a b c : Nat) :
    Lean.Nat.imax a (Lean.Nat.imax b c) = Lean.Nat.imax a c ∨
      Lean.Nat.imax a (Lean.Nat.imax b c) = Lean.Nat.imax b c := by
  simp only [imax_eq]
  split <;> split <;> omega

/-- An instance of an inference as a statement about values. -/
macro "said" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_implies, forall_const,
    instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll, here, value_at, value_below,
    Nat.reduceAdd, levelSemantics, Says, value, values, valueAt, operate, push, nonzeroAt, withinAt, lowerAt] at *))

/-- An inference that concludes something about values keeps the semantics if it is true. -/
theorem keeps_of_truth {c : InferenceCode} {i : Nat} (states : judgmentOf c.conclusion = some i)
    (other : i ∉ aboutTrees)
    (truth : ∀ (sorts : List SortCode) (values : List Tree) (ρ : Nat → Nat),
      (∀ p ∈ c.premises, p.binders = [] → (∀ h ∈ p.hypotheses, Says ρ (instanceOf sorts values 0 h)) →
        Says ρ (instanceOf sorts values 0 p.judgment)) → Says ρ (instanceOf sorts values 0 c.conclusion)) :
    levelSemantics.Keeps c where
  formed sorts values Γ d _ := by
    have there := statedBy_instanceOf sorts values 0 states
    show Formed Γ d _
    unfold Formed
    split
    · rename_i same
      rw [same] at there
      obtain rfl := Option.some.inj there
      exact fun mem => absurd mem other
    · trivial
  truth := truth

theorem keeps_lowerZero : levelSemantics.Keeps (evaluated% (codeOf "LowerZero")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    exact premises

theorem keeps_lowerSucc : levelSemantics.Keeps (evaluated% (codeOf "LowerSucc")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    exact premises

theorem keeps_lowerMax : levelSemantics.Keeps (evaluated% (codeOf "LowerMax")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    exact at_max (P := fun n => value (push n ρ) _ ≤ _) premises.1 premises.2

theorem keeps_lowerAtZero : levelSemantics.Keeps (evaluated% (codeOf "LowerAtZero")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    exact at_imax (P := fun n => value (push n ρ) _ ≤ _) (fun _ => premises) (fun no => absurd no (by omega))
      (fun no => absurd no (by omega))

theorem keeps_lowerAtSucc : levelSemantics.Keeps (evaluated% (codeOf "LowerAtSucc")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    exact at_imax (P := fun n => value (push n ρ) _ ≤ _) (fun no => absurd no (by omega)) (fun _ => premises.1)
      (fun _ => premises.2)

theorem keeps_lowerAtMax : levelSemantics.Keeps (evaluated% (codeOf "LowerAtMax")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    exact at_either (P := fun n => value (push n ρ) _ ≤ _) (imax_max _ _ _) premises.1 premises.2

theorem keeps_lowerAtIMax : levelSemantics.Keeps (evaluated% (codeOf "LowerAtIMax")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    exact at_either (P := fun n => value (push n ρ) _ ≤ _) (imax_imax _ _ _) premises.1 premises.2

theorem keeps_lowerAtParameter : levelSemantics.Keeps (evaluated% (codeOf "LowerAtParameter")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    exact at_imax (P := fun n => value (push n ρ) _ ≤ _) (fun _ => premises.2.1) premises.2.2.2 premises.2.2.1

theorem keeps_lowerParameter : levelSemantics.Keeps (evaluated% (codeOf "LowerParameter")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    rcases Nat.eq_zero_or_pos (value ρ (values[1]?.getD (.idx 0))) with zero | more
    · rw [zero]
      exact premises.2.1
    · exact premises.2.2 more

theorem keeps_withinZero : levelSemantics.Keeps (evaluated% (codeOf "WithinZero")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by said; omega

theorem keeps_withinItself : levelSemantics.Keeps (evaluated% (codeOf "WithinItself")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by said; omega

theorem keeps_withinNonzero : levelSemantics.Keeps (evaluated% (codeOf "WithinNonzero")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by said; omega

theorem keeps_withinSucc : levelSemantics.Keeps (evaluated% (codeOf "WithinSucc")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by said; omega

theorem keeps_withinNext : levelSemantics.Keeps (evaluated% (codeOf "WithinNext")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by said; omega

theorem keeps_withinFirst : levelSemantics.Keeps (evaluated% (codeOf "WithinFirst")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by said; omega

theorem keeps_withinSecond : levelSemantics.Keeps (evaluated% (codeOf "WithinSecond")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by said; omega

theorem keeps_withinLast : levelSemantics.Keeps (evaluated% (codeOf "WithinLast")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    rw [imax_eq]
    split <;> omega

theorem keeps_withinLeft : levelSemantics.Keeps (evaluated% (codeOf "WithinLeft")) :=
  keeps_of_truth rfl (by decide) fun sorts values ρ premises => by
    said
    rw [imax_eq]
    split <;> omega

/-! ### Inferences that conclude something about levels -/

theorem isLevel_at {good : Nat → Prop} {a b s : Tree} (first : IsLevel good (s.substituteMany (supplied 0 [a])))
    (second : IsLevel good b) : IsLevel good (s.substituteMany (supplied 0 [b])) := by
  rw [isLevel_substitute] at first ⊢
  have all := isLevel_lift (c := 0) (n := 0) (good' := fun i => IsLevel good (supplied 0 [b] i))
    (fun i here => match i, here with
      | 0, _ => second
      | _ + 1, here => here) s first
  rwa [Scheme.lift_nothing] at all

/-- An inference that says nothing about values keeps the semantics if its terms are levels. -/
theorem keeps_of_levels {c : InferenceCode} {i : Nat} (states : judgmentOf c.conclusion = some i)
    (other : i ∉ aboutValues)
    (formed : ∀ (sorts : List SortCode) (values : List Tree) (Γ : List SortCode) (d : Tree → Prop),
      (∀ p ∈ c.premises, p.binders = [] → p.hypotheses = [] → Formed Γ d (instanceOf sorts values 0 p.judgment)) →
        Formed Γ d (instanceOf sorts values 0 c.conclusion)) : levelSemantics.Keeps c where
  formed := formed
  truth sorts values ρ _ := says_of_other ρ (statedBy_instanceOf sorts values 0 states) other

/-- An instance of an inference as a statement about levels. -/
macro "asked" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_implies, forall_const,
    reduceCtorEq, instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll, here, Nat.reduceAdd,
    levelSemantics, Formed, AreLevels, IsLevel, makesLevel, count] at * <;>
  simp only [aboutTrees, List.mem_cons, Nat.reduceEqDiff, or_true, true_or, true_implies, true_and, and_self] at *))

theorem keeps_levelCases : levelSemantics.Keeps (evaluated% (codeOf "LevelCases")) :=
  keeps_of_levels rfl (by decide) fun sorts values Γ d premises => by
    asked
    exact ⟨isLevel_at premises.2.1 premises.1, isLevel_at premises.2.2 premises.1⟩

/-- The equations of levels but for the distinction of cases, what `leveled` and `parameter` ask for, and the two
definitions with an equation of levels. -/
def aboutTerms : List InferenceCode := evaluated% (["LevelSymm", "LevelTrans", "Zero", "Succ", "Max", "IMax",
  "MaxZero", "MaxSelf", "MaxSwap", "MaxRegroup", "SuccMax", "SuccAbove", "IMaxZero", "IMaxSucc", "LeveledZero",
  "LeveledSucc", "LeveledMax", "LeveledIMax", "LeveledParameter", "AssumedParameter", "FactParameter", "FactEqual",
  "DefLevels", "DefProductlevel"].map codeOf)

theorem keeps_aboutTerms : ∀ c ∈ aboutTerms, levelSemantics.Keeps c := by
  simp only [aboutTerms, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> exact keeps_of_levels rfl (by decide) fun sorts values Γ d premises => by
    first | (asked; done) | (asked; tauto)

theorem explains_levels : levelSemantics.Explains (evaluated% (codeOf "DefLevels")) where
  concludes := by decide +kernel
  direct := by decide +kernel
  formed sorts values Γ d formed p mem := by
    obtain rfl := List.mem_singleton.mp mem
    asked
    exact formed

theorem explains_productlevel : levelSemantics.Explains (evaluated% (codeOf "DefProductlevel")) where
  concludes := by decide +kernel
  direct := by decide +kernel
  formed sorts values Γ d formed p mem := by
    obtain rfl := List.mem_singleton.mp mem
    asked
    tauto

/-! ## Equal values give a derivation -/

section Contexts
variable {arity : HeadCode → Option (List Arity × SortCode)}

theorem found_below {Ξ Ξ' : List SortCode} {c n : Nat}
    (more : ∀ i q, Ξ[i]? = some q → Ξ'[if i < c then i else i + n]? = some q) (bs : List SortCode) (i : Nat)
    (q : SortCode) (found : (bs ++ Ξ)[i]? = some q) :
    (bs ++ Ξ')[if i < c + bs.length then i else i + n]? = some q := by
  by_cases inside : i < bs.length
  · rw [ite_eq_left (by omega), List.getElem?_append_left inside]
    rwa [List.getElem?_append_left inside] at found
  · rw [List.getElem?_append_right (by omega)] at found
    have there := more _ _ found
    by_cases low : i - bs.length < c
    · rw [ite_eq_left low] at there
      rwa [ite_eq_left (by omega), List.getElem?_append_right (by omega)]
    · rw [ite_eq_right low] at there
      rwa [ite_eq_right (by omega), List.getElem?_append_right (by omega),
        show i + n - bs.length = i - bs.length + n by omega]

mutual
/-- A tree keeps its sort where there are more variables. -/
theorem sorted_lift {c n : Nat} : ∀ (t : Tree) {Ξ Ξ' : List SortCode} {q : SortCode},
    (∀ i q, Ξ[i]? = some q → Ξ'[if i < c then i else i + n]? = some q) →
      t.sorted arity Ξ q = true → (t.lift c n).sorted arity Ξ' q = true
  | .idx i, Ξ, Ξ', q, more, sorted => by
      unfold Term.sorted at sorted
      split at sorted
      · rename_i q' found
        have there := more i q' found
        by_cases small : i < c <;> simp only [Term.lift, small, ite_true, ite_false] at there ⊢ <;>
          (unfold Term.sorted; rw [there]; exact sorted)
      · cases sorted
  | .node k fields, Ξ, Ξ', q, more, sorted => by
      unfold Term.sorted at sorted
      unfold Term.lift Term.sorted
      split at sorted
      · obtain ⟨same, inner⟩ := Bool.and_eq_true_iff.mp sorted
        exact Bool.and_eq_true_iff.mpr ⟨same, sorted_lifts fields more inner⟩
      · cases sorted

theorem sorted_lifts {c n : Nat} : ∀ (fields : Fields HeadCode) {Ξ Ξ' : List SortCode}
    {as : List (List SortCode × SortCode)}, (∀ i q, Ξ[i]? = some q → Ξ'[if i < c then i else i + n]? = some q) →
      Fields.sorted arity fields Ξ as = true → Fields.sorted arity (Term.Fields.lift c n fields) Ξ' as = true
  | .nil, _, _, [], _, _ => rfl
  | .nil, _, _, _ :: _, _, no => by cases no
  | .cons _ _ _, _, _, [], _, no => by cases no
  | .cons d t rest, Ξ, Ξ', (bs, q) :: as, more, sorted => by
      obtain ⟨count, both⟩ := Bool.and_eq_true_iff.mp sorted
      obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp both
      obtain rfl := of_decide_eq_true count
      exact Bool.and_eq_true_iff.mpr ⟨count, Bool.and_eq_true_iff.mpr
        ⟨sorted_lift t (found_below more bs) first, sorted_lifts rest more others⟩⟩
end
end Contexts

/-- A level of the specification as a tree. The parameters stand for the trees `f`. -/
def write (f : Nat → Tree) : VLevel → Tree
  | .zero => .node (.operation 0 []) .nil
  | .succ l => .node (.operation 1 []) (.cons 0 (write f l) .nil)
  | .max l m => .node (.operation 2 []) (.cons 0 (write f l) (.cons 0 (write f m) .nil))
  | .imax l m => .node (.operation 3 []) (.cons 0 (write f l) (.cons 0 (write f m) .nil))
  | .param i => f i

theorem write_substitute (g f : Nat → Tree) :
    ∀ l : VLevel, (write f l).substituteMany g = write (fun i => (f i).substituteMany g) l
  | .zero => rfl
  | .succ l => by
      rw [write, substitute_node, substitute_fields_cons, underBinders_zero, write_substitute g f l]; rfl
  | .max l m => by
      rw [write, substitute_node, substitute_fields_cons, substitute_fields_cons, underBinders_zero,
        write_substitute g f l, write_substitute g f m]; rfl
  | .imax l m => by
      rw [write, substitute_node, substitute_fields_cons, substitute_fields_cons, underBinders_zero,
        write_substitute g f l, write_substitute g f m]; rfl
  | .param _ => rfl

theorem write_put (f : Nat → Tree) (k : Nat) (n : VLevel) :
    ∀ l : VLevel, write f (LevelInferences.put k n l) = write (fun i => if i = k then write f n else f i) l
  | .zero => rfl
  | .succ l => congrArg (fun t => Term.node (HeadCode.operation 1 []) (.cons 0 t .nil)) (write_put f k n l)
  | .max l m => congrArg₂ (fun t u => Term.node (HeadCode.operation 2 []) (.cons 0 t (.cons 0 u .nil)))
      (write_put f k n l) (write_put f k n m)
  | .imax l m => congrArg₂ (fun t u => Term.node (HeadCode.operation 3 []) (.cons 0 t (.cons 0 u .nil)))
      (write_put f k n l) (write_put f k n m)
  | .param i => by
      show write f (if i = k then n else .param i) = if i = k then write f n else f i
      split <;> rfl

/-- The operations of levels in numbers. -/
def levelOperations : List OperationCode :=
  [⟨0, [], levelSort⟩, ⟨0, [([], levelSort)], levelSort⟩, ⟨0, [([], levelSort), ([], levelSort)], levelSort⟩,
    ⟨0, [([], levelSort), ([], levelSort)], levelSort⟩]

/-- The equations of levels in numbers. -/
def equations : List InferenceCode := evaluated% (["LevelSymm", "LevelTrans", "Zero", "Succ", "Max", "IMax",
  "MaxZero", "MaxSelf", "MaxSwap", "MaxRegroup", "SuccMax", "SuccAbove", "IMaxZero", "IMaxSucc", "LevelCases"].map
    codeOf)

section Derived
variable {T : DefinitionCode} {c : InferenceCode} {G : SequentCode → Prop}

theorem arityOf_operation {i : Nat} {o : OperationCode} (found : T.operations[i]? = some o) (plain : o.parameters = 0) :
    arityOf T c (.operation i []) = some (o.fields.map (fieldAt []), o.result.subst []) := by
  simp only [arityOf, found, plain]
  rfl

theorem arityOf_level (known : T.operations.take 4 = levelOperations) :
    arityOf T c (.operation 0 []) = some ([], levelSort) ∧
    arityOf T c (.operation 1 []) = some ([([], levelSort)], levelSort) ∧
    arityOf T c (.operation 2 []) = some ([([], levelSort), ([], levelSort)], levelSort) ∧
    arityOf T c (.operation 3 []) = some ([([], levelSort), ([], levelSort)], levelSort) := by
  have at_place (i : Nat) (low : i < 4) : T.operations[i]? = levelOperations[i]? := by
    rw [← known, List.getElem?_take_of_lt low]
  exact ⟨arityOf_operation (at_place 0 (by decide)) rfl, arityOf_operation (at_place 1 (by decide)) rfl,
    arityOf_operation (at_place 2 (by decide)) rfl, arityOf_operation (at_place 3 (by decide)) rfl⟩

theorem write_sorted (known : T.operations.take 4 = levelOperations) {Γ : List SortCode} {f : Nat → Tree}
    (sorted : ∀ i, (f i).sorted (arityOf T c) Γ levelSort = true) :
    ∀ l : VLevel, (write f l).sorted (arityOf T c) Γ levelSort = true
  | .zero => by
      unfold write Term.sorted
      rw [(arityOf_level known).1]
      rfl
  | .succ l => by
      unfold write Term.sorted
      rw [(arityOf_level known).2.1]
      exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
        ⟨write_sorted known sorted l, rfl⟩⟩⟩
  | .max l m => by
      unfold write Term.sorted
      rw [(arityOf_level known).2.2.1]
      exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
        ⟨write_sorted known sorted l, Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
          ⟨write_sorted known sorted m, rfl⟩⟩⟩⟩⟩
  | .imax l m => by
      unfold write Term.sorted
      rw [(arityOf_level known).2.2.2]
      exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
        ⟨write_sorted known sorted l, Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
          ⟨write_sorted known sorted m, rfl⟩⟩⟩⟩⟩
  | .param i => sorted i

variable (T c G) in
/-- **A level wherever it stands**: a tree of the sort of levels that equals itself below all further variables and
hypotheses. -/
structure Stands (Γ : List SortCode) (hs : List Tree) (t : Tree) : Prop where
  sorted : t.sorted (arityOf T c) Γ levelSort = true
  same : ∀ (Δ : List SortCode) (is : List Tree),
    G ⟨Δ ++ Γ, is ++ hs.map (·.lift 0 Δ.length), (equal t t).lift 0 Δ.length⟩

theorem Stands.here {Γ : List SortCode} {hs : List Tree} {t : Tree} (stands : Stands T c G Γ hs t) :
    G ⟨Γ, hs, equal t t⟩ := by
  have there := stands.same [] []
  simpa only [List.nil_append, List.length_nil, SignatureIndexedABT.Scheme.lift_nothing, List.map_id_fun', id] using
    there

theorem Stands.below {Γ : List SortCode} {hs : List Tree} {t : Tree} (stands : Stands T c G Γ hs t) (h : Tree) :
    Stands T c G (levelSort :: Γ) (h :: hs.map (·.lift 0 1)) (t.lift 0 1) where
  sorted := sorted_lift t (fun _ _ found => found) stands.sorted
  same Δ is := by
    have there := stands.same (Δ ++ [levelSort]) (is ++ [h.lift 0 Δ.length])
    have hyps : (is ++ [h.lift 0 Δ.length]) ++ hs.map (·.lift 0 (Δ ++ [levelSort]).length) =
        is ++ (h :: hs.map (·.lift 0 1)).map (·.lift 0 Δ.length) := by
      rw [List.append_assoc, List.map_cons, List.map_map]
      refine congrArg (is ++ h.lift 0 Δ.length :: ·) (List.map_congr_left fun u _ => ?_)
      rw [List.length_append, List.length_singleton, Function.comp_apply, SignatureIndexedABT.Scheme.lift_lift,
        Nat.add_comm]
    rw [List.append_assoc, List.singleton_append, hyps, List.length_append, List.length_singleton, Nat.add_comm,
      ← SignatureIndexedABT.Scheme.lift_lift] at there
    exact there

/-! ### One equation -/

theorem allSorted_levels {arity : HeadCode → Option (List Arity × SortCode)} {Γ : List SortCode} :
    ∀ values : List Tree, (∀ t ∈ values, t.sorted arity Γ levelSort = true) →
      allSorted arity Γ values (List.replicate values.length ([], levelSort)) = true
  | [], _ => rfl
  | t :: ts, all => Bool.and_eq_true_iff.mpr ⟨all t (.head _), allSorted_levels ts fun u mem => all u (.tail _ mem)⟩

/-- An instance of an equation of levels, with levels for its unknowns. -/
theorem of_equation {r : InferenceCode} (closes : r.Closes T c G) (plain : r.parameters = 0) {Γ : List SortCode}
    {hs : List Tree} (values : List Tree)
    (unknowns : r.unknowns.map (fieldAt []) = List.replicate values.length ([], levelSort))
    (sorted : ∀ t ∈ values, t.sorted (arityOf T c) Γ levelSort = true)
    (premises : ∀ a ∈ r.premises, G ⟨SortCode.substAll [] a.binders ++ Γ,
      a.hypotheses.map (instanceOf [] values a.binders.length) ++ hs.map (·.lift 0 a.binders.length),
      instanceOf [] values a.binders.length a.judgment⟩)
    {t : Tree} (same : instanceOf [] values 0 r.conclusion = t) : G ⟨Γ, hs, t⟩ :=
  same ▸ closes Γ hs [] values (by rw [plain]; rfl) rfl (unknowns ▸ allSorted_levels values sorted) premises

/-- An instance of an equation of levels as a statement about trees. -/
macro "instantiate" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, SortCode.substAll,
    List.nil_append, List.map_nil, List.length_nil, SignatureIndexedABT.Scheme.lift_nothing, List.map_id_fun', id,
    instanceOf, fill, fillFields, children, HeadCode.subst, here, Nat.reduceAdd, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]))

/-- An inference stands in a list that is written out. -/
macro "listed" : tactic => `(tactic| repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

variable (closed : ∀ r ∈ equations, r.Closes T c G)
  (assumed : ∀ (Δ : List SortCode) (is : List Tree), ∀ t ∈ is, G ⟨Δ, is, t⟩)
  (known : T.operations.take 4 = levelOperations)
include closed assumed known

/-- **What the equations of levels derive in the specification is derived in every closed set of sequents**, for levels
in the place of the parameters. -/
theorem derived_of_equal {U : Nat} {l m : VLevel} (same : LevelInferences.Equal U l m) :
    ∀ {Γ : List SortCode} {hs : List Tree} {f : Nat → Tree}, (∀ i, Stands T c G Γ hs (f i)) →
      G ⟨Γ, hs, equal (write f l) (write f m)⟩ := by
  have sorted {Γ : List SortCode} {hs : List Tree} {f : Nat → Tree} (stands : ∀ i, Stands T c G Γ hs (f i))
      (l : VLevel) : (write f l).sorted (arityOf T c) Γ levelSort = true :=
    write_sorted known (fun i => (stands i).sorted) l
  induction same with
  | param _ => exact fun stands => (stands _).here
  | symm _ ih =>
      intro Γ hs f stands
      refine of_equation (closed (evaluated% (codeOf "LevelSymm")) (by listed)) rfl [write f _, write f _] rfl
        (by simp [sorted stands]) (by instantiate; exact ih stands) (by instantiate; rfl)
  | trans _ _ ih ih' =>
      intro Γ hs f stands
      refine of_equation (closed (evaluated% (codeOf "LevelTrans")) (by listed)) rfl
        [write f _, write f _, write f _] rfl (by simp [sorted stands])
        (by instantiate; exact ⟨ih stands, ih' stands⟩) (by instantiate; rfl)
  | zero =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "Zero")) (by listed)) rfl [] rfl (by simp) (by instantiate)
        (by instantiate; rfl)
  | succ _ ih =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "Succ")) (by listed)) rfl [write f _, write f _] rfl
        (by simp [sorted stands]) (by instantiate; exact ih stands) (by instantiate; rfl)
  | max _ _ ih ih' =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "Max")) (by listed)) rfl
        [write f _, write f _, write f _, write f _] rfl (by simp [sorted stands])
        (by instantiate; exact ⟨ih stands, ih' stands⟩) (by instantiate; rfl)
  | imax _ _ ih ih' =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "IMax")) (by listed)) rfl
        [write f _, write f _, write f _, write f _] rfl (by simp [sorted stands])
        (by instantiate; exact ⟨ih stands, ih' stands⟩) (by instantiate; rfl)
  | maxZero _ ih =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "MaxZero")) (by listed)) rfl [write f _] rfl
        (by simp [sorted stands]) (by instantiate; exact ih stands) (by instantiate; rfl)
  | maxSelf _ ih =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "MaxSelf")) (by listed)) rfl [write f _] rfl
        (by simp [sorted stands]) (by instantiate; exact ih stands) (by instantiate; rfl)
  | maxSwap _ _ ih ih' =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "MaxSwap")) (by listed)) rfl [write f _, write f _] rfl
        (by simp [sorted stands]) (by instantiate; exact ⟨ih stands, ih' stands⟩) (by instantiate; rfl)
  | maxRegroup _ _ _ ih ih' ih'' =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "MaxRegroup")) (by listed)) rfl
        [write f _, write f _, write f _] rfl (by simp [sorted stands])
        (by instantiate; exact ⟨ih stands, ih' stands, ih'' stands⟩) (by instantiate; rfl)
  | succMax _ _ ih ih' =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "SuccMax")) (by listed)) rfl [write f _, write f _] rfl
        (by simp [sorted stands]) (by instantiate; exact ⟨ih stands, ih' stands⟩) (by instantiate; rfl)
  | succAbove _ ih =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "SuccAbove")) (by listed)) rfl [write f _] rfl
        (by simp [sorted stands]) (by instantiate; exact ih stands) (by instantiate; rfl)
  | imaxZero _ ih =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "IMaxZero")) (by listed)) rfl [write f _] rfl
        (by simp [sorted stands]) (by instantiate; exact ih stands) (by instantiate; rfl)
  | imaxSucc _ _ ih ih' =>
      intro Γ hs f stands
      exact of_equation (closed (evaluated% (codeOf "IMaxSucc")) (by listed)) rfl [write f _, write f _] rfl
        (by simp [sorted stands]) (by instantiate; exact ⟨ih stands, ih' stands⟩) (by instantiate; rfl)
  | @cases l m k _ _ _ zero next =>
      intro Γ hs f stands
      let g : Nat → Tree := fun i => if i = k then .idx 0 else (f i).lift 0 1
      have own : g k = .idx 0 := ite_eq_left rfl
      have standsBelow (i : Nat) :
          Stands T c G (levelSort :: Γ) (equal (.idx 0) (.idx 0) :: hs.map (·.lift 0 1)) (g i) := by
        by_cases same : i = k
        · rw [same, own]
          exact ⟨decide_eq_true rfl, fun Δ is => assumed _ _ _ (List.mem_append_right _ (.head _))⟩
        · rw [show g i = (f i).lift 0 1 from ite_eq_right same]
          exact (stands i).below _
      have opened (depth : Nat) (a : Tree) (l : VLevel) :
          (write g l).substituteMany (supplied depth [a]) =
            write (fun i => if i = k then a else (f i).lift 0 depth) l := by
        rw [write_substitute]
        congr 1
        funext i
        by_cases same : i = k
        · rw [show g i = .idx 0 from ite_eq_left same, ite_eq_left same]
          exact Term.substituteMany_idx _ _
        · rw [show g i = (f i).lift 0 1 from ite_eq_right same, ite_eq_right same]
          exact SignatureIndexedABT.Scheme.substitute_supplied_lift depth [a] (f i)
      have atOwn (l : VLevel) : (write g l).substituteMany (supplied 0 [f k]) = write f l := by
        rw [opened]
        congr 1
        funext i
        split
        · rename_i same; rw [same]
        · exact SignatureIndexedABT.Scheme.lift_nothing _
      have atZero (l : VLevel) : (write g l).substituteMany (supplied 0 [.node (.operation 0 []) .nil]) =
          write f (LevelInferences.put k .zero l) := by
        rw [opened, write_put]
        congr 1
        funext i
        split
        · rfl
        · exact SignatureIndexedABT.Scheme.lift_nothing _
      have atNext (l : VLevel) :
          (write g l).substituteMany (supplied 1 [.node (.operation 1 []) (.cons 0 (.idx 0) .nil)]) =
            write g (LevelInferences.put k (.succ (.param k)) l) := by
        rw [opened, write_put]
        congr 1
        funext i
        split
        · rw [write, write, own]
        · rename_i other; exact (ite_eq_right other).symm
      have derived := closed (evaluated% (codeOf "LevelCases")) (by listed) Γ hs [] [write g l, write g m, f k] rfl rfl
        (Bool.and_eq_true_iff.mpr ⟨sorted standsBelow l, Bool.and_eq_true_iff.mpr ⟨sorted standsBelow m,
          Bool.and_eq_true_iff.mpr ⟨(stands k).sorted, rfl⟩⟩⟩)
        (by
          instantiate
          rw [atZero, atZero]
          refine ⟨(stands k).here, zero stands, ?_⟩
          have there := next standsBelow
          rw [← atNext, ← atNext] at there
          exact there)
      refine cast (congrArg (fun t => G ⟨Γ, hs, t⟩) ?_) derived
      instantiate
      rw [atOwn, atOwn]
      rfl
end Derived

/-! ### Reading a tree as a level -/

theorem makesLevel_cases {h : HeadCode} {n : Nat} (made : makesLevel h n) :
    h = .operation 0 [] ∧ n = 0 ∨ h = .operation 1 [] ∧ n = 1 ∨ h = .operation 2 [] ∧ n = 2 ∨
      h = .operation 3 [] ∧ n = 2 := by
  unfold makesLevel at made
  split at made
  · exact .inl ⟨rfl, made⟩
  · exact .inr (.inl ⟨rfl, made⟩)
  · exact .inr (.inr (.inl ⟨rfl, made⟩))
  · exact .inr (.inr (.inr ⟨rfl, made⟩))
  · exact made.elim

/-- Levels as the fields of an operation. -/
def writeFields (f : Nat → Tree) : List VLevel → Fields HeadCode
  | [] => .nil
  | l :: ls => .cons 0 (write f l) (writeFields f ls)

section Reading
variable {good : Nat → Prop} {U : Nat} {f : Nat → Tree}

mutual
/-- A level is written by a level of the specification, with the same values. -/
theorem exists_level (same : ∀ i, good i → f i = .idx i ∧ i < U) : ∀ t : Tree, IsLevel good t →
    ∃ l : VLevel, l.WF U ∧ write f l = t ∧ ∀ ks : List Nat, l.eval ks = value (fun i => ks.getD i 0) t
  | .idx i, here => ⟨.param i, (same i here).2, (same i here).1, fun _ => rfl⟩
  | .node h fields, ⟨made, here⟩ => by
      obtain ⟨ls, number, wf, rfl, evals⟩ := exists_levels same fields here
      rw [← number] at made
      have evals (ks : List Nat) : value (fun i => ks.getD i 0) (.node h (writeFields f ls)) =
          operate h (ls.map (·.eval ks)) := congrArg (operate h) (evals ks)
      rcases makesLevel_cases made with ⟨rfl, length⟩ | ⟨rfl, length⟩ | ⟨rfl, length⟩ | ⟨rfl, length⟩
      · obtain rfl := List.length_eq_zero_iff.mp length
        exact ⟨.zero, trivial, rfl, fun ks => (evals ks).symm⟩
      · obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp length
        exact ⟨.succ l, wf l (.head _), rfl, fun ks => (evals ks).symm⟩
      · obtain ⟨l, m, rfl⟩ := List.length_eq_two.mp length
        exact ⟨.max l m, ⟨wf l (.head _), wf m (.tail _ (.head _))⟩, rfl, fun ks => (evals ks).symm⟩
      · obtain ⟨l, m, rfl⟩ := List.length_eq_two.mp length
        exact ⟨.imax l m, ⟨wf l (.head _), wf m (.tail _ (.head _))⟩, rfl, fun ks => (evals ks).symm⟩

theorem exists_levels (same : ∀ i, good i → f i = .idx i ∧ i < U) : ∀ fields : Fields HeadCode,
    AreLevels good fields → ∃ ls : List VLevel,
    ls.length = count fields ∧ (∀ l ∈ ls, l.WF U) ∧ writeFields f ls = fields ∧
      ∀ ks : List Nat, values (fun i => ks.getD i 0) fields = ls.map (·.eval ks)
  | .nil, _ => ⟨[], rfl, (fun _ no => nomatch no), rfl, fun _ => rfl⟩
  | .cons 0 t rest, ⟨first, others⟩ => by
      obtain ⟨l, wf, rfl, eval⟩ := exists_level same t first
      obtain ⟨ls, number, wfs, rfl, evals⟩ := exists_levels same rest others
      exact ⟨l :: ls, congrArg (· + 1) number, List.forall_mem_cons.mpr ⟨wf, wfs⟩, rfl,
        fun ks => congrArg₂ List.cons (eval ks).symm (evals ks)⟩
  | .cons (_ + 1) _ _, no => no.elim
end
end Reading

/-- **Levels with the same values are equal in the logic.** This is the fact `FactEqual`: from `leveled(l)`,
`leveled(m)`, `l ≤ m` and `m ≤ l` at all values follows that `l ≈ m` is derived. -/
theorem derives_equal {T : DefinitionCode} {logic : List InferenceCode}
    (known : T.operations.take 4 = levelOperations) (has : ∀ r ∈ equations, r ∈ logic) :
    levelSemantics.Derives T logic (evaluated% (codeOf "FactEqual")) := by
  intro around G Γ hs d sorts values given premises
  have closed (r : InferenceCode) (mem : r ∈ equations) : r.Closes T around G := given.closed r (has r mem)
  have hereZero (Γ : List SortCode) (hs : List Tree) :
      G ⟨Γ, hs, equal (.node (.operation 0 []) .nil) (.node (.operation 0 []) .nil)⟩ :=
    of_equation (closed (evaluated% (codeOf "Zero")) (by listed)) rfl [] rfl (by simp) (by instantiate)
      (by instantiate; rfl)
  classical
  let f : Nat → Tree := fun i => if Good Γ d i then .idx i else .node (.operation 0 []) .nil
  have stands (i : Nat) : Stands T around G Γ hs (f i) := by
    by_cases good : Good Γ d i
    · rw [show f i = .idx i from ite_eq_left good]
      refine ⟨?_, given.below _ good.2⟩
      unfold Term.sorted
      rw [good.1]
      exact decide_eq_true rfl
    · rw [show f i = .node (.operation 0 []) .nil from ite_eq_right good]
      refine ⟨?_, fun Δ is => hereZero _ _⟩
      unfold Term.sorted
      rw [(arityOf_level known).1]
      rfl
  have reads (i : Nat) (good : Good Γ d i) : f i = .idx i ∧ i < Γ.length :=
    ⟨ite_eq_left good, (List.getElem?_eq_some_iff.mp good.1).1⟩
  have formed (t : Tree) (asks : Formed Γ d (.node (.judgment leveledAt []) (.cons 0 t .nil))) : IsLevel (Good Γ d) t :=
    (asks (by decide)).1
  have first := formed _ (premises _ (.head _) rfl rfl).formed
  have second := formed _ (premises _ (.tail _ (.head _)) rfl rfl).formed
  have less (ρ : Nat → Nat) := (premises _ (.tail _ (.tail _ (.head _))) rfl rfl).truth ρ rfl
  have more (ρ : Nat → Nat) := (premises _ (.tail _ (.tail _ (.tail _ (.head _)))) rfl rfl).truth ρ rfl
  obtain ⟨l, wf, same, eval⟩ := exists_level reads _ first
  obtain ⟨m, wf', same', eval'⟩ := exists_level reads _ second
  have equals : LevelInferences.Equal Γ.length l m := LevelInferences.equal_iff.mpr ⟨wf, wf',
    VLevel.equiv_def.mpr fun ks => (eval ks).trans ((Nat.le_antisymm (less _) (more _)).trans (eval' ks).symm)⟩
  have derived := derived_of_equal closed given.assumed known equals stands
  rw [same, same'] at derived
  exact derived

/-! ## All of them -/

/-- The inferences of the text about levels: the equations of the logic, the clauses without a derivation, the two
facts, and the two definitions with an equation of levels. -/
def aboutLevelsAlone : List InferenceCode := aboutTerms ++ evaluated% (["LevelCases", "LowerZero", "LowerSucc",
  "LowerMax", "LowerAtZero", "LowerAtSucc", "LowerAtMax", "LowerAtIMax", "LowerAtParameter", "LowerParameter",
  "WithinZero", "WithinItself", "WithinNonzero", "WithinSucc", "WithinNext", "WithinFirst", "WithinSecond",
  "WithinLast", "WithinLeft"].map codeOf)

/-- **Every inference about levels keeps their semantics.** -/
theorem keeps_aboutLevels : ∀ c ∈ aboutLevelsAlone, levelSemantics.Keeps c := by
  refine List.forall_mem_append.mpr ⟨keeps_aboutTerms, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨keeps_levelCases, keeps_lowerZero, keeps_lowerSucc, keeps_lowerMax, keeps_lowerAtZero, keeps_lowerAtSucc,
    keeps_lowerAtMax, keeps_lowerAtIMax, keeps_lowerAtParameter, keeps_lowerParameter, keeps_withinZero,
    keeps_withinItself, keeps_withinNonzero, keeps_withinSucc, keeps_withinNext, keeps_withinFirst, keeps_withinSecond,
    keeps_withinLast, keeps_withinLeft⟩

/-! ## What fails -/

/-- `parameter(l)` for every tree, without `leveled(l)`. -/
def everyParameter : InferenceCode := ⟨0, [([], levelSort)], [], .node (.inl (.judgment parameterAt []))
  (.cons 0 (.node (.inr 0) .nil) .nil)⟩

/-- Without its premise the fact `FactParameter` fails: not every tree is a level. -/
theorem everyParameter_fails : ¬ levelSemantics.Keeps everyParameter := fun keeps => by
  have formed := keeps.formed [] [.idx 0] [] (fun _ => True) (fun _ no => nomatch no) (by decide)
  exact nomatch formed.1.1

/-- `l ≈ m` from `l ≤ m` alone, without `m ≤ l`. -/
def halfEqual : InferenceCode :=
  { (evaluated% (codeOf "FactEqual") : InferenceCode) with
    premises := (evaluated% (codeOf "FactEqual") : InferenceCode).premises.take 3 }

/-- An equation of levels holds at the values `ρ`. -/
def HoldsAt (ρ : Nat → Nat) : Tree → Prop
  | .node (.judgment i _) (.cons 0 l (.cons 0 m .nil)) => i = equalAt → value ρ l = value ρ m
  | _ => True

/-- What follows for all values. -/
def Valid (q : SequentCode) : Prop := ∀ ρ, (∀ h ∈ q.hypotheses, HoldsAt ρ h) → HoldsAt ρ q.conclusion

theorem holdsAt_lift (n : Nat) (ρ : Nat → Nat) (t : Tree) :
    HoldsAt ρ (t.lift 0 n) ↔ HoldsAt (fun i => ρ (i + n)) t := by
  have here (t : Tree) : value ρ (t.lift 0 n) = value (fun i => ρ (i + n)) t := value_lift (fun _ => rfl) t
  match t with
  | .idx i => exact Iff.rfl
  | .node (.judgment i _) fields =>
      match fields with
      | .nil => exact Iff.rfl
      | .cons 0 _ .nil => exact Iff.rfl
      | .cons 0 t (.cons 0 m .nil) => exact imp_congr_right fun _ => iff_of_eq (congrArg₂ (· = ·) (here t) (here m))
      | .cons 0 _ (.cons 0 _ (.cons ..)) => exact Iff.rfl
      | .cons 0 _ (.cons (_ + 1) _ _) => exact Iff.rfl
      | .cons (_ + 1) _ _ => exact Iff.rfl
  | .node (.operation ..) _ => exact Iff.rfl
  | .node (.splice ..) _ => exact Iff.rfl
  | .node (.lambda ..) _ => exact Iff.rfl
  | .node (.multiLambda ..) _ => exact Iff.rfl
  | .node (.substitute ..) _ => exact Iff.rfl
  | .node (.collection ..) _ => exact Iff.rfl
  | .node (.unknown ..) _ => exact Iff.rfl
  | .node (.test ..) _ => exact Iff.rfl

/-- An inference without variables in its premises is valid if it is at each list of values. -/
theorem keeps_of_values {r : InferenceCode} (plain : ∀ a ∈ r.premises, a.binders = [] ∧ a.hypotheses = [])
    (holds : ∀ (sorts : List SortCode) (values : List Tree) (ρ : Nat → Nat),
      (∀ a ∈ r.premises, HoldsAt ρ (instanceOf sorts values 0 a.judgment)) →
        HoldsAt ρ (instanceOf sorts values 0 r.conclusion)) :
    r.Keeps Valid := fun sorts values Γ hs premises ρ given =>
  holds sorts values ρ fun a mem => by
    obtain ⟨binders, hyps, judgment⟩ := a
    obtain ⟨rfl, rfl⟩ := plain _ mem
    refine premises _ mem ρ fun h among => ?_
    obtain ⟨h', there, rfl⟩ := List.mem_map.mp among
    exact (holdsAt_lift 0 ρ h').mpr (given h' there)

/-- An equation of levels at values. -/
macro "compared" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_implies, instanceOf,
    fill, fillFields, children, HeadCode.subst, SortCode.substAll, List.length_nil, List.length_singleton, here,
    value_at, value_below, Nat.reduceAdd, HoldsAt, value, values, operate, push, equalAt, imax_eq] at *))

/-- The distinction of cases is valid: a value is zero or a successor. -/
theorem cases_keep : (evaluated% (codeOf "LevelCases") : InferenceCode).Keeps Valid := by
  intro sorts values Γ hs premises ρ given
  have moved (σ : Nat → Nat) (n : Nat) (all : ∀ h ∈ hs, HoldsAt (fun i => σ (i + n)) h) :
      ∀ h ∈ hs.map (·.lift 0 n), HoldsAt σ h := fun h mem => by
    obtain ⟨h', there, rfl⟩ := List.mem_map.mp mem
    exact (holdsAt_lift n σ h').mpr (all h' there)
  have zero := premises _ (.tail _ (.head _)) ρ (moved ρ 0 given)
  have next (u : Nat) := premises _ (.tail _ (.tail _ (.head _))) (push u ρ)
    (List.forall_mem_append.mpr ⟨List.forall_mem_singleton.mpr fun _ => rfl, moved (push u ρ) 1 given⟩)
  clear premises given moved
  simp only [PremiseCode.sequent] at zero next
  compared
  rcases Nat.eq_zero_or_pos (value ρ (values[2]?.getD (.idx 0))) with none | some
  · rw [none]
    exact zero
  · have there := next (value ρ (values[2]?.getD (.idx 0)) - 1)
    rwa [Nat.sub_add_cancel some] at there

/-- **The equations preserve validity for arbitrary trees at their variables.**
This stronger statement also applies under the hypotheses of a larger language. -/
theorem equations_keep : ∀ r ∈ equations, r.Keeps Valid := by
  unfold equations
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> first
    | exact cases_keep
    | refine keeps_of_values (by simp) (fun sorts values ρ premises => ?_)
  all_goals compared
  all_goals first | omega | simp [premises]

/-- The sorted instances used in the level computation satisfy the same law. -/
theorem equations_valid (T : DefinitionCode) (c : InferenceCode) : ∀ r ∈ equations, r.Closes T c Valid :=
  fun r mem Γ hs sorts values _ _ _ => equations_keep r mem sorts values Γ hs

/-- **The logic does not derive `l ≈ m` from `l ≤ m` alone.** So the fact `FactEqual` needs both comparisons: with
`l = 0` and `m = 1` the first one holds, and `0 ≈ 1` is not derived by the equations of levels. -/
theorem halfEqual_fails (T : DefinitionCode) : ¬ levelSemantics.Derives T equations halfEqual := fun derives => by
  let zero : Tree := .node (.operation 0 []) .nil
  have given : DerivedIn T equations halfEqual Valid [] [] fun _ => False :=
    ⟨equations_valid T halfEqual, fun Δ is t mem ρ given => given t mem, fun _ no => no.elim⟩
  have wrong := derives halfEqual Valid [] [] _ [] [zero, .node (.operation 1 []) (.cons 0 zero .nil)] given ?_
  · exact absurd (wrong (fun _ => 0) (fun _ no => nomatch no) rfl) (by decide)
  · simp only [halfEqual, List.take, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      true_implies]
    refine ⟨⟨fun old => absurd old (by decide +kernel), fun _ => ⟨⟨rfl, trivial⟩, trivial⟩,
        fun ρ no => absurd no (by decide)⟩,
      ⟨fun old => absurd old (by decide +kernel), fun _ => ⟨⟨rfl, ⟨rfl, trivial⟩, trivial⟩, trivial⟩,
        fun ρ no => absurd no (by decide)⟩,
      ⟨fun old => absurd old (by decide +kernel), fun mem => absurd mem (by decide), fun ρ _ => Nat.zero_le _⟩⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
