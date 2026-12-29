module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.OneAnswer
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.OneAnswer
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SameNames
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SameNames
import all Init.Data.Repr

/-!
# A name says one thing

In Lean's logic `says(h, S)` tells what is known of a head `h`. If the lines tell one thing of each issued name, then
one thing is said of each head. For the members, constructors and recursors of an inductive block this is a statement
about the inferences that compute their types: the parts of the block that are looked up, the premises of a recursor for
each constructor, and the recursor's own type. All of them are functions of what they ask.

* `leanModes`: what each of these judgments asks. A motive that is given can be asked by its head and by its function.
* `Region`: in which lists they are asked. For the type of a recursor, a list has one motive for each type of the block
  that has been passed, and each of these belongs to its own type.
* `applied_of_at`, `named_of_recursive`, `former_places`: what separates inferences whose conclusions have a common
  instance.
* `says_one_thing`: **what a head says is the same, however it is derived**, in all worlds of the logic.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open CodedDerivations
open ParametricSource (objects)

/-! ## What is asked -/

/-- **The judgments about declarations, and what they ask**: each field that is asked is marked. -/
def askedFields : List (String × List (List Bool)) :=
  let ask (known told : Nat) := List.replicate known true ++ List.replicate told false
  [("issued", [ask 1 1]), ("says", [ask 1 1]), ("member", [ask 4 1]), ("former", [ask 5 1]), ("inside", [ask 4 1]),
    ("after", [ask 2 1]), ("nth", [ask 2 1]), ("motive", [ask 1 4, [false, false, true, false, false]]),
    ("at", [ask 1 3]), ("recursive", [ask 2 4]), ("every", [ask 4 1]), ("minor", [ask 6 1]), ("recursion", [ask 9 3]),
    ("methods", [ask 9 3]), ("classSort", [ask 2 1])]

/-- The same, with the numbers of the judgments. -/
def askedNumbers : List (Nat × List (List Bool)) :=
  evaluated% (askedFields.map fun x => (judgmentNames.idxOf x.1, x.2))

/-- What the judgment with the number `i` asks. -/
def leanModes : Modes := fun i => (askedNumbers.lookup i).getD []

/-- Whether a judgment is one of these. -/
def aboutDeclarations (i : Nat) : Bool := (askedNumbers.lookup i).isSome

/-- The inferences that conclude them. -/
def forDeclarations : List InferenceCode :=
  evaluated% ((codes.take firstOwn).filter fun c => (judgmentOf c.conclusion).any aboutDeclarations)

theorem forDeclarations_eq : forDeclarations =
    (codes.take firstOwn).filter fun c => (judgmentOf c.conclusion).any aboutDeclarations := by kernel_reflexivity

/-- The numbers of some of these judgments. -/
def motiveNumber : Nat := evaluated% (judgmentNames.idxOf "motive")
def atNumber : Nat := evaluated% (judgmentNames.idxOf "at")
def recursiveNumber : Nat := evaluated% (judgmentNames.idxOf "recursive")
def formerNumber : Nat := evaluated% (judgmentNames.idxOf "former")
def insideNumber : Nat := evaluated% (judgmentNames.idxOf "inside")
def methodsNumber : Nat := evaluated% (judgmentNames.idxOf "methods")
def recursionNumber : Nat := evaluated% (judgmentNames.idxOf "recursion")

/-- The judgments that are asked where no motive is given. -/
def outsideRecursor (i : Nat) : Bool :=
  (evaluated% (["issued", "says", "member", "former", "inside", "after", "nth"].map judgmentNames.idxOf) : List Nat).any
    (Nat.beq i)

/-- The two judgments that compute the type of a recursor. -/
def computing (i : Nat) : Bool := Nat.beq i methodsNumber || Nat.beq i recursionNumber

/-! ## Inferences by their names -/

def typeMember : InferenceCode := evaluated% (codeOf "TypeMember")
def constructorMember : InferenceCode := evaluated% (codeOf "ConstructorMember")
def recursorMember : InferenceCode := evaluated% (codeOf "RecursorMember")
def quotientMember : InferenceCode := evaluated% (codeOf "QuotientMember")
def classMember : InferenceCode := evaluated% (codeOf "ClassMember")
def liftMember : InferenceCode := evaluated% (codeOf "LiftMember")
def memberParameter : InferenceCode := evaluated% (codeOf "MemberParameter")
def memberType : InferenceCode := evaluated% (codeOf "MemberType")
def memberConstructor : InferenceCode := evaluated% (codeOf "MemberConstructor")
def formerHere : InferenceCode := evaluated% (codeOf "FormerHere")
def formerAfter : InferenceCode := evaluated% (codeOf "FormerAfter")
def insideType : InferenceCode := evaluated% (codeOf "InsideType")
def insideWhere : InferenceCode := evaluated% (codeOf "InsideWhere")
def insideNested : InferenceCode := evaluated% (codeOf "InsideNested")
def atType : InferenceCode := evaluated% (codeOf "AtType")
def atIndex : InferenceCode := evaluated% (codeOf "AtIndex")
def recursiveType : InferenceCode := evaluated% (codeOf "RecursiveType")
def recursiveOver : InferenceCode := evaluated% (codeOf "RecursiveOver")
def minorField : InferenceCode := evaluated% (codeOf "MinorField")
def minorRecursive : InferenceCode := evaluated% (codeOf "MinorRecursive")
def minorEnd : InferenceCode := evaluated% (codeOf "MinorEnd")
def recursionParameter : InferenceCode := evaluated% (codeOf "RecursionParameter")
def recursionType : InferenceCode := evaluated% (codeOf "RecursionType")
def recursionNested : InferenceCode := evaluated% (codeOf "RecursionNested")
def methodsRule : InferenceCode := evaluated% (codeOf "MethodsRule")

/-- **The pairs of inferences whose conclusions can answer the same question**, as far as one sees from them alone. -/
def doubtful : List (InferenceCode × InferenceCode) :=
  [(typeMember, quotientMember), (constructorMember, classMember), (recursorMember, liftMember),
    (memberParameter, memberType), (memberParameter, memberConstructor), (formerHere, formerAfter), (atType, atIndex),
    (recursiveType, recursiveOver), (minorField, minorRecursive), (minorField, minorEnd), (minorRecursive, minorEnd)]

/-- Whether two inferences never answer the same question. -/
def separate (c c' : InferenceCode) : Bool :=
  (judgmentOf c.conclusion).all fun i => !(judgmentOf c'.conclusion).any (Nat.beq i) ||
    (leanModes i).all fun m => clash (questionOf m c.conclusion) (questionOf m c'.conclusion)

/-- **All other pairs are separate.** -/
theorem separated : (forDeclarations.all fun c => forDeclarations.all fun c' => separate c c' ||
    (decide (c = c') || (doubtful.contains (c, c') || doubtful.contains (c', c)))) = true := by kernel_reflexivity

/-- **All inferences but one are well moded.** -/
theorem well_moded : (forDeclarations.all fun c => (judgmentOf c.conclusion).all fun i =>
    (leanModes i).all fun m => c.moded leanModes m || decide (c = methodsRule)) = true := by kernel_reflexivity

/-! ## Parts of trees -/

section Parts
variable {Q : Type}

/-- The field with the number `k`. -/
def fieldAt' : Nat → SignatureIndexedABT.Fields Q → SignatureIndexedABT.Term Q
  | 0, .cons _ t _ => t
  | k + 1, .cons _ _ rest => fieldAt' k rest
  | _, .nil => .idx 0

/-- The part of a tree at a path. -/
def partAt : List Nat → SignatureIndexedABT.Term Q → SignatureIndexedABT.Term Q
  | [], t => t
  | k :: ks, .node _ fields => partAt ks (fieldAt' k fields)
  | _ :: _, .idx i => .idx i

/-- The operation at the top of a tree. -/
def topOf : SignatureIndexedABT.Term Q → Option Q
  | .node h _ => some h
  | .idx _ => none
end Parts

/-- Some operations of the text. -/
def appHead : HeadCode := evaluated% (operationNamed "lean:app")
def piHead : HeadCode := evaluated% (operationNamed "lean:pi")
def constHead : HeadCode := evaluated% (operationNamed "Const")
def memberHead : HeadCode := evaluated% (operationNamed "Member")
def firstHead : HeadCode := evaluated% (operationNamed "First")
def nextHead : HeadCode := evaluated% (operationNamed "Next")
def typeOfHead : HeadCode := evaluated% (operationNamed "TypeOf")

def appTree (f a : Tree) : Tree := .node appHead (.cons 0 f (.cons 0 a .nil))
def constTree (h : Tree) : Tree := .node constHead (.cons 0 h .nil)
def memberTree (h k : Tree) : Tree := .node memberHead (.cons 0 h (.cons 0 k .nil))

/-- The place of the type with the number `i` in a block. -/
def placeTree : Nat → Tree
  | 0 => .node firstHead .nil
  | i + 1 => .node nextHead (.cons 0 (placeTree i) .nil)

/-- Whether a goal is the type of a recursor. -/
def isTypeOf (t : Tree) : Bool := decide (topOf t = some typeOfHead)

theorem substitute_one (σ : Nat → Tree) (h : HeadCode) (a : Tree) :
    SignatureIndexedABT.Term.substituteMany σ (.node h (.cons 0 a .nil)) =
      .node h (.cons 0 (a.substituteMany σ) .nil) := by
  rw [substitute_node, substitute_fields_cons, underBinders_zero]
  rfl

theorem substitute_two (σ : Nat → Tree) (h : HeadCode) (a b : Tree) :
    SignatureIndexedABT.Term.substituteMany σ (.node h (.cons 0 a (.cons 0 b .nil))) =
      .node h (.cons 0 (a.substituteMany σ) (.cons 0 (b.substituteMany σ) .nil)) := by
  rw [substitute_node, substitute_fields_cons, substitute_fields_cons, underBinders_zero]
  rfl

theorem placeTree_substitute (σ : Nat → Tree) : ∀ i : Nat, (placeTree i).substituteMany σ = placeTree i
  | 0 => rfl
  | i + 1 => by rw [placeTree, substitute_one, placeTree_substitute σ i]

theorem placeTree_injective : ∀ {i j : Nat}, placeTree i = placeTree j → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, same => absurd (Option.some.inj (congrArg topOf same)) (by decide)
  | _ + 1, 0, same => absurd (Option.some.inj (congrArg topOf same)) (by decide)
  | _ + 1, _ + 1, same => congrArg _ (placeTree_injective (congrArg (partAt [0]) same))

theorem topOf_substitute (σ : Nat → Tree) {t : Tree} {h : HeadCode} (top : topOf t = some h) :
    topOf (t.substituteMany σ) = some h := by
  match t, top with
  | .node _ _, top => exact top

theorem isTypeOf_substitute (σ : Nat → Tree) {t : Tree} (is : isTypeOf t = true) :
    isTypeOf (t.substituteMany σ) = true :=
  decide_eq_true (topOf_substitute σ (of_decide_eq_true is))

/-! ## Applications -/

/-- `f` is `t` with `n` arguments. -/
inductive Applied (t : Tree) : Nat → Tree → Prop
  | none : Applied t 0 t
  | app {n : Nat} {f : Tree} (a : Tree) (head : Applied t n f) : Applied t (n + 1) (appTree f a)

theorem Applied.substitute (σ : Nat → Tree) {t f : Tree} {n : Nat} (applied : Applied t n f) :
    Applied (t.substituteMany σ) n (f.substituteMany σ) := by
  induction applied with
  | none => exact .none
  | app a _ ih => rw [appTree, substitute_two]; exact .app _ ih

theorem Applied.top {c f : Tree} {n : Nat} (applied : Applied (constTree c) n f) :
    topOf f = some constHead ∨ topOf f = some appHead := by
  cases applied with
  | none => exact .inl rfl
  | app a _ => exact .inr rfl

/-- What a constant is applied to is counted in one way. -/
theorem Applied.unique {c c' f : Tree} {n m : Nat} (applied : Applied (constTree c) n f)
    (other : Applied (constTree c') m f) : n = m ∧ c = c' := by
  induction applied generalizing m with
  | none =>
      generalize same : constTree c = f at other
      cases other with
      | none => exact ⟨rfl, congrArg (partAt [0]) same⟩
      | app a _ => exact absurd (Option.some.inj (congrArg topOf same)) (by decide)
  | @app n f a head ih =>
      generalize same : appTree f a = g at other
      cases other with
      | none => exact absurd (Option.some.inj (congrArg topOf same)) (by decide)
      | @app m f' a' head' =>
          obtain rfl : f = f' := congrArg (partAt [0]) same
          exact ⟨congrArg _ (ih head').1, (ih head').2⟩

/-- The first place stands for the name of the declaration. -/
def nameGone : Nat → Tree
  | 0 => placeTree 0
  | i + 1 => .idx (i + 1)

/-- **A tree with the name of the declaration in it**, which is the variable `0`. -/
def Named (f : Tree) : Prop := f.substituteMany nameGone ≠ f

theorem Applied.named {k f : Tree} {n : Nat} (applied : Applied (constTree (memberTree (.idx 0) k)) n f) : Named f := by
  induction applied with
  | none =>
      intro same
      rw [constTree, memberTree, substitute_one, substitute_two, SignatureIndexedABT.Term.substituteMany_idx] at same
      exact Option.some_ne_none firstHead (congrArg (topOf ∘ partAt [0, 0]) same)
  | app a _ ih =>
      intro same
      rw [appTree, substitute_two] at same
      exact ih (congrArg (partAt [0]) same)

/-! ## Lists of motives -/

/-- A judgment about a motive: the head of its type, the type's type, the type as a function of the name, the type
itself, and the motive. -/
def motiveTree (a b : SortCode) (h T f d v : Tree) : Tree :=
  .node (.judgment motiveNumber []) (.cons 0 h (.cons 0 T (.cons 0 (.node (.lambda a b) (.cons 1 f .nil))
    (.cons 0 d (.cons 0 v .nil)))))

/-- **A motive for the type with the number `j`** of the block `h`, where the block has `n` parameters. -/
def IsMotive (n : Nat) (h : Tree) (j : Nat) (t : Tree) : Prop :=
  ∃ a b T f d v, Applied (constTree (memberTree (.idx 0) (placeTree j))) n f ∧
    t = motiveTree a b (memberTree h (placeTree j)) T f d v

/-- **A list with one motive for each of the first `i` types**, and nothing else about declarations. -/
def Motives (n : Nat) (h : Tree) (i : Nat) (hyps : List Tree) : Prop :=
  ∃ given : Nat → Tree, (∀ j < i, IsMotive n h j (given j)) ∧
    ∀ t ∈ hyps, (statedBy t).any aboutDeclarations = true → ∃ j < i, t = given j

theorem statedBy_lift_from (c b : Nat) : ∀ t : Tree, statedBy (t.lift c b) = statedBy t
  | .idx i => by
      rw [SignatureIndexedABT.Term.lift]
      split <;> rfl
  | .node h _ => by cases h <;> rfl

theorem placeTree_lift (c b : Nat) : ∀ i : Nat, (placeTree i).lift c b = placeTree i
  | 0 => rfl
  | i + 1 => congrArg (fun t => SignatureIndexedABT.Term.node nextHead (.cons 0 t .nil)) (placeTree_lift (c + 0) b i)

theorem Applied.lift (c b : Nat) {t f : Tree} {n : Nat} (applied : Applied t n f) :
    Applied (t.lift c b) n (f.lift c b) := by
  induction applied with
  | none => exact .none
  | app a _ ih => exact .app _ ih

theorem IsMotive.lifted {n : Nat} {h : Tree} {j : Nat} {t : Tree} (is : IsMotive n h j t) (b : Nat) :
    IsMotive n (h.lift 0 b) j (t.lift 0 b) := by
  obtain ⟨a, c, T, f, d, v, applied, rfl⟩ := is
  refine ⟨a, c, T.lift 0 b, f.lift 1 b, d.lift 0 b, v.lift 0 b, ?_, ?_⟩
  · have made := applied.lift 1 b
    rwa [show (constTree (memberTree (.idx 0) (placeTree j))).lift 1 b =
      constTree (memberTree (.idx 0) ((placeTree j).lift 1 b)) from rfl, placeTree_lift] at made
  · rw [show (motiveTree a c (memberTree h (placeTree j)) T f d v).lift 0 b = motiveTree a c
      (memberTree (h.lift 0 b) ((placeTree j).lift 0 b)) (T.lift 0 b) (f.lift 1 b) (d.lift 0 b) (v.lift 0 b) from rfl,
      placeTree_lift]

theorem Motives.lifted {n : Nat} {h : Tree} {i : Nat} {hyps : List Tree} (motives : Motives n h i hyps) (b : Nat) :
    Motives n (h.lift 0 b) i (hyps.map (·.lift 0 b)) := by
  obtain ⟨given, are, all⟩ := motives
  refine ⟨fun j => (given j).lift 0 b, fun j inside => (are j inside).lifted b, fun t mem about => ?_⟩
  obtain ⟨s, there, rfl⟩ := List.mem_map.mp mem
  rw [statedBy_lift_from] at about
  obtain ⟨j, inside, is⟩ := all s there about
  exact ⟨j, inside, congrArg _ is⟩

/-- Judgments that are not about declarations can be added. -/
theorem Motives.more {n : Nat} {h : Tree} {i : Nat} {hyps : List Tree} (motives : Motives n h i hyps) {more : List Tree}
    (other : ∀ t ∈ more, (statedBy t).any aboutDeclarations = false) : Motives n h i (more ++ hyps) := by
  obtain ⟨given, are, all⟩ := motives
  refine ⟨given, are, fun t mem about => (List.mem_append.mp mem).elim (fun mem => ?_) (all t · about)⟩
  exact absurd ((other t mem).symm.trans about) Bool.false_ne_true

theorem Motives.other {n : Nat} {h : Tree} {i : Nat} {hyps : List Tree} (motives : Motives n h i hyps) {t : Tree}
    (is : (statedBy t).any aboutDeclarations = false) : Motives n h i (t :: hyps) :=
  motives.more (more := [t]) fun s mem => by rwa [List.mem_singleton.mp mem]

/-- A motive for the next type can be added. -/
theorem Motives.next {n : Nat} {h : Tree} {i : Nat} {hyps : List Tree} (motives : Motives n h i hyps) {t : Tree}
    (is : IsMotive n h i t) : Motives n h (i + 1) (t :: hyps) := by
  obtain ⟨given, are, all⟩ := motives
  refine ⟨fun j => if j < i then given j else t, fun j inside => ?_, fun s mem about => ?_⟩
  · by_cases before : j < i
    · simpa only [ite_eq_left before] using are j before
    · obtain rfl : j = i := by omega
      simpa only [ite_eq_right before] using is
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨i, Nat.lt_succ_self i, by simp only [Nat.lt_irrefl, ite_false]⟩
    · obtain ⟨j, inside, is⟩ := all s mem about
      exact ⟨j, by omega, by simpa only [ite_eq_left inside] using is⟩

/-- What is given about declarations is a motive. -/
theorem Motives.states {n : Nat} {h : Tree} {i : Nat} {hyps : List Tree} (motives : Motives n h i hyps) {t : Tree}
    (mem : t ∈ hyps) {k : Nat} (states : statedBy t = some k) (about : aboutDeclarations k = true) :
    ∃ j < i, IsMotive n h j t ∧ k = motiveNumber := by
  obtain ⟨given, are, all⟩ := motives
  obtain ⟨j, inside, rfl⟩ := all t mem (by rw [states]; exact about)
  refine ⟨j, inside, are j inside, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, is⟩ := are j inside
  rw [is] at states
  exact (Option.some.inj states).symm

/-- A list without judgments about declarations. -/
theorem motives_none {hyps : List Tree} (none : ∀ t ∈ hyps, (statedBy t).any aboutDeclarations = false) (n : Nat)
    (h : Tree) : Motives n h 0 hyps :=
  ⟨fun _ => h, fun _ no => absurd no (Nat.not_lt_zero _),
    fun t mem about => absurd ((none t mem).symm.trans about) Bool.false_ne_true⟩

/-- If no motive is given, then the block does not matter. -/
theorem Motives.any {n : Nat} {h : Tree} {hyps : List Tree} (motives : Motives n h 0 hyps) (n' : Nat) (h' : Tree) :
    Motives n' h' 0 hyps := by
  obtain ⟨_, _, all⟩ := motives
  refine motives_none (fun t mem => Bool.eq_false_iff.mpr fun about => ?_) n' h'
  obtain ⟨j, no, _⟩ := all t mem about
  exact absurd no (Nat.not_lt_zero _)

/-! ## In which lists the judgments are asked -/

/-- **In which lists a judgment about declarations is asked.** Outside of a recursor no motive is given. The two
judgments that compute the type of a recursor are asked for this type. The first of them passes the types of the block
one after the other, and for each type that has been passed there is a motive. -/
structure Region (hyps : List Tree) (t : Tree) : Prop where
  given : ∃ n h i, Motives n h i hyps
  outside : (statedBy t).any outsideRecursor = true → Motives 0 (.idx 0) 0 hyps
  wanted : (statedBy t).any computing = true → isTypeOf (partAt [8] t) = true
  passed : (statedBy t).any (Nat.beq recursionNumber) = true → ∃ n i, Motives n (partAt [0] t) i hyps ∧
    partAt [2] t = placeTree i ∧ Applied (constTree (.idx 0)) n (partAt [4, 0] t)

/-- The unknown without arguments that stands in a field. -/
def unknownField : Nat → SignatureIndexedABT.Fields (HeadCode ⊕ Nat) → Option Nat
  | 0, .cons 0 (.node (.inr n) .nil) _ => some n
  | k + 1, .cons _ _ rest => unknownField k rest
  | _, _ => none

theorem field_of_unknown (ρ : Nat → Tree) (depth : Nat) : ∀ {k n : Nat}
    {fields : SignatureIndexedABT.Fields (HeadCode ⊕ Nat)}, unknownField k fields = some n →
      fieldAt' k (fillFields id ρ depth fields) = SignatureIndexedABT.Term.lift 0 depth (ρ n)
  | 0, _, .cons 0 (.node (.inr n) .nil) _, rfl => fill_unknown id ρ depth n
  | k + 1, _, .cons _ _ rest, found => field_of_unknown ρ depth (k := k) (fields := rest) found

/-- The unknown that stands for the goal in a judgment. -/
def goalOf : SchemeTree → Option Nat
  | .node (.inl (.judgment i _)) fields => bif computing i then unknownField 8 fields else none
  | _ => none

theorem goal_filled (ρ : Nat → Tree) (depth : Nat) {n : Nat} : ∀ {t : SchemeTree}, goalOf t = some n →
    (judgmentOf t).any computing = true ∧ partAt [8] (fill id ρ depth t) = SignatureIndexedABT.Term.lift 0 depth (ρ n)
  | .node (.inl (.judgment i _)) fields, found => by
      rw [goalOf] at found
      cases is : computing i with
      | true =>
        rw [is] at found
        exact ⟨is, field_of_unknown ρ depth found⟩
      | false => rw [is] at found; cases found

/-- **Whether a premise is asked as the conclusion is**: under no further judgments about declarations, outside of a
recursor only if the conclusion is, and for the same goal. -/
def simplePremise (c : InferenceCode) (p : PremiseCode) : Bool :=
  p.hypotheses.all (fun t => (judgmentOf t).any fun i => !aboutDeclarations i) &&
    ((!(judgmentOf p.judgment).any outsideRecursor || (judgmentOf c.conclusion).any outsideRecursor) &&
      ((!(judgmentOf p.judgment).any computing || (goalOf c.conclusion).any fun n => goalOf p.judgment = some n) &&
        !(judgmentOf p.judgment).any (Nat.beq recursionNumber)))

theorem states_of_premise (p : PremiseCode) (ρ : Nat → Tree) {i : Nat} (states : judgmentOf p.judgment = some i) :
    statedBy (p.stated ρ) = some i := statedBy_fill ρ _ states

theorem Motives.under {n : Nat} {h : Tree} {i : Nat} {hyps : List Tree} (motives : Motives n h i hyps)
    {p : PremiseCode} (plain : p.hypotheses.all (fun t => (judgmentOf t).any fun i => !aboutDeclarations i) = true)
    (ρ : Nat → Tree) : Motives n (h.lift 0 p.binders.length) i (p.under ρ hyps) := by
  refine (motives.lifted p.binders.length).more fun t mem => ?_
  obtain ⟨s, there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨k, states, other⟩ := exists_judgment (List.all_eq_true.mp plain s there)
  rw [statedBy_fill ρ _ states]
  exact (Bool.not_eq_true' _).mp other

theorem simple_closed {c : InferenceCode} {p : PremiseCode} (simple : simplePremise c p = true) {ρ : Nat → Tree}
    {hyps : List Tree} (region : Region hyps (fill id ρ 0 c.conclusion)) {i k : Nat}
    (concludes : judgmentOf c.conclusion = some i) (asks : judgmentOf p.judgment = some k) :
    Region (p.under ρ hyps) (p.stated ρ) := by
  obtain ⟨plain, rest⟩ := Bool.and_eq_true_iff.mp simple
  obtain ⟨out, rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨goal, other⟩ := Bool.and_eq_true_iff.mp rest
  have states := states_of_premise p ρ asks
  have told : statedBy (fill id ρ 0 c.conclusion) = some i := statedBy_fill ρ 0 concludes
  obtain ⟨n, h, j, motives⟩ := region.given
  refine ⟨⟨n, _, j, motives.under plain ρ⟩, fun is => ?_, fun is => ?_, fun is => ?_⟩
  · rw [states, ← asks] at is
    rw [is, Bool.not_true, Bool.false_or, concludes, ← told] at out
    exact ((region.outside out).under plain ρ).any 0 (.idx 0)
  · rw [states, ← asks] at is
    rw [is, Bool.not_true, Bool.false_or] at goal
    obtain ⟨m, first, second⟩ : ∃ m, goalOf c.conclusion = some m ∧ goalOf p.judgment = some m := by
      cases found : goalOf c.conclusion with
      | none => rw [found] at goal; cases goal
      | some m => rw [found] at goal; exact ⟨m, rfl, of_decide_eq_true goal⟩
    obtain ⟨computes, before⟩ := goal_filled ρ 0 first
    have wanted := region.wanted (by rw [told, ← concludes]; exact computes)
    rw [before, lift_nothing] at wanted
    rw [PremiseCode.stated, (goal_filled ρ p.binders.length second).2, lift_zero_eq_renameMany,
      ← SignatureIndexedABT.Term.substituteMany_renaming]
    exact isTypeOf_substitute _ wanted
  · rw [states, ← asks] at is
    rw [is] at other
    cases other

/-! ### The premises that pass a type -/

/-- The premise with the place `k`. -/
def premiseOf (c : InferenceCode) (k : Nat) : PremiseCode := c.premises[k]?.getD ⟨[], [], .idx 0⟩

theorem supplied_own : supplied 1 [.idx 0] = (.idx : Nat → Tree) := funext fun | 0 => rfl | _ + 1 => rfl

/-- What is applied to parameters stays so where the name of the declaration is given. -/
theorem applied_at {n : Nat} {f : Tree}
    (applied : Applied (constTree (.idx 0)) n (f.substituteMany (supplied 1 [.idx 0]))) (depth : Nat) (h : Tree) :
    Applied (constTree h) n (f.substituteMany (supplied depth [h])) := by
  rw [supplied_own, SignatureIndexedABT.Term.substituteMany_ids] at applied
  have made := applied.substitute (supplied depth [h])
  rwa [constTree, substitute_one, SignatureIndexedABT.Term.substituteMany_idx] at made

/-- The type of a recursor is computed from the first type on. -/
theorem recursorMember_closed {ρ : Nat → Tree} {hyps : List Tree}
    (region : Region hyps (fill id ρ 0 recursorMember.conclusion)) :
    Region ((premiseOf recursorMember 2).under ρ hyps) ((premiseOf recursorMember 2).stated ρ) := by
  have motives := (region.outside rfl).lifted 0
  exact ⟨⟨_, _, _, motives⟩, fun no => absurd no Bool.false_ne_true, fun _ => rfl,
    fun _ => ⟨0, 0, motives.any 0 _, rfl, .none⟩⟩

/-- Below a parameter. -/
theorem recursionParameter_closed {ρ : Nat → Tree} {hyps : List Tree}
    (region : Region hyps (fill id ρ 0 recursionParameter.conclusion)) :
    Region ((premiseOf recursionParameter 0).under ρ hyps) ((premiseOf recursionParameter 0).stated ρ) := by
  obtain ⟨n, i, motives, place, applied⟩ := region.passed rfl
  obtain rfl : 0 = i := placeTree_injective place
  have motives := motives.lifted 1
  refine ⟨⟨_, _, _, motives⟩, fun no => absurd no Bool.false_ne_true, fun _ => ?_,
    fun _ => ⟨n + 1, 0, motives.any _ _, rfl, .app (.idx 1) (applied_at (f := ρ 3) applied 2 (.idx 0))⟩⟩
  exact isTypeOf_substitute (t := ρ 8) _ (here (ρ 8) ▸ region.wanted rfl)

/-- What a type that is passed adds to the list: a motive for it. -/
theorem motive_passed {n i : Nat} {h k f : Tree} (place : k.substituteMany (supplied 0 []) = placeTree i)
    (applied : Applied (constTree (.idx 0)) n (f.substituteMany (supplied 1 [.idx 0])))
    (a b : SortCode) (T d v : Tree) :
    IsMotive n (h.lift 0 1) i (motiveTree a b (memberTree (h.substituteMany (supplied 1 []))
      (k.substituteMany (supplied 1 []))) T
      (f.substituteMany (supplied 2 [memberTree (.idx 0) (k.substituteMany (supplied 2 []))])) d v) := by
  obtain rfl : k = placeTree i := (here k).symm.trans place
  have raised : h.substituteMany (supplied 1 []) = h.lift 0 1 := fill_unknown id (fun _ : Nat => h) 1 0
  have made := applied_at applied 2 (memberTree (.idx 0) ((placeTree i).substituteMany (supplied 2 [])))
  rw [placeTree_substitute] at made ⊢
  rw [placeTree_substitute, raised]
  exact ⟨a, b, T, _, d, v, made, rfl⟩

/-- Below the motive for a new type of the block. -/
theorem recursionType_closed {ρ : Nat → Tree} {hyps : List Tree}
    (region : Region hyps (fill id ρ 0 recursionType.conclusion)) :
    Region ((premiseOf recursionType 1).under ρ hyps) ((premiseOf recursionType 1).stated ρ) := by
  obtain ⟨n, i, motives, place, applied⟩ := region.passed rfl
  have raised : (ρ 0).substituteMany (supplied 1 []) = (ρ 0).lift 0 1 := fill_unknown id ρ 1 0
  have motives : Motives n ((ρ 0).lift 0 1) i (hyps.map (·.lift 0 1)) := by
    have made := motives.lifted 1
    rwa [show partAt [0] (fill id ρ 0 recursionType.conclusion) = (ρ 0).substituteMany (supplied 0 []) from rfl,
      here] at made
  have next : Motives n ((ρ 0).lift 0 1) (i + 1) ((premiseOf recursionType 1).under ρ hyps) := by
    obtain ⟨a, b, T, d, v, is⟩ : ∃ a b T d v, (premiseOf recursionType 1).under ρ hyps =
        fill id ρ 1 ((premiseOf recursionType 1).hypotheses[0]?.getD (.idx 0)) ::
          motiveTree a b (memberTree ((ρ 0).substituteMany (supplied 1 [])) ((ρ 2).substituteMany (supplied 1 []))) T
            ((ρ 4).substituteMany (supplied 2 [memberTree (.idx 0) ((ρ 2).substituteMany (supplied 2 []))])) d v ::
          hyps.map (·.lift 0 1) := ⟨_, _, _, _, _, rfl⟩
    rw [is]
    exact (motives.next (motive_passed (h := ρ 0) (k := ρ 2) (f := ρ 4) place applied a b T d v)).other rfl
  refine ⟨⟨_, _, _, next⟩, fun no => absurd no Bool.false_ne_true, fun _ => ?_,
    fun _ => ⟨n, i + 1, (congrArg (Motives n · (i + 1) _) raised).mpr next, ?_,
      applied_at (f := ρ 4) applied 2 (.idx 0)⟩⟩
  · exact isTypeOf_substitute (t := ρ 10) _ (here (ρ 10) ▸ region.wanted rfl)
  · have placed : ρ 2 = placeTree i := (here (ρ 2)).symm.trans place
    exact congrArg (fun t => SignatureIndexedABT.Term.node nextHead (.cons 0 t .nil))
      ((congrArg _ placed).trans (placeTree_substitute (supplied 1 []) i))

/-- Below the motive for a type that is nested. -/
theorem recursionNested_closed {ρ : Nat → Tree} {hyps : List Tree}
    (region : Region hyps (fill id ρ 0 recursionNested.conclusion)) :
    Region ((premiseOf recursionNested 1).under ρ hyps) ((premiseOf recursionNested 1).stated ρ) := by
  obtain ⟨n, i, motives, place, applied⟩ := region.passed rfl
  have raised : (ρ 0).substituteMany (supplied 1 []) = (ρ 0).lift 0 1 := fill_unknown id ρ 1 0
  have motives : Motives n ((ρ 0).lift 0 1) i (hyps.map (·.lift 0 1)) := by
    have made := motives.lifted 1
    rwa [show partAt [0] (fill id ρ 0 recursionNested.conclusion) = (ρ 0).substituteMany (supplied 0 []) from rfl,
      here] at made
  have next : Motives n ((ρ 0).lift 0 1) (i + 1) ((premiseOf recursionNested 1).under ρ hyps) :=
    motives.next (motive_passed (h := ρ 0) (k := ρ 2) (f := ρ 4) place applied _ _ _ _ _)
  refine ⟨⟨_, _, _, next⟩, fun no => absurd no Bool.false_ne_true, fun _ => ?_,
    fun _ => ⟨n, i + 1, (congrArg (Motives n · (i + 1) _) raised).mpr next, ?_,
      applied_at (f := ρ 4) applied 2 (.idx 0)⟩⟩
  · exact isTypeOf_substitute (t := ρ 12) _ (here (ρ 12) ▸ region.wanted rfl)
  · have placed : ρ 2 = placeTree i := (here (ρ 2)).symm.trans place
    exact congrArg (fun t => SignatureIndexedABT.Term.node nextHead (.cons 0 t .nil))
      ((congrArg _ placed).trans (placeTree_substitute (supplied 1 []) i))

/-- The premises that ask for the type of a recursor, by their places. -/
def passing : List (InferenceCode × Nat) :=
  [(recursorMember, 2), (recursionParameter, 0), (recursionType, 1), (recursionNested, 1)]

theorem premises_simple : (forDeclarations.all fun c => decide (c = methodsRule) ||
    c.premises.zipIdx.all fun x => !(judgmentOf x.1.judgment).any aboutDeclarations ||
      (simplePremise c x.1 || passing.contains (c, x.2))) = true := by kernel_reflexivity

theorem forDeclarations_states {c : InferenceCode} (mem : c ∈ forDeclarations) :
    (judgmentOf c.conclusion).isSome = true := by
  have all : (forDeclarations.all fun c => (judgmentOf c.conclusion).isSome) = true := by kernel_reflexivity
  exact List.all_eq_true.mp all c mem

/-- The equations by which a recursor computes are not asked for. -/
theorem methodsRule_outside {ρ : Nat → Tree} {hyps : List Tree} :
    ¬ Region hyps (fill id ρ 0 methodsRule.conclusion) :=
  fun region => Bool.false_ne_true (region.wanted rfl)

/-- **The premises are asked in such lists as well.** -/
theorem region_closed {c : InferenceCode} (mem : c ∈ forDeclarations) {hyps : List Tree} {ρ : Nat → Tree}
    (region : Region hyps (fill id ρ 0 c.conclusion)) {p : PremiseCode} (inside : p ∈ c.premises)
    (about : (judgmentOf p.judgment).any aboutDeclarations = true) : Region (p.under ρ hyps) (p.stated ρ) := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp premises_simple c mem) with rule | all
  · rw [of_decide_eq_true rule] at region
    exact (methodsRule_outside region).elim
  · obtain ⟨k, found⟩ := List.getElem?_of_mem inside
    have each := List.all_eq_true.mp all (p, k) (List.mem_zipIdx_iff_getElem?.mpr found)
    rw [about, Bool.not_true, Bool.false_or] at each
    rcases Bool.or_eq_true_iff.mp each with simple | special
    · obtain ⟨i, concludes⟩ := Option.isSome_iff_exists.mp (forDeclarations_states mem)
      obtain ⟨k, asks, _⟩ := exists_judgment about
      exact simple_closed simple region concludes asks
    · obtain rfl : premiseOf c k = p := by rw [premiseOf, found]; rfl
      have special := List.contains_iff_mem.mp special
      simp only [passing, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at special
      rcases special with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact recursorMember_closed region
      · exact recursionParameter_closed region
      · exact recursionType_closed region
      · exact recursionNested_closed region

/-! ## What separates the doubtful pairs -/

/-- Whether only the inferences `cs` conclude the judgment `k`. -/
def onlyThese (k : Nat) (cs : List InferenceCode) : Bool :=
  forDeclarations.all fun c => !(judgmentOf c.conclusion).any (Nat.beq k) || cs.contains c

theorem one_of_these {k : Nat} {cs : List InferenceCode} (only : onlyThese k cs = true) {c : InferenceCode}
    (mem : c ∈ forDeclarations) {ρ : Nat → Tree} (states : statedBy (fill id ρ 0 c.conclusion) = some k) : c ∈ cs := by
  obtain ⟨i, concludes⟩ := Option.isSome_iff_exists.mp (forDeclarations_states mem)
  obtain rfl : i = k := Option.some.inj ((statedBy_fill ρ 0 concludes).symm.trans states)
  have each := List.all_eq_true.mp only c mem
  rw [concludes, Option.any_some, Nat.beq_refl] at each
  exact List.contains_iff_mem.mp each

theorem motive_rules : onlyThese motiveNumber [] = true := by kernel_reflexivity
theorem at_rules : onlyThese atNumber [atType, atIndex] = true := by kernel_reflexivity
theorem recursive_rules : onlyThese recursiveNumber [recursiveType, recursiveOver] = true := by kernel_reflexivity
theorem former_rules : onlyThese formerNumber [formerHere, formerAfter] = true := by kernel_reflexivity
theorem inside_rules : onlyThese insideNumber [insideType, insideWhere, insideNested] = true := by kernel_reflexivity

theorem premise_mem {c : InferenceCode} {k : Nat} (there : (c.premises[k]?).isSome = true) :
    premiseOf c k ∈ c.premises := by
  obtain ⟨p, found⟩ := Option.isSome_iff_exists.mp there
  rw [premiseOf, found]
  exact List.mem_of_getElem? found

/-- What is stated about declarations, with the lines `lines`. -/
abbrev StatedHere (lines : Tree → Prop) (hyps : List Tree) (t : Tree) : Prop :=
  Stated aboutDeclarations forDeclarations lines hyps t

/-- That a judgment about declarations is the only answer to what it asks. -/
abbrev OnlyHere (lines : Tree → Prop) (hyps : List Tree) (t : Tree) : Prop :=
  Only aboutDeclarations leanModes forDeclarations lines Region hyps t

/-- A renaming that exchanges the two last variables. -/
def exchange : Nat → Tree
  | 0 => .idx 1
  | 1 => .idx 0
  | i + 2 => .idx (i + 2)

/-- If the name of the declaration occurs below one more variable, then it occurs in the type over this variable. -/
theorem named_over {A f : Tree} (named : Named (f.substituteMany (supplied 2 [.idx 0, .idx 1]))) :
    Named (.node piHead (.cons 0 A (.cons 1 (f.substituteMany (supplied 2 [.idx 1, .idx 0])) .nil))) := by
  intro same
  rw [substitute_node, substitute_fields_cons, substitute_fields_cons] at same
  have body : (f.substituteMany (supplied 2 [.idx 1, .idx 0])).substituteMany (underBinders 1 nameGone) =
      f.substituteMany (supplied 2 [.idx 1, .idx 0]) := congrArg (partAt [1]) same
  have moved := congrArg (SignatureIndexedABT.Term.substituteMany exchange) body
  rw [SignatureIndexedABT.Term.substituteMany_comp, SignatureIndexedABT.Term.substituteMany_comp,
    SignatureIndexedABT.Term.substituteMany_comp] at moved
  refine named ((SignatureIndexedABT.Term.substituteMany_comp _ _ f).trans (Eq.trans (congrArg (fun σ =>
    SignatureIndexedABT.Term.substituteMany σ f) (funext fun i => ?_)) (moved.trans (congrArg (fun σ =>
      SignatureIndexedABT.Term.substituteMany σ f) (funext fun i => ?_)))))
  · match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 =>
      have later (a b : Tree) : supplied 2 [a, b] (i + 2) = .idx (i + 2) := rfl
      rw [later, later, SignatureIndexedABT.Term.substituteMany_idx, SignatureIndexedABT.Term.substituteMany_idx,
        underBinders_above _ (by omega), show nameGone (i + 2 - 1) = .idx (i + 1) from rfl, lift_idx]
      rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => rfl

section Lines
variable {lines : Tree → Prop} (issues : ∀ t, lines t → statedBy t = some issuedNumber)
include issues

/-- A motive that is stated is given. -/
theorem motive_given {n : Nat} {h : Tree} {i : Nat} {hyps : List Tree} (motives : Motives n h i hyps) {t : Tree}
    (stated : StatedHere lines hyps t) (states : statedBy t = some motiveNumber) : ∃ j < i, IsMotive n h j t := by
  cases stated with
  | hypothesis mem =>
      obtain ⟨j, inside, is, _⟩ := motives.states mem states rfl
      exact ⟨j, inside, is⟩
  | line line => exact absurd (Option.some.inj ((issues _ line).symm.trans states)) (by decide)
  | inference c mem ρ _ => exact (List.not_mem_nil (one_of_these motive_rules mem states)).elim

/-- **A type that ends in a type of the block has at least as many arguments as there are parameters.** -/
theorem applied_of_at {hyps : List Tree} {t : Tree} (stated : StatedHere lines hyps t) :
    ∀ {n h i}, Motives n h i hyps → statedBy t = some atNumber →
      ∃ m k, n ≤ m ∧ Applied (constTree (memberTree (.idx 0) k)) m (partAt [0, 0] t) := by
  induction stated with
  | hypothesis mem =>
      intro n h i motives states
      obtain ⟨_, _, _, no⟩ := motives.states mem states rfl
      exact absurd no (by decide)
  | line line =>
      intro _ _ _ _ states
      exact absurd (Option.some.inj ((issues _ line).symm.trans states)) (by decide)
  | @inference hyps c mem ρ premises ih =>
      intro n h i motives states
      have found := one_of_these at_rules mem states
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl
      · obtain ⟨j, _, a, b, T, f, d, v, applied, is⟩ := motive_given issues (motives.lifted 0)
          (premises (premiseOf atType 0) (premise_mem rfl) rfl) rfl
        obtain rfl : (ρ 2).substituteMany (supplied 1 [.idx 0]) = f := congrArg (partAt [2, 0]) is
        exact ⟨n, _, Nat.le_refl n, applied⟩
      · obtain ⟨m, k, enough, applied⟩ := ih (premiseOf atIndex 0) (premise_mem rfl) rfl (motives.lifted 0) rfl
        exact ⟨m + 1, k, Nat.le_succ_of_le enough, .app _ applied⟩

/-- **In the type of a recursive field the name of the declaration occurs.** -/
theorem named_of_recursive {hyps : List Tree} {t : Tree} (stated : StatedHere lines hyps t) :
    ∀ {n h i}, Motives n h i hyps → statedBy t = some recursiveNumber → Named (partAt [0, 0] t) := by
  induction stated with
  | hypothesis mem =>
      intro n h i motives states
      obtain ⟨_, _, _, no⟩ := motives.states mem states rfl
      exact absurd no (by decide)
  | line line =>
      intro _ _ _ _ states
      exact absurd (Option.some.inj ((issues _ line).symm.trans states)) (by decide)
  | @inference hyps c mem ρ premises ih =>
      intro n h i motives states
      have found := one_of_these recursive_rules mem states
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl
      · obtain ⟨m, k, _, applied⟩ := applied_of_at issues
          (premises (premiseOf recursiveType 0) (premise_mem rfl) rfl) (motives.lifted 0) rfl
        exact applied.named
      · exact named_over (f := ρ 1) (ih (premiseOf recursiveOver 0) (premise_mem rfl) rfl (motives.lifted 1) rfl)

/-- **A type of the block is found at its own place or a later one**, and it stands where the block declares it. -/
theorem former_places {hyps : List Tree} {t : Tree} (stated : StatedHere lines hyps t) :
    ∀ {n h i}, Motives n h i hyps → statedBy t = some formerNumber →
      sizeOf (partAt [2] t) ≤ sizeOf (partAt [1] t) ∧ topOf (partAt [4] t) = some (operationNamed "Former") := by
  induction stated with
  | hypothesis mem =>
      intro n h i motives states
      obtain ⟨_, _, _, no⟩ := motives.states mem states rfl
      exact absurd no (by decide)
  | line line =>
      intro _ _ _ _ states
      exact absurd (Option.some.inj ((issues _ line).symm.trans states)) (by decide)
  | @inference hyps c mem ρ premises ih =>
      intro n h i motives states
      have found := one_of_these former_rules mem states
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl
      · exact ⟨Nat.le_refl _, rfl⟩
      · have later := (ih (premiseOf formerAfter 0) (premise_mem rfl) rfl (motives.lifted 0) rfl).1
        have less : sizeOf (partAt [2] (fill id ρ 0 formerAfter.conclusion)) <
            sizeOf (partAt [2] ((premiseOf formerAfter 0).stated ρ)) := by
          change sizeOf ((ρ 2).substituteMany (supplied 0 [])) <
            sizeOf (SignatureIndexedABT.Term.node nextHead (.cons 0 ((ρ 2).substituteMany (supplied 0 [])) .nil))
          simp only [SignatureIndexedABT.Term.node.sizeOf_spec, SignatureIndexedABT.Fields.cons.sizeOf_spec]
          omega
        exact ⟨Nat.le_trans (Nat.le_of_lt less) later, rfl⟩

/-- **What is found inside of a block is no parameter.** -/
theorem inside_declares {n : Nat} {h : Tree} {i : Nat} {hyps : List Tree} (motives : Motives n h i hyps) {t : Tree}
    (stated : StatedHere lines hyps t) (states : statedBy t = some insideNumber) :
    topOf (partAt [3] t) ≠ some (operationNamed "Parameter") := by
  cases stated with
  | hypothesis mem =>
      obtain ⟨_, _, _, no⟩ := motives.states mem states rfl
      exact absurd no (by decide)
  | line line => exact absurd (Option.some.inj ((issues _ line).symm.trans states)) (by decide)
  | inference c mem ρ _ =>
      have found := one_of_these inside_rules mem states
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl | rfl
      · exact fun same => absurd (Option.some.inj (same : some (operationNamed "Former") = _)) (by decide)
      · exact fun same => absurd (Option.some.inj (same : some (operationNamed "Where") = _)) (by decide)
      · exact fun same => absurd (Option.some.inj (same : some (operationNamed "Nested") = _)) (by decide)

omit issues in
/-- The type of a field is no type of the block if the name of the declaration does not occur in it. -/
theorem not_named {f g : Tree}
    (same : g.substituteMany (supplied 1 []) = f.substituteMany (supplied 1 [.idx 0])) :
    ¬ Named (f.substituteMany (supplied 2 [.idx 0])) := by
  rw [supplied_own, SignatureIndexedABT.Term.substituteMany_ids] at same
  rw [← same, SignatureIndexedABT.Term.substituteMany_comp]
  refine fun named => named ((SignatureIndexedABT.Term.substituteMany_comp _ _ g).trans (congrArg (fun σ =>
    SignatureIndexedABT.Term.substituteMany σ g) (funext fun i => ?_)))
  rw [show supplied 1 [] i = (.idx (i + 1) : Tree) from rfl, SignatureIndexedABT.Term.substituteMany_idx,
    show supplied 2 [.idx 0] (i + 1) = (.idx (i + 2) : Tree) from rfl, SignatureIndexedABT.Term.substituteMany_idx]
  rfl

omit issues in
/-- What two inferences ask is the same if one of the answers is the only one. -/
theorem same_of_only {hyps : List Tree} {t t' : Tree} {i : Nat} {m : List Bool} (states : statedBy t = some i)
    (states' : statedBy t' = some i) (mode : m ∈ leanModes i) (stated : StatedHere lines hyps t)
    (stated' : StatedHere lines hyps t') (region : Region hyps t) (region' : Region hyps t')
    (same : questionOf m t = questionOf m t') (only : OnlyHere lines hyps t ∨ OnlyHere lines hyps t') : t = t' :=
  only.elim (fun only => only i m t' states mode stated' region' same)
    fun only => (only i m t states' mode stated region same.symm).symm

/-- The question what a head says. -/
def whatSays (h : Tree) : Tree := .node (.judgment saysNumber []) (.cons 0 h .nil)

/-- The premises of an inference about declarations are stated. -/
def Answered (lines : Tree → Prop) (hyps : List Tree) (c : InferenceCode) (ρ : Nat → Tree) : Prop :=
  ∀ p ∈ c.premises, (judgmentOf p.judgment).any aboutDeclarations = true →
    StatedHere lines (p.under ρ hyps) (p.stated ρ)

/-- Each of them is the only answer. -/
def AnsweredOnce (lines : Tree → Prop) (hyps : List Tree) (c : InferenceCode) (ρ : Nat → Tree) : Prop :=
  ∀ p ∈ c.premises, (judgmentOf p.judgment).any aboutDeclarations = true →
    OnlyHere lines (p.under ρ hyps) (p.stated ρ)

omit issues in
/-- **A name of a block is not a name of a quotient**, since one thing is said of the name they belong to. -/
theorem block_not_quotient {c c' : InferenceCode} {ρ ρ' : Nat → Tree} {hyps : List Tree} (mem : c ∈ forDeclarations)
    (mem' : c' ∈ forDeclarations) (region : Region hyps (fill id ρ 0 c.conclusion))
    (region' : Region hyps (fill id ρ' 0 c'.conclusion)) (first : Answered lines hyps c ρ)
    (second : Answered lines hyps c' ρ') (only : AnsweredOnce lines hyps c ρ ∨ AnsweredOnce lines hyps c' ρ')
    (there : (c.premises[0]?).isSome = true) (there' : (c'.premises[0]?).isSome = true)
    (asks : judgmentOf (premiseOf c 0).judgment = some saysNumber)
    (asks' : judgmentOf (premiseOf c' 0).judgment = some saysNumber)
    (lists : (premiseOf c 0).under ρ hyps = (premiseOf c' 0).under ρ' hyps)
    (same : questionOf [true, false] ((premiseOf c 0).stated ρ) =
      questionOf [true, false] ((premiseOf c' 0).stated ρ')) :
    (premiseOf c 0).stated ρ = (premiseOf c' 0).stated ρ' := by
  have about : (judgmentOf (premiseOf c 0).judgment).any aboutDeclarations = true := by rw [asks]; rfl
  have about' : (judgmentOf (premiseOf c' 0).judgment).any aboutDeclarations = true := by rw [asks']; rfl
  have region := region_closed mem region (premise_mem there) about
  have region' := region_closed mem' region' (premise_mem there') about'
  have second' := second _ (premise_mem there') about'
  have only := only.imp (fun only => only _ (premise_mem there) about) fun only => only _ (premise_mem there') about'
  rw [← lists] at region' second' only
  exact same_of_only (i := saysNumber) (m := [true, false]) (states_of_premise _ ρ asks) (states_of_premise _ ρ' asks')
    List.mem_cons_self (first _ (premise_mem there) about) second' region region' same only

/-- **The inferences of a doubtful pair never answer the same question.** -/
theorem doubtful_apart {c c' : InferenceCode} (pair : (c, c') ∈ doubtful) {ρ ρ' : Nat → Tree} {hyps : List Tree}
    (region : Region hyps (fill id ρ 0 c.conclusion)) (region' : Region hyps (fill id ρ' 0 c'.conclusion)) {i : Nat}
    {m : List Bool} (concludes : judgmentOf c.conclusion = some i) (mode : m ∈ leanModes i)
    (same : questionOf m (fill id ρ 0 c.conclusion) = questionOf m (fill id ρ' 0 c'.conclusion))
    (first : Answered lines hyps c ρ) (second : Answered lines hyps c' ρ')
    (only : AnsweredOnce lines hyps c ρ ∨ AnsweredOnce lines hyps c' ρ') : False := by
  obtain ⟨n, h, k, motives⟩ := region.given
  have here := motives.lifted 0
  have here' := motives.lifted 1
  have inside : (doubtful.all fun x => forDeclarations.contains x.1 && forDeclarations.contains x.2) = true := by
    kernel_reflexivity
  obtain ⟨mem, mem'⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inside _ pair)
  have mem := List.contains_iff_mem.mp mem
  have mem' := List.contains_iff_mem.mp mem'
  simp only [doubtful, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : saysNumber = i := Option.some.inj concludes
    obtain rfl : m = [true, false] := List.mem_singleton.mp mode
    have one := block_not_quotient mem mem' region region' first second only rfl rfl rfl rfl rfl
      (congrArg whatSays (congrArg (partAt [0, 0]) same))
    exact absurd (Option.some.inj (congrArg (topOf ∘ partAt [1]) one : some (operationNamed "Inductive") =
      some (operationNamed "Quotient"))) (by decide)
  · obtain rfl : saysNumber = i := Option.some.inj concludes
    obtain rfl : m = [true, false] := List.mem_singleton.mp mode
    have one := block_not_quotient mem mem' region region' first second only rfl rfl rfl rfl rfl
      (congrArg whatSays (congrArg (partAt [0, 0, 0]) same))
    exact absurd (Option.some.inj (congrArg (topOf ∘ partAt [1]) one : some (operationNamed "Inductive") =
      some (operationNamed "Quotient"))) (by decide)
  · obtain rfl : saysNumber = i := Option.some.inj concludes
    obtain rfl : m = [true, false] := List.mem_singleton.mp mode
    have one := block_not_quotient mem mem' region region' first second only rfl rfl rfl rfl rfl
      (congrArg whatSays (congrArg (partAt [0, 0, 0]) same))
    exact absurd (Option.some.inj (congrArg (topOf ∘ partAt [1]) one : some (operationNamed "Inductive") =
      some (operationNamed "Quotient"))) (by decide)
  · obtain rfl : _ = i := Option.some.inj concludes
    obtain rfl : m = [true, true, true, true, false] := List.mem_singleton.mp mode
    have top := (former_places issues (second (premiseOf memberType 0) (premise_mem rfl) rfl) here rfl).2
    exact absurd (Option.some.inj ((congrArg (topOf ∘ partAt [3]) same : some (operationNamed "Parameter") = _).trans
      top)) (by decide)
  · obtain rfl : _ = i := Option.some.inj concludes
    obtain rfl : m = [true, true, true, true, false] := List.mem_singleton.mp mode
    exact inside_declares issues here (second (premiseOf memberConstructor 0) (premise_mem rfl) rfl) rfl
      (congrArg (topOf ∘ partAt [3]) same : some (operationNamed "Parameter") = _).symm
  · obtain rfl : _ = i := Option.some.inj concludes
    obtain rfl : m = [true, true, true, true, true, false] := List.mem_singleton.mp mode
    have later := (former_places issues (second (premiseOf formerAfter 0) (premise_mem rfl) rfl) here rfl).1
    have start : (ρ 1).substituteMany (supplied 0 []) = (ρ' 1).substituteMany (supplied 0 []) :=
      congrArg (partAt [1]) same
    have place : (ρ 1).substituteMany (supplied 0 []) = (ρ' 2).substituteMany (supplied 0 []) :=
      congrArg (partAt [2]) same
    have later : sizeOf (SignatureIndexedABT.Term.node nextHead
      (.cons 0 ((ρ' 2).substituteMany (supplied 0 [])) .nil)) ≤ sizeOf ((ρ' 1).substituteMany (supplied 0 [])) := later
    rw [← place, ← start] at later
    simp only [SignatureIndexedABT.Term.node.sizeOf_spec, SignatureIndexedABT.Fields.cons.sizeOf_spec] at later
    omega
  · obtain rfl : _ = i := Option.some.inj concludes
    obtain rfl : m = [true, false, false, false] := List.mem_singleton.mp mode
    obtain ⟨j, _, a, b, T, f, d, v, applied, is⟩ := motive_given issues here
      (first (premiseOf atType 0) (premise_mem rfl) rfl) rfl
    obtain rfl : (ρ 2).substituteMany (supplied 1 [.idx 0]) = f := congrArg (partAt [2, 0]) is
    obtain ⟨l, _, enough, other⟩ := applied_of_at issues (second (premiseOf atIndex 0) (premise_mem rfl) rfl) here rfl
    have both : (ρ 2).substituteMany (supplied 1 [.idx 0]) =
        appTree (partAt [0, 0] ((premiseOf atIndex 0).stated ρ')) ((ρ' 1).substituteMany (supplied 1 [])) :=
      congrArg (partAt [0, 0]) same
    rw [both] at applied
    have count := (applied.unique (Applied.app _ other)).1
    omega
  · obtain rfl : _ = i := Option.some.inj concludes
    obtain rfl : m = [true, true, false, false, false, false] := List.mem_singleton.mp mode
    obtain ⟨_, _, _, applied⟩ := applied_of_at issues (first (premiseOf recursiveType 0) (premise_mem rfl) rfl) here rfl
    have top : topOf (partAt [0, 0] ((premiseOf recursiveType 0).stated ρ)) = some piHead :=
      congrArg (topOf ∘ partAt [0, 0]) same
    rcases applied.top with other | other <;> exact absurd (Option.some.inj (top.symm.trans other)) (by decide)
  · obtain rfl : _ = i := Option.some.inj concludes
    obtain rfl : m = [true, true, true, true, true, true, false] := List.mem_singleton.mp mode
    exact not_named (f := ρ' 1) (g := ρ 2) (congrArg (partAt [2, 0, 0]) same)
      (named_of_recursive issues (second (premiseOf minorRecursive 0) (premise_mem rfl) rfl) here' rfl)
  · obtain rfl : _ = i := Option.some.inj concludes
    obtain rfl : m = [true, true, true, true, true, true, false] := List.mem_singleton.mp mode
    obtain ⟨_, _, _, applied⟩ := applied_of_at issues (second (premiseOf minorEnd 0) (premise_mem rfl) rfl) here rfl
    have top : some piHead = topOf (partAt [0, 0] ((premiseOf minorEnd 0).stated ρ')) :=
      congrArg (topOf ∘ partAt [2, 0]) same
    rcases applied.top with other | other <;> exact absurd (Option.some.inj (top.trans other)) (by decide)
  · obtain rfl : _ = i := Option.some.inj concludes
    obtain rfl : m = [true, true, true, true, true, true, false] := List.mem_singleton.mp mode
    obtain ⟨_, _, _, applied⟩ := applied_of_at issues (second (premiseOf minorEnd 0) (premise_mem rfl) rfl) here rfl
    have top : some piHead = topOf (partAt [0, 0] ((premiseOf minorEnd 0).stated ρ')) :=
      congrArg (topOf ∘ partAt [2, 0]) same
    rcases applied.top with other | other <;> exact absurd (Option.some.inj (top.trans other)) (by decide)
/-! ## One answer -/

omit issues in
theorem mem_of_lookup : ∀ {l : List (Nat × List (List Bool))} {i : Nat} {ms : List (List Bool)},
    l.lookup i = some ms → (i, ms) ∈ l
  | [], _, _, found => nomatch found
  | (k, ks) :: l, i, ms, found => by
      rw [List.lookup_cons] at found
      cases is : i == k with
      | true =>
        rw [is] at found
        obtain rfl := eq_of_beq is
        obtain rfl := Option.some.inj found
        exact List.mem_cons_self
      | false =>
        rw [is] at found
        exact List.mem_cons_of_mem _ (mem_of_lookup found)

omit issues in
/-- What holds of the listed judgments holds of all judgments about declarations. -/
theorem declarations_all {p : Nat → Bool} (all : (askedNumbers.all fun x => p x.1) = true) {i : Nat}
    (about : aboutDeclarations i = true) : p i = true := by
  obtain ⟨ms, found⟩ := Option.isSome_iff_exists.mp about
  exact List.all_eq_true.mp all _ (mem_of_lookup found)

omit issues in
theorem about_of_mode {i : Nat} {m : List Bool} (mode : m ∈ leanModes i) : aboutDeclarations i = true := by
  unfold leanModes at mode
  unfold aboutDeclarations
  cases found : askedNumbers.lookup i with
  | none => rw [found] at mode; exact (List.not_mem_nil mode).elim
  | some ms => rfl

omit issues in
/-- The first field is asked wherever only the last one is told. -/
theorem first_of_question (t : Tree) : partAt [0] (questionOf [true, false] t) = partAt [0] t := by
  match t with
  | .idx _ => rfl
  | .node _ .nil => rfl
  | .node _ (.cons _ _ _) => rfl

/-- **Judgments about declarations have one answer**, if there is one line for each issued name. -/
theorem one_answer (once : ∀ t t', lines t → lines t' → partAt [0] t = partAt [0] t' → t = t') :
    OneAnswer aboutDeclarations leanModes forDeclarations lines Region where
  known i m mode := about_of_mode mode
  concludes c mem := forDeclarations_states mem
  moded c mem i m concludes mode hyps ρ region := by
    have each := List.all_eq_true.mp well_moded c mem
    rw [concludes, Option.all_some] at each
    refine (Bool.or_eq_true_iff.mp (List.all_eq_true.mp each m mode)).resolve_right fun rule => ?_
    rw [of_decide_eq_true rule] at region
    exact methodsRule_outside region
  closed c mem hyps ρ region p inside about := region_closed mem region inside about
  apart hyps t region given c mem same := by
    have all : (forDeclarations.all fun c => (judgmentOf c.conclusion).any fun i =>
        aboutDeclarations i && !(Nat.beq i motiveNumber || Nat.beq i issuedNumber)) = true := by kernel_reflexivity
    obtain ⟨i, concludes, is⟩ := exists_judgment (List.all_eq_true.mp all c mem)
    obtain ⟨about, other⟩ := Bool.and_eq_true_iff.mp is
    have states : statedBy t = some i := same.symm.trans concludes
    refine absurd ((Bool.not_eq_true' _).mp other) (Bool.ne_false_iff.mpr (Bool.or_eq_true_iff.mpr ?_))
    rcases given with mem | line
    · obtain ⟨n, h, k, motives⟩ := region.given
      obtain ⟨_, _, _, is⟩ := motives.states mem states about
      exact .inl (by rw [is]; rfl)
    · exact .inr (by rw [Option.some.inj (states.symm.trans (issues t line))]; rfl)
  given hyps t t' region given given' i m states mode same := by
    have about := about_of_mode mode
    have states' : statedBy t' = some i := by
      rw [← statedBy_questionOf m t', ← same, statedBy_questionOf, states]
    obtain ⟨n, h, k, motives⟩ := region.given
    rcases given with mem | line
    · obtain ⟨_, _, _, rfl⟩ := motives.states mem states about
      rcases given' with mem' | line'
      · obtain ⟨motive, are, all⟩ := motives
        obtain ⟨j, inside, rfl⟩ := all t mem (by rw [states]; exact about)
        obtain ⟨j', inside', rfl⟩ := all t' mem' (by rw [states']; exact about)
        obtain ⟨a, b, T, f, d, v, applied, is⟩ := are j inside
        obtain ⟨a', b', T', f', d', v', applied', is'⟩ := are j' inside'
        suffices places : placeTree j = placeTree j' by rw [placeTree_injective places]
        rw [is, is'] at same
        rcases List.mem_cons.mp (mode : m ∈ [[true, false, false, false, false], [false, false, true, false, false]])
          with rfl | mode
        · exact congrArg (partAt [0, 1]) same
        · obtain rfl := List.mem_singleton.mp mode
          obtain rfl : f = f' := congrArg (partAt [0, 0]) same
          exact congrArg (partAt [1]) (applied.unique applied').2
      · exact absurd (Option.some.inj ((issues t' line').symm.trans states')) (by decide)
    · obtain rfl := Option.some.inj ((issues t line).symm.trans states)
      rcases given' with mem' | line'
      · obtain ⟨_, _, _, no⟩ := motives.states mem' states' about
        exact absurd no (by decide)
      · obtain rfl : m = [true, false] := List.mem_singleton.mp mode
        refine once t t' line line' ?_
        rw [← first_of_question t, same, first_of_question]
  different c mem c' mem' distinct i m concludes mode hyps ρ ρ' region region' same first second := by
    obtain ⟨i', concludes'⟩ := Option.isSome_iff_exists.mp (forDeclarations_states mem')
    obtain rfl : i = i' := by
      have both := congrArg statedBy same
      rw [statedBy_questionOf, statedBy_questionOf, statedBy_fill ρ 0 concludes, statedBy_fill ρ' 0 concludes'] at both
      exact Option.some.inj both
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp separated c mem) c' mem') with apart | rest
    · rw [separate, concludes, Option.all_some, concludes', Option.any_some, Nat.beq_refl, Bool.not_true,
        Bool.false_or] at apart
      rw [← fill_questionOf ρ 0 m concludes, ← fill_questionOf ρ' 0 m concludes'] at same
      exact differ_of_clash ρ ρ' 0 (List.all_eq_true.mp apart m mode) same
    · rcases Bool.or_eq_true_iff.mp rest with is | rest
      · exact distinct (of_decide_eq_true is)
      · rcases Bool.or_eq_true_iff.mp rest with pair | pair
        · exact doubtful_apart issues (List.contains_iff_mem.mp pair) region region' concludes mode same
            (fun p inside asked => (first p inside asked).1) second
            (.inl fun p inside asked => (first p inside asked).2)
        · exact doubtful_apart issues (List.contains_iff_mem.mp pair) region' region concludes' mode same.symm second
            (fun p inside asked => (first p inside asked).1) (.inr fun p inside asked => (first p inside asked).2)

end Lines

/-! ## A name says one thing -/

/-- The judgment `says(h, S)`. -/
def saysTree (h S : Tree) : Tree := .node (.judgment saysNumber []) (.cons 0 h (.cons 0 S .nil))

/-- An inference of the logic that concludes about declarations is one of those above. -/
theorem declarations_coded (s : (logic.recorded text).Site)
    (about : aboutDeclarations (inNumbers.place ((logic.recorded text).conclusion s).head.index) = true) :
    ∃ c ∈ forDeclarations, Nonempty (CodeOf inNumbers (logic.recorded text) s c) ∧ c.parameters = 0 := by
  rcases logic_site s with claim | ⟨c, mem, ⟨code⟩⟩
  · have other := declarations_all (p := fun i => !aboutClaims i) (by kernel_reflexivity) about
    rw [claim] at other
    exact absurd other Bool.false_ne_true
  · refine ⟨c, forDeclarations_eq ▸ List.mem_filter.mpr ⟨mem, ?_⟩, ⟨code⟩, InferenceCode.sorted_parameters
      (groundAndMore_tested.sorted c (groundAndMore_eq ▸ List.mem_append_left _ mem))⟩
    rw [← code.conclusion_eq, judgmentOf_code]
    exact about

variable {B : Frame (objects text Empty)} (M : Places B.Names)
  {A : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B → Prop}

/-- **A name says one thing.** The lines tell what is issued, for each name one line. Then from a list without judgments
about declarations one thing can be derived of a head. -/
theorem one_thing (issues : ∀ j, A j → inNumbers.place j.head.index = issuedNumber)
    (once : ∀ j j', A j → A j' → partAt [0] (codeJudgment inNumbers noParameters M j) =
      partAt [0] (codeJudgment inNumbers noParameters M j') →
        codeJudgment inNumbers noParameters M j = codeJudgment inNumbers noParameters M j')
    {Γ : List (Ty K Empty)} {hs : GuardedPremises.Facts (JudgmentsWithProofs.table TextJudgments (nothing K)) B Γ}
    (plain : ∀ h ∈ hs, aboutDeclarations (inNumbers.place h.head.index) = false) {h S R : Tree}
    (first : derivedFrom inNumbers noParameters M ((logic.recorded text).DerivesBy (Lines A)) hs (saysTree h S))
    (second : derivedFrom inNumbers noParameters M ((logic.recorded text).DerivesBy (Lines A)) hs (saysTree h R)) :
    S = R := by
  have none : Motives 0 (.idx 0) 0 (hs.map (codeJudgment inNumbers noParameters M)) :=
    motives_none (fun t mem => by
      obtain ⟨j, there, rfl⟩ := List.mem_map.mp mem
      rw [statedBy_code]
      exact plain j there) _ _
  have region (S : Tree) : Region (hs.map (codeJudgment inNumbers noParameters M)) (saysTree h S) :=
    ⟨⟨_, _, _, none⟩, fun _ => none, fun no => absurd no Bool.false_ne_true, fun no => absurd no Bool.false_ne_true⟩
  have one := (one_answer (lines := fun t => ∃ j, A j ∧ codeJudgment inNumbers noParameters M j = t)
    (fun t ⟨j, line, is⟩ => by rw [← is, statedBy_code, issues j line])
    (fun t t' ⟨j, line, is⟩ ⟨j', line', is'⟩ same => by
      subst is is'
      exact once j j' line line' same)).unique (stated_of_derived declarations_coded first rfl) (region S)
  exact congrArg (partAt [1]) (one saysNumber [true, false] _ rfl List.mem_cons_self
    (stated_of_derived declarations_coded second rfl) (region R) rfl)

/-- **In the worlds of the logic a name says one thing**: whatever is given there, it is not about declarations. -/
theorem says_one_thing (issues : ∀ j, A j → inNumbers.place j.head.index = issuedNumber)
    (once : ∀ j j', A j → A j' → partAt [0] (codeJudgment inNumbers noParameters M j) =
      partAt [0] (codeJudgment inNumbers noParameters M j') →
        codeJudgment inNumbers noParameters M j = codeJudgment inNumbers noParameters M j')
    {w : (leanWorlds M A).World} (list : w.given.isRight = false) {h S R : Tree} (first : w.Holds (saysTree h S))
    (second : w.Holds (saysTree h R)) : S = R := by
  match w, list with
  | ⟨Γ, .inl ⟨hs, given⟩⟩, _ =>
    refine one_thing M issues once (hs := hs) (fun h mem => Bool.eq_false_iff.mpr fun about => ?_)
      (Semantics.Holds.derived first rfl) (Semantics.Holds.derived second rfl)
    obtain ⟨i, said, _, may, _⟩ := given.assumed h mem
    rw [statedBy_code, Option.some.injEq] at said
    have other := declarations_all (p := fun i => !leanKinds.given i) (by kernel_reflexivity) about
    rw [said, may] at other
    exact absurd other Bool.false_ne_true

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
