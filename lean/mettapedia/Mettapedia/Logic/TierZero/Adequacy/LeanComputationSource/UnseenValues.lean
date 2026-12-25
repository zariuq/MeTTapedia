module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AlikeJudgments
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Files
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# The values that Lean's logic does not see

A file declares a name `c` by a scheme `S`, and `issued(c, S)` is what the declarations after it know. The scheme has
the type of the constant and a value, for example `Says T (Proved v)` for a theorem `T` with the proof `v`. Lean's logic
looks at a value only if it is a definition. The proof of a theorem, the value of an opaque constant, and that a
constant is an axiom make no difference to anything that is derived later.

* `Unseen`: the values that are no definitions.
* `Alike S S'`: two schemes that differ at most in values of this kind.
* `respects`: every inference of the logic derives from `issued(c, S)` what it derives from `issued(c, S')`.
* `derives_iff`: so the logic derives the same after the declarations of two lists that are alike, except for `issued`
  and `says` themselves, which show the scheme. `admitted_iff` and `checked_iff` say it of the schemes that may be
  declared next and of the articles that are right.
* `checked_of_short`: a file is right if each declaration is admitted after the short forms of those before it, for
  example without the proofs of theorems.

The inferences of the logic are read in numbers. For most of them it is enough that no premise is `issued` or `says`
(`asked_places`). Twenty others ask what a name says, but only for a scheme that is alike to no other one, such as an
inductive type or a definition (`shown_places`). Four remain and are treated one by one: `Start`, `Level`, `SameStart`
and `Constant`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open SuppliedJudgments (moved)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt Policy policy admitted checked publishing image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace UnseenValues

/-! ## Schemes and values as terms -/

/-- The operation of the logic with this name. -/
scoped macro "operation% " name:str : term =>
  `((⟨evaluated% (operationNames.idxOf $name), by decide +kernel⟩ : Fin 90))

/-- The judgment of the logic with this name. -/
scoped macro "judgment% " name:str : term =>
  `((⟨evaluated% (judgmentNames.idxOf $name), by decide +kernel⟩ : Fin 65))

theorem expr_arity : H "Expr" = some 0 := by decide +kernel
theorem level_arity : H "Level" = some 0 := by decide +kernel
theorem head_arity : H "Head" = some 0 := by decide +kernel
theorem value_arity : H "Value" = some 0 := by decide +kernel

variable {U : Type}

/-- The expressions. -/
abbrev expr : Ty H U := .con "Expr" [] expr_arity
/-- The universe levels. -/
abbrev level : Ty H U := .con "Level" [] level_arity
/-- What a constant is known by: a declared name at levels, or a part of an inductive type. -/
abbrev head : Ty H U := .con "Head" [] head_arity
/-- The values of constants. -/
abbrev value : Ty H U := .con "Value" [] value_arity

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

section
variable (τ : Parameter [] → Ty H U)

def sayingAt (A : T F Γ expr) (V : T F Γ value) : T F Γ scheme :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Says"), τ⟩, rfl⟩) (.cons A (.cons V .nil))
def forLevelsAt (S : T F (level :: Γ) scheme) : T F Γ scheme :=
  .op (.inl ⟨.declared ⟨.inl (operation% "ForLevels"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([level], scheme)] Γ from .cons S .nil)
def assumedAt : T F Γ value := .op (.inl ⟨.declared ⟨.inl (operation% "Assumed"), τ⟩, rfl⟩) .nil
def definedAt (v : T F Γ expr) : T F Γ value :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Defined"), τ⟩, rfl⟩) (.cons v .nil)
def provedAt (v : T F Γ expr) : T F Γ value :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Proved"), τ⟩, rfl⟩) (.cons v .nil)
def hiddenAt (v : T F Γ expr) : T F Γ value :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Hidden"), τ⟩, rfl⟩) (.cons v .nil)
def primitiveAt : T F Γ value := .op (.inl ⟨.declared ⟨.inl (operation% "Primitive"), τ⟩, rfl⟩) .nil
def declaredAt (c : T F Γ name) : T F Γ head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Declared"), τ⟩, rfl⟩) (.cons c .nil)
def atLevelAt (h : T F Γ head) (l : T F Γ level) : T F Γ head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "AtLevel"), τ⟩, rfl⟩) (.cons h (.cons l .nil))
def constAt (h : T F Γ head) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Const"), τ⟩, rfl⟩) (.cons h .nil)

def saysAt (h : T F Γ head) (S : T F Γ scheme) : J F Γ :=
  ⟨⟨.inl (judgment% "says"), τ⟩, .cons h (.cons S .nil)⟩
def sameHeadAt (h k : T F Γ head) : J F Γ := ⟨⟨.inl (judgment% "same"), τ⟩, .cons h (.cons k .nil)⟩
def convertAt (a b A : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "eq"), τ⟩, .cons a (.cons b (.cons A .nil))⟩
def sameLevelAt (l m : T F Γ level) : J F Γ := ⟨⟨.inl (judgment% "level"), τ⟩, .cons l (.cons m .nil)⟩
end

/-- `Says A V`: the constant has the type `A` and the value `V`. -/
abbrev saying (A : T F Γ expr) (V : T F Γ value) : T F Γ scheme := sayingAt noSorts A V
/-- `ForLevels ^u. S`: the scheme `S` for every level `u`. -/
abbrev forLevels (S : T F (level :: Γ) scheme) : T F Γ scheme := forLevelsAt noSorts S
/-- `Assumed`: the constant is an axiom. -/
abbrev assumed : T F Γ value := assumedAt noSorts
/-- `Defined v`: the constant is defined by `v`. -/
abbrev defined (v : T F Γ expr) : T F Γ value := definedAt noSorts v
/-- `Proved v`: the constant is a theorem with the proof `v`. -/
abbrev proved (v : T F Γ expr) : T F Γ value := provedAt noSorts v
/-- `Hidden v`: the constant is opaque. -/
abbrev hidden (v : T F Γ expr) : T F Γ value := hiddenAt noSorts v
/-- `Primitive`: the constant belongs to an inductive type or to a quotient. -/
abbrev primitive : T F Γ value := primitiveAt noSorts
/-- `Declared c`. -/
abbrev declared (c : T F Γ name) : T F Γ head := declaredAt noSorts c
/-- `AtLevel h l`. -/
abbrev atLevel (h : T F Γ head) (l : T F Γ level) : T F Γ head := atLevelAt noSorts h l
/-- `Const h`: the constant as an expression. -/
abbrev const (h : T F Γ head) : T F Γ expr := constAt noSorts h

/-- `says(h, S)`: `h` is known by the scheme `S`. -/
abbrev headSays (h : T F Γ head) (S : T F Γ scheme) : J F Γ := saysAt noSorts h S
/-- `same(h, k)`: `h` and `k` are the same up to equal levels. -/
abbrev sameHead (h k : T F Γ head) : J F Γ := sameHeadAt noSorts h k
/-- `a ≡ b : A`. -/
abbrev convert (a b A : T F Γ expr) : J F Γ := convertAt noSorts a b A
/-- `l ≈ m`. -/
abbrev sameLevel (l m : T F Γ level) : J F Γ := sameLevelAt noSorts l m

/-! ## Schemes that are alike -/

/-- **The values that the logic does not see**: all but the definitions. -/
inductive Unseen : {Γ : List (Ty H U)} → T F Γ value → Prop
  | assumed {Γ : List (Ty H U)} : Unseen (assumed : T F Γ value)
  | proved {Γ : List (Ty H U)} (v : T F Γ expr) : Unseen (proved v)
  | hidden {Γ : List (Ty H U)} (v : T F Γ expr) : Unseen (hidden v)
  | primitive {Γ : List (Ty H U)} : Unseen (primitive : T F Γ value)

/-- **Schemes that differ at most in a value that is not seen.** -/
inductive Alike : {Γ : List (Ty H U)} → T F Γ scheme → T F Γ scheme → Prop
  | same {Γ : List (Ty H U)} (S : T F Γ scheme) : Alike S S
  | value {Γ : List (Ty H U)} (A : T F Γ expr) {V V' : T F Γ value} :
      Unseen V → Unseen V' → Alike (saying A V) (saying A V')
  | levels {Γ : List (Ty H U)} {S S' : T F (level :: Γ) scheme} : Alike S S' → Alike (forLevels S) (forLevels S')

/-- Judgments that differ at most in such a scheme, which was issued for a name or which a constant says. -/
inductive Like : J F Γ → J F Γ → Prop
  | same (j : J F Γ) : Like j j
  | issued (c : T F Γ name) {S S' : T F Γ scheme} : Alike S S' → Like (issued c S) (issued c S')
  | said (h : T F Γ head) {S S' : T F Γ scheme} : Alike S S' → Like (headSays h S) (headSays h S')

theorem Alike.symm {S S' : T F Γ scheme} (alike : Alike S S') : Alike S' S := by
  induction alike with
  | same S => exact .same S
  | value A first second => exact .value A second first
  | levels _ step => exact .levels step

theorem Like.symm {i j : J F Γ} : Like i j → Like j i
  | .same j => .same j
  | .issued c alike => .issued c alike.symm
  | .said h alike => .said h alike.symm

theorem Unseen.moved {V : T F Γ value} (unseen : Unseen V) {Δ : List (Ty H U)} (δ : Local F Γ Δ) :
    Unseen (bind (S := ParametricSource.ParameterTerms Terms F) δ V) := by
  cases unseen with
  | assumed => exact .assumed
  | proved v => exact .proved (bind (S := ParametricSource.ParameterTerms Terms F) δ v)
  | hidden v => exact .hidden (bind (S := ParametricSource.ParameterTerms Terms F) δ v)
  | primitive => exact .primitive

theorem Alike.moved {S S' : T F Γ scheme} (alike : Alike S S') : ∀ {Δ : List (Ty H U)} (δ : Local F Γ Δ),
    Alike (bind (S := ParametricSource.ParameterTerms Terms F) δ S)
      (bind (S := ParametricSource.ParameterTerms Terms F) δ S') := by
  induction alike with
  | same S => exact fun _ => .same _
  | value A first second =>
      exact fun δ => .value (bind (S := ParametricSource.ParameterTerms Terms F) δ A) (first.moved δ) (second.moved δ)
  | levels _ step => exact fun δ => .levels (step (liftSub δ [level]))

theorem Like.moved {i j : J F Γ} (like : Like i j) {Δ : List (Ty H U)} (δ : Local F Γ Δ) :
    Like (SuppliedJudgments.moved δ i) (SuppliedJudgments.moved δ j) := by
  cases like with
  | same j => exact .same _
  | issued c alike => exact .issued (bind (S := ParametricSource.ParameterTerms Terms F) δ c) (alike.moved δ)
  | said h alike => exact .said (bind (S := ParametricSource.ParameterTerms Terms F) δ h) (alike.moved δ)

variable (F) in
/-- **Which judgments of the logic are alike.** -/
def likeness : Likeness Judged F where
  Like := Like
  refl := .same
  symm := Like.symm
  moved δ _ _ like := like.moved δ

/-! ## What is like a given judgment -/

theorem logic_distinct : (logicFamilies.map (·.head.name)).Nodup := by decide +kernel

/-- The places of the sort formers of the logic. -/
def logicFormers : FormerPlaces H := .heads logic_distinct

set_option smartUnfolding false in
/-- Numbers for the sorts, operations and judgments of the logic. -/
abbrev numbers : Numbers H (.ofList logicText.constructors) Judged (nothing H) :=
  provedNumbers logicFormers logicText.constructors logicText.judgments

/-- The number of a judgment. -/
abbrev place (j : J F Γ) : Nat := numbers.judgment j.head.index

/-- The number of `issued` among the judgments. -/
def issuedJudgment : Nat := evaluated% (judgmentNames.idxOf "issued")
/-- The number of `says` among the judgments. -/
def saysJudgment : Nat := evaluated% (judgmentNames.idxOf "says")
/-- The number of `Says` among the operations. -/
def saysOperation : Nat := evaluated% (operationNames.idxOf "Says")
/-- The number of `ForLevels` among the operations. -/
def levelsOperation : Nat := evaluated% (operationNames.idxOf "ForLevels")
/-- The number of `Defined` among the operations. -/
def definedOperation : Nat := evaluated% (operationNames.idxOf "Defined")

/-- The operation at the head of a term in numbers. -/
def operationOf : Tree → Option Nat
  | .node (.operation i _) _ => some i
  | _ => none

section
variable (A : T F Γ expr) (V : T F Γ value) (S : T F (level :: Γ) scheme) (v : T F Γ expr)

theorem operation_saying : operationOf (shapeOf numbers (saying A V)) = some saysOperation := by kernel_rfl
theorem operation_levels : operationOf (shapeOf numbers (forLevels S)) = some levelsOperation := by kernel_rfl

/-- The numbers of the other four values. -/
def otherValues : List Nat := evaluated% (["Assumed", "Proved", "Hidden", "Primitive"].map operationNames.idxOf)

theorem operation_assumed : operationOf (shapeOf numbers (assumed : T F Γ value)) = otherValues[0]? := by kernel_rfl
theorem operation_proved : operationOf (shapeOf numbers (proved v)) = otherValues[1]? := by kernel_rfl
theorem operation_hidden : operationOf (shapeOf numbers (hidden v)) = otherValues[2]? := by kernel_rfl
theorem operation_primitive : operationOf (shapeOf numbers (primitive : T F Γ value)) = otherValues[3]? := by
  kernel_rfl
end

theorem saying_injective {A A' : T F Γ expr} {V V' : T F Γ value} (same : saying A V = saying A' V') :
    A = A' ∧ V = V' := by
  have fields := eq_of_heq (Term.op.inj same).2
  cases fields
  exact ⟨rfl, rfl⟩

theorem forLevels_injective {S S' : T F (level :: Γ) scheme} (same : forLevels S = forLevels S') : S = S' := by
  have fields := eq_of_heq (Term.op.inj same).2
  cases fields
  rfl

theorem alike_value {A : T F Γ expr} {V : T F Γ value} {S : T F Γ scheme} (alike : Alike (saying A V) S) :
    ∃ V', S = saying A V' := by
  generalize same : saying A V = R at alike
  cases alike with
  | same => exact ⟨V, same.symm⟩
  | value A' _ _ =>
      obtain ⟨rfl, rfl⟩ := saying_injective same
      exact ⟨_, rfl⟩
  | levels _ =>
      have heads := (operation_saying A V).symm.trans
        ((congrArg (fun t => operationOf (shapeOf numbers t)) same).trans (operation_levels _))
      exact absurd heads (by decide)

theorem alike_levels {S : T F (level :: Γ) scheme} {R : T F Γ scheme} (alike : Alike (forLevels S) R) :
    ∃ S', R = forLevels S' ∧ Alike S S' := by
  generalize same : forLevels S = Q at alike
  cases alike with
  | same => exact ⟨S, same.symm, .same S⟩
  | value _ _ _ =>
      have heads := (operation_levels S).symm.trans
        ((congrArg (fun t => operationOf (shapeOf numbers t)) same).trans (operation_saying _ _))
      exact absurd heads (by decide)
  | levels alike =>
      obtain rfl := forLevels_injective same
      exact ⟨_, rfl, alike⟩

theorem like_issued {c : T F Γ name} {S : T F Γ scheme} {j : J F Γ} (like : Like (issued c S) j) :
    ∃ S', j = issued c S' ∧ Alike S S' := by
  generalize same : issued c S = i at like
  cases like with
  | same => exact ⟨S, same.symm, .same S⟩
  | issued c' alike =>
      have fields := eq_of_heq (HypotheticalJudgments.JudgmentAt.mk.inj same).2
      cases fields
      exact ⟨_, rfl, alike⟩
  | said _ _ => exact absurd (show issuedJudgment = saysJudgment from congrArg place same) (by decide)

theorem like_says {h : T F Γ head} {S : T F Γ scheme} {j : J F Γ} (like : Like (headSays h S) j) :
    ∃ S', j = headSays h S' ∧ Alike S S' := by
  generalize same : headSays h S = i at like
  cases like with
  | same => exact ⟨S, same.symm, .same S⟩
  | issued _ _ => exact absurd (show saysJudgment = issuedJudgment from congrArg place same) (by decide)
  | said h' alike =>
      have fields := eq_of_heq (HypotheticalJudgments.JudgmentAt.mk.inj same).2
      cases fields
      exact ⟨_, rfl, alike⟩

/-- **A judgment that shows no scheme**: it is neither `issued` nor `says`. -/
def ShowsNone (j : J F Γ) : Prop := place j ≠ issuedJudgment ∧ place j ≠ saysJudgment

/-- Such a judgment is like no other one. -/
theorem ShowsNone.exact {j : J F Γ} (none : ShowsNone j) : (likeness F).Exact j := by
  intro i like
  change Like j i at like
  cases like with
  | same => rfl
  | issued _ _ => exact (none.1 rfl).elim
  | said _ _ => exact (none.2 rfl).elim

/-- A judgment with another number shows no scheme. -/
theorem shows_none {j : J F Γ} (n : Nat) (number : place j = n) (other : n ≠ issuedJudgment ∧ n ≠ saysJudgment) :
    ShowsNone j := ⟨number.trans_ne other.1, number.trans_ne other.2⟩

theorem convert_shows (a b A : T F Γ expr) : ShowsNone (convert a b A) :=
  shows_none (judgment% "eq").val (by kernel_rfl) (by decide)
theorem sameLevel_shows (l m : T F Γ level) : ShowsNone (sameLevel l m) :=
  shows_none (judgment% "level").val (by kernel_rfl) (by decide)
theorem sameHead_shows (h k : T F Γ head) : ShowsNone (sameHead h k) :=
  shows_none (judgment% "same").val (by kernel_rfl) (by decide)

/-! ## A test on the inferences in numbers -/

/-- Whether the second field is a definition. -/
def definedSecond : Fields (HeadCode ⊕ Nat) → Bool
  | .cons _ _ (.cons _ (.node (.inl (.operation i _)) _) _) => i == definedOperation
  | _ => false

mutual
/-- **Whether every instance of a scheme in numbers is alike to no other scheme.** An unknown can stand for any scheme,
so it does not pass. -/
def shown : SchemeTree → Bool
  | .node (.inl (.operation i _)) fields =>
      if i == saysOperation then definedSecond fields else if i == levelsOperation then shownFirst fields else true
  | _ => false
termination_by structural t => t

/-- Whether the first field passes. -/
def shownFirst : Fields (HeadCode ⊕ Nat) → Bool
  | .cons _ S _ => shown S
  | .nil => false
termination_by structural fields => fields
end

/-- Whether the second field passes. -/
def shownSecond : Fields (HeadCode ⊕ Nat) → Bool
  | .cons _ _ (.cons _ S _) => shown S
  | _ => false

/-- **Whether every instance of a judgment in numbers is like no other judgment.** -/
def shownJudgment : SchemeTree → Bool
  | .node (.inl (.judgment i _)) fields =>
      if i == issuedJudgment then false else if i == saysJudgment then shownSecond fields else true
  | _ => false

/-- The first field of a tree. -/
def firstOf : Tree → Option Tree
  | .node _ (.cons _ t _) => some t
  | _ => none

/-- The second field of a tree. -/
def secondOf : Tree → Option Tree
  | .node _ (.cons _ _ (.cons _ t _)) => some t
  | _ => none

/-- The judgment at the head of a tree. -/
def judgmentHead : Tree → Option Nat
  | .node (.judgment i _) _ => some i
  | _ => none

theorem Unseen.operation {V : T F Γ value} (unseen : Unseen V) :
    operationOf (shapeOf numbers V) ≠ some definedOperation := by
  cases unseen with
  | assumed => rw [operation_assumed]; decide
  | proved v => rw [operation_proved v]; decide
  | hidden v => rw [operation_hidden v]; decide
  | primitive => rw [operation_primitive]; decide

section
variable (sorts : List SortCode) (values : List Tree) (depth i : Nat) (ss : List SortCode)
  (fields : Fields (HeadCode ⊕ Nat))

theorem operation_instance : operationOf (instanceOf sorts values depth (.node (.inl (.operation i ss)) fields)) =
    some i := by kernel_rfl
theorem judgment_instance : judgmentHead (instanceOf sorts values depth (.node (.inl (.judgment i ss)) fields)) =
    some i := by kernel_rfl
end

theorem shown_right {S S' : T F Γ scheme} (alike : Alike S S') : ∀ {t : SchemeTree}, shown t = true →
    ∀ (sorts : List SortCode) (values : List Tree) (depth : Nat),
      shapeOf numbers S = instanceOf sorts values depth t → S' = S := by
  induction alike with
  | same S => exact fun _ _ _ _ _ => rfl
  | @value _ A V _ first second =>
      intro t passes sorts values depth same
      match t, passes, same with
      | .node (.inl (.operation i ss)) fields, passes, same =>
          have heads := (operation_saying A V).symm.trans
            ((congrArg operationOf same).trans (operation_instance sorts values depth i ss fields))
          obtain rfl := Option.some.inj heads
          have passes : definedSecond fields = true := passes
          match fields, passes, same with
          | .cons _ _ (.cons m (.node (.inl (.operation k ss')) fs) _), passes, same =>
              have there : some (shapeOf numbers V) = some (instanceOf sorts values (depth + m)
                (.node (.inl (.operation k ss')) fs)) := kernel! congrArg secondOf same
              refine (first.operation ?_).elim
              rw [Option.some.inj there, operation_instance]
              exact congrArg some (beq_iff_eq.mp passes)
  | @levels _ S _ alike step =>
      intro t passes sorts values depth same
      match t, passes, same with
      | .node (.inl (.operation i ss)) fields, passes, same =>
          have heads := (operation_levels S).symm.trans
            ((congrArg operationOf same).trans (operation_instance sorts values depth i ss fields))
          obtain rfl := Option.some.inj heads
          have passes : shownFirst fields = true := passes
          match fields, passes, same with
          | .cons n R _, passes, same =>
              have there : some (shapeOf numbers S) = some (instanceOf sorts values (depth + n) R) :=
                kernel! congrArg firstOf same
              exact congrArg forLevels (step passes sorts values (depth + n) (Option.some.inj there))

/-- **The test is right.** -/
theorem exact_of_shown (t : SchemeTree) (passes : shownJudgment t = true) (sorts : List SortCode) (values : List Tree)
    (depth : Nat) {Γ : List (Ty H U)} (j : J F Γ)
    (same : shape numbers (plain j) = instanceOf sorts values depth t) : (likeness F).Exact j := by
  intro j' like
  change Like j j' at like
  match t, passes, same with
  | .node (.inl (.judgment i ss)) fields, passes, same =>
      cases like with
      | same => rfl
      | issued c alike =>
          have heads : some issuedJudgment = some i :=
            kernel! (congrArg judgmentHead same).trans (judgment_instance sorts values depth i ss fields)
          obtain rfl := Option.some.inj heads
          exact absurd (show false = true from passes) (by decide)
      | @said h S _ alike =>
          have heads : some saysJudgment = some i :=
            kernel! (congrArg judgmentHead same).trans (judgment_instance sorts values depth i ss fields)
          obtain rfl := Option.some.inj heads
          have passes : shownSecond fields = true := passes
          match fields, passes, same with
          | .cons _ _ (.cons m R _), passes, same =>
              have there : some (shapeOf numbers S) = some (instanceOf sorts values (depth + m) R) :=
                kernel! congrArg secondOf same
              exact congrArg (headSays h) (shown_right alike passes sorts values (depth + m) (Option.some.inj there))

/-! ## The inferences of the logic -/

/-- The places of the four inferences that are treated one by one. -/
def handled : List Nat := evaluated% (["Start", "Level", "SameStart", "Constant"].map names.idxOf)

/-- The places of the inferences that ask what a name says, but only for a scheme that is alike to no other. -/
def shownPlaces : List Nat := evaluated% (["Unfold", "TypeMember", "ConstructorMember", "RecursorMember", "Computation",
  "InstanceStart", "NestedCopy", "DeclareQuotient", "QuotientMember", "ClassMember", "LiftMember", "InductionMember",
  "LiftOfClass", "Numerals", "Sequence", "SequenceValue", "EqualPropositions", "Choice", "EqualClasses",
  "DeclareRule"].map names.idxOf)

/-- Whether no premise of an inference in numbers is `issued` or `says`. -/
def asksNone (c : InferenceCode) : Bool :=
  c.premises.all fun a => (judgmentOf a.judgment).all fun i => !(i == issuedJudgment || i == saysJudgment)

/-- **All other inferences ask for neither.** -/
theorem asked_places : ((codes.take firstOwn).zipIdx.all fun c =>
    asksNone c.1 || handled.contains c.2 || shownPlaces.contains c.2) = true := by
  kernel_reflexivity

/-- Whether all premises of an inference pass the test. -/
def premisesPass (r : Reading logicText) : Bool :=
  (clauseOf logicFormers r).premises.all fun a => shownJudgment a.judgment

/-- Whether the inference at an entry of `shownPlaces` passes. -/
def shownPasses (n : Nat) : Bool :=
  match shownPlaces[n]? with
  | some i => if inside : i < logicText.rules.length then testedAt logicText premisesPass ⟨i, inside⟩ else false
  | none => false

kernel_checks shown_places : shownPasses below 20

theorem judgments_count : logicText.judgments.length = 65 := by kernel_reflexivity

/-! ## The four inferences -/

/-- The four inferences as they are written. -/
abbrev handledRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules handled

/-- A declared name says the scheme that was issued for it. -/
def startReading : Reading (withRules logicText handledRules) :=
  let E := scope (names := []) [("c", name), ("S", scheme)]
  let c : T (unknowns E) [] name := .op (.inr (.mk (0 : Fin 2))) .nil
  let S : T (unknowns E) [] scheme := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (issued c S)], headSays (declared c) S)

/-- What is said for all levels is said at each level. -/
def levelReading : Reading (withRules logicText handledRules) :=
  let E := scope (names := []) [("h", head), ("S", .arrow level scheme), ("l", level)]
    [("S", 1), ("S", 1), ("h", 0), ("S", 0), ("l", 0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 3))) .nil
  let S {Γ} (x : T (unknowns E) Γ level) : T (unknowns E) Γ scheme := .op (.inr (.mk (1 : Fin 3))) (.cons x .nil)
  let l : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (headSays h (forLevels (S (.var .zero)))), premise [] (sameLevel l l)],
    headSays (atLevel h l) (S l))

/-- A declared name is the same as itself. -/
def sameStartReading : Reading (withRules logicText handledRules) :=
  let E := scope (names := []) [("c", name), ("S", scheme)]
  let c : T (unknowns E) [] name := .op (.inr (.mk (0 : Fin 2))) .nil
  let S : T (unknowns E) [] scheme := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (issued c S)], sameHead (declared c) (declared c))

/-- A constant has the type that is said of it, whatever its value. -/
def constantReading : Reading (withRules logicText handledRules) :=
  let E := scope (names := []) [("h", head), ("k", head), ("T", expr), ("V", value)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 4))) .nil
  let k : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 4))) .nil
  let A : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let V : T (unknowns E) [] value := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (headSays h (saying A V)), premise [] (sameHead h k)], convert (const h) (const k) A)

/-- **They are inferences of the logic.** -/
theorem handled_read : readings (withRules logicText handledRules) =
    .ok [startReading, levelReading, sameStartReading, constantReading] := by
  kernel_reflexivity

theorem handled_inside : ∀ p ∈ handled, p < logicText.rules.length := by
  have passes : handled.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
  exact fun p mem => Nat.blt_eq.mp (List.all_eq_true.mp passes p mem)

theorem handled_part : [startReading, levelReading, sameStartReading, constantReading] =
    (part (found logicText) handled).map (·.within handledRules) :=
  Except.ok.inj (handled_read.symm.trans (readings_part logic_coded.1 handled_inside))

section Uses
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

set_option smartUnfolding false in
/-- A set that keeps the inferences of the logic keeps these four. -/
theorem handled_holds (holds : ∀ r ∈ found logicText, r.Holds B C D) :
    ∀ r ∈ [startReading, levelReading, sameStartReading, constantReading],
      r.Holds (d := withRules logicText handledRules) B C D := by
  rw [handled_part]
  exact List.forall_mem_map.mpr fun r mem => holds r (mem_of_part mem)

/-- The unknowns of a reading, supplied at sorts. -/
abbrev Given (r : Reading (withRules logicText handledRules)) (σ : Parameter r.names → Ty H V)
    (B : Frame (Constructor.signature Terms V)) (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns r.scope)).arity B.arity Ω

variable (C D) in
/-- The set `D` passes from the premises of an inference to its conclusion, at the chosen sorts and terms. -/
abbrev Goes (hs : Facts Judged B Ω) (r : Reading (withRules logicText handledRules)) (σ : Parameter r.names → Ty H V)
    (θ : Given r σ B Ω) : Prop :=
  (∀ p ∈ r.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
    D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ r.body.2)⟩

variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem start_use (θ : Given startReading σ B Ω) :
    let c : T B Ω name := kernel! θ (0 : Fin 2)
    let S : T B Ω scheme := kernel! θ (1 : Fin 2)
    Goes C D hs startReading σ θ ↔ (D ⟨Ω, hs, issued c S⟩ → D ⟨Ω, hs, headSays (declared c) S⟩) := by
  intro c S
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, issuedAt (image σ) (written c) (written S)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := saysAt (image σ) (declaredAt (image σ) (written c)) (written S)) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq])

theorem level_use (θ : Given levelReading σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 3)
    let S : T B (level :: Ω) scheme := kernel! θ (1 : Fin 3)
    let l : T B Ω level := kernel! θ (2 : Fin 3)
    Goes C D hs levelReading σ θ ↔ (D ⟨Ω, hs, headSays h (forLevels S)⟩ ∧ D ⟨Ω, hs, sameLevel l l⟩ →
      D ⟨Ω, hs, headSays (atLevel h l) (inst (S := ParametricSource.ParameterTerms Terms B) S l)⟩) := by
  intro h S l
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, saysAt (image σ) (written h) (forLevelsAt (image σ) (writtenAtVar S))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, writtenAtVar_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameLevelAt (image σ) (written l) (written l)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq])
  · exact .trans (b := saysAt (image σ) (atLevelAt (image σ) (written h) (written l)) (writtenAt (written l) S))
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenAt_eq, written_eq, written_eq])

theorem sameStart_use (θ : Given sameStartReading σ B Ω) :
    let c : T B Ω name := kernel! θ (0 : Fin 2)
    let S : T B Ω scheme := kernel! θ (1 : Fin 2)
    Goes C D hs sameStartReading σ θ ↔
      (D ⟨Ω, hs, issued c S⟩ → D ⟨Ω, hs, sameHead (declared c) (declared c)⟩) := by
  intro c S
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, issuedAt (image σ) (written c) (written S)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := sameHeadAt (image σ) (declaredAt (image σ) (written c)) (declaredAt (image σ) (written c)))
      (by kernel_rfl) (by rw [sorts_none (image σ), written_eq])

theorem constant_use (θ : Given constantReading σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 4)
    let k : T B Ω head := kernel! θ (1 : Fin 4)
    let A : T B Ω expr := kernel! θ (2 : Fin 4)
    let V : T B Ω value := kernel! θ (3 : Fin 4)
    Goes C D hs constantReading σ θ ↔ (D ⟨Ω, hs, headSays h (saying A V)⟩ ∧ D ⟨Ω, hs, sameHead h k⟩ →
      D ⟨Ω, hs, convert (const h) (const k) A⟩) := by
  intro h k A V
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, saysAt (image σ) (written h) (sayingAt (image σ) (written A) (written V))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameHeadAt (image σ) (written h) (written k)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := convertAt (image σ) (constAt (image σ) (written h)) (constAt (image σ) (written k)) (written A))
      (by kernel_rfl) (by rw [sorts_none (image σ), written_eq, written_eq, written_eq])
end Uses

/-! ## Every inference respects what is alike -/

section Respect
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {C : GuardedPremises.Interpretation B}

set_option smartUnfolding false in
theorem start_respects : (likeness B).Respects (k := withRules logicText handledRules) C startReading := by
  intro D holds Ω σ θ hs
  refine (start_use (D := (likeness B).upTo D) hs σ θ).mpr fun given hs' cover => ?_
  obtain ⟨i, like, there⟩ := given hs' cover
  obtain ⟨S', rfl, alike⟩ := like_issued like
  exact ⟨_, .said _ alike, (start_use hs' noSorts (two (kernel! _) (kernel! S'))).mp (holds _ _ _ hs') there⟩

set_option smartUnfolding false in
theorem level_respects : (likeness B).Respects (k := withRules logicText handledRules) C levelReading := by
  intro D holds Ω σ θ hs
  refine (level_use (D := (likeness B).upTo D) hs σ θ).mpr fun ⟨given, same⟩ hs' cover => ?_
  obtain ⟨i, like, there⟩ := given hs' cover
  obtain ⟨R, rfl, alike⟩ := like_says like
  obtain ⟨S', rfl, inside⟩ := alike_levels alike
  obtain ⟨j, like, known⟩ := same hs' cover
  obtain rfl := (sameLevel_shows _ _).exact j like
  exact ⟨_, .said _ (inside.moved _),
    (level_use hs' noSorts (three (kernel! _) (kernel! S') (kernel! _))).mp (holds _ _ _ hs') ⟨there, known⟩⟩

set_option smartUnfolding false in
theorem sameStart_respects : (likeness B).Respects (k := withRules logicText handledRules) C sameStartReading := by
  intro D holds Ω σ θ hs
  refine (sameStart_use (D := (likeness B).upTo D) hs σ θ).mpr fun given hs' cover => ?_
  obtain ⟨i, like, there⟩ := given hs' cover
  obtain ⟨S', rfl, alike⟩ := like_issued like
  exact ⟨_, .same _, (sameStart_use hs' noSorts (two (kernel! _) (kernel! S'))).mp (holds _ _ _ hs') there⟩

set_option smartUnfolding false in
theorem constant_respects : (likeness B).Respects (k := withRules logicText handledRules) C constantReading := by
  intro D holds Ω σ θ hs
  refine (constant_use (D := (likeness B).upTo D) hs σ θ).mpr fun ⟨given, same⟩ hs' cover => ?_
  obtain ⟨i, like, there⟩ := given hs' cover
  obtain ⟨R, rfl, alike⟩ := like_says like
  obtain ⟨V', rfl⟩ := alike_value alike
  obtain ⟨j, like, known⟩ := same hs' cover
  obtain rfl := (sameHead_shows _ _).exact j like
  exact ⟨_, .same _, (constant_use hs' noSorts (four (kernel! _) (kernel! _) (kernel! _) (kernel! V'))).mp
    (holds _ _ _ hs') ⟨there, known⟩⟩

set_option smartUnfolding false in
/-- An inference that asks for neither `issued` nor `says` respects what is alike. -/
theorem respects_of_asksNone {r : Reading logicText} (fit : fitting r = true)
    (none : asksNone (codeLogic formers logic r) = true) : (likeness B).Respects C r := by
  refine Likeness.respects_of_exact fit fun Ω σ θ q mem => ShowsNone.exact ?_
  change numbers.judgment q.judgment.head.index ≠ _ ∧ numbers.judgment q.judgment.head.index ≠ _
  match same : q.judgment.head.index with
  | .inl i =>
      obtain ⟨a, there, number⟩ := logic_premise (F := formers) (E := logic) mem same
      have passes := List.all_eq_true.mp none a there
      rw [number] at passes
      have passes : (!(i.val == issuedJudgment || i.val == saysJudgment)) = true := passes
      rw [Bool.not_eq_true', Bool.or_eq_false_iff] at passes
      exact ⟨ne_of_beq_false passes.1, ne_of_beq_false passes.2⟩
  | .inr c =>
      have large : 65 ≤ numbers.judgment (.inr c) := judgments_count ▸ Nat.le_add_right _ _
      exact ⟨(Nat.lt_of_lt_of_le (by decide) large).ne', (Nat.lt_of_lt_of_le (by decide) large).ne'⟩

set_option smartUnfolding false in
/-- **Every inference of the logic respects what is alike.** -/
theorem respects (r : Reading logicText) (mem : r ∈ found logicText) : (likeness B).Respects C r := by
  have fit := fitting_found fits_logic r mem
  obtain ⟨i, there⟩ := List.getElem?_of_mem mem
  have code : (codes.take firstOwn)[i]? = some (codeLogic formers logic r) := by
    rw [← logic_coded.2, List.getElem?_map, there]
    rfl
  have test := List.all_eq_true.mp asked_places (_, i) (List.mem_zipIdx_iff_getElem?.mpr code)
  rw [Bool.or_eq_true, Bool.or_eq_true] at test
  rcases test with (none | here) | here
  · exact respects_of_asksNone fit none
  · have all : ∀ r ∈ [startReading, levelReading, sameStartReading, constantReading],
        (likeness B).Respects (k := withRules logicText handledRules) C r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨start_respects, level_respects, sameStart_respects, constant_respects⟩
    rw [handled_part] at all
    exact all _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨i, List.contains_iff_mem.mp here, there⟩))
  · obtain ⟨n, at_⟩ := List.getElem?_of_mem (List.contains_iff_mem.mp here)
    have small : n < 20 := (List.getElem?_eq_some_iff.mp at_).1.trans_le (by decide)
    have passes := shown_places n small
    obtain ⟨inside, read⟩ := reading_found logic_coded.1 there
    unfold shownPasses at passes
    rw [at_] at passes
    simp only [inside, dite_true] at passes
    obtain ⟨r', read', passes⟩ := testedAt_iff.mp passes
    obtain rfl := Except.ok.inj (read.symm.trans read')
    exact respects_of_test (F := logicFormers) exact_of_shown fit passes

end Respect

/-! ## What is derived -/

section Derived
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {C : GuardedPremises.Interpretation B}
  {Γ : List (Ty H V)}

omit [DecidableEq V] in
set_option smartUnfolding false in
/-- An equation shows no scheme. -/
theorem equation_shows {s : Ty H V} (l r : T B Γ s) : ShowsNone (equation (js := logicText.judgments) l r) := by
  have number : place (equation (js := logicText.judgments) l r) = logicText.judgments.length + 0 := by kernel_rfl
  rw [judgments_count] at number
  exact ⟨number.trans_ne (by decide), number.trans_ne (by decide)⟩

set_option smartUnfolding false in
/-- **Lean's logic derives the same from judgments that are alike.** Each hypothesis and each line is replaced by one
that is alike, and the judgment `j` shows no scheme. -/
theorem derives_iff_of_alike {A A' : ClosedJudgment Judged B → Prop} (lines : ∀ a, A a → ∃ a', A' a' ∧ Like a a')
    (lines' : ∀ a', A' a' → ∃ a, A a ∧ Like a' a) {hs hs' : Facts Judged B Γ} (cover : ∀ h ∈ hs, ∃ h' ∈ hs', Like h h')
    (cover' : ∀ h' ∈ hs', ∃ h ∈ hs, Like h' h) {j : J B Γ} (none : ShowsNone j) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A) ⟨Γ, hs, j⟩ ↔
      DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A') ⟨Γ, hs', j⟩ :=
  Likeness.answers_iff_of_alike (k := logicText) (L := likeness B)
    (fun l r => (equation_shows l r).exact) logic_coded.1 respects lines lines' cover cover' none.exact
end Derived

/-! ## Proofs of theorems -/

/-- `S` for all values of `n` levels: `ForLevels ^u₁. … ForLevels ^uₙ. S`. -/
def forAll : (n : Nat) → T F (List.replicate n level ++ Γ) scheme → T F Γ scheme
  | 0, S => S
  | n + 1, S => forAll n (forLevels S)

theorem Alike.forAll : ∀ (n : Nat) {S S' : T F (List.replicate n level ++ Γ) scheme}, Alike S S' →
    Alike (UnseenValues.forAll n S) (UnseenValues.forAll n S')
  | 0, _, _, alike => alike
  | n + 1, _, _, alike => Alike.forAll n alike.levels

/-- **The proof of a theorem makes no difference**: two theorems that say the same are alike, whatever their proofs. -/
theorem alike_of_proofs (n : Nat) (A v v' : T F (List.replicate n level ++ Γ) expr) :
    Alike (forAll n (saying A (proved v))) (forAll n (saying A (proved v'))) :=
  .forAll n (.value A (.proved v) (.proved v'))

/-- Neither does the value of an opaque constant. -/
theorem alike_of_hidden (n : Nat) (A v v' : T F (List.replicate n level ++ Γ) expr) :
    Alike (forAll n (saying A (hidden v))) (forAll n (saying A (hidden v'))) :=
  .forAll n (.value A (.hidden v) (.hidden v'))

/-- A theorem can be read as an axiom that says the same. -/
theorem alike_to_axiom (n : Nat) (A v : T F (List.replicate n level ++ Γ) expr) :
    Alike (forAll n (saying A (proved v))) (forAll n (saying A assumed)) :=
  .forAll n (.value A (.proved v) .assumed)

/-! ## Files -/

section Files
open Files (Names Issued Admits admitted_of_admits)

variable {N : Type} [DecidableEq N]

/-- **Two lists of declarations that are alike**: the same names in the same order, and their schemes are alike. -/
abbrev AlikeLists (before short : List (N × Files.Says N)) : Prop :=
  List.Forall₂ (fun e e' => e.1 = e'.1 ∧ Alike e.2 e'.2) before short

omit [DecidableEq N] in
set_option smartUnfolding false in
/-- What is issued on the one side is like something that is issued on the other side. -/
theorem AlikeLists.line {before short : List (N × Files.Says N)} (alike : AlikeLists before short) :
    ∀ a, Issued before a → ∃ a', Issued short a' ∧ Like (F := Names N) (Γ := []) a a' := by
  induction alike with
  | nil => exact fun _ ⟨_, absent, _⟩ => (List.not_mem_nil absent).elim
  | @cons e e' before short first rest step =>
      rintro _ ⟨d, mem, rfl⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, ⟨e', List.mem_cons_self, rfl⟩, first.1 ▸ .issued _ first.2⟩
      · obtain ⟨a', ⟨d', there, same⟩, like⟩ := step _ ⟨d, mem, rfl⟩
        exact ⟨a', ⟨d', List.mem_cons_of_mem _ there, same⟩, like⟩

omit [DecidableEq N] in
theorem AlikeLists.symm {before short : List (N × Files.Says N)} (alike : AlikeLists before short) :
    AlikeLists short before := by
  induction alike with
  | nil => exact .nil
  | cons first _ step => exact .cons ⟨first.1.symm, first.2.symm⟩ step

omit [DecidableEq N] in
theorem AlikeLists.names {before short : List (N × Files.Says N)} (alike : AlikeLists before short) :
    before.map (·.1) = short.map (·.1) := by
  induction alike with
  | nil => rfl
  | cons first _ step => exact congrArg₂ List.cons first.1 step

omit [DecidableEq N] in
set_option smartUnfolding false in
/-- **After two lists of declarations that are alike, Lean's logic derives the same**, apart from judgments that show a
scheme. In particular the same schemes are admitted, and the same articles are right. -/
theorem derives_iff {before short : List (N × Files.Says N)} (alike : AlikeLists before short)
    {C : GuardedPremises.Interpretation (Names N)} {j : J (Names N) ([] : List (Ty H Empty))} (none : ShowsNone j) :
    DerivesWith (reconstructed logicText) (Names N) C (EqualityLaw ⊔ Lines (Issued before)) ⟨[], [], j⟩ ↔
      DerivesWith (reconstructed logicText) (Names N) C (EqualityLaw ⊔ Lines (Issued short)) ⟨[], [], j⟩ :=
  derives_iff_of_alike alike.line alike.symm.line (fun _ none => (List.not_mem_nil none).elim)
    (fun _ none => (List.not_mem_nil none).elim) none

/-- The numbers of `admitted` and `checked` among the judgments. -/
def answered : List Nat := evaluated% (["admitted", "checked"].map judgmentNames.idxOf)

theorem admitted_shows {p : T F Γ policy} {S : T F Γ scheme} : ShowsNone (admitted p S) := by
  have number : some (place (admitted p S)) = answered[0]? := by kernel_rfl
  exact ⟨fun same => absurd (number.symm.trans (congrArg some same)) (by decide),
    fun same => absurd (number.symm.trans (congrArg some same)) (by decide)⟩

theorem checked_shows {p : T F Γ policy} {t : T F Γ Articles.article} : ShowsNone (checked p t) := by
  have number : some (place (checked p t)) = answered[1]? := by kernel_rfl
  exact ⟨fun same => absurd (number.symm.trans (congrArg some same)) (by decide),
    fun same => absurd (number.symm.trans (congrArg some same)) (by decide)⟩

section
variable {before short : List (N × Files.Says N)} (alike : AlikeLists before short)
  {C : GuardedPremises.Interpretation (Names N)} {p : T (Names N) ([] : List (Ty H Empty)) policy}
include alike

omit [DecidableEq N] in
set_option smartUnfolding false in
/-- After lists that are alike, the same schemes are admitted. -/
theorem admitted_iff {S : Files.Says N} :
    DerivesWith (reconstructed logicText) (Names N) C (EqualityLaw ⊔ Lines (Issued before)) ⟨[], [], admitted p S⟩ ↔
      DerivesWith (reconstructed logicText) (Names N) C (EqualityLaw ⊔ Lines (Issued short)) ⟨[], [], admitted p S⟩ :=
  derives_iff alike admitted_shows

omit [DecidableEq N] in
set_option smartUnfolding false in
/-- **After lists that are alike, the same articles are right.** So what comes after a file can be checked with a
published form of the file that leaves out the proofs of its theorems. -/
theorem checked_iff {t : T (Names N) ([] : List (Ty H Empty)) Articles.article} :
    DerivesWith (reconstructed logicText) (Names N) C (EqualityLaw ⊔ Lines (Issued before)) ⟨[], [], checked p t⟩ ↔
      DerivesWith (reconstructed logicText) (Names N) C (EqualityLaw ⊔ Lines (Issued short)) ⟨[], [], checked p t⟩ :=
  derives_iff alike checked_shows
end

variable (C : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))

/-- **The kernel accepts the declarations of a file, and it knows only short forms of those before.** It admits each
declaration as it is written. After that it goes on with any scheme that is alike to it, for example with a theorem
whose proof is left out. The rest is as in `Files.Accepts`. -/
def AcceptsShort (p : Policy) : List (N × Files.Says N) → List (publishing N p).Step → Prop
  | _, [] => True
  | short, .publish c S :: rest => (c ∉ short.map (·.1) ∧ (publishing N p).Over (short.map (·.1)) S) ∧
      Admits C p short S ∧ ∃ S' : Files.Says N, Alike S S' ∧ AcceptsShort p ((c, S') :: short) rest
  | short, .require S :: rest => (publishing N p).Over (short.map (·.1)) S ∧
      Admits C p short S ∧ AcceptsShort p short rest
  | _, .lemma _ :: _ => False

variable {C}

set_option smartUnfolding false in
/-- A session for the file accepts what the kernel accepts in this way. -/
theorem session_accepts_short (M : Places N) (C₀ : GuardedPremises.Interpretation (Names N)) {p : Policy} :
    ∀ {steps : List (publishing N p).Step} {before short : List (N × Files.Says N)}, AlikeLists before short →
      (short.map (·.1)).Nodup → AcceptsShort C p short steps →
        (publishing N p).Accepts (.equality _ _) (before.map (·.1)) (((publishing N p).facts before).map .closed) steps
  | [], _, _, _, _, _ => trivial
  | .publish c S :: _, before, short, alike, distinct, ⟨named, first, S', same, others⟩ =>
      ⟨alike.names ▸ named, cited alike distinct first, session_accepts_short M C₀ (before := (c, S) :: before)
        (short := (c, S') :: short) (.cons ⟨rfl, same⟩ alike) (List.nodup_cons.mpr ⟨named.1, distinct⟩) others⟩
  | .require _ :: _, _, _, alike, distinct, ⟨named, first, others⟩ =>
      ⟨alike.names ▸ named, cited alike distinct first, session_accepts_short M C₀ alike distinct others⟩
  | .lemma _ :: _, _, _, _, _, no => no.elim
where
  cited {before short : List (N × Files.Says N)} (alike : AlikeLists before short) (distinct : (short.map (·.1)).Nodup)
      {S : Files.Says N} (admits : Admits C p short S) :
      (pageOf logicText).Cites (V := Empty) (.equality _ _) (((publishing N p).facts before).map .closed)
        ⟨[], [], (publishing N p).admitted S⟩ := by
    refine ((pageOf logicText).cites_closed _ _ _).mpr (((pageOf logicText).derivesBy_iff C₀ _).mpr
      ((derived_iff fits_logic C₀ _).mpr ?_))
    have same : Issued before = (· ∈ (publishing N p).facts before) := funext fun _ => propext List.mem_map.symm
    exact same ▸ (derives_iff alike admitted_shows).mpr (admitted_of_admits M C₀ distinct admits)

set_option smartUnfolding false in
/-- **A file is right if the kernel accepts each declaration after the short forms of those before.** Lean's logic then
derives `checked(p, t)` for the article `t` of the whole file, with all proofs in it, from nothing. So a reader can
forget the proof of a theorem as soon as it is checked. -/
theorem checked_of_short (M : Places N) (C₀ : GuardedPremises.Interpretation (Names N)) {p : Policy}
    {steps : List (publishing N p).Step} (accepts : AcceptsShort C p [] steps) :
    (∀ c, New c ((publishing N p).articleOf steps)) ∧ DerivesWith (reconstructed logicText) (Names N) C₀ EqualityLaw
      ⟨[], [], checked p.term ((publishing N p).articleOf steps)⟩ := by
  obtain ⟨closed, right⟩ := (publishing N p).run_derivable C₀ (session_accepts_short M C₀ .nil List.nodup_nil accepts)
  exact ⟨closed, cast (congrArg (fun I => DerivesWith (inferences logicText) (Names N) C₀ I _) equality_instances.symm)
    ((derivesWith_split (inferences logicText) C₀ _ (ofClaims_of_fits fits_logic) _).mp right)⟩
end Files

end UnseenValues

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
