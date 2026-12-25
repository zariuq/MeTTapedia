module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DefinitionsAtTerms
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Page
import all Init.Data.Repr

/-!
# The judgments of Dedukti's kernel and what they mean

This file writes the judgments of the kernel's page as statements about terms. For each of them there is a theorem that
says what `DeduktiMeanings.module` says of it. It holds in every set of sequents in which the definitions hold.

* `declares_iff`: `declared(c, A)` means `c ∈ A`.
* `fires_iff`, `head_iff`, `inside_iff`, `same_iff`, `meets_iff`: `fires(l, r)` means `l == r`, and so do the other
  judgments that compute and compare.
* `without_iff`, `outside_iff`: `without(^x. t, u)` means that `t == u` for every `x`.
* `ac_iff`, `unit_iff`: a symbol that is associative and commutative has two equations, and a unit has one.
* `flat_iff`, `onto_iff`, `equal_iff`: `flat(c, e, k, w)` means `e == w`, `onto(c, e, k, s, m, w)` means
  `c e s == w`, and `equal(c, k, e, v)` means `e == v`.
* `among_iff`, `taken_iff`, `minus_iff`, `divided_iff`, `some_iff`: a sum has been divided, `e == c x r`.
* `fits_iff`: `fits(c, k, e, j, ^x. q, x)` means `e == c x q[x]`.
* `typeOf_iff`, `sorted_iff`, `checks_iff`: the answers of the kernel are typings.

Operations, judgments and definitions are found in the texts by their names. So a page with more judgments and other
inferences needs no change here.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open CodedDerivations
open FamilyFormation (forall_one forall_two written written_eq writtenAt writtenAt_eq writtenAtVar writtenAtVar_eq
  writtenBelow writtenBelow_eq writtenHyps writtenHyps_eq equation)
open FamilyFormation.WrittenOut hiding J Terms image
open GuardedPremises (Query Facts unit liftCaller)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Places in the texts -/

/-- The operation with this name. -/
scoped macro "operation% " name:str : term =>
  `((⟨evaluated% (operationNames.idxOf $name), by decide +kernel⟩ : Fin kernel.constructors.length))

/-- The judgment with this name. -/
scoped macro "judgment% " name:str : term =>
  `((⟨evaluated% (judgmentNames.idxOf $name), by decide +kernel⟩ : Fin kernel.judgments.length))

/-! ## Sorts, terms and judgments -/

theorem expr_arity : K "Expr" = some 0 := by decide +kernel
theorem univ_arity : K "Universe" = some 0 := by decide +kernel
theorem depth_arity : K "Depth" = some 0 := by decide +kernel
theorem size_arity : K "Size" = some 0 := by decide +kernel

variable {U : Type}

/-- The expressions. -/
def expr : Ty K U := .con "Expr" [] expr_arity
/-- The universes `Type` and `Kind`. -/
def univ : Ty K U := .con "Universe" [] univ_arity
/-- How many variables are bound above a place. -/
def depth : Ty K U := .con "Depth" [] depth_arity
/-- How many parts a sum has. -/
def size : Ty K U := .con "Size" [] size_arity

/-- The operations of the page and of the framework. -/
abbrev Terms : Schemes K Constructor := FamilyFormation.WrittenOut.Terms kernel.constructors
/-- The judgments and claims of the page. -/
abbrev Judged : Schemes K Relation := ParametricSource.relationTable kernel.judgments
/-- The judgments and claims in the context `Γ`. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty K U)) :=
  FamilyFormation.WrittenOut.J kernel.judgments F Γ

section
variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty K U)}

section
variable (τ : Parameter [] → Ty K U)

def typeAt : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (operation% "Type"), τ⟩, rfl⟩) .nil
def kindAt : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (operation% "Kind"), τ⟩, rfl⟩) .nil
def sortAt (s : T F Γ univ) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Sort"), τ⟩, rfl⟩) (.cons s .nil)
def PiAt (A : T F Γ expr) (B : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Pi"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons B .nil))
def LamAt (A : T F Γ expr) (t : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Lam"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons t .nil))
def AppAt (f a : T F Γ expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "App"), τ⟩, rfl⟩) (.cons f (.cons a .nil))
def hereAt : T F Γ depth := .op (.inl ⟨.declared ⟨.inl (operation% "Here"), τ⟩, rfl⟩) .nil
def belowAt (k : T F Γ depth) : T F Γ depth :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Below"), τ⟩, rfl⟩) (.cons k .nil)
def oneAt : T F Γ size := .op (.inl ⟨.declared ⟨.inl (operation% "One"), τ⟩, rfl⟩) .nil
def moreAt (k : T F Γ size) : T F Γ size := .op (.inl ⟨.declared ⟨.inl (operation% "More"), τ⟩, rfl⟩) (.cons k .nil)

/-- A function, as a judgment takes it. -/
def function (t : T F (expr :: Γ) expr) : T F Γ (.arrow expr expr) :=
  .op (.inl ⟨.lambda expr expr, rfl⟩)
    (kernel! (show Args (ParametricSource.ParameterTerms Terms F) [([expr], expr)] Γ from .cons t .nil))

def typedAt (t A : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "typed"), τ⟩, .cons t (.cons A .nil)⟩
def firesAt (l r : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "fires"), τ⟩, .cons l (.cons r .nil)⟩
def headAt (e w : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "head"), τ⟩, .cons e (.cons w .nil)⟩
def insideAt (k : T F Γ depth) (e w : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "inside"), τ⟩, .cons k (.cons e (.cons w .nil))⟩
def sameAt (a b : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "same"), τ⟩, .cons a (.cons b .nil)⟩
def withoutAt (t : T F (expr :: Γ) expr) (u : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "without"), τ⟩, .cons (function t) (.cons u .nil)⟩
def meetsAt (a b : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "meets"), τ⟩, .cons a (.cons b .nil)⟩
def outsideAt (t : T F (expr :: Γ) expr) (u : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "outside"), τ⟩, .cons (function t) (.cons u .nil)⟩
def acAt (c : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "ac"), τ⟩, .cons c .nil⟩
def unitAt (c u : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "unit"), τ⟩, .cons c (.cons u .nil)⟩
def flatAt (c e : T F Γ expr) (k : T F Γ size) (w : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "flat"), τ⟩, .cons c (.cons e (.cons k (.cons w .nil)))⟩
def ontoAt (c e : T F Γ expr) (k : T F Γ size) (s : T F Γ expr) (m : T F Γ size) (w : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "onto"), τ⟩, .cons c (.cons e (.cons k (.cons s (.cons m (.cons w .nil)))))⟩
def amongAt (c : T F Γ expr) (k : T F Γ size) (e x : T F Γ expr) (m : T F Γ size) (r : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "among"), τ⟩, .cons c (.cons k (.cons e (.cons x (.cons m (.cons r .nil)))))⟩
def takenAt (c : T F Γ expr) (k : T F Γ size) (e x : T F Γ expr) (m : T F Γ size) (r : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "taken"), τ⟩, .cons c (.cons k (.cons e (.cons x (.cons m (.cons r .nil)))))⟩
def minusAt (c : T F Γ expr) (k : T F Γ size) (e : T F Γ expr) (j : T F Γ size) (v : T F Γ expr) (m : T F Γ size)
    (r : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "minus"), τ⟩, .cons c (.cons k (.cons e (.cons j (.cons v (.cons m (.cons r .nil))))))⟩
def equalAt (c : T F Γ expr) (k : T F Γ size) (e v : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "equal"), τ⟩, .cons c (.cons k (.cons e (.cons v .nil)))⟩
def dividedAt (c : T F Γ expr) (k : T F Γ size) (e x : T F Γ expr) (m : T F Γ size) (r : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "divided"), τ⟩, .cons c (.cons k (.cons e (.cons x (.cons m (.cons r .nil)))))⟩
def someAt (c : T F Γ expr) (k : T F Γ size) (e x : T F Γ expr) (m : T F Γ size) (r : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "some"), τ⟩, .cons c (.cons k (.cons e (.cons x (.cons m (.cons r .nil)))))⟩
def fitsAt (c : T F Γ expr) (k : T F Γ size) (e : T F Γ expr) (j : T F Γ size) (q : T F (expr :: Γ) expr)
    (x : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "fits"), τ⟩, .cons c (.cons k (.cons e (.cons j (.cons (function q) (.cons x .nil)))))⟩
def declaresAt (c A : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "declared"), τ⟩, .cons c (.cons A .nil)⟩
def typeOfAt (t u A : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "type"), τ⟩, .cons t (.cons u (.cons A .nil))⟩
def sortedAt (A C : T F Γ expr) (s : T F Γ univ) : J F Γ :=
  ⟨⟨.inl (judgment% "sorted"), τ⟩, .cons A (.cons C (.cons s .nil))⟩
def checksAt (t A u : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "checks"), τ⟩, .cons t (.cons A (.cons u .nil))⟩
end

/-- The universe of the types. -/
abbrev type : T F Γ univ := typeAt noSorts
/-- The universe of the kinds. -/
abbrev kind : T F Γ univ := kindAt noSorts
/-- A universe as an expression. -/
abbrev sort (s : T F Γ univ) : T F Γ expr := sortAt noSorts s
/-- `Πx:A. B`. -/
abbrev Pi (A : T F Γ expr) (B : T F (expr :: Γ) expr) : T F Γ expr := PiAt noSorts A B
/-- `λx:A. t`. -/
abbrev Lam (A : T F Γ expr) (t : T F (expr :: Γ) expr) : T F Γ expr := LamAt noSorts A t
/-- `f a`. -/
abbrev App (f a : T F Γ expr) : T F Γ expr := AppAt noSorts f a
/-- No variable is bound. -/
abbrev Here : T F Γ depth := hereAt noSorts
/-- One variable more is bound. -/
abbrev Below (k : T F Γ depth) : T F Γ depth := belowAt noSorts k

/-- One part. -/
abbrev One : T F Γ size := oneAt noSorts
/-- One part more. -/
abbrev More (k : T F Γ size) : T F Γ size := moreAt noSorts k

/-- `t ∈ A`. -/
abbrev typed (t A : T F Γ expr) : J F Γ := typedAt noSorts t A
/-- `fires(l, r)`: a rule of the file replaces `l` by `r`. -/
abbrev fires (l r : T F Γ expr) : J F Γ := firesAt noSorts l r
/-- `head(e, w)`: `e` has been computed to `w`. -/
abbrev head (e w : T F Γ expr) : J F Γ := headAt noSorts e w
/-- `inside(k, e, w)`: `e` has been computed to `w` below the variables that `k` counts. -/
abbrev inside (k : T F Γ depth) (e w : T F Γ expr) : J F Γ := insideAt noSorts k e w
/-- `same(a, b)`: the terms `a` and `b` have been compared. -/
abbrev same (a b : T F Γ expr) : J F Γ := sameAt noSorts a b
/-- `meets(a, b)`: two computed terms have been compared. -/
abbrev meets (a b : T F Γ expr) : J F Γ := meetsAt noSorts a b
/-- `without(^x. t, u)`: `t` has been computed to `u`, in which `x` does not stand. -/
abbrev without (t : T F (expr :: Γ) expr) (u : T F Γ expr) : J F Γ := withoutAt noSorts t u
/-- `outside(^x. t, u)`: the same, for a term `t` that has been computed at its head. -/
abbrev outside (t : T F (expr :: Γ) expr) (u : T F Γ expr) : J F Γ := outsideAt noSorts t u
/-- `ac(c)`: the file declares `c` as associative and commutative. -/
abbrev ac (c : T F Γ expr) : J F Γ := acAt noSorts c
/-- `unit(c, u)`: the file declares `u` as the unit of `c`. -/
abbrev unitOf (c u : T F Γ expr) : J F Γ := unitAt noSorts c u
/-- `flat(c, e, k, w)`: `e` has been computed to the sum `w` of `k` parts. -/
abbrev flat (c e : T F Γ expr) (k : T F Γ size) (w : T F Γ expr) : J F Γ := flatAt noSorts c e k w
/-- `onto(c, e, k, s, m, w)`: `e` has been put before the sum `s` of `k` parts, which gives the sum `w`. -/
abbrev onto (c e : T F Γ expr) (k : T F Γ size) (s : T F Γ expr) (m : T F Γ size) (w : T F Γ expr) : J F Γ :=
  ontoAt noSorts c e k s m w
/-- `among(c, k, e, x, m, r)`: `x` is a part of the sum `e`, and `r` is the sum of the others. -/
abbrev among (c : T F Γ expr) (k : T F Γ size) (e x : T F Γ expr) (m : T F Γ size) (r : T F Γ expr) : J F Γ :=
  amongAt noSorts c k e x m r
/-- `taken(c, k, e, x, m, r)`: the same, and `x` can also be the unit. -/
abbrev taken (c : T F Γ expr) (k : T F Γ size) (e x : T F Γ expr) (m : T F Γ size) (r : T F Γ expr) : J F Γ :=
  takenAt noSorts c k e x m r
/-- `minus(c, k, e, j, v, m, r)`: the `j` parts of `v` have been taken from the sum `e`, and `r` is left. -/
abbrev minus (c : T F Γ expr) (k : T F Γ size) (e : T F Γ expr) (j : T F Γ size) (v : T F Γ expr) (m : T F Γ size)
    (r : T F Γ expr) : J F Γ := minusAt noSorts c k e j v m r
/-- `equal(c, k, e, v)`: two sums of `k` parts have been compared. -/
abbrev equal (c : T F Γ expr) (k : T F Γ size) (e v : T F Γ expr) : J F Γ := equalAt noSorts c k e v
/-- `divided(c, k, e, x, m, r)`: the parts of the sum `e` have been divided between `x` and `r`. -/
abbrev divided (c : T F Γ expr) (k : T F Γ size) (e x : T F Γ expr) (m : T F Γ size) (r : T F Γ expr) : J F Γ :=
  dividedAt noSorts c k e x m r
/-- `some(c, k, e, x, m, r)`: the same, and `x` or `r` can also be the unit. -/
abbrev someOf (c : T F Γ expr) (k : T F Γ size) (e x : T F Γ expr) (m : T F Γ size) (r : T F Γ expr) : J F Γ :=
  someAt noSorts c k e x m r
/-- `fits(c, k, e, j, ^x. q, x)`: the sum `e` consists of `x` and of `q[x]`. -/
abbrev solves (c : T F Γ expr) (k : T F Γ size) (e : T F Γ expr) (j : T F Γ size) (q : T F (expr :: Γ) expr)
    (x : T F Γ expr) : J F Γ := fitsAt noSorts c k e j q x
/-- `declared(c, A)`: a constant or a variable `c` has the type `A`. -/
abbrev declares (c A : T F Γ expr) : J F Γ := declaresAt noSorts c A
/-- `type(t, u, A)`: the type `A` of `t` has been computed, and `u` is `t` with all its parts. -/
abbrev typeOf (t u A : T F Γ expr) : J F Γ := typeOfAt noSorts t u A
/-- `sorted(A, C, s)`: the universe `s` of the type `A` has been computed, and `C` is `A` with all its parts. -/
abbrev sorted (A C : T F Γ expr) (s : T F Γ univ) : J F Γ := sortedAt noSorts A C s
/-- `checks(t, A, u)`: `t` has been checked against the type `A`, and `u` is `t` with all its parts. -/
abbrev checks (t A u : T F Γ expr) : J F Γ := checksAt noSorts t A u
/-- `l == r`. -/
abbrev equals (l r : T F Γ expr) : J F Γ := equation (js := kernel.judgments) l r
end

/-! ## What an inference says at chosen terms -/

section
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty K V)}

/-- No sort arguments, as they stand after a change of sorts. -/
def supplied : Parameter [] → Ty K V := FamilyFormation.WrittenOut.image (P := Parameter []) noSorts [] [] rfl

theorem supplied_eq : supplied (V := V) = noSorts := sorts_none _

/-- An equation, as it stands after a change of sorts. -/
def equationSupplied (l r : T B Ω expr) : J B Ω :=
  equationAt (js := kernel.judgments) (ends (P := Parameter []) noSorts expr) (kernel! l) (kernel! r)

theorem equationSupplied_eq (l r : T B Ω expr) : equationSupplied l r = equals l r := by
  have same := equated (js := kernel.judgments) (F := B) (Γ := Ω) (P := Parameter []) noSorts expr (l := kernel! l)
    (l' := kernel! l) (r := kernel! r) (r' := kernel! r) rfl rfl
  exact kernel! same

/-- A term below some new variables. -/
abbrev raised (bs : List (Ty K V)) {b : Ty K V} (t : T B Ω b) : T B (bs ++ Ω) b := rename (fun _ v => weakenVar bs v) t

/-- Hypotheses below some new variables. -/
abbrev raisedAll (bs : List (Ty K V)) (hs : Facts Judged B Ω) : Facts Judged B (bs ++ Ω) := hs.map (·.weaken bs)

/-- An unknown without arguments, below some binders. -/
def writtenUnder (bs : List (Ty K V)) {b : Ty K V} (t : T B Ω b) : T B (bs ++ Ω) b :=
  Mettapedia.OSLF.Binding.bind (ContextualAssignment.joinSub (dependencies := [])
    (argsToSub (S := ParametricSource.ParameterTerms Terms B) .nil) (liftCaller bs (unit (Δ := Ω) B))) t

theorem writtenUnder_eq (bs : List (Ty K V)) {b : Ty K V} (t : T B Ω b) :
    writtenUnder bs t = raised bs t := bind_var_eq_rename _ _

/-- One premise in the context itself. -/
theorem asks_here {hs : Facts Judged B Ω} {j j' : J B Ω} (same : j = j') :
    ([⟨Ω, writtenHyps hs, j⟩] : List (Query Judged B)) = [⟨Ω, hs, j'⟩] := by rw [writtenHyps_eq hs, same]

/-- Close `j = j'`, where `j` has the sorts and terms as they stand after a substitution. -/
scoped macro "supplies" : tactic => `(tactic| (simp only [supplied_eq, equationSupplied_eq, written_eq,
  writtenAt_eq, writtenAtVar_eq, writtenBelow_eq, writtenUnder_eq] <;> kernel_rfl))

/-- Close `_ = j`: the kernel computes the left side to the term that is given, and its parts are the chosen terms. -/
scoped macro "computes " t:term : tactic => `(tactic| exact Eq.trans (b := $t) (by kernel_rfl) (by supplies))

/-- The same for one premise in the context itself. -/
scoped macro "asks " t:term : tactic => `(tactic| exact Eq.trans (b := [⟨_, writtenHyps _, $t⟩]) (by kernel_rfl)
  (asks_here (by supplies)))
end

/-! ## The definitions -/

/-- The definition with this name. -/
scoped macro "definition% " name:str : term =>
  `((⟨evaluated% (definitionNames.idxOf $name), by decide +kernel⟩ : Fin (withRules kernel meanings).rules.length))

section
set_option smartUnfolding false
/-- Sets of closed judgments and equations of the logic. -/
abbrev Lines {V : Type} (B : Frame (Constructor.signature Terms V)) :=
  ClosedJudgment (table (weakened extends_logic (declared DeduktiLogicSource.signature.judgments)) (claims K)) B → Prop

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty K V)} {A : Lines B}
  {D : Query Judged B → Prop} (hold : logic.DefinitionsHold meanings A D) {hs : Facts Judged B Ω}
include hold

/-- **`declared(c, A)` means `c ∈ A`.** -/
theorem declares_iff {c A : T B Ω expr} : D ⟨Ω, hs, declares c A⟩ ↔ D ⟨Ω, hs, typed c A⟩ :=
  (definition_iff hold meanings_fit (definition% "DefDeclared") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, A, ()))
    (by computes declaresAt supplied (written c) (written A))
    (by asks typedAt supplied (written c) (written A))).trans forall_one

/-- **`type(t, u, A)` means `u ∈ A`.** -/
theorem typeOf_iff {t u A : T B Ω expr} : D ⟨Ω, hs, typeOf t u A⟩ ↔ D ⟨Ω, hs, typed u A⟩ :=
  (definition_iff hold meanings_fit (definition% "DefType") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (t, u, A, ()))
    (by computes typeOfAt supplied (written t) (written u) (written A))
    (by asks typedAt supplied (written u) (written A))).trans forall_one

/-- **`sorted(A, C, s)` means `C ∈ Sort s`.** -/
theorem sorted_iff {A C : T B Ω expr} {s : T B Ω univ} :
    D ⟨Ω, hs, sorted A C s⟩ ↔ D ⟨Ω, hs, typed C (sort s)⟩ :=
  (definition_iff hold meanings_fit (definition% "DefSorted") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (A, C, s, ()))
    (by computes sortedAt supplied (written A) (written C) (written s))
    (by asks typedAt supplied (written C) (sortAt supplied (written s)))).trans forall_one

/-- **`checks(t, A, u)` means `u ∈ A`.** -/
theorem checks_iff {t A u : T B Ω expr} : D ⟨Ω, hs, checks t A u⟩ ↔ D ⟨Ω, hs, typed u A⟩ :=
  (definition_iff hold meanings_fit (definition% "DefChecks") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (t, A, u, ()))
    (by computes checksAt supplied (written t) (written A) (written u))
    (by asks typedAt supplied (written u) (written A))).trans forall_one

/-- **`fires(l, r)` means `l == r`.** -/
theorem fires_iff {l r : T B Ω expr} : D ⟨Ω, hs, fires l r⟩ ↔ D ⟨Ω, hs, equals l r⟩ :=
  (definition_iff hold meanings_fit (definition% "DefFires") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (l, r, ()))
    (by computes firesAt supplied (written l) (written r))
    (by asks equationSupplied (written l) (written r))).trans forall_one

/-- **`head(e, w)` means `e == w`.** -/
theorem head_iff {e w : T B Ω expr} : D ⟨Ω, hs, head e w⟩ ↔ D ⟨Ω, hs, equals e w⟩ :=
  (definition_iff hold meanings_fit (definition% "DefHead") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (e, w, ()))
    (by computes headAt supplied (written e) (written w))
    (by asks equationSupplied (written e) (written w))).trans forall_one

/-- **`inside(k, e, w)` means `e == w`.** -/
theorem inside_iff {k : T B Ω depth} {e w : T B Ω expr} : D ⟨Ω, hs, inside k e w⟩ ↔ D ⟨Ω, hs, equals e w⟩ :=
  (definition_iff hold meanings_fit (definition% "DefInside") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (k, e, w, ()))
    (by computes insideAt supplied (written k) (written e) (written w))
    (by asks equationSupplied (written e) (written w))).trans forall_one

/-- **`same(a, b)` means `a == b`.** -/
theorem same_iff {a b : T B Ω expr} : D ⟨Ω, hs, same a b⟩ ↔ D ⟨Ω, hs, equals a b⟩ :=
  (definition_iff hold meanings_fit (definition% "DefSame") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (a, b, ()))
    (by computes sameAt supplied (written a) (written b))
    (by asks equationSupplied (written a) (written b))).trans forall_one

/-- **`without(^x. t, u)` means `t == u` for every `x`.** -/
theorem without_iff {t : T B (expr :: Ω) expr} {u : T B Ω expr} : D ⟨Ω, hs, without t u⟩ ↔
    D ⟨expr :: Ω, raisedAll [expr] hs, equals t (weaken (S := ParametricSource.ParameterTerms Terms B) u)⟩ :=
  (definition_iff hold meanings_fit (definition% "DefWithout") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (t, u, ()))
    (by computes withoutAt supplied (writtenAtVar t) (written u))
    (by computes [⟨expr :: Ω, raisedAll [expr] hs,
      equationSupplied (writtenAtVar t) (writtenBelow expr u)⟩])).trans forall_one

/-- **`outside(^x. t, u)` means `t == u` for every `x`.** -/
theorem outside_iff {t : T B (expr :: Ω) expr} {u : T B Ω expr} : D ⟨Ω, hs, outside t u⟩ ↔
    D ⟨expr :: Ω, raisedAll [expr] hs, equals t (weaken (S := ParametricSource.ParameterTerms Terms B) u)⟩ :=
  (definition_iff hold meanings_fit (definition% "DefOutside") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (t, u, ()))
    (by computes outsideAt supplied (writtenAtVar t) (written u))
    (by computes [⟨expr :: Ω, raisedAll [expr] hs,
      equationSupplied (writtenAtVar t) (writtenBelow expr u)⟩])).trans forall_one

/-- **`meets(a, b)` means `a == b`.** -/
theorem meets_iff {a b : T B Ω expr} : D ⟨Ω, hs, meets a b⟩ ↔ D ⟨Ω, hs, equals a b⟩ :=
  (definition_iff hold meanings_fit (definition% "DefMeets") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (a, b, ()))
    (by computes meetsAt supplied (written a) (written b))
    (by asks equationSupplied (written a) (written b))).trans forall_one

/-- **`flat(c, e, k, w)` means `e == w`.** -/
theorem flat_iff {c e : T B Ω expr} {k : T B Ω size} {w : T B Ω expr} :
    D ⟨Ω, hs, flat c e k w⟩ ↔ D ⟨Ω, hs, equals e w⟩ :=
  (definition_iff hold meanings_fit (definition% "DefFlat") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, e, k, w, ()))
    (by computes flatAt supplied (written c) (written e) (written k) (written w))
    (by asks equationSupplied (written e) (written w))).trans forall_one

/-- **`onto(c, e, k, s, m, w)` means `c e s == w`.** -/
theorem onto_iff {c e : T B Ω expr} {k : T B Ω size} {s : T B Ω expr} {m : T B Ω size} {w : T B Ω expr} :
    D ⟨Ω, hs, onto c e k s m w⟩ ↔ D ⟨Ω, hs, equals (App (App c e) s) w⟩ :=
  (definition_iff hold meanings_fit (definition% "DefOnto") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, e, k, s, m, w, ()))
    (by computes ontoAt supplied (written c) (written e) (written k) (written s) (written m) (written w))
    (by asks (equationSupplied (AppAt supplied (AppAt supplied (written c) (written e)) (written s))
      (written w)))).trans forall_one

/-- **`equal(c, k, e, v)` means `e == v`.** -/
theorem equal_iff {c : T B Ω expr} {k : T B Ω size} {e v : T B Ω expr} :
    D ⟨Ω, hs, equal c k e v⟩ ↔ D ⟨Ω, hs, equals e v⟩ :=
  (definition_iff hold meanings_fit (definition% "DefEqual") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, k, e, v, ()))
    (by computes equalAt supplied (written c) (written k) (written e) (written v))
    (by asks equationSupplied (written e) (written v))).trans forall_one

/-- **`among(c, k, e, x, m, r)` means `e == c x r`.** -/
theorem among_iff {c : T B Ω expr} {k : T B Ω size} {e x : T B Ω expr} {m : T B Ω size} {r : T B Ω expr} :
    D ⟨Ω, hs, among c k e x m r⟩ ↔ D ⟨Ω, hs, equals e (App (App c x) r)⟩ :=
  (definition_iff hold meanings_fit (definition% "DefAmong") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, k, e, x, m, r, ()))
    (by computes amongAt supplied (written c) (written k) (written e) (written x) (written m) (written r))
    (by asks (equationSupplied (written e)
      (AppAt supplied (AppAt supplied (written c) (written x)) (written r))))).trans forall_one

/-- **`minus(c, k, e, j, v, m, r)` means `e == c v r`.** -/
theorem minus_iff {c : T B Ω expr} {k : T B Ω size} {e : T B Ω expr} {j : T B Ω size} {v : T B Ω expr}
    {m : T B Ω size} {r : T B Ω expr} : D ⟨Ω, hs, minus c k e j v m r⟩ ↔ D ⟨Ω, hs, equals e (App (App c v) r)⟩ :=
  (definition_iff hold meanings_fit (definition% "DefMinus") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, k, e, j, v, m, r, ()))
    (by computes minusAt supplied (written c) (written k) (written e) (written j) (written v) (written m) (written r))
    (by asks (equationSupplied (written e)
      (AppAt supplied (AppAt supplied (written c) (written v)) (written r))))).trans forall_one

/-- **`divided(c, k, e, x, m, r)` means `e == c x r`.** -/
theorem divided_iff {c : T B Ω expr} {k : T B Ω size} {e x : T B Ω expr} {m : T B Ω size} {r : T B Ω expr} :
    D ⟨Ω, hs, divided c k e x m r⟩ ↔ D ⟨Ω, hs, equals e (App (App c x) r)⟩ :=
  (definition_iff hold meanings_fit (definition% "DefDivided") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, k, e, x, m, r, ()))
    (by computes dividedAt supplied (written c) (written k) (written e) (written x) (written m) (written r))
    (by asks (equationSupplied (written e)
      (AppAt supplied (AppAt supplied (written c) (written x)) (written r))))).trans forall_one

/-- **`some(c, k, e, x, m, r)` means `e == c x r`.** -/
theorem some_iff {c : T B Ω expr} {k : T B Ω size} {e x : T B Ω expr} {m : T B Ω size} {r : T B Ω expr} :
    D ⟨Ω, hs, someOf c k e x m r⟩ ↔ D ⟨Ω, hs, equals e (App (App c x) r)⟩ :=
  (definition_iff hold meanings_fit (definition% "DefSome") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, k, e, x, m, r, ()))
    (by computes someAt supplied (written c) (written k) (written e) (written x) (written m) (written r))
    (by asks (equationSupplied (written e)
      (AppAt supplied (AppAt supplied (written c) (written x)) (written r))))).trans forall_one

/-- **`fits(c, k, e, j, ^x. q, x)` means `e == c x q[x]`.** -/
theorem fits_iff {c : T B Ω expr} {k : T B Ω size} {e : T B Ω expr} {j : T B Ω size} {q : T B (expr :: Ω) expr}
    {x : T B Ω expr} : D ⟨Ω, hs, solves c k e j q x⟩ ↔
      D ⟨Ω, hs, equals e (App (App c x) (inst (S := ParametricSource.ParameterTerms Terms B) q x))⟩ :=
  (definition_iff hold meanings_fit (definition% "DefFits") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, k, e, j, q, x, ()))
    (by computes fitsAt supplied (written c) (written k) (written e) (written j) (writtenAtVar q) (written x))
    (by asks (equationSupplied (written e)
      (AppAt supplied (AppAt supplied (written c) (written x)) (writtenAt (written x) q))))).trans forall_one

/-- **`taken(c, k, e, x, m, r)` means `e == c x r`.** -/
theorem taken_iff {c : T B Ω expr} {k : T B Ω size} {e x : T B Ω expr} {m : T B Ω size} {r : T B Ω expr} :
    D ⟨Ω, hs, taken c k e x m r⟩ ↔ D ⟨Ω, hs, equals e (App (App c x) r)⟩ :=
  (definition_iff hold meanings_fit (definition% "DefTaken") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, k, e, x, m, r, ()))
    (by computes takenAt supplied (written c) (written k) (written e) (written x) (written m) (written r))
    (by asks (equationSupplied (written e)
      (AppAt supplied (AppAt supplied (written c) (written x)) (written r))))).trans forall_one

/-- **`ac(c)` means `c a b == c b a` and `c (c a b) d == c a (c b d)` for all `a`, `b` and `d`.** -/
theorem ac_iff {c : T B Ω expr} : D ⟨Ω, hs, ac c⟩ ↔
    D ⟨[expr, expr] ++ Ω, raisedAll [expr, expr] hs,
        equals (App (App (raised [expr, expr] c) (.var (.succ .zero))) (.var .zero))
          (App (App (raised [expr, expr] c) (.var .zero)) (.var (.succ .zero)))⟩ ∧
      D ⟨[expr, expr, expr] ++ Ω, raisedAll [expr, expr, expr] hs,
        equals (App (App (raised [expr, expr, expr] c) (App (App (raised [expr, expr, expr] c)
            (.var (.succ (.succ .zero)))) (.var (.succ .zero)))) (.var .zero))
          (App (App (raised [expr, expr, expr] c) (.var (.succ (.succ .zero))))
            (App (App (raised [expr, expr, expr] c) (.var (.succ .zero))) (.var .zero)))⟩ :=
  (definition_iff hold meanings_fit (definition% "DefAc") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, ()))
    (by computes acAt supplied (written c))
    (by computes [⟨[expr, expr] ++ Ω, raisedAll [expr, expr] hs,
        equationSupplied
          (AppAt supplied (AppAt supplied (writtenUnder [expr, expr] c) (.var (.succ .zero))) (.var .zero))
          (AppAt supplied (AppAt supplied (writtenUnder [expr, expr] c) (.var .zero)) (.var (.succ .zero)))⟩,
      ⟨[expr, expr, expr] ++ Ω, raisedAll [expr, expr, expr] hs,
        equationSupplied
          (AppAt supplied (AppAt supplied (writtenUnder [expr, expr, expr] c)
            (AppAt supplied (AppAt supplied (writtenUnder [expr, expr, expr] c) (.var (.succ (.succ .zero))))
              (.var (.succ .zero)))) (.var .zero))
          (AppAt supplied (AppAt supplied (writtenUnder [expr, expr, expr] c) (.var (.succ (.succ .zero))))
            (AppAt supplied (AppAt supplied (writtenUnder [expr, expr, expr] c) (.var (.succ .zero)))
              (.var .zero)))⟩])).trans forall_two

/-- **`unit(c, u)` means `c a u == a` for every `a`.** -/
theorem unit_iff {c u : T B Ω expr} : D ⟨Ω, hs, unitOf c u⟩ ↔
    D ⟨expr :: Ω, raisedAll [expr] hs, equals (App (App (weaken (S := ParametricSource.ParameterTerms Terms B) c)
      (.var .zero)) (weaken (S := ParametricSource.ParameterTerms Terms B) u)) (.var .zero)⟩ :=
  (definition_iff hold meanings_fit (definition% "DefUnit") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (c, u, ()))
    (by computes unitAt supplied (written c) (written u))
    (by computes [⟨expr :: Ω, raisedAll [expr] hs, equationSupplied (AppAt supplied (AppAt supplied
      (writtenBelow expr c) (.var .zero)) (writtenBelow expr u)) (.var .zero)⟩])).trans forall_one
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
