module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelBoundary
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantTable
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading local terms of the full language

The binder arity belongs to each argument of an operation. In
particular a let stores its value before its type, with the body
alone under a binder. Term variables and universe parameters must
remain distinct even after a substitution.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace LocalSyntax

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open Lean4Lean (VLevel)

def sortOp : HeadCode := evaluated% (operationNamed "lean:sort")
def appOp : HeadCode := evaluated% (operationNamed "lean:app")
def lamOp : HeadCode := evaluated% (operationNamed "lean:lam")
def piOp : HeadCode := evaluated% (operationNamed "lean:pi")
def letOp : HeadCode := evaluated% (operationNamed "lean:let")

def sort (l : Tree) : Tree := .node sortOp (.cons 0 l .nil)
def app (f x : Tree) : Tree := .node appOp (.cons 0 f (.cons 0 x .nil))
def lam (a b : Tree) : Tree := .node lamOp (.cons 0 a (.cons 1 b .nil))
def pi (a b : Tree) : Tree := .node piOp (.cons 0 a (.cons 1 b .nil))
def bind (a v b : Tree) : Tree := .node letOp (.cons 0 v (.cons 0 a (.cons 1 b .nil)))

def universeAt (n : Nat) (l : VLevel) : Tree := write (fun i => .idx (n+i)) l

variable {U n k i : Nat} {s t a b v : Tree} {e f x y A B : Spec.Expr} {l m : VLevel}

theorem agrees (h : l.WF U) (n : Nat) :
    write (LevelAgreement.positions n U) l = universeAt n l := by
  induction l with
  | param i =>
    change LevelAgreement.positions n U i = _
    rw [LevelAgreement.positions,ite_eq_left (show i < U from h)]
    rfl
  | zero => rfl
  | succ l ih =>
    rw [write,ih h]
    rfl
  | max l m ih jh | imax l m ih jh =>
    rw [write,ih h.1,jh h.2]
    rfl

set_option smartUnfolding true in
theorem universe_injective (h : universeAt n l = universeAt n m) : l = m := by
  unfold universeAt at h
  induction l generalizing m with
  | max l k i j | imax l k i j =>
    cases m <;> simp [write] at h
    exact congrArg₂ _ (i h.1) (j h.2)
  | succ l i =>
    cases m <;> simp [write] at h
    exact congrArg _ (i h)
  | zero => cases m <;> simp [write] at h ⊢
  | param _ => cases m <;> simp [write] at h ⊢; exact h

theorem universe_lift (le : k ≤ n) (amount : Nat) (l : VLevel) :
    (universeAt n l).lift k amount = universeAt (n+amount) l := by
  induction l with
  | zero => rfl
  | param i =>
    change Term.lift k amount (.idx (n+i) : Tree) = .idx (n+amount+i)
    rw [Term.lift,ite_eq_right (by omega),Nat.add_right_comm]
  | succ _ ih => exact congrArg (fun x => Term.node (.operation 1 []) (.cons 0 x .nil)) ih
  | max _ _ ih jh =>
    exact congrArg₂ (fun x y => Term.node (.operation 2 []) (.cons 0 x (.cons 0 y .nil))) ih jh
  | imax _ _ ih jh =>
    exact congrArg₂ (fun x y => Term.node (.operation 3 []) (.cons 0 x (.cons 0 y .nil))) ih jh

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics

theorem universe_open (le : k ≤ n) (v : Tree) (l : VLevel) :
    Term.instantiateAt k v (universeAt (n+1) l) = universeAt n l := by
  induction l with
  | zero => rfl
  | param i =>
    change Term.instantiateAt k v (.idx (n+1+i)) = .idx (n+i)
    rw [Term.instantiateAt,ite_eq_right (by omega),ite_eq_right (by omega)]
    congr 1; omega
  | succ _ ih => exact congrArg (fun x => Term.node (.operation 1 []) (.cons 0 x .nil)) ih
  | max _ _ ih jh =>
    exact congrArg₂ (fun x y => Term.node (.operation 2 []) (.cons 0 x (.cons 0 y .nil))) ih jh
  | imax _ _ ih jh =>
    exact congrArg₂ (fun x y => Term.node (.operation 3 []) (.cons 0 x (.cons 0 y .nil))) ih jh


def name (i : Nat) : Tree := .node (.unknown i) .nil

def declaredOp : HeadCode := evaluated% (operationNamed "Declared")
def levelOp : HeadCode := evaluated% (operationNamed "AtLevel")

def declared (i : Nat) : Tree := .node declaredOp (.cons 0 (name i) .nil)
def applyLevel (h l : Tree) : Tree := .node levelOp (.cons 0 h (.cons 0 l .nil))

/-- The level just supplied is the innermost of the parameters
already opened. It therefore comes first in the substitution.
The order on the spine is from the outermost application inwards.
The level list of the corresponding constant runs in the other direction. -/
def head (n i : Nat) : List VLevel → Tree
  | [] => declared i
  | u :: us => applyLevel (head n i us) (universeAt n u)

theorem head_unique {j : Nat} {ls ms : List VLevel} (h : head n i ls = head n j ms) :
    i = j ∧ ls = ms := by
  induction ls generalizing ms with
  | nil =>
    cases ms with
    | nil =>
      change declared i = declared j at h
      simpa only [declared,name,Term.node.injEq,HeadCode.unknown.injEq,
        Fields.cons.injEq,and_true,true_and] using h
    | cons => cases h
  | cons u us ih =>
    cases ms with
    | nil => cases h
    | cons v vs =>
      change applyLevel (head n i us) (universeAt n u) =
        applyLevel (head n j vs) (universeAt n v) at h
      simp only [applyLevel,Term.node.injEq,Fields.cons.injEq,true_and,and_true] at h
      obtain ⟨index,rfl⟩ := ih h.1
      exact ⟨index,congrArg (· :: us) (universe_injective h.2)⟩

theorem head_lift (le : k ≤ n) (amount i : Nat) (ls : List VLevel) :
    (head n i ls).lift k amount = head (n+amount) i ls := by
  induction ls with
  | nil => rfl
  | cons u us ih => exact congrArg₂ applyLevel ih (universe_lift le amount u)

theorem head_open (le : k ≤ n) (v : Tree) (i : Nat) (ls : List VLevel) :
    Term.instantiateAt k v (head (n+1) i ls) = head n i ls := by
  induction ls with
  | nil => rfl
  | cons u us ih => exact congrArg₂ applyLevel ih (universe_open le v u)

variable {D : ConstantTable.Table}
/-- Only indices below the current term depth can be terms.
Universe variables occupy the following positions. -/
inductive Reads (D : ConstantTable.Table) (U : Nat) : Nat → Tree → Spec.Expr → Prop
  | var {n i : _} : i < n → Reads D U n (.idx i) (.bvar i)
  | sort {n : Nat} {l : VLevel} : l.WF U → Reads D U n (LocalSyntax.sort (universeAt n l)) (.sort l)
  | constant {n i : Nat} {e : ConstantTable.Entry} {ls : List VLevel} :
      D i = some e → (∀ l ∈ ls, l.WF U) →
      Reads D U n (constTree (head n i ls)) (.const e.name ls.reverse)
  | app {n a b x y : _} : Reads D U n a x → Reads D U n b y →
      Reads D U n (LocalSyntax.app a b) (.app x y)
  | lam {n a b x y : _} : Reads D U n a x → Reads D U (n+1) b y →
      Reads D U n (LocalSyntax.lam a b) (.lam x y)
  | pi {n a b x y : _} : Reads D U n a x → Reads D U (n+1) b y →
      Reads D U n (LocalSyntax.pi a b) (.forallE x y)
  | bind {n a v b A x y : _} : Reads D U n a A → Reads D U n v x → Reads D U (n+1) b y →
      Reads D U n (LocalSyntax.bind a v b) (.letE A x y)

theorem Reads.unique (left : Reads D U n t e) (right : Reads D U n t f) : e = f := by
  induction left generalizing f with
  | var _ => cases right; rfl
  | @sort n l _ =>
    generalize same : universeAt n l = w at right
    cases right
    exact congrArg Spec.Expr.sort (universe_injective (by assumption))
  | @constant n i e ls found _ =>
    generalize same : head n i ls = w at right
    cases right with
    | constant other _ =>
      obtain ⟨rfl,rfl⟩ := head_unique same
      cases Option.some.inj (found.symm.trans other)
      rfl
  | app _ _ ih jh | lam _ _ ih jh | pi _ _ ih jh =>
    cases right
    exact congrArg₂ _ (ih (by assumption)) (jh (by assumption))
  | bind _ _ _ a b c =>
    cases right
    rw [a (by assumption),b (by assumption),c (by assumption)]


theorem Reads.lift (read : Reads D U n t e) (le : k ≤ n) (amount : Nat) :
    Reads D U (n+amount) (t.lift k amount) (e.liftN amount k) := by
  induction read generalizing k with
  | @var n i hi =>
    rw [Spec.Expr.liftN_bvar,Term.lift]
    split <;> exact .var (by omega)
  | @sort n l good =>
    change Reads D _ _ (LocalSyntax.sort (Term.lift k amount (universeAt n l))) (.sort l)
    rw [universe_lift le]
    exact .sort good
  | @constant n i e ls found scopeOk =>
    change Reads D U _ (constTree ((head n i ls).lift k amount)) _
    rw [head_lift le]
    exact .constant found scopeOk
  | app _ _ ih jh => exact .app (ih le) (jh le)
  | @lam n _ _ _ _ _ _ ih jh =>
    exact .lam (ih le) (Nat.add_right_comm n 1 amount ▸ jh (Nat.succ_le_succ le))
  | @pi n _ _ _ _ _ _ ih jh =>
    exact .pi (ih le) (Nat.add_right_comm n 1 amount ▸ jh (Nat.succ_le_succ le))
  | @bind n _ _ _ _ _ _ _ _ _ ih jh kh =>
    exact .bind (ih le) (jh le) (Nat.add_right_comm n 1 amount ▸ kh (Nat.succ_le_succ le))


theorem Reads.instantiate (read : Reads D U n t e) (arg : Reads D U i v x) (width : n = i + k + 1) :
    Reads D U (i+k) (Term.instantiateAt k v t) (e.inst x k) := by
  induction read generalizing k with
  | @var n j bound =>
    rw [Spec.Expr.inst_bvar,Term.instantiateAt]
    split
    · exact .var (by omega)
    split
    · exact arg.lift (Nat.zero_le _) k
    · exact .var (by omega)
  | @sort n l good =>
    subst n
    change Reads D _ _ (LocalSyntax.sort (Term.instantiateAt k v (universeAt (i+k+1) l))) (.sort l)
    rw [universe_open (Nat.le_add_left k i)]
    exact .sort good
  | @constant n j e ls found good =>
    subst n
    change Reads D U _ (constTree (Term.instantiateAt k v (head (i+k+1) j ls))) _
    rw [head_open (Nat.le_add_left k i)]
    exact .constant found good
  | app _ _ ih jh => exact .app (ih width) (jh width)
  | lam _ _ ih jh => exact .lam (ih width) (jh (k := k+1) (by omega))
  | pi _ _ ih jh => exact .pi (ih width) (jh (k := k+1) (by omega))
  | bind _ _ _ ih jh kh => exact .bind (ih width) (jh width) (kh (k := k+1) (by omega))

theorem Reads.supply (body : Reads D U (n+1) t e) (arg : Reads D U n v x) :
    Reads D U n (t.substituteMany (supplied 0 [v])) (e.inst x) := by
  have one : supplied 0 [v] = singleEnvironment 0 v := by
    funext j
    cases j with
    | zero =>
      change v = Term.lift 0 0 v
      exact (SignatureIndexedABT.Scheme.lift_nothing v).symm
    | succ i => rfl
  rw [one,← instantiateAt_parallel]
  exact body.instantiate (k := 0) arg rfl


/-- In a product the second tree is read one binder deeper. -/
theorem Reads.product (h : Reads D U n (LocalSyntax.pi a b) e) :
    ∃ x y, e = .forallE x y ∧ Reads D U n a x ∧ Reads D U (n+1) b y := by
  cases h with
  | pi left right => exact ⟨_,_,rfl,left,right⟩

theorem Reads.determined (distinct : ConstantTable.Apart D) (one : Reads D U n s e) (two : Reads D U n t e) : s = t := by
  induction one generalizing t with
  | var | sort => cases two; rfl
  | @constant n i e ls hit _ =>
    generalize same : e.name = nm at two
    generalize order : ls.reverse = args at two
    cases two with
    | constant other _ =>
      cases distinct hit other same
      cases List.reverse_inj.mp order
      rfl
  | app _ _ ih jh | pi _ _ ih jh | lam _ _ ih jh =>
    cases two
    exact congrArg₂ _ (ih (by assumption)) (jh (by assumption))
  | bind _ _ _ a b c =>
    cases two
    rw [a (by assumption),b (by assumption),c (by assumption)]

/-- A universe parameter never resolves as a term variable. -/
theorem outside (i : Nat) : ¬ Reads D U n (.idx (n+i)) e := by
  intro h
  cases h with
  | var lt => omega

/-- Under a second binder the freshly supplied variable still
refers to its outer binder. -/
theorem no_capture (D : ConstantTable.Table) :
    let body := lam (sort (universeAt 2 .zero)) (.idx 1)
    let opened := body.substituteMany (supplied 0 [.idx 0])
    Reads D U 1 opened (.lam (.sort .zero) (.bvar 1)) ∧
    ¬ Reads D U 1 opened (.lam (.sort .zero) (.bvar 0)) := by
  have b : Reads D U 2 (lam (sort (universeAt 2 .zero)) (.idx 1)) (.lam (.sort .zero) (.bvar 1)) :=
    .lam (.sort trivial) (.var (by decide))
  have ok := b.supply (.var (n := 1) (i := 0) (by decide))
  exact ⟨ok,fun wrong => nomatch ok.unique wrong⟩

end LocalSyntax
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
