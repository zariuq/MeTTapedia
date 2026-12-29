module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedArguments
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A finite list of open Lean questions for every index application

The questions are obtained from the declared index telescopes.
Their contexts contain the original binders and earlier fields.
The order of answers is independent of the order of the arguments.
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

namespace IndexQuestions

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert)
open ContextualAnswer (Selected)
open ContextualAssumptions (Locals)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Spec (Revision InductDecl)
open Spec.FamilyAssignment (Source headers)
open Spec.ProductFormation (region)
open HeaderContexts (Supports atTerm)
open ScopedConstructors (Owners liftOwners)
open ConstructorPositions (Layout depth)
open OrdinaryTerms (Bound)
open PublicFormationSource (slots)

variable {N : Type} {M : Places N} {external : Name → N}
    {Ω : List (Ty H Empty)} {scope : Scope (Names N) Ω} {ns : Owners Ω}
    {hs : Facts Judged (Names N) Ω}
    {D : ConstantTable.Table} {old : DeclarationOrder.Library N}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {d : InductDecl} {t : Revision.Theory} {Γ before : List Spec.Expr}
    {x A a : Spec.Expr} {xs ts : List Spec.Expr} {k i : Nat}

open ScopedArguments (Checks)
open ScopedConstructors (domain)
open Elimination (inside)

abbrev Tasks (N : Type) := List (Query Judged (Names N))

def Answered (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (old : DeclarationOrder.Library N) (tasks : Option (Tasks N)) :=
  ∃ qs, tasks = some qs ∧ ∀ q ∈ qs, Selected F (Issued old) q

def both (left right : Option (Tasks N)) : Option (Tasks N) := do
  return (← left) ++ (← right)

theorem none : ¬ Answered F old Option.none := by
  rintro ⟨_,impossible,_⟩
  cases impossible

theorem empty : Answered F old (some []) := ⟨[],rfl,fun _ h => nomatch h⟩

theorem append {left right : Option (Tasks N)} :
    Answered F old (both left right) ↔ Answered F old left ∧ Answered F old right := by
  cases left <;> cases right <;>
    simp [Answered,both,or_imp,forall_and]

noncomputable section

/-- Each new question retains its own binding context. A missing
argument, a surplus argument or a failed write aborts the batch. -/
def ask (scope : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) :
    List Spec.Expr → List Spec.Expr → Option (Tasks N)
  | [],[] => some []
  | x::xs,A::ts => do
    let a ← scope.write x
    let ty ← scope.write A
    return ⟨Ω,hs,convert a a ty⟩ :: (← ask scope hs xs (Spec.Expr.instTel x 0 ts))
  | [],_::_ | _::_,[] => Option.none

/-- The extra binders of a recursive field are local to its indices. -/
def underBinders (d : InductDecl) (i : Nat) (args : List Spec.Expr) :
    {Ω : List (Ty H Empty)} → Scope (Names N) Ω → Facts Judged (Names N) Ω →
    Nat → List Spec.Expr → Option (Tasks N)
  | _,s,hs,k,[] => ask s hs args (Spec.Expr.liftTel k 0 (d.indicesOf i))
  | _,s,hs,k,x::xs => do
    let a ← s.write x
    underBinders d i args s.push (inside hs a) (k+1) xs

def field (d : InductDecl) (scope : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (k : Nat) (f : Spec.Field) : Option (Tasks N) :=
  match f.kind with
  | .nonrecursive => some []
  | .recursive xs i is => underBinders d i is scope hs k xs

def row (d : InductDecl) (i : Nat) (args : List Spec.Expr) :
    {Ω : List (Ty H Empty)} → Scope (Names N) Ω → Owners Ω → Facts Judged (Names N) Ω →
    Nat → List Spec.Field → Option (Tasks N)
  | _,s,_,hs,k,[] => ask s hs args (Spec.Expr.liftTel k 0 (d.indicesOf i))
  | _,s,ns,hs,k,f::fs => do
    let a ← domain s ns f
    both (field d s hs k f) (row d i args s.push (liftOwners ns) (inside hs a) (k+1) fs)

def gather {α : Type} (f : α → Option (Tasks N)) : List α → Option (Tasks N)
  | [] => some []
  | x::xs => both (f x) (gather f xs)

def family (d : InductDecl) (scope : Scope (Names N) Ω) (ns : Owners Ω)
    (hs : Facts Judged (Names N) Ω) : Option (Tasks N) :=
  gather (fun p => row d p.1 p.2.ret scope ns hs 0 p.2.fields) d.ctors

end

theorem each {α : Type} {f : α → Option (Tasks N)} {as : List α} :
    Answered F old (gather f as) ↔ ∀ a ∈ as, Answered F old (f a) := by
  induction as with
  | nil => exact iff_of_true empty (fun _ m => nomatch m)
  | cons a xs ih => rw [gather,append,ih,List.forall_mem_cons]

theorem asked :
    Answered F old (ask scope hs xs ts) ↔ Checks F old scope hs xs ts := by
  induction xs generalizing ts with
  | nil =>
    cases ts with
    | nil => exact iff_of_true empty .empty
    | cons => exact iff_of_false none (by intro h; cases h)
  | cons x xs ih =>
    cases ts with
    | nil => exact iff_of_false none (by intro h; cases h)
    | cons A ts =>
      rw [ask]
      constructor
      · rintro ⟨qs,encoded,solved⟩
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
        obtain ⟨a,left,b,right,tail,rest,eq⟩ := encoded
        cases eq
        exact .next left right (solved _ List.mem_cons_self)
          (ih.mp ⟨tail,rest,fun _ mem => solved _ (List.mem_cons_of_mem _ mem)⟩)
      · intro checked
        cases checked with
        | next left right proof later =>
          obtain ⟨qs,tail,all⟩ := ih.mpr later
          exact ⟨_::qs,by simp only [left,right,tail,Option.bind_eq_bind,
            Option.bind_some,Option.pure_def],List.forall_mem_cons.mpr ⟨proof,all⟩⟩

theorem mismatch (bad : xs.length ≠ ts.length) : ¬ Answered F old (ask scope hs xs ts) :=
  fun yes => bad (asked.mp yes).length


theorem descend {args : List Spec.Expr} {a : T (Names N) Ω expr}
    (atHead : scope.write x = some a)
    (ok : Answered F old (underBinders d i args scope hs k (x::xs))) :
    Answered F old (underBinders d i args scope.push (inside hs a) (k+1) xs) := by
  rw [underBinders,atHead] at ok
  exact ok

theorem split_row {f : Spec.Field} {fs : List Spec.Field} {args : List Spec.Expr}
    {a : T (Names N) Ω expr} (atHead : domain scope ns f = some a)
    (ok : Answered F old (row d i args scope ns hs k (f::fs))) :
    Answered F old (field d scope hs k f) ∧
      Answered F old (row d i args scope.push (liftOwners ns) (inside hs a) (k+1) fs) := by
  rw [row,atHead] at ok
  exact append.mp ok

theorem one_row {c : Spec.Constructor} (mem : (i,c) ∈ d.ctors)
    (ok : Answered F old (family d scope ns hs)) :
    Answered F old (row d i c.ret scope ns hs 0 c.fields) :=
  each.mp ok (i,c) mem

end IndexQuestions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
