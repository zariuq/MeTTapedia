module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContextualAssumptions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyEncoding
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Applying a dependent telescope in an open family

Each argument has a separate question in the selected program.
A positive answer yields that particular argument at the expected
type in the reference context, including earlier substitutions.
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

namespace ScopedArguments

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

/-- The contexts above the type formers before and after the
simultaneous substitution that supplies their actual names. -/
structure Here (M : Places N) (D : ConstantTable.Table) (external : Name → N) (d : InductDecl)
    (scope : Scope (Names N) Ω) (ns : Owners Ω) (hs : Facts Judged (Names N) Ω)
    (k : Nat) (before Γ : List Spec.Expr) : Prop where
  layout : Layout M external d scope ns k
  localFacts : Locals hs
  binder : Supports M D d.uvars (before ++ (slots d).reverse) hs
  size : before.length = k
  arity : (slots d).reverse.length = depth d 0
  recovered : region d before = Γ

variable {u v : T (Names N) Ω expr}

theorem Here.width (atPlace : Here M D external d scope ns hs k before Γ) :
    (before ++ (slots d).reverse).length = depth d k := by
  rw [List.length_append,atPlace.size,atPlace.arity,depth,depth,Nat.add_zero,Nat.add_comm]

theorem Here.add (atPlace : Here M D external d scope ns hs k before Γ)
    (read : LocalSyntax.Reads D d.uvars (depth d k) (atTerm M u) x)
    (restored : x.substAll (Spec.ProductFormation.values d) 0 k = A) :
    Here M D external d scope.push (liftOwners ns) (Elimination.inside hs u)
      (k+1) (x::before) (A::Γ) where
  layout := atPlace.layout.add
  localFacts := atPlace.localFacts.inside u
  binder := HeaderContexts.bind M (Γ := before ++ (slots d).reverse) atPlace.binder (by rw [atPlace.width]; exact read)
  size := congrArg Nat.succ atPlace.size
  arity := atPlace.arity
  recovered := by
    rw [region,Spec.ProductFormation.under,atPlace.size,restored,List.cons_append]
    exact congrArg (A :: ·) atPlace.recovered

/-- Each type is checked after substituting the preceding argument.
No reference judgment is an input to this request. -/
inductive Checks (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (old : DeclarationOrder.Library N) (scope : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) :
    List Spec.Expr → List Spec.Expr → Prop
  | empty : Checks F old scope hs [] []
  | next {x A : Spec.Expr} {xs ts : List Spec.Expr} {u v : T (Names N) Ω expr} : scope.write x = some u → scope.write A = some v →
      Selected F (Issued old) ⟨Ω,hs,convert u u v⟩ →
      Checks F old scope hs xs (Spec.Expr.instTel x 0 ts) →
      Checks F old scope hs (x::xs) (A::ts)

theorem Checks.length (ok : Checks F old scope hs xs ts) : xs.length = ts.length := by
  induction ok with
  | empty => rfl
  | next _ _ _ _ ih => rw [Spec.Expr.length_instTel] at ih; exact congrArg Nat.succ ih

theorem instantiated (term : Bound M D external d.uvars a)
    (domains : ∀ A ∈ ts, Bound M D external d.uvars A) (i : Nat) :
    ∀ A ∈ Spec.Expr.instTel a i ts, Bound M D external d.uvars A := by
  induction ts generalizing i with
  | nil => exact fun _ h => nomatch h
  | cons A ts ih =>
    have closed := domains A List.mem_cons_self
    intro x h
    rcases List.mem_cons.mp h with rfl | rest
    · exact ⟨closed.1.inst term.1 i,closed.2.inst term.2 i⟩
    · exact ih (fun x mem => domains x (List.mem_cons_of_mem _ mem)) _ _ rest

theorem one (src : Source t d) (available : ConstantTable.Available D t .safe)
    (lib : OrdinaryLibrary.Supplies M D old) (ordered : (old.map Prod.fst).Nodup)
    (atPlace : Here M D external d scope ns hs k before Γ)
    (actual : Bound M D external d.uvars x) (domain : Bound M D external d.uvars A)
    (left : scope.write x = some u) (right : scope.write A = some v)
    (yes : Selected F (Issued old) ⟨Ω,hs,convert u u v⟩) :
    (Revision.familyJ (headers t d) .safe).HasType d.uvars Γ x A := by
  have proof := (ContextualAssumptions.comparison M u u v
    (Files.declaresOnce M ordered) atPlace.localFacts F).mp yes
  obtain ⟨s,T,first,second,checked⟩ :=
    (OrdinaryLibrary.comparison M lib proof atPlace.binder).diagonal
  rw [List.length_map,atPlace.width] at first second
  have typed := src.substitute (before := before) (checked t _ available)
  rw [atPlace.size,atPlace.recovered,atPlace.layout.restore actual left first,
    atPlace.layout.restore domain right second] at typed
  exact typed

theorem sound (src : Source t d) (available : ConstantTable.Available D t .safe)
    (lib : OrdinaryLibrary.Supplies M D old) (ordered : (old.map Prod.fst).Nodup)
    (atPlace : Here M D external d scope ns hs k before Γ)
    (actual : ∀ x ∈ xs, Bound M D external d.uvars x)
    (domains : ∀ A ∈ ts, Bound M D external d.uvars A)
    (run : Checks F old scope hs xs ts) :
    (Revision.familyJ (headers t d) .safe).ArgsWF d.uvars Γ xs ts := by
  induction run with
  | empty => trivial
  | next left right answer _ ih =>
    have arg := actual _ List.mem_cons_self
    refine ⟨one src available lib ordered atPlace arg (domains _ List.mem_cons_self) left right answer,?_⟩
    exact ih (fun _ m => actual _ (List.mem_cons_of_mem _ m))
      (instantiated (d := d) arg (fun _ m => domains _ (List.mem_cons_of_mem _ m)) 0)


theorem domains {u : VLevel}
    (good : Bound M D external d.uvars (Spec.Expr.forallTel ts (.sort u))) :
    ∀ A ∈ ts, Bound M D external d.uvars A := by
  induction ts with
  | nil => exact fun _ h => nomatch h
  | cons A ts ih =>
    rw [List.forall_mem_cons]
    exact ⟨⟨good.1.1,good.2.1⟩,ih ⟨good.1.2,good.2.2⟩⟩

theorem lifted (good : ∀ A ∈ ts, Bound M D external d.uvars A) (k i : Nat) :
    ∀ A ∈ Spec.Expr.liftTel k i ts, Bound M D external d.uvars A := by
  induction ts generalizing i with
  | nil => exact fun _ h => nomatch h
  | cons A ts ih =>
    rw [Spec.Expr.liftTel,List.forall_mem_cons]
    exact ⟨OrdinaryTerms.under_lift M (good _ List.mem_cons_self) _ _,
      ih (fun B m => good B (List.mem_cons_of_mem _ m)) _⟩

def Stated (M : Places N) (D : ConstantTable.Table) (external : Name → N) (d : InductDecl) :=
  ∀ i k, ∀ A ∈ Spec.Expr.liftTel k 0 (d.indicesOf i), Bound M D external d.uvars A

theorem stated (src : Source t d)
    (all : ∀ ty ∈ Spec.PublicFormation.publicTypes d,
      Bound M D external d.uvars (Spec.ProductFormation.signature ty)) :
    Stated M D external d := by
  intro i k
  apply lifted (d := d)
  unfold InductDecl.indicesOf
  cases h : d.types[i]? with
  | none => exact fun _ m => nomatch m
  | some ty =>
    have inside : ty ∈ Spec.PublicFormation.publicTypes d := src.public_part.symm ▸ List.mem_of_getElem? h
    exact domains (d := d) (all _ inside)

theorem at_member (src : Source t d) (available : ConstantTable.Available D t .safe)
    (lib : OrdinaryLibrary.Supplies M D old) (ordered : (old.map Prod.fst).Nodup)
    (atPlace : Here M D external d scope ns hs k before Γ)
    (actual : ∀ x ∈ xs, Bound M D external d.uvars x) (formers : Stated M D external d)
    (run : Checks F old scope hs xs (Spec.Expr.liftTel k 0 (d.indicesOf i))) :
    (Revision.familyJ (headers t d) .safe).ArgsWF d.uvars Γ xs
      (Spec.Expr.liftTel k 0 (d.indicesOf i)) :=
  sound src available lib ordered atPlace actual (formers i k) run

end ScopedArguments
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
