module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyBinders

/-!
# Reading constructor fields in the context of local type formers

An external domain is shifted over the new variables. A recursive
domain may have an arbitrary dependent function telescope before
the recursive occurrence. Replacing the variables by the type
formers at the common parameters restores exactly the canonical
reference domain and all the expressions supplied as indices.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding (Var)
open Mettapedia.Languages.Lean
open Spec
open Revision.ConstructorTelescopes (canonical domains)
open FieldIndices (Scope)
open Files (Names)
open ReadbackScope (Reads)
open UnseenValues (expr)
open SelectedSpine (TermAt)
open ScopedConstructors (Owners liftOwners product domain aligned)
open Determined (Telescope)
open _root_.Lean (Name)

namespace FamilyReading

noncomputable section

def recursive (d : InductDecl) (j k : Nat) (xs is : List Expr) :=
  Expr.forallTel (Expr.liftTel d.ntypes k xs) (localCall d j (k + xs.length) is)

def localField (d : InductDecl) (k : Nat) (f : Spec.Field) :=
  match f.kind with
  | .nonrecursive => f.type.liftN d.ntypes k
  | .recursive xs j is => recursive d j k xs is

def localFields (d : InductDecl) : Nat → List Spec.Field → List Expr
  | _,[] => []
  | k,f::fs => localField d k f :: localFields d (k+1) fs

def Outside (U : Nat) (P : Name → Prop) (f : Spec.Field) :=
  match f.kind with
  | .nonrecursive => Scoped U P f.type
  | .recursive xs _ is => (∀ a ∈ xs, Scoped U P a) ∧ (∀ arg ∈ is, Scoped U P arg)

variable {N : Type} {U j k : Nat} {Ω : List (Ty H Empty)}
    {src env : Scope (Names N) Ω} {ns : Owners Ω} {xs is : List Expr}
    {P : Name → Prop} {x : Var Ω expr} {a : TermAt N Ω} {d : InductDecl}
    {ts : Telescope (Names N) Ω} {f : Spec.Field} {fs : List Spec.Field}

theorem recursive.step (d : InductDecl) (j k : Nat) (A : Expr) (xs is : List Expr) :
    recursive d j k (A::xs) is =
      .forallE (A.liftN d.ntypes k) (recursive d j (k+1) xs is) := by
  rw [recursive,recursive,List.length_cons,← Nat.add_assoc,Nat.add_right_comm k xs.length]
  rfl

theorem recursive.restore (pos : j < d.ntypes) (k : Nat) (xs is : List Expr) :
    (recursive d j k xs is).substAll (ProductFormation.values d) 0 k =
      Expr.forallTel xs (d.typeApp j (k + xs.length) is) := by
  induction xs generalizing k with
  | nil => exact localCall.restore pos k is
  | cons A xs ih =>
    rw [step,Expr.substAll,ih,← ProductFormation.values_length d,ProductFormation.fillGap,
      List.length_cons,← Nat.add_assoc,Nat.add_right_comm k xs.length]
    rfl

theorem localField.restore (external : ConstructorEvidence.External d f) (k : Nat) :
    (localField d k f).substAll (ProductFormation.values d) 0 k = canonical d k f := by
  unfold ConstructorEvidence.External at external
  unfold localField canonical
  cases kind : f.kind with
  | nonrecursive => rw [← ProductFormation.values_length d,ProductFormation.fillGap]
  | recursive =>
    rw [kind] at external
    exact recursive.restore external.1 _ _ _

theorem localFields.length (d : InductDecl) (k : Nat) (fs : List Spec.Field) :
    (localFields d k fs).length = fs.length := by
  induction fs generalizing k with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih (k+1))

theorem localFields.restore (external : ∀ f ∈ fs, ConstructorEvidence.External d f) (k : Nat) :
    ProductFormation.domains (ProductFormation.values d) k (localFields d k fs) = domains d k fs := by
  induction fs generalizing k with
  | nil => rfl
  | cons _ _ ih =>
    rw [localFields,ProductFormation.domains,localField.restore (external _ List.mem_cons_self),
      ih (fun _ m => external _ (.tail _ m)),domains]

theorem Sites.product (sites : Sites d.ntypes k src env ns) (address : ns[j]? = some x)
    (domains : ∀ e ∈ xs, Scoped U P e) (indices : ∀ e ∈ is, Scoped U P e)
    (spelled : ScopedConstructors.product is src xs = some ts) :
    Reads U P env (ts.expression x) (recursive d j k xs is) := by
  induction xs generalizing Ω k with
  | nil =>
    rw [ScopedConstructors.product,Option.map_eq_some_iff] at spelled
    obtain ⟨_,args,rfl⟩ := spelled
    exact sites.call address indices (aligned args)
  | cons A xs ih =>
    rw [ScopedConstructors.product] at spelled
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at spelled
    obtain ⟨_,first,_,tail,eq⟩ := spelled
    cases eq
    have next : (liftOwners ns)[j]? = some (.succ x) := by
      rw [liftOwners,List.getElem?_map,address]; rfl
    rw [recursive.step]
    exact ReadbackTerms.product (sites.outside (domains _ List.mem_cons_self) first)
      (ih sites.push next (fun _ mem => domains _ (.tail _ mem)) tail)

theorem Sites.field (sites : Sites d.ntypes k src env ns)
    (scope : Outside U P f) (spelled : domain src ns f = some a) :
    Reads U P env a (localField d k f) := by
  unfold domain at spelled
  cases original : src.write f.type <;>
    simp only [original,Option.bind_eq_bind,Option.bind_none,Option.bind_some] at spelled
  · cases spelled
  unfold Outside at scope
  unfold localField
  cases shape : f.kind with
  | nonrecursive =>
    rw [shape] at scope spelled
    cases spelled
    exact sites.outside scope original
  | recursive xs j is =>
    rw [shape] at scope spelled
    simp only [Option.bind_eq_some_iff] at spelled
    obtain ⟨_,position,_,body,eq⟩ := spelled
    cases eq
    exact sites.product position scope.1 scope.2 body

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
