module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorSupport
import all Init.Data.Repr
import all Lean.Level

/-!
# Interpreting a recursive field at its own family

Only the final head uses the new declaration. All domains before
that head and every supplied index read their names in the preceding
environment.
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

namespace RecursiveDomain

open CodedDerivations
open OrdinaryTerms (Bound)
open Files (Names)
open ConstructorPositions (depth Layout)
open ScopedConstructors (Owners liftOwners product domain arguments aligned)
open Spec (InductDecl)
open Spec.ProductFormation (values_length fillGap)
open LocalSyntax (Reads)
open HeaderContexts (atTerm)
open ConstructorTelescope (Inputs)
open ConstructorSupport (Present)
open _root_.Lean (Name)
open Determined (Telescope)
open Spec.Revision.ConstructorTelescopes (canonical)

variable {N : Type} {M : Places N} {external : Name → N}
    {Ω : List (Ty H Empty)} {source : Scope (Names N) Ω} {ns : Owners Ω}
    {k j : Nat} {t : Spec.Revision.Theory} {a : T (Names N) Ω expr}
    {D : ConstantTable.Table} {d : InductDecl} {w : Tree} {x y : Spec.Expr}
    {is xs : List Spec.Expr} {τ : Telescope (Names N) Ω}
    {owner : Var Ω expr} {f : Spec.Field}

/-- Each term supplied from outside the declaration has its own level
scope and name correspondence. Recursive heads have a block position. -/
def External (M : Places N) (D : ConstantTable.Table) (external : Name → N)
    (U : Nat) (f : Spec.Field) :=
  match f.kind with
  | .nonrecursive => Bound M D external U f.type
  | .recursive xs _ is =>
    (∀ a ∈ xs, Bound M D external U a) ∧ (∀ arg ∈ is, Bound M D external U arg)

def Supported (D : ConstantTable.Table) (d : InductDecl) (f : Spec.Field) :=
  match f.kind with
  | .nonrecursive => f.type.NamesIn (Present D)
  | .recursive xs i is => i < d.ntypes ∧
    (∀ a ∈ xs, a.NamesIn (Present D)) ∧ (∀ arg ∈ is, arg.NamesIn (Present D))

set_option smartUnfolding true

theorem recursive (layout : Layout M external d source ns k)
    (address : ns[j]? = some owner)
    (domains : ∀ a ∈ xs, Bound M D external d.uvars a)
    (indices : ∀ arg ∈ is, Bound M D external d.uvars arg)
    (shown : product is source xs = some τ)
    (read : Reads D d.uvars (depth d k) (atTerm M (τ.expression owner)) y) :
    y.substAll (Spec.ProductFormation.values d) 0 k =
        Spec.Expr.forallTel xs (d.typeApp j (k + xs.length) is) ∧
      (∀ a ∈ xs, a.NamesIn (Present D)) ∧ (∀ arg ∈ is, arg.NamesIn (Present D)) := by
  induction xs generalizing Ω k y with
  | nil =>
    rw [product,Option.map_eq_some_iff] at shown
    obtain ⟨words,ok,rfl⟩ := shown
    have written := aligned ok
    obtain ⟨_,args,_⟩ := ConstructorTelescope.result M read
    exact ⟨layout.result address indices written read,(fun _ m => nomatch m),
      ConstructorSupport.inputs layout indices written args⟩
  | cons A xs ih =>
    rw [product] at shown
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at shown
    obtain ⟨arg,hit,tail,later,eq⟩ := shown
    cases eq
    change Reads _ _ _ (LocalSyntax.pi (atTerm M arg) (atTerm M (tail.expression (.succ owner)))) _ at read
    obtain ⟨_,_,rfl,first,body⟩ := read.product
    have next : (liftOwners ns)[j]? = some (.succ owner) := by
      rw [liftOwners,List.getElem?_map,address]; rfl
    obtain ⟨result,inside,args⟩ := ih layout.add next
      (fun a m => domains a (List.mem_cons_of_mem _ m)) later body
    have domain := domains A List.mem_cons_self
    refine ⟨?_,List.forall_mem_cons.mpr ⟨ConstructorSupport.term layout domain hit first,inside⟩,args⟩
    rw [Spec.Expr.substAll,layout.restore domain hit first,result,List.length_cons,
      ← Nat.add_assoc,Nat.add_right_comm k 1]
    rfl

theorem recover (layout : Layout M external d source ns k)
    (scope : External M D external d.uvars f)
    (written : domain source ns f = some a)
    (read : Reads D d.uvars (depth d k) (atTerm M a) x) :
    x.substAll (Spec.ProductFormation.values d) 0 k = canonical d k f ∧ Supported D d f := by
  unfold domain at written
  cases original : source.write f.type <;> simp only [original,Option.bind_eq_bind,
    Option.bind_none,Option.bind_some] at written
  · cases written
  unfold External at scope
  unfold Supported canonical
  cases kind : f.kind with
  | nonrecursive =>
    rw [kind] at scope written
    cases written
    exact ⟨layout.restore scope original read,ConstructorSupport.term layout scope original read⟩
  | recursive xs j is =>
    rw [kind] at scope written
    simp only [Option.bind_eq_some_iff] at written
    obtain ⟨owner,hit,τ,code,eq⟩ := written
    cases eq
    obtain ⟨same,domains,indices⟩ := recursive layout hit scope.1 scope.2 code read
    exact ⟨same,(layout.owner hit).1,domains,indices⟩

end RecursiveDomain
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
