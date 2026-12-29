module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexQuestions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From open applications to the indices required by the reference

Under the binders of a recursive field the ordinary context grows,
but the family positions keep referring to the original header.
The recursive binders leave scope before the next field begins.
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

namespace IndexFormation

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

open ScopedArguments (Here Stated)
open ScopedConstructors (readFields domain product)
open Determined (Telescope)
open LocalSyntax (Reads)
open Spec.ConstructorFormation (Direct FieldArgs Indices)
open Spec.Revision.ConstructorTelescopes (canonical)
open ConstructorTelescope (Spelling Domains)
open RecursiveDomain (External)
open Spec.Expr (liftTel)

variable {j : Nat} {f : Spec.Field} {fs : List Spec.Field}
    {args ys : List Spec.Expr} {a' : T (Names N) Ω expr}
    {τ : Telescope (Names N) Ω} {cells : Domains} {v : VLevel}
    {owner : Var Ω expr}

structure Library (M : Places N) (D : ConstantTable.Table) (external : Name → N)
    (t : Revision.Theory) (d : InductDecl) (old : DeclarationOrder.Library N) : Prop where
  src : Source t d
  available : ConstantTable.Available D t .safe
  supplied : OrdinaryLibrary.Supplies M D old
  ordered : (old.map Prod.fst).Nodup
  signatures : Stated M D external d

set_option smartUnfolding true

theorem recursive (lib : Library M D external t d old)
    (atPlace : Here M D external d scope ns hs k before Γ)
    (written : ∀ a ∈ xs, Bound M D external d.uvars a)
    (bound : ∀ a ∈ args, Bound M D external d.uvars a)
    (shown : product args scope xs = some τ)
    (read : Reads D d.uvars (depth d k) (atTerm M (τ.expression owner)) x)
    (ok : IndexQuestions.Answered F old (IndexQuestions.underBinders d i args scope hs k xs)) :
    (Revision.familyJ (headers t d) .safe).ArgsWF d.uvars (xs.reverse ++ Γ) args
      (liftTel (k + xs.length) 0 (d.indicesOf i)) := by
  induction xs generalizing Ω k x before Γ with
  | nil =>
    exact ScopedArguments.at_member lib.src lib.available lib.supplied lib.ordered
      atPlace bound lib.signatures (IndexQuestions.asked.mp ok)
  | cons A xs ih =>
    rw [product] at shown
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at shown
    obtain ⟨arg,hit,tail,later,eq⟩ := shown
    cases eq
    change Reads _ _ _ (LocalSyntax.pi (atTerm M arg) (atTerm M (tail.expression (.succ owner)))) _ at read
    obtain ⟨_,_,rfl,first,body⟩ := read.product
    have place := atPlace.add first (atPlace.layout.restore (written A List.mem_cons_self) hit first)
    have result := ih place (fun a m => written a (List.mem_cons_of_mem _ m)) later body
      (IndexQuestions.descend hit ok)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,← Nat.add_assoc,
      Nat.add_right_comm k xs.length]
    exact result

theorem field (lib : Library M D external t d old)
    (atPlace : Here M D external d scope ns hs k before Γ)
    (bounds : External M D external d.uvars f)
    (shown : domain scope ns f = some a')
    (read : Reads D d.uvars (depth d k) (atTerm M a') x)
    (ok : IndexQuestions.Answered F old (IndexQuestions.field d scope hs k f)) :
    FieldArgs (headers t d) d k Γ f := by
  unfold domain at shown
  cases original : scope.write f.type <;> simp only [original,Option.bind_eq_bind,
    Option.bind_none,Option.bind_some] at shown
  · cases shown
  unfold External at bounds
  unfold FieldArgs
  cases kind : f.kind with
  | nonrecursive => trivial
  | recursive xs j is =>
    rw [kind] at bounds shown
    simp only [IndexQuestions.field,kind] at ok
    simp only [Option.bind_eq_some_iff] at shown
    obtain ⟨owner,_,τ,code,eq⟩ := shown
    cases eq
    exact recursive lib atPlace bounds.1 bounds.2 code read ok

theorem row (lib : Library M D external t d old)
    (atPlace : Here M D external d scope ns hs k before Γ)
    (exactTypes : fs.map Spec.Field.type = Spec.Revision.ConstructorTelescopes.domains d k fs)
    (bounds : ∀ f ∈ fs, External M D external d.uvars f)
    (ret : ∀ arg ∈ args, Bound M D external d.uvars arg)
    (shown : readFields args scope ns fs = some τ)
    (read : Spelling M D d.uvars v (depth d k) τ cells ys)
    (ok : IndexQuestions.Answered F old (IndexQuestions.row d i args scope ns hs k fs)) :
    Spec.ConstructorFormation.Arguments (headers t d) d k Γ fs ∧
    (Revision.familyJ (headers t d) .safe).ArgsWF d.uvars
      ((fs.map Spec.Field.type).reverse ++ Γ) args (liftTel (k+fs.length) 0 (d.indicesOf i)) := by
  induction fs generalizing Ω k cells Γ before with
  | nil =>
    exact ⟨trivial,ScopedArguments.at_member lib.src lib.available lib.supplied lib.ordered
      atPlace ret lib.signatures (IndexQuestions.asked.mp ok)⟩
  | cons f fs ih =>
    rw [readFields] at shown
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at shown
    obtain ⟨a,atHead,tail,atTail,eq⟩ := shown
    cases eq
    cases read with
    | add value _ _ rest =>
      have bound := bounds f List.mem_cons_self
      obtain ⟨first,more⟩ := IndexQuestions.split_row atHead ok
      have checked := field lib atPlace bound atHead value first
      have recovered := (RecursiveDomain.recover atPlace.layout bound atHead value).1
      obtain ⟨type,remaining⟩ := List.cons.inj exactTypes
      have next := atPlace.add value (recovered.trans type.symm)
      obtain ⟨later,result⟩ := ih next remaining (fun _ m => bounds _ (List.mem_cons_of_mem _ m))
        atTail rest more
      rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        ← Nat.add_assoc,Nat.add_right_comm k fs.length]
      exact ⟨⟨checked,later⟩,result⟩

end IndexFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
