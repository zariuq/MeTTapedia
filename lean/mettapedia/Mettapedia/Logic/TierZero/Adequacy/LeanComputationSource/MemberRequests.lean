module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberTraversal

/-!
# Complete public member queries

Both kinds of query use the ordinal of their own type former. A
constructor query additionally selects one slot of that former's
row. The product over the parameters is restored as the binder
traversal returns to the caller.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.ConstructorTelescopes (displayed)
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open RecursorSubstitution (Map apply)
open ArgumentSupply (Supplies specialize)
open ArgumentOwners (Assigned)
open UnseenValues (expr head level)
open ScopedConstructors (Owners Width)
open MotiveTable (member Positions ArgsIn)
open RecursorNames (parameters)
open Elimination (under block)
open GuardedPremises (unit)
open CodedDerivations (Places)

namespace MemberReferences

noncomputable section

open Spec.Revision.BlockNames (Role)
open BlockEnvironment (denote)
open DeclarationOrder (Library)
open GuardedPremises (Facts)
open ContextualAssumptions (Locals)
open LogicRange (Judged)
open UnseenValues (zeroAt)
open AppliedFamily (field)

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope (Names N) Γ} {dst : Scope (Names N) Δ}
    {σ : Map (Names N) Γ Δ} {us : List VLevel} {h : T (Names N) Δ head}
    {ps : ArgsIn (Names N) Δ} {ns : Owners Γ} {j : Nat}
    {mark : Nat → Option Bool} {b : T (Names N) Δ block} {old : Library N}
    {hs : Facts Judged (Names N) Δ} {role : Role} {A : Expr} {args : List Expr}

inductive Position (d : InductDecl) : Role → Expr → Prop where
  | former {j : Nat} {ty : InductiveType} :
      d.types[j]? = some ty → Position d (.member j) (ProductFormation.signature ty)
  | constructorAt {j i : Nat} {ty : InductiveType} {c : Spec.Constructor} :
      d.types[j]? = some ty → ty.ctors[i]? = some c → Position d (.ctor j i) (displayed d j c)

theorem shifted (h : T (Names N) Δ head) (role : Role) :
    under (denote h (zeroAt noSorts) role) = denote (under h) (zeroAt noSorts) role := by
  cases role with
  | member j => exact MotiveTable.after_member h j
  | ctor j i =>
    change CopiedConstructors.nameAt noSorts (under h) (under (position j)) (under (position i)) = _
    rw [MethodContext.under_position,MethodContext.under_position]
    rfl
  | recursor j =>
    exact congrArg (fun x => InductiveAdmission.recursorAt noSorts x (zeroAt noSorts))
      (MotiveTable.after_member h j)

theorem Opens.lookup (M : Places N) (locals : Locals hs)
    (openings : Opens d dst us h ps 0 d.types b) (atSlot : Position d role A) :
    ∃ w, dst.write (A.instL us) = some w ∧
      From (Issued old) ⟨Δ,hs,FamilyMember.lookup h (denote h (zeroAt noSorts) role) (parameters ps) b w⟩ := by
  obtain ⟨types,rs,aligned,layout,opened,shown⟩ := openings
  cases atSlot with
  | @former j ty atType =>
    obtain ⟨i,rfl⟩ := List.getElem?_eq_some_iff.mp atType
    have later : j < types.length := aligned.length_eq ▸ i
    exact ⟨_,aligned.get i later,(layout.selected (k := position j) locals).mpr
      ⟨j,rfl,List.getElem?_eq_getElem later⟩⟩
  | @constructorAt j i ty c atType atCtor =>
    obtain ⟨r,w,atRow,inRow,read⟩ := shown atType atCtor
    exact ⟨_,read,(MemberBounds.constructor_iff M locals (k := position j) (i := position i)
      opened).mpr ⟨j,i,r,rfl,rfl,atRow,inRow⟩⟩

theorem lookup (M : Places N) (plain : d.norig = d.ntypes) (bound : d.Scoped)
    (names : RecordAssignment.Named d dst h us) (size : us.length = d.uvars)
    (width : Width dst ps.length) (slots : Positions dst 0 ps) (arity : ps.length + args.length = d.nparams)
    (locals : Locals hs) (read : NestedOpening.write d mark d.types (reindex dst us) args = some b)
    (atSlot : Position d role A) :
    ∃ w, dst.write ((Expr.forallTel args A).instL us) = some w ∧
      From (Issued old) ⟨Δ,hs,FamilyMember.lookup h (denote h (zeroAt noSorts) role) (parameters ps) b w⟩ := by
  induction args generalizing Δ with
  | nil =>
    have count : ps.length = d.nparams := arity
    rw [count] at width
    have result := formers plain bound names size count slots (opening dst us) (ns := [])
      (fun _ _ bad => nomatch bad) width rfl (Nat.zero_add _) read
    unfold apply at result
    rw [Mettapedia.OSLF.Binding.bind_id] at result
    exact result.lookup M locals atSlot
  | cons p args ih =>
    rw [NestedOpening.write] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨a,dom,rest,tail,rfl⟩ := read
    rw [MotiveReading.specialization] at dom
    rw [MotiveReading.enter] at tail
    have wider : Width dst.push (MotiveTable.later ps ++ [(.var .zero : T (Names N) (expr :: Δ) expr)]).length := by
      simpa only [List.length_append,MotiveTable.later,List.length_map,List.length_singleton] using width.push
    have count : (MotiveTable.later ps ++ [(.var .zero : T (Names N) (expr :: Δ) expr)]).length + args.length = d.nparams := by
      simp only [List.length_append,MotiveTable.later,List.length_map,List.length_singleton]
      rw [List.length_cons] at arity
      omega
    obtain ⟨w,body,found⟩ := ih (pushed names) wider slots.add count (locals.below _) tail
    refine ⟨field a w,?_,(MemberBounds.parameter locals).mpr ⟨_,rfl,?_⟩⟩
    · rw [Expr.forallTel_cons,Expr.instL,Scope.write,dom,body]
      rfl
    · rw [shifted,RecursorNames.append]
      exact found

end
end MemberReferences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
