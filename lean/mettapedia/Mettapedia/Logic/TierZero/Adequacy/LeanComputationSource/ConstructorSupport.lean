module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorPositions
import all Init.Data.Repr
import all Lean.Level

/-!
# The external terms of a constructor cannot use a new name

A structural reading recovers the names actually used. Freshness in
the entire environment excludes all of them from the new group, even
when the projection view of a theorem hides its proof.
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

namespace ConstructorSupport

open CodedDerivations
open OrdinaryTerms (Bound)
open Files (Names)
open ConstructorPositions (depth Layout)
open ScopedConstructors (Owners liftOwners)
open Spec (InductDecl)
open Spec.FamilyAssignment (Source)
open LocalSyntax (Reads)
open HeaderContexts (atTerm)
open ConstructorTelescope (Inputs)
open _root_.Lean (Name)

variable {N : Type} {M : Places N} {external : Name → N}
    {Ω : List (Ty H Empty)} {source : Scope (Names N) Ω} {ns : Owners Ω}
    {U n k j : Nat} {t : Spec.Revision.Theory} {a : T (Names N) Ω expr}
    {D : ConstantTable.Table} {d : InductDecl} {w : Tree} {x y : Spec.Expr}
    {is ys : List Spec.Expr} {ts : List (T (Names N) Ω expr)}

def Present (D : ConstantTable.Table) (c : Name) :=
  ∃ i e, D i = some e ∧ e.name = c

theorem names (read : Reads D U n w x) : x.NamesIn (Present D) := by
  induction read with
  | var | sort => trivial
  | constant hit _ => exact ⟨_,_,hit,rfl⟩
  | app _ _ f a | pi _ _ f a | lam _ _ f a => exact ⟨f,a⟩
  | bind _ _ _ a v b => exact ⟨a,v,b⟩

theorem absent {c : Name} (before : ConstantTable.Available D t .safe)
    (fresh : ∀ ci ∈ Spec.Block.typeInfos d false, t.env.lookup ci.name = none)
    (prior : Present D c) : c ∉ d.typeNames := by
  obtain ⟨_,_,hit,rfl⟩ := prior
  obtain ⟨info,found⟩ := before hit
  intro member
  obtain ⟨ty,atType,eq⟩ := List.mem_map.mp member
  have empty := fresh (Spec.Block.typeInfo d false ty) (List.mem_map_of_mem atType)
  change t.env.lookup ty.name = none at empty
  rw [eq] at empty
  have visible := found.seen
  unfold Spec.Revision.Theory.visible at visible
  cases tag : t.revision with
  | v436 => rw [tag,Spec.Revision.visible,empty] at visible; contradiction
  | v438 =>
    rw [tag,Spec.Revision.visible] at visible
    simp [Spec.Env.hideProofs,empty] at visible

theorem outside {blocked : List Name} (clean : x.NamesIn (· ∉ blocked)) :
    x.mentions blocked = false := by
  induction x with
  | bvar | sort | lit => rfl
  | const =>
    rw [Spec.Expr.mentions,Bool.eq_false_iff,ne_eq,List.any_eq_true]
    rintro ⟨_,hit,same⟩
    exact clean (Spec.nameEqB_iff.mp same ▸ hit)
  | proj _ _ _ ih => exact ih clean.2
  | app _ _ l r | lam _ _ l r | forallE _ _ l r =>
    rw [Spec.Expr.mentions,l clean.1,r clean.2]; rfl
  | letE _ _ _ l v r =>
    rw [Spec.Expr.mentions,l clean.1,v clean.2.1,r clean.2.2]; rfl

theorem term (layout : Layout M external d source ns k)
    (bound : Bound M D external d.uvars x) (written : source.write x = some a)
    (read : Reads D d.uvars (depth d k) (atTerm M a) y) :
    x.NamesIn (Present D) := by
  have known := names read
  rwa [layout.term bound written read,Spec.Expr.namesIn_liftN] at known

theorem inputs (layout : Layout M external d source ns k)
    (bound : ∀ i ∈ is, Bound M D external d.uvars i)
    (written : List.Forall₂ (fun e t => source.write e = some t) is ts)
    (read : Inputs M D d.uvars (depth d k) ts ys) :
    ∀ x ∈ is, x.NamesIn (Present D) := by
  induction written generalizing ys with
  | nil => intro _ h; cases h
  | cons first _ ih =>
    cases read with
    | cons word tail =>
      exact List.forall_mem_cons.mpr
        ⟨term layout (bound _ List.mem_cons_self) first word,ih
          (fun _ m => bound _ (List.mem_cons_of_mem _ m)) tail⟩

end ConstructorSupport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
