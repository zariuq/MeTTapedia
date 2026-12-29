module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberTables

/-!
# Opening a mutual group for ordinary type and constructor queries

One traversal computes both the ordered list of former signatures and
the opened constructor table. Every occurrence of a family variable
is replaced by its own name with the original parameter spine.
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

open ConstructorLookup (tableOfRows)
open MemberBounds (Formers)
open Elimination (formerAt whereAt)
open RecursorSubstitution (insert)

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope (Names N) Γ} {dst : Scope (Names N) Δ}
    {σ : Map (Names N) Γ Δ} {us : List VLevel} {h : T (Names N) Δ head}
    {ps : ArgsIn (Names N) Δ} {ns : Owners Γ} {j : Nat}
    {mark : Nat → Option Bool} {ts : List InductiveType} {b : T (Names N) Γ block}

def Opens (d : InductDecl) (dst : Scope (Names N) Δ) (us : List VLevel)
    (h : T (Names N) Δ head) (ps : ArgsIn (Names N) Δ)
    (j : Nat) (ts : List InductiveType) (b : T (Names N) Δ block) :=
  ∃ types rows,
    List.Forall₂ (fun ty w => dst.write ((ProductFormation.signature ty).instL us) = some w) ts types ∧
    Formers h (parameters ps) j b types ∧
    RecordOpening.Opens h (parameters ps) (position j) b (tableOfRows rows) ∧
    Shown d dst us rows

theorem formers (plain : d.norig = d.ntypes) (bound : d.Scoped)
    (names : RecordAssignment.Named d dst h us) (size : us.length = d.uvars)
    (arity : ps.length = d.nparams) (slots : Positions dst 0 ps)
    (ok : Supplies σ src dst [] us [] 0) (own : Assigned d dst σ ns us [] 0)
    (width : Width src d.nparams) (count : ns.length = j) (remaining : j + ts.length = d.ntypes)
    (read : NestedOpening.formers d mark src ns j ts = some b) :
    Opens d dst us h ps j ts (apply σ b) := by
  induction ts generalizing Γ j with
  | nil =>
    rw [NestedOpening.formers] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨tbl,printed,rfl⟩ := read
    obtain ⟨rs,eq,showing⟩ := rows plain bound width (count.trans remaining) ok own printed
    change Opens d dst us h ps j [] (whereAt noSorts (apply σ tbl))
    rw [eq]
    exact ⟨[],rs,.nil,.finish,.finish,showing⟩
  | cons ty ts ih =>
    rw [List.length_cons] at remaining
    have inside : j < d.ntypes := by omega
    have bare := d.containerOf_of_lt_norig (inside.trans_eq plain.symm)
    rw [NestedOpening.formers] at read
    simp only [NestedOpening.bind,bare,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq] at read
    obtain ⟨a,dom,rest,tail,rfl⟩ := read
    let x := ContainerInstance.substitute (parameters ps) (member h j)
    have next := assigned names size arity slots own count inside bare
    have later := ih (ok.family x) next width.outside
      ((PublicMotives.length ns).trans (congrArg Nat.succ count)) (by omega) tail
    obtain ⟨types,rs,printed,formed,opened,showing⟩ := later
    have atType := ok.write (clear _) dom
    rw [empty] at atType
    change Opens d dst us h ps j (ty::ts) (formerAt noSorts (apply σ a)
      (apply (RecursorSubstitution.push σ) rest))
    refine ⟨_,rs,.cons atType printed,.next ?_,.family ?_,showing⟩
    · rw [RecursorSubstitution.instantiate]
      exact formed
    · rw [RecursorSubstitution.instantiate]
      exact opened

end
end MemberReferences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
