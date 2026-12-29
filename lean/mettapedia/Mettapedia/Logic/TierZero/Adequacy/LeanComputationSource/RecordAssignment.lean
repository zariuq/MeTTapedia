module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArgumentOwners
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRecord
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The assignment shared by all entries of a public block

Supplying the parameters precedes opening the named and nested
families. The list of family variables retains its original order.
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

namespace RecordAssignment

open Lean4Lean (VLevel)
open Spec (InductDecl InductiveType)
open Spec.Revision
open ScopedConstructors (arguments Owners)
open ArgumentSupply (Supplies specialize)
open ArgumentOwners (Assigned)
open ContainerInstance (underHead)
open RecordTable (RowContext Families)
open RecursorSubstitution (Map insert)
open UnseenValues (head)
open InductiveAdmission (memberAt)
open FieldIndices.Scope (position)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {src : Scope B Γ} {dst : Scope B Δ}
    {σ : Map B Γ Δ} {n i j : Nat} {xs ps : List Spec.Expr}
    {ls : List VLevel} {ns : Owners Γ} {d : InductDecl}
    {h : T B Δ head} {f : T B (head :: Δ) expr}
    {last : RowContext B Δ} {vs : List (T B Δ expr)}

/-- Public names are looked up at the levels supplied on this occasion.
The names of the auxiliary families are never looked up here. -/
def Named (d : InductDecl) (dst : Scope B Δ) (h : T B Δ head) (ls : List VLevel) :=
  ∀ i, i < d.ntypes → d.containerOf i = none →
    dst.constantAt (d.typeName i) ls = memberAt noSorts h (position i)

theorem parameters (supply : RecordTable.Supplies d h f n src σ vs last)
    (given : Supplies σ src dst (PublishedNames.names d) ls xs 0)
    (read : arguments dst ps = some vs) :
    ∃ (Ω : List (Ty H Empty)) (env : Scope B Ω) (τ : Map B Ω Δ),
      Supplies τ env dst (PublishedNames.names d) ls (ps.reverse ++ xs) 0 ∧
        Families d h f env [] τ 0 n last := by
  induction supply generalizing xs ps with
  | start done =>
    cases ps with
    | nil => exact ⟨_,_,_,given,done⟩
    | cons =>
      rw [arguments] at read
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at read
      obtain ⟨_,_,_,_,wrong⟩ := read
      cases wrong
  | add _ ih =>
    cases ps with
    | nil => cases read
    | cons y ys =>
      rw [arguments] at read
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
      obtain ⟨a,ok,bs,rest,eq⟩ := read
      cases eq
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (given.argument ok) rest

def Ready (d : InductDecl) (dst : Scope B Δ) (ls : List VLevel)
    (ps : List Spec.Expr) (last : RowContext B Δ) :=
  Supplies last.assignment last.source dst (PublishedNames.names d) ls ps.reverse 0 ∧
    Assigned d dst last.assignment last.names ls ps.reverse 0 ∧ last.names.length = d.ntypes

theorem formers (visit : Families d h (underHead vs) src ns σ i n last)
    (given : Supplies σ src dst (PublishedNames.names d) ls ps.reverse 0)
    (own : Assigned d dst σ ns ls ps.reverse 0) (size : ns.length = i)
    (len : i+n = d.ntypes)
    (names : Named d dst h ls) (free : ContainerAuthority.External d)
    (levels : ls.length = d.uvars) (width : ps.length = d.nparams)
    (args : arguments dst ps = some vs) : Ready d dst ls ps last := by
  induction visit with
  | done =>
    rw [Nat.add_zero] at len
    exact ⟨given,own,size.trans len⟩
  | @member _ env ns σ j n last plain _ ih =>
    have step := ArgumentOwners.ordinary plain levels width args (names j (by omega) plain)
    exact ih (given.family _) (own.next size step)
      ((PublicMotives.length ns).trans (congrArg Nat.succ size)) (by omega)
  | @nested _ env ns σ j n last C actual origin read _ ih =>
    have step := ArgumentOwners.nested given own origin (ContainerAuthority.copied_type free origin)
      (ContainerReader.members read)
    exact ih (given.family _) (own.next size step)
      ((PublicMotives.length ns).trans (congrArg Nat.succ size)) (by omega)

/-- Supply all arguments and enter families in their original order.
The resulting assignment is shared by all fields of all constructors. -/
theorem ready (supply : RecordTable.Supplies d h (underHead vs) d.ntypes src σ vs last)
    (given : Supplies σ src dst (PublishedNames.names d) ls [] 0)
    (names : Named d dst h ls) (free : ContainerAuthority.External d)
    (levels : ls.length = d.uvars) (width : ps.length = d.nparams)
    (args : arguments dst ps = some vs) : Ready d dst ls ps last := by
  obtain ⟨_,_,_,applied,more⟩ := parameters supply given args
  rw [List.append_nil] at applied
  exact formers more applied (fun _ _ h => nomatch h) rfl (Nat.zero_add _) names free levels width args


open Spec.Revision.ConstructorTelescopes (displayed)
open ConstructorLookup (Row)
open Spec.Revision.CanonicalRecursion (display family constructor)

variable {rows : List (Row B Δ)} {mark : Nat → Option Bool}
    {ty : InductiveType} {c : Spec.Constructor}

theorem Ready.single (done : Ready d dst ls ps last)
    (read : last.fits d mark rows)
    (external : PublicMethods.Fields (PublishedNames.names d) d)
    (visible : j < d.norig) (member : d.types[j]? = some ty) (sole : ty.ctors = [c]) :
    ∃ z, dst.write (specialize ls ps.reverse 0 (displayed d j c)) = some z ∧
      rows[j]? = some ⟨mark j,[z]⟩ := by
  obtain ⟨x,ts,name,telescope,slot⟩ :=
    RecordTable.single last.assignment read visible member sole
  have item : (j,c) ∈ d.ctors := InductDecl.mem_ctors.mpr ⟨ty,member,by simp [sole]⟩
  have fields := ArgumentOwners.fields done.1 done.2.1 name
    (external.outside _ item) (external.returns _ item) telescope
  rw [Nat.zero_add] at fields
  exact ⟨_,fields,slot⟩

theorem Ready.original (done : Ready (display d) dst ls ps last)
    (read : last.fits (display d) mark rows)
    (external : DisplayBlock.External (PublishedNames.names d) d)
    (visible : j < d.norig) (member : d.types[j]? = some ty) (sole : ty.ctors = [c]) :
    ∃ z, dst.write (specialize ls ps.reverse 0 (displayed d j c)) = some z ∧
      rows[j]? = some ⟨mark j,[z]⟩ := by
  have found : (display d).types[j]? = some (family d ty) := by simp [display,member]
  have only : (family d ty).ctors = [constructor d c] := by simp [family,sole]
  have current : j < (display d).norig := by rw [CanonicalRecursion.norig]; exact visible
  have previous : PublicMethods.Fields (PublishedNames.names (display d)) (display d) := by
    rw [PublishedNames.names,PublishedNames.displayed_entries]
    exact DisplayBlock.typed external
  have item : (j,constructor d c) ∈ (display d).ctors :=
    InductDecl.mem_ctors.mpr ⟨_,found,by simp [only]⟩
  have common : displayed (display d) j (constructor d c) = displayed d j c := by
    rw [← CanonicalRecursion.product d j c]
    change Spec.Expr.forallTel _ _ = _
    rw [← previous.fits _ item]
  rw [← common]
  exact done.single read previous current found only

end RecordAssignment
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
