module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicMethods
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContainerReader
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RepeatedRows
public import Mettapedia.Languages.Lean.Spec.Versions.ContainerAuthority
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The method table for an expanded family

The first copied row has a boundary marker. All copied constructors
use the earlier constant applied to the arguments of the container.
Ordinary methods and copied methods consume the same ordered table.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace NestedMethods

open Mettapedia.Languages.Lean
open Spec.ConstructorOrder (Slot)
open Spec.Revision
open Spec.Revision.ContainerAuthority (External copied_ctor)
open ContainerExpressions (Spells instanceAt)
open ConstructorLookup (done)
open ConstructorFormation (repeats)
open RepeatedRows (Item group)
open UnseenValues (head)
open InductiveFiles (Family)
open MethodRows (Aligned)
open RecursorViews (Views)
open FieldIndices (Scope)
open MotiveTable (ArgsIn)
open ScopedConstructors (Owners readFields)
open Determined (Telescope)
open PublicMethods (Marks slots schedule)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {θ : Views B Γ Δ}
    {src : Scope B Γ} {base live : Scope B Δ} {d : InductDecl}
    {ps : ArgsIn B Δ} {j i : Nat} {x : Var Γ expr} {ns : Owners Γ}
    {C : Container} {args : ArgsIn B Γ} {mark : Nat → Option Bool}
    {hs : Facts Judged B Δ} {ctx : MethodSteps.State B Δ}

noncomputable section

def copies (src : Scope B Γ) (C : Container) (args : ArgsIn B Γ) (x : Var Γ expr)
    (cs : List Spec.Constructor) (ts : List (Telescope B Γ)) : List (Item B Γ) :=
  List.zipWith (fun c t => (instanceAt src C c.name args,t.expression x)) cs ts

def write (src : Scope B Γ) (ns : Owners Γ) (mark : Nat → Option Bool) (d : InductDecl)
    (p : InductiveType × Nat) (tail : T B Γ seqTy) : Option (T B Γ seqTy) := do
  let f ← MemberRendering.row src ns mark p
  match d.containerOf p.2 with
  | none => return f.row.write tail
  | some C =>
    let args ← ContainerReader.many d (PublishedNames.names d) src ns 0 C.args
    let table := group (copies src C args f.head p.1.ctors f.constructors) tail
    return if p.2 = d.norig then repeats table else table

def rows (src : Scope B Γ) (ns : Owners Γ) (mark : Nat → Option Bool) (d : InductDecl) :
    List (InductiveType × Nat) → Option (T B Γ seqTy)
  | [] => some done
  | p :: more => do write src ns mark d p (← rows src ns mark d more)

end

variable (context : PublicMethods.Context hs ctx θ src base live ns ps d (PublishedNames.names d))
    (fresh : External d)
include context fresh

theorem repeated (origin : d.containerOf j = some C) (atFamily : ns[j]? = some x)
    (values : List.Forall₂ (Spells d (PublishedNames.names d) src ns 0) C.args args)
    {cs : List Spec.Constructor} {ts : List (Telescope B Γ)}
    (render : List.Forall₂ (fun c t => readFields c.ret src ns c.fields = some t) cs ts)
    (positioned : ∀ p ∈ cs.zipIdx i, (⟨j,p.2,p.1⟩ : Slot) ∈ ConstructorOrder.table d)
    {xs : List Slot} {after : T B Γ seqTy}
    (tail : Aligned hs ctx live ps d (j+1) 0 xs (θ.inspect after) (θ.read after)) :
    let data := group (copies src C args x cs ts) after
    Aligned hs ctx live ps d j i (slots j i cs ++ xs) (θ.inspect data) (θ.read data) := by
  induction render generalizing i with
  | nil => exact .boundary i tail
  | @cons c t cs ts read _ ih =>
    rw [List.zipIdx_cons] at positioned
    have place := positioned _ List.mem_cons_self
    have next := ih (i := i+1) (fun p here => positioned _ (List.mem_cons_of_mem _ here))
    have headRead := ContainerExpressions.constructor context.relation context.owners
      context.gap origin (copied_ctor fresh origin place) values
    exact .restored (θ.inspect (instanceAt src C c.name args)) _
      (PublicMethods.withHead context atFamily place read headRead) next

theorem one (allowed : Marks d mark) {ty : InductiveType} (atType : d.types[j]? = some ty)
    {xs : List Slot} {before after : T B Γ seqTy}
    (written : write src ns mark d (ty,j) after = some before)
    (tail : Aligned hs ctx live ps d (j+1) 0 xs (θ.inspect after) (θ.read after)) :
    Aligned hs ctx live ps d j 0 (ConstructorOrder.row j ty.ctors ++ xs)
      (θ.inspect before) (θ.read before) := by
  rw [write] at written
  obtain ⟨f,found,text⟩ := Option.bind_eq_some_iff.mp written
  obtain ⟨headAt,flagged,read⟩ := MemberRendering.row_iff.mp found
  cases origin : d.containerOf j with
  | none =>
    simp [origin] at text
    subst before
    exact PublicMethods.one context origin allowed atType headAt flagged read tail
  | some C =>
    simp only [origin,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
      at text
    obtain ⟨args,values,rfl⟩ := text
    have next := repeated context fresh origin headAt (ContainerReader.members values)
      (i := 0) read (fun p hit => ConstructorOrder.member.mpr
        ⟨ty,atType,List.mk_mem_zipIdx_iff_getElem?.mp hit⟩) tail
    split
    · exact .group next
    · exact next

theorem sequence (allowed : Marks d mark) {types : List InductiveType}
    (found : ∀ p ∈ types.zipIdx j, d.types[p.2]? = some p.1)
    {b : T B Γ seqTy} (written : rows src ns mark d (types.zipIdx j) = some b) :
    Aligned hs ctx live ps d j 0 (schedule types j) (θ.inspect b) (θ.read b) := by
  induction types generalizing j b with
  | nil =>
    rw [List.zipIdx_nil,rows] at written
    cases written
    exact .finish _ _
  | cons ty types ih =>
    rw [List.zipIdx_cons] at found written
    rw [rows] at written
    obtain ⟨_,rest,text⟩ := Option.bind_eq_some_iff.mp written
    have next := ih (j := j+1) (fun p hit => found p (List.mem_cons_of_mem _ hit)) rest
    exact one context fresh allowed (j := j) (found _ List.mem_cons_self) text next

theorem complete (allowed : Marks d mark) {b : T B Γ seqTy}
    (written : rows src ns mark d d.types.zipIdx = some b) :
    Aligned hs ctx live ps d 0 0 (ConstructorOrder.table d) (θ.inspect b) (θ.read b) :=
  sequence context fresh allowed (types := d.types) (fun _ mem =>
    List.mk_mem_zipIdx_iff_getElem?.mp mem) written


omit context fresh

def Available (src : Scope B Γ) (ns : Owners Γ) (d : InductDecl) (j : Nat) :=
  ∀ C, d.containerOf j = some C → ∀ e ∈ C.args,
    ∃ t, Spells d (PublishedNames.names d) src ns 0 e t

theorem next_iff (p : InductiveType × Nat) (tail : T B Γ seqTy) :
    (write src ns mark d p tail).isSome = true ↔
      (MemberRendering.row src ns mark p).isSome = true ∧ Available src ns d p.2 := by
  rw [write]
  cases MemberRendering.row src ns mark p with
  | none => simp
  | some f =>
    simp only [Option.bind_eq_bind,Option.bind_some,Option.isSome_some,true_and,Available]
    cases origin : d.containerOf p.2 with
    | none => simp
    | some C =>
      simp only [Option.some.injEq,forall_eq']
      rw [← ContainerReader.many_iff]
      cases ContainerReader.many d (PublishedNames.names d) src ns 0 C.args <;> rfl

theorem present_iff (xs : List (InductiveType × Nat)) :
    (rows src ns mark d xs).isSome = true ↔
      (xs.mapM (MemberRendering.row src ns mark)).isSome = true ∧
        ∀ p ∈ xs, Available src ns d p.2 := by
  induction xs with
  | nil => simp [rows]
  | cons p xs ih =>
    rw [rows,List.forall_mem_cons]
    have rest : (rows src ns mark d xs).isSome = true ↔
        (∀ x ∈ xs, (MemberRendering.row src ns mark x).isSome = true) ∧
        ∀ x ∈ xs, Available src ns d x.2 := by
      simpa only [Option.isSome_iff_exists,List.exists_mapM_eq_some_iff] using ih
    rw [and_comm,Option.isSome_iff_exists (x := (p::xs).mapM (MemberRendering.row src ns mark)),
        List.exists_mapM_eq_some_iff,List.forall_mem_cons]
    simp only [← Option.isSome_iff_exists]
    cases here : rows src ns mark d xs with
    | none =>
      rw [here] at rest
      simp only [Option.bind_eq_bind,Option.bind_none,Option.isSome_none,Bool.false_eq_true] at rest ⊢
      exact ⟨False.elim,fun h => rest.mpr ⟨h.2.2,h.1.2⟩⟩
    | some after =>
      rw [here] at rest
      have pair := rest.mp rfl
      simp only [Option.bind_eq_bind,Option.bind_some,next_iff]
      exact ⟨fun h => ⟨⟨h.2,pair.2⟩,h.1,pair.1⟩,fun h => ⟨h.2.1,h.1.1⟩⟩

theorem total (okScope : d.Scoped) (width : ScopedConstructors.Width src d.nparams)
    (size : ns.length = d.ntypes) :
    (rows src ns mark d d.types.zipIdx).isSome = true ↔
      ∀ j, j < d.ntypes → Available src ns d j := by
  rw [present_iff]
  have ordinary : (MemberRendering.rows src ns mark d).isSome = true :=
    Option.isSome_iff_exists.mpr (MemberRendering.total okScope width size mark)
  refine ⟨?_,fun all => ⟨ordinary,fun p present =>
    all _ (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp present)).1⟩⟩
  intro haveRows j bound
  have within : j < d.types.length := bound
  exact haveRows.2 (d.types[j],j) (List.mk_mem_zipIdx_iff_getElem?.mpr
    (List.getElem?_eq_getElem within))

end NestedMethods
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
