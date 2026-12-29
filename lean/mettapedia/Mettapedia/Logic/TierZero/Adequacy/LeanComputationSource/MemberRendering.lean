module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldRepresentatives
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InductiveFiles
public import Batteries.Data.List.Lemmas
public import Mathlib.Data.List.Forall2
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderScope
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Ordered constructor rows of a verified declaration

Each type former, including auxiliary families and empty types, occupies
one row. Its head comes from the registry of family binders. Fields and
result indices use the context of that occurrence.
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

namespace MemberRendering
open Mettapedia.Languages.Lean
open FieldIndices (Scope Indexed)
open ScopedConstructors (Owners Width readFields)
open Determined (Telescope)
open InductiveFiles (Family)
open FieldRepresentatives (Represents)
open Revision.ConstructorTelescopes (domains)

variable {B : Frame (Constructor.signature Terms Empty)}
  {Γ : List (Ty H Empty)} {env : Scope B Γ} {ns : Owners Γ}
  {mark : Nat → Option Bool} {d : InductDecl}

noncomputable section

/-- A traversal in export order. In particular an empty type still
occupies one position in the table of families. -/
def ctor (env : Scope B Γ) (ns : Owners Γ) (c : Spec.Constructor) :=
  readFields c.ret env ns c.fields

def row (env : Scope B Γ) (ns : Owners Γ) (mark : Nat → Option Bool)
    (p : InductiveType × Nat) : Option (Family B Γ) := do
  let x ← ns[p.2]?
  let ts ← p.1.ctors.mapM (ctor env ns)
  return ⟨x,mark p.2,ts⟩

def rows (env : Scope B Γ) (ns : Owners Γ) (mark : Nat → Option Bool)
    (d : InductDecl) : Option (List (Family B Γ)) :=
  d.types.zipIdx.mapM (row env ns mark)

end

theorem row_iff {p : InductiveType × Nat} {f : Family B Γ} :
    row env ns mark p = some f ↔
      ns[p.2]? = some f.head ∧ f.marker = mark p.2 ∧
      List.Forall₂ (fun c ts => readFields c.ret env ns c.fields = some ts)
        p.1.ctors f.constructors := by
  cases f with
  | mk x m ts =>
    change _ ↔ ns[p.2]? = some x ∧ m = mark p.2 ∧
      List.Forall₂ (fun c t => ctor env ns c = some t) p.1.ctors ts
    rw [← List.mapM_eq_some_iff_forall₂]
    cases first : ns[p.2]? <;> cases rest : p.1.ctors.mapM (ctor env ns) <;>
      simp [row,first,rest,eq_comm]

theorem rows_iff {fs : List (Family B Γ)} :
    rows env ns mark d = some fs ↔
      List.Forall₂ (fun p f => ns[p.2]? = some f.head ∧ f.marker = mark p.2 ∧
        List.Forall₂ (fun c ts => readFields c.ret env ns c.fields = some ts)
          p.1.ctors f.constructors) d.types.zipIdx fs := by
  simp only [rows,List.mapM_eq_some_iff_forall₂,row_iff]

theorem total (bound : d.Scoped) (width : Width env d.nparams)
    (size : ns.length = d.ntypes) (mark : Nat → Option Bool) :
    ∃ fs, rows env ns mark d = some fs := by
  refine List.exists_mapM_eq_some_iff.mpr ?_
  rintro ⟨ty,i⟩ mem
  have item := List.mk_mem_zipIdx_iff_getElem?.mp mem
  have h : i < ns.length := by
    rw [size]
    exact (List.getElem?_eq_some_iff.mp item).1
  obtain ⟨ts,ok⟩ : ∃ ts, ty.ctors.mapM (ctor env ns) = some ts := by
    exact List.exists_mapM_eq_some_iff.mpr fun c m =>
      ScopedConstructors.covered d bound width ns size
        (InductDecl.mem_ctors.mpr ⟨ty,item,m⟩)
  exact ⟨⟨ns[i],mark i,ts⟩,row_iff.mpr
    ⟨List.getElem?_eq_getElem h,rfl,List.mapM_eq_some_iff_forall₂.mp ok⟩⟩

theorem length {fs : List (Family B Γ)} (ok : rows env ns mark d = some fs) :
    fs.length = d.ntypes := by
  simpa only [List.length_zipIdx,InductDecl.ntypes] using (rows_iff.mp ok).length_eq.symm

theorem at_position {fs : List (Family B Γ)} (ok : rows env ns mark d = some fs)
    {i : Nat} {ty : InductiveType} (input : d.types[i]? = some ty) :
    ∃ f, fs[i]? = some f ∧ ns[i]? = some f.head ∧ f.marker = mark i ∧
      List.Forall₂ (fun c ts => readFields c.ret env ns c.fields = some ts)
        ty.ctors f.constructors := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp input
  have hj : i < fs.length := by rw [length ok]; exact hi
  have hk : i < d.types.zipIdx.length := by simpa
  refine ⟨fs[i],List.getElem?_eq_getElem hj,?_⟩
  simpa [List.getElem_zipIdx] using (rows_iff.mp ok).get hk hj


open Revision (HeaderStage)
open Revision.ConstructorTelescopes (displayed public_type auxiliary_type)
open HeaderScope (owners parameters)
open FormationSpine (Header)

variable {Δ : List (Ty H Empty)} {fs : List (Family B Γ)}
  {t : Revision.Theory} {r : Revision.Layout.Request} {i j : Nat}
  {ty : InductiveType} {c : Spec.Constructor} {f : Family B Γ}
  {ts : Telescope B Γ}

theorem complete (stage : HeaderStage t r) (p : Header B Δ Γ) {start : Scope B Δ}
    (empty : Width start 0) (arity : parameters p = r.d.nparams)
    (count : (owners p).length = r.d.ntypes) (mark : Nat → Option Bool) :
    ∃ ms, rows (HeaderScope.push p start) (owners p) mark r.d = some ms ∧
      ms.length = r.d.ntypes := by
  have full : Width (HeaderScope.push p start) r.d.nparams := by
    simpa only [Nat.zero_add,arity] using HeaderScope.width p empty
  obtain ⟨ms,ok⟩ := total stage.scope full count mark
  exact ⟨ms,ok,length ok⟩

/-- This records the actual public signature or the application of
the earlier constructor in an auxiliary row. -/
def Restored (t : Revision.Theory) (r : Revision.Layout.Request) (i : Nat)
    (c : Spec.Constructor) : Prop :=
  match r.d.containerOf i with
  | none => ∃ v, Revision.Derives t r.d.uvars r.safety [] (r.d.ctorType i c)
      (Spec.Expr.forallTel r.d.params (displayed r.d i c)) (.sort v)
  | some _ => Revision.familyJ t r.safety r.d.uvars r.d.params.reverse
      (r.d.ctorApp i c 0 []) (r.d.ctorApp i c 0 []) (displayed r.d i c)

theorem aligned (ok : rows env ns mark d = some fs)
    (input : d.types[i]? = some ty) (out : fs[i]? = some f)
    (source : ty.ctors[j]? = some c) (result : f.constructors[j]? = some ts) :
    ns[i]? = some f.head ∧ f.marker = mark i ∧
      readFields c.ret env ns c.fields = some ts := by
  obtain ⟨_,found,head,marker,all⟩ := at_position ok input
  obtain rfl := Option.some.inj (out.symm.trans found)
  obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp source
  obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp result
  exact ⟨head,marker,all.get a b⟩

theorem at_constructor (ok : rows env ns mark d = some fs)
    (input : d.types[i]? = some ty) (source : ty.ctors[j]? = some c) :
    ∃ f ts, fs[i]? = some f ∧ f.constructors[j]? = some ts := by
  obtain ⟨row,pos,_,_,all⟩ := at_position ok input
  have h : j < row.constructors.length := by
    rw [← all.length_eq]
    exact (List.getElem?_eq_some_iff.mp source).1
  exact ⟨_,row.constructors[j],pos,List.getElem?_eq_getElem h⟩

theorem reflect_position (ok : rows env ns mark d = some fs)
    (out : fs[i]? = some f) (result : f.constructors[j]? = some ts) :
    ∃ ty c, d.types[i]? = some ty ∧ ty.ctors[j]? = some c := by
  have h : i < d.types.length := by
    have := (List.getElem?_eq_some_iff.mp out).1
    rwa [length ok,InductDecl.ntypes] at this
  have inp := List.getElem?_eq_getElem h
  obtain ⟨_,found,_,_,all⟩ := at_position ok inp
  obtain rfl := Option.some.inj (out.symm.trans found)
  have hc : j < d.types[i].ctors.length := by
    rw [all.length_eq]
    exact (List.getElem?_eq_some_iff.mp result).1
  exact ⟨_,_,inp,List.getElem?_eq_getElem hc⟩

/-- At each occurrence the higher-order telescope represents the
correct restored domain and has exactly the written result indices.
The comparison uses only the type formers in the header theory. -/
theorem restored (stage : HeaderStage t r) (ok : rows env ns mark r.d = some fs)
    (input : r.d.types[i]? = some ty) (out : fs[i]? = some f)
    (source : ty.ctors[j]? = some c) (result : f.constructors[j]? = some ts) :
    ns[i]? = some f.head ∧ f.marker = mark i ∧ Indexed c.ret env c.fields ts ∧
    Represents r.d 0 env ns (displayed r.d i c) (ts.expression f.head) ∧ Restored t r i c := by
  obtain ⟨head,flag,read⟩ := aligned ok input out source result
  refine ⟨head,flag,ScopedConstructors.indexed read,?_,?_⟩
  · simpa only [Nat.zero_add,displayed] using
      FieldRepresentatives.telescope r.d 0 head read
  · have member := List.mem_of_getElem? source
    unfold Restored
    split
    · exact public_type stage input member ‹_›
    · exact auxiliary_type stage input member ‹_›


open ConstructorFields (Obligations Local)
open FormationSpine (enter)
open FieldFormation (among)

/-- Interpret every row directly at its declaration position. The
positive owner condition in the authored constructor judgment follows
from the actual header and does not have to be requested of the caller. -/
theorem obligations (p : Header B Δ Γ) {hs : Facts Judged B Δ}
    (locals : ∀ a ∈ hs, Local a)
    (ok : rows env (owners p) mark d = some fs)
    (A : ClosedJudgment Judged B → Prop) (l : T B Γ level) (e : T B Γ elimination) :
    (∀ m ∈ fs, m.Checks A (enter p hs) l e) ↔
    ∀ (i : Nat) (ty : InductiveType), d.types[i]? = some ty →
      ((mark i).isSome → From A ⟨Γ,enter p hs,EliminationTags.ask .bounded e⟩) ∧
      ∀ (j : Nat) (c : Spec.Constructor), ty.ctors[j]? = some c → ∃ x ts,
        (owners p)[i]? = some x ∧ readFields c.ret env (owners p) c.fields = some ts ∧
        Obligations A (enter p hs) x l e ts := by
  constructor
  · intro all i ty position
    obtain ⟨f,atRow,head,marker,eq⟩ := at_position ok position
    have checks := all f (List.mem_of_getElem? atRow)
    refine ⟨marker ▸ checks.1,?_⟩
    intro j c source
    obtain ⟨g,ts,pos,here⟩ := at_constructor ok position source
    obtain rfl := Option.some.inj (pos.symm.trans atRow)
    have read := aligned ok position pos source here
    exact ⟨_,_,head,read.2.2,(checks.2 ts (List.mem_of_getElem? here)).2⟩
  · intro all f m
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp m
    have bound : i < d.types.length := by
      have := (List.getElem?_eq_some_iff.mp atRow).1
      rwa [length ok,InductDecl.ntypes] at this
    have position := List.getElem?_eq_getElem bound
    obtain ⟨g,pos,head,marker,columns⟩ := at_position ok position
    obtain rfl := Option.some.inj (pos.symm.trans atRow)
    have checks := all _ _ position
    refine ⟨by rw [marker]; exact checks.1,?_⟩
    intro ts mem
    obtain ⟨j,result⟩ := List.mem_iff_getElem?.mp mem
    have col : j < d.types[i].ctors.length := by
      rw [columns.length_eq]
      exact (List.getElem?_eq_some_iff.mp result).1
    have source := List.getElem?_eq_getElem col
    obtain ⟨x,seen,whereIs,read,valid⟩ := checks.2 _ _ source
    have computed := aligned ok position pos source result
    obtain rfl := Option.some.inj (whereIs.symm.trans head)
    obtain rfl := Option.some.inj (read.symm.trans computed.2.2)
    exact ⟨HeaderScope.listed p locals _ (List.mem_of_getElem? head),valid⟩

end MemberRendering
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
