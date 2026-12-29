module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRecursors
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Constructor rows at the end of a public block

Moving a row through both substitutions leaves the constructor
ordinal and the order of its fields unchanged. Empty rows also
advance the family ordinal.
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

namespace PublicMethods

open Elimination (under)
open ContainerInstance (shift)
open UnseenValues (head sortAt)
open ConstructorLookup (ctor stop done flag marker Row tableOfRows emitRow)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open MotiveTable (member ArgsIn Positions)
open RecursorNames (parameters)
open RecursorFacts (fresh motive)
open RecursorViews (Views Related)
open ScopedConstructors (Owners readFields)
open MethodRows (Aligned)
open MethodContext (Entry)
open Determined (Telescope)
open InductiveFiles (Family)
open Mettapedia.Languages.Lean
open Spec.ConstructorOrder (Slot)
open Spec.Revision.ConstructorTelescopes (domains)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {θ : Views B Γ Δ}
    {src : Scope B Γ} {base live : Scope B Δ} {d : InductDecl}
    {hidden : List Lean.Name} {ps : ArgsIn B Δ} {j i : Nat} {v : Var Γ expr}
    {ns : Owners Γ} {ts : Telescope B Γ} {c : Spec.Constructor}
    {hs : Facts Judged B Δ} {ctx : MethodSteps.State B Δ}

structure Fields (hidden : List Lean.Name) (d : InductDecl) : Prop where
  fits : ∀ p ∈ d.ctors, p.2.fields.map Spec.Field.type = domains d 0 p.2.fields
  outside : ∀ p ∈ d.ctors, ∀ f ∈ p.2.fields, FieldViews.External hidden f
  returns : ∀ p ∈ d.ctors, ∀ e ∈ p.2.ret, e.mentions hidden = false

/-- At the end of the formers. Family variables have entries in
both views and the preceding parameters remain in their places.
There are no constructor methods in this input. -/
structure Context (hs : Facts Judged B Δ) (ctx : MethodSteps.State B Δ)
    (θ : Views B Γ Δ) (src : Scope B Γ) (base live : Scope B Δ)
    (ns : Owners Γ) (ps : ArgsIn B Δ) (d : InductDecl) (hidden : List Lean.Name) : Prop where
  relation : Related d hidden θ src base
  owners : FieldViews.OwnersAt d θ base ps 0 ns
  names : PublicRecursors.Named base d ctx.owner
  size : ps.length = d.nparams
  places : Positions base 0 ps
  args : ctx.params = parameters ps
  gap : ScopeShift.Gap base live d.ntypes 0
  freshAt : ∀ j, j < d.ntypes → d.containerOf j = none → fresh (member ctx.owner j) ∈ hs
  types : ∀ j, j < d.ntypes → MethodTargets.HasMotive hs live ctx.owner d d.ntypes j
  flagAt : ctx.flag = RecursorAdmission.marking d
  fields : Fields hidden d

variable (ctxOK : Context hs ctx θ src base live ns ps d hidden)
include ctxOK

theorem withHead (atFamily : ns[j]? = some v) (positioned : ⟨j,i,c⟩ ∈ ConstructorOrder.table d)
    (shown : readFields c.ret src ns c.fields = some ts) {a : T B Δ expr}
    (root : live.write (FieldPrefix.constructor d j c d.ntypes 0) = some a) :
    Entry live ps d j c (θ.inspect (ts.expression v)) (θ.read (ts.expression v)) a := by
  obtain ⟨ty,atType,atCtor⟩ := ConstructorOrder.member.mp positioned
  have found := InductDecl.mem_ctors.mpr ⟨ty,atType,List.mem_of_getElem? atCtor⟩
  exact ⟨found,FieldViews.whole ctxOK.relation ctxOK.owners atFamily
      (ctxOK.fields.fits _ found) (ctxOK.fields.outside _ found) (ctxOK.fields.returns _ found)
      shown ctxOK.gap,root⟩

theorem entry (original : d.containerOf j = none) (atFamily : ns[j]? = some v) (positioned : ⟨j,i,c⟩ ∈ ConstructorOrder.table d)
    (shown : readFields c.ret src ns c.fields = some ts) :
    Entry live ps d j c (θ.inspect (ts.expression v)) (θ.read (ts.expression v))
      (ctx.original (position j) (position i)) :=
  withHead ctxOK atFamily positioned shown
    (PublicRecursors.constructor_at ctxOK.names original positioned
      ctxOK.size ctxOK.places ctxOK.args ctxOK.gap)

def slots (j i : Nat) (cs : List Spec.Constructor) : List Slot :=
  (cs.zipIdx i).map (fun p => ⟨j,p.2,p.1⟩)

theorem row (original : d.containerOf j = none) (atFamily : ns[j]? = some v) {cs : List Spec.Constructor} {ts : List (Telescope B Γ)}
    (render : List.Forall₂ (fun c t => readFields c.ret src ns c.fields = some t) cs ts)
    (positioned : ∀ p ∈ cs.zipIdx i, (⟨j,p.2,p.1⟩ : Slot) ∈ ConstructorOrder.table d)
    {xs : List Slot} {after : T B Γ seqTy}
    (tail : Aligned hs ctx live ps d (j+1) 0 xs (θ.inspect after) (θ.read after)) :
    let syntaxRow := emitRow (ts.map fun t => t.expression v) after
    Aligned hs ctx live ps d j i (slots j i cs ++ xs)
      (θ.inspect syntaxRow) (θ.read syntaxRow) := by
  induction render generalizing i with
  | nil => exact .boundary i tail
  | @cons c t cs ts read _ ih =>
    rw [List.zipIdx_cons] at positioned
    have place := positioned _ List.mem_cons_self
    obtain ⟨ty,atType,_⟩ := ConstructorOrder.member.mp place
    have known : j < d.ntypes := (List.getElem?_eq_some_iff.mp atType).1
    have next := ih (i := i+1) (fun p here => positioned _ (List.mem_cons_of_mem _ here))
    exact Aligned.ordinary (ctxOK.freshAt j known original) (entry ctxOK original atFamily place read) next

theorem at_sort {ty : InductiveType} (atType : d.types[j]? = some ty) (noneLeft : ty.indices = []) :
    ∃ n a x q, motive (member ctx.owner j) (sortAt noSorts n) a x q ∈ hs := by
  have known : j < d.ntypes := (List.getElem?_eq_some_iff.mp atType).1
  obtain ⟨u,t,a,x,q,found,written,_⟩ := ctxOK.types j known
  have nil : RecursorProducts.indices d j = [] := by
    simp [RecursorProducts.indices,InductDecl.indicesOf,atType,noneLeft]
  rw [nil,Spec.Expr.forallTel,Spec.Expr.liftN,Scope.write] at written
  cases Option.some.inj written
  exact ⟨_,a,x,q,found⟩


def Marks (d : InductDecl) (mark : Nat → Option Bool) :=
  ∀ j ty, d.types[j]? = some ty → ∀ b, mark j = some b →
    ty.ctors.length = 1 ∧ ty.indices = [] ∧ (b = true → Block.isRecB d = false)

variable {mark : Nat → Option Bool}

theorem one (original : d.containerOf j = none) (allowed : Marks d mark) {ty : InductiveType} (atType : d.types[j]? = some ty)
    {m : Family B Γ} (atFamily : ns[j]? = some m.head) (flagged : m.marker = mark j)
    (render : List.Forall₂ (fun c t => readFields c.ret src ns c.fields = some t)
      ty.ctors m.constructors)
    {xs : List Slot} {after : T B Γ seqTy}
    (tail : Aligned hs ctx live ps d (j+1) 0 xs (θ.inspect after) (θ.read after)) :
    Aligned hs ctx live ps d j 0 (ConstructorOrder.row j ty.ctors ++ xs)
      (θ.inspect (m.row.write after)) (θ.read (m.row.write after)) := by
  obtain ⟨v,f,ts⟩ := m
  have raw := row ctxOK original atFamily (i := 0) render (fun p hit =>
    ConstructorOrder.member.mpr ⟨ty,atType,List.mk_mem_zipIdx_iff_getElem?.mp hit⟩) tail
  cases f with
  | none => exact raw
  | some b =>
    obtain ⟨len,empty,can⟩ := allowed j ty atType b flagged.symm
    have length : ts.length = 1 := render.length_eq.symm.trans len
    obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp length
    have grant : b = true → ctx.flag = DeclaredFeatures.simpleAt noSorts := by
      intro yes
      rw [ctxOK.flagAt,RecursorAdmission.marking,can yes]
      rfl
    have mot := at_sort ctxOK atType empty
    have ready := Aligned.record (j := j) (xs := ConstructorOrder.row j ty.ctors ++ xs)
      (f := θ.inspect (t.expression v)) (w := θ.read (t.expression v))
      (b := θ.inspect after) (d := θ.read after) b grant mot raw
    cases b <;> exact ready

def schedule (ts : List InductiveType) (j : Nat) :=
  (ts.zipIdx j).flatMap fun p => ConstructorOrder.row p.2 p.1.ctors

theorem sequence (allowed : Marks d mark) {types : List InductiveType}
    {ms : List (Family B Γ)}
    (found : ∀ p ∈ types.zipIdx j, d.types[p.2]? = some p.1)
    (original : ∀ p ∈ types.zipIdx j, d.containerOf p.2 = none)
    (paired : List.Forall₂ (fun p m => ns[p.2]? = some m.head ∧ m.marker = mark p.2 ∧
        List.Forall₂ (fun c t => readFields c.ret src ns c.fields = some t)
          p.1.ctors m.constructors) (types.zipIdx j) ms) :
    Aligned hs ctx live ps d j 0 (schedule types j)
      (θ.inspect (tableOfRows (ms.map Family.row))) (θ.read (tableOfRows (ms.map Family.row))) := by
  induction types generalizing j ms with
  | nil =>
    rw [List.zipIdx_nil] at paired
    cases paired
    exact .finish _ _
  | cons ty types ih =>
    rw [List.zipIdx_cons] at found paired original
    cases paired with
    | cons h remain =>
      have next := ih (j := j+1) (fun p hit => found p (List.mem_cons_of_mem _ hit))
        (fun p hit => original p (List.mem_cons_of_mem _ hit)) remain
      exact one ctxOK (original _ List.mem_cons_self) allowed (j := j) (found _ List.mem_cons_self) h.1 h.2.1 h.2.2 next

theorem complete (plain : d.norig = d.ntypes) (allowed : Marks d mark) {ms : List (Family B Γ)}
    (rows : MemberRendering.rows src ns mark d = some ms) :
    Aligned hs ctx live ps d 0 0 (ConstructorOrder.table d)
      (θ.inspect (tableOfRows (ms.map Family.row))) (θ.read (tableOfRows (ms.map Family.row))) :=
  sequence ctxOK allowed (types := d.types) (fun _ mem =>
    List.mk_mem_zipIdx_iff_getElem?.mp mem) (fun _ mem =>
      d.containerOf_of_lt_norig (by
        rw [plain]
        exact (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)).1))
    (MemberRendering.rows_iff.mp rows)

end PublicMethods
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
