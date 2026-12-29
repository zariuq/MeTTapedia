module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicHeader
public import Mettapedia.Languages.Lean.Spec.Versions.FamilyPositions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Structure permissions at the corresponding family position

An earlier row records its inferred structure shape. A revised row uses
the permission at its own position in the declared feature list. A row
marker concerns the whole record, separately from any projection guard
that must be checked at a particular universe instance.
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

namespace RowPermissions
open Mettapedia.Languages.Lean
open Revision (HeaderStage)
open Revision.Layout (Request)
open FormationSpine (Header)
open HeaderScope (owners)
open InductiveFiles (Family)
open FieldIndices (Scope)
open MemberRendering (rows)
open ScopedConstructors (Width)

variable {B : Frame (Constructor.signature Terms Empty)}
  {Γ Δ : List (Ty H Empty)} {env : Scope B Γ}
  {d : InductDecl} {t : Revision.Theory} {r : Request} {v : Revision}
  {i : Nat} {ty : InductiveType} {f : Features}

/-- The older format leaves this decision to the shape and the elimination
mode. In the revised one a missing flag is a missing input. -/
def choices (r : Request) (i : Nat) : Option Features :=
  match r.explicit with
  | none => r.d.types[i]?.map (EarlierFeatures.marking r.d)
  | some fs => fs[i]?

def marker (r : Request) (i : Nat) : Option Bool := do
  let f ← choices r i
  if f.projections then some f.eta else none

def Granted (v : Revision) (d : InductDecl) (ty : InductiveType) (f : Features) : Prop :=
  match v with
  | .v436 => f = EarlierFeatures.marking d ty
  | .v438 => Features.Permitted d ty f

theorem earlier (shape : Request.Matches .v436 r) (atType : r.d.types[i]? = some ty) :
    choices r i = some (EarlierFeatures.marking r.d ty) := by
  simp [choices,shape.2.1,atType]

theorem declared (shape : Request.Matches .v438 r) (atType : r.d.types[i]? = some ty) :
    ∃ a f, choices r 0 = some a ∧ choices r i = some f ∧
      Features.uniform a f = true ∧ Features.Permitted r.d ty f := by
  obtain ⟨a,more,explicit,valid,_⟩ := shape.2
  obtain ⟨inRange,rfl⟩ := List.getElem?_eq_some_iff.mp atType
  have bound : i < (a :: more).length := by rw [← valid.length]; exact inRange
  have aligned : Features.Aligned r.d a r.d.types (a::more) := valid
  refine ⟨a,(a::more)[i],?_,?_,aligned.get inRange bound⟩
  · simp [choices,explicit]
  · simp only [choices,explicit,List.getElem?_eq_getElem bound]

theorem granted (shape : Request.Matches v r) (atType : r.d.types[i]? = some ty) :
    ∃ f, choices r i = some f ∧ Granted v r.d ty f := by
  cases v with
  | v436 => exact ⟨_,earlier shape atType,rfl⟩
  | v438 =>
    obtain ⟨_,f,_,read,_,allowed⟩ := declared shape atType
    exact ⟨f,read,allowed⟩

theorem Granted.record (ok : Granted v d ty f) (projects : f.projections = true) :
    ty.ctors.length = 1 ∧ ty.indices = [] ∧ f.impredicative = false := by
  cases v with
  | v436 =>
    change f = _ at ok
    rw [ok] at projects ⊢
    obtain ⟨ctors,indices,_⟩ := (EarlierFeatures.record_iff d ty).mp projects
    exact ⟨ctors,indices,Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp projects).2⟩
  | v438 =>
    change Features.Permitted _ _ _ at ok
    simpa using ok.project projects

theorem Granted.expand (ok : Granted v d ty f) (eta : f.eta = true) :
    f.projections = true ∧ Block.isRecB d = false := by
  cases v with
  | v436 =>
    change f = _ at ok
    rw [ok] at eta ⊢
    exact ⟨((Bool.and_eq_true _ _).mp eta).1,
      Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp eta).2⟩
  | v438 => exact Features.Permitted.expand ok eta

/-- A public row can never be silently substituted for a nested member. -/
structure Written (B : Frame (Constructor.signature Terms Empty)) (Γ : List (Ty H Empty)) where
  scope : List (Ty H Empty)
  header : Header B Γ scope
  members : List (Family B scope)

noncomputable def ordinary (env : Scope B Γ) (r : Request) : Option (Written B Γ) := do
  let p ← PublicHeader.render env r.d
  let ms ← rows (HeaderScope.push p.2 env) (owners p.2) (marker r) r.d
  return ⟨_,p.2,ms⟩

variable {w : Written B Γ}

theorem components (encoded : ordinary env r = some w) :
    PublicHeader.render env r.d = some ⟨w.scope,w.header⟩ ∧
    rows (HeaderScope.push w.header env) (owners w.header) (marker r) r.d = some w.members := by
  simp only [ordinary,Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
  obtain ⟨⟨Δ,p⟩,ok,ms,shown,eq⟩ := encoded
  cases eq
  exact ⟨ok,shown⟩

theorem ordinary_iff (stage : HeaderStage t r) (start : Width env 0) :
    (ordinary env r).isSome = true ↔ r.d.norig = r.d.ntypes := by
  obtain ⟨⟨Δ,p⟩,render⟩ := PublicHeader.total stage start
  rw [← PublicHeader.plain_iff stage start render (marker r),Option.isSome_iff_exists]
  unfold ordinary
  rw [render]
  cases h : rows (HeaderScope.push p env) (owners p) (marker r) r.d <;> simp [h]

theorem nested (stage : HeaderStage t r) (start : Width env 0)
    (extra : r.d.norig < r.d.ntypes) : ordinary env r = none := by
  have missing := (ordinary_iff stage start).not.mpr (Nat.ne_of_lt extra)
  cases eq : ordinary env r with
  | none => rfl
  | some _ => exact False.elim (missing (by simp [eq]))

theorem entry (shape : Request.Matches v r) (encoded : ordinary env r = some w)
    (atType : r.d.types[i]? = some ty) :
    ∃ (m : Family B w.scope) (f : Features), w.members[i]? = some m ∧
      (owners w.header)[i]? = some m.head ∧ choices r i = some f ∧ Granted v r.d ty f ∧
      m.marker = (if f.projections then some f.eta else none) ∧
      m.constructors.length = ty.ctors.length := by
  obtain ⟨m,atRow,owner,marked,rest⟩ :=
    MemberRendering.at_position (components encoded).2 atType
  obtain ⟨f,choice,allow⟩ := granted shape atType
  exact ⟨m,f,atRow,owner,choice,allow,by simp [marked,marker,choice],rest.length_eq.symm⟩

theorem structure_iff (shape : Request.Matches v r) (encoded : ordinary env r = some w)
    {m : Family B w.scope} (atType : r.d.types[i]? = some ty)
    (atRow : w.members[i]? = some m) (b : Bool) :
    m.marker = some b ↔
      ∃ f, choices r i = some f ∧ f.projections = true ∧ f.eta = b := by
  obtain ⟨n,f,slot,_,read,_,mark,_⟩ := entry shape encoded atType
  cases Option.some.inj (slot.symm.trans atRow)
  rw [read,mark]
  cases test : f.projections <;> simp [test]

theorem bounded (shape : Request.Matches v r) (encoded : ordinary env r = some w)
    {m : Family B w.scope} (atType : r.d.types[i]? = some ty)
    (atRow : w.members[i]? = some m) {b : Bool} (flag : m.marker = some b) :
    m.constructors.length = 1 ∧ ty.indices = [] ∧
    (b = true → Block.isRecB r.d = false) ∧
    (∀ f, choices r i = some f → f.impredicative = false) := by
  obtain ⟨n,f,slot,_,read,allow,_,arity⟩ := entry shape encoded atType
  cases Option.some.inj (slot.symm.trans atRow)
  obtain ⟨g,found,record,eta⟩ := (structure_iff shape encoded atType slot b).mp flag
  cases Option.some.inj (found.symm.trans read)
  obtain ⟨one,empty,pred⟩ := allow.record record
  exact ⟨arity.trans one,empty,fun yes => (allow.expand (eta.trans yes)).2,
    fun _ other => by cases Option.some.inj (read.symm.trans other); exact pred⟩

theorem no_capture (encoded : ordinary env r = some w) (start : Width env 0)
    (atType : r.d.types[i]? = some ty) {m : Family B w.scope}
    (atRow : w.members[i]? = some m) (j : Nat) :
    (HeaderScope.push w.header env).localAt j ≠ some (.var m.head) := by
  obtain ⟨n,slot,owner,_⟩ := MemberRendering.at_position (components encoded).2 atType
  cases Option.some.inj (slot.symm.trans atRow)
  exact HeaderScope.cannot_capture w.header start (List.mem_of_getElem? owner) j

section Publication

variable {policy : AxiomPolicy} {u : Revision.Theory} {m : Family B w.scope}
  (checked : Revision.Family policy t r) (previous : t.Valid)
  (start : Width env 0) (encoded : ordinary env r = some w)
  (atType : r.d.types[i]? = some ty) (atRow : w.members[i]? = some m)
  (growth : Revision.Grows (Revision.addFamily t r) u)

include checked previous start encoded atType atRow growth

/-- After publication and any subsequent growth, both positive and
negative structure choices agree at the name and the position. -/
theorem named :
    ∃ f, u.index ty.name = some f ∧ Features.Permitted r.d ty f ∧
      (∀ test, u.allow test ty.name = test f) ∧
      m.marker = (if f.projections then some f.eta else none) := by
  obtain ⟨row,f,hit,_,read,grant,mark,_⟩ := entry checked.shape encoded atType
  cases Option.some.inj (hit.symm.trans atRow)
  have size := (ordinary_iff (HeaderStage.ofCurrent checked previous) start).mp
    (Option.isSome_iff_exists.mpr ⟨_,encoded⟩)
  have published : i < r.d.norig := by
    rw [size]
    exact (List.getElem?_eq_some_iff.mp atType).1
  obtain ⟨a,rest,explicit,_⟩ := checked.shape.2
  rw [choices,explicit] at read
  have installed := growth.features
    (Revision.FamilyPositions.installed checked explicit atType published read)
  have current : u.revision = .v438 := growth.revision.symm.trans previous.revision
  refine ⟨f,installed,grant,fun test => ?_,mark⟩
  rw [Revision.Theory.allow,current,installed]
  rfl

theorem projection :
    m.marker.isSome = u.allow Features.projections ty.name := by
  obtain ⟨f,_,_,observe,mark⟩ := named checked previous start encoded atType atRow growth
  rw [mark,observe]
  split <;> simp_all only [Bool.not_eq_true, Option.isSome_none, Option.isSome_some]

theorem expansion :
    m.marker = some true ↔ u.allow Features.eta ty.name = true := by
  obtain ⟨f,_,allow,observe,mark⟩ := named checked previous start encoded atType atRow growth
  rw [mark,observe]
  by_cases permitted : f.projections = true
  · simp [permitted]
  · have no : f.eta ≠ true := fun eta => permitted (allow.expand eta).1
    simp [permitted,no]

theorem fields {b : Bool} (flag : m.marker = some b)
    {ctor : Spec.Constructor} (member : ctor ∈ ty.ctors)
    {field : Spec.Field} (present : field ∈ ctor.fields) (us : List VLevel) :
    u.fieldGuard (ty.level.inst us) (field.level.inst us) := by
  obtain ⟨f,_,allow,_,mark⟩ := named checked previous start encoded atType atRow growth
  rw [mark] at flag
  split at flag
  next yes =>
    have current : u.revision = .v438 := growth.revision.symm.trans previous.revision
    rw [Revision.Theory.fieldGuard,current]
    exact allow.field_stable yes member present us
  · contradiction

end Publication

end RowPermissions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
