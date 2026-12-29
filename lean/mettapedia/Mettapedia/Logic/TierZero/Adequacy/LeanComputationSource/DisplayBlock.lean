module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicOpening
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The displayed declaration has the same source block

Changing the binder type of a recursive field preserves the
syntax in which that field is written using a local family variable.
This includes the scope checks on the two field types.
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

namespace DisplayBlock

open Elimination (under)
open UnseenValues (head)
open FamilyIndices (outside)
open FieldIndices (Scope)
open ScopedConstructors (Owners Width domain readFields liftOwners write_iff)
open FormationSpine (Header)
open MemberRendering (rows row)
open Mettapedia.Languages.Lean
open Spec.Revision.CanonicalRecursion (display family fields)
open Spec.Revision.ConstructorTelescopes (canonical)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {src : Scope B Γ} {d : InductDecl}
    {f : Spec.Field} {fs : List Spec.Field} {k : Nat}
    {ns : Owners Γ} {c : Spec.Constructor} {j : Nat}

/-- The recursive presentation has no effect on a parameter
or the arity of a type former. -/
theorem type_names (d : InductDecl) (src : Scope B Γ) (ts : List InductiveType) :
    PublicHeader.formers src (ts.map (family d)) = PublicHeader.formers src ts := by
  induction ts generalizing Γ with
  | nil => rfl
  | cons ty ts ih =>
    rw [List.map_cons,PublicHeader.formers,PublicHeader.formers,ih]
    rfl

theorem parameters (d : InductDecl) (src : Scope B Γ) (args : List Spec.Expr)
    (ts : List InductiveType) :
    PublicHeader.write src args (ts.map (family d)) = PublicHeader.write src args ts := by
  induction args generalizing Γ with
  | nil => exact type_names _ _ _
  | cons a args ih => rw [PublicHeader.write,PublicHeader.write,ih]

theorem header (d : InductDecl) (src : Scope B Γ) :
    PublicHeader.render src (display d) = PublicHeader.render src d := by
  rw [PublicHeader.render,Revision.CanonicalRecursion.norig]
  change PublicHeader.write src d.params ((d.types.map (family d)).take d.norig) = _
  rw [← List.map_take,parameters]
  rfl

theorem same_field (valid : d.Scoped) (width : Width src (d.nparams + k))
    (ok : d.FieldScoped (d.nparams + k) f) (ns : Owners Γ) :
    domain src ns {f with type := canonical d k f} = domain src ns f := by
  obtain ⟨prior,left⟩ := Option.isSome_iff_exists.mp ((write_iff width _).mpr ok.1)
  have h := (Revision.CanonicalRecursion.field_scoped valid ok).1
  obtain ⟨next,right⟩ := Option.isSome_iff_exists.mp ((write_iff width _).mpr h)
  cases how : f.kind with
  | nonrecursive =>
    have same : canonical d k f = f.type := by rw [canonical,how]
    rw [same,← how]
  | recursive xs j is =>
    unfold domain
    simp only [right,left,how]
    rfl

theorem telescope (valid : d.Scoped) (width : Width src (d.nparams + k))
    (ok : d.FieldsScoped (d.nparams + k) fs) (ns : Owners Γ) (is : List Spec.Expr) :
    readFields is src ns (fields d k fs) = readFields is src ns fs := by
  induction fs generalizing k Γ with
  | nil => rfl
  | cons f fs ih =>
    rw [InductDecl.FieldsScoped] at ok
    rw [fields,readFields,readFields,same_field valid width ok.1,
      ih (k := k+1) width.push ok.2]

theorem map_same {A X Y : Type} (ls : List A) (f : A → X)
    (read : X → Option Y) (before : A → Option Y)
    (same : ∀ a ∈ ls, read (f a) = before a) :
    (ls.map f).mapM read = ls.mapM before := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,same a List.mem_cons_self,
      ih (fun x m => same x (List.mem_cons_of_mem _ m))]

theorem constructors (valid : d.Scoped) (width : Width src d.nparams)
    (ns : Owners Γ) (mark : Nat → Option Bool) :
    rows src ns mark (display d) = rows src ns mark d := by
  unfold rows
  change ((d.types.map (family d)).zipIdx.mapM _) = _
  rw [List.zipIdx_map]
  apply map_same
  rintro ⟨ty,i⟩ found
  have atType := List.mk_mem_zipIdx_iff_getElem?.mp found
  have all : ((family d ty).ctors.mapM (MemberRendering.ctor src ns)) =
      ty.ctors.mapM (MemberRendering.ctor src ns) := by
    apply map_same
    intro c occurs
    have inBlock := InductDecl.mem_ctors.mpr ⟨ty,atType,occurs⟩
    exact telescope (k := 0) valid width (valid.fields _ inBlock) ns c.ret
  change row src ns mark (family d ty,i) = _
  unfold row
  simp only [all]


open Revision (HeaderStage)
open Revision.Layout (Request)

variable {hidden : List Lean.Name} {r : Request} {v : Revision} {theory : Revision.Theory}
    {w : RowPermissions.Written B Γ}

/-- The constants treated as external may differ between libraries.
In particular, ordinary fields must already have been presented
with the external representative of their domain. -/
structure External (hidden : List Lean.Name) (d : InductDecl) : Prop where
  parameters : ∀ a ∈ d.params, a.mentions hidden = false
  indices : ∀ t ∈ d.types, (ProductFormation.signature t).mentions hidden = false
  field : ∀ p ∈ d.ctors, ∀ f ∈ p.2.fields, FieldViews.External hidden f
  returns : ∀ p ∈ d.ctors, ∀ e ∈ p.2.ret, e.mentions hidden = false

theorem external_fields (d : InductDecl) (k : Nat) (fs : List Spec.Field)
    (all : ∀ f ∈ fs, FieldViews.External hidden f) :
    ∀ f ∈ fields d k fs, FieldViews.External hidden f := by
  induction fs generalizing k with
  | nil => simp [fields]
  | cons f fs ih =>
    rw [fields,List.forall_mem_cons]
    refine ⟨?_,ih _ (fun x mem => all x (List.mem_cons_of_mem _ mem))⟩
    have old := all f List.mem_cons_self
    unfold FieldViews.External at old ⊢
    cases how : f.kind <;> simpa [how,canonical] using old

theorem typed (free : External hidden d) : PublicMethods.Fields hidden (display d) where
  fits := by
    rintro ⟨j,c⟩ present
    exact Revision.CanonicalRecursion.at_fields d j c present
  outside := by
    intro p h
    rw [Revision.CanonicalRecursion.constructors] at h
    obtain ⟨prior,mem,rfl⟩ := List.mem_map.mp h
    exact external_fields d 0 _ (free.field _ mem)
  returns := by
    intro p h
    rw [Revision.CanonicalRecursion.constructors] at h
    obtain ⟨prior,mem,rfl⟩ := List.mem_map.mp h
    exact free.returns prior mem

theorem permissions (shape : Request.Matches v r) :
    PublicMethods.Marks (display r.d) (RowPermissions.marker r) := by
  intro i ty atType b mark
  rw [display,List.getElem?_map] at atType
  obtain ⟨original,index,rfl⟩ := Option.map_eq_some_iff.mp atType
  obtain ⟨features,chosen,valid⟩ := RowPermissions.granted shape index
  rw [RowPermissions.marker,chosen] at mark
  cases h : features.projections <;> simp [h] at mark
  obtain ⟨single,noIndices,_⟩ := valid.record h
  refine ⟨?_,noIndices,?_⟩
  · simp [family,single]
  · intro yes
    rw [Revision.CanonicalRecursion.recursion]
    exact (valid.expand (mark.trans yes)).2

theorem data (stage : HeaderStage theory r) (shape : Request.Matches v r)
    (width : Width src 0) (free : External hidden r.d)
    (written : RowPermissions.ordinary src r = some w) :
    PublicOpening.Data hidden (RowPermissions.marker r) (display r.d) where
  plain := by
    rw [Revision.CanonicalRecursion.norig,Revision.CanonicalRecursion.ntypes]
    exact (RowPermissions.ordinary_iff stage width).mp (Option.isSome_iff_exists.mpr ⟨_,written⟩)
  parameters := free.parameters
  signatures := by
    intro t h
    obtain ⟨prior,mem,rfl⟩ := List.mem_map.mp h
    exact free.indices prior mem
  fields := typed free
  permissions := permissions shape

theorem read (stage : HeaderStage theory r) (width : Width src 0)
    (written : RowPermissions.ordinary src r = some w) :
    PublicHeader.render src (display r.d) = some ⟨w.scope,w.header⟩ ∧
    rows (HeaderScope.push w.header src) (HeaderScope.owners w.header)
      (RowPermissions.marker r) (display r.d) = some w.members := by
  obtain ⟨h,ms⟩ := RowPermissions.components written
  have scope := HeaderScope.width w.header width
  rw [Nat.zero_add,(PublicHeader.size h).1] at scope
  rw [header,constructors stage.scope scope]
  exact ⟨h,ms⟩


/-- The interface between the outer file and the newly opened
name. Its fields specify how to read symbols and levels. There
are no derivation premises in this interface. -/
structure Environment (src : Scope B Γ) (env : Scope B (head :: Γ))
    (d : InductDecl) (hidden : List Lean.Name) : Prop where
  width : Width src 0
  transfer : RecursorSubstitution.Transfer d hidden RecursorViews.opening.right src env
  names : PublicRecursors.Named env d (.var .zero)
  atZero : env.universeAt (RecursorProducts.destination d) = zeroAt noSorts
  recursor : ∀ i, i < d.ntypes →
    env.constantAt (d.recNameOf i) (VLevel.params d.recUvars) =
      InductiveAdmission.recursorAt noSorts (MotiveTable.member (.var .zero) i) (zeroAt noSorts)

variable {env : Scope B (head :: Γ)}

theorem Environment.closed (ok : Environment src env d hidden) : Width env 0 := by
  intro i
  rw [← ok.transfer.localAt,Option.isSome_map,ok.width]

theorem Environment.signature (ok : Environment src env d hidden) (valid : d.Scoped) :
    RecursorOpening.Signature env (display d) (.var .zero) (zeroAt noSorts) := by
  refine ⟨Revision.CanonicalRecursion.scope valid,ok.closed,?_,?_⟩
  · rw [RecursorProducts.destination,Revision.CanonicalRecursion.elimination]
    exact ok.atZero
  · intro j found
    rw [Revision.CanonicalRecursion.ntypes] at found
    rw [Revision.CanonicalRecursion.recursor,InductDecl.recUvars,Revision.CanonicalRecursion.elimination]
    exact ok.recursor j found

theorem Environment.visible (ok : Environment src env d hidden) :
    RecursorSubstitution.Transfer (display d) hidden RecursorViews.opening.right src env := by
  refine ⟨ok.transfer.localAt,?_,?_,ok.transfer.record,ok.transfer.literal⟩
  · intro u; rw [Revision.CanonicalRecursion.levels]; exact ok.transfer.levelAt _
  · intro c us legal; rw [Revision.CanonicalRecursion.levels]; exact ok.transfer.constant _ _ legal

theorem Environment.named (ok : Environment src env d hidden) :
    PublicRecursors.Named env (display d) (.var .zero) := by
  have same : PublicRecursors.levels (display d) = PublicRecursors.levels d := by
    rw [PublicRecursors.levels,Revision.CanonicalRecursion.levels]
    rfl
  constructor
  · intro i known plain
    rw [Revision.CanonicalRecursion.ntypes] at known
    rw [Revision.CanonicalRecursion.container] at plain
    rw [same,Revision.CanonicalRecursion.typeName]
    exact ok.names.type i known plain
  · intro j i c hit plain
    rw [Revision.CanonicalRecursion.container] at plain
    obtain ⟨ty,atType,atCtor⟩ := ConstructorOrder.member.mp hit
    rw [display,List.getElem?_map] at atType
    obtain ⟨t,here,rfl⟩ := Option.map_eq_some_iff.mp atType
    rw [family,List.getElem?_map] at atCtor
    obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp atCtor
    rw [same]
    exact ok.names.ctor j i old (ConstructorOrder.member.mpr ⟨t,here,found⟩) plain

theorem flag (d : InductDecl) :
    RecursorAdmission.marking (B := B) (Γ := Γ) (display d) =
      RecursorAdmission.marking d := by
  rw [RecursorAdmission.marking,Revision.CanonicalRecursion.recursion]
  rfl

theorem sufficient (stage : HeaderStage theory r) (shape : Request.Matches v r)
    (outside : External hidden r.d) (ok : Environment src env r.d hidden)
    (written : RowPermissions.ordinary src r = some w) {hyp : Facts Judged B Γ}
    (fresh : RecursorOpening.Fresh (FamilyFormation.below head hyp)) :
    RecursorParameters.Aligned (display r.d) (FamilyFormation.below head hyp)
      (RecursorOpening.initialState (RecursorAdmission.marking r.d)) env [] 0
      (InductiveAdmission.shift (InductiveAdmission.shift (PublicOpening.body w.header w.members)))
      (InductiveAdmission.shift (PublicOpening.body w.header w.members)) := by
  obtain ⟨initial,all⟩ := read stage ok.width written
  have reached := PublicOpening.aligned (data stage shape ok.width outside written)
    (ok.signature stage.scope) ok.named ok.visible fresh initial all
  rw [flag] at reached
  exact reached

open Files (Names Issued)
open Ordinary (context params)
open InductiveAdmission (declaration)
open RecursorAdmission (marking)
open DeclarationOrder (Allows Library)
open Articles (Policy)
open UnseenValues (forAll)

section
variable {N : Type} {n : Nat} {old : Library N} {p : Policy}
    {src : Scope (Names N) (params n)} {env : Scope (Names N) (head :: params n)}
    {w : RowPermissions.Written (Names N) (params n)}
    {l : T (Names N) (params n) level} {e : T (Names N) (params n) elimination}

theorem resolved (stage : HeaderStage theory r) (shape : Request.Matches v r)
    (outside : External hidden r.d) (ok : Environment src env r.d hidden)
    (written : RowPermissions.ordinary src r = some w) :
    RecursorAdmission.Inputs (display r.d) (marking (display r.d)) env
      (InductiveFiles.body w.header w.members) := by
  obtain ⟨_,valid⟩ := stage.formed
  refine ⟨ok.signature stage.scope,?_,?_⟩
  · rw [Revision.CanonicalRecursion.ntypes]
    exact Nat.lt_of_lt_of_le valid.1 r.d.norig_le_ntypes
  · rw [flag]
    exact sufficient stage shape outside ok written (RecursorAdmission.fresh _ _)

theorem admission (C : GuardedPremises.Interpretation (Names N))
    (stage : HeaderStage theory r) (shape : Request.Matches v r)
    (outside : External hidden r.d) (ok : Environment src env r.d hidden)
    (written : RowPermissions.ordinary src r = some w) :
    let b := InductiveFiles.body w.header w.members
    Allows C p old (forAll n (declaration l e (marking r.d) b)) ↔
      From (Issued old) ⟨params n,context N n,BlockFormation.formed l e b⟩ ∧
      From (Issued old) ⟨params n,context N n,Elimination.ask l b e⟩ := by
  have result := RecursorAdmission.standard (p := p) (old := old) (l := l) (e := e) C
    (resolved stage shape outside ok written)
  rw [flag] at result
  exact result

end

end DisplayBlock
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
