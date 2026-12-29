module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PageLevels
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a public constructor row in the presence of nested auxiliaries

The markers and telescope order of the public rows are determined
by the original declarations. Extra syntax for copied constructors
is kept in the unexamined suffix.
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

namespace RecordTable

open ConstructorLookup (Row seqTy flag marker emitRow ctor stop)
open RecordOpening (rowsBefore)
open RecursorSubstitution (Map)
open ScopedConstructors (Owners readFields)
open InductiveFiles (Family)
open Determined (Telescope)
open Spec (InductDecl InductiveType)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope B Γ} {ns : Owners Γ} {mark : Nat → Option Bool}
    {rows : List (Row B Δ)} {j : Nat} {ty : InductiveType}
    {s : T B Γ seqTy} (σ : Map B Γ Δ)

noncomputable def image (row : Row B Γ) : Row B Δ :=
  ⟨row.permission,row.fields.map (fun x => RecursorSubstitution.apply σ x)⟩

theorem emit (xs : List (T B Γ expr)) (rest : T B Γ seqTy) :
    RecursorSubstitution.apply σ (emitRow xs rest) =
      emitRow (xs.map (fun x => RecursorSubstitution.apply σ x))
        (RecursorSubstitution.apply σ rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (ctor (RecursorSubstitution.apply σ x)) ih

theorem write (r : Row B Γ) (rest : T B Γ seqTy) :
    RecursorSubstitution.apply σ (r.write rest) =
      (image σ r).write (RecursorSubstitution.apply σ rest) := by
  cases r with
  | mk opt xs =>
    cases opt with
    | none => exact emit σ xs rest
    | some bit =>
      cases bit
      · exact congrArg (marker (flag false)) (emit σ xs rest)
      · exact congrArg (marker (flag true)) (emit σ xs rest)

/-- A source row and its opened constructor telescopes. -/
def Linked (src : Scope B Γ) (ns : Owners Γ) (mark : Nat → Option Bool)
    (p : InductiveType × Nat) (r : Row B Δ) :=
  ∃ f, MemberRendering.row src ns mark p = some f ∧ image σ f.row = r

/-- At the public boundary no traversal into a subsequent copied
group is needed. The remainder is returned as a single term. -/
theorem portion (d : InductDecl) (ts : List InductiveType)
    (supplied : NestedMethods.rows src ns mark d (ts.zipIdx j) = some s)
    (k : Nat) (within : j + k ≤ d.norig) :
    ∃ rs tail, List.Forall₂ (Linked σ src ns mark) ((ts.take k).zipIdx j) rs ∧
      RecursorSubstitution.apply σ s = rowsBefore rs tail := by
  induction ts generalizing j k s with
  | nil => rw [List.take_nil]; exact ⟨[],_,.nil,rfl⟩
  | cons ty ts ih =>
    cases k with
    | zero => exact ⟨[],_,.nil,rfl⟩
    | succ k =>
      rw [List.zipIdx_cons,NestedMethods.rows] at supplied
      obtain ⟨rest,next,row⟩ := Option.bind_eq_some_iff.mp supplied
      rw [NestedMethods.write] at row
      obtain ⟨f,found,text⟩ := Option.bind_eq_some_iff.mp row
      have plain := d.containerOf_of_lt_norig (d := j) (by omega)
      simp [plain] at text
      subst s
      obtain ⟨rs,tail,ok,eq⟩ := ih next k (by omega)
      rw [List.take_succ_cons,List.zipIdx_cons]
      refine ⟨image σ f.row :: rs,tail,.cons ⟨_,found,rfl⟩ ok,?_⟩
      rw [write,eq]
      rfl

theorem public_rows (supplied : NestedMethods.rows src ns mark d d.types.zipIdx = some s) :
    ∃ rs tail, List.Forall₂ (Linked σ src ns mark) (d.types.take d.norig).zipIdx rs ∧
      RecursorSubstitution.apply σ s = rowsBefore rs tail :=
  portion σ d _ supplied _ (by simp)

theorem at_position {r : Row B Δ}
    (ordered : List.Forall₂ (Linked σ src ns mark) (d.types.take d.norig).zipIdx rows)
    (member : d.types[j]? = some ty) (hit : rows[j]? = some r) :
    Linked σ src ns mark (ty,j) r := by
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp member
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have pos : j < (d.types.take d.norig).zipIdx.length := by
    rw [ordered.length_eq]; exact inside
  simpa [List.getElem_zipIdx] using ordered.get pos inside

theorem single {c : Spec.Constructor}
    (ordered : List.Forall₂ (Linked σ src ns mark) (d.types.take d.norig).zipIdx rows)
    (h : j < d.norig) (member : d.types[j]? = some ty) (sole : ty.ctors = [c]) :
    ∃ x ts, ns[j]? = some x ∧ readFields c.ret src ns c.fields = some ts ∧
      rows[j]? = some ⟨mark j,[RecursorSubstitution.apply σ (ts.expression x)]⟩ := by
  have inside : j < rows.length := by
    have := (List.getElem?_eq_some_iff.mp member).1
    rw [← ordered.length_eq,List.length_zipIdx,List.length_take]
    omega
  have pos := List.getElem?_eq_getElem inside
  obtain ⟨f,found,eq⟩ := at_position σ ordered member pos
  obtain ⟨head,perm,ts⟩ := f
  obtain ⟨x,m,all⟩ := MemberRendering.row_iff.mp found
  change ns[j]? = some head at x
  change perm = mark j at m
  change List.Forall₂ _ ty.ctors ts at all
  rw [sole] at all
  cases all with
  | @cons _ ts _ more slot other =>
    cases other
    refine ⟨_,_,x,slot,?_⟩
    rw [pos,← eq]
    subst perm
    rfl


open Elimination (block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open UnseenValues (head)
open InductiveAdmission (memberAt)
open ContainerInstance (Consumes substitute underHead)
open FieldIndices.Scope (position)
open RecursorSubstitution (insert)


/-- The common context in which all constructor telescopes were
read. Its variables include parameters and family references. -/
structure RowContext (B : Frame (Constructor.signature Terms Empty)) (Δ : List (Ty H Empty)) where
  scope : List (Ty H Empty)
  source : Scope B scope
  names : Owners scope
  assignment : Map B scope Δ

def RowContext.fits (endAt : RowContext B Δ) (d : InductDecl)
    (mark : Nat → Option Bool) (rs : List (Row B Δ)) :=
  List.Forall₂ (Linked endAt.assignment endAt.source endAt.names mark)
    (d.types.take d.norig).zipIdx rs

/-- Substitution through the family binders. Only the original
container expression can supply a nested family. -/
inductive Families (d : InductDecl) (h : T B Δ head) (p : T B (head :: Δ) expr) :
    {Γ : List (Ty H Empty)} → Scope B Γ → Owners Γ → Map B Γ Δ → Nat → Nat → RowContext B Δ → Prop
  | done {Γ : List (Ty H Empty)} {env : Scope B Γ} {names : Owners Γ} {τ : Map B Γ Δ} {i : Nat} :
      Families d h p env names τ i 0 ⟨_,env,names,τ⟩
  | member {Γ : List (Ty H Empty)} {env : Scope B Γ} {names : Owners Γ} {τ : Map B Γ Δ}
      {i n : Nat} {last : RowContext B Δ} :
      d.containerOf i = none →
      Families d h p (FamilyIndices.outside env) (PublicMotives.introduced names)
        (insert τ (substitute p (memberAt noSorts h (position i)))) (i+1) n last →
      Families d h p env names τ i (n+1) last
  | nested {Γ : List (Ty H Empty)} {env : Scope B Γ} {names : Owners Γ} {τ : Map B Γ Δ}
      {i n : Nat} {last : RowContext B Δ} {C : Spec.Container} {vs : List (T B Γ expr)} :
      d.containerOf i = some C →
      ContainerReader.many d (Spec.Revision.PublishedNames.names d) env names 0 C.args = some vs →
      Families d h p (FamilyIndices.outside env) (PublicMotives.introduced names)
        (insert τ (RecursorSubstitution.apply τ (ContainerExpressions.instanceAt env C C.name vs)))
        (i+1) n last →
      Families d h p env names τ i (n+1) last

/-- Parameters are substituted first. At the family boundary the
argument list must be empty and the member count restarts at zero. -/
inductive Supplies (d : InductDecl) (h : T B Δ head) (p : T B (head :: Δ) expr) (n : Nat) :
    {Γ : List (Ty H Empty)} → Scope B Γ → Map B Γ Δ → List (T B Δ expr) → RowContext B Δ → Prop
  | start {Γ : List (Ty H Empty)} {env : Scope B Γ} {τ : Map B Γ Δ} {last : RowContext B Δ} :
      Families d h p env [] τ 0 n last → Supplies d h p n env τ [] last
  | add {Γ : List (Ty H Empty)} {env : Scope B Γ} {τ : Map B Γ Δ} {last : RowContext B Δ}
      {x : T B Δ expr} {xs : List (T B Δ expr)} :
      Supplies d h p n env.push (insert τ x) xs last → Supplies d h p n env τ (x :: xs) last

variable {b : T B Γ block} {types : List InductiveType}

theorem formers (h : T B Δ head) (p : T B (head :: Δ) expr)
    (read : NestedOpening.formers d mark src ns j types = some b) :
    ∃ rs tail last, RowContext.fits last d mark rs ∧
      Families d h p src ns σ j types.length last ∧
      RecordOpening.Opens h p (position j) (RecursorSubstitution.apply σ b) (rowsBefore rs tail) := by
  induction types generalizing Γ j with
  | nil =>
    rw [NestedOpening.formers] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨tbl,done,rfl⟩ := read
    obtain ⟨rs,tail,ok,eq⟩ := public_rows σ done
    refine ⟨rs,tail,⟨_,src,ns,σ⟩,ok,.done,?_⟩
    rw [← eq]
    exact .finish
  | cons ty types ih =>
    rw [NestedOpening.formers] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨a,_,rest,next,slot⟩ := read
    rw [NestedOpening.bind] at slot
    cases named : d.containerOf j with
    | none =>
      rw [named] at slot
      cases slot
      let f := substitute p (memberAt noSorts h (position j))
      obtain ⟨rs,tail,last,ok,more,deeper⟩ := ih (insert σ f) next
      refine ⟨rs,tail,last,ok,.member named more,?_⟩
      change RecordOpening.Opens h p _ (formerAt noSorts
        (RecursorSubstitution.apply σ a) (RecursorSubstitution.apply (RecursorSubstitution.push σ) rest)) _
      apply RecordOpening.Opens.family
      rw [RecursorSubstitution.instantiate]
      exact deeper
    | some C =>
      rw [named] at slot
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at slot
      obtain ⟨args,meaning,rfl⟩ := slot
      let f := ContainerExpressions.instanceAt src C C.name args
      obtain ⟨rs,tail,last,ok,more,deeper⟩ := ih (insert σ (RecursorSubstitution.apply σ f)) next
      refine ⟨rs,tail,last,ok,.nested named meaning more,?_⟩
      change RecordOpening.Opens h p _ (nestedAt noSorts (RecursorSubstitution.apply σ f)
        (RecursorSubstitution.apply σ a) (RecursorSubstitution.apply (RecursorSubstitution.push σ) rest)) _
      apply RecordOpening.Opens.nested
      rw [RecursorSubstitution.instantiate]
      exact deeper

theorem parameters (h : T B Δ head) (p : T B (head :: Δ) expr)
    {ps : List Spec.Expr} {xs : List (T B Δ expr)}
    (render : NestedOpening.write d mark types src ps = some b) (arity : xs.length = ps.length) :
    ∃ rest rs tail last, Consumes (RecursorSubstitution.apply σ b) xs rest ∧
      RowContext.fits last d mark rs ∧ Supplies d h p types.length src σ xs last ∧
      RecordOpening.Opens h p first rest (rowsBefore rs tail) := by
  induction ps generalizing Γ xs with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero arity
    obtain ⟨rs,tail,last,ok,more,done⟩ := formers σ h p (types := types) (src := src)
      (j := 0) (ns := []) (d := d) (mark := mark) render
    exact ⟨_,rs,tail,last,rfl,ok,.start more,done⟩
  | cons arg ps ih =>
    cases xs with
    | nil => cases arity
    | cons x xs =>
      rw [NestedOpening.write] at render
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at render
      obtain ⟨a,_,rest,next,rfl⟩ := render
      obtain ⟨z,rs,tail,last,used,ok,more,done⟩ := ih (insert σ x) next (Nat.succ.inj arity)
      refine ⟨z,rs,tail,last,⟨RecursorSubstitution.apply σ a,
        RecursorSubstitution.apply (RecursorSubstitution.push σ) rest,rfl,?_⟩,ok,.add more,done⟩
      rw [RecursorSubstitution.instantiate]
      exact used

end RecordTable
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
