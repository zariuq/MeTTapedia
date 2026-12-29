module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordRebuild
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedTransport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyViews
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The reference expansion of an arbitrary structure

A constructor applied to the parameters consumes the projections in
order. Its successive domains may depend on the earlier projections.
At the last position the result must be the type of the receiver.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image name)
open UnseenValues (expr convert)
open FieldIndices (Scope)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From)
open CodedDerivations
open scoped UnseenValues
open AppliedFamily (field appAt)
open ProjectionInputs (project record)
open Elimination (expandAt)
open Spec (Expr)
open Spec.ProjectionWalk (Parameters fields)
open Lean4Lean (VLevel)
open RecordRebuild (rebuilt Telescope)
open FieldSpine (spine)
open ScopedConstructors (arguments)
open Files (Names Issued)
open DeclarationOrder (Library)
open MixedAnswers (Compared Observation)
open ContextualAssumptions (Locals)

namespace RecordEta

noncomputable section

section
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
    {src : Scope B Ω} {x s t b : Expr} {owner : Lean.Name} {ls : List VLevel}
    {ps : List Expr} {i n : Nat} {e S C u : T B Ω expr}

/-- All arguments are recovered, including unused parameters. -/
theorem application (written : src.write (b.appN ps) = some u) :
    ∃ f xs, src.write b = some f ∧ arguments src ps = some xs ∧ u = spine f xs := by
  induction ps generalizing b with
  | nil => exact ⟨u,[],written,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨g,xs,read,tail,rfl⟩ := ih (b := .app b p) written
    obtain ⟨f,x,left,right,rfl⟩ := ArithmeticContext.recover read
    exact ⟨f,x::xs,left,by rw [arguments,right,tail]; rfl,rfl⟩

theorem not_product (written : src.write ((Expr.const owner ls).appN ps) = some S) :
    ∀ a u, S ≠ field a u := by
  obtain ⟨f,xs,read,_,rfl⟩ := application written
  cases read
  intro a u
  cases xs using List.reverseRecOn with
  | nil => nofun
  | append_singleton => rw [FieldSpine.snoc]; nofun

def projections (src : Scope B Ω) (owner : Lean.Name) (e : T B Ω expr) (i n : Nat) :=
  (List.range' i n).map fun j => Scope.project (src.recordAt owner) j e

theorem projection_words (obj : src.write x = some e) (owner : Lean.Name) (i n : Nat) :
    arguments src (fields owner x i n) = some (projections src owner e i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [fields,projections,List.range'_succ,List.map_cons] at ih ⊢
    rw [arguments,Scope.write,obj,ih]
    rfl

theorem telescope (obj : src.write x = some e) (ty : src.write s = some S) (input : src.write t = some C)
    (ends : Parameters t (fields owner x i n) s) :
    Telescope S (src.recordAt owner).1 (src.recordAt owner).2 e (Scope.position i)
      C (projections src owner e i n) := by
  induction n generalizing t C i with
  | zero =>
    cases ends
    obtain rfl := Option.some.inj (ty.symm.trans input)
    exact .last _
  | succ n ih =>
    simp only [fields,List.range'_succ,List.map_cons] at ends
    cases ends with
    | apply tail =>
      obtain ⟨a,z,_,body,rfl⟩ := ProjectionSpelling.product.mp input
      rw [projections,List.range'_succ,List.map_cons]
      exact .fieldAt (ih (ProjectionSpelling.opened body obj owner i) tail)

variable [DecidableEq V] {L : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

/-- At any starting position, a source answer is uniquely the
application written by the reference syntax. -/
theorem exact_result
    (clean : ∀ j, L j → Introductions.Clear (judgment% "rebuilt") j)
    (quiet : ∀ j ∈ hs, Introductions.Clear (judgment% "rebuilt") j)
    (obj : src.write x = some e) (ty : src.write ((Expr.const owner ls).appN ps) = some S)
    (input : src.write t = some C) (builder : src.write b = some u)
    (ends : Parameters t (fields owner x i n) ((Expr.const owner ls).appN ps)) (f : T B Ω expr) :
    From L ⟨Ω,hs,rebuilt S (src.recordAt owner).1 (src.recordAt owner).2 e (Scope.position i) C u f⟩ ↔
      src.write (b.appN (fields owner x i n)) = some f := by
  rw [RecordRebuild.unique clean quiet (not_product ty) (telescope obj ty input ends),
    FamilyViews.write_spine builder (projection_words obj owner i n),Option.some.injEq]
  exact eq_comm

end

variable {N : Type} {old : Library N} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {hs : Facts Judged (Names N) Ω} {owner ctor : Lean.Name} {ls : List VLevel}
    {params : List Expr} {n : Nat} {x : Expr}

def typeOf (owner : Lean.Name) (ls : List VLevel) (params : List Expr) :=
  (Expr.const owner ls).appN params

def expansion (owner ctor : Lean.Name) (ls : List VLevel) (params : List Expr) (x : Expr) (n : Nat) :=
  (Expr.const ctor ls).appN (params ++ (List.range n).map fun j => Expr.proj owner j x)

/-- A declaration with eta exposes a particular constructor at the
actual parameters. This observation contains no comparison at the
receiver or its expansion. -/
def Display (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (owner ctor : Lean.Name) (ls : List VLevel) (params : List Expr) (x : Expr) (n : Nat) :=
  ∃ S b C t, env.write (typeOf owner ls params) = some S ∧
    env.write (typeOf ctor ls params) = some b ∧ env.write t = some C ∧
    Parameters t (fields owner x 0 n) (typeOf owner ls params) ∧
    Observation old hs (record S (env.recordAt owner).1 (env.recordAt owner).2 (expandAt noSorts) b C)

theorem source (M : Places N) (locals : Locals hs)
    (ok : Display old env hs owner ctor ls params x n)
    (typed : Compared old env hs x x (typeOf owner ls params)) :
    Compared old env hs x (expansion owner ctor ls params x n) (typeOf owner ls params) := by
  obtain ⟨_,b,_,_,ty,constructor,decl,ends,recorded⟩ := ok
  obtain ⟨_,_,_,input,other,target,proof⟩ := typed
  obtain rfl := Option.some.inj (input.symm.trans other)
  obtain rfl := Option.some.inj (ty.symm.trans target)
  have stated := recorded.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  have product := RecordRebuild.produce (L := Issued old) (hs := hs) (telescope input ty decl ends) b
  have compared := RecordRebuild.expand proof stated product
  refine ⟨_,_,_,input,?_,ty,BinderDischarge.reverse (pageOf logicText).derivesBy_closed compared⟩
  rw [expansion,Expr.appN_append,List.range_eq_range']
  exact FamilyViews.write_spine constructor (projection_words input owner 0 n)

end
end RecordEta
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
