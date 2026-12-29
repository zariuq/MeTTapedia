module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorOpening
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InductiveFiles
public import Mettapedia.Languages.Lean.Spec.NestedProjection
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recursive fields and the file admission test

The parameter and motive passes resolve the third premise of
Declare. The other two premises still have to establish formation
of the block and its elimination mode.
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

namespace RecursorAdmission

open Elimination (block)
open UnseenValues (head forAll)
open DeclaredFeatures (recTy recurs simpleAt)
open Articles (Policy publishing)
open Ordinary (params context)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open InductiveAdmission (shift Method declaration)
open RecursorOpening (initialState Fresh)
open RecursorParameters (Aligned)
open MethodRows (Permits)
open Introductions (Clear)
open Mettapedia.Languages.Lean
open Spec.InductDecl (recFields)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {hs : Facts Judged B Γ} {flag : T B Γ recTy}
    {ctx : MethodSteps.State B Γ} {decl : InductDecl}

/-- Inverting the list of recursive fields recovers an actual field,
including its own binder telescope. -/
theorem fields (fs : List Spec.Field) :
    recFields fs ≠ [] ↔ ∃ f ∈ fs, ∃ ws i is, f.kind = .recursive ws i is := by
  constructor
  · intro nonempty
    obtain ⟨entry,found⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨⟨f,n⟩,atField,kind⟩ := List.mem_filterMap.mp found
    refine ⟨f,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp atField),?_⟩
    cases how : f.kind with
    | nonrecursive => simp [how] at kind
    | recursive ws j is => exact ⟨ws,j,is,rfl⟩
  · rintro ⟨f,mem,ws,i,is,how⟩ empty
    obtain ⟨n,here⟩ := List.mem_iff_getElem?.mp mem
    have used : (n,ws,i,is) ∈ recFields fs :=
      List.mem_filterMap.mpr ⟨(f,n),List.mk_mem_zipIdx_iff_getElem?.mpr here,by simp [how]⟩
    rw [empty] at used
    exact List.not_mem_nil used

/-- Distinguish an actual recursive argument from a mention in
an unreduced domain. Either can force the export to carry its
recursive flag, but only the former uses a recursive hypothesis. -/
theorem permissions (ctx : MethodSteps.State B Γ) (decl : InductDecl) :
    Permits ctx (ConstructorOrder.table decl) ↔ (Nested.recursiveB decl → ctx.flag = recurs) := by
  rw [Nested.recursive_iff,← ConstructorOrder.erase]
  constructor
  · intro permitted
    rintro ⟨dc,hit,used⟩
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨f,found,ws,i,is,kind⟩ := (fields s.ctor.fields).mp used
    exact permitted s mem f found ws i is kind
  · intro called s mem f found ws i is kind
    exact called ⟨s.entry,List.mem_map_of_mem mem,(fields s.ctor.fields).mpr ⟨f,found,ws,i,is,kind⟩⟩

noncomputable def marking (decl : InductDecl) : T B Γ recTy :=
  if Block.isRecB decl then recurs else simpleAt noSorts

theorem marked (decl : InductDecl) :
    Permits (initialState (marking (B := B) (Γ := Γ) decl)) (ConstructorOrder.table decl) := by
  rw [permissions]
  intro used
  have yes : Block.isRecB decl = true := by
    change (decl.isRec || Nested.recursiveB decl) = true
    rw [used,Bool.or_true]
  rw [marking,ite_eq_left yes]
  rfl

theorem missing (decl : InductDecl) (used : Nested.recursiveB decl) :
    ¬ Permits (initialState (simpleAt (B := B) (Ω := Γ) noSorts)) (ConstructorOrder.table decl) := by
  rw [permissions]
  intro ok
  have wrong := ok used
  cases wrong

/-- No universe declaration can supply a hidden motive, a method
or a derivation of an internal step. -/
structure Free (a : J B Γ) : Prop where
  internal : MethodContext.Internal a
  occurs : RecursiveOccurrences.Clear a
  atMotive : AtMotive.Clear a
  motives : Clear (judgment% "motive") a
  methods : Clear (judgment% "method") a

theorem Free.weaken {a : J B Γ} (good : Free a) (s : Ty H V) : Free (a.weaken [s]) :=
  ⟨good.internal.weaken _ _,good.occurs,good.atMotive,good.motives,good.methods⟩

theorem levels (N : Type) (n : Nat) : ∀ a ∈ context N n, Free a := by
  induction n with
  | zero => exact fun _ h => (List.not_mem_nil h).elim
  | succ n ih =>
    intro j h
    rcases List.mem_cons.mp h with rfl | old
    · exact ⟨⟨by nofun,by nofun,by nofun,by nofun,by nofun,by nofun⟩,
        by nofun,by nofun,by nofun,by nofun⟩
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp old
    exact (ih a m).weaken _

theorem fresh (N : Type) (n : Nat) :
    Fresh (FamilyFormation.below head (context N n)) := by
  have safe : ∀ j ∈ FamilyFormation.below head (context N n), Free j := by
    intro j m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    exact (levels N n a h).weaken _
  exact ⟨⟨fun j m => (safe j m).internal,
    fun j m => ⟨(safe j m).occurs,(safe j m).atMotive,.other (safe j m).motives⟩⟩,
    fun j m => ⟨(safe j m).motives,(safe j m).methods⟩⟩

variable {N : Type} {n : Nat} {old : Library N} {p : Policy}
    {l : T (Names N) (params n) level} {e : T (Names N) (params n) elimination}
    {r : T (Names N) (params n) recTy} {d : T (Names N) (params n) block}
    {env : FieldIndices.Scope (Names N) (head :: params n)}

/-- The two inputs to the method test are weakenings of one
and the same declaration. -/
def Inputs (decl : InductDecl) (r : T (Names N) (params n) recTy)
    (env : FieldIndices.Scope (Names N) (head :: params n))
    (d : T (Names N) (params n) block) :=
  RecursorOpening.Signature env decl (.var .zero) (zeroAt noSorts) ∧
  0 < decl.ntypes ∧
  Aligned decl (FamilyFormation.below head (context N n)) (initialState r) env [] 0
    (shift (shift d)) (shift d)

theorem method (inputs : Inputs decl r env d) :
    Method (From (Issued old)) (context N n) r d ↔
      (Nested.recursiveB decl → shift r = recurs) := by
  rw [RecursorOpening.method_iff (MethodContext.issued old) inputs.1 (fresh N n) inputs.2.2 inputs.2.1,
    permissions]
  rfl

variable (C : GuardedPremises.Interpretation (Names N))

theorem allows (inputs : Inputs decl r env d) :
    Allows C p old (forAll n (declaration l e r d)) ↔
      From (Issued old) ⟨params n,context N n,BlockFormation.formed l e d⟩ ∧
      From (Issued old) ⟨params n,context N n,Elimination.ask l d e⟩ ∧
      (Nested.recursiveB decl → shift r = recurs) := by
  rw [InductiveFiles.allows_iff,InductiveAdmission.Needs,method inputs]

theorem standard (inputs : Inputs decl (marking decl) env d) :
    Allows C p old (forAll n (declaration l e (marking decl) d)) ↔
      From (Issued old) ⟨params n,context N n,BlockFormation.formed l e d⟩ ∧
      From (Issued old) ⟨params n,context N n,Elimination.ask l d e⟩ := by
  have ok := (permissions _ decl).mp (marked (B := Names N) (Γ := params n) decl)
  exact (allows C inputs).trans (and_congr_right fun _ => and_iff_left ok)

theorem refused (inputs : Inputs decl (simpleAt noSorts) env d) (used : Nested.recursiveB decl) :
    ¬ Allows C p old (forAll n (declaration l e (simpleAt noSorts) d)) := by
  intro allowed
  exact missing (B := Names N) (Γ := params n) decl used
    ((permissions _ decl).mpr (((allows C inputs).mp allowed).2.2))

end RecursorAdmission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
