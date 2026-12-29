module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyIndices
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Inferred elimination of a Lean declaration

Use one historical tag to express the results of field, record,
recursor target and equation tests. The tag is shared by the block.
Keep the level of a proposition separate from a request for a
small recursor.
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

namespace EarlierFeatures
open Elimination (inside closedBlock ask)
open FieldLevels (origin ambient)
open LevelAgreement (context)
open Mettapedia.Languages.Lean
open EarlierFields (Sorted)
open FamilyIndices (outside)
open FieldIndices (Indexed Scope)
open Determined (Telescope)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  {A : ClosedJudgment Judged B → Prop}

/-- In the early language, unbounded fields at a proposition do not
force a large recursor to become small. A record marker is present
only for a non-indexed, one-constructor family with bounded fields.
The projection test on an instance is a separate judgment. -/
def marking (d : InductDecl) (ty : InductiveType) : Features :=
  let f := Features.inferred d ty
  let free := f.impredicative && !f.large
  let record := f.projections && ty.indices.isEmpty && !free
  { f with impredicative := free, projections := record, eta := record && !Block.isRecB d }

def tag (d : InductDecl) (ty : InductiveType) : T B Γ elimination :=
  EquationPermission.policy .v436 (marking d ty)

theorem describe (d : InductDecl) (ty : InductiveType) :
    tag (B := B) (Γ := Γ) d ty = RecursorTarget.describe .v436
      (Features.inferred d ty).impredicative (Recursors.inferred d) := by
  unfold tag EquationPermission.policy EquationPermission.kind marking
    RecursorTarget.describe RecursorTarget.mode Features.inferred Recursors.inferred
  cases d.largeElim <;> simp

theorem record_iff (d : InductDecl) (ty : InductiveType) :
    (marking d ty).projections = true ↔ ty.ctors.length = 1 ∧ ty.indices = [] ∧
      (d.largeElim = true ∨ ¬d.resultLevel ≈ VLevel.zero) := by
  simp [marking,Features.inferred,and_assoc,or_comm]

theorem consistent (d : InductDecl) (ty : InductiveType) :
    (marking d ty).impredicative = true → (marking d ty).large = false := by
  simp [marking,Features.inferred]

theorem tag_uniform (d : InductDecl) (ty ty' : InductiveType) :
    tag (B := B) (Γ := Γ) d ty = tag d ty' := by
  rw [describe,describe]
  rfl

structure Separate (j : J B Γ) : Prop extends DeclaredFeatures.Separate j where
  shape : Determined.Separate j
  target : Isolation.apart RecursorTarget.chosen j

section Specification

variable [DecidableEq V]
    (X : Places V) (M : Places B.Names) (I : GuardedPremises.Interpretation B)
    (Δ : List (Ty H V)) {U : Nat}
    {locals : Facts Judged B (context Δ U)}
    (lines : ∀ j, A j → Separate j)
    (safe : ∀ j ∈ locals, Separate j)

include X M I lines safe

/-- All members of a mutual declaration receive the same elimination
mode. Each can still have a different number of fields and indices. -/
theorem field_iff (d : InductDecl) (ty : InductiveType) (member : ty ∈ d.types)
    (wd : d.resultLevel.WF U) (wf : ∀ c ∈ ty.ctors, ∀ f ∈ c.fields, f.level.WF U) :
    FieldLevels.Tests X M I Δ A U locals d ty (tag d ty) ↔
      Features.Fields d ty (Features.inferred d ty) := by
  rw [describe]
  exact FieldLevels.earlier_iff X M I Δ
    (fun j h => ⟨(lines j h).fields,(lines j h).level⟩)
    (fun j h => ⟨(safe j h).fields,(safe j h).level⟩) member wd wf

theorem tag_iff (d : InductDecl) (ty : InductiveType) (test : EliminationTags.Test) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,EliminationTags.ask test (tag d ty)⟩ ↔
      EliminationTags.allowed test .v436 (Features.inferred d ty).impredicative
        (Recursors.inferred d) := by
  have quiet : ∀ j ∈ ambient X M Δ locals, Isolation.apart EliminationTags.chosen j := by
    intro j h
    rcases List.mem_append.mp h with param | other
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp param
      exact show EliminationTags.chosen 2 = false by decide +kernel
    · exact (safe j other).tag
  rw [describe,EliminationTags.derives_iff X M I (fun j h => (lines j h).tag) quiet]

theorem target_iff (d : InductDecl) (ty : InductiveType) (m : VLevel) (well : m.WF U)
    (ls : List VLevel) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,RecursorTarget.ask (tag d ty) (origin X M Δ U m)⟩ ↔
      (Recursors.inferred d).target.instL (RecursorTarget.arguments (Recursors.inferred d) m ls)
        = .sort m := by
  rw [describe]
  exact RecursorTarget.derives_iff X M I (fun j h => (lines j h).target) Δ
    (fun j h => (safe j h).target) _ _ _ well ls

omit lines safe in
theorem equations (d : InductDecl) (ty : InductiveType) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,EquationPermission.ask (tag d ty)⟩ := by
  intro D under _
  have available := EquationPermission.available X M (((pageOf logicText).closed_logic B I D).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) D).mpr under)) (ambient X M Δ locals)
  unfold tag EquationPermission.policy EquationPermission.annotate
  split
  · exact available.2.1 _ (available.2.2 _)
  · exact available.2.2 _

/-- The inferred record condition uses the same boundedness judgment
as the declared language, after taking the historical tag into account. -/
theorem projection_iff (d : InductDecl) (ty : InductiveType) :
    (marking d ty).projections = true ↔ ty.ctors.length = 1 ∧ ty.indices = [] ∧
      DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
        ⟨context Δ U,ambient X M Δ locals,EliminationTags.ask .bounded (tag d ty)⟩ := by
  rw [record_iff,tag_iff X M I Δ lines safe]
  simp [EliminationTags.allowed,Features.inferred,Recursors.inferred]

theorem expansion (d : InductDecl) (ty : InductiveType) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,
        DeclaredFeatures.ask (if (marking d ty).eta then Elimination.expandAt noSorts
          else DeclaredFeatures.opaqueAt noSorts)
          (if Block.isRecB d then DeclaredFeatures.recurs else DeclaredFeatures.simpleAt noSorts)⟩ := by
  rw [DeclaredFeatures.expands_iff X M I Δ
    (fun j h => (lines j h).toSeparate) (fun j h => (safe j h).toSeparate)]
  intro h
  exact Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp h).2

def Eliminates (A : ClosedJudgment Judged B → Prop) (U : Nat)
    (locals : Facts Judged B (context Δ U)) (d : InductDecl)
    (b : T B (context Δ U) Elimination.block) (e : T B (context Δ U) elimination) : Prop :=
  DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
    ⟨context Δ U,ambient X M Δ locals,ask (origin X M Δ U d.resultLevel) b e⟩

/-- Only two shapes require inspection. The tests for them may use
different parts of the same constructor, including its body. -/
theorem by_shape (d : InductDecl) (ty : InductiveType)
    (b : T B (context Δ U) Elimination.block) (wd : d.resultLevel.WF U)
    (data : d.largeElim = true → Eliminates X M I Δ A U locals d b (inferred large))
    (unique : Block.kTarget d = true → ∀ e, Eliminates X M I Δ A U locals d b (withK e)) :
    Eliminates X M I Δ A U locals d b (tag d ty) := by
  rw [describe]
  unfold RecursorTarget.describe RecursorTarget.mode Recursors.inferred
    EquationPermission.annotate Features.inferred
  by_cases k : Block.kTarget d = true
  · simp only [k, ↓reduceIte]
    exact unique k _
  simp only [ite_eq_right k]
  by_cases big : d.largeElim = true
  · simpa only [ite_eq_left big] using data big
  simp only [ite_eq_right big, decide_eq_true_eq]
  unfold Eliminates
  rw [← from_iff I]
  split
  · next prop =>
      apply Elimination.introduces (pageOf logicText).derivesBy_closed
      exact .prop true ((Elimination.Permissions.at_zero X M I Δ
        (fun j h => ⟨(lines j h).elimination,(lines j h).level⟩)
        (fun j h => ⟨(safe j h).elimination,(safe j h).level⟩) wd).mpr prop)
  · exact Elimination.introduces (pageOf logicText).derivesBy_closed (.low true)

theorem multiple (d : InductDecl) (ty : InductiveType) (many : 2 ≤ d.types.length)
    (b : T B (context Δ U) Elimination.block) (several : MutualFeatures.Several b)
    (wd : d.resultLevel.WF U) :
    Eliminates X M I Δ A U locals d b (tag d ty) := by
  apply by_shape X M I Δ lines safe d ty b wd
  · exact (EarlierLarge.several_iff X M I Δ
      (fun j h => ⟨(lines j h).elimination,(lines j h).level,(lines j h).shape⟩)
      (fun j h => ⟨(safe j h).elimination,(safe j h).level,(safe j h).shape⟩)
      d many wd b several).mpr
  · rw [MutualFeatures.k_disabled many]
    nofun

noncomputable def singleton (d : InductDecl) (ty : InductiveType) (t : T B Γ expr)
    (write : Spec.Constructor → Telescope B (expr :: Γ)) : T B Γ Elimination.block :=
  closedBlock t (Elimination.shape (fun c => (write c).expression .zero) ty (marking d ty))

/-- The inferred large-elimination test allows either marking of a
single constructor. Indexed propositions can have a single constructor
with a returned field, even though no record marker can be present. -/
theorem singleton_large (d : InductDecl) (ty : InductiveType) (sole : d.types = [ty])
    (wd : d.resultLevel.WF U) (t : T B (context Δ U) expr) (env : Scope B (context Δ U))
    (write : Spec.Constructor → Telescope B (expr :: context Δ U))
    (seen : ∀ c ∈ ty.ctors, Indexed c.ret (outside env) c.fields (write c))
    (sorted : ∀ c ∈ ty.ctors, Sorted X M A U (expr :: Δ) (inside (ambient X M Δ locals) t)
      c.fields (write c))
    (yes : d.largeElim = true) :
    Eliminates X M I Δ A U locals d (singleton d ty t write) (inferred large) := by
  have above : ∀ j, A j → EarlierLarge.Separate j :=
    fun j h => ⟨(lines j h).elimination,(lines j h).level,(lines j h).shape⟩
  have quiet : ∀ j ∈ locals, EarlierLarge.Separate j :=
    fun j h => ⟨(safe j h).elimination,(safe j h).level,(safe j h).shape⟩
  unfold Eliminates singleton
  by_cases count : ty.ctors.length = 1
  · obtain ⟨c,one⟩ := List.length_eq_one_iff.mp count
    have mem : c ∈ ty.ctors := by simp [one]
    let f := marking d ty
    let label : Option (T B (context Δ U) eta) :=
      if f.projections then some (if f.eta then Elimination.expandAt noSorts else Elimination.rigid)
      else none
    have column : Elimination.shape (fun c => (write c).expression .zero) ty f =
        EarlierLarge.singleton ((write c).expression .zero) label := by
      unfold Elimination.shape label
      rw [one]
      cases f.projections <;> rfl
    rw [column, EarlierLarge.one_iff X M I Δ above quiet d ty c sole one wd t label
      (seen c mem) (sorted c mem)]
    exact ⟨c.fields,EarlierLarge.lowers_refl _,sorted c mem,
      by rw [EarlierLarge.unchanged sole one]; exact yes⟩
  · have same : Elimination.shape (B := B) (Ω := context Δ U)
        (fun c => (write c).expression .zero) ty (marking d ty) =
        Elimination.shape (fun c => (write c).expression .zero) ty (Features.inferred d ty) := by
      simp [Elimination.shape,marking,Features.inferred,count]
    rw [same]
    exact (EarlierLarge.not_one_iff X M I Δ above quiet d ty sole count wd t _).mpr yes

theorem single (d : InductDecl) (ty : InductiveType) (sole : d.types = [ty])
    (wd : d.resultLevel.WF U) (t : T B (context Δ U) expr) (env : Scope B (context Δ U))
    (write : Spec.Constructor → Telescope B (expr :: context Δ U))
    (seen : ∀ c ∈ ty.ctors, Indexed c.ret (outside env) c.fields (write c))
    (sorted : ∀ c ∈ ty.ctors, Sorted X M A U (expr :: Δ) (inside (ambient X M Δ locals) t)
      c.fields (write c)) :
    Eliminates X M I Δ A U locals d (singleton d ty t write) (tag d ty) := by
  apply by_shape X M I Δ lines safe d ty _ wd
  · exact singleton_large X M I Δ lines safe d ty sole wd t env write seen sorted
  · intro k e
    exact (FamilyIndices.k_iff X M I Δ
      (fun j h => ⟨(lines j h).spine,(lines j h).elimination,(lines j h).level⟩)
      (fun j h => ⟨(safe j h).spine,(safe j h).elimination,(safe j h).level⟩)
      d ty (marking d ty) sole wd t env write seen e).mpr k

/-- Observe the block at one chosen elimination mode. Fields and levels
are individual formation conditions. Every member must agree about
the target of the recursor and whether the equations can be used. -/
structure Tests (A : ClosedJudgment Judged B → Prop) (U : Nat)
    (locals : Facts Judged B (context Δ U)) (d : InductDecl)
    (b : T B (context Δ U) Elimination.block) (e : T B (context Δ U) elimination) : Prop where
  elimination : Eliminates X M I Δ A U locals d b e
  historical : DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
    ⟨context Δ U,ambient X M Δ locals,EliminationTags.ask .earlier e⟩
  computes : DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
    ⟨context Δ U,ambient X M Δ locals,EquationPermission.ask e⟩
  plain : DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
    ⟨context Δ U,ambient X M Δ locals,EliminationTags.ask .plain e⟩ ↔ Block.kTarget d = false
  target : ∀ m : VLevel, m.WF U → ∀ ls : List VLevel,
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,RecursorTarget.ask e (origin X M Δ U m)⟩ ↔
        (Recursors.inferred d).target.instL (RecursorTarget.arguments (Recursors.inferred d) m ls)
          = .sort m
  level : ∀ ty ∈ d.types, DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
    ⟨context Δ U,ambient X M Δ locals,
      sameLevel (origin X M Δ U ty.level) (origin X M Δ U d.resultLevel)⟩
  fields : ∀ ty ∈ d.types, FieldLevels.Tests X M I Δ A U locals d ty e
  projection : ∀ ty ∈ d.types, (marking d ty).projections = true ↔
    ty.ctors.length = 1 ∧ ty.indices = [] ∧
      DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
        ⟨context Δ U,ambient X M Δ locals,EliminationTags.ask .bounded e⟩
  expansion : ∀ ty ∈ d.types,
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,
        DeclaredFeatures.ask (if (marking d ty).eta then Elimination.expandAt noSorts
          else DeclaredFeatures.opaqueAt noSorts)
          (if Block.isRecB d then DeclaredFeatures.recurs else DeclaredFeatures.simpleAt noSorts)⟩

/-- After selecting the elimination mode, the remaining level and
field conditions are exactly the specification's early size tests. -/
theorem tests_iff (d : InductDecl) (head : InductiveType) (wd : d.resultLevel.WF U)
    (wt : ∀ ty ∈ d.types, ty.level.WF U)
    (wf : ∀ ty ∈ d.types, ∀ c ∈ ty.ctors, ∀ f ∈ c.fields, f.level.WF U)
    (b : T B (context Δ U) Elimination.block)
    (eliminates : Eliminates X M I Δ A U locals d b (tag d head)) :
    Tests X M I Δ A U locals d b (tag d head) ↔
    ∀ ty ∈ d.types, ty.level ≈ d.resultLevel ∧ Features.Fields d ty (Features.inferred d ty) := by
  have levels := fun ty member => LevelAgreement.derives_iff X M I (fun j h => (lines j h).level)
    Δ (hs := locals) (fun j h => (safe j h).level) (wt ty member) wd
  have fields (ty : InductiveType) (member : ty ∈ d.types) :
      FieldLevels.Tests X M I Δ A U locals d ty (tag d head) ↔
      Features.Fields d ty (Features.inferred d ty) := by
    rw [tag_uniform d head ty]
    exact field_iff X M I Δ lines safe d ty member wd (wf ty member)
  constructor
  · intro test ty member
    exact ⟨(levels ty member).mp (test.level ty member),
      (fields ty member).mp (test.fields ty member)⟩
  · intro yes
    refine ⟨eliminates,?_,equations X M I Δ d head,?_,target_iff X M I Δ lines safe d head,
      fun ty mem => (levels ty mem).mpr (yes ty mem).1,
      fun ty mem => (fields ty mem).mpr (yes ty mem).2,?_,
      fun ty _ => expansion X M I Δ lines safe d ty⟩
    · exact (tag_iff X M I Δ lines safe d head .earlier).mpr rfl
    · exact tag_iff X M I Δ lines safe d head .plain
    · intro ty mem
      rw [tag_uniform d head ty]
      exact projection_iff X M I Δ lines safe d ty

end Specification

theorem issued_separate {N : Type} {old : List (N × Files.Says N)} :
    ∀ a, Files.Issued old a → Separate a := by
  intro a live
  refine ⟨DeclaredFeatures.issued_separate a live,?_,?_⟩
  · rcases live with ⟨_,_,rfl⟩
    exact ⟨by nofun,by nofun⟩
  · rcases live with ⟨_,_,rfl⟩
    exact show RecursorTarget.chosen 5 = false by decide +kernel

section Prefix

open Files (Names Issued)
open DeclaredFeatures (E lookups)

variable {N : Type} (P : Places N) (C : GuardedPremises.Interpretation (Names N))
    (old : List (N × Files.Says N)) (Ξ : List (Ty H Empty)) {U : Nat}
    (xs : List (E N Ξ U × E N Ξ U))

theorem lookup_separate : ∀ j ∈ lookups Ξ xs, Separate j := by
  intro j hj
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
  exact ⟨DeclaredFeatures.lookup_separate _ _,⟨by nofun,by nofun⟩,
    show RecursorTarget.chosen 1 = false by decide +kernel⟩

/-- Decide the historical elimination and level conditions in the
presence of earlier declarations and local variables. The constructor
and target tests use the same rendered fields and result indices. -/
theorem one_iff (d : InductDecl) (ty : InductiveType) (sole : d.types = [ty])
    (wd : d.resultLevel.WF U) (t : E N Ξ U) (env : Scope (Names N) (context Ξ U))
    (write : Spec.Constructor → Telescope (Names N) (expr :: context Ξ U))
    (seen : ∀ c ∈ ty.ctors, Indexed c.ret (outside env) c.fields (write c))
    (sorted : ∀ c ∈ ty.ctors, Sorted noParameters P (Issued old) U (expr :: Ξ)
      (inside (ambient noParameters P Ξ (lookups Ξ xs)) t) c.fields (write c))
    (wf : ∀ c ∈ ty.ctors, ∀ f ∈ c.fields, f.level.WF U) :
    Tests noParameters P C Ξ (Issued old) U (lookups Ξ xs) d (singleton d ty t write) (tag d ty) ↔
      Features.Fields d ty (Features.inferred d ty) := by
  have wt : ty.level.WF U := by simpa [InductDecl.resultLevel,sole] using wd
  have result := single (A := Issued old) (U := U) (locals := lookups Ξ xs) noParameters P C Ξ issued_separate (lookup_separate Ξ xs)
    d ty sole wd t env write seen sorted
  rw [tests_iff (A := Issued old) (U := U) (locals := lookups Ξ xs) noParameters P C Ξ issued_separate (lookup_separate Ξ xs) d ty wd
    (by simpa only [sole,List.mem_singleton,forall_eq] using wt)
    (by simpa only [sole,List.mem_singleton,forall_eq] using wf) _ result]
  simp only [sole,List.mem_singleton,forall_eq]
  have self : ty.level ≈ d.resultLevel := by
    rw [InductDecl.resultLevel,sole]
    exact VLevel.equiv_def.mpr (fun _ => rfl)
  exact and_iff_right self

theorem many_iff (d : InductDecl) (ty : InductiveType) (many : 2 ≤ d.types.length)
    (b : T (Names N) (context Ξ U) Elimination.block) (several : MutualFeatures.Several b)
    (wd : d.resultLevel.WF U) (wt : ∀ t ∈ d.types, t.level.WF U)
    (wf : ∀ t ∈ d.types, ∀ c ∈ t.ctors, ∀ f ∈ c.fields, f.level.WF U) :
    Tests noParameters P C Ξ (Issued old) U (lookups Ξ xs) d b (tag d ty) ↔
      ∀ t ∈ d.types, t.level ≈ d.resultLevel ∧ Features.Fields d t (Features.inferred d t) := by
  have result := multiple (A := Issued old) (U := U) (locals := lookups Ξ xs) noParameters P C Ξ issued_separate
    (lookup_separate Ξ xs) d ty many b several wd
  exact tests_iff (A := Issued old) (U := U) (locals := lookups Ξ xs) noParameters P C Ξ issued_separate (lookup_separate Ξ xs) d ty wd wt wf b result

namespace Example

/-- Adding a second nullary constructor to the same proposition removes
both K and large elimination. The equations for each constructor stay
available in the historical language. -/
def choices (two : Bool) : InductiveType :=
  { name := `ChoiceP, type := .sort .zero, level := .zero, indices := [],
    ctors := ⟨`ChoiceP.first, [], [], []⟩ ::
      if two then [⟨`ChoiceP.second, [], [], []⟩] else [] }

def sample (two : Bool) : InductDecl :=
  { uvars := 0, params := [], types := [choices two] }

theorem modes :
    tag (B := B) (Γ := Γ) (sample false) (choices false) = withK (inferred large) ∧
    tag (B := B) (Γ := Γ) (sample true) (choices true) = inferred unbounded := by
  have one : marking (sample false) (choices false) = ⟨false,true,true,true,true⟩ := by decide +kernel
  have two : marking (sample true) (choices true) = ⟨true,false,false,false,false⟩ := by decide +kernel
  rw [tag, tag, one, two]
  exact ⟨rfl, rfl⟩

noncomputable def emptyFields (_ : Spec.Constructor) :
    Telescope (Names N) (expr :: context (V := Empty) [] 0) := .result []

theorem tests (env : Scope (Names N) (context [] 0)) (two : Bool) :
    let ty := choices two
    let d := sample two
    Tests noParameters P C [] (Issued old) 0 [] d
      (singleton d ty (UnseenValues.sortAt noSorts LevelAgreement.zero) emptyFields) (tag d ty) := by
  intro ty d
  have all : ∀ c ∈ ty.ctors, c.fields = [] ∧ c.ret = [] := by
    cases two <;> simp [ty,choices]
  have seen : ∀ c ∈ ty.ctors, Indexed c.ret (outside env) c.fields (emptyFields c) := by
    intro c h
    obtain ⟨fields,ret⟩ := all c h
    rw [fields,ret]
    exact .result .nil
  apply (one_iff P C old [] [] d ty rfl (by cases two <;> decide +kernel)
    (UnseenValues.sortAt noSorts LevelAgreement.zero) env emptyFields seen ?_ ?_).mpr
  · intro c mem f belongs
    simp [(all c mem).1] at belongs
  · intro c mem
    rw [(all c mem).1]
    exact .result
  · intro c mem f belongs
    simp [(all c mem).1] at belongs

theorem targets (env : Scope (Names N) (context [] 0)) (two : Bool) :
    let mode := tag (B := Names N) (Γ := context [] 0) (sample two) (choices two)
    let holds := fun j => DerivesWith (reconstructed logicText) (Names N) C
      (EqualityLaw ⊔ Lines (Issued old)) ⟨context [] 0,ambient noParameters P [] [],j⟩
    holds (EquationPermission.ask mode) ∧
    (holds (EliminationTags.ask .plain mode) ↔ two = true) ∧
    (holds (RecursorTarget.ask mode (origin noParameters P [] 0 (.succ .zero))) ↔
      two = false) := by
  have result := tests P C old env two
  have test := result.target (.succ .zero) (by decide +kernel) []
  rw [RecursorTarget.target] at test
  intro mode holds
  exact ⟨result.computes, result.plain.trans (by cases two <;> decide +kernel),
    test.trans (by cases two <;> decide +kernel)⟩

end Example

end Prefix

end EarlierFeatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
