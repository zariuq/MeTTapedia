module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EarlierFields
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Historical large elimination

The nontrivial case is a single constructor at a sort that can
be Prop. Distinguish it from an empty family, a family with several
constructors, and a block of several families.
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

namespace EarlierLarge
open Elimination (inside under closedBlock singleAt markedAt ask)
open FieldLevels (origin ambient)
open LevelAgreement (context)
open Mettapedia.Languages.Lean
open EarlierFields (Sorted Lowers)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

noncomputable def singleton (c : T B (expr :: Ω) expr) (w : Option (T B Ω eta)) :
    T B (expr :: Ω) seqTy :=
  match w with
  | none => singleAt noSorts c
  | some e => markedAt noSorts (under e) (singleAt noSorts c)

theorem positive (u : VLevel) : VLevel.succ .zero ≤ u ↔ u.IsNeverZero :=
  FieldLevels.max_iff.symm.trans (Revision.quotSort_agreement u)

variable [DecidableEq V]

/-- Older record markers leave the determination obligation unchanged. -/
theorem singleton_iff (clean : ∀ a, A a → Elimination.Clear a)
    (quiet : ∀ a ∈ hs, Elimination.Clear a)
    (l : T B Ω level) (t : T B Ω expr) (c : T B (expr :: Ω) expr)
    (w : Option (T B Ω eta)) :
    From A ⟨Ω, hs, ask l (closedBlock t (singleton c w)) (inferred large)⟩ ↔
      From A ⟨Ω,hs,sameLevel (FieldLevels.sup (Elimination.oneAt noSorts) l) l⟩ ∨
      From A ⟨expr :: Ω,inside hs t,Determined.ask (.var .zero) c⟩ := by
  rw [Elimination.earlier_large_iff clean quiet]
  refine or_congr_right ?_
  cases w with
  | none =>
    constructor
    · rintro (eq | ⟨x,eq | ⟨w,eq⟩,result⟩) <;> cases eq
      exact result
    · exact fun h => .inr ⟨c,.inl rfl,h⟩
  | some e =>
    constructor
    · have inj {x y : T B (expr :: Ω) expr} {r s : T B (expr :: Ω) eta} :
          markedAt noSorts r (singleAt noSorts x) = markedAt noSorts s (singleAt noSorts y) → x = y := by
        intro same
        cases same
        rfl
      rintro (eq | ⟨x,eq | ⟨w,eq⟩,result⟩)
      · cases eq
      · cases eq
      · have coincide : c = x := inj eq
        subst x
        exact result
    · exact fun h => .inr ⟨c,.inr ⟨e,rfl⟩,h⟩

omit [DecidableEq V] in
def Separate (j : J B Ω) :=
  Elimination.Clear j ∧ LevelAgreement.separate j ∧ Determined.Separate j

variable (X : Places V) (M : Places B.Names) (I : GuardedPremises.Interpretation B)
  (Δ : List (Ty H V)) {U : Nat}
  {locals : Facts Judged B (context Δ U)}
  (lines : ∀ j, A j → Separate j)
  (safe : ∀ j ∈ locals, Separate j)

omit [DecidableEq V] in
include X M safe in
theorem quiet : ∀ j ∈ ambient X M Δ locals, Determined.Separate j := by
  intro j mem
  rcases List.mem_append.mp mem with given | localFact
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp given
    exact ⟨by nofun,by nofun⟩
  · exact (safe j localFact).2.2

omit [DecidableEq V] in
theorem lowers_refl (fs : List Spec.Field) : List.Forall₂ Lowers fs fs := by
  induction fs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.inl rfl) ih

/-- Only witness levels change in this block. -/
def replace (d : InductDecl) (gs : List Spec.Field) : InductDecl :=
  match d.types with
  | [ty] => match ty.ctors with
    | [c] => { d with types := [{ty with ctors := [{c with fields := gs}]}] }
    | _ => d
  | _ => d

theorem unchanged {d : InductDecl} {ty : InductiveType} {c : Spec.Constructor}
    (sole : d.types = [ty]) (single : ty.ctors = [c]) :
    replace d c.fields = d := by
  obtain ⟨uv,ps,ts⟩ := d
  cases sole
  obtain ⟨n,t,is,u,cs,container⟩ := ty
  cases single
  rfl

theorem replace_iff {d : InductDecl} {ty : InductiveType} {c : Spec.Constructor}
    (sole : d.types = [ty]) (single : ty.ctors = [c]) (gs : List Spec.Field) :
    (replace d gs).largeElim = true ↔ ty.level.IsNeverZero ∨
      InductDecl.fieldsInRet {c with fields := gs} = true := by
  simp only [replace,sole,single]
  change (decide (VLevel.succ .zero ≤ ty.level) ||
    InductDecl.fieldsInRet {c with fields := gs}) = true ↔ _
  rw [Bool.or_eq_true,decide_eq_true_eq,positive]

include X M I lines safe

/-- Exact recovery from a single constructor, without requiring the
reported level of each field to be its unique possible level. -/
theorem one_iff (d : InductDecl) (ty : InductiveType) (c : Spec.Constructor)
    (sole : d.types = [ty]) (single : ty.ctors = [c]) (wf : d.resultLevel.WF U)
    (t : T B (context Δ U) expr) (w : Option (T B (context Δ U) eta))
    {env : FieldIndices.Scope B (expr :: context Δ U)}
    {ts : Determined.Telescope B (expr :: context Δ U)}
    (seen : FieldIndices.Indexed c.ret env c.fields ts)
    (sorted : Sorted X M A U (expr :: Δ) (inside (ambient X M Δ locals) t) c.fields ts) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,ask (origin X M Δ U d.resultLevel)
        (closedBlock t (singleton (ts.expression .zero) w)) (inferred large)⟩ ↔
      ∃ gs, List.Forall₂ Lowers c.fields gs ∧
        Sorted X M A U (expr :: Δ) (inside (ambient X M Δ locals) t) gs ts ∧
        (replace d gs).largeElim = true := by
  have above := fun j h => And.intro (lines j h).1 (lines j h).2.1
  have localPart := fun j h => And.intro (safe j h).1 (safe j h).2.1
  have outside := Elimination.Permissions.clean_environment X M Δ localPart
  have keep : LevelAgreement.hypotheses X M Δ U ⊆ ambient X M Δ locals :=
    fun _ h => List.mem_append_left _ h
  have sorting := FieldSorting.push_support X M Δ keep t
  have determined := EarlierFields.fixes_iff X M (B := B) (A := A) (Δ := expr :: Δ) (U := U)
    (hs := inside (ambient X M Δ locals) t) (ts := ts) (env := env)
    (fun j h => (lines j h).2.2) (Determined.inside_clean (quiet X M Δ safe) t)
    sorting .zero (c := c) seen sorted
  have data := Elimination.Permissions.at_data X M I Δ above localPart wf
  have result : d.resultLevel = ty.level := by rw [InductDecl.resultLevel,sole]
  rw [← from_iff I,singleton_iff (fun j h => (lines j h).1) outside,data]
  change d.resultLevel.IsNeverZero ∨ From A ⟨context (expr :: Δ) U,inside (ambient X M Δ locals) t,
    Determined.ask (.var .zero) (ts.expression .zero)⟩ ↔ _
  refine (or_congr (show d.resultLevel.IsNeverZero ↔ ty.level.IsNeverZero by rw [result]) determined).trans ?_
  constructor
  · rintro (high | ⟨gs,changes,typing,ok⟩)
    · exact ⟨c.fields,lowers_refl _,sorted,(replace_iff sole single _).mpr (.inl high)⟩
    · exact ⟨gs,changes,typing,(replace_iff sole single _).mpr (.inr ok)⟩
  · rintro ⟨gs,changes,typing,ok⟩
    exact ((replace_iff sole single _).mp ok).imp_right fun vis => ⟨gs,changes,typing,vis⟩

/-- Several families can eliminate into data exactly when their
common sort is never Prop. The second binder may be a container. -/
theorem several_iff (d : InductDecl) (many : 2 ≤ d.types.length)
    (wf : d.resultLevel.WF U) (b : T B (context Δ U) Elimination.block)
    (several : MutualFeatures.Several b) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,ask (origin X M Δ U d.resultLevel) b (inferred large)⟩ ↔
      d.largeElim = true := by
  have above := fun j h => And.intro (lines j h).1 (lines j h).2.1
  have localPart := fun j h => And.intro (safe j h).1 (safe j h).2.1
  have outside := Elimination.Permissions.clean_environment X M Δ localPart
  have step := MutualFeatures.large_iff (fun j h => (lines j h).1) outside
    (origin X M Δ U d.resultLevel) several true
  rw [Elimination.Permissions.at_data X M I Δ above localPart wf] at step
  refine (from_iff I _).symm.trans (step.trans ?_)
  rw [InductDecl.largeElim,Bool.or_eq_true,decide_eq_true_eq,positive]
  split
  · next t one => simp [one] at many
  · simp

/-- At every other constructor count of a single type, no field
typing is needed to classify the elimination request. -/
theorem not_one_iff (d : InductDecl) (ty : InductiveType) (sole : d.types = [ty])
    (count : ty.ctors.length ≠ 1) (wf : d.resultLevel.WF U)
    (t : T B (context Δ U) expr) (write : Spec.Constructor → T B (expr :: context Δ U) expr) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,ask (origin X M Δ U d.resultLevel)
        (closedBlock t (Elimination.shape write ty (Features.inferred d ty))) (inferred large)⟩ ↔
      d.largeElim = true := by
  have above := fun j h => And.intro (lines j h).1 (lines j h).2.1
  have localPart := fun j h => And.intro (safe j h).1 (safe j h).2.1
  have outside := Elimination.Permissions.clean_environment X M Δ localPart
  have noRecord : Elimination.shape write ty (Features.inferred d ty) =
      Elimination.column write ty.ctors := by simp [Elimination.shape,Features.inferred,count]
  rw [← from_iff I,noRecord,Elimination.earlier_large_iff (fun j h => (lines j h).1) outside,
    Elimination.Permissions.at_data X M I Δ above localPart wf,InductDecl.largeElim,
    Bool.or_eq_true,decide_eq_true_eq,positive,sole]
  refine or_congr_right ?_
  dsimp only
  cases cs : ty.ctors with
  | nil => exact iff_of_true (.inl rfl) rfl
  | cons c tail =>
    cases tail with
    | nil => simp [cs] at count
    | cons c' rest =>
      refine iff_of_false ?_ (by nofun)
      rintro (eq | ⟨_,eq | ⟨_,eq⟩,_⟩) <;> cases eq

/-- A direct choice of field levels can establish the permission
without needing to search over alternatives. -/
theorem rendered (d : InductDecl) (ty : InductiveType) (sole : d.types = [ty])
    (wf : d.resultLevel.WF U) (t : T B (context Δ U) expr)
    (env : FieldIndices.Scope B (expr :: context Δ U))
    (write : Spec.Constructor → Determined.Telescope B (expr :: context Δ U))
    (seen : ∀ c ∈ ty.ctors, FieldIndices.Indexed c.ret env c.fields (write c))
    (sorted : ∀ c ∈ ty.ctors, Sorted X M A U (expr :: Δ) (inside (ambient X M Δ locals) t)
      c.fields (write c))
    (yes : d.largeElim = true) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Δ U,ambient X M Δ locals,ask (origin X M Δ U d.resultLevel)
        (closedBlock t (Elimination.shape (fun c => (write c).expression .zero) ty
          (Features.inferred d ty))) (inferred large)⟩ := by
  by_cases count : ty.ctors.length = 1
  · obtain ⟨c,single⟩ := List.length_eq_one_iff.mp count
    have mem : c ∈ ty.ctors := by simp [single]
    let w : T B (context Δ U) eta := if (Features.inferred d ty).eta then
      Elimination.expandAt noSorts else Elimination.rigid
    have column : Elimination.shape (fun c => (write c).expression .zero) ty (Features.inferred d ty) =
        singleton ((write c).expression .zero) (some w) := by
      unfold Elimination.shape
      rw [show (Features.inferred d ty).projections = true by simp [Features.inferred,count],single]
      rfl
    rw [column,one_iff X M I Δ lines safe d ty c sole single wf t (some w) (seen c mem) (sorted c mem)]
    exact ⟨c.fields,lowers_refl _,sorted c mem,by rw [unchanged sole single]; exact yes⟩
  · exact (not_one_iff X M I Δ lines safe d ty sole count wf t _).mpr yes

end EarlierLarge
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
