module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Elimination
public import Mettapedia.Languages.Lean.Spec.Versions.Quotient
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Large elimination and the shape of the constructors

An empty family can eliminate into data. For a family that is
sometimes propositional and has a constructor, the explicit and
inferred editions impose different conditions. This file treats the
block after its common parameters have been introduced.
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

namespace Elimination

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
    {Ω : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (l : T B Ω level) (t : T B Ω expr) (g : T B (expr :: Ω) seqTy)

include clean localFacts

theorem large_iff :
    From A ⟨Ω, hs, ask l (closedBlock t g) large⟩ ↔
      From A ⟨Ω,hs,sameLevel (FieldLevels.sup (oneAt noSorts) l) l⟩ ∨
      g = endAt noSorts ∨
      ∃ c, g = markedAt noSorts (expandAt noSorts) (singleAt noSorts c) := by
  rw [recovers_iff clean localFacts]
  constructor
  · intro h
    generalize hb : closedBlock t g = b at h
    generalize he : (large : T B Ω elimination) = e at h
    cases h with
    | low old | prop old => cases old <;> cases he
    | high _ high => exact .inl high
    | void => cases hb; exact .inr (.inl rfl)
    | parameter => cases hb
    | expand => cases hb; exact .inr (.inr ⟨_,rfl⟩)
    | constant | structureK | single | record => cases he
  · rintro (high | rfl | ⟨c,rfl⟩)
    · exact .high false high
    · exact .void false
    · exact .expand

/-- Earlier editions require the separate determination premise for
the lone constructor even if the record was granted eta. -/
theorem earlier_large_iff :
    From A ⟨Ω, hs, ask l (closedBlock t g) (inferred large)⟩ ↔
      From A ⟨Ω,hs,sameLevel (FieldLevels.sup (oneAt noSorts) l) l⟩ ∨
      g = endAt noSorts ∨
      ∃ c, (g = singleAt noSorts c ∨ ∃ w, g = markedAt noSorts (under w) (singleAt noSorts c)) ∧
        From A ⟨expr :: Ω,inside hs t,fixesAt noSorts (.var .zero) c⟩ := by
  rw [recovers_iff clean localFacts]
  constructor
  · intro h
    generalize hb : closedBlock t g = b at h
    generalize he : (inferred large : T B Ω elimination) = e at h
    cases h with
    | low old | prop old => cases old <;> cases he
    | high _ high => exact .inl high
    | void => cases hb; exact .inr (.inl rfl)
    | parameter => cases hb
    | constant | structureK | expand => cases he
    | single det => cases hb; exact .inr (.inr ⟨_, .inl rfl, det⟩)
    | record det => cases hb; exact .inr (.inr ⟨_, .inr ⟨_, rfl⟩, det⟩)
  · rintro (high | rfl | ⟨c,(rfl | ⟨w,rfl⟩),det⟩)
    · exact .high true high
    · exact .void true
    · exact .single det
    · exact .record det

theorem impredicative_iff (old : Bool) :
    From A ⟨Ω, hs, ask l (closedBlock t g) (edition old unbounded)⟩ ↔
      From A ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩ := by
  rw [recovers_iff clean localFacts]
  constructor
  · intro h
    generalize hb : closedBlock t g = b at h
    generalize he : (edition old unbounded : T B Ω elimination) = e at h
    cases h with
    | low earlier | high earlier | void earlier => cases earlier <;> cases old <;> cases he
    | prop _ level => exact level
    | parameter => cases hb
    | expand | constant | structureK | single | record => cases old <;> cases he
  · exact .prop old

/-- K can only come from a single constructor applied to indices.
A record marker changes neither condition. -/
theorem k_iff (e : T B Ω elimination) :
    From A ⟨Ω,hs,ask l (closedBlock t g) (withK e)⟩ ↔
      (∃ c, g = singleAt noSorts c ∧ From A ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩ ∧
        From A ⟨Ω,hs,appliedAt noSorts c⟩) ∨
      ∃ w g', g = markedAt noSorts (under w) g' ∧
        From A ⟨Ω,hs,ask l (closedBlock t g') (withK e)⟩ := by
  rw [recovers_iff clean localFacts]
  constructor
  · intro h
    generalize hb : closedBlock t g = b at h
    generalize he : withK e = tag at h
    cases h with
    | low old | prop old | high old | void old => cases old <;> cases he
    | parameter => cases hb
    | expand | single | record => cases he
    | constant prop app => cases hb; exact .inl ⟨_,rfl,prop,app⟩
    | structureK premise => cases hb; cases he; exact .inr ⟨_,_,rfl,premise⟩
  · rintro (⟨c,rfl,prop,app⟩ | ⟨w,g',rfl,premise⟩)
    · exact .constant prop app
    · exact .structureK premise

theorem k_single (e : T B Ω elimination) (c : T B (expr :: Ω) expr) :
    From A ⟨Ω,hs,ask l (closedBlock t (singleAt noSorts c)) (withK e)⟩ ↔
      From A ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩ ∧ From A ⟨Ω,hs,appliedAt noSorts c⟩ := by
  rw [k_iff clean localFacts]
  constructor
  · rintro (⟨_,hc,needs⟩ | ⟨_,_,h,_⟩)
    · cases hc; exact needs
    · cases h
  · exact fun needs => .inl ⟨_,rfl,needs⟩

theorem k_marker (e : T B Ω elimination) (w : T B Ω eta) :
    From A ⟨Ω,hs,ask l (closedBlock t (markedAt noSorts (under w) g)) (withK e)⟩ ↔
      From A ⟨Ω,hs,ask l (closedBlock t g) (withK e)⟩ := by
  rw [k_iff clean localFacts]
  constructor
  · rintro (⟨_,h,_⟩ | ⟨_,_,h,premise⟩)
    · cases h
    · have eq : ∀ {w₁ w₂ : T B (expr :: Ω) eta} {a b : T B (expr :: Ω) seqTy},
          markedAt noSorts w₁ a = markedAt noSorts w₂ b → a = b := by
        rintro _ _ _ _ h
        cases h
        rfl
      cases eq h
      exact premise
  · exact fun premise => .inr ⟨_,_,rfl,premise⟩

omit clean localFacts

section Constructors

/- After the parameters have been fixed the constructor types can
mention their own former. The outer calculation works for any such
types. Their individual typing belongs to formation. -/
variable (encode : Mettapedia.Languages.Lean.Spec.Constructor → T B (expr :: Ω) expr)

noncomputable def column : List Mettapedia.Languages.Lean.Spec.Constructor → T B (expr :: Ω) seqTy
  | [] => endAt noSorts
  | c :: cs => ConstructorLookup.ctor (encode c) (column cs)

noncomputable def rigid : T B Ω eta :=
  .op (.inl ⟨.declared ⟨.inl (operation% "WithoutEta"), noSorts⟩, rfl⟩) .nil

noncomputable def shape (ty : InductiveType) (f : Features) : T B (expr :: Ω) seqTy :=
  let cs := column encode ty.ctors
  if f.projections then
    markedAt noSorts (under (if f.eta then expandAt noSorts else rigid)) cs
  else cs

omit [DecidableEq V] in
theorem no_constructors (cs : List Mettapedia.Languages.Lean.Spec.Constructor) :
    column encode cs = endAt noSorts ↔ cs.length = 0 := by
  cases cs with
  | nil => exact iff_of_true rfl rfl
  | cons => exact iff_of_false (by nofun) (by nofun)

omit [DecidableEq V] in
theorem lone (cs : List Mettapedia.Languages.Lean.Spec.Constructor) :
    (∃ x, column encode cs = singleAt noSorts x) ↔ cs.length = 1 := by
  cases cs with
  | nil =>
    refine iff_of_false ?_ (by nofun)
    rintro ⟨_,h⟩
    cases h
  | cons c cs =>
    cases cs with
    | nil => exact iff_of_true ⟨encode c,by kernel_rfl⟩ rfl
    | cons =>
      refine iff_of_false ?_ (by nofun)
      rintro ⟨_,h⟩
      cases h

omit [DecidableEq V] in
theorem expandable (ty : InductiveType) (f : Features)
    (needs : f.eta = true → f.projections = true) :
    (∃ c, shape encode ty f = markedAt noSorts (expandAt noSorts) (singleAt noSorts c)) ↔
      ty.ctors.length = 1 ∧ f.eta = true := by
  have marked {w w' : T B (expr :: Ω) eta} {a b : T B (expr :: Ω) seqTy} :
      markedAt noSorts w a = markedAt noSorts w' b → w = w' ∧ a = b := by
    intro h
    cases h
    exact ⟨rfl,rfl⟩
  unfold shape
  dsimp only
  constructor
  · rintro ⟨c,h⟩
    split at h
    · obtain ⟨w,z⟩ := marked h
      refine ⟨(lone encode _).mp ⟨_,z⟩, ?_⟩
      split at w
      · assumption
      · have : (rigid : T B (expr :: Ω) eta) = expandAt noSorts := by
          exact (show rigid = under (rigid : T B Ω eta) by kernel_rfl).trans w
        cases this
    · generalize ty.ctors = cs at h
      cases cs <;> cases h
  · rintro ⟨n,e⟩
    obtain ⟨c,h⟩ := (lone encode _).mpr n
    simp only [needs e,e,↓reduceIte,h]
    exact ⟨c,by kernel_rfl⟩

omit [DecidableEq V] in
theorem empty_shape (ty : InductiveType) (f : Features)
    (needs : f.projections = true → ty.ctors.length = 1) :
    shape encode ty f = endAt noSorts ↔ ty.ctors.length = 0 := by
  unfold shape
  dsimp only
  split
  · rename_i r
    exact iff_of_false (by nofun) (by rw [needs r]; decide)
  · exact no_constructors encode _

end Constructors

namespace Permissions

open FieldLevels (origin ambient)

variable (X : Places V) (M : Places B.Names) (I : GuardedPremises.Interpretation B)
    (Δ : List (Ty H V)) {U : Nat}
    {locals : Facts Judged B (LevelAgreement.context Δ U)}
    (lines : ∀ j, A j → Clear j ∧ LevelAgreement.separate j)
    (safe : ∀ j ∈ locals, Clear j ∧ LevelAgreement.separate j)
    {u : VLevel}

include X M

omit [DecidableEq V] in
include safe in
theorem clean_environment : ∀ j ∈ ambient X M Δ locals, Clear j := by
  intro j hj
  rcases List.mem_append.mp hj with param | other
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp param
    nofun
  · exact (safe j other).1

include I lines safe

abbrev Body (B : Frame (Constructor.signature Terms V)) (Δ : List (Ty H V)) (U : Nat) :=
  T B (expr :: LevelAgreement.context Δ U) expr

variable (f : T B (LevelAgreement.context Δ U) expr)
    (encode : Mettapedia.Languages.Lean.Spec.Constructor → Body B Δ U)
    (ty : InductiveType) (flags : Features)
    (project : flags.projections = true → ty.ctors.length = 1)
    (expand : flags.eta = true → flags.projections = true)

theorem at_zero (wu : u.WF U) :
    From A ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
      sameLevel (origin X M Δ U u) LevelAgreement.zero⟩ ↔ u ≈ .zero := by
  refine (from_iff I _).trans ?_
  exact LevelAgreement.derives_iff X M I (fun j h => (lines j h).2) Δ
    (hs := locals) (fun j h => (safe j h).2) wu (show VLevel.zero.WF U from trivial)

theorem at_data (wu : u.WF U) :
    From A ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
      sameLevel (FieldLevels.sup (oneAt noSorts) (origin X M Δ U u)) (origin X M Δ U u)⟩ ↔
      u.IsNeverZero := by
  refine (from_iff I _).trans ?_
  exact (LevelAgreement.derives_iff X M I (fun j h => (lines j h).2) Δ
    (hs := locals) (fun j h => (safe j h).2)
    (show (VLevel.max (.succ .zero) u).WF U from ⟨trivial,wu⟩) wu).trans (Revision.quotSort_agreement u)

include project expand

/-- A nonempty family in a sort that may be Prop needs exactly
one constructor and an eta marker. The K case has a different test. -/
theorem data_iff (wu : u.WF U) :
    From A ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
      ask (origin X M Δ U u) (closedBlock f (shape encode ty flags)) large⟩ ↔
        u.IsNeverZero ∨ ty.ctors.length = 0 ∨ ty.ctors.length = 1 ∧ flags.eta = true := by
  rw [large_iff (fun j h => (lines j h).1) (clean_environment X M Δ safe),
    at_data X M I Δ lines safe wu, empty_shape encode ty flags project,
    expandable encode ty flags expand]

/-- At the outer shape of a single declared type, without K, large
elimination and impredicativity agree exactly with the corresponding
two parts of the specification. An impredicative large request has no
distinct tag in the logic and is ruled out explicitly. -/
theorem ordinary_iff (d : InductDecl) (single : d.types = [ty]) (wu : d.resultLevel.WF U)
    (ordinary : flags.k = false) :
    (DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
        ask (origin X M Δ U d.resultLevel) (closedBlock f (shape encode ty flags))
          (EquationPermission.policy .v438 flags)⟩ ∧
      (flags.impredicative = true → flags.large = false)) ↔
    (flags.impredicative = true → d.resultLevel ≈ .zero) ∧
      (flags.large = true → Features.Large d ty flags) := by
  rw [← from_iff I]
  unfold EquationPermission.policy EquationPermission.annotate EquationPermission.kind
  rw [ordinary]
  have dlo := data_iff X M I Δ lines safe f encode ty flags project expand wu
  have prop := impredicative_iff (fun j h => (lines j h).1) (clean_environment X M Δ safe)
    (origin X M Δ U d.resultLevel) f (shape encode ty flags) false
  rw [at_zero X M I Δ lines safe wu] at prop
  have lo : From A ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
      ask (origin X M Δ U d.resultLevel) (closedBlock f (shape encode ty flags)) small⟩ :=
    introduces (pageOf logicText).derivesBy_closed (.low false)
  change From A ⟨_,_,ask _ _ unbounded⟩ ↔ _ at prop
  have length : d.types.length = 1 := by rw [single]; rfl
  cases hi : flags.impredicative <;> cases flags.large <;>
    simp [Features.Large,hi,ordinary,length,lo,dlo,prop]

end Permissions

section K

open Mettapedia.Languages.Lean

variable (encode : Spec.Constructor → T B (expr :: Ω) expr)

include clean localFacts in
theorem k_column (cs : List Spec.Constructor) (e : T B Ω elimination) :
    From A ⟨Ω, hs, ask l (closedBlock t (column encode cs)) (withK e)⟩ ↔
    From A ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩ ∧
      ∃ c, cs = [c] ∧ From A ⟨Ω,hs,appliedAt noSorts (encode c)⟩ := by
  constructor
  · intro h
    obtain (⟨c,hc,prop,app⟩ | ⟨_,_,marked,_⟩) := (k_iff clean localFacts _ _ _ _).mp h
    · have length := (lone encode cs).mp ⟨c,hc⟩
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp length
      change singleAt noSorts (encode x) = singleAt noSorts c at hc
      cases hc
      exact ⟨prop,x,rfl,app⟩
    · cases cs <;> cases marked
  · rintro ⟨prop,c,rfl,app⟩
    exact (k_single clean localFacts l t e (encode c)).mpr ⟨prop,app⟩

include clean localFacts in
theorem k_shape (ty : InductiveType) (flags : Features) (e : T B Ω elimination) :
    From A ⟨Ω, hs, ask l (closedBlock t (shape encode ty flags)) (withK e)⟩ ↔
    From A ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩ ∧
      ∃ c, ty.ctors = [c] ∧ From A ⟨Ω,hs,appliedAt noSorts (encode c)⟩ := by
  unfold shape
  dsimp only
  split
  · rw [k_marker clean localFacts]
    exact k_column clean localFacts l t encode _ _
  · exact k_column clean localFacts l t encode _ _

end K

end Elimination
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
