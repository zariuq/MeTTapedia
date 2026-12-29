module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclaredFeatures
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Elimination permissions for mutual and nested families

After the parameters, the first two binders distinguish these blocks
from every singleton case. Elimination is a shared question.
Projection and eta are decided separately for each member.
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

namespace MutualFeatures

open Elimination (block formerAt closedBlock paramAt ask edition Requires)
open FieldLevels (origin ambient)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable def nested (f t : T B Ω expr) (b : T B (expr :: Ω) block) : T B Ω block :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Nested"), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms B) [([],expr),([],expr),([expr],block)] Ω from
      .cons f (.cons t (.cons b .nil)))

/-- Once a second type former is visible, the rest of the block
cannot make the first type eligible for a singleton exception.
The body can use both of the bound type formers. -/
inductive Several : T B Ω block → Prop
  | next (t : T B Ω expr) (u : T B (expr :: Ω) expr) (b : T B (expr :: expr :: Ω) block) :
      Several (formerAt noSorts t (formerAt noSorts u b))
  | auxiliary (t : T B Ω expr) (f u : T B (expr :: Ω) expr) (b : T B (expr :: expr :: Ω) block) :
      Several (formerAt noSorts t (nested f u b))

theorem not_closed (t : T B Ω expr) (g : T B (expr :: Ω) seqTy) :
    ¬ Several (closedBlock t g) := by
  intro h
  generalize eq : closedBlock t g = b at h
  cases h <;> cases eq

theorem not_param (a : T B Ω expr) (b : T B (expr :: Ω) block) :
    ¬ Several (paramAt noSorts a b) := by
  intro h
  generalize eq : paramAt noSorts a b = c at h
  cases h <;> cases eq

section Logic

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    (clean : ∀ a, A a → Elimination.Clear a) (localFacts : ∀ a ∈ hs, Elimination.Clear a)
    (l : T B Ω level) {b : T B Ω block} (more : Several b)

include clean localFacts more

theorem large_iff (old : Bool) :
    From A ⟨Ω, hs, ask l b (edition old large)⟩ ↔
      From A ⟨Ω, hs, sameLevel (FieldLevels.sup (Elimination.oneAt noSorts) l) l⟩ := by
  rw [Elimination.recovers_iff clean localFacts]
  constructor
  · intro step
    generalize he : (edition old large : T B Ω elimination) = tag at step
    cases step with
    | low earlier | prop earlier => cases earlier <;> cases old <;> cases he
    | high _ premise => exact premise
    | parameter => exact (not_param _ _ more).elim
    | void | expand | constant | structureK | single | record => exact (not_closed _ _ more).elim
  · exact .high old

theorem prop_iff (old : Bool) :
    From A ⟨Ω, hs, ask l b (edition old unbounded)⟩ ↔
      From A ⟨Ω, hs, sameLevel l LevelAgreement.zero⟩ := by
  rw [Elimination.recovers_iff clean localFacts]
  constructor
  · intro step
    generalize he : (edition old unbounded : T B Ω elimination) = tag at step
    cases step with
    | low earlier | high earlier => cases earlier <;> cases old <;> cases he
    | prop _ premise => exact premise
    | parameter => exact (not_param _ _ more).elim
    | void | expand | constant | structureK | single | record => exact (not_closed _ _ more).elim
  · exact .prop old

theorem no_k (e : T B Ω elimination) : ¬ From A ⟨Ω, hs, ask l b (withK e)⟩ := by
  rw [Elimination.recovers_iff clean localFacts]
  intro step
  generalize he : withK e = tag at step
  cases step with
  | low earlier | prop earlier | high earlier => cases earlier <;> cases he
  | parameter => exact (not_param _ _ more).elim
  | void | expand | constant | structureK | single | record => exact (not_closed _ _ more).elim

end Logic

section Specification

open DeclaredFeatures (Separate Details Eliminates Target)

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop}
    (X : Places V) (M : Places B.Names) (I : GuardedPremises.Interpretation B)
    (Δ : List (Ty H V)) {U : Nat}
    {locals : Facts Judged B (LevelAgreement.context Δ U)}
    (lines : ∀ j, A j → Separate j)
    (safe : ∀ j ∈ locals, Separate j)
    {d : InductDecl} (many : 2 ≤ d.types.length)
    {b : T B (LevelAgreement.context Δ U) block} (more : Several b)
    (wd : d.resultLevel.WF U)

include many in
theorem k_disabled : Block.kTarget d = false := by
  unfold Block.kTarget
  split
  · next t one => simp [one] at many
  · exact Bool.and_false _

include many in
theorem large_target (ty : InductiveType) (f : Features) :
    Features.Large d ty f ↔ f.impredicative = false ∧ d.resultLevel.IsNeverZero := by
  have ne : d.types.length ≠ 1 := by omega
  simp [Features.Large,ne]

include X M I lines safe many more wd

/-- All members see the one shared elimination request. The two
singleton exceptions disappear together, also under a nested binder. -/
theorem eliminates_iff (ty : InductiveType) (f : Features) :
    Eliminates X M I Δ A U locals d f b ↔ Target d ty f := by
  have clean := Elimination.Permissions.clean_environment X M Δ
    (fun j h => ⟨(safe j h).elimination,(safe j h).level⟩)
  have separate := fun j h => (lines j h).elimination
  have levels := fun j h => And.intro (lines j h).elimination (lines j h).level
  have localLevels := fun j h => And.intro (safe j h).elimination (safe j h).level
  have high := large_iff separate clean (origin X M Δ U d.resultLevel) more false
  have prop := prop_iff separate clean (origin X M Δ U d.resultLevel) more false
  have never := no_k separate clean (origin X M Δ U d.resultLevel) more
  rw [Elimination.Permissions.at_data X M I Δ levels localLevels wd] at high
  rw [Elimination.Permissions.at_zero X M I Δ levels localLevels wd] at prop
  have low : From A ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
      ask (origin X M Δ U d.resultLevel) b small⟩ :=
    Elimination.introduces (pageOf logicText).derivesBy_closed (.low false)
  unfold Eliminates Target
  rw [← from_iff I, k_disabled many,large_target many ty f]
  change From A ⟨_,_,ask _ _ large⟩ ↔ _ at high
  change From A ⟨_,_,ask _ _ unbounded⟩ ↔ _ at prop
  unfold EquationPermission.policy EquationPermission.annotate EquationPermission.kind
  cases f.k <;> cases f.impredicative <;> cases f.large <;>
    simp [high,prop,low,never]

variable (wt : ∀ t ∈ d.types, t.level.WF U)
    (wf : ∀ t ∈ d.types, ∀ c ∈ t.ctors, ∀ f ∈ c.fields, f.level.WF U)

omit lines safe many more wd in
theorem uniform_iff (a a' : Features) (same : Features.uniform a a' = true) :
    Eliminates X M I Δ A U locals d a b ↔ Eliminates X M I Δ A U locals d a' b := by
  obtain ⟨i,l,k,p,e⟩ := a
  obtain ⟨i',l',k',p',e'⟩ := a'
  simp [Features.uniform] at same
  rcases same with ⟨⟨rfl,rfl⟩,rfl⟩
  rfl

/-- All flags and all types must be consumed, in declaration order.
Projection and eta are chosen per member. -/
def Tests (A : ClosedJudgment Judged B → Prop) (U : Nat)
    (locals : Facts Judged B (LevelAgreement.context Δ U))
    (d : InductDecl) (b : T B (LevelAgreement.context Δ U) block) : List Features → Prop
  | [] => False
  | a :: as => Eliminates X M I Δ A U locals d a b ∧
    List.Forall₂ (fun t f => Features.uniform a f = true ∧ Details X M I Δ A U locals d t f)
      d.types (a :: as)

include wt wf

theorem aligned_iff (a : Features) (shared : Eliminates X M I Δ A U locals d a b)
    (ts : List InductiveType) (subset : ∀ t ∈ ts, t ∈ d.types) (flags : List Features) :
    List.Forall₂ (fun t f => Features.uniform a f = true ∧ Details X M I Δ A U locals d t f)
      ts flags ↔ Features.Aligned d a ts flags := by
  unfold Features.Aligned
  induction ts generalizing flags with
  | nil => cases flags <;> simp
  | cons t ts ih =>
    cases flags with
    | nil => simp
    | cons f fs =>
      have mem := subset t List.mem_cons_self
      have tail := ih (fun t h => subset t (List.mem_cons_of_mem _ h)) fs
      have step := DeclaredFeatures.details_iff X M I Δ lines safe d t f mem wd (wt t mem) (wf t mem)
      have tag (same : Features.uniform a f = true) : Target d t f :=
        (eliminates_iff X M I Δ lines safe many more wd t f).mp
          ((uniform_iff X M I Δ a f same).mp shared)
      constructor
      · intro rows
        cases rows with
        | cons h rest => exact .cons ⟨h.1,step.mp ⟨h.2,tag h.1⟩⟩ (tail.mp rest)
      · intro rows
        cases rows with
        | cons h rest => exact .cons ⟨h.1,(step.mpr h.2).1⟩ (tail.mpr rest)

/-- One elimination question suffices for the block, even with a
different choice of projections on each type. -/
theorem declared_iff (flags : List Features) :
    Tests X M I Δ A U locals d b flags ↔ Features.decideBlock d flags = true := by
  rw [Features.decideBlock_iff]
  cases flags with
  | nil => exact Iff.rfl
  | cons a rest =>
    rw [Tests]
    have rows := fun e => aligned_iff X M I Δ lines safe many more wd wt wf a e
      d.types (fun _ x => x) (a :: rest)
    constructor
    · exact fun h => (rows h.1).mp h.2
    · intro valid
      obtain ⟨t,ts,shape,ok⟩ := valid.first
      have shared := (eliminates_iff X M I Δ lines safe many more wd t a).mpr
        ⟨ok.prop,ok.singleton,ok.eliminate⟩
      exact ⟨shared,(rows shared).mpr valid⟩

end Specification

section Prefix

open Files (Names Issued)
open DeclaredFeatures (E lookups)

variable {N : Type} (M : Places N) (I : GuardedPremises.Interpretation (Names N))
    (old : List (N × Files.Says N)) (Δ : List (Ty H Empty)) {U : Nat}
    (xs : List (E N Δ U × E N Δ U))

theorem prefix_iff {d : InductDecl} (many : 2 ≤ d.types.length)
    {b : T (Names N) (LevelAgreement.context Δ U) block} (more : Several b)
    (wd : d.resultLevel.WF U) (wt : ∀ t ∈ d.types, t.level.WF U)
    (wf : ∀ t ∈ d.types, ∀ c ∈ t.ctors, ∀ f ∈ c.fields, f.level.WF U) (flags : List Features) :
    Tests noParameters M I Δ (Issued old) U (lookups Δ xs) d b flags ↔
      Features.decideBlock d flags = true := by
  have quiet : ∀ j ∈ lookups Δ xs, DeclaredFeatures.Separate j := by
    intro j h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact DeclaredFeatures.lookup_separate _ _
  exact declared_iff (A := Issued old) (B := Names N) (d := d) (U := U) (b := b)
    (locals := lookups Δ xs) noParameters M I Δ (DeclaredFeatures.issued_separate (old := old))
    quiet many more wd wt wf flags

namespace Example

/-- Two types in Type. The first is empty. The second has a single
nullary constructor, with projections and eta enabled. -/
def pair : InductDecl :=
  let u := VLevel.succ .zero
  { uvars := 0, params := [], types := [
    { name := `Void, type := .sort u, indices := [], level := u, ctors := [] },
    { name := `Point, type := .sort u, indices := [], level := u,
      ctors := [⟨`Point.mk, [], [], []⟩] }] }

def plain : Features := ⟨false,true,false,false,false⟩
def recordFlags : Features := ⟨false,true,false,true,true⟩

noncomputable def text : T B Ω block :=
  let ty := UnseenValues.sortAt noSorts (Elimination.oneAt noSorts)
  let point := Elimination.markedAt noSorts (Elimination.expandAt noSorts)
    (Elimination.singleAt noSorts (.var .zero : T B (expr :: expr :: Ω) expr))
  let cs : T B (expr :: expr :: Ω) seqTy :=
    .op (.inl ⟨.declared ⟨.inl (operation% "Complete"), noSorts⟩, rfl⟩) (.cons point .nil)
  formerAt noSorts ty (formerAt noSorts (Elimination.under ty) (Elimination.whereAt noSorts cs))

theorem controls :
    let ok := Tests noParameters M I [] (Issued old) 0 [] pair text
    ok [plain,recordFlags] ∧
    ¬ ok [plain] ∧
    ¬ ok [plain,{ recordFlags with large := false }] ∧
    ¬ ok [plain,{ recordFlags with projections := false }] ∧
    ¬ ok [{ plain with k := true },{ recordFlags with k := true }] := by
  have two : Several (B := Names N) (Ω := LevelAgreement.context [] 0) text :=
    .next _ _ _
  have wf : ∀ t ∈ pair.types, ∀ c ∈ t.ctors, ∀ f ∈ c.fields, f.level.WF 0 := by
    simp [pair]
  have wt : ∀ t ∈ pair.types, t.level.WF 0 := by
    simp [pair]
    decide +kernel
  have result := prefix_iff M I old [] (U := 0) [] (d := pair) (by decide +kernel) two
    (by decide +kernel) wt wf
  intro ok
  have reject (flags : List Features) (no : Features.decideBlock pair flags = false) : ¬ ok flags :=
    fun h => Bool.false_ne_true (no.symm.trans ((result flags).mp h))
  exact ⟨(result _).mpr (by decide +kernel),reject _ (by decide +kernel),
    reject _ (by decide +kernel),reject _ (by decide +kernel),reject _ (by decide +kernel)⟩

end Example
end Prefix

end MutualFeatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
