module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BlockEnvironment
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recursion on a block read from its header and constructors

Read one public block using the versioned structure flags. Its
names resolve from the declaration and its recursor answers are
determined by the displayed field types. No pairing or computation
hypothesis is supplied by the caller.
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

namespace PublicRecursion

open Elimination (under block)
open ContainerInstance (shift)
open UnseenValues (head forAll)
open ConstructorLookup (first)
open FieldIndices (Scope)
open ScopedConstructors (Width)
open BlockEnvironment (source opened)
open MethodTargets (code)
open RecursionSteps (question)
open MethodRows (Permits)
open EquationRendering (Writes)
open RecursorAdmission (marking)
open Mettapedia.Languages.Lean
open Spec.Revision (HeaderStage)
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)
open Spec.Revision.BlockNames (target)
open Files (Names Issued)
open Ordinary (context params)
open InductiveAdmission (declaration)
open DeclarationOrder (Allows Library)
open Articles (Policy)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {v : Revision} {r : Request} {t : Revision.Theory}

theorem same_names (d : InductDecl) :
    Revision.BlockNames.names (display d) = Revision.BlockNames.names d := by
  simp only [Revision.BlockNames.names,Revision.BlockNames.entries,
    List.map_append,List.map_map,Function.comp_def,Revision.BlockNames.types,
    Revision.BlockNames.ctors,Revision.CanonicalRecursion.recursor,
    Revision.CanonicalRecursion.ntypes,Revision.CanonicalRecursion.constructors]
  simp [display,List.map_map,Function.comp_def,Revision.CanonicalRecursion.family,
    Revision.CanonicalRecursion.constructor]

/-- These are the data supplied before reading a block. All four
are independent of any question about its methods or equations. -/
structure Public (t : Revision.Theory) (v : Revision) (r : Request) : Prop where
  header : HeaderStage t r
  shape : Request.Matches v r
  distinct : (r.records.map ConstInfo.name).Nodup
  external : DisplayBlock.External (Revision.BlockNames.names r.d) r.d

theorem earlier {p : AxiomPolicy} {pg : ProjGuardPolicy} {E : Env} {eqs : Spec.Equation → Prop}
    {index : Revision.Layout.Permissions}
    (checked : Revision.Layout.Verified .v436 pg p E eqs r index) (previous : EnvClosed E eqs)
    (external : DisplayBlock.External (Revision.BlockNames.names r.d) r.d) :
    Public (.legacy pg ((Block.typeInfos r.d r.isUnsafe).foldl Env.extend E) eqs) .v436 r :=
  ⟨HeaderStage.ofEarlier checked previous,checked.matchesProfile,checked.distinct,external⟩

theorem current {p : AxiomPolicy} (checked : Revision.Family p t r) (previous : t.Valid)
    (external : DisplayBlock.External (Revision.BlockNames.names r.d) r.d) :
    Public (t.append (Block.typeInfos r.d r.isUnsafe)) .v438 r :=
  ⟨HeaderStage.ofCurrent checked previous,checked.shape,checked.distinct,external⟩

theorem width (r : Request) (src : Scope B Γ) : Width (source r.d src) 0 :=
  fun i => iff_of_false (by nofun) (Nat.not_lt_zero i)

variable (input : Public t v r) (src : Scope B Γ)
include input

theorem available :
    (RowPermissions.ordinary (source r.d src) r).isSome = true ↔ r.d.norig = r.d.ntypes :=
  RowPermissions.ordinary_iff input.header (width _ _)

variable {w : RowPermissions.Written B Γ}
    (written : RowPermissions.ordinary (source r.d src) r = some w)
include written

theorem distinct : (Revision.BlockNames.names r.d).Nodup := by
  have plain := (available input src).mp (Option.isSome_iff_exists.mpr ⟨_,written⟩)
  rw [Revision.BlockNames.records input.shape plain]
  exact input.distinct

theorem displayed_distinct : (Revision.BlockNames.names (display r.d)).Nodup := by
  rw [same_names]
  exact distinct input src written

noncomputable def state (d : InductDecl) (src : Scope B Γ) (l : VLevel) :=
  RecursorOpening.start (.var .zero) (shift head (src.universeAt (target d l)))
    (shift head (marking (B := B) (Γ := Γ) d))

theorem aligned {hyp : Facts Judged B Γ} (fresh : RecursorOpening.Fresh (FamilyFormation.below head hyp))
    (l : VLevel) :
    let b := PublicOpening.body w.header w.members
    RecursorParameters.Aligned (display r.d) (FamilyFormation.below head hyp)
      (state (display r.d) src l) (opened (display r.d) src l) [] 0
      (shift head (shift head b)) (shift head b) := by
  have names := displayed_distinct input src written
  have structureOK := DisplayBlock.data input.header input.shape (width r src) input.external written
  rw [← same_names r.d] at structureOK
  obtain ⟨initial,all⟩ := DisplayBlock.read input.header (width r src) written
  exact PublicOpening.aligned structureOK (BlockEnvironment.signature src l
    (Revision.CanonicalRecursion.scope input.header.scope) names)
    (BlockEnvironment.public_names src l names) (BlockEnvironment.transfer _ _ _) fresh initial all

omit input written in
theorem authorized (d : InductDecl) (src : Scope B Γ) (l : VLevel) :
    Permits (state d src l) (ConstructorOrder.table d) :=
  RecursorAdmission.marked d

noncomputable def ask (d : InductDecl) (src : Scope B Γ)
    (l : VLevel) (b : T B Γ block) (goal : RecursorQuestions.Request)
    (out : EquationSteps.Equation B (head :: Γ)) :=
  question (state d src l) (shift head (src.universeAt (target d l))) first
    (shift head (shift head b)) (shift head b) (code (state d src l) goal) out

theorem agrees {A : ClosedJudgment Judged B → Prop} (lib : MethodContext.Library A)
    {hyp : Facts Judged B Γ} (fresh : RecursorOpening.Fresh (FamilyFormation.below head hyp))
    (l : VLevel) {goal : RecursorQuestions.Request} (valid : goal.valid (display r.d))
    (out : EquationSteps.Equation B (head :: Γ)) :
    From A ⟨head :: Γ,FamilyFormation.below head hyp,
      ask (display r.d) src l (PublicOpening.body w.header w.members) goal out⟩ ↔
      Writes (opened (display r.d) src l) (RecursorQuestions.answered (display r.d) goal) out := by
  have validNames := BlockEnvironment.signature src l (Revision.CanonicalRecursion.scope input.header.scope)
    (displayed_distinct input src written)
  exact (RecursorOpening.agrees lib validNames fresh
    (aligned input src written fresh l) valid out).trans (and_iff_right (authorized _ _ _))

theorem unique {A : ClosedJudgment Judged B → Prop} (lib : MethodContext.Library A)
    {hyp : Facts Judged B Γ} (fresh : RecursorOpening.Fresh (FamilyFormation.below head hyp))
    (l : VLevel) {goal : RecursorQuestions.Request} (valid : goal.valid (display r.d)) :
    ∃! out, From A ⟨head :: Γ,FamilyFormation.below head hyp,
      ask (display r.d) src l (PublicOpening.body w.header w.members) goal out⟩ := by
  simp only [agrees input src written lib fresh l valid]
  exact MethodPass.writable (RecursorQuestions.closed (Revision.CanonicalRecursion.scope
    input.header.scope) valid) (fun i => iff_of_false (by nofun) (Nat.not_lt_zero i))


/-- The two result endpoints of a type question coincide. The
answer type is the recursor type of the displayed declaration. -/
theorem type_iff {A : ClosedJudgment Judged B → Prop} (lib : MethodContext.Library A)
    {hyp : Facts Judged B Γ} (fresh : RecursorOpening.Fresh (FamilyFormation.below head hyp))
    (l : VLevel) (j : Nat) (known : j < r.d.ntypes) (ty : T B (head :: Γ) expr) :
    (∃ lhs rhs, From A ⟨head :: Γ,FamilyFormation.below head hyp,
      ask (display r.d) src l (PublicOpening.body w.header w.members) (.typeOf j) ⟨lhs,rhs,ty⟩⟩) ↔
      (opened (display r.d) src l).write ((display r.d).recType j) = some ty := by
  have valid : RecursorQuestions.Request.valid (display r.d) (.typeOf j) := by
    change j < (display _).ntypes
    rw [Revision.CanonicalRecursion.ntypes]
    exact known
  have same := agrees input src written lib fresh l valid
  constructor
  · rintro ⟨lhs,rhs,found⟩
    rw [← RecursorQuestions.type_of]
    exact ((same _).mp found).2.2
  · intro typed
    obtain ⟨out,found,_⟩ := unique input src written lib fresh l valid
    obtain ⟨_,right,read⟩ := (same out).mp found
    rw [RecursorQuestions.type_of] at read
    have answer := Option.some.inj (read.symm.trans typed)
    subst ty
    refine ⟨out.right,out.right,(same _).mpr ?_⟩
    exact ⟨by rw [RecursorQuestions.same_sides]; exact right, right,by rw [RecursorQuestions.type_of]; exact read⟩

theorem rule_iff {A : ClosedJudgment Judged B → Prop} (lib : MethodContext.Library A)
    {hyp : Facts Judged B Γ} (fresh : RecursorOpening.Fresh (FamilyFormation.below head hyp))
    (l : VLevel) {i : Nat} {s : ConstructorOrder.Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (out : EquationSteps.Equation B (head :: Γ)) :
    From A ⟨head :: Γ,FamilyFormation.below head hyp,
      ask (display r.d) src l (PublicOpening.body w.header w.members) (.ruleOf i s) out⟩ ↔
      ∃ eq, (display r.d).iotaRules[i]? = some eq ∧ Writes (opened (display r.d) src l) eq out := by
  have valid : RecursorQuestions.Request.valid (display r.d) (.ruleOf i s) := here
  rw [agrees input src written lib fresh l valid,RecursorQuestions.rule_of here]
  simp

theorem altered {A : ClosedJudgment Judged B → Prop} (lib : MethodContext.Library A)
    {hyp : Facts Judged B Γ} (fresh : RecursorOpening.Fresh (FamilyFormation.below head hyp))
    (l : VLevel) {goal : RecursorQuestions.Request} (valid : goal.valid (display r.d))
    {out other : EquationSteps.Equation B (head :: Γ)}
    (found : From A ⟨head :: Γ,FamilyFormation.below head hyp,
      ask (display r.d) src l (PublicOpening.body w.header w.members) goal out⟩)
    (different : other ≠ out) :
    ¬ From A ⟨head :: Γ,FamilyFormation.below head hyp,
      ask (display r.d) src l (PublicOpening.body w.header w.members) goal other⟩ := by
  intro fake
  exact different ((unique input src written lib fresh l valid).unique fake found)

omit input written in
theorem no_duplicate (shape : Request.Matches v r) (plain : r.d.norig = r.d.ntypes)
    (repeated : ¬ (Revision.BlockNames.names r.d).Nodup) : ¬ Public t v r := by
  intro admitted
  rw [Revision.BlockNames.records shape plain] at repeated
  exact repeated admitted.distinct

omit written
section
variable {N : Type} {n : Nat} {old : Library N} {p : Policy}
    (src : Scope (Names N) (params n))
    {l : T (Names N) (params n) level} {e : T (Names N) (params n) elimination}
    {w : RowPermissions.Written (Names N) (params n)}

/-- With well-formed ordinary inputs the recursive premise of
Declare is discharged. Formation and elimination remain required. -/
theorem admission (C : GuardedPremises.Interpretation (Names N))
    (zero : src.universeAt .zero = zeroAt noSorts)
    (read : RowPermissions.ordinary (source r.d src) r = some w) :
    let b := InductiveFiles.body w.header w.members
    Allows C p old (forAll n (declaration l e (marking r.d) b)) ↔
      From (Issued old) ⟨params n,context N n,BlockFormation.formed l e b⟩ ∧
      From (Issued old) ⟨params n,context N n,Elimination.ask l b e⟩ :=
  DisplayBlock.admission C input.header input.shape input.external
    (BlockEnvironment.initial zero (distinct input src read)) read

end

end PublicRecursion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
