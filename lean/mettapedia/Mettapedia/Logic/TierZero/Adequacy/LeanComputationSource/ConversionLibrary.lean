module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PrimitiveEquation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OpenContributions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EarlierText
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalSession
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordProjection
public import Mettapedia.Languages.Lean.Spec.UniverseScope
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# What is read from the library during a conversion

Signatures, transparent definitions and computation rules can be read
once at the universe parameters. Open comparisons then reuse them under
ordinary variables and local definitions. The number of term binders
does not change the supplied universe arguments.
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
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt)
open FieldIndices (Scope)
open Elimination (inside under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision ConstInfo)
open Spec.Revision (Theory Derives)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open MixedAnswers (Compared Imported Observation Spelled Aligned)
open ContextualAssumptions (Locals)
open SelectedSpine (TermAt)
open OpenContributions (Extension aligned)
open IndependentWitnesses (Entry Piece)
open _root_.Lean (DefinitionSafety Name)

namespace ConversionLibrary

noncomputable section

variable {N : Type} {M : Places N} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {hs : Facts Judged (Names N) Ω} {Γ : List LocalDecl}
    {root : Scope (Names N) (params U)}
    {t : Theory} {s : DefinitionSafety} {u v : VLevel}
    {x y A : Expr} {n : Name} {ls ms : List VLevel} {ci : ConstInfo}

theorem width (ok : Aligned N env hs Γ) : ScopedConstructors.Width env Γ.length := by
  induction ok with
  | start empty => intro i; simp [empty]
  | bind _ _ ih | letE _ _ _ ih => exact ih.push

theorem spelled_scope (ok : Aligned N env hs Γ) (read : Compared old env hs x y A) :
    x.ClosedN Γ.length ∧ y.ClosedN Γ.length ∧ A.ClosedN Γ.length := by
  obtain ⟨_,_,_,l,r,t,_⟩ := read
  have enough (e : Expr) {w} (h : env.write e = some w) : e.ClosedN Γ.length :=
    (ScopedConstructors.write_iff (width ok) e).mp (Option.isSome_iff_exists.mpr ⟨w,h⟩)
  exact ⟨enough x l,enough y r,enough A t⟩

/-- The absence of open indices follows from spelling the three
expressions at the parameter scope. -/
theorem reuse (path : Extension root env hs Γ)
    (read : Compared old root (context N U) x y A) : Compared old env hs x y A := by
  obtain ⟨left,right,ty⟩ := spelled_scope (OpenContributions.at_start path) read
  induction path with
  | start => exact read
  | @next _ _ _ _ _ a _ _ ih =>
    have step := MixedTransport.shift ih a
    simpa only [Expr.lift,left.liftN_eq (Nat.zero_le _),right.liftN_eq (Nat.zero_le _),
      ty.liftN_eq (Nat.zero_le _)] using step
  | @letE _ _ _ _ _ _ a w _ _ _ ih =>
    have step := MixedTransport.shiftLet ih a w
    simpa only [Expr.lift,left.liftN_eq (Nat.zero_le _),right.liftN_eq (Nat.zero_le _),
      ty.liftN_eq (Nat.zero_le _)] using step

theorem zero (path : Extension root env hs Γ) (levels : root.universeAt = LevelFacts.read M U) :
    env.universeAt .zero = zeroAt noSorts := by
  induction path with
  | start => rw [levels,LevelFacts.zero]
  | next _ _ ih | letE _ _ _ ih => simp only [Scope.push,ih]; rfl

theorem successor (path : Extension root env hs Γ) (levels : root.universeAt = LevelFacts.read M U)
    (u : VLevel) : env.universeAt (.succ u) = FieldSorting.riseAt noSorts (env.universeAt u) := by
  induction path with
  | start => rw [levels,LiteralProof.successor]
  | next _ _ ih | letE _ _ _ ih => simp only [Scope.push,ih]; rfl

theorem product (path : Extension root env hs Γ) (levels : root.universeAt = LevelFacts.read M U)
    (u v : VLevel) :
    env.universeAt (.imax u v) =
      ProjectionInputs.productAt noSorts (env.universeAt u) (env.universeAt v) := by
  induction path with
  | start => rw [levels,LiteralProof.product]
  | next _ _ ih | letE _ _ _ ih => simp only [Scope.push,ih]; rfl

theorem levelEq (path : Extension root env hs Γ) (levels : root.universeAt = LevelFacts.read M U)
    (valid : u.WF U) (good : v.WF U) (same : u ≈ v) :
    From (Issued old) ⟨Ω,hs,sameLevel (env.universeAt u) (env.universeAt v)⟩ := by
  induction path with
  | start =>
    obtain ⟨C⟩ := exists_interpretation (Names N)
    rw [levels]
    exact (LevelFacts.levels M C old valid good).mpr same
  | next _ _ ih =>
    exact Substitutive.more (MixedTransport.move old)
      (Substitutive.weaken (MixedTransport.move old) [expr] ih) (fun _ m => List.mem_cons_of_mem _ m)
  | letE _ _ _ ih =>
    exact Substitutive.more (MixedTransport.move old)
      (Substitutive.weaken (MixedTransport.move old) [expr] ih)
      (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

/-- The visible data of the reference theory are obligations of the
source dictionary. A declaration hidden by safety or an inactive
equation need not be provided. -/
structure Entries (M : Places N) (old : Library N) (t : Theory) (U : Nat)
    (s : DefinitionSafety) (root : Scope (Names N) (params U)) : Prop where
  levels : root.universeAt = LevelFacts.read M U
  signatures : ∀ ⦃n ls ms ci⦄, Entry t U s n ls ms ci →
    Imported old root (context N U) n ls ms (ci.type.instL ls)
  bodies : ∀ ⦃n ls ci v⦄, Entry t U s n ls ls ci → ci.deltaValue? = some v → v.LevelWF ci.uvars →
    MixedTransport.Body old root (context N U) n ls (v.instL ls) (ci.type.instL ls)
  equations : ∀ ⦃df ls⦄, t.equations df → Spec.eqAllowed s df →
    df.lhs.LevelWF df.uvars → df.rhs.LevelWF df.uvars → df.type.LevelWF df.uvars →
    (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
    PrimitiveEquation.Row old root (context N U) df ls
  numbers : t.visible.lookup Spec.natName = some Spec.natInductInfo →
    ∃ h, NumericImport.Family old root (context N U) h
  earlier : t.revision = .v436 →
    (∃ ci, t.visible.lookup Spec.stringName = some ci ∧ Spec.constAllowed s ci) →
    ∃ owner h, EarlierText.Source old root (context N U) owner h

variable (book : Entries M old t U s root) (path : Extension root env hs Γ)
include book path

theorem sort (valid : u.WF U) (good : v.WF U) (same : u ≈ v) :
    Compared old env hs (.sort u) (.sort v) (.sort (.succ u)) := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  have formed := (FieldSorting.sort_use hs noSorts
    (two (kernel! (env.universeAt u)) (kernel! (env.universeAt v)))).mp
    ((FieldSorting.rules closed I).1 _ _ _ hs) (levelEq path book.levels valid good same)
  refine ⟨_,_,_,rfl,rfl,?_,formed⟩
  rw [Scope.write,successor path book.levels]; rfl

theorem constant (hit : Entry t U s n ls ms ci) :
    Compared old env hs (.const n ls) (.const n ms) (ci.type.instL ls) :=
  reuse path ((book.signatures hit).source M (ContextualAssumptions.initial _ _))

theorem unfold_at (hit : Entry t U s n ls ls ci) (value : ci.deltaValue? = some x)
    (valid : x.LevelWF ci.uvars) :
    Compared old env hs (.const n ls) (x.instL ls) (ci.type.instL ls) :=
  reuse path (MixedTransport.unfold_at M (ContextualAssumptions.initial _ _) (book.bodies hit value valid))

theorem equation {df : Spec.Equation} (registered : t.equations df) (safe : Spec.eqAllowed s df)
    (left : df.lhs.LevelWF df.uvars) (right : df.rhs.LevelWF df.uvars) (ty : df.type.LevelWF df.uvars)
    (actual : ∀ l ∈ ls, l.WF U) (count : ls.length = df.uvars) :
    Compared old env hs (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) :=
  reuse path ((book.equations registered safe left right ty actual count).read M
    (ContextualAssumptions.initial _ _))

theorem number (installed : t.visible.lookup Spec.natName = some Spec.natInductInfo) (i : Nat) :
    Compared old env hs (.lit (.natVal i)) (Spec.natLitToConstructor i) (.const Spec.natName []) := by
  obtain ⟨_,family⟩ := book.numbers installed
  exact reuse path (NaturalSession.source M (ContextualAssumptions.initial _ _) family i)

theorem text (earlier : t.revision = .v436)
    (installed : ∃ ci, t.visible.lookup Spec.stringName = some ci ∧ Spec.constAllowed s ci) (w : String) :
    Compared old env hs (.lit (.strVal w)) (Spec.strLitToConstructor w) (.const Spec.stringName []) := by
  obtain ⟨_,_,support⟩ := book.earlier earlier installed
  have atRoot : Extension root root (context N U) [] :=
    .start (fun i => (OpenContributions.at_start path).outside (Nat.zero_le i))
  have scales : LiteralProof.Levels root :=
    ⟨zero atRoot book.levels,successor atRoot book.levels _,product atRoot book.levels _ _,
      product atRoot book.levels _ _⟩
  exact reuse path (EarlierText.source M (aligned atRoot) scales support w)

end
end ConversionLibrary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
