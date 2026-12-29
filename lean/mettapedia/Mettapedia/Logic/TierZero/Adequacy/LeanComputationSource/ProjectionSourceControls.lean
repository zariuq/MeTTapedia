module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionRealization
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalBinding
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyControls
public import Mettapedia.Languages.Lean.Spec.ProjectionPoint
import all Init.Data.Repr
import all Lean.Level

/-!
# An indexed field through the authored selection and typed computation

The only local assumptions are variable bindings. The field type is
determined even if the external directory identifies distinct constants.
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

namespace ProjectionSourceControls

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Facts)
open CodedDerivations
open Files (Names Says Issued)
open Ordinary (From)
open FieldIndices.Scope (variable_iff later newest)
open UnseenValues (sortAt)
open LevelBoundary (origin)
open LevelAgreement (context)
open ProjectionAgreement (Separate ambient)
open FamilyControls (Directory environment)
open ProjectionRealization (Query Discharges)
open Spec.ProjectionPoint
open Spec.ProjectionWalk (Parameters)
open Elimination (bindsAt)

noncomputable section

variable {N : Type} (M : Places N) (lib : Directory N) (old : List (N × Files.Says N))

abbrev vars : List (Ty H Empty) := [expr, expr]
abbrev here := context vars 1
abbrev src : Scope (Names N) here := (environment M lib 1).push.push
abbrev α₀ : T (Names N) here expr := .var (.succ .zero)
abbrev x₀ : T (Names N) here expr := .var .zero
abbrev ℓ : T (Names N) here level := origin noParameters M vars 1 universe0

/-- The declarations in the local context are A : Sort u and i : A. -/
def locals : Facts Judged (Names N) here :=
  [bindsAt noSorts x₀ α₀, bindsAt noSorts α₀ (sortAt noSorts (ℓ M))]

theorem clean : ∀ j, Issued old j → Separate j := by
  rintro _ ⟨_,_,rfl⟩
  exact ⟨⟨by nofun, by nofun, by nofun⟩,show (5 : Nat) ≠ 2 by decide⟩

theorem quiet : ∀ j ∈ locals M, Separate j := by
  intro j hit
  simp only [locals, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl <;>
    exact ⟨⟨by nofun, by nofun, by nofun⟩,show (1 : Nat) ≠ 2 by decide⟩

theorem from_parameter :
    From (Issued old) ⟨here, ambient noParameters M vars 1 (locals M),
      ProjectionInputs.domain α₀ (ℓ M)⟩ :=
  LocalBinding.lookup (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem domain_written (t : Spec.Expr) :
    (src M lib).write t = some α₀ ↔ t = .bvar 1 :=
  variable_iff (later (newest (environment M lib 1))) _

theorem objects :
    ∃ w z, (src M lib).write obj = some w ∧ (src M lib).write specialized = some z := by
  exact ⟨_, _, rfl, rfl⟩

theorem permits : From (Issued old) ⟨here, ambient noParameters M vars 1 (locals M),
    ProjectionInputs.guard (ℓ M) (ℓ M)⟩ := by
  have wf : universe0.WF 1 := by decide
  exact (LevelBoundary.projection_iff (B := Names N) (A := Issued old) (locals := locals M)
    (m := ℓ M) (s := universe0) noParameters M (fun j h => (clean old j h).2)
    vars (fun j h => (quiet M j h).2) wf).mpr
      ⟨universe0, wf, rfl, Spec.FieldGuard.Pointwise.of_le (fun _ => Nat.le_refl _)⟩

theorem selection {w z}
    (read : (src M lib).write specialized = some z) :
    Query noParameters M vars (Issued old) (src M lib) (locals M) `Guard.Point 0 w z universe0 α₀ := by
  obtain ⟨q, t, a, _, rfl⟩ := ProjectionSpelling.product.mp read
  have unique : α₀ = q := Option.some.inj (((domain_written M lib _).mpr rfl).symm.trans a)
  subst q
  exact ProjectionTrace.conditional_of_walk
    (.here (.checked (ℓ M) (from_parameter M old) (permits M old)))

theorem discharge (eqs : Spec.Equation → Prop) :
    Discharges noParameters M vars (Issued old) (src M lib) (locals M)
      theory eqs .safe ctx `Guard.Point obj specialized 0 universe0 := by
  intro p h f _ _
  change p ∈ [(0, Spec.Expr.bvar 1)] at h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨universe0, parameter eqs, .inl (fun _ => Nat.le_refl _)⟩

/-- The guarded selection is a genuine open proof from the two
bindings, for the supplied object and specialized constructor. -/
theorem asked :
    ∃ w z, (src M lib).write obj = some w ∧ (src M lib).write specialized = some z ∧
      Query noParameters M vars (Issued old) (src M lib) (locals M) `Guard.Point 0 w z universe0 α₀ := by
  obtain ⟨w,z,read,h⟩ := objects M lib
  exact ⟨w,z,read,h,selection M lib old h⟩

/-- Instantiating A with a type in Sort 1 may not justify projecting
a datum when the receiver is a proposition at some assignment. -/
theorem data_denied :
    ¬ From (Issued old) ⟨here, ambient noParameters M vars 1 (locals M),
      ProjectionInputs.guard (origin noParameters M vars 1 (.succ .zero)) (ℓ M)⟩ := by
  intro answer
  have law := (LevelBoundary.at_levels (B := Names N) (A := Issued old) (locals := locals M)
    (l := .imax (.succ .zero) universe0) (m := .max (.succ .zero) universe0)
    noParameters M (fun j h => (clean old j h).2) vars
    (fun j h => (quiet M j h).2) (by decide) (by decide)).mp answer
  have impossible := Spec.FieldGuard.pointwise_iff.mpr law [0] rfl
  cases impossible

/-- A binder tagged as a level is still outside the universe
telescope. In particular it cannot justify its own reflexivity. -/
theorem undeclared :
    ¬ From (Issued old) ⟨context [level] 0, ambient noParameters M [level] 0 [],
      UnseenValues.sameLevel (.var .zero) (.var .zero)⟩ := by
  intro answer
  have bound := (LevelBoundary.sides (B := Names N) (A := Issued old) (U := 0) (locals := [])
    noParameters M (fun j h => (clean old j h).2) [level] (by simp) answer).1
  obtain ⟨j, small, _⟩ := (LevelBoundary.good (k := 1) (U := 0) (i := 0)).mp bound
  exact Nat.not_lt_zero j small

include M lib old in
/-- The selected domain and returned value are the two distinct
bound variables. Proof irrelevance alone cannot justify the equality
for a general specialization of the universe. -/
theorem reduces (eqs : Spec.Equation → Prop) :
    Spec.FieldGuard.Instances theory eqs .safe ctx (.proj `Guard.Point 0 obj) (.bvar 0) (.bvar 1) := by
  obtain ⟨w,z,read,bodyRead⟩ := objects M lib
  have allowed : ∀ ci, theory.lookup header.ctorNm = some ci → Spec.constAllowed .safe ci := by
    intro ci lookup
    change theory.lookup `Guard.Point.mk = _ at lookup
    rw [constructor] at lookup
    cases lookup
    decide
  have align : ∀ a b t, (src M lib).write t = some α₀ →
      Parameters (header.ctorTy.instL levels) [.bvar 1] (.forallE a b) →
      Spec.ProjectionBeta.Agrees theory eqs .safe ctx a t := by
    intro a b t readType before
    obtain rfl := (domain_written M lib t).mp readType
    change Parameters (.forallE (.sort universe0) body) [.bvar 1] (.forallE a b) at before
    cases before with
    | apply more =>
      change Parameters specialized [] (.forallE a b) at more
      unfold specialized at more
      cases more
      exact .inl rfl
  obtain ⟨t, readType, computed⟩ := ProjectionRealization.computation (ls := levels)
    (B := Names N) (A := Issued old) (locals := locals M) (src := src M lib)
    (w := w) (z := z) (u := α₀) (r := header) (E := theory) (eqs := eqs)
    (Γ := ctx) (safety := .safe) (owner := `Guard.Point) (s := specialized)
    (params := [.bvar 1]) (fields := [.bvar 0]) (indices := [.bvar 0]) (n := 0)
    (v := .bvar 0) noParameters M (clean old) vars (quiet M) record allowed rfl rfl rfl
    rfl rfl (by decide) (by decide) (family eqs) (arguments eqs) rfl read opens bodyRead
    (selection M lib old bodyRead) (discharge M lib old eqs) align
  obtain rfl := (domain_written M lib _).mp readType
  exact computed

end

end ProjectionSourceControls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
